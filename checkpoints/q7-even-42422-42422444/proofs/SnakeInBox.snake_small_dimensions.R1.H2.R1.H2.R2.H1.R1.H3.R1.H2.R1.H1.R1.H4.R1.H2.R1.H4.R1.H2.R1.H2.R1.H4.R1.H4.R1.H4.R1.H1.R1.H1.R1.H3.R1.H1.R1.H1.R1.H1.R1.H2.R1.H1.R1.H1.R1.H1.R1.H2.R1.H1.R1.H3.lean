import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s19858 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 116561655005256) (lf 155653) (lf 155653)) (node (lf 855785096216887446) (lf 108860778807366) (lf 855785096216887446) (lf 855785096216887446)) (lf 7181492323) (lf 109960491614280)) (node (node (lf 12013707411) (lf 9150611997831264501844) (lf 12013707411) (lf 12013707411)) (node (lf 46734412161093) (lf 101166882275366) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 1035930175722176536)) (node (node (lf 11208532131) (lf 136355548954736) (lf 11208532131) (lf 11208532131)) (lf 1486237360156401730) (lf 3252619) (lf 1026906483659030556)) (node (node (lf 103915728511147) (lf 1103490771497566246) (lf 103915728511147) (lf 103915728511147)) (lf 1777753) (lf 136348770959384) (lf 116560312827956))) (node (node (node (lf 1597603) (lf 8855473093253559795784) (lf 1597603) (lf 1597603)) (node (lf 1531963) (lf 107764488699972) (lf 1531963) (lf 1531963)) (lf 1099004218327990436) (lf 116557561544788)) (node (node (lf 117108525670533) (lf 123152416637014) (lf 117108525670533) (lf 117108525670533)) (node (lf 125907840344261) (lf 7453376411968333201450) (lf 125907840344261) (lf 125907840344261)) (lf 2023669) (lf 1008922871206674456)) (node (node (lf 12148121765) (lf 134703328854084) (lf 12148121765) (lf 12148121765)) (lf 129756131049668) (lf 3227943) (lf 9150395803058917769260)) (node (node (lf 11879702695) (lf 134703463465030) (lf 11879702695) (lf 11879702695)) (lf 66526426865689) (lf 837764098019508268) (lf 8486529193584326639668))) (node (node (node (lf 1122439) (lf 9150593979034708475980) (lf 1122439) (lf 1122439)) (node (lf 21341134906) (lf 909823891684802580) (lf 21341134906) (lf 21341134906)) (lf 57731273498697) (lf 123154631311456)) (node (node (lf 50031738724379) (lf 9150612001129799385178) (lf 50031738724379) (lf 50031738724379)) (node (lf 1468220762355195970) (lf 1071964475802632260) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 2040053) (lf 1026943867054456856)) (node (node (lf 15503581351) (lf 134703328886852) (lf 15503581351) (lf 15503581351)) (lf 1513271053890715720) (lf 3211591) (lf 1026915280154820652)) (node (node (lf 3959857203) (lf 134706147213416) (lf 3959857203) (lf 3959857203)) (lf 1117015867454554312) (lf 1026919680147488820) (lf 9150503897146556252218))) (node (node (node (lf 7527046286980775231620) (lf 116555346788436) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 869299194036617376) (lf 101166210138138) (lf 869299194036617376) (lf 869299194036617376)) (lf 16175177901) (lf 10469212184)) (node (node (lf 12819112095) (lf 136354475212896) (lf 12819112095) (lf 12819112095)) (node (lf 7047028807) (lf 999917871512141912) (lf 7047028807) (lf 7047028807)) (lf 136905708437720) (lf 16107044888)) (node (node (lf 101166211170440) (lf 134703730999322) (lf 101166211170440) (lf 101166211170440)) (lf 48384216432660) (lf 3219847) (lf 8043681235024925491252)) (node (node (lf 99517816152213) (lf 101166210940966) (lf 99517816152213) (lf 99517816152213)) (lf 1008928926708908190) (lf 1035930178205564986) (lf 13423345736)))) (node (node (node (node (lf 1138821) (lf 109958277021768) (lf 1138821) (lf 1138821)) (node (lf 1107989974287171734) (lf 101165003014164) (lf 1107989974287171734) (lf 1107989974287171734)) (lf 15504007363) (lf 1026930675532202056)) (node (node (lf 945853788350218387) (lf 126458065109076) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 46734412128261) (lf 891813892429758502) (lf 46734412128261) (lf 46734412128261)) (lf 16175186156) (lf 109956934729752)) (node (node (lf 11476983971) (lf 16442982536) (lf 11476983971) (lf 11476983971)) (lf 120410416439491) (lf 3195157) (lf 123155772080156)) (node (node (lf 130303739125901) (lf 138001058709546) (lf 130303739125901) (lf 130303739125901)) (lf 48934106603545) (lf 900805696709787676) (lf 1035926877187522612))) (node (node (node (lf 4630814725) (lf 13422641224) (lf 4630814725) (lf 4630814725)) (node (lf 1126004373065261226) (lf 12349177960) (lf 1126004373065261226) (lf 1126004373065261226)) (lf 61029942616135) (lf 125353654517846)) (node (node (lf 954848892909928580) (lf 1117018059967332438) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 125908377247941) (lf 12349472872) (lf 125908377247941) (lf 125908377247941)) (lf 2007219) (lf 1080980466318344216)) (node (node (lf 15369412773) (lf 138002266390602) (lf 15369412773) (lf 15369412773)) (lf 129756131000460) (lf 3195179) (lf 9150485875051465343020)) (node (node (lf 12819226795) (lf 138003608961118) (lf 12819226795) (lf 12819226795)) (lf 66526426767385) (lf 1035922481624170540) (lf 125356405981236))) (node (node (node (lf 13490004101) (lf 9150611993433217990732) (lf 13490004101) (lf 13490004101)) (node (lf 12819325103) (lf 909828289731313684) (lf 12819325103) (lf 12819325103)) (lf 66528037642341) (lf 15301959780)) (node (node (lf 1946370068) (lf 9150666044325327929434) (lf 1946370068) (lf 1946370068)) (node (lf 113812943986883) (lf 108864000032838) (lf 113812943986883) (lf 113812943986883)) (lf 2023543) (lf 1035953265466703896)) (node (node (lf 12416508069) (lf 134701986775060) (lf 12416508069) (lf 12416508069)) (lf 6107619411) (lf 3244363) (lf 9150620983040286703660)) (node (node (lf 12148170899) (lf 111060070760522) (lf 12148170899) (lf 12148170899)) (lf 51683154083914) (lf 1080962875676033076) (lf 102261695627322))) (node (node (node (lf 1302663) (lf 8265123246295321624660) (lf 1302663) (lf 1302663)) (node (lf 5033746499) (lf 12348882970) (lf 5033746499) (lf 5033746499)) (lf 1080994217999302828) (lf 1116987273641295896)) (node (node (lf 14966841503) (lf 1117018059967381604) (lf 14966841503) (lf 14966841503)) (lf 7047159881) (lf 136905573990584) (lf 8412526031313100505116)) (node (node (lf 58827831877675) (lf 16845766816) (lf 58827831877675) (lf 58827831877675)) (lf 119311307415701) (lf 12886040600) (lf 109963242962996)) (node (node (lf 9002857885867424759956) (lf 111062486679626) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 122610177917086) (lf 109964048818248) (lf 15033958496)))) (node (node (node (node (lf 1138823) (lf 1008916274808094792) (lf 1138823) (lf 1138823)) (node (lf 16711622837) (lf 111060070252570) (lf 16711622837) (lf 16711622837)) (lf 57731139018789) (lf 13422878792)) (node (node (lf 46731190542357) (lf 9150666041026793046100) (lf 46731190542357) (lf 46731190542357)) (node (lf 97926681115943860034904068) (lf 101166210678822) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 16175169712) (lf 1117002666804314136)) (node (node (lf 1351717) (lf 137999850471462) (lf 1351717) (lf 1351717)) (lf 981896882577490058) (lf 3277079) (lf 1035913683316555804)) (node (node (lf 103915460010125) (lf 134703329181764) (lf 103915460010125) (lf 103915460010125)) (lf 66526426882121) (lf 981870490002604060) (lf 12080300084))) (node (node (node (lf 13221568645) (lf 954875278302806092) (lf 13221568645) (lf 13221568645)) (node (lf 12685107373) (lf 999917873928061016) (lf 12685107373) (lf 12685107373)) (lf 1108016365720846534) (lf 1008926172627337306)) (node (node (lf 152833727062034) (lf 15435874390) (lf 152833727062034) (lf 152833727062034)) (node (lf 8412670172896167502018) (lf 999910179762585674) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 2023603) (lf 125351037157400)) (node (node (lf 125906229436549) (lf 16442785896) (lf 125906229436549) (lf 125906229436549)) (lf 14966972615) (lf 3309887) (lf 9150539918246993887276)) (node (node (lf 12953460911) (lf 1130511271360757822) (lf 12953460911) (lf 12953460911)) (lf 136904298930389) (lf 105565197000756) (lf 1116991671688314932))) (node (node (node (lf 1663115) (lf 126457528238156) (lf 1663115) (lf 1663115)) (node (lf 106115691421857) (lf 828753600967917590) (lf 106115691421857) (lf 106115691421857)) (lf 13282196226605860044872) (lf 136348770959466)) (node (node (lf 103914654638221) (lf 9150612004428334268512) (lf 103914654638221) (lf 103914654638221)) (node (lf 8486430125394151096454) (lf 1071967774337515594) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16712130791) (lf 126450951569432)) (node (node (lf 12416508041) (lf 134700107366420) (lf 12416508041) (lf 12416508041)) (lf 14698569923) (lf 3211615) (lf 136350985551916)) (node (node (lf 12550824099) (lf 909808497716707348) (lf 12550824099) (lf 12550824099)) (lf 137453853434058) (lf 105565599653946) (lf 9150611983537613340730))) (node (node (node (lf 1695903) (lf 8412724220483030745172) (lf 1695903) (lf 1695903)) (node (lf 15235326147) (lf 12349341800) (lf 15235326147) (lf 15235326147)) (lf 201218144985190) (lf 98961818288152)) (node (node (lf 123708011454621) (lf 136354743648356) (lf 123708011454621) (lf 123708011454621)) (lf 119310502109321) (lf 2056381) (lf 12886179868)) (node (node (lf 6862972516324592599178) (lf 138003608764510) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1098995421161226388) (lf 9060401176) (lf 954862082821095476)) (node (node (lf 12819308711) (lf 122058139828318) (lf 12819308711) (lf 12819308711)) (lf 123710025179297) (lf 125357211607140) (lf 16644571256)))) (node (node (node (node (lf 1335435) (lf 8855464086054305038408) (lf 1335435) (lf 1335435)) (node (lf 12953526453) (lf 101166210973734) (lf 12953526453) (lf 12953526453)) (lf 57181383196708) (lf 13691347020)) (node (node (lf 99516339626131) (lf 1035947767908483158) (lf 99516339626131) (lf 99516339626131)) (node (lf 117111747289283) (lf 909828291207708714) (lf 117111747289283) (lf 117111747289283)) (lf 811091) (lf 1035940071326973976)) (node (node (lf 12148056227) (lf 16845766792) (lf 12148056227) (lf 12148056227)) (lf 5167988804) (lf 3277083) (lf 1116978477548781596)) (node (node (lf 8707709976289488486540) (lf 138003608895582) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 66526963769429) (lf 85771235967004) (lf 119858847760436))) (node (node (node (lf 11074183301) (lf 13690912844) (lf 11074183301) (lf 11074183301)) (node (lf 12953559197) (lf 828752501322055700) (lf 12953559197) (lf 12953559197)) (lf 1108016365720617126) (lf 1080983766665396314)) (node (node (lf 10671546515) (lf 1117024657037197398) (lf 10671546515) (lf 10671546515)) (node (lf 8412670172895966150788) (lf 972881985465417790) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 1859795) (lf 704536)) (node (node (lf 19730841639) (lf 16845635724) (lf 19730841639) (lf 19730841639)) (lf 6510190665) (lf 3227973) (lf 11543429164)) (node (node (lf 132504104607917) (lf 134703462809670) (lf 132504104607917) (lf 132504104607917)) (lf 123159866671304) (lf 954862086377865268) (lf 136351522422836))) (node (node (node (lf 774704907278172292) (lf 136353133035596) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 106115557105825) (lf 101165136936982) (lf 106115557105825) (lf 106115557105825)) (lf 60480320782378) (lf 16644104312)) (node (node (lf 103364831715468) (lf 1117015860944126048) (lf 103364831715468) (lf 103364831715468)) (node (lf 1646665) (lf 122058139566174) (lf 1646665) (lf 1646665)) (lf 66528373178456) (lf 131948912394264)) (node (node (lf 12416589961) (lf 137999715434522) (lf 12416589961) (lf 12416589961)) (lf 48933972254741) (lf 3285391) (lf 12886376500)) (node (node (lf 3557179428) (lf 108862389682246) (lf 3557179428) (lf 3557179428)) (lf 53332690034775) (lf 102263910219834) (lf 12483117114))) (node (node (node (lf 1543675923) (lf 9150593983432754987092) (lf 1543675923) (lf 1543675923)) (node (lf 14161633475) (lf 999900283352629284) (lf 14161633475) (lf 14161633475)) (lf 131957436235950) (lf 98963160465432)) (node (node (lf 123158188531868) (lf 136354877866086) (lf 123158188531868) (lf 123158188531868)) (lf 118760746303624) (lf 137455329968316) (lf 918820093004709916)) (node (node (lf 837765199679471754) (lf 134701181108260) (lf 837765199679471754) (lf 837765199679471754)) (lf 48934106488855) (lf 125353654517784) (lf 8486457135990288580660)) (node (node (lf 12819161239) (lf 891820487486259268) (lf 12819161239) (lf 12819161239)) (lf 123709958062240) (lf 918844284206678088) (lf 112163608428616))))) (node (node (node (node (node (lf 548869) (lf 1008916274136924232) (lf 548869) (lf 548869)) (node (lf 1107989974287270054) (lf 972888579313958986) (lf 1107989974287270054) (lf 1107989974287270054)) (lf 15504023779) (lf 981894678989979720)) (node (node (lf 14161191059) (lf 125358553464916) (lf 14161191059) (lf 14161191059)) (node (lf 55530505183301) (lf 909823892892762150) (lf 55530505183301) (lf 55530505183301)) (lf 7584211049) (lf 1572888)) (node (node (lf 11476967587) (lf 16442818696) (lf 11476967587) (lf 11476967587)) (lf 113813212455107) (lf 3260675) (lf 85769021210652)) (node (node (lf 97318390292621) (lf 134701315325990) (lf 97318390292621) (lf 97318390292621)) (lf 53332287348821) (lf 1138712) (lf 981883680853770292))) (node (node (node (lf 7158066364012550996100) (lf 9150620998433449492552) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 34638576050203) (lf 111063023583306) (lf 34638576050203) (lf 34638576050203)) (lf 9003074083391570215076) (lf 1080980468130512980)) (node (node (lf 117110136348821) (lf 1080987063388209238) (lf 117110136348821) (lf 117110136348821)) (node (lf 125908377215173) (lf 8781541985277836836906) (lf 125908377215173) (lf 125908377215173)) (lf 2056437) (lf 1026937269984591896)) (node (node (lf 11611185285) (lf 134703463071814) (lf 11611185285) (lf 11611185285)) (lf 112713499443340) (lf 3260711) (lf 9150422824656682041388)) (node (node (lf 12819243183) (lf 134703731900490) (lf 12819243183) (lf 12819243183)) (lf 66526963769417) (lf 105564660129836) (lf 1026919678201331764))) (node (node (node (lf 1237127) (lf 123158993305676) (lf 1237127) (lf 1237127)) (node (lf 12953575611) (lf 855785094202769428) (lf 12953575611) (lf 12953575611)) (lf 66528037642343) (lf 1080987065200279648)) (node (node (lf 1270046982634954770) (lf 125358956118106) (lf 1270046982634954770) (lf 1270046982634954770)) (node (lf 1468229558448218178) (lf 909835988728627270) (lf 1468229558448218178) (lf 1468229558448218178)) (lf 2007269) (lf 1035951066443415576)) (node (node (lf 1892519) (lf 16442818664) (lf 1892519) (lf 1892519)) (lf 1728595) (lf 3260743) (lf 9150611975841031946284)) (node (node (lf 1482931) (lf 81373256810516) (lf 1482931) (lf 1482931)) (lf 1794139) (lf 1026919680415924276) (lf 8265096210403906191418))) (node (node (node (lf 1302667) (lf 1080980466318360660) (lf 1302667) (lf 1302667)) (node (lf 869298094524989600) (lf 111062486171674) (lf 869298094524989600) (lf 869298094524989600)) (lf 15906676941) (lf 954857684640038936)) (node (node (lf 14966595743) (lf 8855473108646722584676) (lf 14966595743) (lf 14966595743)) (node (lf 5973286981) (lf 1071975465952804952) (lf 5973286981) (lf 5973286981)) (lf 136905708437688) (lf 16643981336)) (node (node (lf 101166882275464) (lf 138002265882650) (lf 101166882275464) (lf 101166882275464)) (lf 119311307530437) (lf 85771235328024) (lf 8265042163909842763828)) (node (node (lf 101716973625493) (lf 909818393321357350) (lf 101716973625493) (lf 101716973625493)) (lf 123160269373598) (lf 102263910383674) (lf 14228652116)))) (node (node (node (node (lf 1204357) (lf 1117002666804428872) (lf 1204357) (lf 1204357)) (node (lf 1107989973884518550) (lf 909808497985142804) (lf 1107989973884518550) (lf 1107989973884518550)) (lf 15504007331) (lf 1035937874786959432)) (node (node (lf 1220629) (lf 1080980466318524500) (lf 1220629) (lf 1220629)) (node (lf 97926090784102505085681668) (lf 909828290939273254) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 132507124990128) (lf 1008916274136809496)) (node (node (lf 12013887651) (lf 16845635720) (lf 12013887651) (lf 12013887651)) (lf 8043708269824413548682) (lf 3326229) (lf 1026906484061798428)) (node (node (lf 97318390243469) (lf 16443179184) (lf 97318390243469) (lf 97318390243469)) (lf 53332287348809) (lf 918820095219302428) (lf 98963160743988))) (node (node (node (lf 9463472261) (lf 9150666034429723279432) (lf 9463472261) (lf 9463472261)) (node (lf 1126003273486450858) (lf 130854232883310) (lf 1126003273486450858) (lf 1126003273486450858)) (lf 61029942616103) (lf 131950724382806)) (node (node (lf 954862087519248530) (lf 15301640278) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 117111747289221) (lf 130854233178222) (lf 117111747289221) (lf 117111747289221)) (lf 2056439) (lf 1117009263874179096)) (node (node (lf 15369281669) (lf 134704671031384) (lf 15369281669) (lf 15369281669)) (lf 13893198023) (lf 3260715) (lf 918828889097732140)) (node (node (lf 16040452267) (lf 16443179112) (lf 16040452267) (lf 16040452267)) (lf 103971162662587912732344344) (lf 94567328989228) (lf 8855473082258443518004))) (node (node (node (lf 109960357789828) (lf 125358016593996) (lf 109960357789828) (lf 109960357789828)) (node (lf 12819325087) (lf 972878684514615316) (lf 12819325087) (lf 12819325087)) (lf 62129454227529) (lf 126453166194790)) (node (node (lf 237588) (lf 131956025983066) (lf 237588) (lf 237588)) (node (lf 127007083520195) (lf 1071965575314260038) (lf 127007083520195) (lf 127007083520195)) (lf 8121147495) (lf 1080989262411497496)) (node (node (lf 11208532105) (lf 134702523645972) (lf 11208532105) (lf 11208532105)) (lf 14698586323) (lf 3342673) (lf 1116987273641803820)) (node (node (lf 1532083) (lf 118756652154968) (lf 1532083) (lf 1532083)) (lf 51683154083866) (lf 1080962875944468532) (lf 8486484160886587736122))) (node (node (node (lf 1433735) (lf 981901274113589332) (lf 1433735) (lf 1433735)) (node (lf 13356277955) (lf 101166211137574) (lf 13356277955) (lf 13356277955)) (lf 1957999) (lf 11543085080)) (node (node (lf 106113677910173) (lf 15301689444) (lf 106113677910173) (lf 106113677910173)) (lf 119310502125765) (lf 2056411) (lf 810733701947621404)) (node (node (lf 1342130966025822242) (lf 138001461280830) (lf 1342130966025822242) (lf 1342130966025822242)) (lf 1098997070630109380) (lf 109960491499544) (lf 918833287144243252)) (node (node (lf 9002839869819446395028) (lf 108864000294982) (lf 9002839869819446395028) (lf 9002839869819446395028)) (lf 1843297) (lf 112163072073804) (lf 1117018064799334500)))) (node (node (node (node (lf 1335431) (lf 9150593976835685220424) (lf 1335431) (lf 1335431)) (node (lf 1581241) (lf 93469226926122) (lf 1581241) (lf 1581241)) (lf 57181383442500) (lf 1008918476045942860)) (node (node (lf 46732801155093) (lf 131955623329876) (lf 46732801155093) (lf 46732801155093)) (node (lf 112713432342723) (lf 1071957877524906022) (lf 112713432342723) (lf 112713432342723)) (lf 974947) (lf 13422362648)) (node (node (lf 55528894341157) (lf 134701584023594) (lf 55528894341157) (lf 55528894341157)) (lf 981897982089117834) (lf 3293463) (lf 9150620974244193681436)) (node (node (lf 6936768500368374268044) (lf 134703463399494) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 48934106505241) (lf 1008892087766876188) (lf 8412697181293080428596))) (node (node (node (lf 10000375941) (lf 9150539935839179931724) (lf 10000375941) (lf 10000375941)) (node (lf 12685107357) (lf 130851279847528) (lf 12685107357) (lf 12685107357)) (lf 1108016365720846502) (lf 1026940571136852058)) (node (node (lf 1252047977019793426) (lf 131948912394326) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 7822338331541218279556) (lf 111062486417482) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2056419) (lf 126450683002904)) (node (node (lf 8412526040113556504708) (lf 16845439080) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 16040714439) (lf 3350935) (lf 116559775957036)) (node (node (lf 16174686383) (lf 1130512370872401982) (lf 16174686383) (lf 16174686383)) (lf 136903762026697) (lf 900818890849321012) (lf 12080463924))) (node (node (node (lf 95118293049477) (lf 13691076684) (lf 95118293049477) (lf 95118293049477)) (node (lf 106115691389089) (lf 7453232285785140805654) (lf 106115691389089) (lf 106115691389089)) (lf 61030076604459) (lf 1138794)) (node (node (lf 103914386137229) (lf 125359358771296) (lf 103914386137229) (lf 103914386137229)) (node (lf 1035937878814244998) (lf 999917876880851032) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 2040055) (lf 1080990361923141656)) (node (node (lf 12416589989) (lf 137998642249748) (lf 12416589989) (lf 12416589989)) (lf 14698569875) (lf 3318163) (lf 8412553066105004310580)) (node (node (lf 12550824083) (lf 909809597228335126) (lf 12550824083) (lf 12550824083)) (lf 137453652033738) (lf 900822189384204346) (lf 125356808634426))) (node (node (node (lf 1695919) (lf 8486511196778003169364) (lf 1695919) (lf 1695919)) (node (lf 13624729795) (lf 828753601907441700) (lf 13624729795) (lf 13624729795)) (lf 132507192058063) (lf 1008905279020367896)) (node (node (lf 105563922088092) (lf 15435907174) (lf 105563922088092) (lf 105563922088092)) (lf 118760746303684) (lf 2007277) (lf 8486403079600620503068)) (node (node (lf 783720904639398026) (lf 16442982504) (lf 783720904639398026) (lf 783720904639398026)) (lf 1098997070629994644) (lf 9328836632) (lf 8043735278220454035508)) (node (node (lf 12819308695) (lf 12349145192) (lf 12819308695) (lf 12819308695)) (lf 15101313240) (lf 126456723234918) (lf 918844280918343752)))) (node (node (node (node (lf 1597579) (lf 9150611991234194735176) (lf 1597579) (lf 1597579)) (node (lf 136902151184565) (lf 909820592613048362) (lf 136902151184565) (lf 136902151184565)) (lf 130307497435301) (lf 116557292945492)) (node (node (lf 117108525670547) (lf 1080983764853276758) (lf 117108525670547) (lf 117108525670547)) (node (lf 125907840311491) (lf 972878685991010346) (lf 125907840311491) (lf 125907840311491)) (lf 811059) (lf 1117004865827602456)) (node (node (lf 15369281699) (lf 16443179144) (lf 15369281699) (lf 15369281699)) (lf 112713566560397) (lf 3293467) (lf 10469851164)) (node (node (lf 8707709974640019669132) (lf 16443113576) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 53332287332377) (lf 1080949681804935196) (lf 1008905279691817012))) (node (node (node (lf 13221666949) (lf 9150566957436944203852) (lf 13221666949) (lf 13221666949)) (node (lf 12685058221) (lf 828753600833699860) (lf 12685058221) (lf 12685058221)) (lf 9076870067985174806694) (lf 1117012563684425818)) (node (node (lf 86871553228934) (lf 16107044950) (lf 86871553228934) (lf 86871553228934)) (node (lf 8412670172896167501956) (lf 104465953521726) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 1859763) (lf 1035947767908483096)) (node (node (lf 1368227) (lf 16443113612) (lf 1368227) (lf 1368227)) (lf 7583932489) (lf 3260741) (lf 119858310889516)) (node (node (lf 16174817457) (lf 1103512763877933126) (lf 16174817457) (lf 16174817457)) (lf 136354476007636) (lf 981883684142137396) (lf 7822320309438543102010))) (node (node (node (lf 918820095354028164) (lf 1008922871206690900) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 106115288670369) (lf 7453376400973216923670) (lf 106115288670369) (lf 106115288670369)) (lf 58830449360938) (lf 16644137080)) (node (node (lf 103364630315148) (lf 15033253984) (lf 103364630315148) (lf 103364630315148)) (node (lf 4899528773) (lf 1071978769453793374) (lf 4899528773) (lf 4899528773)) (lf 8121139304) (lf 136347495776280)) (node (node (lf 828759099600830600) (lf 138000118136858) (lf 828759099600830600) (lf 828759099600830600)) (lf 48384216547396) (lf 3309935) (lf 7527172400960118521908)) (node (node (lf 3557179412) (lf 111061412937802) (lf 3557179412) (lf 3557179412)) (lf 1576312652513886294) (lf 981886982677020730) (lf 9150666026733141884986))) (node (node (node (lf 1812111379) (lf 123159530176596) (lf 1812111379) (lf 1812111379)) (node (lf 15235375299) (lf 101166076461092) (lf 15235375299) (lf 15235375299)) (lf 131957436039342) (lf 1080962874132037656)) (node (node (lf 2617548835) (lf 1117024657037197418) (lf 2617548835) (lf 2617548835)) (lf 118760746287240) (lf 3162371) (lf 9150503880653881835548)) (node (node (lf 1417261) (lf 138000521805862) (lf 1417261) (lf 1417261)) (lf 52232641470487) (lf 126453166161944) (lf 954862084163272756)) (node (node (lf 16577454247) (lf 972885280779075652) (lf 16577454247) (lf 16577454247)) (lf 15101264032) (lf 954873081225707592) (lf 954873077937373256))))) (node (node (node (node (node (lf 1161964990027153412) (lf 1026930672914841672) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 1107989974287270038) (lf 118756383457368) (lf 1107989974287270038) (lf 1107989974287270038)) (lf 15369789635) (lf 981894679258415176)) (node (node (lf 12013723795) (lf 8855473099850629562452) (lf 12013723795) (lf 12013723795)) (node (lf 55531042054213) (lf 855785095410728998) (lf 55531042054213) (lf 55531042054213)) (lf 7584202856) (lf 918844280247222296)) (node (node (lf 12013838499) (lf 16845471880) (lf 12013838499) (lf 12013838499)) (lf 120410416455883) (lf 3326211) (lf 981870487788011548)) (node (node (lf 95119232770189) (lf 1103512761730449446) (lf 95119232770189) (lf 95119232770189)) (lf 48934106603593) (lf 774704907143184412) (lf 1008905279020646452))) (node (node (node (lf 2483200005) (lf 126457259802696) (lf 2483200005) (lf 2483200005)) (node (lf 32438948806682) (lf 118759604977752) (lf 32438948806682) (lf 32438948806682)) (lf 1099008066820014244) (lf 14228217940)) (node (node (lf 117110136283269) (lf 1117015860944044118) (lf 117110136283269) (lf 117110136283269)) (node (lf 117111478853765) (lf 111063023878218) (lf 117111478853765) (lf 117111478853765)) (lf 2007267) (lf 1035944469373550616)) (node (node (lf 15369347237) (lf 138001997955142) (lf 15369347237) (lf 15369347237)) (lf 129756131049612) (lf 3309863) (lf 1035933478955040812)) (node (node (lf 16040468655) (lf 138002266783818) (lf 16040468655) (lf 16040468655)) (lf 53332287234073) (lf 954857688331354156) (lf 8855464075059188760628))) (node (node (node (lf 1368199) (lf 8486529206778466173004) (lf 1368199) (lf 1368199)) (node (lf 12953575599) (lf 882806691967041556) (lf 12953575599) (lf 12953575599)) (lf 62129454243913) (lf 1117015861950873696)) (node (node (lf 1270064574820999186) (lf 126458467762266) (lf 1270064574820999186) (lf 1270064574820999186)) (node (lf 1468229559387750471) (lf 972886383511928902) (lf 1468229559387750471) (lf 1468229559387750471)) (lf 2007253) (lf 1117015860944044056)) (node (node (lf 15503515811) (lf 1103472078591655956) (lf 15503515811) (lf 15503515811)) (lf 5839167571) (lf 3293511) (lf 125355869110316)) (node (node (lf 12550840499) (lf 107761535877188) (lf 12550840499) (lf 12550840499)) (lf 52232909840411) (lf 1035926879670681652) (lf 9150539925943575281722))) (node (node (node (lf 1433739) (lf 1117009263874195540) (lf 1433739) (lf 1433739)) (node (lf 4765294659) (lf 111063023042586) (lf 4765294659) (lf 4765294659)) (lf 15906676909) (lf 94563771711512)) (node (node (lf 12819095703) (lf 9150621013826612281444) (lf 12819095703) (lf 12819095703)) (node (lf 7047028805) (lf 1071978764487688286) (lf 7047028805) (lf 7047028805)) (lf 1121531563521802424) (lf 774704904928591900)) (node (node (lf 101166882259080) (lf 16845176858) (lf 101166882259080) (lf 101166882259080)) (lf 119311307530389) (lf 98965375057944) (lf 8486403092794760036404)) (node (node (lf 103915996881045) (lf 909820592344612906) (lf 103915996881045) (lf 103915996881045)) (lf 1008928926708908190) (lf 1080966174479351866) (lf 1572950)))) (node (node (node (node (lf 1335429) (lf 13422477384) (lf 1335429) (lf 1335429)) (node (lf 12953526453) (lf 10738565146) (lf 12953526453) (lf 12953526453)) (lf 1035953273856082082) (lf 109960223342664)) (node (node (lf 46732801122323) (lf 1117009263874359380) (lf 46732801122323) (lf 46732801122323)) (node (lf 97926681079912863791333380) (lf 972878685722574886) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 132507124990128) (lf 1026930672914726936)) (node (node (lf 15235113123) (lf 134701181370404) (lf 15235113123) (lf 15235113123)) (lf 927853687049044106) (lf 3162391) (lf 9150611967044938924060)) (node (node (lf 103915728511117) (lf 16845832368) (lf 103915728511117) (lf 103915728511117)) (lf 66526963769431) (lf 954848892238331932) (lf 1080962874132316212))) (node (node (node (lf 10000343173) (lf 131954818023496) (lf 10000343173) (lf 10000343173)) (node (lf 12953559227) (lf 909831587729326142) (lf 12953559227) (lf 12953559227)) (lf 57731273252903) (lf 1106006)) (node (node (lf 954862087049461892) (lf 126450951569494) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 125907840311429) (lf 909831590145245246) (lf 125907840311429) (lf 125907840311429)) (lf 2023651) (lf 14227767320)) (node (node (lf 125906229502117) (lf 138003205914712) (lf 125906229502117) (lf 125906229502117)) (lf 14966972619) (lf 3244351) (lf 112161729380396)) (node (node (lf 16040452263) (lf 134706147819630) (lf 16040452263) (lf 16040452263)) (lf 103972048137830297449857048) (lf 1080958477897957420) (lf 9150620987438333214772))) (node (node (node (lf 1155211) (lf 8855473095452583051340) (lf 1155211) (lf 1155211)) (node (lf 864796144299262110) (lf 101165002719252) (lf 864796144299262110) (lf 864796144299262110)) (lf 66527500738633) (lf 15436177510)) (node (node (lf 88521223348365) (lf 136354072559706) (lf 88521223348365) (lf 88521223348365)) (node (lf 127007486189767) (lf 972888582535184458) (lf 127007486189767) (lf 127007486189767)) (lf 8121147479) (lf 1117018059967332376)) (node (node (lf 12416589991) (lf 1103489670777962516) (lf 12416589991) (lf 12416589991)) (lf 14295916739) (lf 3178841) (lf 11543593004)) (node (node (lf 1466531) (lf 9396355176) (lf 1466531) (lf 1466531)) (lf 50033282596890) (lf 1116991672963498036) (lf 981886980462428218))) (node (node (node (lf 1695879) (lf 9150566961834990714964) (lf 1695879) (lf 1695879)) (node (lf 13624713411) (lf 111062486876234) (lf 13624713411) (lf 13624713411)) (lf 62129856929895) (lf 900818886352863256)) (node (node (lf 123705863954589) (lf 9150666049822886068324) (lf 123705863954589) (lf 123705863954589)) (lf 110514274869385) (lf 2056379) (lf 9150395794262824747036)) (node (node (lf 1342130966965346338) (lf 134703329050692) (lf 1342130966965346338) (lf 1342130966965346338)) (lf 1098997070630109332) (lf 112159514787864) (lf 9150503893848021368884)) (node (node (lf 9002857884217955877012) (lf 111063023550538) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 6510338137) (lf 116561118584916) (lf 15436611686)))) (node (node (node (node (lf 1597575) (lf 123158724870216) (lf 1597575) (lf 1597575)) (node (lf 16711688377) (lf 111061412970570) (lf 16711688377) (lf 16711688377)) (lf 57181383442468) (lf 112159515033676)) (node (node (lf 46732801187861) (lf 136353669906516) (lf 46732801187861) (lf 46732801187861)) (node (lf 117111478853827) (lf 101166882308138) (lf 117111478853827) (lf 117111478853827)) (lf 974931) (lf 112155958018072)) (node (node (lf 10773348923200854310916) (lf 138000118906922) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1679437) (lf 3162395) (lf 126454307012636)) (node (node (lf 8707709976289488486564) (lf 138002266718282) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 66526426882073) (lf 1026906486276390940) (lf 981883681927544884))) (node (node (node (lf 11074117765) (lf 116561923440716) (lf 11074117765) (lf 11074117765)) (node (lf 12953559221) (lf 101165002080276) (lf 12953559221) (lf 12953559221)) (lf 1071983720075411622) (lf 1035947770391609434)) (node (node (lf 1252047977019793426) (lf 136347495776342) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 8412634141899923931268) (lf 1071967773800644682) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2056403) (lf 131948912230424)) (node (node (lf 19730325538) (lf 134706147426414) (lf 19730325538) (lf 19730325538)) (lf 16040845519) (lf 3178821) (lf 1035922479141011500)) (node (node (lf 12953460909) (lf 1103490773510832196) (lf 12953460909) (lf 12953460909)) (lf 136904298930377) (lf 918833289358835764) (lf 9150666023434607001652))) (node (node (node (lf 112710479093893) (lf 9150666036628746534988) (lf 112710479093893) (lf 112710479093893)) (node (lf 106115691323553) (lf 909823891819020310) (lf 106115691323553) (lf 106115691323553)) (lf 60480320979018) (lf 1117024658312331376)) (node (node (lf 87971467526284) (lf 126458870415456) (lf 87971467526284) (lf 87971467526284)) (node (lf 1035941177416278150) (lf 118759604682840) (lf 1035941177416278150) (lf 1035941177416278150)) (lf 2023655) (lf 1117019159478976536)) (node (node (lf 11879620745) (lf 134700241584150) (lf 11879620745) (lf 11879620745)) (lf 981901281160872082) (lf 3309929) (lf 837768493851426868)) (node (node (lf 1482805) (lf 111059801817114) (lf 1482805) (lf 1482805)) (lf 1126021967331868874) (lf 918836587893719098) (lf 1035930175990972474))) (node (node (node (lf 927837191354269830) (lf 1008922871877861460) (lf 927837191354269830) (lf 927837191354269830)) (node (lf 14161600707) (lf 7453250307880231714852) (lf 14161600707) (lf 14161600707)) (lf 132507192058031) (lf 1026919677798285336)) (node (node (lf 123156108132508) (lf 9150666050922397696102) (lf 123156108132508) (lf 123156108132508)) (lf 110514207752328) (lf 2007229) (lf 109961632350236)) (node (node (lf 837765199746654346) (lf 138004682506350) (lf 837765199746654346) (lf 837765199746654346)) (lf 52232775721031) (lf 119856096296984) (lf 8265096207105371308084)) (node (node (lf 16577405079) (lf 130854232850542) (lf 16577405079) (lf 16577405079)) (lf 123709958062240) (lf 12886040682) (lf 8412634141893413404744)))) (node (node (node (node (lf 1335443) (lf 125357748158536) (lf 1335443) (lf 1335443)) (node (lf 16711622837) (lf 111062486712394) (lf 16711622837) (lf 16711622837)) (lf 1099008066820260036) (lf 116557561380948)) (node (node (lf 117110136283283) (lf 1026943867054456918) (lf 117110136283283) (lf 117110136283283)) (node (lf 125908377182403) (lf 101166479114282) (lf 125908377182403) (lf 125908377182403)) (lf 679987) (lf 13690830872)) (node (node (lf 125905692565667) (lf 16845832328) (lf 125905692565667) (lf 125905692565667)) (lf 130305886871693) (lf 3178789) (lf 9150666010240467468316)) (node (node (lf 8707709976289488437388) (lf 16845766760) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 66526426865737) (lf 10470121500) (lf 9150593965840568942644))) (node (node (node (lf 13221798021) (lf 119860458373196) (lf 13221798021) (lf 13221798021)) (node (lf 12685058205) (lf 828755799856988180) (lf 12685058205) (lf 12685058205)) (lf 62129454243941) (lf 1026943869671735392)) (node (node (lf 48929945346069) (lf 16643981398) (lf 48929945346069) (lf 48929945346069)) (node (lf 1630279) (lf 999906881764573252) (lf 1630279) (lf 1630279)) (lf 1728691) (lf 1117012562409111576)) (node (node (lf 15503515811) (lf 16845766796) (lf 15503515811) (lf 15503515811)) (lf 7584096333) (lf 3342661) (lf 1008900881645305900)) (node (node (lf 1080969475564880044) (lf 134704670769240) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 136354006204616) (lf 1008905281637974068) (lf 8265042167208377647162))) (node (node (node (lf 918828891447050372) (lf 1026937269984608340) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 869299194305118384) (lf 93469226123290) (lf 869299194305118384) (lf 869299194305118384)) (lf 16175177957) (lf 918820090991050776)) (node (node (lf 846764701413179532) (lf 9150666047623862812768) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 48933166964805) (lf 130854232637544) (lf 48933166964805) (lf 48933166964805)) (lf 8121139288) (lf 868376)) (node (node (lf 101166882275492) (lf 16845766682) (lf 101166882275492) (lf 101166882275492)) (lf 48384216547348) (lf 3252619) (lf 7822320306140008218676)) (node (node (lf 29140413874196) (lf 118757994332248) (lf 29140413874196) (lf 29140413874196)) (lf 123710025195727) (lf 1008908580441292858) (lf 136351925076026))) (node (node (node (lf 1812127763) (lf 8486529211176512684116) (lf 1812127763) (lf 1812127763)) (node (lf 8338874188302428700867) (lf 1071957877390688292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 1080995317645164718) (lf 1116991671687872536)) (node (node (lf 2885984291) (lf 16107044970) (lf 2885984291) (lf 2885984291)) (lf 1663051) (lf 3195139) (lf 9150539909450900865052)) (node (node (lf 368676) (lf 134702523793446) (lf 368676) (lf 368676)) (lf 52232641372183) (lf 9329000472) (lf 8855392017465150701620)) (node (node (lf 16577454231) (lf 107761267179588) (lf 16577454231) (lf 16577454231)) (lf 6913040483) (lf 954873081494143048) (lf 8265096218100487585864))))) (node (node (node (node (node (lf 1106053) (lf 1035937872303800392) (lf 1106053) (lf 1106053)) (node (lf 1107986675349635222) (lf 96766956503060) (lf 1107986675349635222) (lf 1107986675349635222)) (lf 15369789603) (lf 1008916276754251848)) (node (node (lf 14161207443) (lf 9150621005030519259220) (lf 14161207443) (lf 14161207443)) (node (lf 55531042086981) (lf 882806693175001126) (lf 55531042086981) (lf 55531042086981)) (lf 132507192107185) (lf 954873077803057176)) (node (node (lf 15235063971) (lf 16845439002) (lf 15235063971) (lf 15235063971)) (lf 120410282221763) (lf 3178773) (lf 1008892085552283676)) (node (node (lf 103915460059277) (lf 138000521838634) (lf 103915460059277) (lf 103915460059277)) (lf 66526426882133) (lf 810733704162213916) (lf 1026919677798563892))) (node (node (node (lf 4630683653) (lf 1080973869248757832) (lf 4630683653) (lf 4630683653)) (node (lf 1126004373065261234) (lf 122058139861086) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 1892455) (lf 123154631229526)) (node (node (lf 810733704834072708) (lf 15033172054) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 125907571875973) (lf 118759605272664) (lf 125907571875973) (lf 125907571875973)) (lf 2007251) (lf 116555346771992)) (node (node (lf 12148056197) (lf 134703731507274) (lf 12148056197) (lf 12148056197)) (lf 1062962225558880396) (lf 3326247) (lf 12886310956)) (node (node (lf 11745452199) (lf 134704671424600) (lf 11745452199) (lf 11745452199)) (lf 66526963769369) (lf 981879286095626284) (lf 9150611980239078457396))) (node (node (node (lf 1630343) (lf 8855464088253328293964) (lf 1630343) (lf 1630343)) (node (lf 12953575583) (lf 891813891221798932) (lf 12953575583) (lf 12953575583)) (lf 66527500755017) (lf 1117018061242564708)) (node (node (lf 1286173) (lf 14630600794) (lf 1286173) (lf 1286173)) (node (lf 1468229559387742274) (lf 999907981276201030) (lf 1468229559387742274) (lf 1468229559387742274)) (lf 2007221) (lf 15033171992)) (node (node (lf 11879637157) (lf 1103473178103300116) (lf 11879637157) (lf 11879637157)) (lf 6107603027) (lf 3195211) (lf 8855473077860397006892)) (node (node (lf 12148170915) (lf 108861047504966) (lf 12148170915) (lf 12148170915)) (lf 50033349713947) (lf 98965375500340) (lf 1035930175722405946))) (node (node (node (lf 1695883) (lf 14227783764) (lf 1695883) (lf 1695883)) (node (lf 5033730115) (lf 118759604551706) (lf 5033730115) (lf 5033730115)) (lf 15906480301) (lf 1035922479140667416)) (node (node (lf 14966579351) (lf 126459138850916) (lf 14966579351) (lf 14966579351)) (lf 57730333745221) (lf 1121531563521802424) (lf 94568469331996)) (node (node (lf 1400875) (lf 138004682096666) (lf 1400875) (lf 1400875)) (lf 117112149942421) (lf 102263909990424) (lf 9150485879449511854132)) (node (node (lf 9002857885867424759972) (lf 108863463424070) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 123160269275294) (lf 1116994971498381370) (lf 14631305306)))) (node (node (node (node (lf 1597573) (lf 119860189937736) (lf 1597573) (lf 1597573)) (node (lf 1515701) (lf 93467883946010) (lf 1515701) (lf 1515701)) (lf 1876069) (lf 1117002667811340360)) (node (node (lf 29139004497941) (lf 14227947604) (lf 29139004497941) (lf 29139004497941)) (node (lf 97926681115941660810297348) (lf 999900283486847014) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 16175186096) (lf 1035937872303685656)) (node (node (lf 8338730055520019054755) (lf 134701315588134) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 981897982156300426) (lf 3211543) (lf 125354795368476)) (node (node (lf 130304007577741) (lf 138001461411902) (lf 130304007577741) (lf 130304007577741)) (lf 53332287348761) (lf 85771235803164) (lf 1116991671688151092))) (node (node (node (lf 11074084997) (lf 136352864600136) (lf 11074084997) (lf 11074084997)) (node (lf 12685107381) (lf 972888579582394442) (lf 12685107381) (lf 12685107381)) (lf 61029808136231) (lf 1138774)) (node (node (lf 954862087519248516) (lf 1117019159478976598) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 125908377182341) (lf 909835988191756358) (lf 125908377182341) (lf 125908377182341)) (lf 2023635) (lf 123151745466392)) (node (node (lf 125905692565637) (lf 138003608567902) (lf 125905692565637) (lf 125905692565637)) (lf 16040714443) (lf 3277119) (lf 954857684774584364)) (node (node (lf 16040583343) (lf 138004682702958) (lf 16040583343) (lf 16040583343)) (lf 123709622493385) (lf 837768496066019380) (lf 126455917625396))) (node (node (node (lf 1400971) (lf 9150621000632472748108) (lf 1400971) (lf 1400971)) (node (lf 106115691421873) (lf 1071957876316946452) (lf 106115691421873) (lf 106115691421873)) (lf 66528037642313) (lf 131950724382826)) (node (node (lf 103914654638229) (lf 1026943867457142880) (lf 103914654638229) (lf 103914654638229)) (node (lf 927851487757353094) (lf 111063023288394) (lf 927851487757353094) (lf 927851487757353094)) (lf 7986798679) (lf 15301640216)) (node (node (lf 11879637129) (lf 1103490770289606676) (lf 11879637129) (lf 11879637129)) (lf 14295916691) (lf 3277145) (lf 9150666019036560490540)) (node (node (lf 1466515) (lf 101165002981396) (lf 1466515) (lf 1466515)) (lf 137453853434066) (lf 12080734260) (lf 119859250413626))) (node (node (node (lf 1433759) (lf 119860995244116) (lf 1433759) (lf 1433759)) (node (lf 14161584323) (lf 111063023747146) (lf 14161584323) (lf 14161584323)) (lf 1648379043718709350) (lf 954862082686615576)) (node (node (lf 123708011454623) (lf 131956697071716) (lf 123708011454623) (lf 123708011454623)) (lf 119310502125705) (lf 2056429) (lf 98966515908636)) (node (node (lf 102815948431523) (lf 138002266587210) (lf 102815948431523) (lf 102815948431523)) (lf 9002984002601856041108) (lf 116557561364504) (lf 112162266251316)) (node (node (lf 9002857885867424645268) (lf 118759604944984) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 6510329944) (lf 119859653468250) (lf 1117024661869101168)))) (node (node (node (node (lf 1204363) (lf 8486529204579442917448) (lf 1204363) (lf 1204363)) (node (lf 2039993) (lf 118757994365016) (lf 2039993) (lf 2039993)) (lf 55531914428452) (lf 1117004867103031372)) (node (node (lf 83418980732527781374738436) (lf 1008926169741606998) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 125907571876035) (lf 909823893161197610) (lf 125907571876035) (lf 125907571876035)) (lf 974899) (lf 1008918473160097816)) (node (node (lf 11611185315) (lf 16443113608) (lf 11611185315) (lf 11611185315)) (lf 5167996997) (lf 3195163) (lf 1080949679992946716)) (node (node (lf 8707655931444491223180) (lf 134704671359064) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 53332287332425) (lf 1035913685531148316) (lf 9150566944242804670516))) (node (node (node (lf 13221601413) (lf 1035940071327055948) (lf 13221601413) (lf 13221601413)) (node (lf 12953559213) (lf 1071944682177413140) (lf 12953559213) (lf 12953559213)) (lf 1108012517094375590) (lf 119856096428122)) (node (node (lf 152837887811602) (lf 868438) (lf 152837887811602) (lf 152837887811602)) (node (lf 8412670170696942895236) (lf 909831590682116158) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056371) (lf 136347495612440)) (node (node (lf 161635054706722) (lf 138004682309742) (lf 161635054706722) (lf 161635054706722)) (lf 1071978770998051014) (lf 3195205) (lf 94565114232876)) (node (node (lf 16174686381) (lf 134703328591940) (lf 16174686381) (lf 16174686381)) (lf 1117015867454554312) (lf 954862086109429812) (lf 131953475846196))) (node (node (node (lf 112711552966797) (lf 131955086458956) (lf 112711552966797) (lf 112711552966797)) (node (lf 106115557171361) (lf 909828289865531414) (lf 106115557171361) (lf 106115557171361)) (lf 60480320978986) (lf 16107266160)) (node (node (lf 103364831715476) (lf 1080987063388291168) (lf 103364831715476) (lf 103364831715476)) (node (lf 1035941177349128326) (lf 1071975470918910040) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 2039929) (lf 15435874328)) (node (node (lf 12416491657) (lf 16845635610) (lf 12416491657) (lf 12416491657)) (lf 1744981) (lf 3244399) (lf 9150422829054728552500)) (node (node (lf 29140480991253) (lf 12349341832) (lf 29140480991253) (lf 29140480991253)) (lf 1826911) (lf 954865384912748602) (lf 8855473085556978401338))) (node (node (node (lf 1204243) (lf 8855446078252865290324) (lf 1204243) (lf 1204243)) (node (lf 15235342531) (lf 972878685588357156) (lf 15235342531) (lf 15235342531)) (lf 131957436235982) (lf 1035926877187244056)) (node (node (lf 123158188531870) (lf 131956831289446) (lf 123158188531870) (lf 123158188531870)) (lf 972888033719779464) (lf 1941693) (lf 8412634117704157593628)) (node (node (lf 837764100167843978) (lf 134701986906148) (lf 837764100167843978) (lf 837764100167843978)) (lf 52232775720983) (lf 123154631229464) (lf 8412670159695316156468)) (node (node (lf 12819259559) (lf 909831587460890686) (lf 12819259559) (lf 12819259559)) (lf 15101313184) (lf 131954281373808) (lf 9150503904843137646664)))) (node (node (node (node (lf 1597587) (lf 1035937872572366920) (lf 1597587) (lf 1597587)) (node (lf 16711688377) (lf 11812307048) (lf 16711688377) (lf 16711688377)) (lf 1099008066820260004) (lf 1026937272601968724)) (node (node (lf 99516339626117) (lf 1035951066443415638) (lf 99516339626117) (lf 99516339626117)) (node (lf 117111747322053) (lf 1071957877793341482) (lf 117111747322053) (lf 117111747322053)) (lf 64877763379250) (lf 116554004594712)) (node (node (lf 125906229436579) (lf 138001461084222) (lf 125906229436579) (lf 125906229436579)) (lf 130305886822541) (lf 3211559) (lf 136349911810076)) (node (node (lf 11879702699) (lf 138004682637422) (lf 11879702699) (lf 11879702699)) (lf 48933972287513) (lf 810742500255236140) (lf 123157382692916))) (node (node (node (lf 7231862348606289805445) (lf 1008918473831350348) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12684992669) (lf 101166882127892) (lf 12684992669) (lf 12684992669)) (lf 66527500755045) (lf 123154362876000)) (node (node (lf 5905784852) (lf 123159932829786) (lf 5905784852) (lf 5905784852)) (node (lf 56630687899719) (lf 107764488405060) (lf 56630687899719) (lf 56630687899719)) (lf 9224480056518695862450) (lf 14630469656)) (node (node (lf 1433767) (lf 138001461116990) (lf 1433767) (lf 1433767)) (lf 7584096329) (lf 3162439) (lf 8486529189186280128556)) (node (node (lf 1466419) (lf 134705073422430) (lf 1466419) (lf 1466419)) (lf 136354476007624) (lf 1008905281906409524) (lf 8486403096093294919738))) (node (node (node (lf 918828892453707914) (lf 1035944469373567060) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 869299194305118368) (lf 111061412429850) (lf 869299194305118368) (lf 869299194305118368)) (lf 16175177933) (lf 1116978477548142616)) (node (node (lf 10805829783) (lf 131956428636256) (lf 10805829783) (lf 10805829783)) (node (lf 5973286983) (lf 8191327255104513048646) (lf 5973286983) (lf 5973286983)) (lf 8121024600) (lf 1117024657037197336)) (node (node (lf 96768164659336) (lf 16845832218) (lf 96768164659336) (lf 96768164659336)) (lf 46734747664404) (lf 3187075) (lf 900818887292551220)) (node (node (lf 3557064724) (lf 10738532456) (lf 3557064724) (lf 3557064724)) (lf 123160269373646) (lf 1026922978950807610) (lf 1035937878343729224))) (node (node (node (lf 10134659219) (lf 8855464092651374805076) (lf 10134659219) (lf 10134659219)) (node (lf 1613893) (lf 828755801064947750) (lf 1613893) (lf 1613893)) (lf 131407076245678) (lf 12080021528)) (node (node (lf 2886000675) (lf 16643981418) (lf 2886000675) (lf 2886000675)) (lf 58829979623499) (lf 3219847) (lf 116558702215196)) (node (node (lf 97318390292645) (lf 138001058676774) (lf 97318390292645) (lf 97318390292645)) (lf 4353854988144777773078) (lf 131950724382744) (lf 9150539922645040398388)) (node (node (lf 16577257623) (lf 972886380290703430) (lf 16577257623) (lf 16577257623)) (lf 7181475939) (lf 109960223178824) (lf 9150539933640156676168))))))
set_option maxRecDepth 524288 in
private def p19858 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x88c28c80c2927303fc27fc22309fe05b249bc42d14b5244607183f101e90b5e02382d68abb038c1f445198a3205b2298c0e307cd14ae16783e68a3314ac28c452d8aa614c2290c241026a14842ae852c921724dc48589390aae12ac25b8207169e24442ab80e516a524462ab80e5122124e62ab8b4f127124de485891c8a2b157c28a490b8aae2d3c0ac890a925f054410548f7803e0ae22abc55711ee24bc0a8898c925f246447bc557029e23da48fc0df00e9245601082b891ef053448e455789462574251898f0946155c4cf84ef091a12cc255897b08662674215848311ed1f3e198843a8aaf128c27687cf009e06ac0bc8013123e245425b84ab0aad247e03a8333096612ac277849112d51f3e3e7807100de11ec2518b748f9f128c4ca84a316ee261c11187cf13312456251896892230104278852516b6035a2abc0df0415128e25b84ab0416128c06f895b1215151e1a48af68947128c5b6895b1209128e25b84ab0416151c2ab84a2920f06c403a47d5836601d22abc547122a256c27584b3095613b4488891f125224dc11184530f9a2bfc2ab843b0faa24922a3c915008606942a38b5f00ea155c4ad890709d613b457f8b81123d151e2a3895b120d151e19a893f0a8e256c497493f92b624a22a3c957122a151c2b0851f12b624fa4b5c43708f1256e25b84ab02b2080a49fc1351221151e1e28333066a019c2a3895b131226cc1348301062a0c5c49f89b10056017458481b507e603da4adc3c509d613b44ad891e92af255c48a896f16be155c4b5496f922a0cd44b5c96b12de25c44c4c2230f9f0f143e74915922a05644c44b6596ca11e2149c29305e91f3e27584ed0f9d2e0e2b08546861f01441874b818446176a5bfc33d11952df612d80f296f713ac189c05106252de602281a100e92d7e25984ab034a2d7a5bbc4eb066a0fa23eac42f0fa92db60cf8b6c92cf259c1894b7589de12424b3c01500e9256e11187ce8947128c4ad89668483088c120452f8ab214ba5b9c07f16dd2dc60d2847e96df010c07380ba8a73157429c4b6d809a13b40c1817496d706942444b67809e2d9a5b2c4b309562d925b4c1a304992d9e2768b668a571564295493d809a062c49e4b678212069c0bc4965868e0e841ae49598382076a47ec1c1044923ce57788b6894725744ac896516c2128c25b84b3095613bc276874d036e06d447e824d01ca2d9c479820692cb128c25b84b3095613bc3a681b711fa2d9c10188f3828e050c4b2841f11e610f44754b67894612cc2778153042e259420f88ff089223aa5b2c433086e0ccc23d495f828e080a4acc4a3096613bc4af895916ce083c5b24b6789e2128c25b84b309de079c5b2495f92be054c4ae4b658f66044c20f88ea829305241054b639692098a5b0c1af034606124adc95b08a6258a57fcaff120d2d7e21b847e96b3094c07945298382076227fc52909fe147c09a4b57805a000a49ec03500b105ae07f846f02d6147c3ebc5610a511d1e07882628aaf0cc45ac4525809a00ac02c45018a4a154c2a2446f81fe04da0c2c185123107c606680f2830b07c44ba893d16ae06144c6897b130e03fc27884ef09da12cc2558157091610cc4ce8195085604dc29085010aae120c3a3846f02d21f5a0c2c04d09da06a40ba8185049a084c0ae4b5d80ea005c05d4b5b80fe02ea5acc4eb07d107c60f8898c969301340668b488a1b157c2864b5781c225a25aac5590a312d4e0d184ed036a093228bc5610a2d14fe2af853e969f038427681a304aa09324bac9af169e25d45a8c4ed01c2094c1264b4f8346267a288c5110ab2148a284c5610a112d2e0278b4a962301445884b4d87fe11525a5c1a902e904d607f8134969300cc02c4b47896a128c151836a909f04a44274b4586620fa25a1c4ed035e11fc038824c968306ec2484b3f898a0a7c1b54b3d84fe0ca259dc4cb088e1362064c0c101912cde2638b369673134c271c4c1042a138a59bc1c303d12cd6074824d00e60f9a272c4d309c92cce26084e29663041c01143cb86920f2a272c4c1043e1392270c4c109c12cbe07883fa965b13b4113822903a205ca595c01d003e1032594c4b3094a2be2593c1a702e52c9623182a906412c8e005801f05650416082810316392c861138b1d009e040c0d4817287c30cc41f04b0184e62c0258fc051065609cc189484f898e086411a81e6909b01fc0534847908e213421e8449109d213642a843f1099211e4248847088621124ffc0b305c227fa115c4ed046208aa58ec4ed04552c6e11b84f8859f01c407a40b385d20b7c500404b808e0b3a001c04100950006001800105be0de416080b30a862c662ac8510962f08bc0e281e6962b019c0368022820f041408384be9627011c19582ce96230cb41894b0f81be03ca586c48909220694585c33500e90d56041835487c3038c1f044e789a2139a584c04105e2012a583c07f015113a61da84e8960b13042744b03834a11f2580c05106560c2a57fc929078a24ba1f1c4c7025210921efc3e300e20f7a57ec131023e008a57dc23f09f12be611c84f895ef0bfc1e44af5821205c2579c2ff08b12bc625a84a708ce13e2577c4cd11470e5426e487795de21dc1c388a295df0e341cc886295db0d341a7802295d71374574c49703b12b9e1ec83490791210619d833f1081) (ReplayFast.packedGroup 6 0xdc02e410b8216043425f4bb1830601725d7c0e100e92eb6071807485ab0ccc16a417f833e05fc0818170975700bc0014821889a112441048198886111c21f881897530ffc20b4ba797462c725d2c0390159025e01380969747013c0d48074974300f40114b9f88122e7626a84be973710a41614b99838608f40f44b97831e01725cac24304512e4e1a2838306b92e461fe8414971f06d41314b8d8242079a057c4d3166502ae057800b01552e2e13f835a971312e420e4b8786962cfa5c2c3dd06192e061a5836a96fb087458242bb88ba1242158c2b1001e0aea5bbc4b309f12dd601b831b16db09b41594b5f86960db25adc1c516392d661a5837096a7015c06d4b298376122a593c2a306e52c861f98b1781c62c32589c11b00452c2e11a84f89613070c0f54ab78552108a557c38107e52ab622484da95330e1c1ae4a6f81e2097a532c3a709b9296e0df81da94af101c0114a4989ee1222516c1bb04c528461ae8a03892a13724fbc0a106e127b620384050045279659e835a87ab0d2c1ea49db846213e24eac4cd09b927461fb89b181da01d24d1c38109b9258e05181ec92c30e1c26e49398252079a2aac4c909b914660da825c89ff0ffc22d446f868e0f32175c26b05d6012a13bc30f062609b419442598056016a0b5c4bf020e008c2028132816305ac0588a9913c907c612c81f0831b131427c416d894213e2058c0b113a205aa058c16b04ee02c44b1896113aa2ab450840b182d6268c13b816d031a03842ac80b084ef05b4532816b016209dc06f8255136109de0b68a2302d605b44f680b104ee031c28c427795062c3a0b6c9a301fe05ac13b80b103e6056427f40b182d6274405889a3127205aa058c0b102d627444d1816b0aaa11bc4f68a230056000c177816c8aab1554070815913ed155612d855513632c2407940b1934602c40b589b1127227464ed8a6e927327440c6825501c203cc0668a22831b27b40c680cd127228b24e8c1591252249c55789c8936326c44e88a49017a05645014a4982b2274a4e8c15913a1276e0ac89da8aab03fc2aa49b1959a292405e8a568aab096c07980c70aa9263e07280ba8947103425f425984b2096c5a480cd0066063c0c589b1098a2a92237c1a304aa038455980f282db03fc4c78ab708de088c0b6851e831b063449c8a5b145906360ac802d02aa063406984a31362131455645198a32268a13bc15913a909d613b8275097d2abe5578b488faf08f40f3416d8fae05b2556c0d3155a2d22058c0b113ca05ac0588a989563156c1594aa584b213e24c4c0d109f102c60b580b11561063612a818c8163268c0b580b11549063607081f081a70634069852481632624058815914452626058898902b229ba4c4c98904aa0384584c1a3156526260ac8525031e06344c44aff961a0fca552c9a302d62a944fbc0ff09fd14be29782408aab05644fb855513a12bd60e181e695870bbc0014a9982b22a6255ac0df16f902c605889d303e627b2559c24d04662872558c9d502b2299227fc4ff13ed2a9649c8aa48a332adc07f851900f62922557c18d155b063c27c4aa582b22ada541c1b50a49247e021891e93c701bc07949a39346278a536c45f09f1298e11180c294b7095452ac0e101e528760e58b1c93d308fc230819a9347268c54549b381d225c24d8c0a9015e02040f349a584ca0b024d1c15902d705ac552499f86620b5a4b8c1af161505ae50e816b13d114ce05a8b190a05149e135804a868309ac159420980420ad20cbc4c109f105ae1048a8314da00ac559800305b22a5c5318041009a0384129897101ee03341f581f31482295403d819702d611bc0bd85230a4e017458c8533062a0d042418ab5035e01d419a833315622abc05bc37d016d065e215842d156a065c557499d803a04ca04bc359012d266613582d6932b041c099498f959e10b4561498d84ca0b0a4c4c9a5134613e20cbc1af066601d20c9c19709ee064a4c3c29f064125ee11c80d68ac3034402c4511803a02140f48132826b0a842318b29083902c609a85110161157e13582b68ab709c413784be84130824541455980fe02ea0c8c0330321155603d851884132ab45318939152d080610084b10411140628082c28a9713b459044e9898213a227dc55f09f514ce299854a8a7b14cc29e45538aa6156a2a7c5530aa914de2ac854e89fb158427e45058ac214da002c5050009140e281800489fb13f400244fb89f60012058c07d016125c60708b5892df013c59344e78982139a185c05106150186026806080bb013402e441f8986107a0f5c4c703d507b626381ec861b0144186431180a20c420bcc04f02f105c6027817082e7013c0b94175809e05d24b5c04f15e905de0278176844f13b4113436d898a0db21e7c4eb079d0f4627583d087a713ac1e942d1808e0b4202dc04d00b50166026805880bf013402f40bb808602ea20ec4c30839109626184248843130c21044238986108a1b9c4c506e50dbe262836e86d713141b54371898a0dc20f4c4c703d107be26381ee83cf131c0f3422989da08a21eac4eb07a90b4e02382d285ab011c16a490b85fa242a4b4c4d109c125762638b1692b709cc589495780622c220c8c0cd032124fe23184f88323013402d805901e60644233823703290646026805b00b2119c0c884f88a33)) (q (ReplayFast.packedGroup 6 0x1072097c9ff0206059c17e812f18be313a097c7b3025e223a623c32f08f51c0e1c3870297fb13fc3874bc18892137a5d7cc1509b52e2e57388ba96a70a8462844d18806134256fc3fd087a104a54ccae7116d17ee0da85fa93ff13044edc23109da13e24e8c71b111e2f0445b44d189a210c238bc717012a222a330c095012619823cdc1b7091902ce4ff80b288b3233447c882f117a0afc1ec8ade825f231c1a3879a8207040c0974187835227420b7c3451531040e028830700ae05bc11f80db079e0d4c0c3819d020600e45c54187833e05e400680ac82df015c11f8305060e01440b78b5301b20f3c04184bd17fa061c00380ac830f008c5d780390339060603780f6825f0f3c25384af09720d4c4ed81870302223c1828c4702120c1c0b3805105fa313c0978b8b0206108c150804b0876224c22c8c5d88da2222477c38d13a9061e4ed8109079e0d4c25c84af094e0c14183805105fa061c0c08c4718ba059c21984ff11de239c2368458830313ac27c81811881319e081842298c313642668790830f061c1e74c5d825e31a45c54b3d836a06723cdc71b012a31820c3c79b094e0d0c27584f9030e2cf425384f9030e0fcc194827f18b92cf645b8b3d11b60e0c1ad4bc1812a2e4a5c5c17900d6008a578c09517811e6e25383430f362bc40c383f306520e045c5479b8f16319c3cd4c698206107a633c38309d613e40c389e493b70f3c25384eb13b5317e62f8c6318cb0e1c4ea4c6389fe23c2630c8b7153223fa62fc4ff115520261cb8383101104be156812f084531761c08c5b86c20d6c04a83450e05316615082f498af126c0ed4c55812a077a629c4cb09b931460928424989f13fc44145fb824a06720d3c1f10bf5042608481a702f131361cb83990706202a270c3b909c1312e1c6869e8ef706dc24847778eee13fc3bd4c49893a076a623c1ab08f5089622d849b07fe08943a94c45872e0e643b34bf989da2fe2288c07f0a21310e21f8216831313bc0c4453984ce14e24b8c04d12e1208621f8820975f068c5d74b5384662d4a620c45f092130fe06f80ba972310f45c8412d847604b24b5c1a712d530f661c805c987700d40994c39801a003c61bc17300e60c321e6c499079930d6187830d04f20f3a619c4f718630f3c25e8b1c985f0cd40d58074985b100422d42eb86620baa615c3af07e530a607883f6984f072c10144e389a2138a612c3b306d612bc2704c23838a08bc1134acf959e2b742298a9c98430a1c5d4458195d61bba2b7c5810ade0e1c2b94c1f899e133447c444b8896111422788e4981b20942368828816702cc5024823887a112c2248822902f206c40c881692e301044b84b5186960f3a4b7c40b004511e6084896e851b00a41728411051911de23b807308f1277e51f89cf02aa28e24ecc03700b127361c4838f072a21e2494cb1b01e5085e26584da826f10bc09b41f1842e07c2492c34706b5095e1a1835a842f095c17082d9181a24944ef8929008200540038b51042e276415a84f908ca01744e649d996a224a402084f9063e2732492c25705c20b644948c0d0082277c5a88c1f139a276418f80f11249307e60682d904ae0b844948041002a001c15a89cd16a2001c4ec805d01e21194492451f8a3e04da4f5c37d0169279e5af82b293b301a400380f300b2016c18f8b1a938f054c20f492580d2262407944fd81fe13f212bc041008e27ac491892505b2005400389d904ae13e44e3846708ca0ad40f849c780d6011c0208007138e279c02e845f04b606f212bc047008201a412b80f301a2271a60ec4b906e1306e1548b8906e107c6023804103e227e41728a0083e301040c8c2db05c227f20c4c1f1169206240c84b7b88ba2fa25a8c06d00d600545bd8b510aad306608981de9253005400384c509860ada485c90b1251305e03483e8982b125c0ed4c038806107a21cc4c7180510d621c84ad0869304e03480f69823119c02b8328981f08cc126430184d20c02606c0470082302e4f582e113e5277e023804113be0b844ec4c098466035a603c45d083930161fe8412842f01a407b823901e902be10b80ae980708f427c4c01808e01145ffc403086d2ff611882268583099416e82c08a9300ac0014539862e0c0414585390a912fee03880f6861709b41854bf980b22fde11984f8834306840c1810902e52e561168b9496bb010c5ae4bf589da08b427c4bf3899613625f8c3ff08252fbe20a8bed8926136a5d1c0e1174525d64ba81af08f12fae27b80d901ae00cc02e4be9880610725b6c41f083a00f45b64be788da100422a4be5852e0a9c01148f7801623da0cdc03700c104b6026804f08ca04b40cd4be38242064a5f0c05107a12f7e2ba83d90aed2f761d0857c97b70a1c2094bd988ba13e25ebc129083d2f561cc84dc97a7117c5e54bd181162f025e7c3af06d52f3611b804d009e06e40cc4bc3847201345e14bcb80a201341924bc987fe10525e3c169178b01340278a12978703c406c4bc1873228425dac2ff08a916361cd8bb48b0f01445dc45658b0e16342b280950add1636048808f0b71161e2b185870126163253ac16905fe29d25dfc3ff02d20bfc22d4bbd868e0e6c049835c9777013406c4bb986960f4a5dbc23b176d06662308198976f04840cd4b0b898e2c2a5c7c237171d2ed61a3835c9767) (q (ReplayFast.packedGroup 6 0x1bde0898bc88dd7024433f46e589421294218465d893231ea2e0cc89061d129e17e8c37094d153e5248a1c894f05f43d482578ea63224189417d8a9e129c12b845d110605f423087328a9f1e04253c25708be117423082fd0e22129c2a7870b0dd61b9438186f88a9f117c22e84610a9e325c04a8c19012a1caa2a7c6f70f45129e17e865d192a095c22e846108be1c442a785c10e8a129c17e87008a9f1bdc2e045458a9e151237bc095019519763a285c104ae118422f87110ef6117422f86f70226077c049865c8ef717043a2825708be117404a8c9e8e8b1d1412b84f705fa1dec27f47458e8a095a10ac1cb172a090c269821508f2080a3bdc16718611d1622e84610e891c560dd848e8e231f6461945c185fa095c22f845d0ede32543d444958722137212bcc8b0ef6095c2e0849508461bfa2e0c49504ae01443bd8c8b190a170418381a70e12031c248893d0e220ca2384c425083e0ab452b449585fa095c24a46f58376097224ac88f186e220a12bc77b191612540288c850b82279412b449996d6124212bc77b191612540288c850b82126412b458189122dc424842578ef6322c24a842300a232142e082570e121bd438f83970e2a300c088858093cb27941f9442384660c1439b83cf097212f42a58227084606a418d817301b2004c5d145c189da0a842e08aaf883a109411984bb0a95095e645825707e61254063805109da1dec64285c113cb0ef424883cf095e12e44e38b3289c313541034257892a130c5fa8257012a1fa45c987e48933134c270425789da1dec645825700a2321424a80c70b820c1417e80c70f721e7c3d98769032e0e5c524849108d6069422a847f0932300c49e89e491370d741b0849d04fe324c0ee425784ae025402884ed0ef6322c6428495018e17045788a110e970e1c1ce880284af0144276877b1916321424a80c70b82130c276879f0ed20e640e58b3b0f5e100c26a841d097e09fc12b45c185420ca420e85250976316402385c08e230ab458945c189860a84194841d084a12e4256803502d5125624a87110ef613b43a585c1155e08cc44d4aaf8dd61b940bec11302f9170627688e90e1608cc0cb44a7815e1c3224ac71119160c143bd85c10e962abc1f984a7070212525d3c1bb18812abe55782330e6e0f3c25e8227035205cc0098ba301ae022c6374aaf8e0e0e6424a474b8e220bf425386e9986e1c3a253c4ed094d170638884ed0b82129c37545c18e22322c18282fd0b81129e11984a68b8330dc0e586e90b8208cc113824b84962e9a388c77b0e222abc6508ca70e9631560898c548e9702bc3a548b591b22e4c45a4ca7815e23a2650c09515e228441c0838707e62282557caaf05fa30dc64c80af0fd52abe3888095155e0d7e0ef81db093a125c1af841109b52abe388809519422abc50847118e221eca5eac0af0f611c4617e8c370f511c0e08982870e061c6420b849907fa0d6c388838112d11c0e20b84990e060d6a38ac7150e12132c5ea4701994e32543808494994f1bdc0898c19092a1d061ac8ba88e6f08cc618472b8e561d04143835f068a1cda652cc03086a051c2474ca38222300a650caf111a5327e60c884a993b2abc26e4c8f865e292261cc2fd186f323c5a647d9986e30e461e87d8894f0f3c25384f88fb308cc3ec4c9b865e01d264cc22d0396090c1134c2789aa309a645c3cf04f2322a61bc01d003e30da64bc7a30ed63256143831898df31bc5084c9382221092648c0951891323e2358488892b137424a84df15d60d6c208870e991b13343f24c8b861a32261978488990f04440ec4c8586a60f3a380c3870e013126624835e99070d14143835a990313b40e58b9e98ff09cc195830c98fb0bcc01882f898f70cbc23f4c79824a0652118c7e715ce1f92081c23102062c7425489da98ef06bc2464c758372124259ec237167931ce0288aed06d60db41368c718136008a634c36901b5317e26289da825f0144097802298230cbc2474bfd91562b9c461412f84da04ba5d2c2ab13ed1b6610982008c1f03cc1fb422583e2183a097c0a706e1040e081812f047e015c11286d901b62e94056819d001a067c0bc46d9803a007c0bc807306250f3646382fd1532236a112c12f02060f3436c822500ae08fc0b382fd08b6126c06d808b03b523f6045835c8db3223c276823f18be1b623cdc79b0db91b6611288fd118e1b64475844909be27fe1d086dc8db31e6c36c4777802a1dda47ec4ed047e226e0cb88fe8f37024c4b243cd820604bc1e6879a90d706dc0ce47d9815a036a3cac14308691e4e00f800f01590896276823f18be08923bbc06d06251d5613d83128e0b03dc06c422582ce0bf43bb82fd02ce08941a38057047e036c045835f04fe30421e6c32f062609b460842258f2a13fc3c9412f820604bc0b382fd044a1c143aa84ff17fa0f3406087d28e0b059c17e87550e091f361a2889a8e0b13fc4614225825e0894382871b02ce1f6406088fc8e0b040c09782250f9a1c14435809512b10f361e6845a844b040c09782250eab04340bc807306261d4e13d89fe821b0434634422582ce0bf43bb875509fe08943a9879301821ba23aac7550f2a1bac060846e98df0e64635c38711412fce2218bf2825f31ac0974c6d85422fa2635c4ed0462317e26184f8989f0f641f749ff84da) (ReplayFast.packedGroup 6 0x1561258055104e275431fc839067a22ea02ac46300260c9c02a84cd134501563168055009a118c31f4827871a20461d386b89013296c26e47d991e61b723bbc33d104d1c1e11984c309da2f6224ac4d50286100c21943e587020dca0ecc23309da076415482a31086205419d88df0e7a238445384cd0929076646d88bf046613b438388e10e7a237c1f2884305fe2f9c46a8403084204442a581bf03b11cf622e81968e0f236c45f82330e0e237c39b884305fe2f9c46a840317fa12f438bc54b08411c1e22e8b7b172a235231fc41d09a712e4203840518e20dc2268cc8708410f962318aae879b072c22e854b18050c4621b843304f30ccc025424b88ba2e245fe401384660144009832d07ca092603780e91659004e0ea80128187118c6364013879a004c0618248830f08cc0c3424996a22c7c17e82790496092462384d106222f9c4628ae711610c465c588ca84f308cc26184ed05fa13e4231831104f209b46408bfd12022f9c47c43cd81860f3400941878de2061a1e6cb5111be2c7c11983cd05fa2f9c1258249188e134446a43cd898613b427c8463062209e41368bfd11c1092e0e5816b8466089a009c9db02d6004c447824b102202bc31f424b8e7a1c1c62a88ce8027276c46d80130e2e09e41e78776802708cc1e68305079e12f411387270026092a0b5c9e502d609fc4ed80c305fa1f64404885309a5202618c883e8fb327940b5827f13b60a843ec888f101209fc62d481195e21c6a3ecc87519221c1a39bc4c308c6040a38bc3110fb21cda269c4d311160cf4418416b82d627944ed89d08c7f1c6404a88b489a71c5c5c988b282d70f3406189e513b6014443a88d70e0e02540b58c7f107e0cec40882f307020d741a288a082d7118c642889b11b2118c31f84c309da072c2698329083a109401a84b902d5226e04a8c6b11352876201842093cb276c1e684238e6e1f64231842293b72d441e64853867a214a413c339104d1e6e13683108eef231c17e8a988e4b0e3445b4703883a1bc625d84070e4d08c608d8aec830f0aa4097c4630839030e028808d098a28743bb80c3030e1bc4187831100e601c4010801f001e09e409781730f3608cc38140c381862874118813d0e4a0c4413c827b0f4623fa392c231143a3052118c08d143a08c2378c46113b504f650e808d027a2794118c777098a117c0818c890626008400f800f04f204ba09ec08d098a13b40288a1d0eee04f40c3830f062201cc0388021003e003c13c879b046204ba0c3c725030d120624084fe8a9f135420584be827b04f417e8b4d09fe11ac0b3854e84af00cc02c413d827a287417e82571182234457388a8827b287452b830f065e1c5450e8a5706220084187807100e6023426284ed00a21bc409e80c3943a030a52bca1d011a1c9409e818701870bf43cc80c30f3d1f7e203841c8e4f2c7411381a902e504f650e808d0e4e04f23cdcc29025d1c9e3928311004209b413c800f0eee1c9c5fc8c728e4f1c94188802104f2003c00f8777025d1c96262845f17e91bc65b88231846613e423081730e0504f650e8c150f36023450e845f04621bc462f8777163e1c9c155826d06360a7c6138313065e310c09e87248e4f323458f87268e4b1c9452b87de8e4f0ffc393811309ba30cc1c082f30fc130ce22684148f37023450e879b030f117c2628103030d2e5626589a28f37287404682fd172a117c154879b134630c626584cd1161268e5c489a2984f08cc6348c729347268c1b54231943a08c460ac31104da09e45fe808c8463031c50e808d098a117c118818793b6061a118ca1d05fa08c43f44bfd86d62fe61b8838101162c4a5fbc52506512e8e194852505e92e565fe88d2830f117c1fb818716e301c43074a1d96a202320eec1dd143a105a5b5c4070236107a589cc1509b9296e2658850823b101c08e841e827b04f421a4a57889a1bda33ac67515de1e1a50ec27f01160dc2439c38106d51d4e0458a5a8dd300e41b8417d88ba1d4a046c17d011a223a0beca1d0dd205f422f8c8910e60c4a50ec17d0dd22796188887384f209ec3d1c4c109da072c26984be8aa7154c0b946e982fa095c374479b88ba2c7c2018ca5083a0cbc14d83128e171c2c439471188ba1d4c18846e9811a22540be808d0dd21c4422f8c388e232c7c187832f0f2a1c423bdcae710c91d1657388668e23310c444470b871a217a374c08d1105158622f848884af117412b44a7850e2492046c17d011a117c188830f08c201cc010817309ee2872046c08d0ac2129c26081030e3515860be808d118e1ecc3cd88fe8aa7101c633451b8f661d3447f874511b5023604684a702fa095c26082fd0dd2040e2768bf6811b040c046817d07ee32240c3c77700a20c4c13b800f0ac22fe402c84a9163a061c113408d82fa095c046448182ce2c72238cc53118911be0a18c2681872b9c3c8408d8206129c0be82fd0e221dec046871f18c608cc385408d890208843d18b4d06be023423780c30a36154c62184708f471c3c469823307321374249870b08b51dee45f88cd11861cec3a2c3990e57044c57547118dde1ea411984ff0e17059c50e470395662cb2380c387114d1be60498a108b830f6445544a782fa095c25381030f6602544758c190e99040e0be81030b81129e253809505fa12242358c5708a9)))) (q (q (ReplayFast.packedGroup 6 0x9d416b4105806602b2009c173030e1c0c00982110b6e04120b9c2110e06074c0c385bd020b04140b942118496061c11981c50a96257458e8c23098613b43b684f90422092407b8bea84230f4461a8c3d00e21c120e9c2110b9105ce0b981d2832f05ac1e941738026108c0b984ed0466065c12483e700ce01cc1968b2d17d60f4c12984af166508461258215046607142a58c2312ba130c3b687f1046607142a58210842b08cc26b8173038a152c10a476d84a62fac5fa476387ce0f4239bc3a50ffd154e107895c842b2f440f641878aa6085426b8187038a213c3f445538e6e08cc10a84d7030e07142a9876311960cf441e47638026085426b81870ec620d419e88928ec70e641a381c504660d743a5c08b043b083c0f44215842a02bc47f4215842a2334381874b0f31085610a88e10e061d2c3cf4215843a08540c381c5109d085610a821d8e6e1fc4381801304661d8c10e87808ec71c0c1a3874b0ede09f457b474b846608760e2821d1271092e11981c508c6092a284c5090a810846108895c8e0707542e446f18e7a00dc06d41d3846605cc00986f10396074c3d145c9815e05ca268c275086d126e006801d0b91125e153842088b709fc21241d386a61c9c00685c8820b118c1198703055a2f2c08241d18126076a0b9c0130e6e061c0b981d103a61db43ce833d0f69074e0e98013030e074421183d70f020e641f741d38026125c0e8cc9903a6074439b8013030e05cc480833d10b107460e988e082e708cc22e81d1084605cc25e83d302fa0f36196830c82e72c7411381a902e5074e11986f10e6e004c3f483cd0fc50746378845d180e092c1538297097a07440e98b15061a0f4a1e6c399079a2844045873d01b600dc268442388460f420c3c45b030e1e5c009877318ca1e0a0c3c01308b6126c3bf87370eda1e741a387b1030e2bda24dc45b0026126c3c083990396004c39b845b0e961e0224dc013092f1dd4632878488b71cdc22d88cd092e126c47083831179126e3b18497802621e4446883305fe1dea22dc45b0936125c3bb47fd82960bda24bc39914060e641ad827f09ba125c26588c5080613423bbc01310dd1d161d086f88937004c4348c65112d116e39b87450936116a3b1c1cb0e95126e0e583990e95116e0e588db0466210c17f8b1d02ce116c24d87628ed71174601476384661c9c00681db0ec3022c39e475b88ba10923a2c7610eb6004c44782ff0e891d8600988348eb7004c43d450396aa140a3a5c233068e0d740458727001a1cf602e80da8aa7117412541738aa605cc38bc00d00420aca306c4c308062e72303c12b0849041611986f108c6107420f829b020a200a2ffc5ff09a5180e1cc874a8bff0e6c1cf88128bf30e9c35645c9815a20c21cbc5c90ece1e741cb877e8b93172462283a30eb917263b1839d0ee9134e3628691072e1aaa124c06304910cfe18283208023004440741d983b2313418c86ab139a21920ecc33f0e96076219fc85b10f20e443fe423180321c9a0ecc813070a2292046c08d0641037605d8200802703740ec82af05460a74154823300260714051880903da047c40181f10bf21834303860305fe2b9c2ff401381ba0aa415184ed046607641a48013046107661a58b5107a60cb40ec424b8e4e043458e418787b21e3a06ec233049603720b5c32d07cd0376119816b030e0cfc0e280a303d20dc440481ed04360d341a7813115fa304c06e433f82d630940b5801309da08cc39e818704631e7c3db84d3067e08c2269c7770ed509f63cc83d90f2108c63ad875f0d3a1d820b5c1cb0462090c0b54231802608c405188290f72028404d8233104e134c25e84b1097607441b583bf0b92008c38b87b7088609f43d747178f7219cc630427d859610dc218827d0282311a269c0130462028c3dc86730466209c050809b0e2e0dac1df8839080e101420184d3162a0b5c02082f49073130c2768555097d19ce41c8673072a1e1238bc4bd097208cc38b4839874e0e34338423186e60efc1b8834f069a12e411988091052004c210823115fa1726020804705e908c63dc84af070208c4600811b0b911e363c68aef0cf508c61188bf30f5d20c611987d9044e038406b45c982562bb2118c12b0b9208c2414c23308ba1c0a06ec05d01b9203e1138229009e203a413c06301ee2eea401c233101e1c9a345c68b072a0ea4401468b8d160e44357480f83a2074c0114809809a036a3ecc0f701ad1a7617f8ae68c7f04ac210447184fa008a1e6c49709b90d262618bd8802708cc009824b8696161c5a883d3065a09241f341d985520156136830c8027076402a801305520a8c125883d0672203a125c4710c7e0a8c154823309da092c39e83cd07b20d241c58af70ff118fe1518829071622da238c2a3055208cc2768c4f04961cf41e6c471055220e2125c859067220ba009c055046613b4009824b107a233439e8b7e849708cc125838106e602841e6838106d612e41a1863f0c5a18bc5768105084118fe1ec838f15ee1a721e6c8b7071e1b72125c24b189e18fa125c23309da1cf442c88ff05fe2b9c45e401380262c9202ac7d900aa09fc15482a30632092c151831905520f34238c33d067220b21e6c8570ff2113c26f4319871a0e8c406424b8466092c18c83cd08e10c6617f8318849711744048ca315d5) (ReplayFast.packedGroup 6 0x1cbc3cc4397872e134c294839c904f123c0a988288e77008c401804d00c61cea3decb750f7a036a23ac14b040d06ce0d98475091d1ef66478312855b117415686068f4711745a04423800e130c21140118466013c031806515660042003c45d0986001c11f81250e9b2ddc20f471188061c1e26a814306211806202829d083901b611c80f11459001e22e849108ba01b4601814716f6001c14e840309aa0c42036c707033e01b4203811b02760734087406d88ba1c1c0dd81b305a22ecc003806d055e0a74261860101360da41b38b150f7a1c4406783f507a61d3460b80228e9b1d3432d8775876e160a3a6c74d18a619323a6c6170c76194417f8a2e8e2313e406c8b4f0aad180622e8707037606cc168806d000e0abc14e82d30c021d341c087750f461c440cf872f105e23e442c88ff119a22f43c182ff057e2a823bacb1510791d361b684af097212f41fd841f01da051c0a9824d0405180622e84c309f213ac388877485a3109420e814702a620c2036c707033e06cc0dd8007053a0abc03682d1107a209c3a6809b06d2000c05986110eee1804011406d855e0a74033806d0eee1804036829d055e019c1df876c907b11fc52448298402051c20f8773897612b4102474d855e1cf2300c407023604ec08743b7872a0ea430040158d3e0ea43fd400788ba124422e8007083a12b425d84250e0e06ec0d9814702a61dca003c45d0922001c1db87070e9a0e0441484f11079001e0038015056520f60d981bb08ba130c1fd80ed049a20f420f84bb095a2ac40048afe907b03b4591814702a603723a6c1bb06821d32414cb2308ba130c27c84b310062db43ba472f8e5e13721dbc45d09220d045d983b6868311746018403028620d40958340876f20a40a983b703b2289241cc0e9049920a60d981bb08ba130c20f84b3097612b4558803b091220a423f483589aa10da25bc4b7040520c625d84ad0ee520a65fd80d4900700ec056472f983e1cba345c1310d151f9e11e80d88fc7070c5cf47e1853a0d341b847cd809e2c721d1c051074505f60be8c1106251f0e52480d8833f067c0ba47bd82fa0c323ddc19f02e10e8e1368022873b0e8c3de839d0f850e8e1cc83a28f6701e405a41a9837206720bcc1a902f11ec6103898f04051a2e11e868a8f5706bc23f47838f061d423d1c353079e0f341e9445987be1162345cafd03921a2a3cec4d50eee12fa3ccc36111291a2e04c81e886330c6434543a387461eea3cbc2070f0b021c25f478391fe05a43ee477b8132008a0e4c1c70392008a3bbc1cd039e008a3a0cb430aad1cde3a087d88bff0f6443344d38bfe134c39b88788ee7080c3b982068eeb155c5a780d68ee70394126410d821a05e23b6caed0046026c1b6445988b223823acc4bd04051d363f887ed16761f8235fc6bf07b21ae2040c081010612fa3a5c1cf04051d0607180d68e7703dc06a472f899622c2393c8bb072220b2392c33105f11a9e4ff86a6873f0e7c1c383a10d7119ce1ca86a8873f1ab41ca8866870b19cc1c2839f0712202a181c8910dbe0e2445c4277864a09dc1818b108e0b0e4445b4683873a1a0a332c0170461198e331838707421992331c72f072a198a353c861072a1a9a341c3a90d3d19ce43286ab07261ffa1c2c691070a1ada322c43f08921eaa009c01304660d2c393802116a22e141e945bd8276081a2dbc26b05a5092619782488aa7058c5d5815c8a97110447a451b868e1f3227fc2191459129e16581e688af1374129c4cd1175074e14381d2846300240568808842b1d3c08987b483a70a143fb413d872a2272046c40108ad004e09e808d002605ae4558aef0d9d04f62db808d8396023446d823103a605ac10a81d5011a08cc1ef8253114e133426d8aad089a237c09e8814890310244b743c988be261a118c0af011a23820e9c2310792074a118c23103a5092e2a78022843b0e543634215811a236c125821d090219cc1ff83810466028c0f6837302220852240c24b043a0f26046870110f50bf614c837084970874118c08d13aa229a10ec08d015e1e7404680af0466074c05181ed0c8a092c11882fc811b02342408725094d023624084a7074e0e3410e808d0cca0e0408981df1752022c1e444a7843a120439589d50e71087664c821d0eb1126e10986f4827b117c09e89868903326424041dd8226077424f4481815e1fc21e4c27f06e505ae1a5816a843b023411980a304390bf6093811905962bb41b8836d052a0efa165c119024e008a0b3c4d5028610241658436811b32640e980af02ce13fc1cc854b0a36126c1a38481124a129c13f876f011a2f043db408d88be023419083d705fa0f2224dc73b09361e622a5c4ff04661f9c341874b0b1913fe39985bd0f02044c2fc8aea82cf074c119854b0fc60e640b3874d0aa61cac3d9416783a61f8c1cc8233163a059c27f82fd07a217261eb83ee8b6f02bc00988f083a702bc4708c99015e16dc2e481d30f7223345de86e283a7074c25e816a83a717240e9470388be0ca22e4c1c50b7b08cc2a585528b6f02bc44a449b822630643a08aea89030e6457589250822137a211c45f0205094e45f884305fe1202125c233003a1c9a124c05112cd07761a181dc842b09fc20b416b84660f3c1e9824902d508461ff845683a708cc24d8726830f12440aa82f482e7)) (q (ReplayFast.packedGroup 6 0x3d4051872f01160044443863d089215fc31c86430b1a188a0a4c1490bf518f62bc86330c7a163430f40dd846a180c2fd820d002e002407880a901ba1cbc3b140dd80c6005c12a814701b91d8e3b1855302861924443844d087e182a3b1c063107e30aa32bc8870cae1124324414980ca0144585855704aa24640a5818509222d92008c063002e00242c3801101e602a40a4861d846a180a118c06700ca123c429847e8293018c00880f30426004402883d1002e161c2b28911001202a44438583149602ce1ca83a10c3900462c3888700ce01940318051009a006c00b800917c20f4c05d84af097212f43b180f107e200441268967046213dc192820b040a05240a18151083e0b5c2c082b901660bdc40c860a92cf0194031876301e2006c0048011049a01441e984bd095e005c05d820f040925562c3804d002e002405487e7015924e611988da922b06dc09948f580a2013415083228ec7019c03180510ec51f3611687cc83330134027819891e7118c5e546378bb605a431b48db83961f3246cc23f177508ae02781cb0455235e0a88436919f06dc0c94887815e196a114c04f0451146611b8518845308b411447a5809e08bc5ad45ad8b5a193c0b485e48f4325a4323470988c61c223aac4ad09621d523c7c1b708c2124234fc2a9183a0d1a338c35107a5191626084c5077915c632287a108861e9210bcb790865005600a857106b2085c049867109861ac4209cbed082519c626086b6842f1304263878f098e06ae1d08670802b1314263877103561304262801510c906ae262869f0ae2130c25284a109ea130426284f3017a219442e88a10cc6085c42f89ab12aa25cc49880df02b205440ab8195106a10cc16681ab16b9085e26284c110ca15c410b48858a7e14d22afc4c3098a157a43fc4c30982131435746cb88861b2a43ec67d02261b3237ec39907421b0a376c6fd01261bb2389c08b09ea131426388090ac91abe4408891087a221a30dc4c3098a186c221844910f9186e26184c510fe10fc44245f98e2610f438e45718982131426385710f1e233c43245718bf20e8426185710d62112435a45718bf20e841cc838109821314357856f0ae2235a2fcc3810986131442e861d0c36112443188d70bf2216a46bc4f316420fea467c0930d6d1b1e1d086b083af009c0eb46bf8d7e1b1a45fc4d5041522de10c86f4916b131457d48b3898a22be101820701ca1e5c05d48a182262fba104c00d0411018601980609137049444bc465083d2256154836a83b30cd40ec488b8986262418f8465176521e627b80d890eb131427584f890d700ac02e486980760daa182c46506092186231842490b3083c57a4857915e1b541c488868eb312bc3ac4853842616e60a1815c8b4b16e42d281130c3d02d60d7847a80fb01f405a417184720362085c10b02e1213e15a801f014d213610d8b0490870ec4272483f80ce161c1f4483d81be03da418c02d109920a601680ac86570cac13982d6904f09ec1e983cf0842147e13683cc89fb13f428f47e38a92056a3ecc4f709211f2e1ee83f28f8700f448a81328f7b00f409947998252100c3aac1e709ee107a2a8c0a3173109ee25c83cf07a609ec1e64517898e1f8a1edc3db018a145c2a8474d95da0daa39dc24704c117ee11a85fa8e5f08d409485fa8c7f084c11b825c8c07083459b45fb841a2bd2113c03d0745040e1198227095208a4027810308ce2cb224fcaa501e50b7612884f883af099416e8359051504de0eb849e81f703ec09b450182262e4227fc29f06e1134e22184da88b312ec256820688470e044ea419d80b606721f3c45d07830a8c5f4439d846e17ea0c4c4f303110e5e11a84fe86bb1194628434788c62ada19fc0e912e10476232811c864f01fc61f4137885e140409b4305824a300a168c23b171905060a08432856710745b58be4844b00ec15941ff8382023c0ed41fd868e02441ae41d9834a2eb20bec40317ad01ae0e781cd09aa3004201816717ca18fc3bb406980de01c423d404389861174021823d02521d32021c45d000e010c11f8057024a21aa021c00700d201ac154804280d707c4308406988ba12642448b7b18f60c82021c45d000e010c5e983bd07e60fec0768b0c8087001c156845d16d6108c3d1817d05521804212841d097212ec25683710136069c011804300d201ac1268148834f0134028832682fb1e8c1e0817d008201a407b81a7044a180c4ee417d800e108c3d182ad08ba2dac0ec8425083a12e425d84ad080a05f40fa8023190a0cfc1f380e7166a05220fac05107a505f622e800703b2108c3d1832108ba10743aa817d00e60b420ecc0070f460ab422e8b6b05361cec0fa84b90806076464283d316ea0c141f3806f01c611fc3e141d985a60f040ec872f08b107d621181f5000e11745b582ad0f460a6c39d835307a60c14642870708ba107c1f38b3500de02e423f882683eb117420f811108460e5c003829b0e0e108c22e8b6b02ee001c15687a305361cec1e084c307be0b4c1ce808700fe02143de80b90fb213c425f81f503fa07fc5338ad515362b4c5628ab9159a2a3411183c5085a1f2a1cec0070536108c22e8b6b02ee107c15687a30e76005c13f84c30eee0e7425784b50292134c0a981470f2d134e63b8ab300e211fc2454149829208121cec0890116) (q (ReplayFast.packedGroup 6 0x1e44380070022030409780b30162172c2e384430b8a100c5e2889b02d2167a058c0b1025e03040038887009a005c00480c912aa069c31c844f0886181431a8c03143a21e415180a8819304bc09680b3044202c40608007110e187406a8443037e04a40be84f703da12f40fa85ee816702c400380b30f4a176c4aa861d0ba102ce05880c10022001c03380650b7616bc2e3858712aa30242b280b3178a114c23d8a3681630f0c06480cf025e030400388870f4a17942f1844f0886174c2f080c301621752067c3c30456032600380c100220324067422b800e088409780c1110e04b406a8443037e05f427b81db825221620dfc64b178e16a20d3c129025d037623180dc825f030432b40d58b5a2f12060c0c1000e01343f38007009a030406a895510f2004400b80090b7623645dd80ad0b3e08cc2d785c702d204bc2e180dd0b6a0bfc5798c2d08d612542e2412f8b8e221c028844d177e16cc1e485b48183030400885ce8183001c06089550c3a2f143d285d1034e06fc0b485f48183001c5e980c1025e069c3d281bf072e17d42f785eb0be22efc2e841bf872e168a0d3c04d009e11845db412f97a6004400380ce81832f4c0088007019e2f4c003812d025e16743d2800700a2069c39685ab0b420bfc0608a5e834f1e940038051009a069c0df81db0bc60bfc50a41db800e01340608a0c837f17540b48614834f1e9402781a70baa030452e41a780a201340278a1b141e0bfc06085e2825f1e94026804f0b4e18dc50940cf8b7616d42e380b185fe02ca008c0b1000e221c02880cf0b0e02cc008812f08be03741e48579089a15aa008c011011e221c05880cf000e02cc5898587000e221c5e9812f074e069c318864105fe184a0d3c38107f504be2ba856d05fe15f2008c007110e0134008812f01aa2eec0458233034e25642b341a7910e001c008812f177608cc02680d501160e041d383fb12b21772097c563072a163a008c0b1000e221c026812f002203545758c5302221dac2cb412f8162001c026812f002203520a4c3af07f500460458010825f221c026804f0b2a1cac57585850222233a067c1d50012005c056812f000e013406a8565110e033c0a481db03820d7c2eb81df04561692097c0cf110e001c05881d50012005c056804d01aa15940978bdd0c4104be0598bc500ce01942298a3703be04443b5847e819f221c00380ce816701440268a148163001c44380b30162033e0ea8009002e02b402680d50aca2c4a058c8870162113c22180b3025e033c2c381d5002e002405381a7162606fc047857d0ad615ec06182310ae615b45ef8546837f16242cc8597018608c42c5859305fe2b9c2c741a78b2215d40c9c08f162504be059888701621124003857916260134045808f01aa1652059c88709ae04bc059856e829315e41d0861e825f221c058844f0892075400b8009019e029c0978579072a18a2097c381164e0edc2b540dd8552069a067c8870162110c003804d10f203545dd808b0466076c0e081df0bc2328c0a440b1910e15fc2bb80070022013404580d5073900465898886800f001c00888870afe2bbc315401181ba001c05880c90022221c028804d0892113c22180cf0af21824097861f053e0c8a097c745110d033e47a856b0c161814201812f04fe0aa42c685fc8193221c2e58449089e110c2e185b301861712058c00701ba00444438051009a005c00481930162172c2dd85b50892113c2e185b30b8e0bfc2d880f1014e08c42b28a0a8163064c0038887019202c404585f70892113c2b485f10bd2024c11885ec8163001c064806301e602c40ed81c112720522058c0c9002202c42f785eb05fe17d2058c1bf0192221c0038051009e033c32780b10886050c32540cf910e001c0678b130aef0e5431540cf910e001c03180f300ca014402784430be6100c44d81bd0b46290454b80cf02d2236c2e841bf8ad203260c980f1019206fc004801701ba029c00388870aca08c41ce844f0ad6023c2c4439d8afe023c2cd4231875e2c9a0dfc009002e03740c980f1014e084c0268a088193002400b80dd032603c40538007009a03242bf859b011e084c50440c9832603c40088887089215e42ca8633011e076c06481bf0f9a177a0c9c0070cae018c07b8193009a0666232839c8327001c443806301ea03dc06e8193033215dc57786268333160c11c8009074e1d8458941938b7e172c19e85b4800f0374008806317a6001c11880f3032606643118625046616c42f58051009e17bc2f885a30ba217d40898a748c4b018c11880f301ba064c00480070332188c5e9873d0116236c2d886250b45188e026804f13d1066600480191229064e031823101e6001c06e80090032064c099823f0331064e031823101e6001c06e804d009e064c311808b019e236c31e859f12b2168231ec5cf0c4b076c0e081df0226177a311cbd3009e01340c98063046203cc00487d90e7918661d7836c846306ec0038009003203745e681330461001e3d1845d00c603cc5e980dd0022221c26b8067000e16045bd827f054615a42f785ed0b1b0e8449240dd8022018c06e80f3047a2024051808b110e15a42f789650bd9052644385df0892179206ec5fb0e5e044411a860300c6037407a80a30292163422f86490c4a194c61086188b1b08d4301806301ba) (ReplayFast.packedGroup 6 0x162c42980b1175600bc109814309aa059c3278671026519b60e1820f0cd919863af844d0f0d12060a184d50386083c24082070cc2080a33cc7e511de1fa2339c8ab089a203210ec21d1022229a10ec38d043919c600e81cd04061644103466d8902080c10380e516d2154a330c0e50366093232fc70704d620d20b5c16b0cbe112445d465f82d611244ea83950dc1196615289f685ef2bbc431427584ea0bda32bc09d0045194e1ca83870d4507063d488830d9e07043e945af872a1b3a13dc4eb098a0ebc5c38b5f0b5e09ec04043dd87ba30a22c8c247017513b6178837088df090c109846e89a31644053448192ba049c11d822f098e072c276800709aa050c10384fd094e1204268464f83861874165807f040d0b2e16585fa85a3227457786c0838b071410c82d08c9708d445b46498baa0db2321c1b50fc62cf2320c4c515f118f613f8ade87cb09fc04583e48c73288c18b8a208c6f271418b89c88c6b1d9c33683950ebd18ce40d868d072a2012318c3950fe5176e0018160818303040b0458d8972163221dc4b9097a10ea2bac0a30bb5010602085748bc301042f0435380820d4a1a8c04106a116c602085b08bab01042ea4579808215e22d4c0410b5118b60208b168b4701042d1462980821f52238c04108e112ee02084ba80430104010448180821202125c041049508ae020822a844f0104113462780821e72312c04113d9188e02089068c4301043a641d980820762159c041056516d602085b4874701041d1461f80821a2a30dc0410ed9072602081c88c2b01043bb42cb80820b2a309c0411361184602089b28c17010457e4075808201d2011c041004518260208aec8c0f31943af460598ca1a22025c4c70386012a2eec2ff1699074e3ff81d31035129e02084a68ba717742e940c989ee0322301c29906d517f622880cd014e02ac0418b3e8bef010404f877a846308c405d4041815e010207dc26501f5158e10981628847117c0c641f184721d1a062c0a30ac612f41b6404787860312020c6590c5a108c0f8804700820be430845f584fe30122f9c0a306e517c6051823d0bdf0dc425e81e88323064450045ed88c6306a13ec27d0f3d17ae03187a5049917a61d783728aeb2bb41b8456f8aea15ba1a9c4eb097e0d461a98351004517961fd80e307e5134e26584d2870721dc46e88b9070622422f1c3870ce517860278c2e88ab0c5c22a42b980620ae22efc8f9120210f447845dd8632204c1c786908bb7083c5cc45d7843201b22eac4bd069a0d3c16585628ba70c6435b880b074a22922e8c32513b20c822e7c07101e5172e197830a8877012c21d451d869e029a27dc89509720d1a0bec13b02c1045627d851d0229033e067817d0dfe023c3c045c7802e029a2e2c40f15a915e608b81230045140e1328502812315e43768091011e1dfa2bcc6ab0cbe025433e41d18af21b7a0e0c1c103a1170e18386708b7f119c5a944618c3621fa160c375058106a623081a888a3033422845bb895612cc23b8437066613ac58f80b50aad16d6119880e8a23073c3cb44fd801614420d4c23703510e1627e83848a9f07342a745b392b60c922d8c039166116be05380ab00762e022d6c24f09f116ae22e8473059a32922d4c0a1013612022d3c46305420c822d2c4611169168e23182a90c02301c25c840706e22e94638452b85f6266417c443181c614aa0d6c40317fe10c40d6859e8b3316645ea45a1863a0f322ccc5990f15167e19a847a8b3b050c36c459b88c22c6a1a0c34116f505be048816e81970244065459995de19e22cbc465046e06d463c41b9846e06e22cac8f9120211b447f44fd89fa0e4434144fd89fa0e541d087fa89fb1a1c1c3868881ff03fc27e459180720582238c0a106d211c2074c1af01d216422c9c3350f55164606c8171181d121e24384f8897712ec0e781cd17ca301a2c7c57d081a2cac00680a68a970a84430404b84ea012a010c01d00421c5c38482b68a0703f42818a628a2f036401980d68497070c28b824a88a300cc02d444b84ea0b4a207c4510896103c226844711c5103e22588ed081e112c2a5458d869a1c1a159c2b316d627b45f286068b17118463a41ed8842109425d84f703d90aae1558370892f100c24b4589846a17ec01c8602847f08fc06b4585883e13dc57a422395762a741118a68847708ec0908858841b08d40e185fb041a257c12e4583897e22fc04380ba8afb007c00780a68aeb27342ba83a1074e216a022c051008a06b464d457b8dfa1c2a2bcc71d011e1ed22bbc4f704b915d64e688a5139a0e6c432457387b222ea2b7c56f0d8a1aac1c186b68adf15bc38086a08adf0e64625456d895e12f4102456b847229ba0dcc1b904b915a62768b610499159614f83728ac708f44b1455f897612b41014545805a2b0a228c8171042208c41542db85b626321e4c2db1349088611089c2876f08ec59b439d89ae0efa1afc54508a109e6001800f04f108c604287848457156c5d04221940e056450441f583ce2cdc01c80a8837f1b3c387888303fa230a0d3c3a1074e21c20bec0cf0d5904be4e089b9085e260a096c12d085610b44dd412d930a10a44c04037806e157a06ac93105c2248a067c6610dd61bba064cb0b047202aa060c031000502ce0dd81648023028c00840b18286058a008c23d1011))))) (q (q (q (ReplayFast.packedGroup 6 0x76c2c2875509ee12e41f1827f007602a403f8773040e04fc41c83cf0a360d6a112c0b903ba1eda025c0b90096089435484430d490896025801303ba089422186770ba21acc107812916120d1447e404b83ba02e400984d5028612540348bff0b760ccc02582ad0efa113c3ae42ad802602e403482af0172004c24a84d502862ffc19985bb009619ec0eec2b3055a110c16885d103b90b4615982ad089e02e400980690e8a2002159c2b3055a110c352844f0172004c034868685670ab41578c3112c2110c35942af8172004c1578069892a050c2dd800700d601a2157c44f0c090ab615680b905ee0892156c745044b02e435480b9044a0e1c35a42258172115a0f6c20f02522c240ed808b09ee116c1b041eb836a07c20eec6f91111072e0e584f710b1046e095811b004501a620184d509862ffc21982cd00d107560418802828b28741fd814507ed06ce21084b906d506b6003842103da05ae20284070901054e0b582f480d3135403480b50b05051617581ac818707542c040b98026117406181450922122400384bb093202e46188581066a327205cc45d056613543b585ab0286054c05c8074828b051426b80130086030c22e84890f4606cc0eac071066a183a0d9c45d0b021174300871082df18042618007083a12e425984ad036502e605c8206828b004c26b814518620e1426e414589aa2dec201814306820a6c18840c380261174003814516d60acc00580c3054618240b7809b06e105be06181450026117400382b300162dac30482a303aa0f8c0b7836f07020f9c17c41d581860514009800709760f9c15181c103a9030e06184d70ade0be20eac75b05f6055c22e841d0eb60bec256847483830e0417c40c3828a004c22e80070566002c5b584d7018612ec2618be909aa1dac20185ab028609fc1a98111038204a418581d50c1a0d0c2b7835b15d61e020eac90b05750706176814b17fd030e22e82a101860c840e0832b05e50706150845d055a31440e08059000e168c1dd41c188ba0ca20b5c32b064505160a2816b03821a4c4128815099629920e5cb6b000e083c0e1812907c6107c0f58405090208920e0c44711aa0ce4428416f80fe029c01c8007084a107c157862482d7135c009804308ba0e7418c82ad0f4603e424881b700b2285a0a2c4d70026117400384d516f61dac201803d077e0c640b58601062205140a5892d0b5105ae009834100262dec201829b0e0d004e0b7801311ce22ac367839518a5004e168864f02d605bc21f81c10aea30c4338878f18560ebc1eb81d50a8e13741ca87890e6a20dc45681130a521f1c0e5801311322bdc24e81dc8a8f1a6433b86670d661b4408985290d02072c00985470d750706226843f0c9e0b440e0816f02d630c432e880711461a3a32ec00702920ebc2f285cf0c52052424789e308fd193e0b7864f18621374329c6530d8e21720cdc19b10d60bea2e8c5d110be0e54352464f887e05bc618864f10be228c352464f986210fc26e85d187420e1c35945618ac2117c32e85d083bb0ffc0ee462d86562e8a24dc6c315de227a168c49b05a218b4265849b14ca1b3a1ccc6c107321a8a316c49b02de239a24dc16f087e19f436b42f998621372116c3a7071a1aca0ffc2950c3507060b581c1045a090c24d41c182d605bc00381c10c9e091412382130376162c0368c4100be01d42478593065e0fcc1e8838103fe187417c862d06d219c433684470c721fd2336c63910890be60b7867283ff0fcc1c086730c5a19b421f844d0de61efc17c81ff0ec919ce0df843f0cf107060b5816f09ae19cc32782450376070430e83970922117c23f8335065e0b3c1e880a30ade1a0c45588eb1186234c34e884a8d0710fc4588889190621420e0c16b0b1606ec32782450ce605bc61881c10922117c23f8335065e0f5434186cf14ca234a341c43f05f219f633c8395074e227a33cc9d511610be634086670d761a645df86d08383135c0b5816f0ce6193c109858b037609141dd84910fb2117c516847f06660b3c0e08c7d05e60be402e88f71052036a0e0c6710381193e0b582130376193a339c71502d519c621f844d0d1e19be57788068cdb207422388e68cc32d441968bb88cbf0c9c10045178a2e01740b8465781d6097a327c7d904b918b600381490c5a30aa31ac1f3040d18b612a8611091d16c60a285a9898a1824313449f89ee122a0f9c1c303e602ec03f81e8881312e4204836d0903029432b447390d20db20eac00708be0fcc31683fa836716c41b8416f82d6135c327816f03aa11cc33081b3072218d2239c14309aa19b20eac1d502de05ac327867909ae06cc1c08473070a13142c6836d06d615f401d8707056a12cc22f849e88e70e040a18007070a16341b6836b0b52197a13dc3a9101906ce0b789d50ce506ae0d5866f072a1dc20d5c387035505be338816b0c9e19e424084d5028611cc0d9827b0cfe1e443c0816f0ddd06ce0b581430c9e19e42408671000e06cc239861302921e446328780893f31041fd85e5093d19c60b5814308e6193c33c81b3090213540038671070219f413d839e8cfb184c1fd467182d6050c239864f0cf2120426a867d0ce209ee615814904f6157233ec16b028611cc32786790366001c30981490ce3275435c874510cd11ce23982cd0869193e00382130376) (ReplayFast.packedGroup 6 0x8d40ed8045165e01142f9838501660404072840f085104064fd82e51409031641587f7067a204a059c191008a02cc0e281e904360402059c84d0322011411a80430312028c06280b306d906260c480448323064402281c5043617c40f4c5d70771071602283bd047a0efa0c8c045043221342f88189870a24b4585861d072e03ac0c489ca808b086402240b3896a0d3401e842305690116059823507260112080c23516662c14258836903d101162fd8101016611d40e28235098e18742c481c3013a12ec022836706d2064410682b50c9606ec1388919097e07ec0b1420d86920a7449980070c15064622f887504ed01160808475046a071430e84bb0e060e5c0dd847101de058c24782d5008a064431c87f882030404059861d013a083420d829d0c162c2c0038932841b02cc080861d06ce02740e28475007a08345be8119044e0f4c238840f12662c2c234829907f60fcc58a855c841b0da430e4101816611d41d8836b095e0d3425c84b5170208d42f781e1013a029426388af041a04041238b1506190ec6059823508ea17bc0e284bb02520ec424e895b064611a44828b0a893b064428d849d09b9146e0a184dd881e11dc1578a32897724f45b144758bf611d41cb864b01c203d223ac4bb08ea2ce41c58129081e281225dc0b1028e12721c5c38b0ba507160e280b288eb2ce41df44298ba611dc1578ae287170c641c541ad835a10ac2168aca835b2a242148a92816708d40d680b304322d5c0f740b3835a11d410c80b2835b2eac10c84bb109a0e144968475046a131c32581bb0252049c0b1861d004202c40fd8b2b035912ee59c83bc88b7116c447447588ea135c1c283bd002612b610c8ad4894f01bc07a449d846a070c26a8203048e070c26a8634855f30344164191855e06421d2c46900b20c8a1c9cbab000602940f7434785320d1a1c5c393074a0e2c35b43938d8a0e4c4524019846a102c1b5836d0532027400c84a68933118c0c641e383c6237a23ac475070221341c2447584322ce41de81c708e308d40e184d5041a091c0a186348673119c49441e7867221520f1c573119504c60f381e900722c1a08fc2a3026228740f1811e838f16540e3445b8dba1c6c0fe88c6844b0a8c11244578bb20e542b3444f98560bcc2f28b44888f19ac1ca8738887716bc455440587520e44358427784ee0fca1dbc34b07330b4413683d283e72d7c0f98b58823f047c0204347803207a2185c69507221a120e3c47715ad05ae094854a81bb0d1c06e816b0d3d006625e81c6801b006400640c989e203220eac36703a90bf61a682fc84970d9423841f5898e092a010c1c303e90036006802085d7174442b42ad8c3e0baa11ec0a30022086411e8398838b08641db80a5038a06d4185810905590c361f483f286170484001815a85a32ee4330830c855b04841568be285570e141de8ad4847b175417e82d0845f0ebc0a4838707e6173c2ae41f3853e0efa0f2c0650bd506be11e81ae81cb070c26a820f0286080c10380e503c906be0e184d5041e050c101820701ca004c0d781e5846a07ca0d7c1c309aa083c0a18203040e03940d7822f03e506be0e184d5041e050c101820701ca15a42638b69049a01cc0d782ab03e610ec0f284df09ae0e041b683848557083c5848b5702b50726008830a838f071c24082ab039108f600984d7080a070c26a820f0286080c10380e503e608d4117823d049a2da407981af01621e541778ad508870e041fd856e884315bc1dd8ad4883f235c17a4405880a086426a81c3028618741018207013a1642205c219046a12f41a7834d094d102615282950902182430c44058026101426f44078026137a202c38109aa070c0a1820f0406081c07285691166102c05d801708110f9e00984da874f04940da8164873b03c40b84399847a086407881f105a206d4007805d01b10e360c5805c870f0ebc5c08b870f962ee414a830c826304c424b436f8256125a147c5e310c60e8435a4005800a14f4147413d86de0e9c09e436f8d620e34360436185461d6a1adc2a5068b00e41b94343814e008c14a8040833b003408b819c868310fc35843118af610fc0d383988617028c32442d185d6049c08c82d085ef135c2b742eb847a1f5c0f7809f03910b4611e85f7039207a20b7c2a902dd0ace233818c855f0b8417289f8855b15240b242538b82230a0e5c0ab044107062af8230835b020405440b9933e0fca025c40317fe09ac1884013802602e402581c103960a8c0d680691862094c2218789114619da0f6c2a3075e07b20e5c1c1009602e400981cb0f6e113c3b441cb841e04a458481ad03960da427d41ad825206b20e0c04b0172004c15682a300d207040f6c007036607b41b542ad855a094c22784430096004c157829d0e2219ba157c2ad04a6113c221866f0026012c05c8143092a16342dd860d0ea60dc2156c253088602e400982ad00d21b5a156c253089e1a4a129c0b9055a094c26e8395117505be23185ed10c2026c0b742ad81721b82112c3af179e06cc0f6c34d03bb0d3c08d404b8096077405c8013044a110c22781ed055a083c0e1879915de217a156c77900d21d720f6c04b00260e840f68225088607743d7822503ba113c00980b900d2181a112c0b9112602e402580130742089410781c30e5e04a44ae8b090fae)) (q (ReplayFast.packedGroup 6 0x124c26c41279092230417f88e8820f041c2514119806a0e3207ac0c51855039e03f87b081bb0d440c840c58e4a14aa00dc2a303650046057801100361fc2061c0c503a502a645488811726234204ec16911d101be1c4888080c322041cd88d0809f11441fd401b847606bc00d804f0026135c107812901ba05ac155404f8036076c27b83e3003604a41078b090076070c3eb806103b613dc4ae80130022013c054807f0eaa0814103813f049a01c42c081bd143d013e00d8129041e2c240e187d700220da41518013037e039a00dc1af009e006c22f8011091215842c08439065e1d0200dc2f9041e030c1c080110aa20274117877500de004c00d8119024e182407a401b85f2083c06183810022154404e822f00de004c00d84af01eb0dac13f8c0517e21c1440f409d85f2004c09e822d07fa03d406182f9070208b409e8013003612bc2fa836a8037216427880c3041e2c2404e82f903861ec41c0813b041e154400981c3098e2c24030819f00361dd420684bf06ce0bec0a78a1e8187004c0618111186213643538bc90ca5030e42c84f70386083c3eb8013009e00440618c3105ee1362061c0c30911043e009842081cf0c640fe40a585e20db2031c0e716a1013e0d784070026083c0088063009e1e9422b81e50445018e031812702320444203810f0702004c304836d10e609fc0f1841900df135c202863280c7101c008820f021e0e040e18b0912ba029404e823d00de062403180670432079405d83e90ada0fcc1b5813d0c7a19320c4c20f080e0e040878b09014a00440c481e30bb62d5c09f81bd02c908f61a58b8107a609b41d182d102760a7c2ed422d845a126a10cc62b072a15fa0cfc09d014a131c011855b0311043e0d7821880df04ec0ae806f033e2da42af810e846b004c115cc3109b5086620384d70ca60a3c17584cb155907f626c84cb0fd907a619a83f283c70a5424041e1851e0c0a022c3bd0089072616a8488837f179407983fa8313029431041698fa205a43a1413197c20d441e74121960a15ba07ac111082903960d281bc8197224c62e888e818b03144408281050a2122062c283050a20ca059c8410189028e21e86de80df01bc0de4099887a1d22010c59515b500660f481e2802308d40088219003202640368ba703761bd415d84e9091e11ac2fd81110146008400b861107e60e0459b8083079e039405986db0d361aac61086cc8167032c05983ff01ea30840fe86fa81eb21b45da883281971c64065888c81cb004c22d8bc9037d028e00c8219046a026437a80110376123c2fd811908d613a415d8ba7075e30ac05183870b2606bc3d086510c76177430b40998c3a086400c8011098e17ec08c812103c2039404c856b03e203c45e185f7048e09140a38155017601d410382c909560bd41498af9176621e2072cb390bf607840948121022208d410c8019097603940108131002e0724123824500ea06241f9859f06621e5407a81ee831308d410c85fb1672048425d838108e20be4080c59508ee28aa07ac0f505f1039600c85fb0232049c09481210022028c0728051000e04045858469053e0622080c1010aad07f60fe883a839309740a3820081eb0bac1478b910ca5028e008840908162f3a00cc61d0bf6048411a8219167200640dd8a2d0dea2d24123824501ea028c1dd856f15aa001c0098075091e0cbc19a83d1038a28c200cc01901462ce41dd856f0392004c115420d87be0832115c21908e2086e59c81c68393006410c8b39014610820c2c65f04c1040623b818502aa24ca00cc5fb0032086459c856f077611c409482270959006610c84710bf6078400884c70436040414f8b3f003212bc25a84b9069a019c45782d70ff90406008821b09ca027410c84710bf6049c0948119020212bc0e4836b04fe0a54011864d043a195456f86468393086c2fd812909ca08642388227013a086c2fd8121020212ac10c8471025208d4263826f09ca0722080c21908e217ec0f080110202091c05d8207028e052c48c822b00ce14aa115c1190022131c165822b04e9086e04e821908e217ec094801107020da41d98365047a086c2648273044e094a139c5870b860b2a129c3df09b2071423b82528437086423885fb03c2048411a80110202091c05d8197040e052c13b80070596086c139829284ef0f7c10c8271038a2b62138cc3109b108f600883b30702027410c84710bf604a40908235098e08f425581c9044e09be137826308d20b72137c15513e50726264825f0402051c130847703ea10c411381c884bf0c9c12f41c989b20722129c59515c908f62fd821908e207840948101048e02ec103814b044e27ca080c101064e0812113c0130bbd065e0cb83ce843712ec191420d838a2b4a0fac43116a107be2ca8a2a83d307a40f7843d04a507be46283d9116107a646a843d11a507262ca8ae5038b238446683d91179064618383d283130c8423383a48203080c0a38260808b0114174810081671c3446081fd1101027e308848c808b040417189fc807b007c15b4011807a08640088235175607ba01ec011008a027c00140119672071442680450312064410c8011053623cc1564011846a01140c4819104320044597838b125a17ec01e80b3056e006c00f826f03ea1712008c01101460d1a0c8c189008a1cbc0e482b08313) (q (ReplayFast.packedGroup 6 0x50c094821304aa154a029c12902d62ce41098053021a02741098552813b084c04e8549029e08bc04f840f14510276109809d021b06ec2078a70813b084c5c7813b045e027c2078165187628a2029c129042609542a9812902d62ce4029854917562d5c121825501e2084c5548013081e06a44b58a95013a0794137824d0441014e0b58129048e091403a8213167203c412a82510276043402981e9091d014e2e2838502ca070409182b300a5043609481f903f607dc128825502d603c412382451672084c1de83f10c8a112c12e8a6d0b36017c08681651816123c0d582491452004c31b87f684bb103c0b28ad918162964564811106fa20145f7880a825305ac09483fb02d6084c077825d09aa050c2ce874b017509760b580ef02522ce4109825d16ae000c00580bb040215b409f814f06da01d42bb838503d22ca42e2425d82d603bc094821316720a0c10985190aee0974100815b82b602ec00e800b02650976109813b027e01d40f48489038317141c2816502661ef41a2412982d62ce40e0825d09aa04a41fb425d842609840dd83bd081e09745d5814f0eb2030212ec21313e5070659c83bd098a05ac10980ef04f6097426a81430382167213dcb570006255c005827a84bb084c59c825d050706ec20789f284bb084c59c825d0fb2103c554416b96720e2c1df821302d61524512416b9672084c1df838b13dd04e61098143151a13540df846f084e2ae40b58139036a1eec2918a670a5e2a6a140c381165e15ba093c8e9024e2f9a0cdc465046e06d40cd8596824b119409284c30b2e190c5b38b1a813f027c1fb427b987e15b41b8426b86560f520eec2390ad602bc0ee4253844a01ac0ff813502f101ae261806a83ff2ce404880ab03fe017c11041ff8b4e118c150862c83bb05e42ca8975093105de05780b508c60aa464c82530fbe0b4c2ca847702ee20bc45e88f90f060afc551408d87b20dfa035c4d500d6050c20184950b7622ba034c1dd0ade0eec04684c309aa0dbc0358069080606fc1a981fe811b326404641dd9932023408dc4d500d60f040a1840309de22ca046c59511fe1e0c04688f8806b00d402c40b5880612540a18835066602d40d8847a816b050c20184d5098612542dd8511106a0ccc2dc811b04d6107405a857682bf057c27d81dd112909de09987bd0dd1036e0998c3b01b509d62ac80d684e70e8c19240e789aa039a12fc25f0401073625e81cd039e11cc1b681bd014d0936057824d04e6023c38f42738daa1a4422086f70db509be00880af0f71026604c874e84c708c459580ba84a715f417e424d8376050c2a9424b837605ac37a8261094e0b3c23f849e83b706ec2c5848f08d61e0c0ed423d89da0db211dc3ef11c108b60e2822c845f13dc131422d91c21b8c45e838f07dd04f632c84c5027a0572115c4c5036a09545f585ac843304cc0ae42118972065a06ec29f0696037409d8201048e065a107c1f104120f7431142098472091c32b41ff87be071457041fd897212f4457406380c6042206ecb5906962e9404d80dd0045079e0a184d50016012415287b102c212f437441d5839e01fc0ea41e58e5211043a441e38f6a10f43d640b3816623740f3882a83b7084447f41d5828613820becb5f16b20efc152829505e205f401141d3807204ca073c0e709c1045e09d811702b9030606081610bb600b41b841c381de1cea0b5c14309aa09842ce874b187d014e304816a807f014c0918049054a028401f41bf803a073409d87b0837b07fc31041b3967e14742b2417f82fe05820c4c18915a905b6255816c80970ebc02541af8072267405341ab84121ef20cfc4df08260f945d74095880e025410e41938376123c61584910b2615da04ac0950bf6006c33a870f0d9e10ec0c941298426050c2ce874b16dd02560098095036a06ba04ac095002617ec094819f11421b9c33584470325067e10983af00be19fc3c88395144904a600980cb09bd025600985fb012a06d44298c31073e136204ac095025106760dd8852833714640ce819e82531e043b781290cfd02564508baf0e66025437341898cc6194c45081aa82d70db4239884f06d5057e1a68602828b026c125413d8022265208ec0330bf904361a583990239012e5c0844e803708d4182823509aa1dac201801b009628740a18495086e0bb4072815e8097012c11a40cb81960e541c88692819709ec35c401b8022062409e801b0806287424b8c03112e13bc14b82a3080608e426186650c4e0754378401b8312006c06541098696065a065c13d0312084c065846506ba165c086816b0211032e09e80130f4605e426f857b10ee032c242413d831204f400dc4070702006a09ec407027a0bda065c0cb08da27fa09ec189080e0e0400d8189080e0e040d987a3002604f420184d5028a225c0cd8255143d04f620387a3027906ce0d981b50026017c1098a28836718fc20383810312004c0cd8a1e831306cc20380130376012c0c48727090a0cec15741b3802606be10985b90455036e05080da82f303c411c8516809713540a1804b143905a606f8200823b05a45ac41098212225c08e81790abd043612282430219067e1218178832303ac39d418986160ea4318416b854e0a5c2da41698afa0b4209ec169074204f20b4c5d109a61b8209ec5d109a6224a094cbdb0742) (ReplayFast.packedGroup 6 0x293404f809d09aa042c3c18a3c813b28ec04e8a4b07f20bac30883310359027617882ef148a291c208842d11c9018e109806281330254109804f193200e400c8053167215ac28c80990376033c3ac894b149a02743dd854f044d026602482130a3208040e180bb003a086204ac213009e00e400c809501d60262040c013010102660278562812b084c2b580950132033c04eca3b148628d42908a3c8133084c64c817e812b084c28c82010386056a027c0390032084c0a1804f01561e4c10781f10ad60d540a781f703f60e740828b2b123612fa027c213009e053c031c1f1019e28fa027c04f04262ce404e80628103033c526406381d607c40488a3e809f084c28c804f00c6004c0c44063842614642b581431672024452582eb00c606ec0a38303149a28e421e812900df01bc4544063842628fa027c381080e084c2b58b390122273a01cc2130032014c59c84c5075e2cbc0e68039009e027c07384730326029c03f8201048a091c0a4807504aa07a4091404f8426014c00c83af165e00e459c813f0286064c0318049029e052c0d981c3009e025403a81e903dd018e00c805302860ebc07a40398c3217a4257834f054a06fc1a140199672084c01c80190ade0eec03188290156020c03f80990402091c040409b8152083204cc213029e0644040cad50026065c10640638426014c59c8019077615bc52580390092020403181b50376055453b8ad500260264478408184262ce42b783bb0136269c26a8167027206fc30a824704220d4a031c21300a62ce400c83bb0ade018c0408245048e01d40528ba70b16123c0ae87c306660bca052cb390ade084c1dd80a50153004c56a40a5842615bc1dd81c681370f7c56986bf04fa024c43785ff10f502064d3809f04c208042af80df032e08c42aa820c80c7084c0298b3900320eec2b78039009204ec56a80130ade08ec1eb81310389006602980390092084c00c81670286185407380a08033131402980391672084c0508081036a06ec0a7809f0032080412385ad00c6037431184c50b5a095412781bb07be08ac59f80d905de11dc18e833680c7091c541810901b608b200cc15505b20c9c2ac883100c601fc5b7817100e221ac581829f167e0e04177809b038a0064138409b951e29e456d8ac701f62af2040c21300722ce464c808101362e9c2d2886b01b6076c478409b8426014c01c8b390142020404d80a502ba0614123855908b2091403a8049020e045c2bc81bd0592051418480a90041041e04080a50426014c01c8b39098a027c0508185048e04f4264810907ce041a040c0a50426014c01c8b39098a02840c282470ab2116402480a70102042426483e7045902961098053007202842628049027604fc30480a5048e07dc0fd8075097e163c11c81531672084c5d38a2d091e114408483351552004c0be41539672084c23b81239556043611a8594814b2ce41098261014a08e40c880cd0dea042401080db802628a2052c21304c20c9c024813b0c122ce42be8431059e0f3c05281b9020e02a60098aa8814b3264109813f167225ac1258c9905ae084c23e810c8143131402480a10276027c11e40a18c120294020403980a62ce4109803909aa050c05881bf036a058409981e702d500e659c8213007205aa01fc0c904bd00e610980a1007206ec0da8053098a027c05480db048e15640918641007e037606e8468807f2ce4109809d007d048e0d7816081b7084c100855900fe082410984d08153084c07581bb036a2ce4109820100c602a406f8122815302ec1b8801d0f7a0582050c039037606d459c8213028e036c04580a10ade0eec56a8a77002602a404cc0990226078a050cc9901b600e40a3813b036a014c4b581530426082405081bd06d2026c011862305920bd20a9c1b51672084c12b8173048e054a0b9cb39037605cc109822714e1054e31186610352025414f815283530f7c0bec1c5144d05ce2be81bb04260b3c218832703ea2c0c16b810d820e004c189810c81b72ce410980db02d715bc1dd89ee825321f433440db8072084c06d80eb84aa275a06dc03903762ce410980db0472035c0758109013a008206dc039028e06ec0298b390426036c091806302fa0d2c0e780888247084c083801314e1041e109802081b706c40dd8b3904260b3c48f81f50ada008427f80948073084c01c8162813f12bc0fe40399672084c01c809e813b004c4f9403f87be07144f840398072084c4eb4039898a02740fd81f70276091c0298b39042600fc08480db02ca162c01c8609097e163c0de838105f2008623b83df038a008206dc1d302c900fe04e8251098a07ec0fb813b00a6084c08380db007e182402084bf052a103206dc13b0426036c0b24107898a0b3c0b981650a560bd41b18295020d0276109816304262ce404e809e821b2b2456c8a5904462b3c1be87c8813b027411b82130aee063204ec213013a15b409d827702c902761098b39013a027e2b783bb154d0276109826101be02ec043819700160c9c09d8b3906da0e040b2813303722aa400980190475014e1098129048e014c0a1809d0006002c00780bb08b21c1a04ec1290426014c26a816b013a050c123809f0c46043422c83f7066a1f3a086c21300a602745c781430252091c04f824f0176002c27e85da813f084c058409d80a6)))) (q (q (ReplayFast.packedGroup 6 0xc540238059018e00945468097004e0b8c1ac850b0a7a0a4453984111521011e01589e0801f011c00783cc808f147c543832d005a28ec530807b14322a34012805b018e025c2838515008e0c3a03fc26d13ce2c0203bc02d147601ec53040718582142404b406b806201fa01dca8d005a28ec1ac8025160a026c355402d805a026401d808306d601aa016c09513c200b400880a6807700ec03583571512026454682df00e20fac01280b5101a0eac27482a30a9a2a4429f8077058900ee01d8080813301c404a809913c101ae04a806a81332d5c1d7806a812b28640668a6a8103278403fc2ed000501f603e8a6080d301fc016806880e329ac03880110156033450c407193c22d5c5488099151a009404e80b3054602dc176809500e20b3404083ed14d614c4547408180261b12038ca91151a009429580c5010201c4547855906ee294204ac4e7012a031413540b7952202645468025151202d458280130d6d02d61ba8379151e2dcc52840b3951a00945438b8105e62c0454583170d2e028e1f68a6b07c22a3a04ec099170e025204cc02512fa25fc1b48a87013a0ecc04c831513c215145448a91014602b416d81ad01421c0c059815d01a6121a059c369150e027404c831513c215145488a89015a0b6c01283b30146028422f8186815b09942a0850501530a3453980a582aa2a02050c0a10d961b32051c46302de0d745fb40a1887e028a04ecb5713c1026e0098a90813328642288a6a812b00941ef86bf151d0206359807786821ada012c02514d6020403b80f2810329ac070816880ef01dc0128a1914d625f44bf80ef13c2096419c852480ef009450c8a6b01f227845418a80804b278450c8a6b019a28ec530807b01a2031c0408a8912fa25fc015802500ee294405e8a8d012a0fac1f88a8f09f20df41ed83c515160c745cb8a80812b02045448a1914d6033451d802500ee294405e8a8d00da2a1c530807b01a21cdc547837d0792150c58c80b6804b28640158a6b019a28ec530807b018e0204544897d12fe2a04552825502aa06d40d88b97150a29cc081831f004a05d4543850314fd01de5358a190a920b640688081151225f44bf809500da2a1c54884f904ca004c03b8a81031e121c072409594d6037c05d801f143201345358549019a25fc050808112fa0bcc044c0d109f2222c18f82b881032864535897d12fe27842a482ef00222a3408e8a3b017a294406f808101a2022441e80bb013e007c1f9833109f215742d083d281132864535897f13c215241778011023a28ec54680bd14a20204176837301e20482040c011009a0074587405d834a0cbc48f402985ca2a42002ca91062a01740bd8a8102aa2ec40028a7314fe0a1c14480fd022900160aa8bb114e629fc014841101fa001203bca89152606b45cd848306bd01b617880310bb605542a9406b802202aa034c0110159018e1e28a6080bf254c4a884f880a7084c05a404f8b9e278c48f80888093078c3d34043867e03a2011c0230c2a16f2020c011003900fe26d84cd101900f657484da8073256c2db8320806b0ebc2b24033801600f200ec213003a00cc01a87a300d600fc11a8038807f084c0f585bf033500e61098040806b00d43d182131672108400983bb0ade01ac0e3403584260a8c08d835d009d00ce00e87a3042600cc00e80b5046900ce109801d098600cc04f8039167200fc01a8bab018100fe1de8385165e02ac0488a4a80732ce41df838b0f462ce410980b5038d00d6109801d00662ce40b181bb016a00e2019c01d042604ec0a18033029e052c01a80490a9608d401f804303e2066c0ff404382862ce4109856f0776010c2c581c680871e8c021403f8a9608d459c8213044a0d843048827004100d60a18549033211e4109819919322ce411a87a308ee16543c18a9e8067007459c84c3042600cc01a83a700a602ac064803f0026108449f8178807f084c0208b3905020eec3d1803e80a7084c1d38143044a013e3d1823500872ce41098068806b00cc00e8b39042600d41de838501562cbc021810f007f084c0a1821a806b050c11a8143003a2ce41098035024a00fc02181dc807f084c00e8125167200cc0a1803f0376095c080403f803a00fc22e87d9031900fe10981251672050c0bb805f020100d659c83bf02be1e8c0594033828600741098033074e00d401f8143046900fe109803f00831e8c129403f9672084c2b783bb0f46071a01ac01d0066050c11a82a316b208940a18b39042600d40dd8020806b04ec109816502560102019c01d1672084c01983bd070a292c01a8213015100d659c8385077a050c10980910086071a019c143046a084c00e8033024a050c01a806d03b900d61098143167200d40dd803988ee16544fa40358426007409281430fc20b4c59c803902ca00d415d8c0b03a211dc6068a2a8073084c4e740339672084c1df838b16be026a00ec21300a60b6459c80190072013c64c80630156032401f806d03d607c4078820902f209d41ce8623020a00cc6148b4b003a01dc0e781d50c220cc41968133040e05b418f80810b2a004c53d8a91157e03ec564408195262b7453e8ad115822a7c0d68267005203fa031c039003202640318255049e035c04c80530032084c01c804f012a0914123806304aa06d464c8b39010201d4048894b13be) (ReplayFast.packedGroup 6 0xdc00084c3098213cc0098159004a072420789aa804b00dc0188001005a130c2608025081e04b40db88f9089a1cfa012c025002700e40098930807300dc00084c109e623e40268039009500de25284a1086600dc372404d8002130c26084c5009900de279800109861304262814f028e24d4498890d002600dc2d9804d8562030c4904037802600044ad89270986130401b81a11242244c208845311d1011617383bd125500c6018817b000200b401d80d5000200b426084c5006e011201dc00109e621ac01d895b006e0c8201dc15913420564000802d05c226aa018c00109861314279803b12820ac4192826d056e00c4481403b800200b41728942800700b426184c509e60b944da8003124500360068033926200960ac89aa801b0004003c2e10059000e1588033001a00c413940018006000400389aa80070004003815912610006000815900062422000c003123613044d584a50942053c000803b134210b421b80248077130426282ef0886269a001c4a50942000c01d804d009e0b340288436809f000c260803b1356004c02688f9009e0004028c14f1235013e216842b13420ccc4d6404d80ea2de4027403b894212a407080df0409000e0a6825b0006128425480f7030200ec070820a8007053402884a5094203b40268003086e0b34309404d8982006447c814d00a203b40ac8931121e10b4215804d126a18a4581405184b612842548ab514aa082a001c4a5094201cc001404f894212a40d18202809b248c19989348097243c491842f126900f63e881130ead00ee5fd891e806b02bc017c01911f1009e08c8bb30849008e0248383062200ec21e88f88043120c555401b842607c2004c01d0012171a00bc01700361e8c2c5819d005e1354010401b802e06ec05840178376124424784ef002e007200cc40707020e7c013801b0222008c009801901960dac1b98b4706b612e425e834d007a136c2668c310c5e1e4408f85b101cd009e21d8023804600442cc839f0026067a011c21d073e004c5f8827f0096032a010c133042606fa00cc43b0546032a002c0130116012400880050126023c0268019004223b406b823f0466085429487da8043009c47c843d1152012401088d1071e008a010c8f9087a009c20780350c320d2c093401980920044002808f0026013447c8007004210f400c87ea8047013c0f98022809f014446840218092022c0088005011e024c0098021017a009c02688b9009e237402a8b59189e232202ac8dd11f222e426788ed07fa0044002827f00a90066109801880ab0fbc20b837b026d013e07887ee8043009c0268021009e234407887ea809f22a4024838f009e2d64028cc4f1181013e20788ed053e008e19e88468043103c013804d11f21184024843d1172133c011821300a223745fd838f0042013c464829f00aa17241ea405191f6103c01388f908c2001c01a86190bd20ebc0768847095e12d425c834d06960a943cd861b0462232409d82ff13a6294c1768936809f237445c8b5900422322011c40f009a012400388f91172133c02786190bd203b425784b5069a0d3c15282630045013e45c88dd004223245ac81f3076d00861c783d915ce0f2c1e3808c80330044078801909d60082026c5f90e1900d62078035004d012605086d30d92112447c40478126312200dc4fb003500fe3c687b48077069c030402d815e20bc009803e8057084c28c40298cd21c840498730804f004c3574025802623e200fc3b509c9005e032806708fd003e04881ca8017152406c40058ae20122001c1a5042d00064f0800100d6000c5468001000a2a2c0168a3b004a2a1c013826705c60c5c1ac828b0a7214ec1e185371522004c1d683eb0145000e0008005004a0bbc4ab8549150e18e419180290d0900060018a6b000200b44bf8c3f002e021c0428041009d000e4f08a6b0002037c002802d12fa25fc05d809f1732298400b800b003e000c00e883d09d218641e9800f05e6022450c400f94d60014545802507e22a3c54883c500261af2000ca8914d625fc528800106fa0de45478a8d01c60fc407b8a19009a0102000c001000a2a2c544803b0a1e2e0c180800f00c62a3a007ca89000a2a2c1348a5100560b1c01d85130a5a109c53580e3001e178453f8593150a0904530400f95120014545826914a200ac00782c680772944012807c805700b451d80250a862c643d9400194a20c540168a3b00f200145458a8904d2009418b8a19150e2ecc4f08a8112ae060c0c58a8d14fe29cc1bc800101fa14ca007c1ad1521001653589e1143200ec543800f0056000c16c82ef15122a441328005015a01dc16181ad008e14345408051004a01740ec8a5113d62a3a023c2650a6a02a2002c00f143200ac00182ef151200ec543826505b200b451d8a6100f6001201dc9e100da003e0168a1913c200ac007803b150e0c6c176807e807700b413f83730075003e50c89e10056003c5478a8d005a28ec5448375008e016c18a831b150e0f2444281d6808f003c5478a8d15120dd40168a3b14c201ec50c8025018e01c4543831b07da0f6c1e18a910b9606b421a86b2801f003c50c831b063a011c0168a3b14e62a34543835906e62a442128b050822004c4404047801e28640238057127a2a02023c9e1014a00b450c800f06362a1c51d8a6100f6)) (q (ReplayFast.packedGroup 5 0x2f0c005891d0081001e00f884309c6087c0088021015629340168a450b6e001c52340218042012400880ce8093022c02440218116210c018804900220082024c0f112f50086009808f004100b6172802c802f004400b4019803223c2002c019000900f600c803c801f0064007404580321732021c0190cb500ee00c87f080730064480403780321f7201ac0190f8100ce00c8722805300643ed402580321f12011c0190bcd008600c871e803b006447f401580321d42009c0190f7100060008af8801b00045fa40058022084c00e84eb07be07144d44003888a00b2000c045001a004c1c084f5098213142638001015619941798003059a005422186130add000e006801307020114262800105e6131c3c984c1017215ba000c0450006000426084c509e6123400989490e260e042b783f30bca003426182f3066201d400a8004801b0094022800305da1b9400084f30916004c26084c503c20bac0068151004226aa00ac003094a12840a04013802a004c3228001004a0bbc4c94015806e0af400186e5004a054400680348007009401b8157008a009400a800109e6124417882ef006e000c26184a50942130420f8005800a266a00ac003008a00640128001098613d426084c509e6131c011803b002a0bb44bc89b706b21dfc44081130ade1cc41f985e500650056001803b002a008c00c8001098613d426084c509e6131c37180910ade0e243bf888112f200e44b9811301da00cc014403b937a008e0018023006e000426184a5094213042798491007610dc002403b82a20092011c003008a006401282ed002600ec000802312ed00ee00089908047130c26084c506b2104444040138002265a001c0010006265c000899b006e000c02180448007004c26080190dc6130c26280030046012401d8945082201ba01dc0250702011426084c5098e02ac08e806900760fd42b740498702011427a84f3098e017c08e897280070e0402284f50982131427984c70006017c08e844280470e0402284c7129a04744b64003804a00dc0a88381008a006400084c3094a128426084c509e6131c1768491086e008c47c83fb023a000a022c0250a92004a021c02512ae009400084c3094a128426084f305de124420f8005017e012201dc037004a12842548043125d00e64df89bd13720dd400a40378002262a019c5e1032900c600c86e2804b000448b4013800224ea006c12d025d000e4a7842d128d000600084c1098a003401680330006004c1998527008a2482006c013000209e4001c0250066000426184a50942130421b840f036e003449181550076000a009c013004b053c0a6891a8027) (q (ReplayFast.packedGroup 3 0x6c401089590016167c24a400b80323064237803280070fdc00880070426095400080030286135425b804080070084022822912b2008a000c007001600b400e8001005e0034001854b05420ca409a893c800306d4016801d0016009c00381bb0022005423b810d003e0004007401d800e0044018800b005a005401781bb0042118c00e810d080232640098959004a00d422a8046802b00bc0dd8011004207b4001803f12b20052006c1bb002200fc010800d12b200a2016c007037611dc086821315b9007e25989c7135d005664c80288017001c0da81bb002200bc0098019002a140401c4007803e087c00380f10472) (ReplayFast.packedGroup 2 0x15e00ec00080430009000600380110026001c00080110006008410980170016043423b8a4f135e0022005cc99002200840ef89590066008c029803c8003000400d4003800e00ac1218011002600844ac8036800300440038013000e000c0da81bb0002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19858 : (runProg 6 (evenMask 217) (s19858,get4 s19858 0) p19858).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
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
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2051 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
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
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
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
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4404 := (m.poolC true [28, 50] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4568 := (m.poolC true [41, 49] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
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
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 23, 36] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h8 h15 h23 h28 h30 h40 h46 h54 h58 h61 h63 h64 h76 h77 h84 h91 h104 h107 h110 h116 h117 h127 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u5 := (R u8 (R u7 Z302 7) 8)
  have u3 := (R u8 (R u7 Z303 7) 8)
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u20 := (R u84 Z970 84)
  have u27 := (R u91 Z1341 91)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u206 := (R u190 Z3873 190)
  have u207 := (R u190 Z3874 190)
  have u208 := (R u207 Z3875 207)
  have u210 := (R u190 Z3876 190)
  have u212 := (R u190 Z3877 190)
  have u214 := (R u190 Z3878 190)
  have u205 := (R u206 Z3881 206)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3433 u208 208)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have u32 := (R (R (R (R (R (R Z1632 u16 16) u24 24) u28 28) u30 30) u64 64) u160 160)
  have good : Claims4 f s19858 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z5671 u63 63) u127 127),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u91 Z1388 91),(R (R Z6867 u4 4) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u57 Z2518 57),(R Z4480 u107 107)⟩,⟨⟨(R u65 Z421 65),Z5777,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1723,(R (R Z7578 u24 24) u28 28),Z1723,Z1723⟩,Z2878,(R Z4821 u76 76)⟩,⟨⟨(R u65 Z840 65),(R (R Z5872 u63 63) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1893 u5 5) u39 39),Z3322,(R Z5023 u107 107)⟩,⟨⟨Z1104,Z6422,Z1104,Z1104⟩,Z2242,(R Z4044 u76 76),(R (R Z5381 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5699,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1447,(R (R Z6993 u6 6) u28 28),Z1447,Z1447⟩,(R Z2610 u116 116),(R Z4576 u117 117)⟩,⟨⟨Z484,(R (R Z5798 u107 107) u117 117),Z484,Z484⟩,⟨Z1750,Z7667,Z1750,Z1750⟩,(R u121 Z2949 121),(R Z4861 u76 76)⟩,⟨⟨(R u84 Z901 84),(R Z5998 u4 4),(R u84 Z901 84),(R u84 Z901 84)⟩,(R (R Z1971 u104 104) u110 110),Z3501,Z5206⟩,⟨⟨(R u71 Z1161 71),(R Z6542 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2258,Z4200,Z5403⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z5736,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R (R (R Z1574 u15 15) u23 23) u27 27) u32 32),(R Z7122 u24 24),(R (R (R (R Z1574 u15 15) u23 23) u27 27) u32 32),(R (R (R (R Z1574 u15 15) u23 23) u27 27) u32 32)⟩,Z2669,(R Z4660 u117 117)⟩,⟨⟨Z609,Z5826,Z609,Z609⟩,⟨(R (R Z1787 u3 3) u39 39),(R Z7747 u28 28),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4883 u76 76)⟩,⟨⟨(R u84 Z950 84),(R Z6070 u6 6),(R u84 Z950 84),(R u84 Z950 84)⟩,(R u40 (R Z2051 u39 39) 40),Z3644,(R Z5299 u117 117)⟩,⟨⟨(R u57 Z1242 57),(R Z6710 u116 116),(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R Z2294 u76 76),Z4290,Z5540⟩⟩,⟨⟨⟨Z298,(R (R Z5757 u107 107) u117 117),Z298,Z298⟩,⟨(R Z1657 u128 128),(R (R Z7322 u28 28) u77 77),(R Z1657 u128 128),(R Z1657 u128 128)⟩,(R u126 Z2813 126),(R (R (R Z4750 u63 63) u76 76) u127 127)⟩,⟨⟨(R u71 Z739 71),(R (R Z5852 u63 63) u127 127),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u40 Z1824 40),(R Z7849 u116 116),(R u40 Z1824 40),(R u40 Z1824 40)⟩,(R (R Z3118 u116 116) u128 128),(R (R (R Z4902 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u84 Z1020 84) u116 116),(R Z6270 u77 77),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3868,Z5355⟩,⟨⟨Z1322,(R (R Z6808 u4 4) u28 28),Z1322,Z1322⟩,(R Z2449 u107 107),Z4404,(R (R (R Z5597 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5676 u107 107) u117 117),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z1392 91),(R (R Z6891 u6 6) u28 28),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2547 121),Z4492⟩,⟨⟨(R Z436 u77 77),(R (R Z5782 u63 63) u127 127),(R Z436 u77 77),(R Z436 u77 77)⟩,⟨Z1730,(R Z7590 u28 28),Z1730,Z1730⟩,(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z4840 u76 76) u107 107)⟩,⟨⟨(R u65 Z849 65),(R (R Z5970 u4 4) u16 16),(R u65 Z849 65),(R u65 Z849 65)⟩,Z1908,Z3413,(R (R Z5041 u63 63) u127 127)⟩,⟨⟨Z1112,(R Z6456 u28 28),Z1112,Z1112⟩,Z2246,Z4076,(R Z5385 u107 107)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z5704 u63 63) u117 117) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1497 u77 77),(R (R (R Z6999 u6 6) u28 28) u116 116),(R Z1497 u77 77),(R Z1497 u77 77)⟩,Z2619,(R Z4600 u107 107)⟩,⟨⟨(R Z488 u76 76),(R Z5805 u107 107),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨Z1755,(R (R (R Z7695 u24 24) u28 28) u116 116),Z1755,Z1755⟩,(R u121 Z2953 121),(R Z4865 u76 76)⟩,⟨⟨(R u84 Z905 84),(R Z6008 u4 4),(R u84 Z905 84),(R u84 Z905 84)⟩,(R (R Z1976 u104 104) u110 110),Z3519,Z5256⟩,⟨⟨(R u71 Z1169 71),(R Z6560 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2262,Z4236,(R (R Z5407 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z5741,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u91 Z1590 91),(R Z7131 u28 28),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2677,(R (R Z4692 u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),Z5835,(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142),(R (R (R (R Z675 u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1792,(R (R Z7752 u28 28) u116 116),Z1792,Z1792⟩,Z3018,(R Z4889 u76 76)⟩,⟨⟨(R u84 Z998 84),(R Z6126 u24 24),(R u84 Z998 84),(R u84 Z998 84)⟩,(R u57 Z2095 57),Z3665,Z5305⟩,⟨⟨(R u121 Z1271 121),(R (R Z6725 u4 4) u6 6),(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),Z4302,(R (R Z5555 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 Z327 71),Z5761,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u1 Z1672 1),(R (R (R Z7360 u28 28) u77 77) u116 116),(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2821 u117 117),(R Z4782 u76 76)⟩,⟨⟨(R u71 Z751 71),(R Z5858 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u40 Z1835 40),(R (R Z3123 u116 116) u128 128),Z4946⟩,⟨⟨Z1032,(R (R Z6308 u16 16) u24 24),Z1032,Z1032⟩,Z2177,(R (R Z4000 u32 32) u76 76),(R (R Z5362 u63 63) u127 127)⟩,⟨⟨Z1337,(R (R Z6833 u4 4) u24 24),Z1337,Z1337⟩,(R (R Z2453 u107 107) u127 127),(R Z4424 u32 32),(R (R (R Z5637 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z5689 u117 117),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z1424 91),(R (R Z6926 u6 6) u77 77),(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2576,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z453,Z5786,Z453,Z453⟩,⟨Z1738,(R (R Z7595 u28 28) u116 116),Z1738,Z1738⟩,(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z4847 u76 76)⟩,⟨⟨Z864,(R Z5980 u4 4),Z864,Z864⟩,(R Z1922 u117 117),Z3427,(R Z5047 u117 117)⟩,⟨⟨Z1119,(R Z6502 u24 24),Z1119,Z1119⟩,Z2250,Z4092,(R (R (R Z5389 u63 63) u107 107) u127 127)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5713 u117 117),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u126 Z1535 126),(R Z7031 u6 6),(R u126 Z1535 126),(R u126 Z1535 126)⟩,(R Z2660 u116 116),Z4624⟩,⟨⟨(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z5810 u63 63) u107 107) u127 127),(R (R (R Z514 u3 3) u15 15) u27 27),(R (R (R Z514 u3 3) u15 15) u27 27)⟩,⟨Z1759,(R Z7720 u24 24),Z1759,Z1759⟩,(R u121 Z2957 121),(R (R Z4870 u76 76) u107 107)⟩,⟨⟨Z910,(R (R Z6022 u4 4) u116 116),Z910,Z910⟩,(R u71 Z2021 71),Z3611,Z5275⟩,⟨⟨(R u84 Z1213 84),Z6572,(R u84 Z1213 84),(R u84 Z1213 84)⟩,Z2280,(R Z4264 u32 32),(R Z5413 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5746 u63 63) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1635,(R Z7217 u28 28),Z1635,Z1635⟩,(R Z2691 u20 20),(R Z4716 u117 117)⟩,⟨⟨Z692,Z5841,Z692,Z692⟩,⟨Z1814,(R Z7758 u28 28),Z1814,Z1814⟩,(R u121 Z3046 121),(R (R Z4894 u76 76) u117 117)⟩,⟨⟨(R u84 Z1004 84),(R Z6162 u116 116),(R u84 Z1004 84),(R u84 Z1004 84)⟩,(R u121 Z2126 121),Z3752,(R (R Z5312 u63 63) u127 127)⟩,⟨⟨(R u121 Z1279 121),(R Z6742 u4 4),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2345 u77 77) u110 110),(R Z4372 u32 32),Z5575⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5768,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u65 Z1695 65),(R (R (R Z7451 u16 16) u28 28) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R (R (R Z2850 u23 23) u39 39) u63 63),(R (R Z4790 u76 76) u107 107)⟩,⟨⟨Z800,(R (R Z5862 u63 63) u127 127),Z800,Z800⟩,Z1859,(R u126 Z3199 126),(R (R (R Z4990 u32 32) u63 63) u127 127)⟩,⟨⟨Z1070,(R Z6340 u16 16),Z1070,Z1070⟩,(R Z2187 u110 110),(R (R Z4014 u76 76) u107 107),(R Z5373 u107 107)⟩,⟨⟨(R u91 Z1372 91),(R (R Z6845 u4 4) u28 28),(R u91 Z1372 91),(R u91 Z1372 91)⟩,Z2487,(R Z4448 u32 32),(R (R (R Z5652 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z5695,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z1431 84),(R (R Z6961 u6 6) u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R Z4552 u63 63) u127 127)⟩,⟨⟨Z472,(R Z5791 u107 107),Z472,Z472⟩,⟨Z1743,(R Z7646 u28 28),Z1743,Z1743⟩,(R u57 Z2945 57),(R Z4854 u76 76)⟩,⟨⟨(R u84 Z892 84),(R (R Z5988 u4 4) u24 24),(R u84 Z892 84),(R u84 Z892 84)⟩,(R (R (R (R Z1949 u6 6) u46 46) u54 54) u166 166),Z3446,(R Z5052 u117 117)⟩,⟨⟨Z1126,(R Z6524 u24 24),Z1126,Z1126⟩,Z2254,(R Z4108 u117 117),(R (R Z5396 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5724 u63 63) u107 107) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u126 Z1542 126),(R Z7085 u28 28),(R u126 Z1542 126),(R u126 Z1542 126)⟩,(R Z2664 u116 116),Z4640⟩,⟨⟨(R u91 Z531 91),(R Z5814 u107 107),(R u91 Z531 91),(R u91 Z531 91)⟩,⟨Z1763,(R Z7737 u28 28),Z1763,Z1763⟩,(R u121 Z2961 121),(R (R (R (R Z4875 u63 63) u76 76) u107 107) u127 127)⟩,⟨⟨(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27),(R (R Z6044 u6 6) u16 16),(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27),(R (R (R (R Z942 u3 3) u20 20) u23 23) u27 27)⟩,(R u40 Z2041 40),Z3635,(R (R (R Z5284 u63 63) u107 107) u127 127)⟩,⟨⟨Z1223,(R Z6646 u116 116),Z1223,Z1223⟩,(R (R Z2290 u76 76) u107 107),Z4276,(R (R Z5417 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z294 u72 72),(R (R Z5752 u63 63) u127 127),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨Z1646,(R (R Z7255 u28 28) u116 116),Z1646,Z1646⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R Z4730 u63 63) u127 127)⟩,⟨⟨(R (R Z702 u77 77) u110 110),(R Z5848 u117 117),(R (R Z702 u77 77) u110 110),(R (R Z702 u77 77) u110 110)⟩,⟨Z1818,(R (R Z7766 u28 28) u116 116),Z1818,Z1818⟩,(R (R (R Z3092 u58 58) u64 64) u188 188),(R (R Z4898 u76 76) u117 117)⟩,⟨⟨(R u84 Z1013 84),(R Z6240 u77 77),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2151,Z3823,(R (R (R Z5351 u32 32) u63 63) u127 127)⟩,⟨⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R Z6786 u4 4) u16 16),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,Z2402,(R Z4388 u107 107),(R (R (R Z5583 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5772,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u65 Z1703 65),(R Z7528 u28 28),(R u65 Z1703 65),(R u65 Z1703 65)⟩,(R (R Z2873 u117 117) u127 127),(R (R Z4795 u76 76) u117 117)⟩,⟨⟨(R (R Z810 u72 72) u76 76),(R (R Z5868 u63 63) u127 127),(R (R Z810 u72 72) u76 76),(R (R Z810 u72 72) u76 76)⟩,(R (R Z1869 u104 104) u116 116),(R (R u126 (R Z3210 u110 110) 126) u128 128),(R Z5008 u117 117)⟩,⟨⟨(R Z1075 u117 117),(R Z6394 u116 116),(R Z1075 u117 117),(R Z1075 u117 117)⟩,Z2198,(R Z4028 u76 76),Z5377⟩,⟨⟨(R u91 Z1384 91),(R Z6856 u4 4),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2505 u104 104) u128 128),Z4470,(R (R Z5662 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z5673 u107 107),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u91 Z1389 91),(R Z6870 u4 4),(R u91 Z1389 91),(R u91 Z1389 91)⟩,(R u121 Z2535 121),Z4482⟩,⟨⟨(R u65 Z422 65),(R (R Z5778 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1724,(R Z7582 u24 24),Z1724,Z1724⟩,(R u40 Z2884 40),(R (R (R (R Z4837 u32 32) u63 63) u76 76) u127 127)⟩,⟨⟨(R u65 Z843 65),(R (R Z5954 u4 4) u6 6),(R u65 Z843 65),(R u65 Z843 65)⟩,Z1898,Z3323,(R (R Z5025 u107 107) u117 117)⟩,⟨⟨Z1105,(R Z6442 u116 116),Z1105,Z1105⟩,Z2243,(R (R (R Z4048 u63 63) u76 76) u127 127),(R Z5382 u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5700,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1461,(R (R Z6995 u6 6) u28 28),Z1461,Z1461⟩,Z2611,Z4580⟩,⟨⟨Z485,(R Z5799 u107 107),Z485,Z485⟩,⟨Z1752,Z7672,Z1752,Z1752⟩,(R u121 Z2950 121),(R Z4862 u76 76)⟩,⟨⟨(R u84 Z902 84),(R Z6002 u4 4),(R u84 Z902 84),(R u84 Z902 84)⟩,(R (R Z1972 u104 104) u110 110),Z3503,Z5233⟩,⟨⟨(R u71 Z1163 71),(R Z6546 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2259,(R Z4204 u32 32),(R Z5404 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5737 u63 63) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1580 91),(R Z7128 u28 28),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2671,Z4664⟩,⟨⟨(R (R Z620 u5 5) u15 15),(R (R Z5827 u63 63) u127 127),(R (R Z620 u5 5) u15 15),(R (R Z620 u5 5) u15 15)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z7748 u28 28),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4884 u76 76)⟩,⟨⟨(R u91 (R u84 Z952 84) 91),(R (R Z6094 u6 6) u116 116),(R u91 (R u84 Z952 84) 91),(R u91 (R u84 Z952 84) 91)⟩,Z2083,Z3647,Z5301⟩,⟨⟨(R u121 (R u91 Z1265 91) 121),(R (R Z6713 u4 4) u6 6),(R u121 (R u91 Z1265 91) 121),(R u121 (R u91 Z1265 91) 121)⟩,Z2295,Z4292,Z5544⟩⟩,⟨⟨⟨(R u71 Z324 71),(R Z5758 u107 107),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1658 u128 128),(R (R Z7347 u24 24) u77 77),(R Z1658 u128 128),(R Z1658 u128 128)⟩,(R u126 Z2815 126),(R Z4774 u76 76)⟩,⟨⟨(R u71 Z740 71),Z5854,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u40 Z1829 40),(R Z7851 u116 116),(R u40 Z1829 40),(R u40 Z1829 40)⟩,(R (R Z3119 u116 116) u128 128),(R (R (R Z4903 u63 63) u76 76) u127 127)⟩,⟨⟨(R (R u84 Z1021 84) u116 116),(R Z6272 u77 77),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2164,(R Z3976 u76 76),Z5356⟩,⟨⟨Z1328,(R Z6812 u4 4),Z1328,Z1328⟩,(R (R Z2450 u107 107) u127 127),(R Z4408 u117 117),(R (R (R Z5616 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5678 u107 107),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z1393 91),(R Z6895 u6 6),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2548 121),Z4496⟩,⟨⟨Z440,(R Z5783 u117 117),Z440,Z440⟩,⟨Z1734,(R Z7591 u28 28),Z1734,Z1734⟩,(R (R Z2926 u116 116) u128 128),(R Z4842 u76 76)⟩,⟨⟨(R u65 Z854 65),(R (R Z5972 u4 4) u16 16),(R u65 Z854 65),(R u65 Z854 65)⟩,Z1919,Z3420,(R Z5043 u117 117)⟩,⟨⟨Z1114,(R (R Z6494 u24 24) u28 28),Z1114,Z1114⟩,Z2247,Z4080,(R (R Z5386 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5705,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1498 u77 77),(R (R Z7000 u6 6) u28 28),(R Z1498 u77 77),(R Z1498 u77 77)⟩,Z2620,(R Z4612 u107 107)⟩,⟨⟨(R Z489 u76 76),(R (R (R Z5806 u63 63) u107 107) u127 127),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1756,(R (R Z7696 u24 24) u28 28),Z1756,Z1756⟩,(R u121 Z2954 121),(R Z4866 u76 76)⟩,⟨⟨(R u84 Z906 84),(R Z6014 u4 4),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u71 Z2016 71),Z3522,(R Z5264 u117 117)⟩,⟨⟨(R u71 Z1171 71),(R (R Z6562 u28 28) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2264,(R Z4240 u117 117),Z5409⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),(R (R Z5742 u63 63) u127 127),(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨(R u91 Z1591 91),(R Z7133 u28 28),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2678,(R Z4696 u117 117)⟩,⟨⟨(R (R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46) u142 142),(R (R Z5836 u63 63) u127 127),(R (R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46) u142 142),(R (R (R (R (R Z678 u6 6) u16 16) u30 30) u46 46) u142 142)⟩,⟨Z1794,(R Z7753 u28 28),Z1794,Z1794⟩,(R u57 Z3020 57),(R Z4891 u76 76)⟩,⟨⟨(R u84 Z999 84),(R Z6130 u28 28),(R u84 Z999 84),(R u84 Z999 84)⟩,(R u121 Z2115 121),Z3696,(R Z5308 u117 117)⟩,⟨⟨(R u121 (R u91 Z1274 91) 121),(R (R Z6727 u4 4) u6 6),(R u121 (R u91 Z1274 91) 121),(R u121 (R u91 Z1274 91) 121)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4304,Z5561⟩⟩,⟨⟨⟨(R u71 Z328 71),(R Z5764 u117 117),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u65 Z1689 65),(R (R Z7413 u16 16) u28 28),(R u65 Z1689 65),(R u65 Z1689 65)⟩,Z2825,(R (R (R Z4783 u63 63) u76 76) u127 127)⟩,⟨⟨Z787,(R (R (R Z5859 u63 63) u117 117) u127 127),Z787,Z787⟩,Z1846,(R u126 (R u121 Z3156 121) 126),(R Z4948 u117 117)⟩,⟨⟨(R (R Z1046 u5 5) u23 23),(R Z6316 u16 16),(R (R Z1046 u5 5) u23 23),(R (R Z1046 u5 5) u23 23)⟩,(R Z2183 u110 110),(R Z4004 u76 76),(R Z5369 u117 117)⟩,⟨⟨Z1338,(R (R Z6841 u4 4) u28 28),Z1338,Z1338⟩,Z2454,(R Z4428 u32 32),(R Z5641 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5691,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 (R u84 Z1425 84) 91),(R (R Z6934 u6 6) u16 16),(R u91 (R u84 Z1425 84) 91),(R u91 (R u84 Z1425 84) 91)⟩,(R (R (R Z2581 u54 54) u58 58) u178 178),Z4528⟩,⟨⟨Z456,(R (R Z5787 u63 63) u127 127),Z456,Z456⟩,⟨Z1739,(R Z7596 u28 28),Z1739,Z1739⟩,(R u57 Z2939 57),(R (R (R Z4848 u63 63) u76 76) u127 127)⟩,⟨⟨Z882,(R Z5982 u4 4),Z882,Z882⟩,(R Z1923 u117 117),Z3428,Z5049⟩,⟨⟨Z1123,(R Z6506 u24 24),Z1123,Z1123⟩,Z2251,Z4096,Z5391⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5715,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u126 Z1536 126),(R (R Z7036 u6 6) u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,(R Z2661 u116 116),Z4628⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R (R Z5811 u107 107) u117 117),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨Z1760,(R (R Z7721 u24 24) u116 116),Z1760,Z1760⟩,(R u121 Z2958 121),(R (R Z4871 u76 76) u107 107)⟩,⟨⟨Z915,(R (R Z6024 u4 4) u116 116),Z915,Z915⟩,(R u71 Z2022 71),Z3613,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨(R u84 Z1215 84),Z6576,(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2282,Z4268,(R (R (R Z5414 u63 63) u117 117) u127 127)⟩⟩,⟨⟨⟨Z290,(R (R (R Z5749 u63 63) u117 117) u127 127),Z290,Z290⟩,⟨Z1638,Z7221,Z1638,Z1638⟩,Z2735,(R (R (R Z4720 u63 63) u117 117) u127 127)⟩,⟨⟨Z695,(R (R Z5842 u63 63) u127 127),Z695,Z695⟩,⟨(R Z1815 u107 107),(R Z7763 u28 28),(R Z1815 u107 107),(R Z1815 u107 107)⟩,(R u121 (R u91 Z3048 91) 121),(R Z4895 u76 76)⟩,⟨⟨(R u84 Z1007 84),(R Z6164 u116 116),(R u84 Z1007 84),(R u84 Z1007 84)⟩,(R u121 Z2128 121),Z3756,Z5334⟩,⟨⟨(R u121 Z1280 121),(R Z6758 u4 4),(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R (R Z2346 u77 77) u110 110),Z4376,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5769,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u65 Z1698 65),(R Z7491 u28 28),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2857,(R Z4792 u76 76)⟩,⟨⟨(R (R Z805 u72 72) u76 76),(R (R (R Z5865 u63 63) u117 117) u127 127),(R (R Z805 u72 72) u76 76),(R (R Z805 u72 72) u76 76)⟩,(R (R Z1865 u104 104) u116 116),(R u126 Z3204 126),Z4997⟩,⟨⟨(R Z1072 u117 117),(R (R Z6342 u16 16) u116 116),(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R Z2188 u110 110),(R (R Z4016 u76 76) u107 107),Z5374⟩,⟨⟨(R u91 Z1373 91),(R (R (R Z6846 u4 4) u28 28) u116 116),(R u91 Z1373 91),(R u91 Z1373 91)⟩,(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z4452 u32 32),(R Z5654 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z5696,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1433,(R Z6976 u6 6),Z1433,Z1433⟩,Z2605,(R Z4554 u107 107)⟩,⟨⟨Z473,(R Z5793 u107 107),Z473,Z473⟩,⟨Z1744,(R Z7648 u28 28),Z1744,Z1744⟩,(R u57 Z2946 57),(R Z4857 u76 76)⟩,⟨⟨(R u84 Z894 84),(R (R Z5990 u4 4) u28 28),(R u84 Z894 84),(R u84 Z894 84)⟩,Z1957,Z3447,(R (R (R Z5053 u63 63) u117 117) u127 127)⟩,⟨⟨Z1127,(R (R Z6526 u24 24) u116 116),Z1127,Z1127⟩,Z2255,Z4112,(R Z5399 u117 117)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5730,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u126 Z1544 126),(R Z7097 u28 28),(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2665,Z4644⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R (R Z5815 u63 63) u107 107) u127 127),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1764,(R (R Z7739 u28 28) u116 116),Z1764,Z1764⟩,(R u121 Z2962 121),(R Z4878 u76 76)⟩,⟨⟨(R u91 (R u84 Z945 84) 91),(R (R Z6058 u6 6) u24 24),(R u91 (R u84 Z945 84) 91),(R u91 (R u84 Z945 84) 91)⟩,(R u40 Z2042 40),Z3637,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R u84 Z1226 84),Z6650,(R u84 Z1226 84),(R u84 Z1226 84)⟩,(R (R Z2291 u76 76) u107 107),Z4284,Z5522⟩⟩,⟨⟨⟨(R Z295 u72 72),(R Z5754 u107 107),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1649,Z7272,Z1649,Z1649⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R Z4732 u63 63) u127 127)⟩,⟨⟨(R (R Z703 u77 77) u110 110),(R (R (R Z5849 u63 63) u117 117) u127 127),(R (R Z703 u77 77) u110 110),(R (R Z703 u77 77) u110 110)⟩,⟨(R u40 Z1819 40),(R Z7767 u28 28),(R u40 Z1819 40),(R u40 Z1819 40)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188),(R (R Z4899 u76 76) u117 117)⟩,⟨⟨(R u84 Z1017 84),(R Z6248 u77 77),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3824,Z5352⟩,⟨⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R Z6787 u4 4) u16 16),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2423 u15 15) u39 39),Z4392,Z5584⟩⟩,⟨⟨⟨(R u1 Z392 1),(R (R Z5773 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u65 Z1704 65),(R (R Z7529 u28 28) u116 116),(R u65 Z1704 65),(R u65 Z1704 65)⟩,(R (R Z2875 u117 117) u127 127),(R Z4796 u76 76)⟩,⟨⟨(R u1 Z814 1),(R Z5869 u117 117),(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1870 u104 104) u116 116),Z3317,Z5010⟩,⟨⟨Z1076,(R Z6408 u24 24),Z1076,Z1076⟩,Z2202,(R Z4032 u76 76),(R Z5378 u117 117)⟩,⟨⟨(R u91 Z1385 91),(R Z6859 u4 4),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R (R (R Z2506 u104 104) u110 110) u128 128),Z4474,(R Z5663 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z5674 u107 107),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨(R u91 Z1390 91),(R (R Z6879 u4 4) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2541 121),Z4484⟩,⟨⟨(R u65 Z427 65),Z5780,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1726,(R Z7588 u28 28),Z1726,Z1726⟩,(R (R (R (R Z2900 u24 24) u54 54) u64 64) u184 184),(R Z4838 u76 76)⟩,⟨⟨(R u65 Z845 65),(R (R Z5956 u4 4) u6 6),(R u65 Z845 65),(R u65 Z845 65)⟩,Z1899,Z3327,(R Z5032 u117 117)⟩,⟨⟨Z1108,Z6446,Z1108,Z1108⟩,Z2244,Z4056,(R Z5383 u107 107)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5701 u63 63) u127 127),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R Z6997 u6 6) u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R Z2612 u116 116),(R (R Z4588 u63 63) u127 127)⟩,⟨⟨Z486,(R Z5800 u107 107),Z486,Z486⟩,⟨Z1753,(R (R Z7691 u24 24) u28 28),Z1753,Z1753⟩,(R u121 Z2951 121),(R Z4863 u76 76)⟩,⟨⟨(R u84 Z903 84),(R Z6004 u4 4),(R u84 Z903 84),(R u84 Z903 84)⟩,(R (R Z1974 u104 104) u110 110),Z3505,(R Z5242 u32 32)⟩,⟨⟨(R u71 Z1165 71),(R Z6548 u28 28),(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2260,Z4216,Z5405⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z5738,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1584 91),(R Z7129 u28 28),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2672,Z4666⟩,⟨⟨(R (R Z621 u5 5) u15 15),(R (R Z5831 u63 63) u127 127),(R (R Z621 u5 5) u15 15),(R (R Z621 u5 5) u15 15)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z7750 u28 28),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,(R u126 (R u121 Z2997 121) 126),(R Z4887 u76 76)⟩,⟨⟨(R u91 Z958 91),Z6114,(R u91 Z958 91),(R u91 Z958 91)⟩,(R u57 Z2086 57),Z3649,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨(R u121 Z1268 121),(R (R Z6723 u4 4) u6 6),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2310,Z4296,Z5549⟩⟩,⟨⟨⟨(R u71 Z325 71),(R Z5759 u107 107),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u1 Z1663 1),(R (R Z7356 u28 28) u77 77),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R u126 Z2816 126),(R (R Z4775 u76 76) u107 107)⟩,⟨⟨(R u71 Z748 71),Z5855,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u40 Z1830 40),(R Z7852 u116 116),(R u40 Z1830 40),(R u40 Z1830 40)⟩,(R Z3120 u128 128),(R Z4933 u117 117)⟩,⟨⟨(R (R u84 Z1022 84) u116 116),(R (R Z6288 u77 77) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2166,(R Z3988 u76 76),Z5358⟩,⟨⟨Z1331,(R Z6823 u4 4),Z1331,Z1331⟩,(R Z2451 u127 127),Z4412,(R (R (R (R Z5624 u32 32) u63 63) u107 107) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5679 u63 63) u107 107) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z1421 91),(R (R (R Z6917 u6 6) u16 16) u77 77),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R Z2556 u117 117),(R Z4498 u117 117)⟩,⟨⟨Z450,(R Z5784 u117 117),Z450,Z450⟩,⟨Z1735,(R Z7593 u28 28),Z1735,Z1735⟩,(R (R Z2928 u104 104) u128 128),(R Z4843 u76 76)⟩,⟨⟨(R u65 Z856 65),(R Z5974 u4 4),(R u65 Z856 65),(R u65 Z856 65)⟩,(R Z1920 u117 117),Z3422,Z5045⟩,⟨⟨Z1116,(R (R Z6496 u24 24) u28 28),Z1116,Z1116⟩,Z2248,Z4084,(R Z5387 u107 107)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5706 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u126 Z1530 126),(R Z7003 u6 6),(R u126 Z1530 126),(R u126 Z1530 126)⟩,Z2623,(R (R (R Z4618 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z490 u76 76),(R (R Z5807 u107 107) u117 117),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1757,(R Z7699 u24 24),Z1757,Z1757⟩,(R u121 Z2955 121),(R (R (R Z4867 u63 63) u76 76) u127 127)⟩,⟨⟨Z908,(R Z6016 u4 4),Z908,Z908⟩,(R u71 Z2018 71),Z3609,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R u71 Z1174 71),(R Z6566 u28 28),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2268,Z4244,Z5410⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5744,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R Z1603 u127 127),(R (R Z7135 u28 28) u116 116),(R Z1603 u127 127),(R Z1603 u127 127)⟩,Z2680,(R (R Z4708 u63 63) u127 127)⟩,⟨⟨Z689,(R (R Z5837 u63 63) u127 127),Z689,Z689⟩,⟨Z1797,(R Z7755 u28 28),Z1797,Z1797⟩,(R u57 Z3021 57),(R Z4892 u76 76)⟩,⟨⟨(R u84 Z1001 84),Z6138,(R u84 Z1001 84),(R u84 Z1001 84)⟩,(R u121 Z2117 121),Z3725,(R (R (R Z5309 u63 63) u117 117) u127 127)⟩,⟨⟨(R u121 (R u91 Z1276 91) 121),(R (R (R Z6729 u4 4) u6 6) u116 116),(R u121 (R u91 Z1276 91) 121),(R u121 (R u91 Z1276 91) 121)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),Z4308,(R Z5562 u117 117)⟩⟩,⟨⟨⟨(R u71 Z329 71),Z5766,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u65 Z1692 65),(R (R Z7438 u16 16) u24 24),(R u65 Z1692 65),(R u65 Z1692 65)⟩,Z2826,(R Z4787 u76 76)⟩,⟨⟨Z788,Z5860,Z788,Z788⟩,Z1848,(R u126 (R u121 Z3157 121) 126),Z4950⟩,⟨⟨(R (R Z1049 u5 5) u23 23),(R Z6318 u16 16),(R (R Z1049 u5 5) u23 23),(R (R Z1049 u5 5) u23 23)⟩,(R Z2185 u110 110),(R Z4008 u76 76),Z5371⟩,⟨⟨Z1339,(R (R Z6842 u4 4) u28 28),Z1339,Z1339⟩,(R u40 Z2459 40),(R Z4432 u32 32),(R (R (R Z5646 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z5692 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z1427 91),(R (R Z6940 u6 6) u16 16),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z4540 u117 117)⟩,⟨⟨Z459,(R (R Z5788 u63 63) u127 127),Z459,Z459⟩,⟨Z1740,(R (R Z7633 u24 24) u28 28),Z1740,Z1740⟩,(R u57 Z2940 57),(R (R Z4850 u76 76) u107 107)⟩,⟨⟨(R Z887 u20 20),(R Z5984 u4 4),(R Z887 u20 20),(R Z887 u20 20)⟩,Z1924,Z3441,(R (R Z5050 u63 63) u127 127)⟩,⟨⟨Z1124,(R Z6512 u24 24),Z1124,Z1124⟩,Z2252,Z4100,(R Z5393 u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5716 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u126 Z1539 126),(R (R Z7058 u28 28) u77 77),(R u126 Z1539 126),(R u126 Z1539 126)⟩,(R Z2662 u116 116),Z4632⟩,⟨⟨(R (R Z517 u3 3) u27 27),(R (R Z5812 u107 107) u117 117),(R (R Z517 u3 3) u27 27),(R (R Z517 u3 3) u27 27)⟩,⟨Z1761,(R Z7722 u24 24),Z1761,Z1761⟩,(R u121 Z2959 121),(R (R Z4873 u76 76) u107 107)⟩,⟨⟨(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27),(R Z6026 u4 4),(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27),(R (R (R (R Z938 u3 3) u20 20) u23 23) u27 27)⟩,(R u71 Z2023 71),Z3632,(R Z5280 u107 107)⟩,⟨⟨(R u84 Z1219 84),Z6602,(R u84 Z1219 84),(R u84 Z1219 84)⟩,Z2285,Z4272,Z5415⟩⟩,⟨⟨⟨Z291,Z5750,Z291,Z291⟩,⟨Z1640,(R Z7242 u24 24),Z1640,Z1640⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),Z4724⟩,⟨⟨(R (R Z700 u77 77) u110 110),(R (R Z5846 u63 63) u127 127),(R (R Z700 u77 77) u110 110),(R (R Z700 u77 77) u110 110)⟩,⟨(R Z1816 u107 107),(R (R Z7764 u28 28) u116 116),(R Z1816 u107 107),(R Z1816 u107 107)⟩,(R u121 (R u91 Z3059 91) 121),(R Z4896 u76 76)⟩,⟨⟨(R u84 Z1008 84),(R Z6226 u116 116),(R u84 Z1008 84),(R u84 Z1008 84)⟩,(R Z2131 u107 107),Z3799,(R Z5336 u117 117)⟩,⟨⟨Z1288,(R (R Z6773 u4 4) u77 77),Z1288,Z1288⟩,(R Z2347 u77 77),Z4380,(R Z5577 u117 117)⟩⟩,⟨⟨⟨(R (R u71 Z333 71) u72 72),(R Z5770 u117 117),(R (R u71 Z333 71) u72 72),(R (R u71 Z333 71) u72 72)⟩,⟨(R u65 Z1700 65),Z7506,(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2858,(R Z4793 u76 76)⟩,⟨⟨(R (R Z806 u72 72) u76 76),Z5866,(R (R Z806 u72 72) u76 76),(R (R Z806 u72 72) u76 76)⟩,(R (R Z1867 u104 104) u116 116),(R u126 Z3206 126),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z1073 u117 117),(R Z6348 u16 16),(R Z1073 u117 117),(R Z1073 u117 117)⟩,Z2194,(R Z4020 u76 76),Z5375⟩,⟨⟨(R u91 Z1377 91),(R (R Z6847 u4 4) u28 28),(R u91 Z1377 91),(R u91 Z1377 91)⟩,(R (R Z2503 u110 110) u128 128),(R (R Z4456 u32 32) u117 117),Z5657⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5697 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u84 Z1435 84),(R (R Z6986 u6 6) u24 24),(R u84 Z1435 84),(R u84 Z1435 84)⟩,(R Z2607 u116 116),(R Z4556 u107 107)⟩,⟨⟨Z476,(R Z5796 u107 107),Z476,Z476⟩,⟨Z1746,(R (R Z7650 u28 28) u116 116),Z1746,Z1746⟩,(R u57 Z2947 57),(R (R (R Z4858 u63 63) u76 76) u127 127)⟩,⟨⟨Z897,(R (R Z5992 u4 4) u28 28),Z897,Z897⟩,Z1960,Z3488,Z5054⟩,⟨⟨Z1128,(R (R Z6528 u24 24) u116 116),Z1128,Z1128⟩,Z2256,(R (R Z4120 u63 63) u127 127),Z5401⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5731 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u126 Z1545 126),(R Z7108 u28 28),(R u126 Z1545 126),(R u126 Z1545 126)⟩,Z2667,Z4652⟩,⟨⟨Z550,(R (R (R Z5816 u63 63) u107 107) u127 127),Z550,Z550⟩,⟨Z1765,(R Z7745 u28 28),Z1765,Z1765⟩,(R u121 Z2963 121),(R Z4881 u76 76)⟩,⟨⟨(R u84 Z947 84),(R (R Z6060 u6 6) u24 24),(R u84 Z947 84),(R u84 Z947 84)⟩,(R u40 Z2044 40),Z3641,(R Z5294 u117 117)⟩,⟨⟨(R Z1232 u72 72),(R Z6694 u116 116),(R Z1232 u72 72),(R Z1232 u72 72)⟩,(R (R Z2292 u76 76) u107 107),Z4286,Z5525⟩⟩,⟨⟨⟨(R Z296 u72 72),(R Z5755 u107 107),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1654 u128 128),(R (R Z7295 u16 16) u77 77),(R Z1654 u128 128),(R Z1654 u128 128)⟩,(R u126 Z2809 126),(R Z4740 u76 76)⟩,⟨⟨(R Z704 u110 110),Z5850,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1820,(R (R Z7768 u28 28) u116 116),Z1820,Z1820⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188),(R (R (R (R Z4900 u63 63) u76 76) u117 117) u127 127)⟩,⟨⟨(R (R u84 Z1018 84) u116 116),(R (R Z6252 u24 24) u77 77),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3854,Z5353⟩,⟨⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R Z6789 u4 4) u16 16),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,Z2429,Z4396,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5774,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1706,(R Z7530 u28 28),Z1706,Z1706⟩,(R Z2876 u127 127),(R Z4797 u76 76)⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5870 u63 63) u117 117) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,Z1871,Z3319,Z5019⟩,⟨⟨(R (R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54) u150 150),(R Z6410 u28 28),(R (R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54) u150 150),(R (R (R (R (R Z1102 u6 6) u24 24) u30 30) u54 54) u150 150)⟩,Z2207,(R (R Z4036 u76 76) u117 117),Z5379⟩,⟨⟨(R u91 Z1386 91),(R (R Z6861 u4 4) u116 116),(R u91 Z1386 91),(R u91 Z1386 91)⟩,(R u57 Z2509 57),Z4476,Z5665⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5675 u107 107),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z1391 91),(R (R Z6890 u6 6) u24 24),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2542 121),Z4486⟩,⟨⟨(R u65 Z428 65),Z5781,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1729,(R Z7589 u28 28),Z1729,Z1729⟩,Z2908,(R Z4839 u76 76)⟩,⟨⟨(R u65 Z847 65),(R (R Z5968 u4 4) u77 77),(R u65 Z847 65),(R u65 Z847 65)⟩,Z1902,Z3412,(R Z5038 u117 117)⟩,⟨⟨Z1110,(R Z6452 u24 24),Z1110,Z1110⟩,Z2245,Z4060,(R Z5384 u107 107)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5702 u117 117),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1496 u77 77),(R (R Z6998 u6 6) u28 28),(R Z1496 u77 77),(R Z1496 u77 77)⟩,Z2613,(R Z4596 u107 107)⟩,⟨⟨(R Z487 u76 76),(R (R (R Z5801 u63 63) u107 107) u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨Z1754,(R (R Z7693 u24 24) u28 28),Z1754,Z1754⟩,(R u121 Z2952 121),(R (R Z4864 u76 76) u117 117)⟩,⟨⟨(R u84 Z904 84),(R Z6006 u4 4),(R u84 Z904 84),(R u84 Z904 84)⟩,(R Z1975 u110 110),Z3506,(R (R (R Z5246 u32 32) u63 63) u127 127)⟩,⟨⟨(R u71 Z1167 71),(R Z6554 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2261,Z4224,Z5406⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5740,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1585 91),(R Z7130 u28 28),(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2674,Z4688⟩,⟨⟨Z652,(R (R (R Z5834 u63 63) u117 117) u127 127),Z652,Z652⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z7751 u28 28),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,(R u126 (R u121 Z2998 121) 126),(R (R (R Z4888 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z997 84),Z6118,(R u84 Z997 84),(R u84 Z997 84)⟩,(R u57 Z2089 57),Z3663,Z5304⟩,⟨⟨(R u121 Z1270 121),(R (R Z6724 u4 4) u6 6),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2313,(R Z4300 u117 117),(R Z5554 u107 107)⟩⟩,⟨⟨⟨(R u71 Z326 71),(R (R (R Z5760 u63 63) u107 107) u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u1 Z1666 1),(R (R Z7358 u28 28) u77 77),(R u1 Z1666 1),(R u1 Z1666 1)⟩,(R u126 Z2818 126),(R Z4779 u76 76)⟩,⟨⟨(R u71 Z749 71),(R (R Z5856 u63 63) u127 127),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1832,(R Z3121 u116 116),(R (R Z4936 u63 63) u127 127)⟩,⟨⟨Z1023,(R Z6292 u77 77),Z1023,Z1023⟩,Z2171,(R Z3996 u76 76),Z5361⟩,⟨⟨Z1336,(R (R Z6832 u4 4) u24 24),Z1336,Z1336⟩,(R (R Z2452 u107 107) u127 127),Z4416,(R (R (R Z5631 u32 32) u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5686 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 (R u84 Z1422 84) 91),(R (R Z6920 u6 6) u77 77),(R u91 (R u84 Z1422 84) 91),(R u91 (R u84 Z1422 84) 91)⟩,Z2560,Z4506⟩,⟨⟨Z452,(R (R (R Z5785 u63 63) u117 117) u127 127),Z452,Z452⟩,⟨Z1736,(R Z7594 u28 28),Z1736,Z1736⟩,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z4844 u76 76)⟩,⟨⟨Z859,(R Z5978 u4 4),Z859,Z859⟩,(R Z1921 u117 117),Z3424,(R (R Z5046 u63 63) u127 127)⟩,⟨⟨Z1118,(R Z6500 u24 24),Z1118,Z1118⟩,Z2249,(R Z4088 u107 107),(R Z5388 u107 107)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5707 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u126 Z1533 126),(R Z7023 u6 6),(R u126 Z1533 126),(R u126 Z1533 126)⟩,Z2632,(R (R (R Z4620 u63 63) u107 107) u127 127)⟩,⟨⟨(R Z492 u76 76),(R Z5809 u107 107),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨Z1758,(R Z7712 u24 24),Z1758,Z1758⟩,(R u121 Z2956 121),(R (R Z4869 u76 76) u107 107)⟩,⟨⟨Z909,(R Z6020 u4 4),Z909,Z909⟩,(R u71 Z2019 71),Z3610,(R Z5268 u107 107)⟩,⟨⟨(R u71 Z1175 71),(R Z6568 u28 28),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2279,Z4260,(R (R Z5411 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5745,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1634,(R Z7136 u28 28),Z1634,Z1634⟩,Z2683,(R Z4712 u117 117)⟩,⟨⟨Z690,(R Z5839 u117 117),Z690,Z690⟩,⟨(R Z1813 u107 107),(R (R Z7757 u28 28) u116 116),(R Z1813 u107 107),(R Z1813 u107 107)⟩,(R u57 Z3032 57),(R (R (R Z4893 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1002 84),Z6142,(R u84 Z1002 84),(R u84 Z1002 84)⟩,(R u121 Z2119 121),Z3729,Z5310⟩,⟨⟨(R u121 (R u91 Z1277 91) 121),(R (R Z6738 u4 4) u28 28),(R u121 (R u91 Z1277 91) 121),(R u121 (R u91 Z1277 91) 121)⟩,(R (R Z2344 u77 77) u110 110),(R (R Z4312 u63 63) u127 127),(R (R Z5565 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R (R Z5767 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u65 Z1694 65),(R (R Z7447 u16 16) u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,(R (R Z2848 u23 23) u39 39),(R Z4789 u76 76)⟩,⟨⟨Z794,(R (R Z5861 u63 63) u127 127),Z794,Z794⟩,Z1853,(R u126 Z3197 126),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z1054,(R Z6328 u16 16),Z1054,Z1054⟩,Z2186,(R Z4012 u76 76),(R (R Z5372 u63 63) u127 127)⟩,⟨⟨Z1340,(R (R Z6844 u4 4) u28 28),Z1340,Z1340⟩,(R (R (R (R Z2477 u16 16) u46 46) u64 64) u176 176),(R Z4440 u32 32),(R Z5650 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5693,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 (R u84 Z1429 84) 91),(R (R Z6942 u6 6) u16 16),(R u91 (R u84 Z1429 84) 91),(R u91 (R u84 Z1429 84) 91)⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),Z4548⟩,⟨⟨Z462,(R Z5789 u107 107),Z462,Z462⟩,⟨Z1741,(R Z7637 u24 24),Z1741,Z1741⟩,(R u57 Z2941 57),(R Z4852 u76 76)⟩,⟨⟨(R u84 Z891 84),(R (R Z5986 u4 4) u24 24),(R u84 Z891 84),(R u84 Z891 84)⟩,(R u40 Z1925 40),Z3443,(R Z5051 u117 117)⟩,⟨⟨Z1125,(R Z6518 u24 24),Z1125,Z1125⟩,Z2253,Z4104,Z5395⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5720 u107 107),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u126 Z1541 126),(R Z7081 u16 16),(R u126 Z1541 126),(R u126 Z1541 126)⟩,(R Z2663 u116 116),(R Z4636 u117 117)⟩,⟨⟨(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R (R Z5813 u63 63) u107 107) u117 117) u127 127),(R (R (R Z519 u3 3) u15 15) u27 27),(R (R (R Z519 u3 3) u15 15) u27 27)⟩,⟨Z1762,(R Z7735 u28 28),Z1762,Z1762⟩,(R u121 Z2960 121),(R (R Z4874 u76 76) u107 107)⟩,⟨⟨(R (R (R Z940 u3 3) u20 20) u23 23),(R Z6028 u4 4),(R (R (R Z940 u3 3) u20 20) u23 23),(R (R (R Z940 u3 3) u20 20) u23 23)⟩,(R Z2024 u104 104),Z3633,(R (R Z5281 u107 107) u117 117)⟩,⟨⟨(R u84 Z1221 84),(R Z6622 u116 116),(R u84 Z1221 84),(R u84 Z1221 84)⟩,(R Z2289 u107 107),Z4274,(R (R Z5416 u63 63) u127 127)⟩⟩,⟨⟨⟨Z293,(R (R Z5751 u63 63) u127 127),Z293,Z293⟩,⟨Z1644,(R Z7251 u28 28),Z1644,Z1644⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R Z4728 u63 63) u127 127)⟩,⟨⟨(R (R Z701 u77 77) u110 110),(R Z5847 u117 117),(R (R Z701 u77 77) u110 110),(R (R Z701 u77 77) u110 110)⟩,⟨(R Z1817 u107 107),(R Z7765 u28 28),(R Z1817 u107 107),(R Z1817 u107 107)⟩,Z3071,(R (R (R Z4897 u63 63) u76 76) u127 127)⟩,⟨⟨(R u84 Z1010 84),(R (R Z6236 u16 16) u77 77),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2136,Z3821,Z5338⟩,⟨⟨Z1296,(R (R (R Z6783 u4 4) u16 16) u28 28),Z1296,Z1296⟩,Z2401,Z4384,Z5578⟩⟩,⟨⟨⟨Z387,Z5771,Z387,Z387⟩,⟨(R u65 Z1701 65),(R Z7527 u28 28),(R u65 Z1701 65),(R u65 Z1701 65)⟩,(R (R Z2872 u117 117) u127 127),(R Z4794 u76 76)⟩,⟨⟨(R (R Z809 u72 72) u76 76),(R (R Z5867 u63 63) u127 127),(R (R Z809 u72 72) u76 76),(R (R Z809 u72 72) u76 76)⟩,(R Z1868 u116 116),(R u126 Z3208 126),Z5006⟩,⟨⟨(R Z1074 u117 117),(R Z6358 u24 24),(R Z1074 u117 117),(R Z1074 u117 117)⟩,Z2196,(R Z4024 u76 76),Z5376⟩,⟨⟨(R u91 Z1378 91),(R Z6850 u4 4),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R (R Z2504 u104 104) u110 110) u128 128),(R Z4460 u32 32),Z5661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5698 u117 117),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u84 Z1438 84),(R (R (R Z6990 u6 6) u24 24) u116 116),(R u84 Z1438 84),(R u84 Z1438 84)⟩,(R Z2608 u116 116),Z4568⟩,⟨⟨Z483,(R Z5797 u107 107),Z483,Z483⟩,⟨Z1749,(R Z7651 u28 28),Z1749,Z1749⟩,(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z4859 u76 76) u107 107)⟩,⟨⟨Z899,(R Z5996 u4 4),Z899,Z899⟩,Z1969,Z3500,(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u71 Z1158 71),(R Z6532 u24 24),(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2257,Z4192,(R (R Z5402 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5734 u117 117),Z87,Z87⟩,⟨(R u126 Z1546 126),(R (R Z7118 u24 24) u28 28),(R u126 Z1546 126),(R u126 Z1546 126)⟩,Z2668,(R Z4658 u117 117)⟩,⟨⟨(R (R (R (R Z572 u4 4) u16 16) u28 28) u140 140),(R (R Z5822 u63 63) u127 127),(R (R (R (R Z572 u4 4) u16 16) u28 28) u140 140),(R (R (R (R Z572 u4 4) u16 16) u28 28) u140 140)⟩,⟨Z1773,(R (R Z7746 u28 28) u116 116),Z1773,Z1773⟩,(R u121 Z2964 121),(R (R (R Z4882 u63 63) u76 76) u127 127)⟩,⟨⟨(R u91 (R u84 Z948 84) 91),(R Z6068 u6 6),(R u91 (R u84 Z948 84) 91),(R u91 (R u84 Z948 84) 91)⟩,(R u40 Z2047 40),Z3642,Z5298⟩,⟨⟨Z1235,(R Z6702 u116 116),Z1235,Z1235⟩,(R (R Z2293 u76 76) u107 107),Z4288,Z5527⟩⟩,⟨⟨⟨(R Z297 u72 72),(R Z5756 u107 107),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R Z1655 u128 128),(R (R Z7301 u16 16) u77 77),(R Z1655 u128 128),(R Z1655 u128 128)⟩,(R u126 Z2812 126),(R Z4749 u76 76)⟩,⟨⟨(R u71 Z736 71),(R (R Z5851 u63 63) u127 127),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u40 Z1823 40),Z7827,(R u40 Z1823 40),(R u40 Z1823 40)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188),(R Z4901 u76 76)⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R (R Z6256 u28 28) u77 77),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3866,(R Z5354 u107 107)⟩,⟨⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R Z6791 u4 4) u16 16) u116 116),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R Z2448 u107 107) u127 127),Z4400,(R Z5593 u32 32)⟩⟩,⟨⟨⟨(R u65 Z415 65),Z5776,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1712,(R Z7568 u28 28),Z1712,Z1712⟩,(R (R Z2877 u117 117) u127 127),(R (R (R Z4798 u63 63) u76 76) u127 127)⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1879,Z3320,(R (R Z5020 u63 63) u127 127)⟩,⟨⟨Z1103,(R Z6412 u28 28),Z1103,Z1103⟩,(R Z2212 u171 171),(R Z4040 u76 76),Z5380⟩,⟨⟨(R u91 Z1387 91),(R Z6865 u4 4),(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u57 Z2512 57),(R Z4478 u107 107),Z5670⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19858 ok19858)
