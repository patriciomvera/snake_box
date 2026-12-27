import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1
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
private def s11729 : Store4 := (node (node (node (node (node (lf 286739) (lf 140202833862815) (lf 15034122324) (lf 286739)) (node (lf 50031738724379) (lf 2023669) (lf 1144019866924957760) (lf 50031738724379)) (node (lf 16040452267) (lf 1148555360443547838) (lf 138001997955142) (lf 16040452267)) (node (lf 106115490054320) (lf 102263910383674) (lf 1130534363252768862) (lf 106115490054320))) (node (node (lf 11074084997) (lf 13134604257418382426148) (lf 868442) (lf 11074084997)) (node (lf 990895282651824268) (lf 2007253) (lf 136354475868280) (lf 990895282651824268)) (node (lf 135802505339063) (lf 3490125) (lf 16845537300) (lf 135802505339063)) (node (lf 1035941177416278150) (lf 16643981352) (lf 1035941177416278150) (lf 1035941177416278150))) (node (node (lf 774704907278172292) (lf 61030211084363) (lf 17046683754) (lf 774704907278172292)) (node (lf 125905692565667) (lf 2039929) (lf 1035953265466703958) (lf 125905692565667)) (node (lf 9224227824150619963546) (lf 3408231) (lf 1130514567479771162) (lf 9224227824150619963546)) (node (lf 16040845519) (lf 1026915280154820652) (lf 16040845519) (lf 16040845519))) (node (node (lf 14295474325) (lf 69826438324327) (lf 954873084648259642) (lf 14295474325)) (node (lf 837764100167843978) (lf 2056429) (lf 9371981942711529554020) (lf 837764100167843978)) (node (lf 140200686117047) (lf 3424633) (lf 1130507971483648042) (lf 140200686117047)) (node (lf 15101272277) (lf 12483117114) (lf 15101272277) (lf 15101272277)))) (node (node (node (lf 1335429) (lf 123709958095064) (lf 136353669906516) (lf 1335429)) (node (lf 837755303000948874) (lf 2056419) (lf 1026937276695609428) (lf 837755303000948874)) (node (lf 12953460909) (lf 3293463) (lf 138004682309742) (lf 12953460909)) (node (lf 15235326147) (lf 10469687324) (lf 999917873928061016) (lf 15235326147))) (node (node (lf 11074183301) (lf 15369543845) (lf 15436873830) (lf 11074183301)) (node (lf 12819095703) (lf 8121147479) (lf 1117018065336205412) (lf 12819095703)) (node (lf 9076626847213796245654) (lf 3490133) (lf 1130511268676403222) (lf 9076626847213796245654)) (node (lf 1663051) (lf 125355869110316) (lf 1663051) (lf 1663051))) (node (node (lf 1302663) (lf 109412288176133265261609002) (lf 837769593363054646) (lf 1302663)) (node (lf 819750800901554310) (lf 206716307144792) (lf 1144040757645852758) (lf 819750800901554310)) (node (lf 12685107357) (lf 3441003) (lf 2056368) (lf 12685107357)) (node (lf 6107619411) (lf 116560447045686) (lf 6107619411) (lf 6107619411))) (node (node (lf 819742003734659206) (lf 17114718415) (lf 1117002671233892410) (lf 819742003734659206)) (node (lf 97318390292621) (lf 1941693) (lf 16845471861) (lf 97318390292621)) (node (lf 140200551866543) (lf 3375485) (lf 1130534359763107882) (lf 140200551866543)) (node (lf 1117015867454554312) (lf 15033958464) (lf 1117015867454554312) (lf 1117015867454554312)))) (node (node (node (lf 1597575) (lf 15101296856) (lf 15301640278) (lf 1597575)) (node (lf 121506572230805) (lf 1859763) (lf 13422510166) (lf 121506572230805)) (node (lf 12550856883) (lf 3309867) (lf 137999850504230) (lf 12550856883)) (node (lf 1613893) (lf 8486529180390187106332) (lf 8781623061066245931070) (lf 1613893))) (node (node (lf 1368199) (lf 13208400242012121219110) (lf 126459138850916) (lf 1368199)) (node (lf 2885984291) (lf 8523800631) (lf 1117009263874195540) (lf 2885984291)) (node (lf 136352328261814) (lf 3490139) (lf 1130534358420930582) (lf 136352328261814)) (node (lf 113263322349706) (lf 8486340038001930223660) (lf 113263322349706) (lf 113263322349706))) (node (node (lf 1695919) (lf 893035) (lf 1035927976699183158) (lf 1695919)) (node (lf 58827831877675) (lf 1040507) (lf 125351439925338) (lf 58827831877675)) (node (lf 1564735) (lf 3309935) (lf 16845979722) (lf 1564735)) (node (lf 12544308436063486623812) (lf 126456051843126) (lf 12544308436063486623812) (lf 12544308436063486623812))) (node (node (lf 12416360585) (lf 15973843120) (lf 1035951072080609338) (lf 12416360585)) (node (lf 8707709976289488486540) (lf 69826975227967) (lf 137998776729622) (lf 8707709976289488486540)) (node (lf 9371810785588751548574) (lf 3473789) (lf 1130512370872401982) (lf 9371810785588751548574)) (node (lf 12765696388194831515674) (lf 1835208) (lf 12765696388194831515674) (lf 12765696388194831515674)))) (node (node (node (lf 1597603) (lf 15369789635) (lf 17046683734) (lf 1597603)) (node (lf 846763051944411276) (lf 958565) (lf 13422641242) (lf 846763051944411276)) (node (lf 34638307581975) (lf 3440961) (lf 138002266423370) (lf 34638307581975)) (node (lf 1026937276495052932) (lf 737320) (lf 1026937276495052932) (lf 1026937276495052932))) (node (node (lf 1269899) (lf 1892553) (lf 15435907174) (lf 1269899)) (node (lf 11476967587) (lf 16712130743) (lf 125351037190230) (lf 11476967587)) (node (lf 11585104751532957909018) (lf 3391845) (lf 1130496975293464602) (lf 11585104751532957909018)) (node (lf 14966972619) (lf 8412670155297269645356) (lf 14966972619) (lf 14966972619))) (node (node (lf 10403094675) (lf 892973) (lf 9371981917422762115126) (lf 10403094675)) (node (lf 102816082665643) (lf 2089211) (lf 1144040757645852762) (lf 102816082665643)) (node (lf 69823216705591) (lf 3424627) (lf 1130507971215212582) (lf 69823216705591)) (node (lf 52232641372183) (lf 13423296570) (lf 52232641372183) (lf 52232641372183))) (node (node (lf 118757323341960) (lf 1007715) (lf 1144016568390074426) (lf 118757323341960)) (node (lf 11879702695) (lf 14093884496544902398014) (lf 138000118906922) (lf 11879702695)) (node (lf 21475369022) (lf 3408255) (lf 1130525565549002822) (lf 21475369022)) (node (lf 123160135106716) (lf 16644636792) (lf 123160135106716) (lf 123160135106716))))) (node (node (node (node (lf 1106053) (lf 139653010940110) (lf 125358553464916) (lf 1106053)) (node (lf 1270046982634954770) (lf 2056439) (lf 116561655021652) (lf 1270046982634954770)) (node (lf 16040452263) (lf 1148555359906676926) (lf 138002266390602) (lf 16040452263)) (node (lf 13356277955) (lf 15034024071) (lf 972870987127914538) (lf 13356277955))) (node (node (lf 13221568645) (lf 107598678076771388835266596) (lf 16643981402) (lf 13221568645)) (node (lf 10671579287) (lf 2023543) (lf 139653010751614) (lf 10671579287)) (node (lf 101717107859607) (lf 3391829) (lf 1130488178931875862) (lf 101717107859607)) (node (lf 13490512009) (lf 17046683688) (lf 13490512009) (lf 13490512009))) (node (node (lf 85771370446980) (lf 61030076801099) (lf 139654620758136) (lf 85771370446980)) (node (lf 94569074278532) (lf 1693419988264583256) (lf 125351439925334) (lf 94569074278532)) (node (lf 9224218816401005428890) (lf 3457383) (lf 1130534358689366042) (lf 9224218816401005428890)) (node (lf 1071978770998051014) (lf 1116987273641803820) (lf 1071978770998051014) (lf 1071978770998051014))) (node (node (lf 152835740327954) (lf 201218077835366) (lf 109963645730874) (lf 152835740327954)) (node (lf 837765199679471754) (lf 2056413) (lf 1117018059967381604) (lf 837765199679471754)) (node (lf 140200686117039) (lf 3449251) (lf 1130512369530224682) (lf 140200686117039)) (node (lf 16711885013) (lf 136351925076026) (lf 16711885013) (lf 16711885013)))) (node (node (node (lf 1597573) (lf 123709958095064) (lf 139652204838996) (lf 1597573)) (node (lf 837756402512576650) (lf 2056403) (lf 1035944475950366804) (lf 837756402512576650)) (node (lf 105564995961004) (lf 3195163) (lf 137998776762390) (lf 105564995961004)) (node (lf 13624729795) (lf 125354795368476) (lf 12349390886) (lf 13624729795))) (node (node (lf 13221666949) (lf 9003074083391570215076) (lf 1835114) (lf 13221666949)) (node (lf 14966579351) (lf 8121147447) (lf 126457259835494) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 3359067) (lf 1130512368188047382) (lf 9076653868811560468630)) (node (lf 7181393995) (lf 126455380754476) (lf 7181393995) (lf 7181393995))) (node (node (lf 1695879) (lf 109412288167125515646877738) (lf 9371783759039157452854) (lf 1695879)) (node (lf 1035923583015338118) (lf 16711884985) (lf 15033253978) (lf 1035923583015338118)) (node (lf 12953559213) (lf 3457387) (lf 2056376) (lf 12953559213)) (node (lf 14295916739) (lf 12214517814) (lf 14295916739) (lf 14295916739))) (node (node (lf 10134659209) (lf 17114718383) (lf 123157785296954) (lf 10134659209)) (node (lf 95119232770189) (lf 1810621) (lf 137999716098084) (lf 95119232770189)) (node (lf 140200551833775) (lf 3391869) (lf 138001461477438) (lf 140200551833775)) (node (lf 52232909840411) (lf 136352327729216) (lf 52232909840411) (lf 52232909840411)))) (node (node (node (lf 1335435) (lf 6913040483) (lf 15435874390) (lf 1335435)) (node (lf 121506572230797) (lf 1728691) (lf 15034024022) (lf 121506572230797)) (node (lf 12550824099) (lf 3359031) (lf 138000118939690) (lf 12550824099)) (node (lf 6778691653) (lf 9371972895929856196636) (lf 6778691653) (lf 6778691653))) (node (node (lf 1630343) (lf 9076870067985174806694) (lf 15301689444) (lf 1630343)) (node (lf 3422904355) (lf 7986798679) (lf 1117009263874228308) (lf 3422904355)) (node (lf 34638576115739) (lf 3318163) (lf 16845586458) (lf 34638576115739)) (node (lf 614469) (lf 837764095804915756) (lf 614469) (lf 614469))) (node (node (lf 927837191354269830) (lf 7315742765) (lf 1144014369366687798) (lf 927837191354269830)) (node (lf 1342130966025822242) (lf 1007723) (lf 1117018059967332442) (lf 1342130966025822242)) (node (lf 35738356244535) (lf 3482023) (lf 16846143582) (lf 35738356244535)) (node (lf 12544308436063486623764) (lf 12214681654) (lf 12544308436063486623764) (lf 12544308436063486623764))) (node (node (lf 14564139157) (lf 1007735) (lf 123157785428026) (lf 14564139157)) (node (lf 8707709974640019669132) (lf 69826438225983) (lf 137999045165082) (lf 8707709974640019669132)) (node (lf 9371810785588751483038) (lf 3506557) (lf 1130514569895690302) (lf 9371810785588751483038)) (node (lf 15101305045) (lf 15302459492) (lf 15101305045) (lf 15101305045)))) (node (node (node (lf 7158066364012550996100) (lf 15369789603) (lf 1835098) (lf 7158066364012550996100)) (node (lf 990878240020267148) (lf 958549) (lf 136352864600154) (lf 990878240020267148)) (node (lf 11437512784544503578662) (lf 3522881) (lf 138003608600670) (lf 11437512784544503578662)) (node (lf 1026937276696404100) (lf 15301640232) (lf 1026937276696404100) (lf 1026937276696404100))) (node (node (lf 1400971) (lf 2040037) (lf 136354877866086) (lf 1400971)) (node (lf 11476983971) (lf 17114783975) (lf 136347495645270) (lf 11476983971)) (node (lf 105015911211163) (lf 3424613) (lf 138000521707546) (lf 105015911211163)) (node (lf 16040714443) (lf 954857686116761644) (lf 16040714443) (lf 16040714443))) (node (node (lf 10403111059) (lf 1941733) (lf 1144014369366818870) (lf 10403111059)) (node (lf 102815948431523) (lf 2056379) (lf 1035953273654001764) (lf 102815948431523)) (node (lf 106115691405495) (lf 3473779) (lf 1130514568285077542) (lf 106115691405495)) (node (lf 1777753) (lf 12482953274) (lf 1777753) (lf 1777753))) (node (node (lf 118759605059720) (lf 1007699) (lf 123158725656640) (lf 118759605059720)) (node (lf 12819243183) (lf 140203773386943) (lf 16845766792) (lf 12819243183)) (node (lf 106115691389105) (lf 3473791) (lf 1130534361642156102) (lf 106115691389105)) (node (lf 1826911) (lf 17047289982) (lf 1826911) (lf 1826911))))) (node (node (node (node (lf 1138821) (lf 139653010940062) (lf 126458065109076) (lf 1138821)) (node (lf 102815008792731) (lf 2023635) (lf 116561655054420) (lf 102815008792731)) (node (lf 16040583343) (lf 3383707) (lf 138003205914712) (lf 16040583343)) (node (lf 13624713411) (lf 136352864723064) (lf 118759604944984) (lf 13624713411))) (node (node (lf 11074117765) (lf 15369789637) (lf 17046683738) (lf 11074117765)) (node (lf 12819095707) (lf 8523817079) (lf 1035953272043389028) (lf 12819095707)) (node (lf 135802102669463) (lf 3424597) (lf 16845553686) (lf 135802102669463)) (node (lf 13490495625) (lf 102261695397928) (lf 13490495625) (lf 13490495625))) (node (node (lf 94567463469188) (lf 61030076604459) (lf 837769592289312822) (lf 94567463469188)) (node (lf 125355399856260) (lf 206716307161204) (lf 1144039658134208598) (lf 125355399856260)) (node (lf 12953559227) (lf 3359083) (lf 16845684774) (lf 12953559227)) (node (lf 5839167571) (lf 1144008871808679980) (lf 5839167571) (lf 5839167571))) (node (node (lf 12282159251) (lf 201219084509290) (lf 109963645763642) (lf 12282159251)) (node (lf 1417261) (lf 2056381) (lf 1144039658134257764) (lf 1417261)) (node (lf 140200686117023) (lf 3539321) (lf 1130514568553513002) (lf 140200686117023)) (node (lf 15101272265) (lf 13423345728) (lf 15101272265) (lf 15101272265)))) (node (node (node (lf 1204359) (lf 15101313244) (lf 737366) (lf 1204359)) (node (lf 1286173) (lf 2056371) (lf 116561655185492) (lf 1286173)) (node (lf 1466419) (lf 3195179) (lf 137999045197850) (lf 1466419)) (node (lf 15235375299) (lf 10469851164) (lf 107763280150566) (lf 15235375299))) (node (node (lf 1122439) (lf 1892455) (lf 16644833400) (lf 1122439)) (node (lf 1335331) (lf 8523800679) (lf 136352864600170) (lf 1335331)) (node (lf 12953526455) (lf 3391835) (lf 1130514567211335702) (lf 12953526455)) (node (lf 13826089098) (lf 11543593004) (lf 13826089098) (lf 13826089098))) (node (node (lf 1433759) (lf 109412288176132714901618730) (lf 864791190053584950) (lf 1433759)) (node (lf 1035927981531652230) (lf 1121531563521802424) (lf 136354475212890) (lf 1035927981531652230)) (node (lf 12953559197) (lf 3211631) (lf 16845881406) (lf 12953559197)) (node (lf 14295916691) (lf 12214550582) (lf 14295916691) (lf 14295916691))) (node (node (lf 12416376969) (lf 1144045712428351662) (lf 102261695660090) (lf 12416376969)) (node (lf 97318390243469) (lf 1126034063100707004) (lf 138000118751274) (lf 97318390243469)) (node (lf 140200551833759) (lf 3416479) (lf 138002266783818) (lf 140200551833759)) (node (lf 50033349713947) (lf 14228717652) (lf 50033349713947) (lf 50033349713947)))) (node (node (node (lf 1335443) (lf 7181475939) (lf 868438) (lf 1335443)) (node (lf 103914386137229) (lf 9224480056518695862450) (lf 13422641238) (lf 103914386137229)) (node (lf 12550824083) (lf 3391803) (lf 138001461116990) (lf 12550824083)) (node (lf 1026937276696404162) (lf 1035913683316555804) (lf 1026937276696404162) (lf 1026937276696404162))) (node (node (lf 109960357789828) (lf 1892581) (lf 136354743648356) (lf 109960357789828)) (node (lf 6644129827) (lf 7986798647) (lf 1026943874570682452) (lf 6644129827)) (node (lf 34638576050203) (lf 3514795) (lf 1130493676758532122) (lf 34638576050203)) (node (lf 182526178574404) (lf 8486367059599694495788) (lf 182526178574404) (lf 182526178574404))) (node (node (lf 1543675923) (lf 893029) (lf 8486529194683838267446) (lf 1543675923)) (node (lf 1342130966965354539) (lf 1007707) (lf 1144039658134208602) (lf 1342130966965354539)) (node (lf 69823350956091) (lf 3359091) (lf 16846274670) (lf 69823350956091)) (node (lf 9003002017000365523092) (lf 136351656640566) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 14564139145) (lf 974947) (lf 1144037463137697850) (lf 14564139145)) (node (lf 8707709976289488437388) (lf 14093884496544902529118) (lf 2056328) (lf 8707709976289488437388)) (node (lf 9371810785588483047582) (lf 3359103) (lf 1130525565012131902) (lf 9371810785588483047582)) (node (lf 15101304989) (lf 15436677222) (lf 15101304989) (lf 15101304989)))) (node (node (node (lf 9463472261) (lf 1876069) (lf 15301640282) (lf 9463472261)) (node (lf 990895282651873428) (lf 2040053) (lf 125359359590500) (lf 990895282651873428)) (node (lf 105015777091751) (lf 3547567) (lf 138004682342510) (lf 105015777091751)) (node (lf 1630279) (lf 15435874344) (lf 1630279) (lf 1630279))) (node (node (lf 1663115) (lf 1876169) (lf 139653412798566) (lf 1663115)) (node (lf 1351717) (lf 17114783927) (lf 125359358771286) (lf 1351717)) (node (lf 9224227824150620029098) (lf 3457381) (lf 138001058578458) (lf 9224227824150620029098)) (node (lf 14966972615) (lf 1026943871886327852) (lf 14966972615) (lf 14966972615))) (node (node (lf 1220629) (lf 1941677) (lf 9372062982216054931510) (lf 1220629)) (node (lf 783720904639398026) (lf 1007725) (lf 125359358820452) (lf 783720904639398026)) (node (lf 106115691405471) (lf 3375481) (lf 1130525563401519142) (lf 106115691405471)) (node (lf 66526426882133) (lf 12482986042) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 118759605043336) (lf 679987) (lf 1144019866924826688) (lf 118759605043336)) (node (lf 11745452199) (lf 1148555360443678942) (lf 16845832328) (lf 11745452199)) (node (lf 106115624304824) (lf 1638535) (lf 1130525565817438282) (lf 106115624304824)) (node (lf 69825364451415) (lf 14227783764) (lf 69825364451415) (lf 69825364451415))))) (node (node (node (node (lf 1204357) (lf 139652943691934) (lf 14227947604) (lf 1204357)) (node (lf 711654513434574986) (lf 2023603) (lf 123159531028564) (lf 711654513434574986)) (node (lf 11879702701) (lf 3277079) (lf 138003608567902) (lf 11879702701)) (node (lf 14161584323) (lf 9060434006) (lf 999917873659625560) (lf 14161584323))) (node (node (lf 13221601413) (lf 15369789605) (lf 15302656100) (lf 13221601413)) (node (lf 14966579355) (lf 8121147495) (lf 125357748207716) (lf 14966579355)) (node (lf 9076653869361651925158) (lf 3473749) (lf 1130496975025029142) (lf 9076653869361651925158)) (node (lf 972888033719779464) (lf 13423181868) (lf 972888033719779464) (lf 972888033719779464))) (node (node (lf 1302667) (lf 109412288176133265261609034) (lf 8486340043499488362550) (lf 1302667)) (node (lf 56628540153895) (lf 1693419988264583256) (lf 1117019159478976598) (lf 56628540153895)) (node (lf 12685107373) (lf 3391851) (lf 16845717546) (lf 12685107373)) (node (lf 6107603027) (lf 13423263798) (lf 6107603027) (lf 6107603027))) (node (node (lf 12282224791) (lf 17114718439) (lf 1026930678686318650) (lf 12282224791)) (node (lf 97318390292645) (lf 1941725) (lf 9372063008604333998182) (lf 97318390292645)) (node (lf 140200551866551) (lf 3219847) (lf 1130525563669954602) (lf 140200551866551)) (node (lf 16711950553) (lf 12885639232) (lf 16711950553) (lf 16711950553)))) (node (node (node (lf 1335431) (lf 15101313240) (lf 1835094) (lf 1335431)) (node (lf 86322065875085) (lf 1859795) (lf 1117009269243183188) (lf 86322065875085)) (node (lf 3959873587) (lf 3260715) (lf 2056332) (lf 3959873587)) (node (lf 8338874188302428700867) (lf 1026906483659063324) (lf 118759605272664) (lf 8338874188302428700867))) (node (node (lf 1237127) (lf 61029808136231) (lf 17047486590) (lf 1237127)) (node (lf 2617548835) (lf 8523800663) (lf 1144050658216755320) (lf 2617548835)) (node (lf 16711622839) (lf 3473755) (lf 1130525562327777302) (lf 16711622839)) (node (lf 13624688778) (lf 136350985551916) (lf 13624688778) (lf 13624688778))) (node (node (lf 1695903) (lf 7315742821) (lf 864791191127326774) (lf 1695903)) (node (lf 1400875) (lf 2056315) (lf 1035953265466703962) (lf 1400875)) (node (lf 12684992669) (lf 3285391) (lf 16845946950) (lf 12684992669)) (node (lf 116562394103954) (lf 125356540198966) (lf 116562394103954) (lf 116562394103954))) (node (node (lf 14564139159) (lf 1958065) (lf 1144016568389943354) (lf 14564139159)) (node (lf 8707709976289488486564) (lf 2089087) (lf 16845471880) (lf 8707709976289488486564)) (node (lf 9371810785588751548590) (lf 3441021) (lf 1130511271360757822) (lf 9371810785588751548590)) (node (lf 12765696389844703002698) (lf 1638486) (lf 12765696389844703002698) (lf 12765696389844703002698)))) (node (node (node (lf 1597587) (lf 7181492323) (lf 16643981398) (lf 1597587)) (node (lf 121506572181645) (lf 991349) (lf 125357748158554) (lf 121506572181645)) (node (lf 1499191) (lf 3408193) (lf 138001997987910) (lf 1499191)) (node (lf 954873085387358340) (lf 1638440) (lf 954873085387358340) (lf 954873085387358340))) (node (node (lf 1155211) (lf 2040039) (lf 139653278580836) (lf 1155211)) (node (lf 11208532131) (lf 17114800375) (lf 1026937270387376212) (lf 11208532131)) (node (lf 32439015923739) (lf 3375461) (lf 1130494776270176282) (lf 32439015923739)) (node (lf 13893198023) (lf 864785693569187884) (lf 13893198023) (lf 13893198023))) (node (node (lf 1812127763) (lf 7315693613) (lf 1035927976967716918) (lf 1812127763)) (node (lf 1342130966965346338) (lf 1007675) (lf 126450951569498) (lf 1342130966965346338)) (node (lf 69823350956087) (lf 3391859) (lf 1130496976098770982) (lf 69823350956087)) (node (lf 9003002018649834291348) (lf 139650191573046) (lf 9003002018649834291348) (lf 9003002018649834291348))) (node (node (lf 101165137297544) (lf 974931) (lf 1035930175990972474) (lf 101165137297544)) (node (lf 11879702699) (lf 14093884496544902529086) (lf 137999850471462) (lf 11879702699)) (node (lf 9371806279240076607646) (lf 3383707) (lf 1130514570432561222) (lf 9371806279240076607646)) (node (lf 14832803997) (lf 1638506) (lf 14832803997) (lf 14832803997)))) (node (node (node (lf 10000343173) (lf 13134604257418382426180) (lf 15435874394) (lf 10000343173)) (node (lf 990895282651873420) (lf 2007269) (lf 126458871218278) (lf 990895282651873420)) (node (lf 105015777091735) (lf 3457357) (lf 1130488178797658132) (lf 105015777091735)) (node (lf 1035937878814244998) (lf 868392) (lf 1035937878814244998) (lf 1035937878814244998))) (node (node (lf 95118293049477) (lf 2040009) (lf 16643981418) (lf 95118293049477)) (node (lf 55528357437477) (lf 16577781943) (lf 136354475212886) (lf 55528357437477)) (node (lf 9224227824150620029082) (lf 3506533) (lf 1130507970409906202) (lf 9224227824150620029082)) (node (lf 16040714439) (lf 123156845903916) (lf 16040714439) (lf 16040714439))) (node (node (lf 10537312403) (lf 1957999) (lf 864793389076840506) (lf 10537312403)) (node (lf 837765199746654346) (lf 208915397509228) (lf 136354475212906) (lf 837765199746654346)) (node (lf 140200686117051) (lf 3408249) (lf 1130534359494672422) (lf 140200686117051)) (node (lf 123709622493385) (lf 125356808634426) (lf 123709622493385) (lf 123709622493385))) (node (node (lf 1269787) (lf 111830139851395718072385586) (lf 123158188081216) (lf 1269787)) (node (lf 12819226795) (lf 1148555360443678910) (lf 138001461084222) (lf 12819226795)) (node (lf 106115624304816) (lf 1835143) (lf 1130534361910591562) (lf 106115624304816)) (node (lf 140202833862863) (lf 14227816532) (lf 140202833862863) (lf 140202833862863))))))
set_option maxRecDepth 524288 in
private def p11729 : Prog := (q (q (q (ReplayFast.packedGroup 6 0xb6c020803b01ee038c06f808309de003e0078009015f068c01a408384de010406f828d050602bc095851901be0a0c1448233019e020c12180d505e30464285424381be033c0f6824101a907b60f68450848308bc28b41ed8356115a0dec1c300a502be14182db008200ec07b80e3002a003c06f828d015e13ba0cec283051208cc16c84f70a12140410282430a0d02be036812700d1010626c826f00ae07b4057854d051a0a0c09582d905b604d4020855b0a5a15fc08c844b05e6165c2be4041826a0674146828302560b6c02081bd048211b418682450232157a120c19d00820b641038240837b06f4274424183d611f408c855c808304d416c82db088a11240f5824500821602057c1ed04de015c12084ff0ae61554122815903d615d42b58075015d0906141826f051208cc0f68057051a136409582db026a09042ad852d0afe0d5408c8446848307b41378057051a0a0c26c812b04810b3e16d81190a5614c4186851e848304d416d824108da111412282cf0abd090609a82410a8a0b3e08c852484830b6c27540b385b613dc27880b30a1107b61378057051a0a0c26c812b05b215842b285570a4e15a408c8133033a165c16c856708de0bcc22941338ad213b41448283059e0b6416d856304660c2c223845108b2115c09981ed05e20902275c1ab0891136613784d900ad117e171845e88d704d416c82db08d6091423c82f30a4511ae171858103d6117e106846a80af117c02b44d98a8e09bc26c84eb00da15b2275c28304de0a242a384d909d2172c11982db09d615642b88555045e09140ac8477010217341ca44eb826a0a0c144823305b6155412284770a8a08bc2a744e98aa20b8c106855303d61534235c2db026a11aa26cc28905060b6c27b84ff0a06142409a824508da08142e582330a3e1402226c56905120a0c2b1823306161132035c06b0085135e0d58152865b0c1c196817b02510c3618685308703037c286430d848a149a185c569045e155a0acc5590aaa0a2414182330ae208bc26b415382a60562121c2f3045e1362120c24304820c12022c109008906c606f851a81af145406f856081ab155c06f8510816b00f40d840b3823202c61228448810715a406f851c80030c2c18680008083081c0de81c10af5000609a82cf05b20b6c0f6824501ae0e0406a847904b2000405880b5016603941788083011a0c14274804109d5148e2ae858105120a0c16d85790466147e117847681bf03dc06f41ad807a06ec0d6447d8a5e07ac296446f8b9e07ac2b3445f8a82150a227c26f0a75113616c85610aca0bcc0f584d886af0db41ab827e82a70b6416d844f02a6055c237415985b20b6c226847d02b2117a279c10902fd113e16c82db08a60554222434f84de1552196c2d905b603ec2d7430f8a8604d42b440df806e0b6c07480de8173009407580b9018502ee01d80ba860f0b6416d80a501f605ca170c2970659048e07c810a823b16f402c80a081fb0b9417082db01ea03cc07b80e281770b6c05d405780ae147c27980710a7902be17182d90422080a02bc53b05ca0b8c02e809d0a7a04e4096850f01fa14d401b8117015e047409180f90a46171c08580570a72039418380b1061d047609c853d025a113c03684f2815f14ec17282e300ba027429e8139025a143c07e8535022e047408f80fb0a6e148c08580af00ae039407483070a720c3e1a7830f01a503f601b80ed008102ee05d80fd01c50f4e162808985be0d7c1b6836a800f001c00e80a1011104e61e9853f02720b640ac84408a7f0b6c1f0413985b604e41f0448185b20b6c0bd816e827304e41e9432d854a0b1218ac36d065904e624082cf062a16cc09c8378862b10840fe841482730db418a813889030b64220436186c60d8222dc12d02f90c8e1b68322889f14dc29f828d05060b6c291812b0232112416c844f02a60564240444f85b2116c0aa844e8b5f02940bb405b8146016a09cc10f02b204e21bac37706ea16ba2a0c539048a1502102c20509e5174602c85c280af018c02b80550a3d173e2b2818b0ac5167601e81ac8aef00dc02243558ab608bc2bb430584fe0b7c2ce835485f30c1417c4041804a01022e5c1bd0b95173617282e300d701ac04e45cb85b2081a02dc03900b5172611c80348b8f0b6c05d80e28b8b0b9417082db01e203d401d80ff0172038a2e1c0a50b790d1e1bc808b86da0d1a02dc2db00b6022a2e0c2a505ee16562ca82c28b7f0bdc182c375060a0da61b482de8b7b0b6c2ddc0390115165e0de820682e30a942cb416f82e201340b745b985b60b64082826d009e05ca2dbc26705fd16d615382c28b5f0a942d745b385620be2189c377062516c6030809c8b5f0b4417c411b818e046a1acc35904fd0c961b18324859705ec13882e705960842195c3770655044e16d813f0282044c06e45ad800e005c0cb45ab827e16a401d80b901fe03720dbc15f027d062e01e81b7031606c20a1c2db028e050a2d4c2db0285169e16f833b06c60dba2d2c02d0069168e01681a50069081628181eb0a0d080e102804f04050c5e16f817906d60db418b45a185aa06ac12881ef0b3f0b7c195859d86ee0da22cdc297058a08841af833986da0ce22ccc2d5035607c22cbc2c505ee16561ae859386ee0dd2163c29705560b1a0e5c1cb039a006a161c2970585) (ReplayFast.packedGroup 6 0x85412781298b4e04a21b9c2d3042a093c17f424385b6090a157c2af03fa06da1b8c297053210d2110c24f04410dbe158815702690db60ee849486d70b441a84245842e09121b3c2b703d50d8e1b181ea843f0a6c1cd841d086e10c41e781c7042e0ab4130821e86c70a04176435b837609c20d1c21704c2068a1acc127069206821aac2a908310d4e14b829b08110d46069835f05c109161698244869f100c203834d85320d121a5c47104c211d21a2c2d3049e0854122434385a20a94111433f811204f219ec435049e10fa103c2d705a60f820d2c2d105a611020b8c29702e1012e0a281a4801b012401680330a02012c16c800d040e141a00ec01d0b4907060e0810100a50cee0308056866b058418040f981f202aa159c2b305520abc27342bf857e00d20d8c5a901ce06c2196c2a506590cce05481748663095409942f9854e084c17c8152865b16540a043298186018a190c50505d908160aa827e83b300bc03c400d83f6012c024802f005a004400684f1016a16f40ec8205070d0c7e175820c863b0aa4161431b83f6082a13fc27f05c1001e0038502862308541278128861f084c099430d829604240c0430b838a04e2184c2ed03ee065a182c09b01320444181c14700e10c0615e807485ff0334071819c85fb038c1974265828a099217cc35f067204ca17bc2db028a0bb217ac267057601b2178c21502650b960fa820c85bf039419f40b3857602ca10fc0c7043d09060f3805480270aa41204005806e001401d8013018a03ca166c14b006e00ec08482cc859f06ac0d042cd84ba03c2164c0cd01ba04ca117c22f033d03de07b8138858b02dc056428d81d215da0dfc2ad0269007e0df801e84ff0dd41ae426582b604440224263842604a2126c1f305d9092e07f81748337048c1a44195832a002c0cd424985120bb2123c027030a065a07bc0f701a9091606680e3034105ce07f81728487051c176424183ba088a117c0e3019908b6039809c84570424138422381120b0a110c215034104fe0e3813e843f08c407080c8841f07d405041f183ca083a011c0230b4507be013857683db07dc17641eb84d201b20eac17302ea05240ea41d782ea075608885a883a7037c0da41d1826e0c120c4c32b02f9061e0c48187052906de16882f882e30b440b841b185b616aa014c029018506be16885c0834b0b6c0db41a385a609320d0c2d30495067e1698248833b0b4c123417d85aa07ba0b7c2990445056614d81d282a70a5c162414185a20bd209fc2d503e104f614b82c882730a6c0e8413585a20bda099c299043d04a614c8220824f0d8c1ac412386c60cea069c36d01a5046618e831a822f0cd419840f7866a0ca2072c3350641038e1a9834a81c30d4c1a140df86a60c7a06ec3530679035e1bb834481ab0dcc16f40d386d60b7a066c37105bd032e1b782de81930d6c13f40bb83ee16c2059c2d90b6d00c601880c8815f00f40d740ad8062032a055c0310199026e01d80e2813300ec06e408780760382041c2d9060501d616c82fe80e30b6c09f406d85b20bf2035c2d9060101a6017806880c70a7c115405b8542075a02bc2a103a9015614e82cc808f0b6c0a0404585b604f2021c039010d00d6019819e803f00cc0d040078352001a007c09b05d60262003c001051a0a0c003805b0659001e003850f0002120427e801d000203ec16c82db02ee011c022816e800f003c003850f05060a340948037003a0b94171806a801f13f4003c2db000203ec16c817b02e6011c17282e309ea143c00e8071013a010a000c5490a9a152c000800f000e01fc09c85510176007a003c551001e03e427a8001000e00c4096812301ca01c403a8035022e02ec02d82e305b2084413785c9034a032c04180ad04060154199831106a2007c06985690ace0bcc132401f8a8e09141a7400f8a9a000402d828d050604ac172800f02fa015a003c01f000d015e03f806d0271001e01c82e505c60b6c003400f801e00b4287801d006a015c00e803900890156184806300aa1482041c1b30a5101b626b856c80af08fc098400f80fe04e402d803905b20b6c27b850309e204641378509048a13e407b80e3002a16f40d580a708a60bcc28340018a6615240008573001e13fc0188515003a00d40d281b30add00062a8826f00ae003c27a806d026a03e401882e305b20b6c2aa824508da00041b3834d04c608b4065800901a901b605d854680af15342a8800f0176035a020c10104d9008601680210069003e2a4800f089e0e0402b400f8a9a15440368041009a011c16d808301c6003c27a408380820a3414180ab025609bc03680b30092020c00e80ae81570104055806d009a011c16d84f501ae003c07140d78a8e154c0f5845e81ab080c01a80b183ca0842041c513026a020c28581190a21020e16d80d480db09bc03685730aaa020c12280d681070a0c2ac826f0aaa15c411784ff051208cc17282e305b6056423b8081072a15ac038809c80db15441378283051208cc146806d0256020c06f81270162151408c82cf026a149a058c2db026604d405840b389f204d4059412785b6157c298830f0232035622481ab0889020e14182890466147428882f1048207b2036c04104de0b94146828301560674235808300da049c0be815303d606c2041c44d0acd010602080cf01ae)) (q (ReplayFast.packedGroup 6 0xa641ba41d383a60cba172c25f03f6135a0dcc1b90b39092e2d4824b00e10b7e16980d2859707ec24042c7847a0fc2160c25104b20eb214ec1c70b310a0616a82d3099508ce13b80f68457094412c83be8443121c24984a0841b0a9415582a708b107e616a82d30841075e15581d585520f2a0e2c41b0b3210aa0dfc297067d06c60a480ba835b0da419585988353094412c83c48347094412c83c2831b0184050418b8222059c03841798222059c022417585aa113a0a0c185015d04d616882a504aa11c2089c23f07e1039e0e4817c81cb07f425f40c583ee0cea04cc2a70552132201ec297044500c6018803d080d010e1308457068e06fa01ec59d00860d9c11b8031035209441ff840b080a0ff40fe803c811b096c2ce80af037608ac19440438086023401881a908120b04205408384ba08aa03dc1c90961014615383d2808700c4204805100f6020c0218402810700c41f083c905ea101412782d308bd01ee02880310106100c12d838b00f5020e018840b06a606a41ca846f080901460188400807b115c1a38140806300c4046803d01320a7c12d807b04861674057804f037607ac1b3835b002e06340c28083050e0a8c031815101ce05d402840998062031401882f5011a00f42ce81eb050e0a0415181bb0106054404c83c1086610fc17c84388133167402780af002e06a412e824300a203940ba405188fe05e418c836102a6137a01ec031011a00f4062805100870a7c12d807b028e090c2ce80af03ea013c0f5835b002e06340c28287008606c40314051807a00c42ce80af00a2006400b8113013204d20bac2eb03ea010c2d4413f838a12ea09ac25105a607ac14383e105ea06a409a82e705d208242d481db00fe0a6c06a80d3022e0d7c09f82c7084504d60f58287009e0b6c09a814903ea0d8a09ac043063e16a2089c0310b3a0bd405781eb05020a1c01e8017009e06a412e824303ea010c0a180e5819e0d3a03dc25b05bd00f601e803100f603161b3859c80f700c403d808d82be06b4041407b84b600c41f0859d015e005c0c68185047a018c098802103d201ea01ec0310b3a06ec0f58083050e0a040af803c80f70f84027805580d201ea01ec0af001600642ce805105a60a6c0d48251007a026406a811708920ba42d4807f027e0d3201ec251035209740a3824303f203142138215007a0d2411080cf01e6024c2d4403d8246064c099403180620b9c106842b035200c412d84408063015401e803105ca0e3202ac42b007b0754018803d035205d4119813501ca0514172859d015e0944028804f0376006400b82370132010c08985a905960a1c02a81db011a0c9c0e38356811b0e4c1c7808d072104d60d4823707a102360e382d30536085c13082ad08ae062c1a48379024e023409a417583aa0a74018829b0352051c121859d015e014402781bb002e08ec115823702ea07d40eb80cf068a09141c84175828e06a42ce80af00a2013c0dd8017045608dc0ba845105a60a6c128846b09b505d60ba81a287a30944217842707a20cdc0c982f087a3035c20841d588620754119838b853e051c12181f50b3a02bc028804f03760d6c00b818d030a08ac0eb80e700c50d5e1e8838e83ab10c401881a905ca0b4c1c5417584a20b4c14d817501aa033c08b81d7027e01fc0ea80468347114426a418b842e071c169829b062a022c1ab813f0316068a0a0c261055a0502227c1c701ed0c9e0c98495064e04e2220c3d1084d0d361e8841c84cb0d6c2ce408d82a204340224031811a00c4119c329015d0396224859c811b02340a3859d015e014402781bb002e06340c2822b03ae00c403180e706b500c601881a908820b44072421f84aa034a072c29b086609540c980e48317033c0c54175869a09142704031806205d20c5c07f021a16a2018c14505a602340c5859d015e014402781bb0032005c0c6822b0132010c128832904ca16a4018810d050e08cc227821e82eb11440ba41d78086075a208c457085105d614d80af02ea0ca42084175811a167402780af002e010c0a380af030a06342ce804f00a20a6c0d4846d046a018c11e847702ea011c067824507e911de0a3811103620d6a236c29b0823107421b81c70b4207f420841d783ae011a160c2c108de11da1e8c2d308d90b1e16383d08927077424940f7853603da26cc2610851135e15b806c85ff097c17f445f856a0a641e942df8652117a0b7c1b505be05ba24ac0dd05e11206036825f033911f6153815288ef0b4c128840506a611aa23ac2d308e30a5c1e9435184a20b4c14b835088df08e41f6438b871611b60c982510536039606a80e5036911ae06680e308ad117e22480b488a7093c22943298032002c194444980a2112222bc21704c20672229c193042a0b4c164445184a2113e0c9821505a60a6c164444d828a04440ad80708783095412c83c088970404138444982160d6a223c25906850ca60c6818506511116031823d032d0f462da83d088630b4c14d842d085e0a94128822307470774207439584c20dca179c2f302f10be60c982f8869f0d3c1ca829b07460d3421c84198326095417c43e182ce0af403543a3886610c4122c25104890e7e0c9830a87370b4c12880d2872b10d41a6843e870f0e741d1839f04c206fa0ebc04303ad0e0614f824286ef04c403b437585a6) (ReplayFast.packedGroup 6 0x30401b401b814a16ea007c14d000e096c009810901e205fc09d800f00ba08840ad8151003612bc11a820d05860d7c19180e904fa0564205401b82a210b411a80ae801b003404f80a10072004402c85d1005600040c2801a804b08ac1b5401d83f609fa00cc22106a6007400c40158442001c012825b029a00541a98019834a06a419f84ae8013002400c8444804b096c003814d002a00761a980350859005608480f4800f001c0a68015053e096c17b8093003a009416d80a9046a054421780af0859009612d807102fe0a4408481ef00c5007600a800704b60a7c17b8093089a025c0fb814d05b602a400e80b90b52011c0ae802d022a01a200ac007029a007412d829f002a07dc1768289005e018c013808d000200941868576805f001c14f825b029a00540fb82ed0b620a2c0fb808f0452015a00ac007029a096c00a802f03ea025c0198027032e006401f81ee8067096c00e8063043600fc0198182807f0424077803782fe03fc04d4033803a021c019802c806b08ac1a1403380de08842c181a506a60b0419f81bb075d00be12d814d003a0a7c176828909fa018c1238001004b05ec27d4015800e053400e825b053e00940fa80a909fa071400a4025800e053400e825b053e009404b82ed09fa01cc1108504804b001c0a6801d009a04240bf8025061a04b40198176804b04140414015804a053412d829f05da0054061810909f500560a6809d0023006400a85bb0b86013c05a8000800f0044017800703ee0a7c12d82db029202a401a803f006e0124060833b0706072a017c0070022019c024802f0526031203bc297085609441a1404983ee096c14f824900c500be00381f7002200dc012802f018201e40478057039a072c02485ba805f009400380110186005405b807903ee007404785bb00ae016c05280a3050a00bc03b4079800e02ec033c00703ee004412d8095029e015c147804d00c5019607284cc809b00942bb402f80ce04c2003c00705b6096c14f8149015208840038011006a0b6c12d829f029202a405680630432086c0f4803f003a00bc03e8097048500be00e8037026200bc02f804c805f019403c802f003502b6003803505b6096c14f8149015207a405640e9827a08341ae859306260e1c05783d7023610f2057c12502e102b60758149003a02bc056807c815f03ac00e808f028604440988584815b04c403c8111023e011201ac2db04b60a7c0a480a90025001e01a81f5000e076c1084007800e08d40568443035206941a9833e815b0d4c05780e9034603b41f580ad036d03b615982c681d3040414b8446815f01ec0cc40ad82aa11a203dc2a5052e0b04111406780de04aa020c10504d900d61f48235000e128c020825b046a00d4251404184de042c07d822103d21284170817306ca046417981a70b2100d6138825f044210b40b981a7035d005e0df8442800f004411a825b053e053c00b800703ea02a41448063015e03b40568270800f08840208227002e0104057821b029e08d400e803704b60a7c03d80ef020e09bc003809703d200d410181c303b2014c033858480f703a4225809a8083088412d801100c608d4020404d86fa006a00fc07b027e12ca00bc14f002208d400e825b053e0864031801f031e02a427e81f5002e04c41088283045a01bc2e185bd02560134162418f8442096c00882350432018c020c0ed0081049626c842a808310b421783e902e6069c0b8825f04e1007e12d82190022018c076823504ca0a4c0c7801f04e1004612d829f00220b6c0a481ed046a004416d825b053e052405480410025021616d8131022207a40c3812500f10106008825b053e08a401381970032091c0a4801d008209c4083828d000e025c0498143008e0444199837680ab04c40908305040602140de4041804e065c2d6824705b60524054801d04de02b407780930082013c0f480550606061c12581210442163a02ac11102620152008c2350021069e23d8155034d06ee1f180d1087d060e0f4807c82830784108410182020cb2056c0ad05d904060808205076209841d94101863e0eda008c01103dd01960328078802308a400840ad8b720002008c1410021001e08380ad000e0bb2008c14f04b60a7c0dd80ef002207dc03082ed00020c1c04e4011829e096c0dd80ef020e009c080801d053e065c00c80ad000e02a41768097004e065c0c18011003a00dc18481fb0386014c0f481fc861307a411082030b0d05ce196827f02aa05ca0ddc0e9004e040412d827082e70d2c2394101829e096c080826f01dd040612d829f0202010404d804f037600640b98001061107f603e80678262019c03c41a788ca07f42314199884607f420b409982a60b8404c40a983ea0bb2019c0a9005b07a403c40038006004401680330332069a193c36d0919088e0fc8222858f0ab4263419d842a06720e2c073042105a60b4826b00e901ee0e3807a8027004c19341ad85a606b20d8c1fb0b41004e215829905a6093c009840f083607240d8807f0b3e0712009c345065e0b1c25a83bd09ba094c1698297002612f21a2c32f058e044c21a432f88020cbc14c842b081e0b4c1278012865f044c216432984ae093c1dd418983120cda193c2c7084d0c7e13083b4833f08540cf431985aa0b4c26842fd818e08c217cc2fd03390bae12883c085d3))) (q (q (ReplayFast.packedGroup 6 0x9cc119407d864601f204ec07703f201ec238409b83f211c2040c40d01020e2203ec07d01a5000611e8000812b02fc04a402d842a004401640638326018a020c2530081026615482a70981025e1098230812b0a64094408d809e0234128829705be0d7c0ea8152811b0234027404382a60d7c1b083390085012616b8048804f085c1308026800b0974002409387de07741f6409187461002047c1ab0369023612882ab08e9006607c801904e1008e16c8022807f09cc01f408b85a608ba021c299008500fe16e803e80ab097402a408985560a9c22a408784a21372042c2d705a60e92028c3290772094c25b4041821e0142004c009008101f613d813880f70aa4153841280f305ac135830080ef09440274047857a05b4023407385ce02c2034c16108b5014e16885be809b0b4416984e4806f0c6c0db400f87e2013400781e3006d01460688358809b0fe4026802984aa00a2026c1f900260fba023c20100d500f60c8805a807707dc0a0400f801e0fb2009c2a908e1003e007801307e601340fc82550196048c01d8237093d00ee023830e8007000c01d40098006002201ac00300a5004e00782210026003c24e402984a2129a007c029046e003400783f3056e05a40ca819301560f1c1fa8397018e1632016c341004d00a61fc83f3009a07e412a80cb064a00d41f74013832609540fc80f704ee00f4250400f801e013401684850912123401481b10356004c26b402d801e0134016805108a61262028c19304aa01dc0398237095500b624b81c7005a0bd40fd85a1094d00b624b81c7094a129c10b802d0362135a016c1ab04a207e417f40298392120a007c04d03f2003c24b8485093609540658325006a1242007c069009a07e403c8255001e123424781ab01aa045c028848b05ea07ec0be827708e1003e00782f503f6064c12a8021095a0c9c0ba400f809a003a009c25f0059003e0e3819304aa07e401481ab042a0084007801303f60cdc06e825f00da0cac06b82a3053a068409b80c8805307e401484aa802706ac009405183f2014203cc069009a07e424484a9038e129c12881ab006616840fd82f5094a0a9c10b81d1048901a6233846908ca11840c9825500d205d203bc19303560084172801280e707e4014407182960602037c2a708e101a623181dd08c1019612a806480630d7c1cd804e80070dfc1be80310005019e027825108e1019616a80ca8007079411e800280c70954014403183e600c202dc1f700b5004e007819b0025017e0a38044807700ec0e0405d84aa05ba027c04f0855008e12e802280b3099c19a405782a20052027c3f703ca013c10481f3080e08fc21f8239047a10e420c843280ab0a84126404f80aa015c21f81fb03e6101c210841503ba013c1af8323062a0c2c0d980e680af08fc1fb405581620fda027c31d0829013614c829b091101261558470808f0fcc0c983ec8087032c13c8132807f09e42cd40398552103201bc1f3042100d60ee839e806709440d6403183be0842017c1ab04a20be40be402d85320dca015c193081100a610982c8804f0ad417e40238542053c0f64021838e08540c983310356062200ec0bf0869006e0f981408033040c055401781c20dea00ac14b09e5004612783390116098c00880bd019e03ba009c24f03390046127819e801f093c178400d857204bc120400b83fe07aa004c16502c6014a003c15507b10006003800f029e00040fb818c8003003c0a7800704b60a7c004800b001a009c0008021001e053c12d8018801b096c14f8243002d002e0fa8015095e001c0f48221040601942c440098452003c0a7800704b60a7c004824300550026005825b001e001c0a782250012004a005c00f003a096c003814f01e6036c0fa85ad002a0e14006829f044a008c0f482210b0a002c0084019853e07a41108320802b003c0a7800704b60a7c00c8029005a0006054820f013e005402f801b009e1674000402d800e003c0a78019005200ac12d829f03d2088401083208057005c12d80f300760a7c112800901fa0bb2014c019001e009e12d8380803b06e4018401983ea08840fa807707f5005e12d80f301ea018c083821b0135002e098811103ea0b8c0a7800b030e048403880910b4a0212008c1cf0021004e07980f5020e026a008c00f000e096c0a780f501e603640068131022200640fa82e3053e0a5413782bf00a9003e11a829f04b60034008800f0052068c0198442801f003c14b829f04b6004401481a90056022404c400f853e096c00880290026003c0068017004e0072012c29706d500760ed802d02aa00741054017852e00940174011802210b2009c235053e096c0098029006a06a40158016806b0034009829f04b600a403d81a300670fac1f18155084610ec21f81ab008500b614b802d076500be14b83b7005b09441b5402985b6052405440138052110c00981a9037e00ae16b82d308f100a621682970069009e14b802584b20daa00cc039007616a2004c25b00110056176811d013d004614b80250945003e0fb81f500310036003825b053e053400781f50152027c050800d0ba213ca007c14d000e096c14f800f03ee0bb400a825b03ee003614f814d05da0a2417b800d0022018a00ac1090b8a05fa008c14d013e02840088028801f0054003800f0032053412d810901e2) (ReplayFast.packedGroup 5 0x17a014c0890025001e0038052802701ec1fd400f801608ec0fc83f3072e00cc1d3400b801602041f9400b87f200f41af821d052e07e401480d2800b00c4012808d007a0d7c0078079008e00640058081029e001401a400f801e020400982eb052e034c03e81930631003e040829705de014406982d5001d006600c82b7057a023415d843b0102019c018801f00c60d4c151828707aa10d4211804f005601040a580830212097c01683a0808306ac1d7804100b60f8c03f804a805701cc1fc4019856e0af404682bb087602040338435084600ac02781ab0032007402e40198876097409880390031018e15b80630811019e109821709c5016603b80d280730e8406383d4801f1094001c0030072003c11f8422807308f402c849a8007000c01c841d040e08d420f82a700cd00e61ee82d704aa00e42384003800601bc03dc081001d01be11e808d02ce02cc175807b063201bc267407b82ce02cc0fc841f009200c400d83fe8007000c046406181020cf202dc2510326074c14e403d802604f2019c2130065004e009803d007700ec012403d8026024c03d80b08027024400980610049004e012809d03b6016c0c88281052e021c0668013007a037c261808f0971021e12a808680070af40a3818b02ce05e41f080a7000601d2020c2d3008100c61f88031047210a2044c261009d017e0a8805e8063044c018408584a20b3a018c42d052e00c423e40198032162a00bc261004e005c1b74081813a08ec11e83f880f707d40124069854e0ad4156845c80c70af4046401d874200741d7405f8222017a021c29907e5001e00383e4804701840218023034a095401e4043843a0bac02782d3007b010c01e81be80b308ec007402f842e00ba024c29900c500ce12b8094804b0234019807700260092019c033013a0c62012c077004a00cc04e8297098a130c169836908e2035c13a80488067016412a808d0066059c02782d308e202cc03d405984aa0094050404984ee0af414b803903560b2c2d04033809e081c12a829708e209dc15483db081a02040194043852e010c13a8273059100fe01f809f0092058400a4049813e00fc04e805904aa01240eb820708e1016602483df079e0b5c15580668093057c00a403f813e0274024808d00b20bac034803f010a01bc1ce403f85d60164103803f00de0eaa01fc0bf007d012604f809d009201641758099013501a60a280688093027404f8089013a0ea41e783df04b20122044c15f01660bac044809a807b076c01e409f813e027421b8255014306941aa8470807f00fc14b85a70622013a04ec2350139027e03b802480fb0a5c03e835f0586)) (q (ReplayFast.packedGroup 4 0x2c027801b0032003403681fb0102000c0108012801b002c000804f0036006400f800d05f607c4003400581020014004808106e2013c1698151062e0092004c007009e020c11c8015021201c409680810006097c0a5825d005200441a082cd001209a4034802f012d000e0018434801b000c006402f800600e2016c00300c100ae001842c8053000c21d401d8006007200fc003003d009e0018416804b000c1f5402380060f8a00bc00307a9004e0018408801f000c2214005867a000e04e8005007a0d7c001804d052e0162002c03100760012001c03d06c2000a006c0b300d601d421d81fb04be00ba001c001052e0192000c00f000600041e6800d0061000e1cc8003084a004c00b804e8027107c11b8001802600042128423000a008c040841c800300041a884228003009400982ef00021342012c1350845004e040841d0062003c00980250532108c00681e700060f3411b8425083e0b440ab82b1009200dc0f983fe80270094009823b04aa1072009c2550102134a007c3e7001600fc211400b847e001e005823707ea002c11d804f000e09440098261001e0ab4021805700a5001e0278029072e0d040038013004e0f1a014c00b04760fcc14c81f9043d001e00982ad001e002c11d83f30086084c014804f049e022c0038053019e) (q (ReplayFast.packedGroup 2 0x204008800b0006008c000802d001e00240408371004a055415780268007013c169808100060dc41278215019a038c00280cf010a0002002c00b06e20b4c001824f019608540078005028e01140868111002e0ac40938001028e0b6c0e3803100aa004a005c00b001900460278003003a0ba2006c02b0002) (ReplayFast.packedGroup 0 0x7047e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok11729 : (runProg 5 (evenMask 217) (s11729,get4 s11729 0) p11729).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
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
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  intro h3 h5 h8 h15 h23 h26 h28 h30 h38 h40 h46 h64 h76 h80 h84 h90 h102 h104 h107 h109 h116 h117 h120 h128
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u15 := negOk (f:=f) (i:=15) (fun eq => h15 ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u39 := (R u8 (R u7 Z306 7) 8)
  have u72 := (R u8 Z334 8)
  have u6 := (R u40 (R u8 (R u7 Z338 7) 8) 40)
  have u4 := (R u40 (R u8 (R u7 Z341 7) 8) 40)
  have u16 := (R u40 (R u8 (R u7 Z343 7) 8) 40)
  have u24 := (R u40 (R u8 (R u7 Z344 7) 8) 40)
  have u12 := (R u76 Z546 76)
  have u36 := (R u40 (R u38 (R u8 Z2043 8) 38) 40)
  have u48 := (R u40 (R u38 (R u8 Z2045 8) 38) 40)
  have u56 := (R u40 (R u38 (R u8 Z2046 8) 38) 40)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s11729 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z2437,(R (R (R Z5375 u26 26) u48 48) u90 90),(R u1 Z15 1)⟩,⟨Z609,(R u121 Z2949 121),(R Z5649 u117 117),Z609⟩,⟨(R u71 Z1171 71),(R Z3260 u128 128),(R Z6004 u4 4),(R u71 Z1171 71)⟩,⟨(R (R Z1658 u80 80) u128 128),(R Z4408 u117 117),Z6708,(R (R Z1658 u80 80) u128 128)⟩⟩,⟨⟨(R u65 Z64 65),(R Z2582 u52 52),(R (R (R (R Z5393 u26 26) u90 90) u109 109) u117 117),(R u65 Z64 65)⟩,⟨(R Z704 u80 80),(R u126 (R u121 Z2997 121) 126),(R (R Z5691 u36 36) u48 48),(R Z704 u80 80)⟩,⟨Z1374,Z3677,(R (R Z6112 u16 16) u80 80),Z1374⟩,⟨(R Z1816 u107 107),(R (R (R Z5086 u26 26) u84 84) u90 90),(R Z1816 u107 107),(R Z1816 u107 107)⟩⟩,⟨⟨(R Z294 u72 72),Z2722,(R (R (R Z5414 u26 26) u90 90) u117 117),(R Z294 u72 72)⟩,⟨Z897,Z3071,(R Z5802 u107 107),Z897⟩,⟨Z1497,Z3786,Z6272,Z1497⟩,⟨(R u71 Z2023 71),(R Z5299 u117 117),(R u71 Z2023 71),(R u71 Z2023 71)⟩⟩,⟨⟨(R u76 Z479 76),Z2836,(R Z5522 u36 36),(R u76 Z479 76)⟩,⟨(R Z1074 u117 117),(R u126 Z3197 126),Z5856,(R Z1074 u117 117)⟩,⟨Z1586,Z3860,Z6460,Z1586⟩,⟨(R u76 Z2281 76),(R (R (R Z5336 u26 26) u90 90) u117 117),(R u76 Z2281 76),(R u76 Z2281 76)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z2501 u104 104) u128 128),(R (R Z5380 u26 26) u90 90),(R u65 Z22 65)⟩,⟨(R Z650 u109 109),(R u121 Z2958 121),(R Z5666 u36 36),(R Z650 u109 109)⟩,⟨(R u120 Z1223 120),Z3428,(R Z6028 u4 4),(R u120 Z1223 120)⟩,⟨(R u65 Z1695 65),(R (R (R Z4943 u26 26) u90 90) u107 107),(R Z7031 u6 6),(R u65 Z1695 65)⟩⟩,⟨⟨(R u65 Z69 65),(R u116 Z2602 116),(R (R (R Z5398 u26 26) u48 48) u90 90),(R u65 Z69 65)⟩,⟨(R u71 Z748 71),(R u57 Z3021 57),(R Z5696 u36 36),(R u71 Z748 71)⟩,⟨Z1391,Z3713,Z6204,Z1391⟩,⟨Z1871,(R (R Z5202 u26 26) u90 90),Z1871,Z1871⟩⟩,⟨⟨(R u71 Z327 71),Z2741,(R Z5427 u117 117),(R u71 Z327 71)⟩,⟨(R Z964 u84 84),(R (R (R Z3097 u28 28) u52 52) u64 64),(R Z5810 u107 107),(R Z964 u84 84)⟩,⟨(R u126 Z1536 126),Z3805,(R (R (R Z6308 u16 16) u24 24) u80 80),(R u126 Z1536 126)⟩,⟨(R u57 Z2095 57),(R (R Z5317 u26 26) u90 90),(R u57 Z2095 57),(R u57 Z2095 57)⟩⟩,⟨⟨(R Z545 u107 107),(R u120 Z2859 120),(R Z5530 u36 36),(R Z545 u107 107)⟩,⟨Z1105,(R u126 Z3208 126),(R Z5878 u6 6),Z1105⟩,⟨Z1594,Z3873,Z6492,Z1594⟩,⟨(R Z2289 u107 107),(R (R (R Z5345 u26 26) u48 48) u90 90),(R Z2289 u107 107),(R Z2289 u107 107)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z2506 u80 80) u104 104) u128 128),(R (R (R Z5384 u26 26) u90 90) u107 107),(R u65 Z27 65)⟩,⟨Z685,(R u121 Z2962 121),(R (R (R Z5672 u36 36) u107 107) u109 109),Z685⟩,⟨(R u121 Z1274 121),Z3524,(R Z6052 u6 6),(R u121 Z1274 121)⟩,⟨Z1712,Z5042,Z7793,Z1712⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2635 u52 52),(R (R Z5403 u26 26) u90 90),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z817 1),(R u57 Z3031 57),(R Z5759 u107 107),(R u1 Z817 1)⟩,⟨(R (R Z1442 u84 84) u90 90),Z3739,Z6232,(R (R Z1442 u84 84) u90 90)⟩,⟨(R (R Z1923 u109 109) u117 117),Z5230,(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩⟩,⟨⟨(R u71 Z332 71),(R u62 (R u38 Z2780 38) 62),(R Z5483 u109 109),(R u71 Z332 71)⟩,⟨Z1032,(R u62 (R u57 Z3125 57) 62),(R (R Z5824 u109 109) u117 117),Z1032⟩,⟨Z1553,Z3824,(R (R Z6328 u16 16) u80 80),Z1553⟩,⟨(R Z2157 u46 46),(R (R Z5322 u26 26) u90 90),(R Z2157 u46 46),(R Z2157 u46 46)⟩⟩,⟨⟨(R u76 Z586 76),(R (R u120 (R Z2928 u104 104) 120) u128 128),(R Z5567 u48 48),(R u76 Z586 76)⟩,⟨Z1126,Z3229,(R Z5964 u4 4),Z1126⟩,⟨Z1602,Z3877,Z6576,Z1602⟩,⟨(R Z2320 u46 46),(R (R (R (R Z5356 u26 26) u36 36) u48 48) u90 90),(R Z2320 u46 46),(R Z2320 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z2541 121),(R (R (R Z5389 u26 26) u90 90) u107 107),(R u65 Z33 65)⟩,⟨(R Z699 u80 80),(R u62 (R u57 Z2970 57) 62),(R (R (R Z5683 u36 36) u109 109) u117 117),(R Z699 u80 80)⟩,⟨Z1358,Z3616,(R Z6080 u6 6),Z1358⟩,⟨(R Z1763 u102 102),(R (R (R (R Z5080 u26 26) u84 84) u90 90) u109 109),(R Z1763 u102 102),(R Z1763 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R u120 (R u116 Z2698 116) 120),(R (R (R Z5408 u26 26) u90 90) u117 117),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z843 65),(R u121 Z3048 121),(R (R Z5790 u107 107) u109 109),(R u65 Z843 65)⟩,⟨(R Z1470 u30 30),Z3776,Z6248,(R Z1470 u30 30)⟩,⟨(R u71 Z2018 71),Z5271,(R u71 Z2018 71),(R u71 Z2018 71)⟩⟩,⟨⟨(R u65 Z418 65),(R u62 (R u38 Z2792 38) 62),Z5502,(R u65 Z418 65)⟩,⟨Z1051,(R u126 (R u121 Z3151 121) 126),(R Z5831 u109 109),Z1051⟩,⟨Z1566,Z3837,Z6416,Z1566⟩,⟨Z2207,(R (R (R Z5328 u26 26) u36 36) u90 90),Z2207,Z2207⟩⟩,⟨⟨(R (R u76 Z594 76) u80 80),(R u57 Z2942 57),(R Z5583 u117 117),(R (R u76 Z594 76) u80 80)⟩,⟨(R u71 Z1161 71),(R Z3234 u64 64),(R Z5984 u4 4),(R u71 Z1161 71)⟩,⟨(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64),Z3882,Z6644,(R (R (R (R Z1628 u24 24) u28 28) u30 30) u64 64)⟩,⟨(R (R Z2396 u102 102) u109 109),(R (R (R Z5361 u26 26) u36 36) u90 90),(R (R Z2396 u102 102) u109 109),(R (R Z2396 u102 102) u109 109)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z2448 u107 107) u109 109),(R (R Z5376 u26 26) u90 90),(R u65 Z19 65)⟩,⟨(R (R Z620 u5 5) u15 15),(R u121 Z2954 121),(R (R Z5663 u36 36) u107 107),(R (R Z620 u5 5) u15 15)⟩,⟨(R u71 Z1174 71),(R Z3261 u128 128),(R Z6008 u4 4),(R u71 Z1174 71)⟩,⟨(R u65 Z1689 65),(R (R Z4486 u36 36) u48 48),(R Z6825 u4 4),(R u65 Z1689 65)⟩⟩,⟨⟨(R u65 Z65 65),Z2585,(R (R (R Z5395 u26 26) u90 90) u109 109),(R u65 Z65 65)⟩,⟨(R u71 Z742 71),Z3018,(R (R Z5692 u36 36) u48 48),(R u71 Z742 71)⟩,⟨Z1375,Z3708,Z6172,Z1375⟩,⟨(R u116 Z1854 116),(R (R (R Z5087 u26 26) u84 84) u90 90),(R u116 Z1854 116),(R u116 Z1854 116)⟩⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z2731,(R (R Z5417 u26 26) u90 90),(R (R Z295 u72 72) u102 102)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z3092 u52 52) u64 64),(R (R Z5803 u107 107) u117 117),(R (R Z911 u84 84) u90 90)⟩,⟨Z1498,Z3789,Z6292,Z1498⟩,⟨(R Z2024 u104 104),(R Z5308 u117 117),(R Z2024 u104 104),(R Z2024 u104 104)⟩⟩,⟨⟨(R (R (R Z514 u3 3) u12 12) u15 15),(R (R (R Z2848 u23 23) u39 39) u56 56),(R (R Z5523 u36 36) u107 107),(R (R (R Z514 u3 3) u12 12) u15 15)⟩,⟨(R Z1075 u117 117),(R u126 Z3198 126),(R Z5858 u117 117),(R Z1075 u117 117)⟩,⟨Z1588,Z3861,Z6468,Z1588⟩,⟨(R u76 Z2284 76),(R (R Z5338 u26 26) u90 90),(R u76 Z2284 76),(R u76 Z2284 76)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z2503 u80 80) u128 128),(R (R Z5381 u26 26) u90 90),(R u65 Z23 65)⟩,⟨(R Z651 u109 109),(R u121 Z2959 121),(R Z5667 u36 36),(R Z651 u109 109)⟩,⟨(R (R Z1229 u72 72) u84 84),Z3443,(R Z6036 u6 6),(R (R Z1229 u72 72) u84 84)⟩,⟨(R u65 Z1698 65),(R (R Z4946 u26 26) u90 90),(R (R (R Z7413 u16 16) u28 28) u80 80),(R u65 Z1698 65)⟩⟩,⟨⟨(R u65 Z70 65),Z2611,(R (R (R (R Z5399 u26 26) u48 48) u90 90) u117 117),(R u65 Z70 65)⟩,⟨(R u71 Z749 71),(R u57 Z3022 57),(R (R Z5698 u36 36) u117 117),(R u71 Z749 71)⟩,⟨Z1393,Z3733,Z6208,Z1393⟩,⟨(R u38 Z1879 38),(R (R Z5203 u26 26) u90 90),(R u38 Z1879 38),(R u38 Z1879 38)⟩⟩,⟨⟨(R u71 Z329 71),Z2744,Z5430,(R u71 Z329 71)⟩,⟨(R Z966 u84 84),(R u116 Z3117 116),(R (R (R Z5819 u48 48) u109 109) u117 117),(R Z966 u84 84)⟩,⟨(R u126 Z1541 126),Z3806,(R (R (R Z6312 u16 16) u28 28) u80 80),(R u126 Z1541 126)⟩,⟨(R u121 Z2117 121),(R (R (R Z5318 u26 26) u90 90) u107 107),(R u121 Z2117 121),(R u121 Z2117 121)⟩⟩,⟨⟨(R u76 Z574 76),(R u120 Z2860 120),(R (R Z5559 u48 48) u109 109),(R u76 Z574 76)⟩,⟨Z1108,(R u126 Z3209 126),Z5898,Z1108⟩,⟨Z1597,Z3874,(R Z6536 u28 28),Z1597⟩,⟨Z2310,(R (R Z5350 u26 26) u90 90),Z2310,Z2310⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u57 Z2509 57),(R (R (R Z5385 u26 26) u90 90) u107 107),(R u65 Z29 65)⟩,⟨Z687,(R u121 Z2963 121),(R (R (R Z5673 u36 36) u48 48) u107 107),Z687⟩,⟨(R u121 Z1279 121),Z3572,(R Z6056 u6 6),(R u121 Z1279 121)⟩,⟨(R u38 Z1729 38),Z5046,(R u38 Z1729 38),(R u38 Z1729 38)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z2665,(R (R (R Z5404 u26 26) u90 90) u117 117),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u1 Z828 1),(R u57 Z3032 57),(R Z5766 u109 109),(R u1 Z828 1)⟩,⟨Z1459,Z3756,(R (R Z6236 u16 16) u80 80),Z1459⟩,⟨(R u40 (R u38 Z1925 38) 40),(R Z5231 u117 117),(R u40 (R u38 Z1925 38) 40),(R u40 (R u38 Z1925 38) 40)⟩⟩,⟨⟨(R (R u71 Z333 71) u72 72),(R u62 Z2781 62),(R Z5487 u109 109),(R (R u71 Z333 71) u72 72)⟩,⟨(R (R Z1046 u5 5) u23 23),(R u62 (R u57 Z3129 57) 62),(R Z5826 u109 109),(R (R Z1046 u5 5) u23 23)⟩,⟨Z1554,Z3830,(R (R Z6340 u16 16) u80 80),Z1554⟩,⟨(R Z2159 u46 46),(R (R (R Z5323 u26 26) u90 90) u117 117),(R Z2159 u46 46),(R Z2159 u46 46)⟩⟩,⟨⟨(R u76 Z588 76),(R u57 Z2938 57),(R (R Z5568 u48 48) u117 117),(R u76 Z588 76)⟩,⟨Z1127,Z3231,(R Z5968 u4 4),Z1127⟩,⟨Z1603,Z3878,Z6580,Z1603⟩,⟨(R u126 Z2386 126),(R (R (R Z5357 u26 26) u36 36) u90 90),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(R u121 Z2542 121),(R (R (R (R Z5390 u26 26) u48 48) u90 90) u109 109),(R u65 Z34 65)⟩,⟨(R Z700 u80 80),(R u62 (R u57 Z2971 57) 62),(R (R Z5685 u36 36) u109 109),(R Z700 u80 80)⟩,⟨(R Z1363 u28 28),Z3619,(R Z6092 u6 6),(R Z1363 u28 28)⟩,⟨(R Z1764 u102 102),(R (R (R Z5082 u26 26) u84 84) u90 90),(R Z1764 u102 102),(R Z1764 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R u120 (R u116 Z2703 116) 120),(R (R Z5410 u26 26) u90 90),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u65 Z849 65),(R u121 Z3055 121),(R (R Z5794 u107 107) u109 109),(R u65 Z849 65)⟩,⟨Z1487,Z3778,(R Z6252 u24 24),Z1487⟩,⟨(R u71 Z2019 71),(R Z5273 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩⟩,⟨⟨(R u65 Z424 65),(R u126 (R u120 Z2809 120) 126),(R Z5505 u117 117),(R u65 Z424 65)⟩,⟨Z1054,(R u126 (R u121 Z3157 121) 126),(R Z5838 u48 48),Z1054⟩,⟨Z1580,Z3839,Z6428,Z1580⟩,⟨Z2242,(R (R (R Z5331 u26 26) u90 90) u107 107),Z2242,Z2242⟩⟩,⟨⟨(R (R u76 Z597 76) u80 80),(R u57 Z2943 57),(R (R Z5591 u36 36) u48 48),(R (R u76 Z597 76) u80 80)⟩,⟨(R u71 Z1163 71),Z3257,(R (R Z5988 u4 4) u24 24),(R u71 Z1163 71)⟩,⟨Z1637,Z3884,Z6652,Z1637⟩,⟨Z2401,(R (R (R Z5362 u26 26) u36 36) u90 90),Z2401,Z2401⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z2450 u107 107) u109 109),(R (R Z5377 u26 26) u90 90),(R u65 Z20 65)⟩,⟨Z628,(R u121 Z2956 121),(R (R Z5664 u36 36) u109 109),Z628⟩,⟨(R u71 Z1175 71),Z3341,(R Z6016 u4 4),(R u71 Z1175 71)⟩,⟨(R u65 Z1692 65),(R Z4506 u36 36),(R (R Z6844 u4 4) u28 28),(R u65 Z1692 65)⟩⟩,⟨⟨(R u65 Z67 65),(R u116 Z2589 116),(R (R (R Z5396 u26 26) u90 90) u109 109),(R u65 Z67 65)⟩,⟨(R u71 Z745 71),(R u57 Z3019 57),(R Z5693 u36 36),(R u71 Z745 71)⟩,⟨Z1377,Z3710,(R (R Z6176 u16 16) u80 80),Z1377⟩,⟨(R u116 Z1860 116),(R (R Z5111 u84 84) u117 117),(R u116 Z1860 116),(R u116 Z1860 116)⟩⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z2735,(R Z5423 u109 109),(R (R Z296 u72 72) u102 102)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R (R Z3093 u28 28) u52 52) u64 64),(R Z5806 u107 107),(R (R Z914 u84 84) u90 90)⟩,⟨(R u126 Z1530 126),Z3801,(R (R Z6300 u16 16) u80 80),(R u126 Z1530 126)⟩,⟨(R u57 Z2086 57),(R Z5309 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩⟩,⟨⟨(R u76 Z522 76),(R (R (R Z2849 u23 23) u39 39) u56 56),(R (R Z5524 u36 36) u109 109),(R u76 Z522 76)⟩,⟨Z1076,(R u126 Z3199 126),(R Z5859 u117 117),Z1076⟩,⟨Z1589,Z3864,Z6472,Z1589⟩,⟨(R u76 Z2286 76),(R (R (R Z5340 u26 26) u36 36) u90 90),(R u76 Z2286 76),(R u76 Z2286 76)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R (R (R Z2504 u80 80) u104 104) u128 128),(R (R (R (R Z5382 u26 26) u90 90) u107 107) u109 109),(R u65 Z25 65)⟩,⟨Z652,(R u121 Z2960 121),(R (R Z5668 u36 36) u117 117),Z652⟩,⟨Z1235,Z3519,(R Z6040 u6 6),Z1235⟩,⟨(R u65 Z1704 65),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z7415 u16 16) u80 80),(R u65 Z1704 65)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z2613,(R (R (R Z5401 u26 26) u48 48) u90 90),(R u71 (R u65 Z115 65) 71)⟩,⟨Z811,(R u57 Z3029 57),(R (R Z5703 u36 36) u117 117),Z811⟩,⟨(R u76 Z1426 76),Z3735,Z6212,(R u76 Z1426 76)⟩,⟨(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z5204 u26 26) u90 90) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117),(R (R (R Z1921 u102 102) u109 109) u117 117)⟩⟩,⟨⟨(R u71 Z330 71),Z2745,(R Z5435 u109 109),(R u71 Z330 71)⟩,⟨(R Z968 u84 84),(R Z3120 u128 128),(R (R Z5821 u48 48) u109 109),(R Z968 u84 84)⟩,⟨(R u126 Z1542 126),Z3820,(R (R Z6316 u16 16) u80 80),(R u126 Z1542 126)⟩,⟨(R u121 Z2119 121),(R (R (R Z5319 u26 26) u90 90) u109 109),(R u121 Z2119 121),(R u121 Z2119 121)⟩⟩,⟨⟨(R u76 Z580 76),(R Z2877 u117 117),(R (R Z5562 u109 109) u117 117),(R u76 Z580 76)⟩,⟨Z1114,(R (R u126 Z3210 126) u128 128),Z5906,Z1114⟩,⟨Z1598,Z3875,(R Z6548 u28 28),Z1598⟩,⟨Z2313,(R (R (R Z5353 u26 26) u36 36) u90 90),Z2313,Z2313⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u57 Z2512 57),(R (R (R (R Z5386 u26 26) u90 90) u107 107) u117 117),(R u65 Z31 65)⟩,⟨Z695,(R u121 Z2964 121),(R (R (R Z5676 u36 36) u107 107) u117 117),Z695⟩,⟨(R u121 Z1280 121),Z3591,(R Z6068 u6 6),(R u121 Z1280 121)⟩,⟨(R Z1759 u102 102),(R Z5047 u117 117),(R Z1759 u102 102),(R Z1759 u102 102)⟩⟩,⟨⟨(R (R Z190 u72 72) u84 84),(R u120 (R u116 Z2693 116) 120),(R (R Z5406 u26 26) u90 90),(R (R Z190 u72 72) u84 84)⟩,⟨(R u1 Z830 1),(R u57 Z3033 57),(R Z5768 u48 48),(R u1 Z830 1)⟩,⟨Z1461,Z3763,Z6240,Z1461⟩,⟨(R (R u38 (R Z1949 u6 6) 38) u46 46),Z5242,(R (R u38 (R Z1949 u6 6) 38) u46 46),(R (R u38 (R Z1949 u6 6) 38) u46 46)⟩⟩,⟨⟨(R u1 Z389 1),(R u62 (R u38 Z2789 38) 62),Z5494,(R u1 Z389 1)⟩,⟨(R (R Z1047 u5 5) u23 23),(R u62 (R u57 Z3130 57) 62),(R Z5827 u109 109),(R (R Z1047 u5 5) u23 23)⟩,⟨Z1557,Z3833,(R (R Z6348 u16 16) u80 80),Z1557⟩,⟨Z2187,(R (R Z5325 u26 26) u90 90),Z2187,Z2187⟩⟩,⟨⟨(R u76 Z592 76),(R u57 Z2939 57),(R Z5571 u48 48),(R u76 Z592 76)⟩,⟨Z1128,(R Z3232 u64 64),(R (R (R Z5972 u4 4) u16 16) u80 80),Z1128⟩,⟨Z1604,Z3880,Z6592,Z1604⟩,⟨(R u126 Z2390 126),(R (R (R Z5358 u26 26) u36 36) u90 90),(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2560,(R (R (R Z5391 u26 26) u90 90) u109 109),(R u65 Z62 65)⟩,⟨(R Z701 u80 80),(R u126 (R u121 Z2992 121) 126),(R (R Z5687 u36 36) u48 48),(R Z701 u80 80)⟩,⟨Z1372,Z3620,(R Z6100 u6 6),Z1372⟩,⟨Z1765,(R (R (R Z5083 u26 26) u84 84) u90 90),Z1765,Z1765⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R u120 (R u116 Z2704 116) 120),(R (R Z5411 u26 26) u90 90),(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,(R u121 Z3057 121),(R (R Z5796 u48 48) u107 107),Z864⟩,⟨Z1495,Z3780,(R Z6256 u28 28),Z1495⟩,⟨(R u71 Z2021 71),(R Z5292 u48 48),(R u71 Z2021 71),(R u71 Z2021 71)⟩⟩,⟨⟨Z440,(R u126 (R u120 Z2813 120) 126),Z5508,Z440⟩,⟨(R Z1072 u117 117),(R u62 Z3181 62),(R (R Z5839 u48 48) u117 117),(R Z1072 u117 117)⟩,⟨Z1582,Z3858,Z6440,Z1582⟩,⟨Z2245,(R (R (R Z5332 u26 26) u90 90) u109 109),Z2245,Z2245⟩⟩,⟨⟨(R (R u76 Z598 76) u80 80),(R u57 Z2947 57),(R Z5631 u109 109),(R (R u76 Z598 76) u80 80)⟩,⟨(R u71 Z1167 71),(R Z3258 u128 128),(R (R Z5992 u4 4) u28 28),(R u71 Z1167 71)⟩,⟨(R (R Z1655 u80 80) u128 128),(R (R (R Z4266 u26 26) u36 36) u90 90),Z6664,(R (R Z1655 u80 80) u128 128)⟩,⟨Z2413,(R (R (R Z5373 u26 26) u90 90) u107 107),Z2413,Z2413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z2453 u107 107) u109 109),(R (R (R Z5378 u26 26) u90 90) u117 117),(R u65 Z21 65)⟩,⟨(R Z647 u109 109),(R u121 Z2957 121),(R (R Z5665 u36 36) u48 48),(R Z647 u109 109)⟩,⟨(R u120 Z1212 120),Z3427,(R Z6020 u4 4),(R u120 Z1212 120)⟩,⟨(R u65 Z1694 65),(R (R Z4590 u107 107) u109 109),(R Z6878 u4 4),(R u65 Z1694 65)⟩⟩,⟨⟨(R u65 Z68 65),(R u116 Z2590 116),(R (R (R Z5397 u26 26) u48 48) u90 90),(R u65 Z68 65)⟩,⟨(R u71 Z746 71),(R u57 Z3020 57),(R (R Z5694 u36 36) u117 117),(R u71 Z746 71)⟩,⟨Z1389,Z3712,Z6188,Z1389⟩,⟨(R Z1866 u104 104),(R (R (R Z5196 u26 26) u36 36) u90 90),(R Z1866 u104 104),(R Z1866 u104 104)⟩⟩,⟨⟨(R u71 Z324 71),Z2740,Z5426,(R u71 Z324 71)⟩,⟨Z926,(R (R Z3094 u28 28) u64 64),(R Z5809 u107 107),Z926⟩,⟨(R u126 Z1535 126),Z3803,(R (R Z6304 u16 16) u80 80),(R u126 Z1535 126)⟩,⟨(R u57 Z2089 57),(R (R (R Z5315 u26 26) u36 36) u90 90),(R u57 Z2089 57),(R u57 Z2089 57)⟩⟩,⟨⟨(R u76 Z525 76),(R u120 Z2856 120),(R Z5526 u36 36),(R u76 Z525 76)⟩,⟨Z1103,(R u126 Z3207 126),Z5868,Z1103⟩,⟨Z1592,Z3868,Z6484,Z1592⟩,⟨(R u76 Z2287 76),(R (R (R Z5344 u26 26) u90 90) u109 109),(R u76 Z2287 76),(R u76 Z2287 76)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R (R Z2505 u80 80) u104 104) u128 128),(R (R (R (R Z5383 u26 26) u48 48) u90 90) u107 107),(R u65 Z26 65)⟩,⟨Z683,(R u121 Z2961 121),(R Z5670 u36 36),Z683⟩,⟨(R u57 Z1248 57),Z3522,(R (R (R Z6044 u6 6) u16 16) u80 80),(R u57 Z1248 57)⟩,⟨Z1706,(R Z5030 u109 109),(R (R Z7693 u24 24) u28 28),Z1706⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z2632,(R (R (R Z5402 u26 26) u48 48) u90 90),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z814 1),(R u57 Z3030 57),(R Z5707 u36 36),(R u1 Z814 1)⟩,⟨(R u76 Z1430 76),Z3738,Z6224,(R u76 Z1430 76)⟩,⟨(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R Z5206 u26 26) u90 90),(R (R (R Z1922 u102 102) u109 109) u117 117),(R (R (R Z1922 u102 102) u109 109) u117 117)⟩⟩,⟨⟨(R u71 Z331 71),(R u62 Z2777 62),(R Z5439 u117 117),(R u71 Z331 71)⟩,⟨Z1023,Z3124,(R Z5823 u109 109),Z1023⟩,⟨(R u126 Z1546 126),Z3823,(R (R Z6324 u16 16) u80 80),(R u126 Z1546 126)⟩,⟨(R (R Z2131 u107 107) u109 109),(R (R Z5321 u26 26) u90 90),(R (R Z2131 u107 107) u109 109),(R (R Z2131 u107 107) u109 109)⟩⟩,⟨⟨(R u76 Z582 76),(R u120 (R u116 Z2911 116) 120),(R Z5565 u109 109),(R u76 Z582 76)⟩,⟨Z1124,Z3211,(R (R Z5956 u4 4) u6 6),Z1124⟩,⟨Z1601,Z3876,Z6572,Z1601⟩,⟨(R Z2316 u46 46),(R (R (R (R Z5354 u26 26) u36 36) u90 90) u107 107),(R Z2316 u46 46),(R Z2316 u46 46)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2518 57),(R (R (R Z5388 u26 26) u90 90) u107 107),(R u65 Z32 65)⟩,⟨Z696,(R u62 (R u57 Z2966 57) 62),(R (R Z5681 u36 36) u109 109),Z696⟩,⟨Z1341,Z3615,(R Z6076 u6 6),Z1341⟩,⟨(R Z1760 u102 102),(R (R (R (R Z5076 u26 26) u36 36) u84 84) u90 90),(R Z1760 u102 102),(R Z1760 u102 102)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R u120 (R u116 Z2697 116) 120),(R (R Z5407 u26 26) u90 90),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z840 65),(R u121 Z3045 121),(R Z5775 u117 117),(R u65 Z840 65)⟩,⟨Z1464,Z3775,Z6244,Z1464⟩,⟨(R u71 Z2016 71),(R Z5243 u117 117),(R u71 Z2016 71),(R u71 Z2016 71)⟩⟩,⟨⟨(R u1 Z398 1),(R u62 Z2790 62),(R Z5499 u117 117),(R u1 Z398 1)⟩,⟨(R (R Z1049 u5 5) u23 23),(R u62 (R u57 Z3131 57) 62),(R (R Z5828 u109 109) u117 117),(R (R Z1049 u5 5) u23 23)⟩,⟨Z1560,Z3835,Z6404,Z1560⟩,⟨Z2188,(R (R Z5326 u26 26) u90 90),Z2188,Z2188⟩⟩,⟨⟨(R (R u76 Z593 76) u80 80),(R u57 Z2940 57),(R Z5577 u117 117),(R (R u76 Z593 76) u80 80)⟩,⟨(R u71 Z1158 71),(R Z3233 u64 64),(R Z5980 u4 4),(R u71 Z1158 71)⟩,⟨Z1605,Z3881,Z6632,Z1605⟩,⟨(R u126 Z2393 126),(R (R (R (R Z5359 u26 26) u36 36) u90 90) u117 117),(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z2581 u52 52),(R (R (R Z5392 u26 26) u90 90) u109 109),(R u65 Z63 65)⟩,⟨(R Z702 u80 80),(R u126 (R u121 Z2996 121) 126),(R (R Z5688 u36 36) u48 48),(R Z702 u80 80)⟩,⟨Z1373,Z3675,Z6108,Z1373⟩,⟨(R Z1815 u107 107),(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),(R Z1815 u107 107),(R Z1815 u107 107)⟩⟩,⟨⟨Z290,(R u120 (R u116 Z2709 116) 120),(R (R (R Z5413 u26 26) u90 90) u117 117),Z290⟩,⟨Z877,(R u121 Z3059 121),(R (R Z5800 u48 48) u107 107),Z877⟩,⟨Z1496,Z3782,Z6260,Z1496⟩,⟨(R u71 Z2022 71),(R (R Z5294 u48 48) u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩⟩,⟨⟨(R u76 Z467 76),Z2825,(R Z5513 u109 109),(R u76 Z467 76)⟩,⟨(R Z1073 u117 117),(R (R u62 (R (R Z3194 u30 30) u46 46) 62) u64 64),(R (R Z5848 u48 48) u117 117),(R Z1073 u117 117)⟩,⟨Z1583,Z3859,Z6448,Z1583⟩,⟨Z2279,(R (R Z5334 u26 26) u90 90),Z2279,Z2279⟩⟩,⟨⟨Z599,(R u57 Z2948 57),(R (R Z5634 u48 48) u117 117),Z599⟩,⟨(R u71 Z1169 71),(R Z3259 u128 128),(R Z5996 u4 4),(R u71 Z1169 71)⟩,⟨(R (R Z1656 u80 80) u128 128),(R (R (R Z4286 u26 26) u48 48) u90 90),Z6672,(R (R Z1656 u80 80) u128 128)⟩,⟨Z2435,(R (R (R Z5374 u26 26) u90 90) u109 109),Z2435,Z2435⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p11729 ok11729)
