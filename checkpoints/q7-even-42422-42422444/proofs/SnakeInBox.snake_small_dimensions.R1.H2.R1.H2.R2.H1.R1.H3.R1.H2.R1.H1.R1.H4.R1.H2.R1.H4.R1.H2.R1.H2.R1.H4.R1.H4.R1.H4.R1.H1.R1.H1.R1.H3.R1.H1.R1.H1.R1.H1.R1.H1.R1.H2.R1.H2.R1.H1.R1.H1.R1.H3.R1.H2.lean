import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s28129 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 119855827992666) (lf 90117) (lf 90117)) (node (lf 11745419427) (lf 136352864600136) (lf 11745419427) (lf 11745419427)) (node (lf 927853687049044106) (lf 738665111048454152) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056429) (lf 855775195645329446) (lf 2056429) (lf 2056429))) (node (node (lf 614411) (lf 9150593952646429409308) (lf 614411) (lf 614411)) (node (lf 7449468967) (lf 138003608412254) (lf 7449468967) (lf 7449468967)) (node (lf 7986733127) (lf 666609717644263436) (lf 7986733127) (lf 7986733127)) (node (lf 3359031) (lf 972881979022901310) (lf 3359031) (lf 3359031))) (node (node (lf 14161207443) (lf 98963160481844) (lf 14161207443) (lf 14161207443)) (node (lf 11437512784544503578662) (lf 138001058578458) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 15504007331) (lf 6272631656766815633428) (lf 15504007331) (lf 15504007331)) (lf 3391851)) (node (node (lf 2080595991) (lf 123152416636982) (lf 2080595991) (lf 2080595991)) (node (lf 1613893) (lf 1130525565012131902) (lf 1613893) (lf 1613893)) (node (lf 13503521126143398363182) (lf 8781650060673777647638) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 98965375074356))) (node (node (node (lf 1204359) (lf 125351439925259) (lf 1204359) (lf 1204359)) (node (lf 96768164659336) (lf 131955086458956) (lf 96768164659336) (lf 96768164659336)) (node (lf 129756131049668) (lf 101164197134344) (lf 129756131049668) (lf 129756131049668)) (node (lf 3211529) (lf 972878685991010346) (lf 3211529) (lf 3211529))) (node (node (lf 112711552966797) (lf 7527082324569524437036) (lf 112711552966797) (lf 112711552966797)) (node (lf 11215908654132681342992) (lf 137997836943368) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 16711885001) (lf 7010456379322219577356) (lf 16711885001) (lf 16711885001)) (node (lf 3473729) (lf 1071967769371164742) (lf 3473729) (lf 3473729))) (node (node (lf 3691241495) (lf 8265060178308352278580) (lf 3691241495) (lf 3691241495)) (node (lf 105015911276715) (lf 137999715713060) (lf 105015911276715) (lf 105015911276715)) (node (lf 61029942616135) (lf 81370840350740) (lf 61029942616135) (lf 61029942616135)) (lf 3506547)) (node (node (lf 12953313437) (lf 8486403096093294919738) (lf 12953313437) (lf 12953313437)) (node (lf 15369609413) (lf 138002266128458) (lf 15369609413) (lf 15369609413)) (node (lf 132507192107185) (lf 882806692369694746) (lf 132507192107185) (lf 132507192107185)) (lf 109960223064118))) (node (node (node (lf 2483134469) (lf 136347495776267) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 125359358771296) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 14966972619) (lf 882780300735184904) (lf 14966972619) (lf 14966972619)) (node (lf 3490073) (lf 104465953243198) (lf 3490073) (lf 3490073))) (node (node (lf 1302667) (lf 8043618180232095678508) (lf 1302667) (lf 1302667)) (node (lf 132504104607889) (lf 1130534357749841932) (lf 132504104607889) (lf 132504104607889)) (node (lf 1126021967331868826) (lf 7453250294686092181516) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3440973) (lf 1071978764487688286) (lf 3440973) (lf 3440973))) (node (node (lf 50031738724379) (lf 8855464075059188760628) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732417495893935505438) (lf 1130534359494672422) (lf 11732417495893935505438) (lf 11732417495893935505438)) (node (lf 135255434215590) (lf 6494019608349008805910) (lf 135255434215590) (lf 135255434215590)) (lf 3506557)) (node (node (lf 11476967587) (lf 131953878499386) (lf 11476967587) (lf 11476967587)) (node (lf 44535120453641) (lf 6493884492663606050824) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056403) (lf 765702101975515172) (lf 2056403) (lf 2056403)) (lf 1026922978950807610))) (node (node (node (lf 188423) (lf 774704904928591900) (lf 188423) (lf 188423)) (node (lf 130304007577741) (lf 136354743648356) (lf 130304007577741) (lf 130304007577741)) (node (lf 1728707) (lf 8781650052977196253192) (lf 1728707) (lf 1728707)) (node (lf 3162411) (lf 972888582535184458) (lf 3162411) (lf 3162411))) (node (node (lf 5436219409) (lf 8855446056262632734764) (lf 5436219409) (lf 5436219409)) (node (lf 1387172460461703204) (lf 1130500273559961622) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 53332690018385) (lf 909804095912099852) (lf 53332690018385) (lf 53332690018385)) (lf 3318163)) (node (node (lf 8043492070650799079562) (lf 102261695397942) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691389105) (lf 1130525564072607792) (lf 106115691389105) (lf 106115691389105)) (node (lf 58830516477995) (lf 7969849206241004863510) (lf 58830516477995) (lf 58830516477995)) (lf 837764098019508268)) (node (node (lf 125905692565667) (lf 119860189937736) (lf 125905692565667) (lf 125905692565667)) (node (lf 118760746287240) (lf 675614715594063880) (lf 118760746287240) (lf 118760746287240)) (node (lf 16712130791) (lf 999889283538534436) (lf 16712130791) (lf 16712130791)) (lf 1026930672914726923)))) (node (node (node (node (lf 286731) (lf 1080983766665396314) (lf 286731) (lf 286731)) (node (lf 11879637157) (lf 8486529206778466173004) (lf 11879637157) (lf 11879637157)) (node (lf 1679437) (lf 6272640657369000624136) (lf 1679437) (lf 1679437)) (node (lf 3195139) (lf 909818391173873702) (lf 3195139) (lf 3195139))) (node (node (lf 1663115) (lf 8855464061865049227292) (lf 1663115) (lf 1663115)) (node (lf 12819243183) (lf 1130488177992351752) (lf 12819243183) (lf 12819243183)) (node (lf 1777753) (lf 6272568601973985820684) (lf 1777753) (lf 1777753)) (node (lf 3359035) (lf 8781650082664010203198) (lf 3359035) (lf 3359035))) (node (node (lf 1220629) (lf 9150422829054728552500) (lf 1220629) (lf 1220629)) (node (lf 136902151184565) (lf 1130514567479771162) (lf 136902151184565) (lf 136902151184565)) (node (lf 13134604255219359170628) (lf 6494019607249497178132) (lf 13134604255219359170628) (lf 13134604255219359170628)) (lf 3539307)) (node (node (lf 6375596055) (lf 15301640246) (lf 6375596055) (lf 6375596055)) (node (lf 11953832472922519257092) (lf 138001863196740) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131957436235950) (lf 828752501724708890) (lf 131957436235950) (lf 131957436235950)) (lf 1008905281637974068))) (node (node (node (lf 1335435) (lf 1117018061242564708) (lf 1335435) (lf 1335435)) (node (lf 1400875) (lf 9150612001129799385178) (lf 1400875) (lf 1400875)) (node (lf 129756131000460) (lf 999900281473581064) (lf 129756131000460) (lf 129756131000460)) (node (lf 3178765) (lf 7453367404769078444074) (lf 3178765) (lf 3178765))) (node (node (lf 7527046286980976582794) (lf 8855247897879028072492) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 11879702701) (lf 1130488178260787212) (lf 11879702701) (lf 11879702701)) (node (lf 52232909905995) (lf 6272631652368769122316) (lf 52232909905995) (lf 52232909905995)) (node (lf 3359043) (lf 999917870841004102) (lf 3359043) (lf 3359043))) (node (node (lf 86871553228934) (lf 112162266251316) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998078618) (lf 1130534359360454692) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 61029808365607) (lf 1071938082557460500) (lf 61029808365607) (lf 61029808365607)) (lf 3408249)) (node (node (lf 15101075613) (lf 112162668904506) (lf 15101075613) (lf 15101075613)) (node (lf 4899528771) (lf 138003608223824) (lf 4899528771) (lf 4899528771)) (node (lf 16175186096) (lf 999900282681540634) (lf 16175186096) (lf 16175186096)) (lf 123154631229494))) (node (node (node (lf 10000343173) (lf 1138794) (lf 10000343173) (lf 10000343173)) (node (lf 26941055131661) (lf 15033253984) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412365) (lf 999873890375745544) (lf 53331750412365) (lf 53331750412365)) (node (lf 3391773) (lf 1071961177267748926) (lf 3391773) (lf 3391773))) (node (node (lf 1433735) (lf 8265042159511796252716) (lf 1433735) (lf 1433735)) (node (lf 3959857203) (lf 1130500273425743892) (lf 3959857203) (lf 3959857203)) (node (lf 6510338139) (lf 7010555458514021908492) (lf 6510338139) (lf 6510338139)) (lf 3211601)) (node (node (lf 85232590831888008332066826) (lf 9150620987438333214772) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 106115691405471) (lf 1130511270018580522) (lf 106115691405471) (lf 106115691405471)) (node (lf 66527500755045) (lf 8191120063133374562326) (lf 66527500755045) (lf 66527500755045)) (lf 774704907143184412)) (node (node (lf 12013854883) (lf 119859653066816) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852101) (lf 630578721601978376) (lf 48933703852101) (lf 48933703852101)) (node (lf 1728691) (lf 8191147092427720228900) (lf 1728691) (lf 1728691)) (lf 12483354682))) (node (node (node (lf 1237127) (lf 8855247889082935050268) (lf 1237127) (lf 1237127)) (node (lf 1062946280693907596) (lf 131956831289446) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14564352197) (lf 6051198665889813790732) (lf 14564352197) (lf 14564352197)) (node (lf 3457325) (lf 118759604682840) (lf 3457325) (lf 3457325))) (node (node (lf 1187977) (lf 9150611975841031946284) (lf 1187977) (lf 1187977)) (node (lf 101716973740197) (lf 1130511268676403222) (lf 101716973740197) (lf 101716973740197)) (node (lf 193520556769360) (lf 1071933684510949388) (lf 193520556769360) (lf 193520556769360)) (lf 3490145)) (node (node (lf 1286173) (lf 900825483422728246) (lf 1286173) (lf 1286173)) (node (lf 106115624272048) (lf 12348989510) (lf 106115624272048) (lf 106115624272048)) (node (lf 1630361895557480490) (lf 882787995705966614) (lf 1630361895557480490) (lf 1630361895557480490)) (lf 1008900883591462956)) (node (node (lf 15369347237) (lf 1026930673317609544) (lf 15369347237) (lf 15369347237)) (node (lf 1663051) (lf 8191029983444245594120) (lf 1663051) (lf 1663051)) (node (lf 1693419988264583272) (lf 1071946878650482724) (lf 1693419988264583272) (lf 1693419988264583272)) (lf 1080973871060746312)))) (node (node (node (node (lf 548899) (lf 1026943869671735392) (lf 548899) (lf 548899)) (node (lf 11879637129) (lf 125358016593996) (lf 11879637129) (lf 11879637129)) (node (lf 44535388872717) (lf 8781397851398063046664) (lf 44535388872717) (lf 44535388872717)) (node (lf 3350935) (lf 1071947978162110502) (lf 3350935) (lf 3350935))) (node (node (lf 80999653353768227677749252) (lf 9150620974244193681436) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040452267) (lf 1130500272620437512) (lf 16040452267) (lf 16040452267)) (node (lf 8120901705) (lf 7453160222693544607756) (lf 8120901705) (lf 8120901705)) (node (lf 3211583) (lf 999906875724578884) (lf 3211583) (lf 3211583))) (node (node (lf 10537312403) (lf 8043681235024925491252) (lf 10537312403) (lf 10537312403)) (node (lf 1531963) (lf 1130525562596212762) (lf 1531963) (lf 1531963)) (node (lf 130307497435301) (lf 7010555462912068419604) (lf 130307497435301) (lf 130307497435301)) (lf 3309935)) (node (node (lf 1564831) (lf 15435874358) (lf 1564831) (lf 1564831)) (node (lf 13758931139) (lf 1130534361507938372) (lf 13758931139) (lf 13758931139)) (node (lf 1974385) (lf 6494019610548032061466) (lf 1974385) (lf 1974385)) (lf 1080962875676033076))) (node (node (node (lf 1597603) (lf 126453166194790) (lf 1597603) (lf 1597603)) (node (lf 90068884532267570048622602) (lf 1080983764853407834) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6376005711) (lf 855758700689211400) (lf 6376005711) (lf 6376005711)) (node (lf 3162383) (lf 101166881488944) (lf 3162383) (lf 3162383))) (node (node (lf 647179) (lf 981879282806997036) (lf 647179) (lf 647179)) (node (lf 132504104607919) (lf 1130500272888872972) (lf 132504104607919) (lf 132504104607919)) (node (lf 1558297154224275530) (lf 6272640659568023879692) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3227975) (lf 972888576092667978) (lf 3227975) (lf 3227975))) (node (node (lf 5972877333) (lf 9150566944242804670516) (lf 5972877333) (lf 5972877333)) (node (lf 1564735) (lf 1130507971215212582) (lf 1564735) (lf 1564735)) (node (lf 61029808136231) (lf 8191048005539336503318) (lf 61029808136231) (lf 61029808136231)) (lf 3539321)) (node (node (lf 123158188507292) (lf 9150611983537613340730) (lf 123158188507292) (lf 123158188507292)) (node (lf 98531217785703672605851654) (lf 138003608305758) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 811059) (lf 909811792493494298) (lf 811059) (lf 811059)) (lf 131950724382774))) (node (node (node (lf 11074117765) (lf 16107233392) (lf 11074117765) (lf 11074117765)) (node (lf 1351106279510458380) (lf 8855473108646722584676) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62128917192777) (lf 8191264170624869285896) (lf 62128917192777) (lf 62128917192777)) (node (lf 3522845) (lf 107764488405060) (lf 3522845) (lf 3522845))) (node (node (lf 1695919) (lf 918828889097732140) (lf 1695919) (lf 1695919)) (node (lf 3691405331) (lf 1130514567077117972) (lf 3691405331) (lf 3691405331)) (node (lf 123710025195727) (lf 101164465569804) (lf 123710025195727) (lf 123710025195727)) (lf 3408215)) (node (node (lf 102815008792731) (lf 12080463924) (lf 102815008792731) (lf 102815008792731)) (node (lf 864796144299262110) (lf 1130525563669954602) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 66527500755017) (lf 101165136658454) (lf 66527500755017) (lf 66527500755017)) (lf 918820095219302428)) (node (node (lf 8338730055520019054755) (lf 1035933474525855808) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 57729259970569) (lf 666607517010395144) (lf 57729259970569) (lf 57729259970569)) (node (lf 958517) (lf 909828290805055524) (lf 958517) (lf 958517)) (lf 1116998270033264704))) (node (node (node (lf 9740205138888510980100) (lf 1080949679992520732) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3288719403) (lf 16643981418) (lf 3288719403) (lf 3288719403)) (node (lf 14497235140) (lf 828743704692031500) (lf 14497235140) (lf 14497235140)) (node (lf 3211569) (lf 882809985267433534) (lf 3211569) (lf 3211569))) (node (node (lf 1812111379) (lf 126455380754476) (lf 1812111379) (lf 1812111379)) (node (lf 101167217918100) (lf 1130525562327777302) (lf 101167217918100) (lf 101167217918100)) (node (lf 6913040483) (lf 7010438369321756573716) (lf 6913040483) (lf 6913040483)) (lf 3424613)) (node (node (lf 1279038238836817932) (lf 1035940071326974006) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 6644359235) (lf 122058139672670) (lf 6644359235) (lf 6644359235)) (node (lf 15906676941) (lf 972859988790263830) (lf 15906676941) (lf 15906676941)) (lf 94565113888779)) (node (node (lf 125905692565637) (lf 8855473093253559795784) (lf 125905692565637) (lf 125905692565637)) (node (lf 58829979623499) (lf 693629114103578632) (lf 58829979623499) (lf 58829979623499)) (node (lf 16712122584) (lf 7453250308979743342630) (lf 16712122584) (lf 16712122584)) (lf 981896878281670732)))) (node (node (node (node (lf 1204357) (lf 1117015861950873696) (lf 1204357) (lf 1204357)) (node (lf 12416491657) (lf 1080976068272013388) (lf 12416491657) (lf 12416491657)) (node (lf 1495239061920055308) (lf 8191120055436793167880) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 3514795) (lf 7453277332776530870314) (lf 3514795) (lf 3514795))) (node (node (lf 81000834017453136196747268) (lf 9150666010240467468316) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 8781505959783715651750) (lf 137997836664840) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120967257) (lf 6125012663782550487052) (lf 8120967257) (lf 8120967257)) (node (lf 3350935) (lf 107759119499332) (lf 3350935) (lf 3350935))) (node (node (lf 12147990677) (lf 900818888634728500) (lf 12147990677) (lf 12147990677)) (node (lf 32439015923739) (lf 1130496975964553252) (lf 32439015923739) (lf 32439015923739)) (node (lf 1062975421309026468) (lf 972878684514615316) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3482023)) (node (node (lf 14966579355) (lf 16107044918) (lf 14966579355) (lf 14966579355)) (node (lf 125907840344261) (lf 16845176902) (lf 125907840344261) (lf 125907840344261)) (node (lf 62129454063665) (lf 765696603746287642) (lf 62129454063665) (lf 62129454063665)) (lf 12080701492))) (node (node (node (lf 1409359877) (lf 15436177510) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 131956025983066) (lf 102816082649251) (lf 102816082649251)) (node (lf 7449731147) (lf 8191210127429340741640) (lf 7449731147) (lf 7449731147)) (node (lf 3293455) (lf 999895880608383024) (lf 3293455) (lf 3293455))) (node (node (lf 1187975) (lf 1080958476085542956) (lf 1187975) (lf 1187975)) (node (lf 132503030833297) (lf 137998105100300) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245066955) (lf 828755799320117260) (lf 122610245066955) (lf 122610245066955)) (node (lf 3195211) (lf 122052770775120) (lf 3195211) (lf 3195211))) (node (node (lf 153937533648904) (lf 9150593965840568942644) (lf 153937533648904) (lf 153937533648904)) (node (lf 35738356211743) (lf 137999850012710) (lf 35738356211743) (lf 35738356211743)) (node (lf 135805726941351) (lf 7231862349700968775702) (lf 135805726941351) (lf 135805726941351)) (lf 3391869)) (node (node (lf 2617548835) (lf 126456320278586) (lf 2617548835) (lf 2617548835)) (node (lf 57729259987013) (lf 5460866824533992112136) (lf 57729259987013) (lf 57729259987013)) (node (lf 2023651) (lf 828755800930730020) (lf 2023651) (lf 2023651)) (lf 1138742))) (node (node (node (lf 13221798021) (lf 16643981323) (lf 13221798021) (lf 13221798021)) (node (lf 97318390292621) (lf 1117018059967381604) (lf 97318390292621) (lf 97318390292621)) (node (lf 101553901350691461298454544) (lf 74773770665992) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3162407) (lf 122058139484230) (lf 3162407) (lf 3162407))) (node (node (lf 3288473613) (lf 9150566939844758159404) (lf 3288473613) (lf 3288473613)) (node (lf 12550824099) (lf 1130488178931875862) (lf 12550824099) (lf 12550824099)) (node (lf 1008928926708908190) (lf 7453367388276404027404) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3391835)) (node (node (lf 120409073885339) (lf 918836583665713206) (lf 120409073885339) (lf 120409073885339)) (node (lf 175926223028272) (lf 1130507971886301232) (lf 175926223028272) (lf 175926223028272)) (node (lf 66528037642313) (lf 999900282413105174) (lf 66528037642313) (lf 66528037642313)) (lf 1080949681804935196)) (node (node (lf 10773348923200854310916) (lf 12885770304) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 57730333745161) (lf 6272568599774962565128) (lf 57730333745161) (lf 57730333745161)) (node (lf 8121147447) (lf 1071957877390688292) (lf 8121147447) (lf 8121147447)) (lf 918844284475113544))) (node (node (node (lf 1138699) (lf 109961632350236) (lf 1138699) (lf 1138699)) (node (lf 3154468903) (lf 16845832309) (lf 3154468903) (lf 3154468903)) (node (lf 6376071239) (lf 7453151215494289850380) (lf 6376071239) (lf 6376071239)) (node (lf 3424565) (lf 972881979022819390) (lf 3424565) (lf 3424565))) (node (node (lf 12013707411) (lf 9150666019036560490540) (lf 12013707411) (lf 12013707411)) (node (lf 34638307680279) (lf 1130494776270176282) (lf 34638307680279) (lf 34638307680279)) (node (lf 15504023779) (lf 6272586620770541846548) (lf 15504023779) (lf 15504023779)) (lf 3359079)) (node (node (lf 86322065875085) (lf 1035947767908483126) (lf 86322065875085) (lf 86322065875085)) (node (lf 15235326147) (lf 1130511271360757822) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 82470352060438) (lf 1957999) (lf 1957999)) (lf 1116987273641295883)) (node (node (lf 56628540203047) (lf 1117002666804592712) (lf 56628540203047) (lf 56628540203047)) (node (lf 99740291233317385855918090) (lf 6272631650169745866760) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16711876792) (lf 101166210678822) (lf 16711876792) (lf 16711876792)) (lf 1117004867103031372))))) (node (node (node (node (node (lf 155653) (lf 119853881704459) (lf 155653) (lf 155653)) (node (lf 15503515811) (lf 119860458373196) (lf 15503515811) (lf 15503515811)) (node (lf 981897982156300426) (lf 8191093033839028895752) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2048236) (lf 8781505954281794551846) (lf 2048236) (lf 2048236))) (node (node (lf 1155211) (lf 123155772080156) (lf 1155211) (lf 1155211)) (node (lf 7449600047) (lf 1130480481410842632) (lf 7449600047) (lf 7449600047)) (node (lf 6375923735) (lf 8781316788803793485836) (lf 6375923735) (lf 6375923735)) (node (lf 3408183) (lf 104460584615998) (lf 3408183) (lf 3408183))) (node (node (lf 12013756563) (lf 1080962874132054068) (lf 12013756563) (lf 12013756563)) (node (lf 11437512784544503578646) (lf 1130507970409906202) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1035953273856082082) (lf 6493992585651732906004) (lf 1035953273856082082) (lf 1035953273856082082)) (lf 3441003)) (node (node (lf 4228112411) (lf 1117015860944044086) (lf 4228112411) (lf 4228112411)) (node (lf 55530236715075) (lf 138001460822078) (lf 55530236715075) (lf 55530236715075)) (node (lf 132507192058063) (lf 1071939182069088278) (lf 132507192058063) (lf 132507192058063)) (lf 837768496066019380))) (node (node (node (lf 1335431) (lf 1080989262411497483) (lf 1335431) (lf 1335431)) (node (lf 101166211170440) (lf 136353133035596) (lf 101166211170440) (lf 101166211170440)) (node (lf 112713499443340) (lf 909828288926007304) (lf 112713499443340) (lf 112713499443340)) (node (lf 3227913) (lf 101166479114282) (lf 3227913) (lf 3227913))) (node (node (lf 6346382602072256233604) (lf 8043591158634331406380) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 11216124826914795126800) (lf 1130534357481406472) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 136904298930377) (lf 693631313126834188) (lf 136904298930377) (lf 136904298930377)) (node (lf 3506497) (lf 118753162035270) (lf 3506497) (lf 3506497))) (node (node (lf 253975) (lf 918833287144243252) (lf 253975) (lf 253975)) (node (lf 105015911276699) (lf 1130514568150859812) (lf 105015911276699) (lf 105015911276699)) (node (lf 61029942616103) (lf 81370840432660) (lf 61029942616103) (lf 61029942616103)) (lf 3539315)) (node (node (lf 15100797085) (lf 9150485882748046737466) (lf 15100797085) (lf 15100797085)) (node (lf 13758931077) (lf 1130534361910591562) (lf 13758931077) (lf 13758931077)) (node (lf 16175186156) (lf 101165405093914) (lf 16175186156) (lf 16175186156)) (lf 112159514787894))) (node (node (node (lf 2483200005) (lf 136348770959466) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 126458870415456) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 16040714443) (lf 909801896486158344) (lf 16040714443) (lf 16040714443)) (node (lf 3195163) (lf 972881985465417790) (lf 3195163) (lf 3195163))) (node (node (lf 1433739) (lf 102266124582956) (lf 1433739) (lf 1433739)) (node (lf 8855301943827497320592) (lf 1130485979774369812) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1126021967331803290) (lf 765688907835981836) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3457357)) (node (node (lf 50031738740763) (lf 9150611980239078457396) (lf 50031738740763) (lf 50031738740763)) (node (lf 11732417495893667069982) (lf 1130500274902138922) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 135255904018598) (lf 828755799991205910) (lf 135255904018598) (lf 135255904018598)) (lf 3539325)) (node (node (lf 12013838499) (lf 136351925076026) (lf 12013838499) (lf 12013838499)) (node (lf 57730333745223) (lf 630578719320277000) (lf 57730333745223) (lf 57730333745223)) (node (lf 2056371) (lf 765702103586127908) (lf 2056371) (lf 2056371)) (lf 102263910383674))) (node (node (node (lf 319495) (lf 8855211860285916020764) (lf 319495) (lf 319495)) (node (lf 130303739076749) (lf 1080990361923174502) (lf 130303739076749) (lf 130303739076749)) (node (lf 1728659) (lf 1071931485487693832) (lf 1728659) (lf 1728659)) (node (lf 3195179) (lf 122058139484240) (lf 3195179) (lf 3195179))) (node (node (lf 9731940489) (lf 9150593961442522431532) (lf 9731940489) (lf 9731940489)) (node (lf 1387172460461703188) (lf 101165137043478) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 1585320401457315920) (lf 909804097522712588) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3375457)) (node (node (lf 8043618172539944263818) (lf 1080966172666970166) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953575609) (lf 138000521297968) (lf 12953575609) (lf 12953575609)) (node (lf 1630363545429098570) (lf 8191210135125922136086) (lf 1630363545429098570) (lf 1630363545429098570)) (lf 900814488306286603)) (node (node (lf 125906229436579) (lf 1008916274808094792) (lf 125906229436579) (lf 125906229436579)) (node (lf 13490487432) (lf 7453160220494521352200) (lf 13490487432) (lf 13490487432)) (node (lf 16645021926) (lf 8191264186018032074788) (lf 16645021926) (lf 16645021926)) (lf 109960223342664)))) (node (node (node (node (lf 548875) (lf 1117012563684425818) (lf 548875) (lf 548875)) (node (lf 12416508069) (lf 1026932872340865100) (lf 12416508069) (lf 12416508069)) (node (lf 44535388921925) (lf 747672309632122888) (lf 44535388921925) (lf 44535388921925)) (node (lf 3227907) (lf 8781559997477323096102) (lf 3227907) (lf 3227907))) (node (node (lf 1155085) (lf 9150611967044938924060) (lf 1155085) (lf 1155085)) (node (lf 16040468655) (lf 1130493675550572552) (lf 16040468655) (lf 16040468655)) (node (lf 6510288969) (lf 6493929530858903093260) (lf 6510288969) (lf 6510288969)) (node (lf 3391803) (lf 1071961172301643838) (lf 3391803) (lf 3391803))) (node (node (lf 29139004465171) (lf 102266661453876) (lf 29139004465171) (lf 29139004465171)) (node (lf 16711622837) (lf 137999044706330) (lf 16711622837) (lf 16711622837)) (node (lf 13134604255219359170596) (lf 828755799856988180) (lf 13134604255219359170596) (lf 13134604255219359170596)) (lf 3162479)) (node (node (lf 6375858207) (lf 126450951569462) (lf 6375858207) (lf 6375858207)) (node (lf 112713432342723) (lf 138001863278660) (lf 112713432342723) (lf 112713432342723)) (node (lf 131957436039342) (lf 6272640667264605274138) (lf 131957436039342) (lf 131957436039342)) (lf 1008905281906409524))) (node (node (node (lf 1597579) (lf 15301927012) (lf 1597579) (lf 1597579)) (node (lf 58827831877675) (lf 125358956118106) (lf 58827831877675) (lf 58827831877675)) (node (lf 1695823) (lf 101164197412872) (lf 1695823) (lf 1695823)) (node (lf 3195149) (lf 1071950177185087530) (lf 3195149) (lf 3195149))) (node (node (lf 7527046286980775231620) (lf 9150395803058917769260) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 132503030849709) (lf 1130493675819008012) (lf 132503030849709) (lf 132503030849709)) (node (lf 52232909905947) (lf 7453223273088327909388) (lf 52232909905947) (lf 52232909905947)) (node (lf 3178821) (lf 118754235842630) (lf 3178821) (lf 3178821))) (node (node (lf 86871553228934) (lf 8265123228703135580212) (lf 86871553228934) (lf 86871553228934)) (node (lf 1126004372998013082) (lf 1130496976098770982) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 56631493189671) (lf 6272586621870053474326) (lf 56631493189671) (lf 56631493189671)) (lf 3424633)) (node (node (lf 15101075601) (lf 8486484160886587736122) (lf 15101075601) (lf 15101075601)) (node (lf 56630151028807) (lf 16845176912) (lf 56630151028807) (lf 56630151028807)) (node (lf 16175169712) (lf 855768596293861402) (lf 16175169712) (lf 16175169712)) (lf 126452897726518))) (node (node (node (lf 11074084997) (lf 1117024657037197323) (lf 11074084997) (lf 11074084997)) (node (lf 24741897609229) (lf 9150666047623862812768) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 74773770584072) (lf 53331750395977) (lf 53331750395977)) (node (lf 3440925) (lf 909834889216999492) (lf 3440925) (lf 3440925))) (node (node (lf 1695879) (lf 9150485875051465343020) (lf 1695879) (lf 1695879)) (node (lf 3557187619) (lf 138001058529300) (lf 3557187619) (lf 3557187619)) (node (lf 6510338127) (lf 7453277316283856453644) (lf 6510338127) (lf 6510338127)) (lf 3244369)) (node (node (lf 85232590957989897477251082) (lf 126455917625396) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 864796144299262110) (lf 138000118366250) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 57731273498697) (lf 828759098526138390) (lf 57731273498697) (lf 57731273498697)) (lf 810733704162213916)) (node (node (lf 15235080355) (lf 123158187999296) (lf 15235080355) (lf 15235080355)) (node (lf 57729796874309) (lf 5534689829625983565832) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126035161941164210) (lf 792723701350400036) (lf 1126035161941164210) (lf 1126035161941164210)) (lf 12483387450))) (node (node (node (lf 1368199) (lf 9150395794262824747036) (lf 1368199) (lf 1368199)) (node (lf 1062944631225090188) (lf 136354877866086) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 14564352149) (lf 6124985642184786214924) (lf 14564352149) (lf 14564352149)) (node (lf 3506477) (lf 1071975470918910040) (lf 3506477) (lf 3506477))) (node (node (lf 11879456905) (lf 125355869110316) (lf 11879456905) (lf 11879456905)) (node (lf 99517816152213) (lf 137998776188950) (lf 99517816152213) (lf 99517816152213)) (node (lf 15101321433) (lf 5682272796012252938260) (lf 15101321433) (lf 15101321433)) (lf 3514795)) (node (node (lf 15944730714125) (lf 12885426230) (lf 15944730714125) (lf 15944730714125)) (node (lf 1597507) (lf 16845832262) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 8191237156723686408214) (lf 16175177957) (lf 16175177957)) (lf 1008900883859898412)) (node (node (lf 12148056197) (lf 8855464086054305038408) (lf 12148056197) (lf 12148056197)) (node (lf 50033081294923) (lf 675614717875765256) (lf 50033081294923) (lf 50033081294923)) (node (lf 1693419988264583256) (lf 6494019617145101828134) (lf 1693419988264583256) (lf 1693419988264583256)) (lf 1117002667811340360)))) (node (node (node (node (lf 77978150488493595035746308) (lf 123152416636939) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 12416508041) (lf 8855473095452583051340) (lf 12416508041) (lf 12416508041)) (node (lf 1495239061920104516) (lf 6494019600652427411464) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 3416479) (lf 828759099868315690) (lf 3416479) (lf 3416479))) (node (node (lf 81000833945388945089052676) (lf 126454307012636) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12819226791) (lf 138001058430984) (lf 12819226791) (lf 12819226791)) (node (lf 729161) (lf 675616915288408076) (lf 729161) (lf 729161)) (node (lf 3244351) (lf 107759119417412) (lf 3244351) (lf 3244351))) (node (node (lf 12147925139) (lf 8265042163909842763828) (lf 12147925139) (lf 12147925139)) (node (lf 34638576115755) (lf 137999044902938) (lf 34638576115755) (lf 34638576115755)) (node (lf 129757741859012) (lf 855785094202769428) (lf 129757741859012) (lf 129757741859012)) (lf 3375473)) (node (node (lf 1826975) (lf 136347495776310) (lf 1826975) (lf 1826975)) (node (lf 125907840311491) (lf 138002265882694) (lf 125907840311491) (lf 125907840311491)) (node (lf 62129856913489) (lf 828755800259641370) (lf 62129856913489) (lf 62129856913489)) (lf 1080962875944468532))) (node (node (node (lf 7158066364012550996100) (lf 1117019160754192486) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90068884532267569981440010) (lf 1117012562409242714) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 7449747535) (lf 7453340364479616499720) (lf 7449747535) (lf 7449747535)) (node (lf 3211535) (lf 101166881767472) (lf 3211535) (lf 3211535))) (node (node (lf 647215) (lf 1008900880973873196) (lf 647215) (lf 647215)) (node (lf 12953460909) (lf 138001058463756) (lf 12953460909) (lf 12953460909)) (node (lf 1558297154224275482) (lf 7010510422517748121612) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3293511) (lf 1071967769371410506) (lf 3293511) (lf 3293511))) (node (node (lf 5972877321) (lf 119858847760436) (lf 5972877321) (lf 5972877321)) (node (lf 35738356244535) (lf 1130511269750145062) (lf 35738356244535) (lf 35738356244535)) (node (lf 108203214782563847118798918) (lf 6272631657866327261206) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3187075)) (node (node (lf 123158188507280) (lf 125356808634426) (lf 123158188507280) (lf 123158188507280)) (node (lf 1646665) (lf 1130534363252768862) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 6272640672762163413028) (lf 679987) (lf 679987)) (lf 136348770959414))) (node (node (node (lf 13221601413) (lf 16107266160) (lf 13221601413) (lf 13221601413)) (node (lf 1351104630041640972) (lf 9150621013826612281444) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 101553310987325458780586000) (lf 909801898499457032) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 3178789) (lf 1071964475802632260) (lf 3178789) (lf 3178789))) (node (node (lf 7600842271574581133446) (lf 9150503889449974857772) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12550840499) (lf 137998642053140) (lf 12550840499) (lf 12550840499)) (node (lf 123160269373646) (lf 909828289194442764) (lf 123160269373646) (lf 123160269373646)) (lf 3424599)) (node (node (lf 120407194837147) (lf 9150666023434607001652) (lf 120407194837147) (lf 120407194837147)) (node (lf 105565935485086) (lf 138000118644778) (lf 105565935485086) (lf 105565935485086)) (node (lf 66528037642341) (lf 909828289865531414) (lf 66528037642341) (lf 66528037642341)) (lf 981870490002604060)) (node (node (lf 1351717) (lf 126456722931776) (lf 1351717) (lf 1351717)) (node (lf 57730333810761) (lf 8191020976244990836744) (lf 57730333810761) (lf 57730333810761)) (node (lf 2023543) (lf 972878685588357156) (lf 2023543) (lf 2023543)) (lf 12886007872))) (node (node (node (lf 13490004101) (lf 1116978477548355612) (lf 13490004101) (lf 13490004101)) (node (lf 3288719399) (lf 136355548954736) (lf 3288719399) (lf 3288719399)) (node (lf 14497235092) (lf 7010429357724455305228) (lf 14497235092) (lf 14497235092)) (node (lf 3309873) (lf 882809985938522174) (lf 3309873) (lf 3309873))) (node (node (lf 1812127763) (lf 1080958476085968940) (lf 1812127763) (lf 1812127763)) (node (lf 99517749035156) (lf 137998776467478) (lf 99517749035156) (lf 99517749035156)) (node (lf 7181475939) (lf 7453160227091591118868) (lf 7181475939) (lf 7181475939)) (lf 3457381)) (node (node (lf 156132597465100) (lf 1117004865827602486) (lf 156132597465100) (lf 156132597465100)) (node (lf 97322144410151951708749891) (lf 138003608961118) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 15906676909) (lf 82470351978518) (lf 15906676909) (lf 15906676909)) (lf 94567328989228)) (node (node (lf 125906229436549) (lf 9150620998433449492552) (lf 125906229436549) (lf 125906229436549)) (node (lf 58829979639883) (lf 693629114774667272) (lf 58829979639883) (lf 58829979639883)) (node (lf 16712122552) (lf 8781415882289246978086) (lf 16712122552) (lf 16712122552)) (lf 1008918476045942860)))) (node (node (node (node (lf 1335429) (lf 1117015862219309152) (lf 1335429) (lf 1335429)) (node (lf 12416589961) (lf 1117004865827848268) (lf 12416589961) (lf 12416589961)) (node (lf 130305886871749) (lf 792708305905909768) (lf 130305886871749) (lf 130305886871749)) (node (lf 3547567) (lf 792726999885283370) (lf 3547567) (lf 3547567))) (node (node (lf 95118293049477) (lf 131951865233436) (lf 95118293049477) (lf 95118293049477)) (node (lf 1450033) (lf 1130514566271811592) (lf 1450033) (lf 1450033)) (node (lf 8120901705) (lf 6272586616372495335436) (lf 8120901705) (lf 8120901705)) (node (lf 3375425) (lf 972885278631592004) (lf 3375425) (lf 3375425))) (node (node (lf 12147925125) (lf 8855337974269622157364) (lf 12147925125) (lf 12147925125)) (node (lf 1414164371814629418) (lf 1130500274499485732) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 129757741613220) (lf 101165002719252) (lf 129757741613220) (lf 129757741613220)) (lf 3359091)) (node (node (lf 12819095703) (lf 16643981366) (lf 12819095703) (lf 12819095703)) (node (lf 15369576645) (lf 138004682096710) (lf 15369576645) (lf 15369576645)) (node (lf 1657386792662138960) (lf 7453250302382673575962) (lf 1657386792662138960) (lf 1657386792662138960)) (lf 12080021515))) (node (node (node (lf 2483101701) (lf 131948912394251) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 136354072559706) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989319) (lf 855758702970912776) (lf 6375989319) (lf 6375989319)) (node (lf 3326223) (lf 999895881279586352) (lf 3326223) (lf 3326223))) (node (node (lf 1302673) (lf 1116987273641377836) (lf 1302673) (lf 1302673)) (node (lf 12953460881) (lf 1130514566540247052) (lf 12953460881) (lf 12953460881)) (node (lf 122610245001371) (lf 7010528436916257636364) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244363) (lf 130849266532432) (lf 3244363) (lf 3244363))) (node (node (lf 153937533632520) (lf 123157382692916) (lf 153937533632520) (lf 153937533632520)) (node (lf 34638576148527) (lf 1130522264866586662) (lf 34638576148527) (lf 34638576148527)) (node (lf 135255904018658) (lf 738672807629848598) (lf 135255904018658) (lf 135255904018658)) (lf 3416479)) (node (node (lf 2885984291) (lf 1080966172667363386) (lf 2885984291) (lf 2885984291)) (node (lf 40136939708425) (lf 5534653800828964536328) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023635) (lf 7010528450110397169700) (lf 2023635) (lf 2023635)) (lf 900822189115768890))) (node (node (node (lf 7231862348606289805445) (lf 16644137080) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 95119232770189) (lf 15301689444) (lf 95119232770189) (lf 95119232770189)) (node (lf 1728595) (lf 8191327221019652587528) (lf 1728595) (lf 1728595)) (node (lf 3211559) (lf 12348883014) (lf 3211559) (lf 3211559))) (node (node (lf 5435957261) (lf 119858310889516) (lf 5435957261) (lf 5435957261)) (node (lf 12550824083) (lf 1130493676490096662) (lf 12550824083) (lf 12550824083)) (node (lf 123160269275294) (lf 909804095509413900) (lf 123160269275294) (lf 123160269275294)) (lf 3440987)) (node (node (lf 120409073901723) (lf 981886979388424246) (lf 120409073901723) (lf 120409073901723)) (node (lf 175926223028272) (lf 138000521019440) (lf 175926223028272) (lf 175926223028272)) (node (lf 13282196226605860044872) (lf 101165136936982) (lf 13282196226605860044872) (lf 13282196226605860044872)) (lf 1116978478823964700)) (node (node (lf 11611185315) (lf 136352327729216) (lf 11611185315) (lf 11611185315)) (node (lf 99135754527527676485877828) (lf 828744803935240200) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 974951) (lf 882795691616272420) (lf 974951) (lf 974951)) (lf 981894678989979720))) (node (node (node (lf 106507) (lf 918820093004709916) (lf 106507) (lf 106507)) (node (lf 4228243499) (lf 138001460928574) (lf 4228243499) (lf 4228243499)) (node (lf 6376071191) (lf 666609716033650700) (lf 6376071191) (lf 6376071191)) (node (lf 3473717) (lf 999903577189695550) (lf 3473717) (lf 3473717))) (node (node (lf 14161191059) (lf 136350985551916) (lf 14161191059) (lf 14161191059)) (node (lf 34638307581975) (lf 765696606900404250) (lf 34638307581975) (lf 34638307581975)) (node (lf 15369789635) (lf 6493947549655459119124) (lf 15369789635) (lf 15369789635)) (lf 3424615)) (node (node (lf 10537312397) (lf 1080983764853276726) (lf 10537312397) (lf 10537312397)) (node (lf 14161633475) (lf 138001460543550) (lf 14161633475) (lf 14161633475)) (node (lf 62129856929895) (lf 8191327228716233981974) (lf 62129856929895) (lf 62129856929895)) (lf 1116987274916986924)) (node (node (lf 10846928735012479320070) (lf 13422641224) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291233317385788735498) (lf 6493992579054663139336) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2056411) (lf 855775193363628070) (lf 2056411) (lf 2056411)) (lf 13690830859))))) (node (node (node (node (node (lf 286725) (lf 119856096428122) (lf 286725) (lf 286725)) (node (lf 15503581351) (lf 1008918473831350348) (lf 15503581351) (lf 15503581351)) (node (lf 981896882577490058) (lf 738665112659066888) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 3162371) (lf 909818389160575014) (lf 3162371) (lf 3162371))) (node (node (lf 1269899) (lf 8486529180390187106332) (lf 1269899) (lf 1269899)) (node (lf 11879702699) (lf 1130484879457419272) (lf 11879702699) (lf 11879702699)) (node (lf 12618104422856315781142) (lf 5682272791614206427148) (lf 12618104422856315781142) (lf 12618104422856315781142)) (node (lf 3424567) (lf 8191327250706466537534) (lf 3424567) (lf 3424567))) (node (node (lf 14161240211) (lf 1116991671687888948) (lf 14161240211) (lf 14161240211)) (node (lf 11437512780695877238806) (lf 1130511268944838682) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1876069) (lf 828752501322055700) (lf 1876069) (lf 1876069)) (lf 3457387)) (node (node (lf 6375596059) (lf 15033172022) (lf 6375596059) (lf 6375596059)) (node (lf 55530505150531) (lf 1071961172771455038) (lf 55530505150531) (lf 55530505150531)) (node (lf 132507192058031) (lf 6272631660065350516762) (lf 132507192058031) (lf 132507192058031)) (lf 900818890580885556))) (node (node (node (lf 1597575) (lf 1080989264223535204) (lf 1597575) (lf 1597575)) (node (lf 101166882275464) (lf 9150593986731289870426) (lf 101166882275464) (lf 101166882275464)) (node (lf 129756131049612) (lf 101164197216264) (lf 129756131049612) (lf 129756131049612)) (node (lf 3293449) (lf 855777392386883626) (lf 3293449) (lf 3293449))) (node (node (lf 7526974222789667537028) (lf 8412526040109193527340) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 91882494649641645491191824) (lf 1130484879725854732) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 136354476007624) (lf 7453178237092054122508) (lf 136354476007624) (lf 136354476007624)) (node (lf 3522881) (lf 122052099571782) (lf 3522881) (lf 3522881))) (node (node (lf 450583) (lf 8855355988668131672116) (lf 450583) (lf 450583)) (node (lf 105015911211163) (lf 137999715794980) (lf 105015911211163) (lf 105015911211163)) (node (lf 57731273252903) (lf 999880488116797460) (lf 57731273252903) (lf 57731273252903)) (lf 3252619)) (node (node (lf 12953297041) (lf 109963645616186) (lf 12953297041) (lf 12953297041)) (node (lf 15369543813) (lf 138003205521488) (lf 15369543813) (lf 15369543813)) (node (lf 132507124990128) (lf 101165405175834) (lf 132507124990128) (lf 132507124990128)) (lf 119855827861558))) (node (node (node (lf 4630814725) (lf 1106026) (lf 4630814725) (lf 4630814725)) (node (lf 1417261) (lf 1080987063388291168) (lf 1417261) (lf 1417261)) (node (lf 16040845519) (lf 74772159971336) (lf 16040845519) (lf 16040845519)) (node (lf 3244315) (lf 999903583229689918) (lf 3244315) (lf 3244315))) (node (node (lf 1695883) (lf 864785693569187884) (lf 1695883) (lf 1695883)) (node (lf 1466419) (lf 1130494775867523092) (lf 1466419) (lf 1466419)) (node (lf 1126020317460381850) (lf 765688909446594572) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490125)) (node (node (lf 50031738707987) (lf 125356405981236) (lf 50031738707987) (lf 50031738707987)) (node (lf 11732412989545260630046) (lf 138001058709546) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1108016365720846502) (lf 7453250300183650320406) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3383707)) (node (node (lf 15235063971) (lf 109964048269376) (lf 15235063971) (lf 15235063971)) (node (lf 48933166964745) (lf 7453115184498247565320) (lf 48933166964745) (lf 48933166964745)) (node (lf 1859795) (lf 7010555471708161441828) (lf 1859795) (lf 1859795)) (lf 1080966174479351866))) (node (node (node (lf 581639) (lf 9150359765465805717532) (lf 581639) (lf 581639)) (node (lf 792728653582860428) (lf 1117019159479009382) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14698569923) (lf 5534689831825006821388) (lf 14698569923) (lf 14698569923)) (node (lf 3375405) (lf 12348883024) (lf 3375405) (lf 3375405))) (node (node (lf 1187981) (lf 123156845821996) (lf 1187981) (lf 1187981)) (node (lf 11363716796102272647188) (lf 138001058545686) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 193520556818520) (lf 8781559983183671934988) (lf 193520556818520) (lf 193520556818520)) (lf 3408225)) (node (node (lf 8043618171440365453450) (lf 1116994970222805046) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12953575601) (lf 1130534360165761072) (lf 12953575601) (lf 12953575601)) (node (lf 1630363545429098538) (lf 8781505945485701529622) (lf 1630363545429098538) (lf 1630363545429098538)) (lf 981879282806915083)) (node (node (lf 12148121765) (lf 123158724870216) (lf 12148121765) (lf 12148121765)) (node (lf 118760746287240) (lf 675614716265152520) (lf 118760746287240) (lf 118760746287240)) (node (lf 2039929) (lf 999889283538616356) (lf 2039929) (lf 2039929)) (lf 109958276907019)))) (node (node (node (node (lf 286739) (lf 14630838362) (lf 286739) (lf 286739)) (node (lf 11208532105) (lf 8855464088253328293964) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921869) (lf 7453232278088559411208) (lf 44535388921869) (lf 44535388921869)) (node (lf 3252619) (lf 999890383721447462) (lf 3252619) (lf 3252619))) (node (node (lf 42333143965709) (lf 125354795368476) (lf 42333143965709) (lf 42333143965709)) (node (lf 11745452199) (lf 1130494775062216712) (lf 11745452199) (lf 11745452199)) (node (lf 8120967257) (lf 828744804203675660) (lf 8120967257) (lf 8120967257)) (node (lf 3440955) (lf 107757508804676) (lf 3440955) (lf 3440955))) (node (node (lf 3557007381) (lf 105565196386356) (lf 3557007381) (lf 3557007381)) (node (lf 16711688377) (lf 1130522264061280282) (lf 16711688377) (lf 16711688377)) (node (lf 13134604253569890156580) (lf 7010528441314304147476) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3244399)) (node (node (lf 1302683) (lf 1080990361923141686) (lf 1302683) (lf 1302683)) (node (lf 13490495683) (lf 1130522266879852612) (lf 13490495683) (lf 13490495683)) (node (lf 1080995317645164718) (lf 828753601236353050) (lf 1080995317645164718) (lf 1080995317645164718)) (lf 1026919680415924276))) (node (node (node (lf 1335443) (lf 15301640203) (lf 1335443) (lf 1335443)) (node (lf 90067113590792198824411146) (lf 8855473103149164445786) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 5436465227) (lf 1071957875511640072) (lf 5436465227) (lf 5436465227)) (node (lf 3244301) (lf 909820588586516522) (lf 3244301) (lf 3244301))) (node (node (lf 139275) (lf 98967589650476) (lf 139275) (lf 139275)) (node (lf 12953460911) (lf 1130494775330652172) (lf 12953460911) (lf 12953460911)) (node (lf 52232909840411) (lf 738667310071709708) (lf 52232909840411) (lf 52232909840411)) (node (lf 3162439) (lf 122052770775110) (lf 3162439) (lf 3162439))) (node (node (lf 10604437638) (lf 981883681927544884) (lf 10604437638) (lf 10604437638)) (node (lf 1126002723126591642) (lf 1130500274633703462) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 65428391780423) (lf 828747003898052630) (lf 65428391780423) (lf 65428391780423)) (lf 3449251)) (node (node (lf 105563720745104) (lf 119859250413626) (lf 105563720745104) (lf 105563720745104)) (node (lf 6912811079) (lf 138004682096720) (lf 6912811079) (lf 6912811079)) (node (lf 974899) (lf 8191210137324945391642) (lf 974899) (lf 974899)) (lf 126453166161974))) (node (node (node (lf 13221568645) (lf 1117024658312331376) (lf 13221568645) (lf 13221568645)) (node (lf 26941055082509) (lf 131956428636256) (lf 26941055082509) (lf 26941055082509)) (node (lf 62127843418185) (lf 1071931485487415304) (lf 62127843418185) (lf 62127843418185)) (node (lf 3473693) (lf 107764488208452) (lf 3473693) (lf 3473693))) (node (node (lf 1433759) (lf 109962706092076) (lf 1433759) (lf 1433759)) (node (lf 3557187603) (lf 1130507970007253012) (lf 3557187603) (lf 3557187603)) (node (lf 6510338079) (lf 792710507210866700) (lf 6510338079) (lf 6510338079)) (lf 3342673)) (node (node (lf 85232590957989897410068490) (lf 1080962874132480052) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935583406) (lf 1130514568553513002) (lf 105565935583406) (lf 105565935583406)) (node (lf 66528037642343) (lf 855785094336987158) (lf 66528037642343) (lf 66528037642343)) (lf 85771235541020)) (node (node (lf 12013887651) (lf 1026926275271098432) (lf 12013887651) (lf 12013887651)) (node (lf 44535120437257) (lf 828743704423596040) (lf 44535120437257) (lf 44535120437257)) (node (lf 991349) (lf 8781442902787499622436) (lf 991349) (lf 991349)) (lf 1035933476740448320))) (node (node (node (lf 1122313) (lf 98966515908636) (lf 1122313) (lf 1122313)) (node (lf 1062946280693858444) (lf 1117024657037197418) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14161584277) (lf 6272559594774731063308) (lf 14161584277) (lf 14161584277)) (node (lf 3522861) (lf 1071978769453793374) (lf 3522861) (lf 3522861))) (node (node (lf 1450129) (lf 8855473077860397006892) (lf 1450129) (lf 1450129)) (node (lf 101716973625493) (lf 1130514567211335702) (lf 101716973625493) (lf 101716973625493)) (node (lf 15101313240) (lf 6272568606372032331796) (lf 15101313240) (lf 15101313240)) (lf 3375461)) (node (node (lf 156132597514260) (lf 109958276907062) (lf 156132597514260) (lf 156132597514260)) (node (lf 4765294659) (lf 138002266783818) (lf 4765294659) (lf 4765294659)) (node (lf 16175177933) (lf 882787997316579350) (lf 16175177933) (lf 16175177933)) (lf 1026915279751708683)) (node (node (lf 15369412773) (lf 9150611991234194735176) (lf 15369412773) (lf 15369412773)) (node (lf 58829174317131) (lf 6272586614173472079880) (lf 58829174317131) (lf 58829174317131)) (node (lf 1693419988130267224) (lf 7010528451209908797478) (lf 1693419988130267224) (lf 1693419988130267224)) (lf 1117002668079775816)))) (node (node (node (node (lf 1106053) (lf 123154631311456) (lf 1106053) (lf 1106053)) (node (lf 12416589989) (lf 9150621000632472748108) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104460) (lf 765686708141637640) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 3449251) (lf 7010555475006696325162) (lf 3449251) (lf 3449251))) (node (node (lf 81000834017446539126980612) (lf 1080949679992946716) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040452263) (lf 1130507969201946632) (lf 16040452263) (lf 16040452263)) (node (lf 991321) (lf 8191029985643268849676) (lf 991321) (lf 991321)) (node (lf 3277119) (lf 972885277557784644) (lf 3277119) (lf 3277119))) (node (node (lf 99516339626117) (lf 8412616116499787612212) (lf 99516339626117) (lf 99516339626117)) (node (lf 34638576115739) (lf 1130534358689366042) (lf 34638576115739) (lf 34638576115739)) (node (lf 129757741858980) (lf 101165002440724) (lf 129757741858980) (lf 129757741858980)) (lf 3408241)) (node (node (lf 10671579287) (lf 868406) (lf 10671579287) (lf 10671579287)) (node (lf 15369543875) (lf 16844980294) (lf 15369543875) (lf 15369543875)) (node (lf 62129856913457) (lf 7010528444612839030810) (lf 62129856913457) (lf 62129856913457)) (lf 1116991672695062580))) (node (node (node (lf 1089541) (lf 15436144742) (lf 1089541) (lf 1089541)) (node (lf 102816082665643) (lf 14630600794) (lf 102816082665643) (lf 102816082665643)) (node (lf 5302214727) (lf 855758701360300040) (lf 5302214727) (lf 5302214727)) (node (lf 3244303) (lf 855780690921766960) (lf 3244303) (lf 3244303))) (node (node (lf 81605370723245044590002182) (lf 1026915279751790636) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 1130507969470382092) (lf 16174686381) (lf 16174686381)) (node (lf 1558297154224209946) (lf 7453232280287582666764) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3342663) (lf 999917870841004112) (lf 3342663) (lf 3342663))) (node (node (lf 5972860937) (lf 1008905279691817012) (lf 5972860937) (lf 5972860937)) (node (lf 35738356244527) (lf 137999849930790) (lf 35738356244527) (lf 35738356244527)) (node (lf 108203214782563847118798886) (lf 6493992586751244533782) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3219847)) (node (node (lf 123158188490896) (lf 1035930175990972474) (lf 123158188490896) (lf 123158188490896)) (node (lf 44535120453701) (lf 130849736343656) (lf 44535120453701) (lf 44535120453701)) (node (lf 13651122103079349665842) (lf 7010510435711887654948) (lf 13651122103079349665842) (lf 13651122103079349665842)) (lf 1105974))) (node (node (node (lf 11074183301) (lf 16643981319) (lf 11074183301) (lf 11074183301)) (node (lf 1351106279510409228) (lf 126459138850916) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 101553901283135817486237712) (lf 972852292208951304) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3195173) (lf 111063023042630) (lf 3195173) (lf 3195173))) (node (node (lf 1187857) (lf 112161729380396) (lf 1187857) (lf 1187857)) (node (lf 12148170915) (lf 1130525562193559572) (lf 12148170915) (lf 12148170915)) (node (lf 1008928926708908190) (lf 101164465651724) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3490135)) (node (node (lf 102814874558611) (lf 131953475846196) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015844126878) (lf 1130534359763107882) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454227529) (lf 101165136740374) (lf 62129454227529) (lf 62129454227529)) (lf 1026906486276390940)) (node (node (lf 55528894341157) (lf 1080969471202246720) (lf 55528894341157) (lf 55528894341157)) (node (lf 48933703852041) (lf 666607518621007880) (lf 48933703852041) (lf 48933703852041)) (node (lf 8121147495) (lf 999900283352629284) (lf 8121147495) (lf 8121147495)) (lf 12886040640))) (node (node (node (lf 13490069641) (lf 10469425180) (lf 13490069641) (lf 13490069641)) (node (lf 4228259887) (lf 137999045009434) (lf 4228259887) (lf 4228259887)) (node (lf 14094467220) (lf 7231790286609372577804) (lf 14094467220) (lf 14094467220)) (node (lf 3375413) (lf 8191237178713918963774) (lf 3375413) (lf 3375413))) (node (node (lf 10134659219) (lf 1116987273641803820) (lf 10134659219) (lf 10134659219)) (node (lf 101167217803412) (lf 1130534358420930582) (lf 101167217803412) (lf 101167217803412)) (node (lf 6778806339) (lf 675621314945531924) (lf 6778806339) (lf 6778806339)) (lf 3506533)) (node (node (lf 10537361557) (lf 13690830902) (lf 10537361557) (lf 10537361557)) (node (lf 13624713411) (lf 16845832296) (lf 13624713411) (lf 13624713411)) (node (lf 15906480301) (lf 909809593470238742) (lf 15906480301) (lf 15906480301)) (lf 1080958476085461003)) (node (node (lf 8412526040113556504708) (lf 126457259802696) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829979607107) (lf 8191047997842755108872) (lf 58829979607107) (lf 58829979607107)) (node (lf 136905708208312) (lf 855785095410728998) (lf 136905708208312) (lf 136905708208312)) (lf 112157300195339)))) (node (node (node (node (lf 1597573) (lf 15033491552) (lf 1597573) (lf 1597573)) (node (lf 828759099600830600) (lf 13691076684) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 112713566560397) (lf 792708308187611144) (lf 112713566560397) (lf 112713566560397)) (node (lf 3383707) (lf 101166478835754) (lf 3383707) (lf 3383707))) (node (node (lf 112710479093893) (lf 136349911810076) (lf 112710479093893) (lf 112710479093893)) (node (lf 62126769446957) (lf 137997836746760) (lf 62126769446957) (lf 62126769446957)) (node (lf 15101272265) (lf 6493947545257412608012) (lf 15101272265) (lf 15101272265)) (node (lf 3408193) (lf 1071964470836527172) (lf 3408193) (lf 3408193))) (node (node (lf 810733704834072708) (lf 9150485879449511854132) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 1414164371814629402) (lf 138001058660388) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 1892455) (lf 81369229738004) (lf 1892455) (lf 1892455)) (lf 3391859)) (node (node (lf 14966579351) (lf 7379562422871689527354) (lf 14966579351) (lf 14966579351)) (node (lf 13490495621) (lf 138002265931850) (lf 13490495621) (lf 13490495621)) (node (lf 1657386792662138928) (lf 765696604417376282) (lf 1657386792662138928) (lf 1657386792662138928)) (lf 12080734260))) (node (node (node (lf 4630585349) (lf 131950724382826) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 1026943867457142880) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 7449731143) (lf 882780298453483528) (lf 7449731143) (lf 7449731143)) (node (lf 3408153) (lf 1071953475720249392) (lf 3408153) (lf 3408153))) (node (node (lf 1433745) (lf 11543167020) (lf 1433745) (lf 1433745)) (node (lf 16174817457) (lf 137998105182220) (lf 16174817457) (lf 16174817457)) (node (lf 120410684874907) (lf 7231889365801174908940) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260747) (lf 999917871512141912) (lf 3260747) (lf 3260747))) (node (node (lf 1269787) (lf 8486529193584326639668) (lf 1269787) (lf 1269787)) (node (lf 34638576148511) (lf 1130525563401519142) (lf 34638576148511) (lf 34638576148511)) (node (lf 1108016365720846502) (lf 8191093041535610290198) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3441021)) (node (node (lf 2886000675) (lf 12483117114) (lf 2886000675) (lf 2886000675)) (node (lf 48933703852103) (lf 6051162634893771505672) (lf 48933703852103) (lf 48933703852103)) (node (lf 2023603) (lf 765702101304426532) (lf 2023603) (lf 2023603)) (lf 981886982677020730))) (node (node (node (lf 1105927) (lf 7527046286976412385308) (lf 1105927) (lf 1105927)) (node (lf 130303739125925) (lf 9150666049822886068324) (lf 130303739125925) (lf 130303739125925)) (node (lf 745555) (lf 972852293282758664) (lf 745555) (lf 745555)) (node (lf 3227943) (lf 130854232637510) (lf 3227943) (lf 3227943))) (node (node (lf 3288473609) (lf 8412724198492798189612) (lf 3288473609) (lf 3288473609)) (node (lf 837768498751226002) (lf 1130494776001740822) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 122610177917086) (lf 76971183226892) (lf 122610177917086) (lf 122610177917086)) (lf 3490139)) (node (node (lf 120409073868947) (lf 1008908577555300406) (lf 120409073868947) (lf 120409073868947)) (node (lf 21475369022) (lf 1130514568956166192) (lf 21475369022) (lf 21475369022)) (node (lf 61030076801067) (lf 1071957876451164182) (lf 61030076801067) (lf 61030076801067)) (lf 810742500255236140)) (node (node (lf 12148056227) (lf 9150503904843137646664) (lf 12148056227) (lf 12148056227)) (node (lf 119310502109321) (lf 7010438362724686807048) (lf 119310502109321) (lf 119310502109321)) (node (lf 7986798647) (lf 8191237164420267802660) (lf 7986798647) (lf 7986798647)) (lf 981894679258415176))) (node (node (node (lf 221195) (lf 119857237147676) (lf 221195) (lf 221195)) (node (lf 7449468971) (lf 16845283398) (lf 7449468971) (lf 7449468971)) (node (lf 5973270551) (lf 7969660049559096819724) (lf 5973270551) (lf 5973270551)) (node (lf 3506485) (lf 104460584534078) (lf 3506485) (lf 3506485))) (node (node (lf 10403111059) (lf 918833285130797108) (lf 10403111059) (lf 10403111059)) (node (lf 65425170161703) (lf 1130496975293464602) (lf 65425170161703) (lf 65425170161703)) (node (lf 15369789603) (lf 828747003763834900) (lf 15369789603) (lf 15369789603)) (lf 3309929)) (node (node (lf 86321998758028) (lf 1117012562409111606) (lf 86321998758028) (lf 86321998758028)) (node (lf 15235375299) (lf 1130514569895690302) (lf 15235375299) (lf 15235375299)) (node (lf 61030076833839) (lf 972859989864153110) (lf 61030076833839) (lf 61030076833839)) (lf 11543085067)) (node (node (lf 10847144907794593103878) (lf 9150666034429723279432) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 120410416455883) (lf 828752500516749320) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056379) (lf 7453340380972290916390) (lf 2056379) (lf 2056379)) (lf 1008926172627337306))))) (node (node (node (node (node (lf 548869) (lf 1080983764853276683) (lf 548869) (lf 548869)) (node (lf 1035923583015338118) (lf 123158993305676) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 981897982089117834) (lf 8781388844198808289288) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 3187075) (lf 999890383050162214) (lf 3187075) (lf 3187075))) (node (node (lf 1400971) (lf 1026906484061798428) (lf 1400971) (lf 1400971)) (node (lf 11879702695) (lf 1130485978969063432) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419557378146326) (lf 6051207673089068548108) (lf 12618104419557378146326) (lf 12618104419557378146326)) (node (lf 3522871) (lf 999903577860980798) (lf 3522871) (lf 3522871))) (node (node (lf 7748434236364146507923) (lf 12080037940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953526453) (lf 137999044624410) (lf 12953526453) (lf 12953526453)) (node (lf 57731139018789) (lf 6272640663966070390804) (lf 57731139018789) (lf 57731139018789)) (lf 3506539)) (node (node (lf 4228112407) (lf 1117018059967332406) (lf 4228112407) (lf 4228112407)) (node (lf 55530505183301) (lf 1130534361105285182) (lf 55530505183301) (lf 55530505183301)) (node (lf 131957436235982) (lf 6493992588950267789338) (lf 131957436235982) (lf 131957436235982)) (lf 981883684142137396))) (node (node (node (lf 1204363) (lf 1117018060974129252) (lf 1204363) (lf 1204363)) (node (lf 101166882259080) (lf 123159932829786) (lf 101166882259080) (lf 101166882259080)) (node (lf 1062962225558880396) (lf 972878683709308936) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 3326217) (lf 7453340383171314171946) (lf 3326217) (lf 3326217))) (node (node (lf 7527046280383705464964) (lf 810742498040643628) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11216124835161333678096) (lf 1130485979237498892) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1794139) (lf 8781343810401557757964) (lf 1794139) (lf 1794139)) (node (lf 3547567) (lf 6979977286) (lf 3547567) (lf 3547567))) (node (node (lf 3691241495) (lf 9150503893848021368884) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998078634) (lf 1130525563267301412) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 61029808365639) (lf 8781650059574266019860) (lf 61029808365639) (lf 61029808365639)) (lf 3375481)) (node (node (lf 15100780689) (lf 8043699252721969889338) (lf 15100780689) (lf 15100780689)) (node (lf 8412634141899923931268) (lf 122053643190352) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 132507124990128) (lf 972878684917268506) (lf 132507124990128) (lf 132507124990128)) (lf 119856096297014))) (node (node (node (lf 9463472261) (lf 868363) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131685) (lf 1117015860944126048) (lf 26941055131685) (lf 26941055131685)) (node (lf 130856783569098) (lf 972852292208869384) (lf 130856783569098) (lf 130856783569098)) (node (lf 3277083) (lf 104465953521726) (lf 3277083) (lf 3277083))) (node (node (lf 1302663) (lf 105564659515436) (lf 1302663) (lf 1302663)) (node (lf 3691421747) (lf 1130496974890811412) (lf 3691421747) (lf 3691421747)) (node (lf 1826911) (lf 8781415867995595816972) (lf 1826911) (lf 1826911)) (lf 3178833)) (node (node (lf 85231410240267290920763402) (lf 8855473082258443518004) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 106115691405487) (lf 1130507971483648042) (lf 106115691405487) (lf 106115691405487)) (node (lf 62129454243941) (lf 7969759134248457289750) (lf 62129454243941) (lf 62129454243941)) (lf 136348770959367)) (node (node (lf 11476983971) (lf 112163071557696) (lf 11476983971) (lf 11476983971)) (node (lf 57729259986953) (lf 8190984947447971807240) (lf 57729259986953) (lf 57729259986953)) (node (lf 1859763) (lf 792723699739787300) (lf 1859763) (lf 1859763)) (lf 1116994971498381370))) (node (node (node (lf 1122439) (lf 810733701947621404) (lf 1122439) (lf 1122439)) (node (lf 1062946280693907620) (lf 9150666050922397696102) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14698569875) (lf 5682263784414951669772) (lf 14698569875) (lf 14698569875)) (node (lf 3440941) (lf 999917876880851032) (lf 3440941) (lf 3440941))) (node (node (lf 11879456909) (lf 1026915280154820652) (lf 11879456909) (lf 11879456909)) (node (lf 1387172460461588500) (lf 1130507970141470742) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 193520556818512) (lf 999876089399083020) (lf 193520556818512) (lf 193520556818512)) (lf 3440993)) (node (node (lf 8043618172539877081226) (lf 12482723894) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12953526449) (lf 138001461477438) (lf 12953526449) (lf 12953526449)) (node (lf 1630363545428901930) (lf 7453367393773962166294) (lf 1630363545428901930) (lf 1630363545428901930)) (lf 981879286095626284)) (node (node (lf 11611185285) (lf 8486529204579442917448) (lf 11611185285) (lf 11611185285)) (node (lf 14497161352) (lf 7969669054559328321544) (lf 14497161352) (lf 14497161352)) (node (lf 13872496543863466164312) (lf 999889284209819684) (lf 13872496543863466164312) (lf 13872496543863466164312)) (lf 1080973869248479243)))) (node (node (node (node (lf 548883) (lf 14630871130) (lf 548883) (lf 548883)) (node (lf 12416589991) (lf 9150611993433217990732) (lf 12416589991) (lf 12416589991)) (node (lf 42336231399437) (lf 747672311913824264) (lf 42336231399437) (lf 42336231399437)) (node (lf 3318163) (lf 8781650069469870669862) (lf 3318163) (lf 3318163))) (node (node (lf 42334217805837) (lf 8855473069064303984668) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819226795) (lf 1130496974085505032) (lf 12819226795) (lf 12819226795)) (node (lf 794713) (lf 7231799293808627335180) (lf 794713) (lf 794713)) (node (lf 3522875) (lf 972885277557702724) (lf 3522875) (lf 3522875))) (node (node (lf 99516339626131) (lf 7527172400960118521908) (lf 99516339626131) (lf 99516339626131)) (node (lf 136352328261812) (lf 999883787524096026) (lf 136352328261812) (lf 136352328261812)) (node (lf 13134604255219358924836) (lf 828759098391920660) (lf 13134604255219358924836) (lf 13134604255219358924836)) (lf 3285391)) (node (node (lf 1302679) (lf 1117019159478976566) (lf 1302679) (lf 1302679)) (node (lf 125907571876035) (lf 1130525565414785092) (lf 125907571876035) (lf 125907571876035)) (node (lf 131407076245678) (lf 7010510430214329516058) (lf 131407076245678) (lf 131407076245678)) (lf 98965375500340))) (node (node (node (lf 1597587) (lf 15301959780) (lf 1597587) (lf 1597587)) (node (lf 90068884478223274941366282) (lf 126458467762266) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5436465223) (lf 7231979435594699227144) (lf 5436465223) (lf 5436465223)) (node (lf 3293453) (lf 909820590197129258) (lf 3293453) (lf 3293453))) (node (node (lf 385035) (lf 918828887084285996) (lf 385035) (lf 385035)) (node (lf 16174686383) (lf 1130496974353940492) (lf 16174686383) (lf 16174686383)) (node (lf 50033349713947) (lf 738667311682322444) (lf 50033349713947) (lf 50033349713947)) (node (lf 3211591) (lf 1071978764487606342) (lf 3211591) (lf 3211591))) (node (node (lf 1543675913) (lf 8855419039062914973748) (lf 1543675913) (lf 1543675913)) (node (lf 9224227823600260169882) (lf 138001058676774) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 65428391780391) (lf 7010456384819777716246) (lf 65428391780391) (lf 65428391780391)) (lf 3506553)) (node (node (lf 123155906789520) (lf 123157785346106) (lf 123155906789520) (lf 123155906789520)) (node (lf 6912794691) (lf 1130525566756962392) (lf 6912794691) (lf 6912794691)) (node (lf 811091) (lf 84669375234074) (lf 811091) (lf 811091)) (lf 9329000502))) (node (node (node (lf 10000375941) (lf 16107044871) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510458404) (lf 136354475212896) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 62128917192781) (lf 909801896888844296) (lf 62128917192781) (lf 62128917192781)) (node (lf 3490077) (lf 999906881764573252) (lf 3490077) (lf 3490077))) (node (node (lf 1695903) (lf 8265060173910305767468) (lf 1695903) (lf 1695903)) (node (lf 3959873587) (lf 137998641971220) (lf 3959873587) (lf 3959873587)) (node (lf 6376087631) (lf 882806691430170636) (lf 6376087631) (lf 6376087631)) (lf 3359063)) (node (node (lf 87421711769747) (lf 1116991671688314932) (lf 87421711769747) (lf 87421711769747)) (node (lf 105565935583390) (lf 138000118448170) (lf 105565935583390) (lf 105565935583390)) (node (lf 62129454243913) (lf 882806692101259286) (lf 62129454243913) (lf 62129454243913)) (lf 837755301926486044)) (node (node (lf 15235113123) (lf 125357211287616) (lf 15235113123) (lf 15235113123)) (node (lf 57730333745221) (lf 666607516339306504) (lf 57730333745221) (lf 57730333745221)) (node (lf 958565) (lf 101166076182564) (lf 958565) (lf 958565)) (lf 1116998269764829248))) (node (node (node (lf 4899020805) (lf 85769020948508) (lf 4899020805) (lf 4899020805)) (node (lf 1433647) (lf 16107044970) (lf 1433647) (lf 1433647)) (node (lf 14564237461) (lf 6493920523659648335884) (lf 14564237461) (lf 14564237461)) (node (lf 3178801) (lf 130854232637544) (lf 3178801) (lf 3178801))) (node (node (lf 1204243) (lf 9150620983040286703660) (lf 1204243) (lf 1204243)) (node (lf 101167217918116) (lf 137998776270870) (lf 101167217918116) (lf 101167217918116)) (node (lf 1859683) (lf 828744804740546580) (lf 1859683) (lf 1859683)) (lf 3391845)) (node (node (lf 156132597514252) (lf 13422362678) (lf 156132597514252) (lf 156132597514252)) (node (lf 5033746499) (lf 16845832272) (lf 5033746499) (lf 5033746499)) (node (lf 16175177901) (lf 82468741365782) (lf 16175177901) (lf 16175177901)) (lf 1035922481624170540)) (node (node (lf 15369281669) (lf 125357748158536) (lf 15369281669) (lf 15369281669)) (node (lf 50032947060803) (lf 828747002958528520) (lf 50032947060803) (lf 50032947060803)) (node (lf 136905775325369) (lf 765703200816054310) (lf 136905775325369) (lf 136905775325369)) (lf 13422878792)))) (node (node (node (node (lf 1138821) (lf 1080987065200279648) (lf 1138821) (lf 1138821)) (node (lf 11879620745) (lf 126457528238156) (lf 11879620745) (lf 11879620745)) (node (lf 1495237412451287052) (lf 7453250292487068925960) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 3482023) (lf 792726997603581994) (lf 3482023) (lf 3482023))) (node (node (lf 81000834017453136398098442) (lf 10469851164) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040583343) (lf 1130511267736879112) (lf 16040583343) (lf 16040583343)) (node (lf 6510288969) (lf 6051225687487578062860) (lf 6510288969) (lf 6510288969)) (node (lf 3309887) (lf 999906875724660804) (lf 3309887) (lf 3309887))) (node (node (lf 10537312389) (lf 8486403092794760036404) (lf 10537312389) (lf 10537312389)) (node (lf 34638576050203) (lf 1130494776941264932) (lf 34638576050203) (lf 34638576050203)) (node (lf 125909249589412) (lf 101165002522644) (lf 125909249589412) (lf 125909249589412)) (lf 3457393)) (node (node (lf 12819095707) (lf 1117024657037197366) (lf 12819095707) (lf 12819095707)) (node (lf 13758963909) (lf 138003608223814) (lf 13758963909) (lf 13758963909)) (node (lf 62129856716849) (lf 7231889373497756303386) (lf 62129856716849) (lf 62129856716849)) (lf 1116991672963498036))) (node (node (node (lf 872488965) (lf 15435874315) (lf 872488965) (lf 872488965)) (node (lf 102815948431523) (lf 9150666044325327929434) (lf 102815948431523) (lf 102815948431523)) (node (lf 6375989323) (lf 7969849198544423469064) (lf 6375989323) (lf 6375989323)) (node (lf 3260687) (lf 999895880608301104) (lf 3260687) (lf 3260687))) (node (node (lf 1187979) (lf 94565113970732) (lf 1187979) (lf 1187979)) (node (lf 132504104607917) (lf 1130511268005314572) (lf 132504104607917) (lf 132504104607917)) (node (lf 1558295504352788506) (lf 6494019602851450667020) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3457353) (lf 118754235842640) (lf 3457353) (lf 3457353))) (node (node (lf 153937533648916) (lf 8855446060660679245876) (lf 153937533648916) (lf 153937533648916)) (node (lf 35738356244511) (lf 1130514568285077542) (lf 35738356244511) (lf 35738356244511)) (node (lf 131407143526567) (lf 828752501456273430) (lf 131407143526567) (lf 131407143526567)) (lf 3375485)) (node (node (lf 1335331) (lf 8855473085556978401338) (lf 1335331) (lf 1335331)) (node (lf 48933166964805) (lf 138004682096744) (lf 48933166964805) (lf 48933166964805)) (node (lf 2056439) (lf 6494019616045590200356) (lf 2056439) (lf 2056439)) (lf 442379))) (node (node (node (lf 13221666949) (lf 16644104312) (lf 13221666949) (lf 13221666949)) (node (lf 97318390292645) (lf 1080989262411546724) (lf 97318390292645) (lf 97318390292645)) (node (lf 101553901350691461298487312) (lf 999873890375827464) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3227941) (lf 12348686406) (lf 3227941) (lf 3227941))) (node (node (lf 1140957193) (lf 8265123224305089069100) (lf 1140957193) (lf 1140957193)) (node (lf 12148170899) (lf 1130534358286712852) (lf 12148170899) (lf 12148170899)) (node (lf 123160269373598) (lf 101164465848332) (lf 123160269373598) (lf 123160269373598)) (lf 3359067)) (node (node (lf 120407060603027) (lf 136351522422836) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 138001058758704) (lf 1581121) (lf 1581121)) (node (lf 66527500738633) (lf 972878684648833046) (lf 66527500738633) (lf 66527500738633)) (lf 85771235967004)) (node (node (lf 10773132750418740527108) (lf 1116998268758081600) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 57729796874249) (lf 5682272789415183171592) (lf 57729796874249) (lf 57729796874249)) (node (lf 991351) (lf 101166076461092) (lf 991351) (lf 991351)) (lf 918844284206678088))) (node (node (node (lf 900799099506311300) (lf 8486403079600620503068) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 7449485359) (lf 138000118751274) (lf 7449485359) (lf 7449485359)) (node (lf 14497120404) (lf 666609715362562060) (lf 14497120404) (lf 14497120404)) (node (lf 3391797) (lf 104458973921342) (lf 3391797) (lf 3391797))) (node (node (lf 10403094675) (lf 11543593004) (lf 10403094675) (lf 10403094675)) (node (lf 34638307680295) (lf 1130493676758532122) (lf 34638307680295) (lf 34638307680295)) (node (lf 7181492323) (lf 6051225691885624573972) (lf 7181492323) (lf 7181492323)) (lf 3539301)) (node (node (lf 10537361549) (lf 1026940568519524406) (lf 10537361549) (lf 10537361549)) (node (lf 14161584323) (lf 138004682702958) (lf 14161584323) (lf 14161584323)) (node (lf 1080994217999302828) (lf 999881586957221910) (lf 1080994217999302828) (lf 1080994217999302828)) (lf 1116987274648551468)) (node (node (lf 1368103) (lf 1080973869248757832) (lf 1368103) (lf 1368103)) (node (lf 99739700883462732043010058) (lf 693629116385280008) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136905708208312) (lf 882806693175001126) (lf 136905708208312) (lf 136905708208312)) (lf 112159515033676)))) (node (node (node (node (lf 1138823) (lf 15033524320) (lf 1138823) (lf 1138823)) (node (lf 101166882275492) (lf 9150666036628746534988) (lf 101166882275492) (lf 101166882275492)) (node (lf 130305886822541) (lf 855785093397463048) (lf 130305886822541) (lf 130305886822541)) (node (lf 3178761) (lf 909828291207708714) (lf 3178761) (lf 3178761))) (node (node (lf 112711552835717) (lf 810742494550982700) (lf 112711552835717) (lf 112711552835717)) (node (lf 62126769446929) (lf 1130525561388253192) (lf 62126769446929) (lf 62126769446929)) (node (lf 16711950553) (lf 828747003226963980) (lf 16711950553) (lf 16711950553)) (node (lf 3440961) (lf 111057654333510) (lf 3440961) (lf 3440961))) (node (node (lf 1237015) (lf 109963242962996) (lf 1237015) (lf 1237015)) (node (lf 1414162721943142426) (lf 1130507971080994852) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 57731273482311) (lf 999880487445512212) (lf 57731273482311) (lf 57731273482311)) (lf 3424627)) (node (node (lf 14966841503) (lf 864793390150582330) (lf 14966841503) (lf 14966841503)) (node (lf 125907571875973) (lf 1130525565817438282) (lf 125907571875973) (lf 125907571875973)) (node (lf 1657386792259289136) (lf 828759098794573850) (lf 1657386792259289136) (lf 1657386792259289136)) (lf 102263909990454))) (node (node (node (lf 1409392645) (lf 136348502524010) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 9150612004428334268512) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 7449862223) (lf 882780299124572168) (lf 7449862223) (lf 7449862223)) (node (lf 3424537) (lf 882809992917844030) (lf 3424537) (lf 3424537))) (node (node (lf 1695889) (lf 7527109346167288709164) (lf 1695889) (lf 1695889)) (node (lf 16174686353) (lf 1130525561656688652) (lf 16174686353) (lf 16174686353)) (node (lf 1126021967331868874) (lf 765688907164893196) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3342667) (lf 1071975465952804952) (lf 3342667) (lf 3342667))) (node (node (lf 50029725442067) (lf 1026919678201331764) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 137999850209318) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 130857387704486) (lf 7010510428015306260502) (lf 130857387704486) (lf 130857387704486)) (lf 3473789)) (node (node (lf 11208532131) (lf 9150666026733141884986) (lf 11208532131) (lf 11208532131)) (node (lf 57729796874311) (lf 6272523563778688778248) (lf 57729796874311) (lf 57729796874311)) (node (lf 2056419) (lf 7453250307880231714852) (lf 2056419) (lf 2056419)) (lf 1008908580441292858))) (node (node (node (lf 73735) (lf 8412490002516081475612) (lf 73735) (lf 73735)) (node (lf 130303739125901) (lf 131956697071716) (lf 130303739125901) (lf 130303739125901)) (node (lf 1794259) (lf 999873891047030792) (lf 1794259) (lf 1794259)) (node (lf 3309863) (lf 111063023091786) (lf 3309863) (lf 3309863))) (node (node (lf 5435957257) (lf 1008900881645305900) (lf 5435957257) (lf 5435957257)) (node (lf 1482805) (lf 1130496975025029142) (lf 1482805) (lf 1482805)) (node (lf 1843297) (lf 999876089399001100) (lf 1843297) (lf 1843297)) (lf 3539291)) (node (node (lf 6862900449933387776138) (lf 1035930175722176566) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 21475369008) (lf 138000521101360) (lf 21475369008) (lf 21475369008)) (node (lf 61030076604459) (lf 855766397270605846) (lf 61030076604459) (lf 61030076604459)) (lf 94567328563244)) (node (node (lf 15369281699) (lf 112163608428616) (lf 15369281699) (lf 15369281699)) (node (lf 14497161412) (lf 7231799291609604079624) (lf 14497161412) (lf 14497161412)) (node (lf 974903) (lf 90165322760228) (lf 974903) (lf 974903)) (lf 1008916276754251848))) (node (node (node (lf 352267) (lf 1008892085552283676) (lf 352267) (lf 352267)) (node (lf 4228243495) (lf 138002266234954) (lf 4228243495) (lf 4228243495)) (node (lf 6376022087) (lf 8191020978444014092300) (lf 6376022087) (lf 6376022087)) (node (lf 3522869) (lf 1071961172301365310) (lf 3522869) (lf 3522869))) (node (node (lf 12013723795) (lf 981883680853508148) (lf 12013723795) (lf 12013723795)) (node (lf 65425170161687) (lf 1130500273828397082) (lf 65425170161687) (lf 65425170161687)) (node (lf 15504007363) (lf 7453178241490100633620) (lf 15504007363) (lf 15504007363)) (lf 3359083)) (node (node (lf 1302559) (lf 14630469686) (lf 1302559) (lf 1302559)) (node (lf 1017928978064244931) (lf 138001460625470) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 13503521126143666798638) (lf 999881587628425238) (lf 13503521126143666798638) (lf 13503521126143666798638)) (lf 11543863340)) (node (node (lf 10847144912193109417990) (lf 131954818023496) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 120410282221763) (lf 738665110377365512) (lf 120410282221763) (lf 120410282221763)) (node (lf 3113076) (lf 8191210143922015158310) (lf 3113076) (lf 3113076)) (lf 1035947767908483083))))))
set_option maxRecDepth 524288 in
private def p28129 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2b3279ec1951e79403e04285fb0bfa03dc0bc81649f4b404c2fe8197201e3e941a85013852e404614486069f4b065c2fe8fa5055a0d52807c1970bfa0a6c303900d852e0d52805c0e51f0140260978f771549401e57e855f1611135e26b8a88a00b16ac2c550038b7e16dc800c5410b1d3ffe14d8607052e3d4a7fec36f00253fee0718fc69e6b02ec0608f349fe301a40cd8128854b16242c7859108560a927f1cff11fc62aba7fcc357054d3fde392865c9fcb2b7c7f28ac69feb037406c8a829fe309341248b188c471c943114fb18abe2cda7d4c5fb0906137459e46079fe23e147a18fa51f622cd421e8add00c23f5c13b85fd069a06447a9835701a20a3c7d48b2b00fe02d43188b390c0e165c33782a69fe7038405a4ff19e863e947c286010b7e16dc2d28fef8a7a3f6c7cd8a689fdb1d143444feb819e0d527f4cb4b1fcf120c5a84fe5825e2a3a7f1c24715553f860248efa9f5317ec0c0818915f22cf47d48f609fbf2cdc2988b929fbb1cd43154f399e720a8a7edc5310a462e627eccaf90a622c1a7ebc0e116713b662da85ff1db21c6a7eacef30a153f4e2bd8a349fa301fc03181bd1f6608bc32d8fcf8e6a198a7cacf950cb93f360318fb29f9718c439986289f93014c0534fc78106011c0514fc58bfa26e27e1c047009205f27c7c0370c1e01c40fe861f0022181c35683b09f0f10e421e8b928c231ad405a86110c75183e32c865f0c0e183c30f86b31f1d28b631a80b4936f3e1c13b85fd0bf63e2457e8b4b169e2a3c21e8597145a26dc0a1860d816a18c431a86070c1a187c3588f8f9f1e01c27e0c0b5076218d47dfc7250d613ef612d823e9f77197c37086b29f73018c0328b3494c701fc13b85fd0bf63ee4219859714c628b44db822b054619bc30386310cb202d47d9814315f13ee62fd8b39172a3ecc21e865f0c1e1acc1d8836f1eda2e727dbc1fd1f6b06dc1214f419e822dca7d9c1bd03f93ec60cd8faf80d204b27d6c22b136d3df62fe8f7c9f5700b41214fa9835213627d3c52316c53e962fe834d06c62d5a7d1c43d16b53e86069802702553e7e2af836f095a0fea79ec0851e793e762fd84dc9f37165c2ca8baa9f2703842198f92854b0a9405a4f9981220a847cbc62b0e6a19c27cac7250c693e4e05a8597054b18e41528f918c1e19ca7c7c00707613e3613b8f3b00c201945754f8b8abe2bb27c4c07d00fe2bf27c3c0e101ba2a727c2c2931ea53e0e0c883549f03020c0bd8f348c8f1c3c3234f7f8bfa071c1214f5d8bfa3d727bec28f06a93dee14983549eaf3d5c32c4f799e6e2eb27bbc1771ec13dd639986589ee71cd43214f718382090a7b7c4090bf610745cd8b91175a0ed47b48bb31edb110426e4f6b8e661ab27b4c42f00ca06147b3c0b50c62181c36384c908a53d960c88f638bfa0a241b283509ec317f42fd8f5f810a058a7aec36106993d6e2fe819106c60d427acc1971e5d3d5e399861e9eab120c5cd4f5383223d3a7a2c0871e893d4606884dc9e9f17f41aa4ef181123bc27a6c60f0cbd3d2e27985630c3b187437f47018e761c027a4c65f016a183c31c4f478bfa0d3279ec5fd0bf63cf27a2c28f047d3d0e5bb8f418bfa0d8c1a64f3f837a07ea79ec0fd02cd3cee1508f39816a19bc39986309e6f0384150866f0c0e18c405a842f17353cd602780a29e6710ec5cd4717817a0d5230bc6170e2d3cc60f68a0c9e5f17f42fd834f810a059a1a6c34f019a0d32343c39708e1186e30d86869e3b3c7434441cb8392072c2e54f2d9e4a138a795c30d0be53ca625085f09e4f01d41f14edd8e52184e30987391db93c7e39486778e7619da273c5ff09ce3c7c39c461d8c3a1cde39b85fe9e4b3c5c3724f238c3a1a6a30cc6e90c321a8c1ae4f218d361a063a286808e7b1cf42ff4f1f8e761b9278ec7450ce919e617181c58bfe071433c4f1b86ba3c6634e8f178c261ce42ff45eb8b9a17aa78ac12506051c7e38f85b48c83186432046d78e8a1b5a367c7450d9d3c4e2fe832906560b6411e464b8c963c46396867885630b0415880d29e1f00b401785029e1b177c247812509093c2e147823a9e130a3411e4f078ae20e842104a1f8b72285624f85f094270ca4196808703820a3c11e4a0d860e0bba504ca09141a151c2a98a14941b287c2a48a129413283c506854d14113c167828c55077e311a782cefd18b20f0c6224f038cb23c06399866e865b17f41964eff817e033c0d74efd87a60ef46254efb80ce03a403b4ef985a60bba77bc0c5019600ca77ac5cf0a1e3bce2ff86f1038b1cb439e41c3838607142e54ef18882101a777c2ed02393bb622280d28bef17842fb4eeb885a115a0dac0e900ce0f7403b41b1836a02ec0d84ee9894617e2773c5fd13793b9607682c29dc71ab454fc7330d8d135e54d84ad153d134e26b80cf09a53b862ff835b0e721cec34e4ec783e6078c01946158e7a185433c87390c261ca47634edf8bb212642f54edd8b9a17fa258c3f109623b6e2ff86d71db31d1439b4ed78b9a17a428587290ddf1cec3774ed58bfe19a438c873e9da715d43014ed187e212da767c5cd0bae12542f54ecd820a0582765c5cd0bb217aa764c46108c600ca763c5eb0b5a0b822cfc29d0b3d3a261678333063537fe7448e7b0a6237fa762c1c7051a081a761c4c908ba12c22f3c5cd0bcd) (ReplayFast.packedGroup 6 0x7f21c4c34303262bc48188add099e063456c807d02fe033c066805f04f20e2457a858f0a3a07f432f86e10c7202d4355c0df15dd0e261a18add03262bc4818818d15b217ec1c48aed095a157c51a4389819e030402f85fb0806101c575840906d60dd42988ae9007a0eec1d886ad0e661aac1c444cf819a03042fe81b7037a090c56f4343a0ae133c43a896705f6275413f817f00be3d1c0dc834303f5259e82b84cf10ea0bec4ea827f00be03747818f5303262ecc03e827f0bfa3de45a8831712cd3de60bf80cf019a03042fd85fd048608fc0188245080e3cec21c8b9e9ea7017c13f82fb01ba3c0c4ea807d031a05fc06680c120b23d4c21f90369ea717f47bc902d048a08fa781c0cf019a163c2c5851d0b223c0c0ff49d584fe06340bf80cd018227541a1c65d0e4a1a4c1a14f47819a416418b8f711e8e0d9c4b54f47968a403c58e48759e8e03340c9866110e93c0e78182a69e8f03347a944cf83260334267887506ae3d1c3304ee78a462e0a38ec73b0e3a16d243acf531701133e82b818d019a030430085fd05f640e426787b703263b9c0978ad512ce0c5c0a08b5110ea090c11f817b038209b2773c2fb0bfa259c03e827f019a030402f85fd062e05045a88243047e09640db8245157e07ec06b803701223b9c32f505d837a0c5c82dc24504591ede0c98b10899f0bec81c827f20b606340bf80cd0182017c3db84cf20ba02d431a87250cba275282ec18d01be2c2a82dd03920b2050443a81a30992261282cc5fd12cd415e0c98b3d09062cd282ac5fb0bfa40e419989aca0a717ec4e44eef80aa3bba828c4df09a5413e28e858ea09b2d548078b28a097163c5b2504380fe410a824c27b04e22d62823c28316a941162418b20a087120c5a550419652082c5bb503f819e033406380c100be17ec2038aeb00620dac1ba820715d2147481ec3bb076140ee21f8f329f2b3e540ff50398bf625fa81bc0b5068618dc81ac70f0d2940ce12c8aa6a06310ec575502f96b20bec5704f718bfa2c6c5a180871ee140b68168b14a01f0704807502d862e2d52815c40716b940a60e082689fe303d47f846b58d321ad212cc0830bfa096411f4fcb9f9602d2813c63301692a7e05a8459153e18c2812cb43062e2d6280ec08713994056566835ea01f17f4043825704813f462df85b70a813ed6311862c9f4b0c5c11644b388ba13242594f9380fe08b2780c285048527362fe89cc8d171cec3454ee78dc218ba566c72b0d3d27360e3828d0485239e2f487398bfe1ca439d87388db31cec36c472b8e5a1caa462c639016921165818f3d15cd126616482e282c7126446289cd02c621123b9c445170219862418b7a845f180480241638ee6239c5ac85fb0bfa06340b381631eee00b407b8169156a2b3403d80d9007e024431586290e6a1ccc3388661045e090c137829105462e1c2cb8b7e845f2ad403d8b59168e09c411781bd03762cc458f820b16cd27465ac85fb0bfa0d5c0c6816702c63ddc01680f702d22ad4566807b01b200fc048862b0e6a19c4150826f04e2090c5a348e78c02211c47b89d106d20c1c0c68f7704da3b9c4a8899505924072422c9cd16062114423c35711ce3b9a422c499139a2c0c47b88c515fe09d430089d106d2211457e8f891f4a099c57c8219037a2a2411780dd0cc23c041504845918a2734581884515fe09d424c828d05222be458a80631dce211c4ca833d1f262c2a4e8c5fd13a13dfe2cb89ba908b273458188c509323dfc57c8fb510893dfe3b98f7f1f4b180447b826704162c02422c499118a1dcc4e68fa506d20c3442247738c02021c04182690ee53ed60c78ad905f62652422c995118a2bfc4e68b0304ea126430085fd05f623dc4228a7115b204a4016824315fa099c7e881e91626152452d4fa59dce27344738b0293ab018c2fe8f3f03f63ed457e49d191ce267a4e6d0131ea5231624c8f651dce231480788e7932a0ccc4ec48c59f4a0a6c53d8b831dc216fc10a86010a2a239c10785b7118a273415a89d50a8e15044e84f2386b61a26791868891cf0acc18682bd11e6239c2a988f49f4b3e94807c2b311ed3e964ec8ee716ce0ccc4ca449989323b9a58cc2c905c31744170449989322c647d28245203e2d1c79e8ae716ce4054123824b16b22ad410d900f152940865be8439170d407e04285fd204140565b38085048a17f458f8219042a2a545ac9015156a09245a381c10481405679e8ae7201f403c80a4b19893217f458190131f05126612285fd203e26541678333109221144ec849915fa090411f802d038e033457c82fb02522b6224cc849048a170c2fe8499141a254458c9021848208fc01680cd1e5d2c662df860120422c62811c59714dd407e4ca901f048a16fc3008333109221144ec90231602082c10a830715f22bfc17d824915b22aa40c7812901ca014401680a703ea0e8428950238b8616fc3008af7141a2544810c1d50a2a296a80fc313132a0ccc4ec8499203e063411483671eee3f8c558824b1635407e0c68f771566092c58e44998bf602142e185b70bfa074c80e818d0be6059c0b18a7101ee06a42e682f1149212644a8501d83a602142fd85fd061a0c1c5388951031a17340b182e1035219fc52486a70e623b7a24cc4990c2b18542ff501b831a3dda80cc18d202f059c07b9015825e)) (q (ReplayFast.packedGroup 6 0x41a62fe80870522090c01885fb0886101a833c51d0d59419618b814320bf10ec256807d023e17ec300905b0112110c2018407081200c41ba842920be039483180d305222d3a82dc05f0bfa2d345ce8087139a0a4406f905aa0c701f47b4c0df07823da282fc5fd04de09d4069824301ce2d0a82dc24307822cdc0e0827f1646416605a803b20dd1aae80e8b4e823f1aac08f80df1729412e8258bb28d57064c0c7811f01be1aac820c48317512ade2fd85fd06870c5c4d642f98c7602d208fc11f05f22adc1a14f9f862e3d562fe87b6974b2bc42568aec956f083c5b546b5885a2eb2330c7250c150e4e7d18ba4823f06341a1901d1f1205fc02f83930d6a047c58a8afd208209f405a411f823e2adc3304ba5968e09f45c3411f956e1ad41c9818d068640747c4817f00be047c0cd9059168e2e1c13e80b50c661cd435c8ba51f3e2df25d2c18d068640747c486b502fe017c55b8393170e2d1c13e80b5019e03042fd84071eaa0dd45bc4661832229e43304ab78d6a0e4c17c818d068640747c4817f00be3e8c05a86330e6a190c3319041031e064c8228ab7174a051c815800d01e203cc1168ac3048a08248058adb04962a9a5d2c193031e0d0c80e8ba4a08b17ec2fe89ad174b0c5c8154ab782d206341a1901d1f121ad40bf805f07263e8c05a90410326063c31987350cc6190c17c814120562adc5d2820920b6417c122822d208a06ec56d505f819e02ec06085fb0c02028c054801d00a6101c210505ba0be120c5534ba5811605ac82f848315852ade0bf8343031a40747c482f90d6a0e4c7d1805f016a41040c781932056418c31987350cc6033c06085fb0c0208245d2906720b641a482282451e6a2adc8328424a08b06341a1901d1f1208b40dd9045164d2e961a18393031a40747c486b502fe3e8c01b906320e60f141e08ba508de2e2a839c18d068640747c486b502fe017c1c98fa320e302d4837c6310e66187c03850418726063406780c10bf641042038f5506ea2c12836c409080541ae2048452a0b72b7c5538adb1e6a06ec82d5069819e02ec06085fb0806029455d84ad157d419e1a1901d07263e8c35a818d1f1205fc02b804f20c62ada832c375080d12062408ed8a0c7017c7c6506180be00d4038505f95e22b5455f80f302d6051a825c48315e9411e2418aeca0830d0c80e818d207f058c8038b1487f7157c1fd502b9fce2b7a7d1c27b208d3e3605a8f558c621ccc30f805f15d300f41dd80708d6b0e4c21e843b03262eca1c9c393087610bc0c98ba88727033c066858b0b22163c28e8343031a40747c4817f0182017c2fd8ae907262d4c5d5827b078202d47aa863508aa1c9420486b108060ec41b78ba087272ba406780cd0b1e14740c68343203a030402f85fb078e0e4c35a83b109060dac1b78407031e2bb235acf8902fe1ac43928635016a09ec0c7848315bd0e4e02f80c1019e05fc1a1901d031a3e24066858f0a3a2ba41e38f550b1616440c98b51175209ec22c80b509be18ec35a805f0bf60ec41b784d307253d562fd86cb0d9a1c9434c86b10c760ec405a836b06de09ec799c40716992ba63308191031e29e62418ae68cc3064c0c88b8085f30d0c17c86611f0a2d62330c2f9019e033430086611f4640145b2466185f219845ad47b78abe26f21fac27b062e003c008814d07ea08ca330c18d068640747c482f9168609ec0bf805f016a18d439286b1019e03042fd8b63078e19841d8836b06de40aa330c0cf019a1474290904a85f3033c0668601200a0be2306cbb109062bca1a0c3c705ff017c30642f986863e1433082f9068640747c290370f6e0bfc0c68343203a3e247c2903702fe017c05a86370e1e1a540c782f9068229e456f831715b129e60c68343203a3e247c2903702fe017c05a86370e1e1a5417c83410c621ccc337818f0f6e180453c8b450416099c1508fe3025e402c5634a79831a0d0c80e8f8902fe0c5c0b1822b1f191ede0c68343203a3e240bf805f16aa064c5d98f33016a18c4399866f2082091c15042f985f2063c0c9843f95ea3d545d942f9831a0d0c7c2901d206e198442390610abe157417f82f90f6e063c56c8483160d0e4e06780c100be17ec5cf8407172e0dac1ba8ae885ff10fc82f42f9862e17f42fd89ad031a0d0c80e8f8902fe017c05a86350c6e1c9438786b10d2a0d141c9818f05fe117417c42ff868640fc57642f985fe0be476c4393819e03042fd85bf0c0217f42e78a7914fe26cc1058403080e0e4c28c5061831e064c7f48adea0bf10f40c98b968cc3064c5c0818f0cc22b9a7c3cf87173610d45d150599702067457350578c6202d281ec00500e140e630085aaa06f412413a8b468687063c1a150339f122bf4818c1bd0d593de621d8b069ea70f0422c4f4988762dea7a3c2b5047d3c0e781828105062cc2781cb4104fe2e1a574d03d171d11fe240847f1db127562fd8b4d095a28ba4b3c5311f6521d6298903c899f17ec2fe8317135a0d144de84ad0956157459b8a7f05fb0bf41c4c2f71db10d0e0c98343031a05fc066805f15b22b74578807d099e40c41c48adf10ea2bd414089670d5a037406b903315c1259e2988aea90eb0d0c0c68ad903262bc406080cf0bfa03341c48adf15ba08fc81884cf00fa05fc02f858f0b16147435586ad04e60ad457046ad9e92) (ReplayFast.packedGroup 6 0x18a483f8f6f083a09645c84b499e862e1a240c315168e40f40a28b5516560a045a5822f011217ec06884030812120218ac22f0112051481d818500fa017c2fd831501a209bc203837520c640741438b4b16922d0c01e83bb01ba41c2831c22f011217ec18a80d1080e00c413785fd20c60a1412090652103037406f8b5ea0cb05142db85fb045e16fc2a28089080e0dd4201903b030a01f402f80b50c621ccc30f8ae9172318042fe84290b4e02848328141137a26e42bd89c095d3017c5cd8ae91721418e11780890bf60c540688403081209bc5a58481a0c62d3a18ac145171e120480e8b4b095640745aa831514ef18042d18694862b40745a7903b00fa061402f8fa3016a18d439286b116aa29dc18a837120f314845a94b8f81ba035c06f8b4f16be096455e4481828a0cc478185b70bf608bc2df8545011240ec0c2807d00be18042fe80b50c621ccc3148b8f090208fc1218245006210142049079028226f44dc857b1382169c12c8f6f20ff00dc04a50798812091402f80b50c621ccc31485b70b7e151430080971ede096405085a720cb226c44b857b11253dbe55e8aad15720f04771c53105fd12060a2903b00fa06141988f0300be02d431a87250d6216dc2df8545095617f45a58a77165614c44dc8315169e0dc683e837109012e3e044807d023e17ec2fe8b55047e090c12280310382101459484091ede00ec04a8ac08e1f14845d046958bfa26f42df85b7138215ec17ec53b137108be0a284ad095640ec0c2807d00be2e7406f82fd04de02d431b870f0d2a2e3c5a6822f20262df2117c4ad173a2e8c30085fd062e08bc1438ee2845f12b41178ba2971f40ec03e8185173a037c02f826f016a18e4370871101862e8c53f86010bfa0a3c4e6828516fa2cdc2d38b5d0b2e27042c08315099f14bc2948ed885fb12b45ce80df028a2e8c255903b030a01f408f805f0bfa133c5c78b4d04fa02d431986370e6a1c3c331869505fa01ac7b48b9d174618042fe83170f96034c0768ee38b4e2d742cb89c085fb047c2fe8f69166e06f413e8a7f030a01f418b8233068a157417e4b8f80be17f404389cd04862cdc0db82811fbe1ab2267c145088d08be0c2827d099d05162fd822f028a02242218403080e2e5c204836b06ea2e3c01e83bb175201f402f80df085e3b8c13782971702060c8384ee3885e037c2c5858f0b22147422a8ee320f93ff606e8435068105161178b9f095e2a040a2807d00be2ea406f842d1ffa09bc14a829705222cf45c08b51037a060c05a86330c6a1cd439286630cba08cc79f856105f93ff61178ba9023e17f47fe907916a241fc0c19064a0ff08bc5cf811f0bfa41fc832507b885a017c1b7907aa0ff163c28e842d01be01f402f827b016a18cc31a87350e4a190c33186b107ea2e5c83ec05f20f70f041d850798b16047c30085fd010e08fc121802301a60ae42d54ffd845e2e7c5d48ffd207a2e02839c36116e540f608f8f4e9ffb08bc5cb83c106de02fc062842d01be051403e805f03063e345a8827b016a18c431986350e661cd439286c70cc61ac41d8851d0b12164422a840907e2102c2068231171e2afc7e4c2451f913e3602f85fd139a090c59e81c104fe41645934f3381ba035c5584b8b81ba10ec2928340845f08bc14b826f01a2030c25685fb17162dec5be8b7f080610248314b8b845e0a54145826f01a2030c25584ad030a051403e805f0bf63ccc7fe8403080e10241ba903d0a3a161c2c8907316be2e545c580dd08763e32839c18500fa017c06f843120c602d45c48631079a1ccc837c6c708a940f60c2807d207a2d7c5ca8b8b01ba10ec82fc3bb05fd40f60c2807d00be037c218906320622cd27fec05f14fe2e7459b80df086206f405a86ad0c6618d439a87250cc6197411981fb09ee0bf2799c22f052203240c28ffc845f047c2fd8601207a3ccc044822e9e6740f42c58f33095a2df47b29038a07b3ccc256811f0bfa110c7b44f33823e17ec3008f330112110c117c403080e00941174f339e6609ec83984ad030a051403e805f174a2e7407980df086202d431886330e661cd430f86c70c86198c0a39079173a037c06280bf17260f0481e906f04593cce256818500fa17ec799905f0112110c0128406a0e701a40a2811f0bf6180482f827b20e602242218403080e08be0698375045e10a2839c4ad030a01f402f8b9d01be10c405a86310e661b1c83990798b1616445c990778862037c1e0907589921162839c07d095a2e7406f818500be10c405a86330e6a198c32186310e66187c034811f018a02fc5c983c1207a08b4837814701de04aa81ec05f207941be0b48601048a41bc05180a900a61082837c6010bfa109455d808f1351417e256818500fa3ccc8348ffda0be2d2a799cb9d0862416c5c9414582860514799906f052e3ff45c0506f823e17f47fe906586aa2e027b4c35516f93cce799807d0bf64194044844308061024837826f052e2dfc7b48b7aa0df180483280890bf6110c201840706ea10a4012811f01a608be073822ea0cb3ccc256811f0bfa40345be4f33895a17ec2fe831720ca008c00f80250192032c1218f329ffb01f42fe831716a2021c4e6829120d2090c59e8b9f036e070413f8b2700762ea402f80df085a02d431987350c123ff45cb5065895a0c5c8328b4b1726))) (q (q (ReplayFast.packedGroup 6 0x187c18b8145023e17ec2fe8a7d0782114c20483f1081a41843e1823109ba091405f8445014e2b0258bc1450b7e16dc1198ba3088a2aae1459000846708bc13d807d0306017c05a86330e6a198c31887330d8e0c5c0a28a7d023e17ec22983f1046613740de8445168129f608f85fb09ba133e2228bac88a717ec1e0905108a508be0a284cf045d27362178b4e899f17ec08f8f6c845f05141178f87139a0a0c0c1807d00be02d431a87250d62133c80e8b4d14fa2d2a540c11f1f3929f680e8b4f20f241ea267c9cd028a2a045558b93028a060c03e8b35095e0a0c02f80b5023e17ec7a880870bfa08fc1218245036e070431a87250cba18c439986530506017c53e8b210076075c0fe81fb058e133a555c087050601f40c1805f016a18d4392865d023e17f414c8b371fbe07f40ff81b705f6090c57680c902590a6603e805f016a047c2fd836f05323d4404386330e6a182431887330c3e01f402f85fd048606dc0e08b170076004c03880f1078a0eec5628b3b08de2cca14cc08700be047c2fd85fd0a6213740688243036e1ab209fc08700fa017c05a85fd050a403c12c823f048609140db813f172618cc39a86090c621ccc314807d00be2c8455c803b053104fe03e805f016a18cc39a86090c621ccc3148aab007614a459b8aad06de04fa294c05f0a512aae31987350c1218c4399862900fa017c5918aab06de00dc09fc13f01212a06141807d0306017c05a86350e4a1ac45a68b2b169614c483d8b4e939b05141178f8716aa021c4e683311e06060c03e805f016a18c4399861f173629ee53d83c1175929ee043811f00be17ec2fe8071006e00ec26e8ac1165203447de49c18c6a1c9432e8b55010e27345a083311e06047c02f85fd209a0a140dc824303f6008c01682fb136b04a457a487584ea09fc596452f8c020a4480242ff80be17f459a8b4b010e0a447db422f8bf6047c11742fd8bf608be22284dc828b051411782fd05fe3d045c045298a621ab217fc31705fd0c5630085fd0b2e169c4e042ff94ee2eca17ec145045e2ecc17e8b97087a022403e8b51139a2cf414085310a520c545c0818305fd14a61178b5101ba2e3c1428b6085ff14a417f8b968a532e5c1e08ba885fb08bc17e80df17510fbe2a283898a6226d212cc28504b10bf61178b9f05fa2e040a2822f0c0e047c2fe828920e60d4218ac11f1ef90bf60a2822f17660bf480e8f9f16a10bf60a2822f176610e403e818300be0a0c05a86330e6a198c59e82fd16a2157c18b81bd04650bf61178b3d028a2ecc21c807d0306017c14180b5095e0bf45b083150b2a2ec21b8c5df1db10c560438283016a18d4392865d150217f479c8245048206dc35681fb0a5e14a41c442fd810e18cc39a86090c621ccc314822f00fa017c2fe828504b208fc1218abf048a06dc01b8299a0fe02441f7813f827e004a117c145045e0c5414c82fd06e2037c7c28b7e86e30c540a2822f05320bf45a4827d2076061403e805f016a18c431a86390e661c9437086c70d621c441b88f8516b22dec5bf857f8b2e29ec2bf4371828a40ec03e8185062a08bc14c82fd169209f402f80b50c6a1c9435886310e661b1c1b888750bfa26f482f8a7b878212ac2bd907489570f0404485fb170d0dc603e818504fa12ac18c837110eb2dfc7ae8b6e86e3417c02f80b50c621ccc36383c106e214b429390750d2b16dc2bd89fb1db2173453d8a711eba12842fa42fd830a01f418b82fd050e420417e828704f640ec02f80b510ea18c431a87330e4a1b1c3588b9085fb1a5406f8bad05fa037c5ca852117550bf62df85b70bfa0bf234ac27b0d292e465c886010bfa169c5af8f9b13812e462fe89bd0bf6022481d86010b4e27042bd859716b60f045c3d07d06d61324835840490eb18042fe8b65175a169c4e08599176d1a5681d805f016a18e437087110c0217f443a89bd0d2a15ec2d189c08d2b16042c8869490eb40ec02f80b50c621ccc30f806b17362eb41e083710a3a081c0df8b29007601c21b8c3c105fd0a6618a814506e20a6443a80dd01be2dfc1448b5e90eb0514117831506e20a6404485fb01a2101c1ba836b04de40ec0c2807d00be02d431a87250d6240440a28b4900be2dec598887516f10a661148331062e0a642db85bf0a8a17f45c389b9137a15ec15789c086e33dbc1b8896781ba037c5bf8f6516bd0dc618a81451ede0dc45c8903b00fa06145a4827d00be02d431a87250cba259c3038b309723181c5bd4371828a40ec18a8f6f169216dc2df85450bfa418c1b889b920be14c47b28b3086e301f40c2827d00be02d4255831906e22e425b5cb7b06a20d845b5437186e2417a5c8c11f0bfa2cc45c8835086e318d439286b1023e17f4298837106aa29ea831c11f0bfa0d545bf505f9eca2dea7b7c145062a0c5c7b78b869ef70dd407384289edf17f44de85b70b7e15144dc857b138218042d14b87968216dc2df8545173617f44dc84818a4a2eda18ac11f0bfa0c54240901d1ef62d1a240c145062a2d2411780892076061403e85fb09022e1c068826f051e0a142038b7b16622d641ba853101ba417c5bc4b878902051418a8b49045e047c2fe8b8f170e3c0c13b828106a22cb45c8c361165d2e1e2fd80890bfa090c0188405081208fc12285b70b7e151481d818500fa017c05a86310e66) (ReplayFast.packedGroup 6 0xc5c5a78b8f201e090c11f8037164a006c01681b7048a075c04882df021a05a408e8ad2895f04fc2fd85fd06862702229c183075e01f402f8443173a2ce45ca836f04fe02d431a87250d620fd459d83b087eb14945d543af875e0fd42158a8087eb0fd459883af023e17ec26e813f00fa11142208b7b16922df4298836f20f6259c35787350d710fd61fa842b085e10cc1188b9a87eb0ebc08f85fb07ea13721fcc08908050fd60c183af027e01f402f844508823c0c05a86310c661ccc39a86c70d720fd459a8b3716820dbc3e1845287eb01f40c1805f016a18cc39a86b90cc618c4399862908820344062813f0bfa0fd41e0870f172612bc1fc83f70abe001c29643f580fa060c02f80b50c661cd435c86630c621ccc30f85b7088a16fc2a28441019604fc1fa8b93095e2c5c1fb43f580fa060c02f80b50c661cd4321813f023e17ec2fe83f5062e05344d580ef01e614c44da43f580fa060c02f80b51dc627021d7c3af07ea2dea555c431172d0fd61fa83af027e047c11889bc94c703b406949bd8bf616fc2db85fd1736151451789ad146a20342bd831714722d2c14289a0936f017c05a86310e66187c03880050d5926862fe8087047e0ae615c80d287eb0ebc1fa8b7a92cf0fec1fb8b47081a096455a43f5875e04fc02f83f501a2031409f85fb0b7e16dc2fe8b9b0a8a26b451a8a2f062e15ec5a58f4714710fd60c1842b01a2031403e85fd08862e4c59a827f016a18c431987330e6a18a432186630d7212bc1fb800707ea14b65a58259047e2ae41228094895f09fc05f80c500fa1024205840d17122ae412c80531696417405343af827e17ec2df85b7095e08c42a283af166218345a443af895e08c4781842f027e01f408f805f0bf6060c05a80ed075e02242038025005e034c142812b20890ebe31a87250d6218cc39a86b90b6e16fc2a2842f027e01f41d7907d0a5a3f7c29883f70f870fec206869596560964556452d8c6a1c94358842f027e16dc2df8545075e41f42408b40875f17ec1d78a2e895f04fc2fd85bf0b6e12bc5c08b31030a14b45a485450c1b14c4517452d885e04fc03e805f08862df41b7852d20f614945c1452d8d5e1ac439a87250d7218d41fb80b5081a09e4293cab504b22d1a257c3c1085e047c2938f03095e01f40c180d1018a04fc2fe904520963e341218483036e14a456e45278306034406580c5085e01f408f805f0bfa149c05a827b04fe2cf4595848304862b74016812a8a4f110c217811f0c6618d439a87250c861ac4007907d045e12be065812c845f18342928b3d09062b72007c183027e01f4007836f029a0c5c82d413f845e259c09f4351852e40f20a2c297200904fe0a285fb023e04fc26e43198bf609f60448406827f08bc0a28445027e2dec303811f01a217f41178b6b027f08bc0a28445027e2dfc303811f01a217f4117813f16fe0d441b08b6e827f08bc0a2844516921104300813f0632169c13e8f8516fa2d642af902284fb051422286010632169c1178b49027e09f41e08441085601f409e805f0b7e16dc2fe85450a4e157c25780b5028626f2293c11f00be2d747ef8a62895f18d439286b10c621ccc36383c10bf641ec2988b2d09a6165c3e14319845e0514220831916fa3d745b64319863208bc0a2844516923d5409f4319828a1104068822f023e17f47b4842b00fa08bc0a28445169204fc13e805f028602d431a87250d6218c439986c706320f042fd84af20f6149c29684d309be1a5422c413f845e04fc80e8f85168d04fe0a284450c0204fc2d383c1045e2d24220842b01a2031409e85bf0b6e17f42a283ef047e091414c81431f8a14c418a8b2c85331b2403e805f05322d742cb8f388d9309dc1408b2c87df017c0368b43165614c44db413f845e04fc80e8aaa827f08bc0a28445169211042df85b70a8a04fc36483ef13420964555cf65168d26861178f6515690fbe300808b081a10941f746c99fbe3f121f7c5fd135104fe11781450856034403e811f0bfa050c0a083ef07c204fc12c8b4706a20d845a2413f845e05142228b49088210ac557813f15590fbe1178145088a2d24220842b169a2cdc09fc281027d0f8601b840d012618ac39a86c908a508be11780df172a051411780d701be2af404180dd16be2e3c18b80d5023e01b42fd85bf0b6e17f45c384d9172208c41f78bad0a8a100c59c841d09d614c455583e113412e46035828701a52e1e0a28441170d0fbe1188b9d175a157c1f74b8f957a09645a74b8d96aa09645604b87845e037c06b80dd028a133c5ce8b5f157a09647cf8b4e96770f1c5d543ef8b7e16dc2fe83ef16712aae1e283bb171908be2fd8145023e3db40a2811f0bf608bc21584dc846316fc2db8aaa845f08bc1188b3b1f3e2e4a59dc231028a2cce08f85fb0e1e1372590c05f20cd1c3e2228b9a846308bc13d82311f3e2e741e0807d0306017c05a86350e4a1ac431887330c3e2c5c387907c962f017c00380708f87137c22c42339fbe40c2118c1450c021f0c11982311746111453ec295200908ce117827b00fa060c02f80b50c6a1c9432e8233166e3ecc2928ba08f8708bc13d807d0306017c05a86310e661b1c0a2811f0bf62c5c1438231174611142c584d90b222e7426f8f52846308bc13d807d0306017c05a86330e6a198c31887330d8e)) (q (ReplayFast.packedGroup 6 0x17ec2fe8af9075e2caa1fac003023e17ec2fe8b09169a0ebe7d5816686a3000c0b183f105310d0e0c3818b15e23cf4588429981020f0402f800f016a147431885890e661644837400f80be0204308907a8007000c06e80df16be3d94007413f968212045cd400f827e000c06e80d701be17ec2fe8b5f16fe0d0c5c74003875e000c30383510007003c215811f0bf6000c7a484dd1701000e38780028297415482940038296003c0018bad087a2e520a5c00f075e052c4e68b4a829710ac297400f875e003c3038351001f000c5bf870f02960a641d7800f203a04fc2fd860116aa16945a985951471052e00183f500fa017c14c83af001e407481b80b50c661cd433186430d562dfc00183af027e01f42fd85fd062e1ef40a6814b001a03c40b4822d048a09241238ad3157a2c9420e8055017e028a007c003001e1c3c5bf43939f622d02007c00316fe003c1d7813f0c0218341c98b408c1b000c1fa807d00be003c7818299075e04fc2fd8601169e169c5d6860d1fa60fba306c087016a18c4399866f0bfa1ab40db905504820914150400f8006003c5ca43f583062dfa007c00f075e4124001807d00be2ce45bf81bd03060fd4356400f8532000c2fe8b39169e2dfc13f8087052208fc0c1800e872716942fd8a350b7e16dc51c857b05ff14f4517429980060ebc5af4003800610bc2198b331555051618b82fb12b5000e0018144801f091403e805f027e415479d4003875e180400185a7001e04fc5188b9a828b0ebc0078b5a8007047c2fe900d001e04fc2fd85fd000640744b34003801e051408f85fb05321fc40078b7b075e18042d5807d00be003c0a28275016a18cc39a8643053204fc2c38003062e05340068b211669000e00781450532162c148800307ae2d4a14cc13f00fa017c06884450f862cd45bd827f016a18c431a87330e4a19bc32e82990a3a16242c89055054d0a6659a805f1f660bfa0a2c3af16b5003e1d7813f0bf616fc2db8601001e169c0a28f851e861514518860d1659051614c811f0bf61fc40078145203a0e4c09f83af0c02169c5568299078201f402f85fb016a18c431987330e6a1b1c35c86c916922d1c2cb83fb101211548368b7c8d93003c0a2901d072601f402f80b50c661cd432186310e66187c09f83af0c02169c55683c10d920c5c4d546c98bf627020a2c3af001e0a6409f86010b4e047c2fd84dd028a28c482580690d9128c62cb83ee8d93047c096904a828b16dc2df85450bf62cb43068b64801f0a641d78601028a0ebc14c841d023e17ec3f8800e883b180453e400f85320f041d7807d023e017c0079049016a18c431986350e661cd4392861f0c8619744d58317166226dc79f851d0b1e0324092812d15cd003e1d7841d001e21d41398b30801f107414c83c100fa017c05a800320d20a44827800e800701f402f80b50c6a1c9432e86330e6a190c31887330cde187c09f8b2b168e26dc038851d000600142c3814d03f6164419982a6883b0ebc5ac8b4320d20a4459d4299875e04fc2fd86010532407420e8f850b4e2ab436481830f862d245a384410b2e2df42af8a308d9304fc1d78299203a10747c286010b4e2ab41c983c100fa017c2fd80b50c6218cc39987350c3e190c53d89ab062e1b245a449ab827e01f402f89aa955b17ec2fe9025135929ee30085a70bf62d0c4e0cb550d93165c51c441d81a2047c2fe844516d6034408f85fd06aa1072294cb6109062b8220ec44301a20ebc03e805f0c0210748248b16883b110c14c901d01a20ebc03e805f0c022d1c5a18275162d0a661d7813f0c0227042d3829903062d241f78597155a2d621f7c5fb14710a661d789c10c0e0ebc4e083ef05320f0411483af07de04fc20e8ab71661107603e805f016a18cc39a86430c621ccc30f813f027a26dc038853100062d24816814c87df3c0c3648f42853318041d780d1018a17f409e83c113820fbc11f8243038209b4122803100fa017c05a86310e66187c3638529083a111c14c8a7a883b0f042fd84050812107422a859715d10fbe2db85bf0a8a18042d383ef16a914a65968f7116ca06e429449c181a2047c2fe844513822dae1aa87c29383034408f85fd06aa2702556c11f01a23d3a4e0c44301a203141e083af00fa017c2fe8aad1382090c0e08b3b16622d6458f827320b12cee1d7807d00be180443a8b17816a003c28e8ab58b561622556c443017e034406283c1075e01f402f9049016a18c400787330a3a1b1c2c4859108aa1c3c2048b7d16b210342058f39156a3f245bc49c1817e03441d7807d00be2d0c5a38b2b04ea02d44db86310a3a1ccc2c4861f0cde164403882a3006e00e41228aaf1f022b1a4dec44517511fc626e87c28a5b10343f843af875e0a1c08f85fd06aa14b21fdc36f07f526d62fd85fd135926ae0a6800300e1259e5bd834316951f0e0c18185170114b629683af203a2d145b3870f827e2ada296c20f075d003e31a87250d6218cc39a864320f641f40078b7c895f3e5405a445384f23cfa1d7c3af023e3d8a1d7c3af16fe04fc08f85fb08a610ac26e842b095e40ec5d9843d137912be215823088a70ebc59c818300fa017c22982311e0602d409f811f0bf616fc2db8545137a1834257445383060ebc09f807d00be17ec2fe80c501a2114c78180b50c621ccc3148653135a) (ReplayFast.packedGroup 6 0x16dc2df85450006180458a8aff15f214c42d38b0b0b2e29a2141c0870006017c2fe80d1048606dc35681fd0686183c1e089aa801f08bc007841d05050bde56e812f15890a0e117800f05060bdc0428f3d023e17ec2fe870e85ef21d4001811f0bf62c2457c84dd000614bc57e81bd02c615840408aff01ba29d402f85fb0bfa0d0c5888f790d5a02d459086350b0e1c942c8865d1e723cfc11585dd05ee26b42548ed88507003c117841d001e0a0c79e83af045e0a642fd85fd010a047c0b380f720060a4401c8350875f000c08f85fb09ba0d0a14cc11f1eee3cca01cc36f086a020443a811f1e7a017c05a86330c6a1cd439286090cba0a6401c836b9f522b7201cc5fb0bfa021408f816701ee03bc79e805f037a004c01c8ac305f63cfa14cc5fb0bfa021408f816701ee3cf44044283801e08bc0018b09083a08bc0018aff023e17ec26e800315f2020413a834316222e2c589400f845e047c2fd85fd018a003c79e816701ee1b2411785fd01a203142fd811f001e059c0168243054a03dc79e8003088a0d0c141851d05310a96824903716850a662238bab169e2e745af807f1ff90a0e3008ab4801f000c222834312ce10ac05f80d1018a047c02f8aff16122c2c583827501020a6400783c1016a1024205840d0a3a18c45828aa90b121ccc02980a70b221b1c1228459054a137c1ab81b2845f000c08f85fb0bfa08bc5818845010a405a117c22f023e17ec300828306d6407414383af1382022420184071ef62e421b5c2830006047c2fd85fd06d629ec0448407160e00bc0b34a7b86d608bc141811f07260ebc14285fb0bfa021408f816701ee3cf42ae83510c1b17ec2fe8085023e059c07b8f3d0006058c2af88088abb17ec2fe8085023e059c07b8f3d0d550dae141811f0bf613742db822f0b7e151478182830006047c02f85fb068615740448407005e0dac1ba8f2f160a2c547ec83bb087a0ec441b86b10e4a18d44b380b48abb08bc141800302c6047c2ae860d1e7a0ebc14283f5139a157c53bd047173d273679e904a8abb08bc00183431e060a0c0b1811f0bf617f44e680851e7a059c1d780f7050a0fd42ae86ab09063e2a4e6c0df1f0e000c58a8af9161214c400743af8bf617f41d749c1800640fa306c00316150a0e14189ab0c1a2e524d5c0d1018a000c0b1811f0bf617f4267844116162e740b3855f005a090c5a7460d8506000c585860d175111fe12189aa87eb16dc2df85450a5a11fa141c28307e91b263648aea9357000c0b188090d56157c1a8480980da3f921c9c003160d0a0e2db822f0506025c06585fb0bfa031408f8167005a16fc068853b040d025e2fe80d1018a17ec08f8167005a090c07b8f3d0006058c04b84410726061c57a8aed0d73157c56f43939f46000c0b184470a5a0e4c29886ab95ea18460978ad6888f037c215800f06a32bb40978ad0812f3cf42db85bf0a8a17f406880c50bf6047c0b3802d04863e8c07b802f1ec205a41e080df0856000c0b1805f0686111c20284090aba0d44815807f016a18c439986290d8e11544da822b012e18442bd8f77158118462fd8a2e8abb2bc40978ad486a33e8c1e080df00be0d44296807f1ecd14b65aa853116550d462db85bf0a8a3e8c06f805f08fe01fc1a8447f96562b7c189c2fb13210a0e001816314ea2c54141901d15fa401c2ae8441162229dc189847e8507000c58a82830782037c21581630bf616fc2db854515f214c42969007088212ac517452d8006017c12c8f8f155112ae0018b1515f214c42db85bf0a8a0a0c06f842b00be0d0c2238b11106e0d4605a86310c6a1ccc39286c70d6212aa117c003023e17ec2fe828b0d720a2c001811f0bf617f411786ab045e0d44001852d10120a2c308858a901308bc118452d8bf61804042808301122aa4212852d1611184608f82bf172108be00183f5045e18421fac0c5101108be001844508860fd4117901d000611141a1842b019603144b3828b023e17ec2fe89ab1e7a059c01682070a3a003c13d902a935708bc80e8003088a0d0c21580bf018a259c1458afd04f60a6400784090816103428e8b051552162402982b5014d08be001844508860fd40018445068610ac062828b023e17ec2fe89ab1e7a059c0168243045e09ec4dec27f165508be4b3822f001d26ae0018445068610ac4b38af904fe003c3b9c52516250d461458003023e17ec2fe83510d732c0c04281670042298c001877310890d464b3828b0006047c2fd85fd0d720d44355cb0b075f02140b3802114c50d464b386b90006047c1a883af160e021435543af92ce1ae411843518516259c35c858b0b220ebc13d807f0006017c2fd842f07822a041a180b506a218c439986c720ee11545888b9f0812021420149678006047c06b80df157a3ddc58546b9800611141a18443085603141d7827b0516202435c86109013000c08f85fb0bfa1fc65838f3d0e1f059c57580f70d9304bc56746b980060d441facb09173e3cf482343af8516000c08f83f5203a2bf404283af0d5703b45c843af80062bf479e8adf010a11145a88483075d12067b5861e87eb08c435c828b00060314221844509020ebc1fa834304fe1aaa35cc0d701be2e3a355c42b0516000c1a88611961626f4306cf3d09062bba1d7c003023e17ec2fe8b07075e2d2a240c003023e)))) (q (q (q (ReplayFast.packedGroup 6 0x8fa117c18f001d06de1898aec827f0a0c5a8400f801e000c117400f827e08a41fa8527201e2c7c0208b3100c6003c8108b7d00fa3c0c2fe8087050a090c0db8b7b06de100c57380f30302004c30487350c6602d406d8b7e88af164c223c52314d110fe22b89950af626621fac00f027e09642fd85bf0b6e18042a28403087e131c21283f514fe2cdc5768ba31fbe0bec4bc898b12e2117425843f58c0209642128087201e0a142fe823f048a090c03e818307ea16dc2df85451f7206dc114844708fe12a410d8b2e8953180421282fb15de2a9c575840d0a62285a23fc2590452115c254869508fe2ce222bc5fb08ae25e2254c531172a2ae423fc40d12e9115e4c583f112e1111e03e8af5175a2e348268b9b01e6115a21fc5b70806003c2df8545087e2cdc5768ba31fbe0c4a21fc5fd027e021c142823f001e100c1c4c43f071212a221fc5b70b7e15142fd843f16822cd459e8b3f095a14844bc443f8bf6111c4bc8fdb087d111e2568bb31fb626421facf871f72000c1fa8a9a880717f409f8087050a100c121400f8bfa04fc04382850486111c222800f16222c1c201848315b1003e09f8447088a17f404382850486003c5c08b7b080629e2223c5fd010e0a1412180231342162a007c13f010e0a142fe8243001e100c22383e187c22bb2223c00f1f7201f412c85fd010e0a1412181b7047e0914807844701e611fc25684a98566052a23fcba9172e2c9c55f845786de010420680db012a004c330862c888f180421285fb174a2bbc5538407881a280a201c02d004604a21fac003151a2a745458a8304fe010420680db075f3f2c04a4389895a2e9417d8b3c827f000c09f814588062a5209fc5b7028a16fc2a283af207e3ebc2fe8317027e2cdc5768ba31fbe0bec4af413f875e051481f8faf062e04fc2db85bf0a8a17f41c48b410abe211c5978367133d0e262fe82fb15d62bd41b58388827f16dc2df85450bfa25844af855f027d0ebe0a28faf168e2cac56f82fb0b7e16dc5a585450a5a26420a2cfaf028a2b640078b0709062c420a2cfaf075e003c0a283f50807086c5b343f5801e0c5c2018ba507ea0f82201c5fb0bfa052c4ad8367024a2b921fac6010bfa2e942568b3d172e0bec4b083f108fa25645d784250842011c0da43e187ea2e4a0a2c0030bf617f45468a87152a135c0a243af95be003c7f44393855a034a1a8c2af01a50bde18b85fd0f6e2ecc2568ab6853315042c442838b7e16dc5a585450a5a275212dc25b04f609e4598425b937a2d1a117ca8904362c0208fc4ad02950036116800d037a053459b84ad1679025e7e885888073111420e400f888a08c2001c003202617f408f83550007000c0078845160617ec2fe80852031003e1178003023e17ec007803900d64074152825b012e17ec0448003023e017c30085fd05062e6c5ad8b07169603740b3807f005e101c202842b0882102405a8b950b4e2e5c318859714621ccc36384c908ad0a0e2fd8089023e017c2fe835105ee059c14c802f01ee101c202842b0882102429486ab050602d403f8adf20862d42141c6310e661b1c14183c10b2e115217bc003023e017c2fd8aff15b23e2458a80dd087a02d431886350c721ccc39286e10d8e1ac438882f70906137458843518006047c02f8f3d15fe3e2458a80dd087a02d431886350c721ccc39286e10d8e1ac438882f7063200bc09542f780062c5421e8aff01ba18042208b0b0b4e2c442bf8a3084b7110c20e40398bf6003c001811f0072025e7b68342807317ec00780890006047c2fe87f1045e003c43a80390bf6022408f85fd04b63cf40b3802f080e025c2208283a0822bba12dc8750072000c02f8b1515fe2be47ec843d01ba40cc12d831906ea2c141dd89b70c1e00240fe425b80062c5421e8fd915f217ec2db85bf0a8a11041418b0b09561ffa01cc003023e017c2219069063200bc1ba8f2f160a2bfc5838af915fa00f41dd80dd00e2187c39986590ee63eca007c00f007240744e085fb0bfa021408f816701ee3cf41a8800f007240744e085fb0bfa021408f816701ee3cf40018163203a0dac308855f025e2b1a01cc03907263cf412d818715d5096e01c83930bf617f4042811f02ce03dc79e8351001e3c0c117803907260ebc12d84390d69096e80f85fb0bfa021408f816701ee0a6479e86ab07c20bdc040805f016a18d4392865d0c621ccc3378629048a000c0b182a31e7615ec82a86ad03fe0fc400281b905f6025456d825b154d0f86570812f15910ebe2fd85fd010a047c0b380f71e7a18343554039801e08bc01c901d13820a644e085fb0bfa021408f816701ee3cf47c383af06a217ec08f84dd0102000c0b18f3d06d617ec2fe8085023e059c07b8f6102d226ac1f09008875f270479e800302c629dc1b58fe70abe412a1b5c6b915e908ce5ae8b430abe2d9201cc00f045e000c201803906860ebc04b89aa807308bc00784030bf617f4042811f02ce03dc0168f3d088e1374007822f0806021479e85fb0bfa047c0b3802d01ee111c1b5800f045e3c0c2018f3d08fe0a647c380390a52407c122823288ff020453b43f589062e7a119c5b70b7e151402f89cd1e7614c47e28333095d00e620180851e7a0a642fd85fd023e059c01680f7088e3e1c02f803907ea157403f8232888f17f4068847e8807) (ReplayFast.packedGroup 6 0x17f40c68167005a0a9c0768f77027a058c79e8259023e025c14c8601084a08ca04bcf3d027a058c0c68f7704b216dc14185f30b7e085c3008515023e0ab415e80971fa22db43008425087e06da12cc36704360962153c5fd1e010a662fd85fd010a059c010813d02c63cf4300828b01a6109422283e10287050c0a5411f823e2b92141c003152509660a580030c022a3454d8a8705f60fc4212897484672db40a5836b07e225d417d8b2b0abe2d020a1c3f112e9047e17d8b2e807301840318adc801b000c00680391512084c5804039801a000c08f800d203a18040a18259062e0a0c109820d04ce2db414c85ab007208cc5bb831516dd08ce2fe8b6304662d945af859313750a6618b85fb0bfa2d5c5b984ad1182091c58e428384b20c5c0a1800d203a000c14182a70532082c549429980062a442fd86010bfa2a2c13382988253063c09442a7800600e426b428380062a4454d86011546169c1414259801a40740018a8f04262d120a1c00d0422050a117c18f01a5050e001820f1525047e54a821316cd003e1df8fc0801b1804007800d15fe047c585822f162a169c2cb8b1515f216fc2db853d088e2c4a08fc00d15f2018c5848081001e2c0c43a83431622047c58a8b0901022bfc0018a8902c618042d38b0b1462038412c859707e218c45108733084a10843638047036a3bac2708b0c823f2c447bc8b0306862be4031887515fe000c54486011616038412c86310e661b1c08f8b0104322bdc2d58b130372166435682ff0a3a03342c4411f96060d0c57f80631622096431887330cde03841ab82a70b322c4a006c00f0c0201f40068b7d16622d6408f8b4920422dfc2d380e102860bdc5b3414396922cc42df85b70a8a2dec518853102863f1217bc003152a086458f81b904e6018c77386ac823f047c117c19305f9047e598807d0f862e0421b8b6716b2000c54a8219163e06e413980630c022dfc07086ad0a3a047c1488ab4823f2d640708b1f168e091c79c8599170502d6148858e801b01f40078003030621d4006811f032608bc54d8b3716ba2e8c5ce8063086603842cb80b50c621ccc33786c705ee0bfe0748067035a06cc7e184df05fd0bde7fc8b5c845f003c006811f032608bc18982f7087218042d38875030601f40018389151a3f5c59c806701d2165c0d681b31f86137c03b83b308b21b3434c863b109e08c21c4c00f001a047c30085a7045e064c18982f70b7e16dc7f7431390ea060c03e8b6516822eb4031842d01c202d431887330d8e03840018aa301d2019c0d681b3176e3f0c26f859905ff01dc1d98458845f18042d38875030601f42df85b706ae0da411782f70a7a3e6c17f8fd716720a9c33986e10c723ee411842ff9fb629a217bc6010b4e16fc2db8b2d16be14f422b8b628507000c2fe8a8f153a0c5c2af8f7e845f0d5c2fd819300062a8c5b28b41175a03a410c842d01c22ca417f8283158209141238fc716aa06a411784d8823f0034007811f17462d7459b85bf0b6e18041f7411f86260034007811f05ee0e2459e85bf0b6e18042d2853d07e90e262df85b70c020e2208fc11f17650c4e006800f0b7e16dc3008313166e2d745d183ef8b4a14f41f78ba08627003c1b4800d0b7e16dc300831308062cf41c4c5a50a7a0e22201c31305ee16fc2db86010b4a14f41c483f597620fbe2ca8446871317ec25683ef146a15ec5174313800617ec2df85b70c022a8c5a08bb3043212b42d2853d0a2a2edc1c482fb15ea063c189438992f225ec2a389768627000c551806702590bfe59480d9049a0a0a17bcb61095a2d9459685fb0b7e16dc7d382fe8533091c46042839682018c79d422f80c6021c2fe80d1099e08fc1228f36827f018c0fe400d801e003414885bf0b6e18042d58298801b003406780cd0b16003c81c400d801e04fc5a68317050608bc18b8b3700c62d7443a818300fa2e7c00687350c662e7412cc0e1086202d2006c003153603a403e86430cc600341228fc7201605a412c8ad085072d345ae86010bfa09a455d8249118508b631b80b4827f003c09f822d045f1114117422d96560c5c1418b3c827f003c09f82fd045908c62168ff2845f16fc2db86010b5615042c3422d80c621d40c1822f04620c5c0de8283175210b41164283895a26d2116c0e900fa2d8407080b50c661cd43218663045a09147e3900b02d22b5412cc0f1028d08c6023808301d2019c43a818300fa18045a18b51169e038421b84ad016a096431882190e6601dc13386c70766029c5a984090b321152117c5fb0c0217f41348425045e0c5c141823116be2ea412484ad11810a0e30082690bf617f45588abf095a23047f1821904b30da40a542318bf617f420688bf134e09242568b60845f17ec5578b51169e12b4203413f90ea060c03e8003151a2a745478a9100c603842168317037a02d431987350c86198c11682450492091c5418a8b0106014480580e5150a028c0788169028d003e2fe800f018203340bf813f16062c2457c808100c609fc117903f162a403c12c823f08722bdc5548245008208c41d780db161508c62068b0a845f033c11841b78c02168c5d68ac1176e1034504413f827e000c0a2413f8b6e003c06782310b7e151409f8b3717463f7c0c781b6827f003c0c9822f001e033c11880cd018217f417b813f0712)) (q (ReplayFast.packedGroup 6 0x31ea4d5c18101e6051a4d3c087051e034a310c43f0c41268602c8032933f06ec1258f92931710f429083b0832b3e5c15140fd832a03f4095497b832e0c94147834a87eb0c941fa464d811e1064326817092f3098407380a68d3f3c4434f497789e2142a4b8c30b05e1259e18685f892c30794177415f81ee057a4afc6290dc9256e2e2851292b31b6437284e49183117c34348bf851e0d4a458c4d107e521d622f8470909f15ac2d548478ba211fa422c5bf0c05202616387ff8bfe0b823f8c45f08e51f0e2d885088f6f0b4c196477388be11d23a2c0a102b205f22b3c737099e159a3a1c1ed05e91d0623f852d0ad11cfe37284e28e7705641f047358e5217aa399c11708e91cb627e84fb00651c9632f84148573117c1a142ab85560ae2391cacd06b91c860d381a301a51c7e08c82f28e371cac76747198b6a094a388c39b08e11c3e2d384a88e171ce42f3470585920c7a37fc1c104791be6040807b0df11bce040807f0de5174e24685cd0ba61bf639c85ea8df70acc1b446f9889e1052379c4f30ad11936294864c8de3020c07280d2831306240c086f083131bcc69781891b591bce0c38183031634c2378c1850306358a375c36f078e12061d8848100e11ba601e80dd07a201c2370cce50a62336a36ec0bf017a162a36ac19103651b4e25384d48d9b09646a946c98b420b0a363c39708411b167ab813e845f01a411746c3819a06b235fc4f10a191ae62b686028d6f0c5c0c181468d6b0d2406946b1833e0a5c77646ad85920c6a355c52519c51aa617086770d3a0d6a353c36b09b91a967f687368d3300c41d34697805a07d234ac1c505c1070e0e181f48d1f111c33a46858a0e338a32bc5250cae3f3233fc29706a519ce779850c8cdb00b407f82f103e9114e2b084528cd3186c22b466386f20ddc2e5430186021986340867484c7098c301465f8aba126232ec3b3094919667fb81fa8caf3eec1d8465580f63e621d7c07b075d194603186ac895f018c257464f81023ff2307c0650c1d192603f8fa487f702041fd46438bfa284a31fc42f20f918ee1ea8efc80e3017c038450d8b9e14320a3c07d028d07ee03181fa812b01ec04a414980fa05220a6c07d02990ec603283b0812301ec04841ff80c607fa1fbc08107ed024e03d80928c73113c20942e58ba20b92171c5d105c50b9e2e882e68bd317342f445ed8b9a17b2287c5cf0a1d14262e785088a17173c28546378e5a1c7a31ac72d0df518ce39686d28c631cb4342462f8e5a18fa315c72d0de118a639d864880271c9400946118e4a195a306c73320ad10e639984388c171ccc38546098d4e1a92302c6a70d1d17fe353867e8b6b1a9c33645a78d4e19422d2c6eb0dd115fe37586dc8ac31bac36a455d8dd61b12297c6eb0c9d14b638c87048a531c6436145278e321ada26bc7190de5111e3a2844686e71d141b944cf8e8a1bfa262c7450df1130e34c86cc89831b8438844bf8dc21bf221fc735087d12ae39a865489531d0c2ff44998e8217fa23fc73f0bfd115e39185b488a71c842da44478e3616d21b9c6a906e5004e3058012887f182400944398c0a004a21bc317030609ec19f440780c6114a202c5d10931100e2f08f288803021c78443f5810e3c2a055c0830155029e04180a687e7022420043ef81121012103c06b040d090e04382428477021c11d423d810e08f211fc087047d09060438240865317f419443e18bf613021c4c5fb09850dae2fd84c4868717ec25f407780ce01da052c0830149028e04180a28153020c054412b80d204aa197c5fd065d0cae2fe832a864f17f41934315810a3b320b0c08502c1057e042815e82cb02140b243138bc217c20dac04d03690bfe0358ec48007000c54e42fd80062a6217bc003152d0a9e0018a90854b000c54a429980062a8212dc5710c05096607a812884671c6433441fd8c0615c418381f4825301a409441b78aea099a096c069031e04b20b3cedb1d85058e0c984eb035d052e27581b0828b064c26e414389d6047e0c984da812f3bfc26d40438dc21a5a01cc6990d7d003601c8b6d001a00e45b3400d801a06347b081751eee020409e8f3d0072058c04b8369028a052c1f983f1023e40741528ae500c2061c0a1820d1fc62c745658ab3008603641d74143812e00e45ab411f801a04f479e803902c6025c1b4818d1eee180408f8425028500e604b800d1e7a000c01c8a9b16fa2d745768213043221d40308b3716460bec0dc81fb0cbe1b84317818d1eee3d8455d8169013301ec06c824d0082024201cc13d02c63cf404285fb0b8618042fe8081036e019c1098219007206347bb80e91ec2059c136816902ea006480f82f300ee096c0fe80991fc608cc1ab81a913a202042fd818704b23cec215843707e6136459e82fb1161096607080d9157908ce2db81b3061e08c625185f08133096c300826d007202042fd8b2d15922ac458d8b43205e010c12581b903f622c432f83f10dc218bc04c41fd80722b745708af315b62a9c5618fe30372036401f80910c5a18ac39287350cae197433881d903fa151c15141b780062a540a2c081031a3d840ba81691eee3cf40018a91150e3fd45418a8504ea01840c3803f028a024431587350c6608c454e414580060914124901f151d025e0018097041e08445494097801a000c0a280850bf6) (ReplayFast.packedGroup 6 0x1d4e541808d0f1a2a5c00b87fd0ea612743ee8efb024a35445ed83c11aa91d4e3a9849515091d4e1988a990e4e3b3a3a8ca97154e1d4c30185d9011a022404387550ea21efc3ab47558b9a10942b887590eaa154c47347bf84560fc470f47af8ad6180a3cfc1a90112020c0438085152e1ff40be81190f3e20541158e1f07e2096c3f9479f8f16005c0438029102207d40ea8db9045620523c6c79f0f1a1eba3d8c2bd0b551ebe3a68083010a05f408c87ae8f3f17343c68737152e1b5c3d38793828212ca3c7c5cd0ec31cdc36b84b28ebb17343a4cf170e520cee2eb85ea85db17ac53e872882c71d7c0468a83152e1d9c04281630e9205040928d2c82c717340418085035205f43b5810902323b7c3ae87290cee1012046ca83061a02340b182ed0ec21d7c19d81a90f1a1daa19dca970ece0c1c3ae80850e920cec0868141024a33aa212c56d08491cc62ff87310bd51e362e687388ec30acc3c385cd0106021c13482650ae6074c3b087b1104a20f42ec82cf09e60c1c3c98b190cf619d42ff84d7088e1cc4285850d08b63b7c2ab8381102e1fa43c1c49d08e11d860e983071d9e1ca4377867716321e3c544878c8bd3135c33d42ed82c60c340468083010e1e7c3b085d90f0e1f1417687290bd2154c15987c10e9f07a413242ed82c61d84186808d0f3e0bb43a786770f051e1e0418087056e2a4a3c1c3070f061d2e163810d05c50cf616382e28677009c00b830702390bb62e681a9067a1efc0e9831f02120bb43c182c70e960b9218fc083010a05f20b1c30d011a2a0c0b1879f0bb202240138017010e0c1c3c182c7063e04743a7810d05c619d43678a970f7a1254092845d090a33b467984ad156d0c7e3c182c70b9a020c04281a90f7e3b7c3948677153a0b8a0b1c30d011a2a9c5418083010e0214183816306ce0d8c0d487870f5e0cec18f47af8b9a1e045508a8686770c1c1b3836303521e1c06180890106021c01487af0fee0cec3fc824d19120bec65847f99a820bec6f5433b840e084c19d47f78106021c70a824d19750cee28e818306761fdc6608cb7198a2efc3278cbe8fef147412680411826386c70c80d70dd6385a3d7c30706ce0d8c0d487870186022404380290f5e36ec5518dbf1b6e060c19d82070426370c28e8bf90c9e36f23d7c5cd0e72091400b8029041606a41b181fd0fe62a5c54a47878b9a020c11587af062e2ac43c347af8456173455587878f5e1e3c40a8b190e973c7c76f4163860e0914186808d154e2a0c0418017005202141b3836302c61d2c11587a30f0e2aac3fc820b03fa2ad404787f68f0f009c00b811d0106050418b878718e6092468847a384561eba3a5c36306ce009c00b811d048a020c04380290e961e040868c6d1a12023c12687a303fa34023a5c027002e04740418087010a0c7c0a08ab30f0e31b4126874a8f0f2a5c08687868e972a6c6868d0105f6082c683431f993634ac6c88d9505f609346c5820b1b09058e0418087010a1d343a582cf02c62ae418f8c9b1b221a341268f111631058e24a8125157202dc0448087010a351c6a28163071235242568752957308ac3ab4ab7810602146338249049633ec10a8cf6956b321464c82fb19412ace0418087196e05ac6844ab18496091c6644aad838a2c62555c083010a092c1238c9c884b02240418424955308ac4244aa781860304044835500192a5604480870f521ff454a88148e731ce476f4aa39b7634cc17d8db29543020c0428a9d821205f254dca9b06c633c254dcced062e33aa54cc2cf0d02206e2ef8f14811b1f1c046881b0eb605044058a97811202141f64a9584560fc454a8e2690371ecc167881a952b351417d8df09037020c04283070f2e17440be81090cf11d1e1f88568811b02343ad8747067a1dec1b38083010e02143fc88430456326c1268d908ff3020c0438085192e36141248d868e8f0c1c3cb87b3059e074c10a8b190cea3fb40d4831f0e8e1dec11588428e8f02240418087010a09a42b7881b10160fb622f836a867b020c043836704c90236046833d02d2020c0138017010e0214183811d0f2e04346338cf7049633e219ec1690106009c00b8087010a0854183811d0f2e04346338cfb049233e2046c7b3059e1dec54b833b067a1dec0418087152a1dec0b4874706ae02240418079004e005c0438085042a0794134811d0f2e15d408688430ff2319c67f8cfb011a0fb479d4a978106021c18e868d1e220acc13281d316320c1c3cb4a9585660992545c47f0c2e166a352c087010a0c7c57d86a49037213440d8089010a210c54585750ff20fc42278db09517020c0438a8a952715bc1344a9188fe135c2844a8f8f720ccc3ea4a8d806e1bae21a86ea95170acc1344a8989e6154c285468b8d161a0a543c2c90cf119863308302950b021c0428da71c420c5c7214a83804e03040954a818c2e11fa385c5cd0e1529fe02980a694fb174478b431b84561cdc7f6831a839b07340e785ca94f7172c0e7832c94f33b0c2468a778992256253ac4eb09b510e603181b90871062e13f818b145929a60c880d29463106c3014a1381da064c069423b850a095c0e0823a93e30d9c1b18e3493d7335c01f8d1a93ab012c03b49d18aae154c4f849cd8a9a15442a489ea938313cc28649bd8b9a26de39c8eca8e471c8c76549b581ca))) (q (q (ReplayFast.packedGroup 6 0x106c1f943ab80ce13ac2418ab8824306e41398095075618b40908658904f3c9427446c980f6020465a46a386be13a42d286a285fb07d410e412389aa0bf4091441f883e180a17ec12f00d20bf2218c29d06bd0f4641383cd07a23a9a17ecd6f07ae35ca091c067188a048c31d8c468247019c6228aa700d22f8461082fd0766009400a8125024613ac6248603086215d42b983a7103110c6218806b00ce302c06480b915d22bac139827f0502306c4f886c918992bae576806b00ce302c064805d004628b47fb840715d52bb60648067004601fc575c23d18292ba606480b900ce005406d80e11786306c053856d06ce0b0a56dc5f1159f16ec2394ac18b8a11d2558c95b08e92a9e0338c2100ce0ecc06380b91562311c55384a49033019c40c8c3d188a0f2c625481980ce206456b8c4090330ee41da8ace89ab2b0440c806709aa30f4625806715b30f2c6224ad7877e2b5a26ac4d510322b04241806900ce2f7c1dc8bea95832b641e883cd15823a9a04ac24d01292b665608819104f209c7464ac1878e0eec26a881900d2120c6b64819957e11bc033881909aa01a42418bcb078e33d2556c22b1d112aae0338aab15822ab46124ac195560f045604aab80ce30845558e5695a7032c064802506323d6c0064abf80ce2afc31d8ad307860f1462c4abf957e2b6c1ec4abf80ce3c1462e44d5957e2b6426a8adc95cb06f43284ae184f2267a56ec3c515b70f1c1e08eb695b313541ec8abe959b09e47e64abf89aa019c7828c4b00ce3c1462e80671e0a0ef462c43af8ade180a1d5c273037209341d78095075618b47fb813e8cbb0d2c61844d5957e135432e8acd15b20ed4033846f18812b6655f84d50cba2b34567c06718b12b3603383bf077211bc61f465d89aa2afc0338c450cba0f2c2378c3c8cbb13540338c4a89ab135432e83bb079a13ac7524aad878e3992555c3d71cb5197655f865d09a91cc63988404904f0f5c749465d88de19741e084eb1d2119762758e9689ab209c26a865d078e2ab232ec0cb018e136c55544d5904e206406580c70cba3aa426a847090332b3455f45ad8b5a0b8a32ec65d1546124440c4acd80ce11bc5678acd15a70f646224acf88de019c1ec8c46959b019c31d43d987b20f541eb8eaa87b33a8c1ec8ea6957f019c55f8bcf1a3a0f5c6904abf957e0f045674abf80ce2afc5e8465d89be122c32e8acd07662a8c2528ad295af0ee461f4ad380ce3152568c4f90a292b36566865d15a62b5c556848b15a12ab61e28aad1d792b5e569846f15ab3a9c1dd8e9895a70ecc55183d9078e1294568c0cb018e136c7544acd8cba2b34567c3c71a452b3606580c709b6347a2a1c5430b7214fa32ecacd07ae0f5432e83b3154612947554acd891619740338c47104f0ecc4134ac98aea028421444d588be1352413caa3094919765518067077e0f041de865d18b91e56065802515851dde3bb879503aa209a563c1d50a1d2b160638abc958715b41f94ac180ce30841df8c2a957f019c5ea83bf179d1206008800509012a8e0638aa3157b02e40d94ab580d2019c5f583bf17c12aa6244875095472aa42508ab5061a2a8c0338aad1cb22ae61e083bf18bd2ad63d0812515692ade2b98602956b01a41868aad1ab12aa606380b9154e2aa2559c06707cd1aa616386a89563123c24987de955b032c06384da955701a40338c5b17d211f46244aa98196031c0348aa9155604cc26d8d589557032c06384db1ccd2aa606580c700ce136c6144aa7861a06ca551c0c70196136c0348d77024a1ed2550caa11c1a381c2908e0e95432a8475685231d5d2a8629285311d812a6e2e88f2c9533074c14d8220952b01ac27c8540952709cc328460f8c1e04fa544cf2106b92a162e285c903a129d6140813e934f011c0718076907b033c05f81b2829302fc05e858e81e303c40b58148904b12b40a6481786fa172a40ac46f07cd20461d280550a311ffe26786748ffb01a47d047f98bfa180a2eac5d50bcd1fde23083a68fe7128434347e989e614223eec191134d1f1627c85128deb152c27885090826157437a4419811e11fc29484188f873c4431587c305c5197e16b811305e518e632f8638873f15ec27b8562871f0e3c1cf80328f83394c61683bb1cb91efe2e88aac8f5313cc28587a78ffe1bda3d1c1410106021c159875783ca09923a6c1e505e91a967118cd7049238ca0a0c1410f95058e26486a48283058c3a6877f011a06a454181410eae08ac04381251a85050604687a302822aa404380851b251e8e54b880e8f3f177427b8ed88f1b093465c4753811a030c06082bd06aa0da23a6c753098e1d343c0c089010a0e223acc7591926102c6474759881a103c6b4475382c6023454180c5018603041aa84db0ea51d562f085f28ea7021c0428da91c8a0c5c0928d488e9b203c264881e8d4b04946ac416382c61a9454b87a68d4b1ea404180850d4a1d340be811909921e0424785d10ea33c9427246a582821ea425380c50182021426a84b3099215fc587849882c7058c3d9808d0ea206a43a681410d4a1d7a3a8c08d018a030404480850f4e0e241b585bb14ea17d20b1c1630f711a9604380850f46364a0b1c1630f1a2a0c553808d0f3e1d4416785cd010602143a9814109521a9464f8d2d0c0a0924125831d1b3e362417d82091b19) (ReplayFast.packedGroup 6 0x20403d80ad178a019c05886e10a8620da058c07d00f60204652807f198201e414880af831a034a056c0ad016202bc040807b07821aac24041538f36094402584150fea10242e8866702a613ba2b3c3f907e6117c25ec37508e9054e3cd82510096199c0bb87f5081201ec03f856b02a602fc36083f3006200741ba81f5197a32fc6548cc3076a3c9c33241538f360944025866702ee1fd4204807b00fe12f430e8153088632fc03d807f198e330c38c80ad0016000403d807f078201c430f8f6b131633120a9c17700fe01ec03e879b0fea102402582510cce12f430e8c9b0f2a105403c83f902a6034c15785668c3b01f403d84010ad20344221823d047e00c40e783ef02b20f8464c8ca7194616ec3b6456987f20fcc018837b0e76090225ec5690f3605dc128807b00fe1fd42048cc3097a007430e83f2897b05dc03d807f19861e6c12887f5081212f430ec443197e187438ccbbf19721be610d85a88c3b02b400083c10c3a01c225ec07b00fe01f464d83f907e612f4017866b86ea047423a46658fc207543b1461d815a02c431384c308b2137c77f45698f36094402586670802105430e82910ad1187620087f5081208f401883f3088615a6040807f0a8620dc30e84f70ad1097e298848082ef1e6c128804b0cca039420a825f0fea1024054807d010201fc33581771b3519ae20480a70036100411e82850812029c02380510441097e3fa8601010201ec03f85730ade098c12f88231b7e1bcc383855d082e141c71746658f36094402584150fea102433580bf07f20fcc00e837506f60f8433280ab0d8b05e423a466b8fea10243338a7f0d8a029a333c4150ccb174437c44158fea020403d807f107610542b5882103aa094c33386650cd61cac36b855d082e0e041c387e50ff6204c38c847108be2a9a38cc4a11d9e2102374c6c5014e02ac05f872507f11b1600e804f0ee60fba360c0bd017e08f401883f2809709443cd87f500fa020403d807f098e012c41d84150ad620840ea82530cce19943358f110dae157425a841710060e0422f8a9e80971e6c12884c70ba201ec03f87650ee2012c36281d309521c6436046c5810201fc03d8cc10ad617443fa86f9081236fc2b380e712f238bc7168a7f008e38a460b83cd0a0e0f8c3f0456780fe02042e885a90af2159a025c79b04a21d942e886f90802012c29fc0bd047a070415f80e90441012e3cd85d104a21be420087710eca15ac00480af010201ec3ba86c90a7e332c3bc81c103ea08f4671804b00b20a445e28cd919ca1ba429186c48a7f01ec04084010d9216841428ce319ca08f429181cf0a7e20da3bcc07b010201f4652819900f2088403385a9088a0a44069477588021fd420480a70036011c028823d050a08823b8c79b04a217443fa86f9081202b40058001016201f4040807b00fe11041f983f9006200741ba837d09761dc464d8d971b32029c0718d9d17da0ed4038861f1ed60ec427b87408ee301f403d8401048208f405e828f0522029c1948ca7194632642de876d8a62151441b47658ba21fd437c840909df1dd42bb847f010201ec03f82330a5214b412984170ad2074c1c084ef0a2d192e32582e28df315cc2b78a7510451b063fa807d010201ec36087750ad61db437987030e0e1cac2ae857f082e12d41c083870eca1d8c22f847109423b3c3bc46c18fea01f4040807b0ae615bc41186f30e061c1c395855d0afe105c25a8381070e201c3f3845f08e21284767884a882b20ec2b7877084a31e6c3608251098e1fd42e8807d010201ec23f87370a521b5c37c8417096a204c1c08803082a21d2360c79b04a21fd436086f9102610542764aab8e1e05ba553c0811d86200a360c529108d105624482510fea127424f84148bdb175c38545e78d82179a20ac08100f61f94420844d0ab210542f686c18e561b0254fc47502120b9a3fdc49d09d91c960ac858884a31fd4128861d0de61df42b9882c8c3b174430e42518ba2020403f8567010201ec03f8ed504a2165c39247f58fea15c43fd47f5905a17445538a9f0aea1fd2553c07f00f6075412985b50ba212a254fc5d114ea1dc23fac7f514eb18743794a538bc23caa50bc4a108e227ce2dd85f08127035c0498fb500e1183e2e385408903120430749f18aaa153c2ac8a5293db0f041e849e793ea15ec4fd49cd87b23c1212bc32d04ae190a31dc3d918b218ec62e43d995ba0f6240cc9f5070e285a32cc5470aaa154c4f9462d93da27344f3458988be0f820afc19902bd161e28080328a230cb41aa4401838e100226ac441097613621d5c1bf040d0d9e2c380d10b1107f613a80e10b322a7a091c2c71db101762988a74807f01a4033803f00ba2ad45f2405d824600fc03483c1078e35e201fc12300ba0eec1e083c7007e3a62090c1770149017640c803f807e2afc09184d5025e0ecc02e8067094a13ac2418c5680bb127c2418aa2807f00fc09183bf07822aac0338ad300ba107c5e4405d95560ecc09183bf0782019c0128015074e2f2456980b9002a2adc053403f82462afc26a8aab007e18b41d583b3004a00540118ad3158a0d9c3018511074e10242ba81fd01b60efc1e0806b00ce01746078c1d02423012288c0db077e0f04035806700ba14446078c53183a301420681208c5b18b401280cb0632180a316c0cb004a)) (q (ReplayFast.packedGroup 6 0x224430881302ce2c9446a83f907de03440678031005e00741bd83750cd616b423a81751629059e3be817110c22c941f787e7126a0fa449f85cf02ce24b23becb25110e21843be488790c22c941f781710fce0fbc1bd85d106ea11d40848aaa90df0754586898090cf174446f8a3d10122602430c45f07c204f439281710bfa2c9446a86030ad6218443388a7127d21862e8816d110e2184437880983aa2022453c5cf114d23562b787f8911b281443f8b2b11bd106622584188f2b163c2d443d3855e08720b8c17107a6199e24f84ec87a7199c0b88b2507f20fbc00e837b06ea11c4250803108862c84569856f03ea03441be8795040e2c8c1fc80d107de00c411e837b019e0fa41a98327058a0f4c58d84f30b9e235440cc1d512f10f4e4a285d1145629541e989888ccf1c940b8845f07c225dc59283f30886199c2f08543160616a2333c45f07c205c4592872512ee0fcc2218b2116522b4c2b783e908be0f8409e8725111a2c6c279845f0b9e23540ea873d0c56192c28682c7103225d44c2866712dd22364a285d111192ca625085f90df20f9a584c10d0cf3174433c488d88fe12a429485a7111a284459688ea8fd3173c3f44aed8742146c59388408f3f075458640a3809e039c05143d388ba1e7a0b8c171164a0fe42218b0702e22c941f7837506f60fe406780d10bfa02241e946c581121ccc01983750d8a10a2507c32d06520a3c11e45ad835219aa1e9c57908ea05d4301856f16290f3e2e6873d1e2211c423a8489021216b417643c387a60f3c1e18e8c8af3033c597417187d2117c39283e1027a1fe42b7856b0ada15e40b8883b10d6249c59588aa82e315e422f87f90ad615bc39285d102e2219444581d509e61cf432582c710e505c62bc87f90ade23ec2bc87f90ada05c42e883e903aa2bb427985d108be1cf4584864a92f31cf4325cf110c560b94594850c82e3117c1f087f90ada15ac2b7813d11d2283c0478987058e043432581708af325e459987f90ad61c942bc888c966725e42e6845f07c21fe42b6856b0ade04f41f48b330af317341f48f4b0af22c1a576c47f09e6023c0ea8aec9667284459588ea95f313f40ef851492f325e4392845f07c2056c57c497988be1c9455f83e102b625e2598c71b14c12be62b68af895ff2bfc4e04af995f206b2595c499011e14bc2ae8b2a8e37173438d873c92f32cbc4bc83f2965f02fc0d64b2d811e2cae20b817116530e04084847482db174424c852f021a05b2593c45f00ab016402a84748fcf15ac3f34b258bfa1ae2591c30d057a087a590c56b0b452c7e7888ae8963b0d4c19348f19bb6120c69c47e99de61fa246ac8e5119a23c433388d4963724ec4a289291296199c48f4b19827a08a41964735858e1c7439a4b178bae0bb230ac1d50c292c561a98f128efb1df41fc4aab94b62aac47b4b13847a0c9a588c5bd0b8e14ea576c2330a5a09545768562961f120c63f4b0d858e2c2e2e8869496130b1c4b94b07857a16a2582c2c70bba111a581c20f0be52c0615e836895ff17a41734afd85360d7a57dc5c70c852be607685aa95ef074c28a4af593062bac4714af1857a14fa577c291064d0d4615f835080a301440554aed8af20a6c2d44aeb83aa2ba616382e0902f0dec40b4aab83aa0712491c1d505cd202640484a8815b023c05648a7914e248c0478aaa95bb17a41724ad78536099a569c4430b452afe233815d07c1199e2258666957307a41334ab589e63f5215bc2b70b552a9e24989f8953f01dc1104a8781123b24238847306ea0444019466b811219ac0194a75819e0d4a4e8c4a508e527362a9855513f125e600e866a92ef00741ba88408e670e8c399495f8e0618ac3f4484188ea03dc08e483b8b9a173c4a1472386661c8a41bc03f0fd520b6016802f0486034413e47f5819a033c3fa4825946a0fa44118a488e7f1b6439f4705827a1c12409c0251025208e2e88166904340542f54813819609f2403cf1d0d59200e2e88a868fcf0df43f347f5848600c413e45d58a9a17523e2c3990f891f9e1ba85128fcb110c2c547e189f21e523cdc4f10a8e2a4237ac2b30de91e562f0853a8f0b04946ae477d88860ad42d4463b939a18ea3bcc33d0eeb1a7c1af47718dae1b8a3b6c5531dad1d9606681b28e9312343a44763875a14ca3a1ca6f08a227ea3a0c5fb0c051c3e387816c8e5700fc3c241c5838a0b9a38cc1e90a351bd60f4826c8de71144413467f8cfe150a370c4e912be05b2364c1c7051a090a355c5cf0d0b13cc3a0467f8522162a336c0f50cd9195606c86548ccf0e1c37a418b80c6062a04ac041012919961e38ad68c930614412461d8a92274229fc56d0b5513be13d864887f710d41fd44d58332135220ac54712ed09760cf867e84a30c1c3a1417780fa02045848b0700fe2bf480e8af920d22c542df85b70ed905962fd85fd02ca00bc7af80cf04fa065c006415385a60c9a056ced504a5012e128879b0fea10242e8804b082a05dc0a980ad09de01ec03f808119821fd42b9825d104632ac37987070aba1a1420b40ad82ee01ec040815300fe33043cd856f0ad602b4068823d038232ac41681d50ef902b60bb8153015a01ec0bb807f0102054c660856f080214fa056c07b010233840568cda816308f414882850b5102b603d807f010233042b784010d92) (ReplayFast.packedGroup 6 0xcb42b485e7117d260622f815906d61cec1fe85e709b525e63998391110d1ea60ea87a892ef1b9c31988fe92e304644b8469f86ba1a7c171494d8cee18f249fc27d08451a560ea869487db05641f6441387e2104a49bc5cf126d0dc6163845d06e124de2b08498925f1324272492185a60c2449046c1920e21047864569871215a436080cf03652446488836a8d43185c350492d820204a2495c1ed0a2d248632182ee923b0b4c1cf80330a2603241a98152923319ac481c05302f923fe22e84c91e1923f62de85f291ef064445fc32d117e0ca2479c57b0e270a742ce44c5898a1c4a44bc1d30d291fae05f84da8fc7113c41347df88820fca3edc9b712051f5e10185408f170bb44c247898ad62b4239fc9b711fd1ce64db88fc8d8b283c00d866b82fa039405345e781821b122eac085003e23c22acc887064d144e28988968917021406080c306a623c21cfc0850052283a0efcd57184e04bc68c416d83be0e541d2848b02da0b4c08c82f1063e0bcc18481e30c86225c0a88abc82db077c1d0839b0bfa122c3d7866b074a0e540b684d312762554420890f1546123c75a846908de0c7c44b839f0bde398a245c1df0cd60e941cd83950742122c1698119063e0bcc0f18897007e1f5c3f187df0fd617543ed44918f161e2444b448b83be0e841cd85fd0cd61ebc1ca83ef070205b424884a509161ce44878eb11d6e15644a7892707e224c22acc5590e7112464958921126a24e449b891311e60fc42eb8491089a179c209466b88be1c940ac836b08821cfa2acc8f70ab219aa487c44f08a2243a245c48b091a24723b8c48d12611ce6492892f129a246c1f8844b0e7112d627187710969077e41281de9223110426d44bd8a8214ec102858a83bf077c25e82d302320bc423a831f05e60c242308463158a3b1a25ec16d1276123c0ef8a1702da17f43d784bd12762104269895512a219ac22884e3174e3c92420c4c9126519ae4878841122112f625e8f068bab0fc453c4513819208f20efc1df02da04640f7c9571d9e3b744ab41df88ee129423a846308c2171418f851302da145c0ef8ec700ce0f8a0efc9570b7612242e68f170e52175454a81df03dd175633585d512951e4643f8191065107be0f78ec88cd707bc3c8866a91ef25342ac891891e7244c2ac89368a2705b42b585130a3617142e384fd09f611d43218111022e04640428799006523c6194832b010e221a468c085010e0caa453c0b7018206ca44bc887006622560aa8a0e911b0b1c33c488785b20b6c019487f82fa03940d94841889e210243dc97d12e6264c26484b090830fc439c416d82da209622f8813952e1c940ac836b08821b1426d473f87421bde1ba83f2873f17f416c84fd0b9505b61cf85fd02da1bdc50187af1472113c24785d1104d1bde247873f0ba212642d286f70f8b1cdc36b873d0c661324761845d07e23c344ba4743841617ca37bca6f143a113c37b473f8bfa1eba0b6c16d1e0d1ce6264873f1d851bde26484e289ab12844b3439f8ba217f45248a27073e0e041d0839b140e279423f83f10a52104c22687af14990e7e5248a2702da17442fe845d0f5e293426a8a0708fe12a439b83f10a5a17fc36b84b7073e04f452184f90a2e074c32182c505c11ba62dd84690be113662dd846b0be113562b8842709b205e426a44d98a262bec28d44d58ae22ac20b6c08902da110426a84d90d8b03340cf8f1282db0b7c0b643cf8ae21f120b6c3cf0e4a05b42e8816707d21ba425e83f908861f8423f87370a5a1b5c36246e9879e1c942e883e90e6e1b5c7618a3b0e7225fa362c6c5073e3b0c51746c59d8628e21e7c167079e05b225ec5ad0b8a1b121e7c3e90ba211fc2968725149a0e7c1e78a4309f217843f0854108860a542c543cf8ba212a42ff85fd079e180c163857105c60fbc084837b09790f3e2fe86030ae20fbc1bd8375079e260a172c2c704a7174439e847f1e2208cc172825301162a72176c5d905d919360e985168c7313e428b44199e320d7a0b6c8250e4a117c1f0813d0ba2059c1f484190c9a0e04374816d10f618e444a46e988361fe2326c82508be11d408483e1027a19342e8870e8c9b209439288968833193420c88250e4a117c1f0813d0ba2059c1f48a4511be291c51e887f111a1fcc0ea89e30aaa1ba41c08ac70dee17fc08682e68dd3117c3f989e30e4a0f840ad8abf08ea2104593804902561ba46f28ddd079a300a374c8f10dd20f341da8bfe8dd334ec2418dde8c9b059c412872508be0f8409e88130dd20e041d0839b143a23dc44b8743021a1932374c167104a1c9422f83e11026056c55f825b0dd2287453788f7112e113c047812b19ce324c2418cdc84b717f412d4861849a0b9a409c13d08be17441f4888d0ae22bb220cc167104a1c9422f83e1027a0fa420c8a49079e0e0440985d10e7a126431588610c72282c4688553158d21862ae852f143223cc596889490270e041cb87e714b623dc0ea8ef48833059c412872508be0f8409e85d107d2204c446886107020e6c20c86391439106650c88f3112a10644fb4861904a117c1e7481388be0e841e747e78fce154c2ac89e88fcf295c2ab89f68efb17443a446a9853a075435446c5874211d42b888130b8e13f41be8a0f04fa03dc06786c502c119ae0ef8ec88b5b0e842b8851282cf))))) (q (q (q (q (ReplayFast.packedGroup 6 0x464178830700490e7e2a58a66804b1a542fe816305a60464179864302a20bc4342839f0616082c3d2802508c211d433185e30a86160c2c287208d2b17f4301857705a60464179864302a21a141cf895f0d2a00943d2469583ba185452245e7948a0bba271c5cf0e7a3c4450c88fa89b315ec3b144b182a2179a24dc5e1046112460d4816285db02fc26e4171834622fa0b1c1710f8a058c0b6c5cd0e91058e0b6817102c62982129c97908e905c6176817105a6094c49a886f11bd094e176817105b60b6416285c904a612c4244847308e2042408b83810922133c3b4876b0066126c1c688c8892305c42e484b1091211cc08b847104a60bb416982d90922126c1c68912896312c412982ed0f15094e0b182ed02e20b4c49c85c911c60b1412944b185da05c4169893a85db05c416d82d90b92058c25882ed091211cc2388117091a210c41f8033092e0e344fc42ed82e212c426c84e3058a173c25485ff05c207541764561896623d2271c4d90962058c47a81710b9212ca26cc4b102e20b4c0b1894f112a2402267c1d515ba2702258c69502e20b4c26c84e30962228c24685608963138c26c817105a6058c267848d09611a563be84d88c97173c34a44e3942205c2129c4f304a513662798171058a17242e781631026136445d88d9096f177c25b44d982c6173c0b882c505a613cc2e48813103224142ef8931096f132422e871d0c95094e2e7881882e3138c129817102da219a0b8c4d909c6094c27988250b9e05c446b88b308ba125439a417189b213cc41284e305be094c0ea84d3096e175c76b876d0aae29340b889e48b0f13fc2c344d984a6058c4128a2509c613cc22e84d88b6b14043eb44e38b6a125427146159d920e4423a45b58dfa138e12981630f9e24e2129c253091a138a176c2ed116d138e2718b1704a5138e129848d0f1e254427182530f1e12c22b0c89f099211743938eca8963175c2e784c908ba1c2c25885530e722c943ed41718ada05c436344e389c61df4129450d8f4e2702271c2530f1e058c41288a3099f1dc430a44b38b9e07541b8c73d0c563c4417382e1021216c4172c50d08e9094e27181630f1e1584172813d04a50b9625385cf05ca117425942e58b5e1d82129c1630f1e138c2b085cf065a08a417284f304a607541b888ba85cb23d4172899284a71584253816309e6173c39e8737156a3c44267856504a62ba445d42538b9e12a42da873d1e22094c12785b3058e165443d8b25136d15860b185cf120a1264264845d0ac1138e0b1878f104a2364519893103aa25f427985cf09c61cf23c7c11905e20c1c3c747a583ba07ac48e478f82320bcc321813d0f9e1e3c3e7848d02320bcc32181590d0a0e7c0b181dd03d61e942ec8a551002291a52ac1190bd61ca437782f30c8605440e9868513820e0423a846112391e963d28a468f9f046417883070b9e046417981eb03ba058c342839f148e0e7c01287cf0a260c9c1988f1a948f07ac0ee8a451d9211d4239838d094929160ee81eb00651b063608642947b0d4c14b82930a8528664ab8aeb133528462e488128e7f15b421446158b9e185439f49b792a62bac4cb495f822a07ac179492192be278a39ac5d90e691d862e784b309e61d8451944b38e7a1264490857f096625f226cc5cf1306136457a4971857e16a237ec5d70b9e1bf2393cf0d0d9e1c9a44ac5cf136d1a3e2bb86028ac3158478641638d1e058c3e2c16d14811a3e347816314911b060ba82f0896f173c5138a0708ba1cdc1f886d7096d1a3e0b186c1104a289c34788e48d0b00b444a44b7896e2c64342468f89e6173c4c2868f12751b0616989708d1f0754163845d0bbe1a3c57444d98bbe0b1c3474403891217c20b1c16d0806058c26c8a2b128a262422e84c90ba23c5c325c6d11e19138e16385cf1242116c32542e583aa0b92201c6c10b9e17f426c84030d723c5c39e86d11422138c2e787c489c723fc4ca44038b9e3c5c23f873d0da21b9426b8a1108ba13242478f0d09c622f44cc845103aa25bc20a84031321284646d897f03aa2c7a490c2c70bbe18da26cc4d902b2204c2dd85c906520d8c2f946c18b9e2484412893308ba3c5c36886c09243136416983091439058e26c816d061224844f4815909a628ac0b1898893d303f4094802d0ad30b6c50744d982da15a426c89e91456284452d83f112b313244ac49e993d228642b485cf11b624cc0ea84a90bfe2ba44bf4a1993d228624acc48f12b23b0a4f4c5cf13d1287608c82f093d313244f44a1985a6173c2b48499091e1904185897f05e204940848136942f123c3f148eb861617d2420cf170dbf1a7421844d989b204f42fe86b90ad205b442089cf14be23ac51584b30dbe1824218450d870214324f4c48f0ea1210626c85cf027a17f435c8569142e27a44204a1791b6282e2478a77096527a678b87370d3a1b5c21884b3147121063b089c884a70754129469f8b9e3c5a26cc16d1082136416988a713d2042434f83311e26281605e876493ef269c110484189b20b4c45389e902120b142b48679091e21024f4c9e910fd21062e788410ea127a606681911e251366507832d0bfa1ae426c88bf047202ec16184010036190c3f98a9e93c713cc2b244d989b21e4234fc945139e2624163869e930317f453d8a0e8ad3260440985c902b2) (ReplayFast.packedGroup 6 0x10f412f48b78522090a459ce8906663c8a458c8a31c123a7c2988eb29147228c70285211c15228e29285231d41227e414877b03aa1e5a44bc0370ca9225614b858a911f00b408e487f872a15da43dc02b074d21de245811c90df31242568c4290cf33d469284831a4121862538160908b092413882a090870e9c017811c907f0c242fc483b803220ea0cec19d1f5d20ee01783a6904b00c401782dd0cc5207643b8555111d2066074818f03651fc607481b28fdf0dd43ef47c98ade099a216c42d08a91e6602c81f48e730c2c0f6873191fa0bba397c0e9035d174e2e888968b4b3b24238431d9fda0c7226dc0590df9135602f9070899f0a6c39c433b81ba01c200ac5d3002a215c250876c802b20740348067002a0cec24781de8677005440e80c70172123c0d9830d10ae0cec39785a50fe2133a00ac4d50042005408487990fde047426d85f110ad136e06580c709b620742eb873106761f2439787250b4a133e26784e48fdf123c40e44d589aa2b122e9c16d103907e60fc853489ab20742e9803f10ae13543f7481380d601a46b28d3f0a62357a406c06b00ce0af4112480180d212546ab46218c4201c23ffc5cb08d60bca3edc5731582146238cc5730e31025606c80948faf174441d46c78bfa1b1a091c5d102451f3e3ba84048f8b3c5c39e869d1e2221841af47b183d22b423d3c04900ed143e0e9850e8f4b0a2c509478f819a033c2c542bf8ad60afc0f68776884f020c04484268f1b0214044836a8f170abc2c285a88efb15ac3d845d58182030c1a985d48eef211428a40a781c6029a28dc0d715190afe2b585ab0ad60afc28d8ad0857f15ac15f851b842e08541418602857f0abc15f82bd0ad6146c28a83a509fa081c187807704451dc606084da8a7314e42e5476d807e1fba286c3a50a191dae0c6834e8d6b1ad44ed476580660554478424f8456093a3b1c7ff0ac90a9e7ff82a68ec30e842144735810a021c19647339c261e346dc46fd81121bf21f7c333120d055e0ab83ee850b0a1411f47278eca163a38ec1c104811c2e16982f08dfb0dd4019431b86362992147c28f04851aa635488aa8d8f00c401685fb069e3d6406786c586320032176c0bb05d91b0614b858e829f053c0c781068d4f1a9c47d46b593860ccc4cd46a9921208ac4a746a794e208ac4e14685877e0f5c610410f821e00ca32fc2d505ae00ca286c3950a1915865f584831895152614a82068a1b04642864513832621fa286c65f05e60b5401944e382320bd2267c81d09922032258cec900660444239449193fe112c510448b81f203ec2e5440385920b1c4ae43ef88ce0f821e9c9250896246a1b8c3470d69094e36082ee804b124412984950049094e12984e3004a12240b184030b7616f41448472813b230404e43238b9211c2129c02509120b4c0b181a3051222fc179815904a6034426e84ec84a70d4c11cc6ff02a5009624886fd004905c62a48553128d02761cb868708ee1184276817b1de2108a012c025013a094c59281710b920b142de82d908e611c40848117070217c40fa830f1ba61ddc3858a871cc208e419188f503aa253a191c3f11262133c46c423982b20daa0b8c253013a00940b889570ec6058c59282390d0a068c0958289061e11cc23b8dd308c201641f783a703ea1fec0e084dd088a1c7217ec28902c50b6e2dd84708473058c22f8159141e00c411c4289834605d445f42538bfa009404e82530d1e0b6c187828885b7172423886870e660e4441b848b110d0a260b189e91aae068c0d388bf02ea11dc68c83a3072e01dc0978c2684a702740b185fd0c0615dc0b885c905b20b6c23984710e660e445188ef709da12c40ba86a682e302740b8817515b508e639288b106d502760b1849f004a08e42e482c5013a11d41c089570ec614342b0409d84a608e416c802502c6127c187849d013a045c0fa81751fc20cac20083d30479094e11c82d90b9200940b1849f061e0274592849d0ed20c8c0d1835305120a4c3b081171fc20bf211cc02502c6127424f809d164a08e436289570ec629c41298327061e27a40d384eb06e2006c058437180ee0dc40fa8dd51a6e120c6e743718382341469b812f17f9094e0ac8151061e1da4192835301a20a2414b829307f21b1c4ea8224847308e40ba8328847300940b1849f061e127439a88f6813b17f4347837102c6127c24e809d106e094a04ec6a9064e0ca40ac8239003600741d1809d047a034449f4239804a058c24f86a9061e127442b832708020dc418f81a71df61c9c23a83910472144a393c30f08023b2411cc1c104720b0c10e437188d6058c24f802506e11aa60b1849f093a1c9c2e48323106e1da435482530ec31d840be4769817a02ec1a946a9804a1c9c08b8163093a069c03b86a88e930a4c10e46a988de127c19886a9061e171c2de849d03460d4c14b82930a8a1d221b8c95706e21d8e0ea88fa86e3173c1b8473582a21cd23b0ca7f08e91d265398a0114d615ec3e046a991ea253c4c98a6d0d52275a39cc1d3043905c60b881628e4f058c24f849d004a1c9c0a8830f0e6b0d4c05e828905261a52393c1630c86283c19681a7003608e420082c3153d1c761878d571cd63984710855f024a264a385c8d303aa249a363cdb91bb2157c6e842538b920c7c1294695844a275410f402585a6)) (q (ReplayFast.packedGroup 6 0x3041ab834b01ae03143d9833301b601e429281251abd036e00f800f00da030405b81ed1052151c2a5884d0fda15640d940c58186030432e834b0052081c0628089010e02141858223151e079416185f3030a13742c788b101b637fc256816b0ecd035e06180c1003e19741ab834b037600a4103800f00da20cc3d6830b0666088c06b81e50ede08ac41841bb803e216c095c30b0ea9035e0418087197600dc06b8089010e389c3758e2481e308ac459401f801e03c43cb87b30182009c00b812b003e1d6c08e810d074e02341b1812519dd007e00780f106b20c3c3e887b30182009c09581bb003d0f460978d12803f007c0158017010a23c43e38333024a35320ddc7970f660b1c198831f021206ec171435982d2003c07887b30182009c095806d0186020c043802906ae02341b18365044a081c28e83591c3a38c466882710492225a1acc00f0112020c0928d530a363232161cdab0a4a363a0ddc5df024a1982078c0f10056005c2ea81bb0be217840c287cb0faa0b0c19987b88587030c014820700da1ee43ce8849101e20e42e8835909ee117458241bb818202dc24f81b281e70f1c1e840f18186030404380851e5603c4046407980be02240418079010e02146f68d8f196637f469f8dfb1b6a06ec06b803701e60f1c1b7862082d71ef4115880481b7036c29185211bdd036e71585251be5003e00780db0b5e216a06dc00f01b605ac0418087010a0b0c2b986f503d2086c2e385b9065a1a32161c2170436030c05b8511058615ac28a85c70b72191c346c5f3018603041a58029040e1ecc3e887c710660ccc464464781860304043808506a60cba307c5d11dc11446043808502820cb447e885a81b7030c0608087010a036c30785110b7a3cac42d460f818603041a944ef89de183c5de82471781183e124824b17f5036e06d800e82d720e406180c50b1e00a4103816b122516be06280c30fc2157c2b5858a82d714940b5455f89f217842a0874315a1036e2af85af0f72183c06d877e8c1f0ccc4248083010e08ac7448cbb1c2a1a341268f111b762ba40f6879c8b5f23443e5455f8faa020c04388d10e9e050206dc083010e1d3a046c08d0f19003e00780db10b50fde06180c102820d2a1c4c5bd0c1d036e06d8017016e01dc06280c301820e242f98ee90bc2163c58387f08713005c05b80770712036a1d3c0b7018206b21c4c4a10b5e1be20c2c089010a16ec1b540db830a178406d41859e56030405b801700ee08c43f840db9072214c2a3882e801f003c1c480c3018206140b58525106620c406d88d11e560d4a06dc0c301820d5406d4189818603142c7416b818603142c780c30052081c0448c0d010e05ac6088521106106162de80c30182021c04285111092036e54180c30052081c06280870b1e036c0b58525107105ae604855f1821036e0618029040e02246198be3181a228c17d87ac801f030c0608087010a003c06d80f18b7a144206dc00f01860304043808501b603c429d40db81b60314061858a81e3171c28840db81e21d7c06d800f0712030c0608017005228f41aa87870cba294c44f81f50906300a078c00f018603040448087010a0dac2e4851081b71edc541851d07120224041808517ae2eec5f48be3095a10ec0c2836f01b60fdc35d86bd1f7e191c1d880f108f20ee45e58be708de2f7a06dcbe901122f8c0428bd7095a036c3c0880a81b717840448be301062eec01580170812103c5ef8f29074d003e28e83890112020c03c8087010a216c54187710f6e06240b58bbb17b22fa45f1827b08760dbc5f2806501b6003a3dbca970ebd05ae3aa8a830ee214740418027010e02142418bc717ea306418b827b0f6e1abc7e78f73133e26ac601816902d63bbc5e947b7811231441b7843507620efc62b47718ee22f742418c388ee3178450a80c50ee11e3646886fb0281023604380850656023232ec087010a1eda277cbbf17f20934609438990de13bc1c4865d0f1a1d7e06280c109b9197606180c1010e02142e48511010a2fc40438c1518620cbc32e4389810a2fc404483888cbb0c5c3e344ef8bc217cc2f08a5306161d7c28e808517e2021c60a80c30182005c0148c0b0a8206f456685c70cb63f3c4838bff03ea091419684ef0cb9241e0438c15037a02145f880831786030c060824b15c213bc188865c8ebf0304013812b17c2021c60a8083041e082c60d826517fe091c092875e90df246c48345598056005c21283e70ab20f8a1c4c38910de202a48dc0c5018600a42c78207122731342918c0a920f0304013812b17c204943d645af818a030c189858e85bb00c401782dc85cb116c2d782e484cf07941334899859a042c171454d81d227520b8c171127a15344a0469b8b620b821acc6750d362ba454c8358912322442a388988b471e942d149019bf2356c17d8e4691eb0c1c58048e3861a1bea1adc3331d120d6c1148ad689730ccc770437b86f612e413e415f86d6057c1a148df846e0cb234cc01b0d3102ae02780aa83d307a42b9851491b30e8423847a5888a1e9226cc54f09b1156624e83a685970b2c1714023806200a4011801b0ab1029e02380a68d8b1b141ba800c91af015c23847b18ae61ec227ac44511290e161268011000e196c7ee84ab012a076427a83851521232672085251be90ffe1ff837e84bf) (ReplayFast.packedGroup 6 0x8ec12283571e7631ba03ecc7704de319401c8c6b05f6051c0ff8c8300fa05fc0598039095e31aa0ffc03918d631dc0598531095e052e0fe8c7f0086319c017808118f211040a5414783fa31fc0218c67005e03440a38081037b31e40a5c4bb04f9051e01c8c6b04de319403080b3145a3fdc0a38c830522101c636414798ee02cc29881fe807307f463f8147051a31b414a8c8300fe02cc1438c6f09c209bc6328061052631cc0c382f90072052c068860b09b9052e0218c6718ee129c25d83fb18f1051e0218c67020a040c0168aa5029631ec0a38bb918ee10b40b6414b88ce320a0a3c22f18ed03be222814280fb010c633802f005a01fc0408c6d18f2110c121815d04f9010e63b826f18ca2c3c63b8613008631cc013814b18de06f4010860b09c20cec069826f18ca060403e8061016603bc8138f7306aa0c440a684a705d9010e0a58c6f028e31ac1378c6505f6010a0a5c14b19060084013860b0516298c19dc14b190609bc6328c77088a2c3a0fecc7703f709bc2418c64808706f4270802d03f60cec02181fd18d907ee3098c76837b13840a58c83028e31ac1378c65030231dc05980ef005e034414b829118e631b417d8317037a0cec0a68435094e09f463c414b84f209bc632812518ee10f41378c65030202cc03e814718d614c42574147805a051c0a584e118de0a1c103414b828e052c1378c65030201f463b80b303f6320c638821319022ee4290834083f7051c0168548829731dc016843d0a92320a0a3c1fb1901010e63b826f18ca01f40c080ef016611f463e848318fe01844628043204e3dcc19f814b028d0cee63b826f18ca01f40c080ef016611f463e848318fe01844628043204e3dcc35b8437029705a41ab814a83f731dc30982790a3a09bc632818100fa31dc0598c7104260d045dc4005867600140fd436f87ae3202151c42d18d506f63228ff7037a09ee17d81fa84f3037c63d426f8c163eba0fec311048502ce0fe80b3190609dc22c40b383fa09bc016820704f231dc2218c7906de111463f8c7b03fa02cc077802f003200840138aa50a3a32041df83b10d5e3dcc13d8311110e1924155810518cd09ee137802d0c16090c636827b06aa31ca13cc1fd04de0084013802d0c16034c13c824318da0a8c3234279804e09bc01081fd005e00640168aa5110e09e4233c207055714dc29c42798c1604042338c6518ee120c26e8c7e83fb09bc0108027005a182c635828104e609e46418c6f18da07f411e82ab0b1507f6635827f18e609bc30583550502320c2218c7918ee0dbc2228c7f18f609e4636827f18e602cc0778311064a319c32486451f7e156c0fe463f8a3a18fc63b44d588fa319423c819d18fd037e06f84d48c1731dc305818f18c9182e0c98b0e8b03073412144e181ba13560328bb888b331bc216c20f18e10d8606f84d4845f08442c08c6e80cb01941098c7080cb31dc0328c7d09c231fc0da8c7506c231ac640800f01d214941dc836d08760ec43598fbf1e9a1b2c5668c6d05221164632822f088631ec63c860b18de03842cc842c88b3019463e84e1161d01966408c7b00ca31da1b0cc8118f6116463b42a3854603a45dc42a398ee320406a803b078e01c431280ed1f2231bc13882470546166463d425d86c20972323cc71041631a2311c42f18ed188633189a089c3019c07481b5032631d463b8c7b06da10bc1da8c81001e116422280d304de0a4414a8c6d0cae31aa0fec3b102ff1494640413f81be01c2032c00f01d2156c033842f00ca04fc005801106de31e422c84430c461494635829501a605fc0c9819118fe31cc27081fd0c41188e0748067085e11f423c8c6518fe063c07e87fd0f4a1ac4633829518de31cc0c18c6b01c22a4a09fc13f08b3320c0038620827f03a42ad842f027e0ec4292847d08f231ac6328c7f052a063c22287fc827f003c074855b00ce10bc3598fbf1e9a1b2c311860b18de04fc22c46239f7e1b2c2ad842f088a31fc27084590c4331bc305c21b18e11166070859908b104fe2708c7f0326034c1378291052a31b463581bd0a4a04fa2c0c0071901156e1e083bd076a2ee463e81b518e90dee220837a898301fc572425f81c20a041e0825e800f14841df82770b2e10bc00383b10d6613042c040078b2e09dc290842f000e1c342c040078022001c2cb827701c2156c15182450a420efc3118ff700e204fc5dc8c6b041a31a4123840118d9156e29082770b2e10bc337860b0b0105b6637827701c20f0412f8c6b02da12fe1058c7082db31bc64085210782165c21780e118d200ec03886250c4e12fc261855b02da1162309c42f18f5099e2b782b504cd17564e989b9066626422d7c989139e0ccc4d94559918e22f419988c28a370eac11345158a2a092c1238c8a8a2b321c1248d348a2314446db82751b751446138827b1b8910b6205842c884f0cb40cb832686b304343bc434b809a01da18fc3c1076a3102161c3cb1d45088e15e82268377046418f4185889e13a20b5c29d116505062b883a1084d036e24e8472801f036c3948ecf001d036e309800e8187030c06083550119031632e814080f3092c1248d0280db00ac00b85d4803f173c7a5400f803e19743e5801f01ae06ec007806d00f21f4406287cc81af19743d140798376030c0148207003e1974541800f00da))) (q (q (ReplayFast.packedGroup 6 0x56077803f0366005441b830b09a9005601f8247002a0c2c21fc1b310ad091e0d980ef0946215a0d9c0ef091226f43da40ef95661db2063ce8b1c06149473f40b9887e358a03ec0a101dd01a62eb8246807f01a401f807d093a005203ec06707ce00fa034c03f018e02e40348067036606b424e811900f900fe2708381098220dc01f87d3018e02e40d687a109d61cac24a84ce89d7046423a85c905e1138601f87a1098220dc3e984e109d61224237803f099e1cac38587230f75133e2ec85eb0e5219dc0358067058e0b84267882089d700fc3d081250982200441b44e1807e1e8406480c700d637dc0348d4f05f60d4c71f44db8946005226ac49f0029130606380b90eda3ba40d944bf866201ac0348900897715ec2cd44af887e3582255c4f10a8e142202bc057120512362e7879a8903117c18a431f863e2b5462c447d82163a2a18fc9ed063e312a082c1050cd511ee2dd84a10e2102be3f38a59139a29b2042c085015d0b0e1dc82c288f33a6c75583b51d6d119e2b785aa88b3127423b44579d9211d221fc43f090611ec73c443f9cf611f474241078b8a041a0efc75903be32442088d74887b15d4214443b832613b221bc56118bd0f461e88c1e8493370465682491b8d01e603c8000886b29ac539854714c110b62e4846108c6291438f442188f211ec6af419983321104797802f0631101e06781ac87f7118c08e43f583a61efa1f7c01710f50ec60418264804f009c08e439f83b6079c019439987de242a083c1070b0d0e162de85c30b9216021b7c5c70b7a170c2e481cd0d9222dc29e43618bbe266a13fc8d11e2509ee13f827a863f0efc18f434181b22112012c5050049027624e809c867f2b0c301425385a6094a06ec0dd0dd5065600c866c8243146c11240e581ca0482048c0d9032a024219dc1170222161a190c39908410c46199810085f30a8c0b142ed8fe616ec79442cf89921e4c36c86e5091e1392166c56d0e81025e0c9809682030b3c40d40f581ea040423942b7888a162a151c5750ff10a5e24f89668523173c78d428d8ae60acc55c428b84e60bfc193410b94d629cc2bd8a7080c706e4031824d008201ec32d83851fba12ac21f809903ae0b340858678850f168c2d541c183821454644428181da06ca13cc12502d909ce149820684df065c1a9425f86120bbc2de85f484bb127c2fc4257821a2232125c5d9048f1734473422f8ba211fc25484d70bfe08ba11dc1d50dde19dc117c69b0a15017e030805f02710826500848d13c907fe2aa8553140107f622286c081bf037c2818f0f003604720fdc4f10bb6115a0efc7591acd070604585151a6609346a041bf817a1b0a0dec3331389062e13f8360816b02d43608326830f03dc0b040a5809e02920bfc8fd05e105b60868137129a0cf20a5c1251309001e00389f10296155c2a88a50829727c452e850513e20e7a0a3c56f056d04fe28b85c705e504d61d1847481df15d413640df805e007408e4009801233346578247198902ce0598eb90b2a38e2059c5930b2e38ea03ec1df00fa33bc09a8bda80fb04cc0988bcc80df08ac1d68e1c80cb3604630812f1a4d01762bd854f0b35010e1cb847680730e0428740218c2a00ca008c29714d1002e03383dd096100260048e1b0496372a004c24d0492370a003c62d0c3a19644fe40018002001c0768c6f04ee320c1378c6518ee13542418c7d01de31fa000c0070002188c4da400585a60bca000c001000e31c41b187688003001c00080ed18dd000600380d500ca2ee402f826f18ca31cc0c38001145a3fdc306861f001231ac17d800518f601bc01c400984de3194639818700ca2ee402f800701aa0004306861f001631d40048035007631a40df8007017a02e40328bb90042081c28e86fd18f231dc3278c80801309bc6328c73030e01945dc805f000e0354000860d0c3e010c4da400198e609bc63280070172008403f8081001231b463c800118d2070426d8c750016187c7ba827b097e31aa005c00700ca2ee400889b480030a6c03281d30442001c4da8065177201fc636800b0002035417f8c8107ae01c430f8f6b0c7d010e0328bb90073001c06a836f00e1001e0038c76802300f41e6813e800f31ec008800718d609cc0328bb909c20f04217817f0901001e008829b00ca2ee40038295190631ec0b68c76800f31ec03580110c16320400780d318ee001c01c401198de320415180110a4a31da008c0651772010c034806b18ca09e46358c77078e01743d582fb18e631c410a8c69007601c430f801100fa320a02ecc7100860174035854318ee01a4632807d84ba2c3a02ec065177201ac6358c7704f231cc13f861300b9010e1518043190601945dc828104f231dc21e805d878e1202021c00f00ca2ee4305828b18f6034c06f842b0886111463b8c7918fe41ec04086b31f7e3d34375803b18d20824635818b159a31cc636823b064a0c8412b4039990611140fd8c7e80233dd47b5805d0022262a010c02f18ee010c6338021085610ec21a81bd18fd008613c8c7704de319423e8c7d007231ac0fe8c7f0042009c03e818718e6019427580ef1772320c0598c7b04be31bc5098365107902ce068814280fb052c01c8c6b00fa31cc63b817f007231ac0218c6704de319403080b3005a13043288c6d03720c941fa897b18d2) (ReplayFast.packedGroup 6 0x12fc77f8191035e02dc23085a908e6163c175841c815f1604037c5f7015e01bc10481ed000e31741ec82388bef02bc2fb85e58e3618ec5004209892608220f1c1e3072a1882057c4a500df17941ab806f015d08e6104836704723afa310c50f0c41197e10883888c8b03cc24a45a386121cc22c0c7550755158621483f8897f02f406681ae884b278426489e4863f09cc1b440f381e60c7a1ffc5a306d10cfe539855514c10ce64ea807702360bd211fc46f031f0e442c0413588c211c42398391022604d425f406f867201bc0c7423993ce27fa0c7c33914a60d9c4ff89e7061210946ae80971cda120c72e406f861217e40378a5306ce0c242128a530be616f417782f103d611bc77d856081db0cfc526406f843a294c184823906d203b415681af0c8a08fc0c7806e8473087439c8a53061217cc06b865f0b7616dc2de85b91df21c2c321823903ba11bc2e681870c060ffc2bb465f9e8a109403746218b9a0bc2037c06f024a350c6a883ad0c4101be4b1898d00de22e2310cfad11d915ee09289868ac31f042b0857b024a26422b0cd5b1a9e0ee46a844cf824a260a19fc4c9147109460688fea815f27640578a71099e0c2425084251aae04944ca40af93b202bc5538489107d02be4ec833f060e27e45368251015e264c212856084a309445ba86030ae2286c2268e64867f29bc184833f0eaa0d9c4f384250f0a25b22d2c6210b490cfe18484250672025c19f8b7115c6120c5b4433f8de6292219cc30904b907c66ae8d550b2e352a00ac7db03e20052181c45d067d049e19c81270605196e16c8237065a109c0c34581826a0bc201cc03909c5059e77881668a6f045c08885368afb04244e8442d88a212ea0fcc43b035906ce21681b2829f13dc2be81f8807f07b401f40ff82523ebc07f814e826b172409a4569837615a2286c5fd0b010d862eb8360807f14340dd803e8c9f06ec32740479f8600640b285fd0bf6011c024855a831717443e2403b8076062a005c04d001507ee2e781fa867f1744582431986320cfa035c5db00d516967288e5b076a3992212c25902520b5c178421d860e1d3408d85a505660874364842488cb109c232450d837614321c2c427163908764b081e5043a269c03b8757017a0e1230fc8b70a8510960f2861f0ead0a1e2b68425050d19662458782883b3bfc0d780e9083a0892142c285043d00e601c84ea89f7173428582f4826b0b542e681350a1d118618385c908c6118425f448b873a0e342e684d901b5041630085cb09160412232ca3d064d0e2e101865883e713fc1c5846507fd00fe08c803f08ea07cc27d438f8b8e0b5416b838f125503d607a81288cb308dc0e8439387261362305c5710c150e4e11b83928caf35340998c1e8ca30e5c2144569860e193a0aec15d0ad10eae15e8227044a0eac14983688c9f046427582f10c930e741c6850e8c8f271c19989a8822b160c26d4067822a07ac0ee8066822b0bbc17a81150a1d019e033850f05e10d5658081910f160d52137c2d31df2191413786428c8b0b4c77c86ff064d18fe066823d02a70d240a9462d8ade099c0f282b505fe27dc13644fb83c61362128c00f09f609447988623872a0b542e640f381e6199456c8c3c8c431a1461283c71cad187e4d382268c3b1324515419782a6190c0cb8a3c847303341a482388c3302f4102869489f707b427d46158a2e171423844fb801e04fe28b813f09f613f42e646138fbe059a305c3a112b623621a8c351044117d61c684b081bf037c43b415f88be057a05dc0bb0fd517ae2fd845f0b9510762d4841d0555173608d85cc8bcf235c2394287850e13b2233c2b508cd17660d580d28b9b044c01945a585a60c1c4b04495892a28022d1c1910e2e06ba216c1bb0859092e08c81bb049512564b78495137907fe0ff8a00849710b423941ff92de092c4f781ff13fd06f62cd89690b3606f44ce459b934a0ccc4b74241839a09022c6c5cf1521161e41d80148b030ebc0b14279891e09e22b0c1251ab510462708264881f1364239440d881e1044206840b199d1046725841119a5103e66a8e5f081e39322adc76b02f9130608c84c108ee11cc02c87f68aaf1a2c080455186661526544810088af2bf403e439384062a12073c2bb072502a607380a8802b005422b4085802a0212083c015020d10b600a842c873f00541cf433b802a0cea143c015050d0d4600a83508a7b00542c34539802a1882008c0150021008600a80208a6f00543964393802a0e4a28dc0150b49145600a876486e300541b844b1802a12c2287c0150cbd143600a850c8a1700545224509802a221a282c01511e10e3e00a838e8a0700543ee44e1802a1bc226dc0150e410ac600a82b081a700540694033802a00ca26cc0151d91135639e8f1115d2074c03e829b083108be0ea822e84d715d4050826a897f00542f3443f88621a84389410f8c3213a2065c18d02ea06b2064c015010600cc764839108e1019e00a8115021d005600a843f061a10fc00a876d00ce136c4b340678f6a049421f80150eaa032c0648835101a1ce403388510b1a20ac1b28547097e204a267c48912cd01ae27b84d880cf00540358067060e0892123c24705e100fe08c803e89830464123871e864315c419042478b9211ca0d9c11908e903be50a849f159d00fe38f85c908e9)) (q (ReplayFast.packedGroup 6 0x4044e140ed871a1732031c5e30cc500e6015830b031e001c044871b06ce00e408582d3176a065463189a7043608641098ce91c7a00146f48e1101da01240dc80631b0601dc13d876903590656044818f00560c2c01c82d30e3628040858367000e065474e821d037611bc0028d2903ca190c07e812f1b0508761ea8eba832b1c6c0858367079a3aea0c7c02b031e0864109819507120bca0cac04900ee1b742a1418f80560c2c044818f03ca0874002834d092a1c6c0ca421d82320224015830b0e3628040c781e501e608fc17985bd0b8e2c4425e86dd080d063e38d802b06160224500821d047e063c1a681958d6a06520c7c02b01120b4c00281dd0416063c123c0d1005e2c4a11fc46f0c750876015830b0c89065e0e0812f09dd065619f8246831f19fc0cb417f824a266a0a9c71b0d6904ae03a83dd03f101be38d88fb0e3629c44e189db155a266a01cc3670e360d3401c4069936208ac47440398d6a06b2015c069007200ac46a82528057022401c871b069a01bc01586b90b6e17cc35a82a5042e14fa015c0690c9e0224015806900de07b40f2815304ba0d3438d86b5023213ac26081b5043901be2718068807300e4169870b00d20224144802a807300e4037817e807300e41b380890e360d341394039805601a4044803905a60a2438540af81a22254577403980722874034403980de0bd40958389041a00e2037c11900d1019e38d899a8073022438d86b505ae04a41a6821c805701a401582d312c2058a017c0d114e900ae034808900ce0c240c7802b12c2099c1b7862c80570224034818f00de0afc24a824b0e361ad4015834d09d60ddc1bc802f023211cc11f82f112320b1409e8a611386173c01c854b063623ba017c02f0a862c4429d82ef032a083409480ae8073270c01c831d0dd9063e03482d5031e0baa0a1c83d02850c263278068860f148c2908dfa85ab01a401f806901120d3416a800d02321d3434742eb89d601a216ac2d500d1019e453806685ab0dd4275424b8112092c2f985e1029220f439342c3935e272c1998984854f1c6c4ed424b80d2092c034864f094909be15383c304de3a641de8e92854f11e41618e95077e3a3a137c3c9076e3a9a123cc3b1d060f0473e41ad800e11f209ac71b14d5030603983e2815f195c7214069815e01a40ee81eb04be09bc060849d048e022409a8075035909be26c8658826b12741d385cd071a0f92034c0af05de04d477c80890b7a23ac1a683230c92003c72380690d6904d6057849d04bd02be057813483ff04944cb4135826a17e412f849f026b04d477c81dd05a62584044826f026a3be415381ed0c7607fa153c13505a63be40ee896101120a9c137c26f055e089430c828a854f04d477c81ed03fe04d4385846f0b4909ce35a810b1c9104d609a80890bf21c6c1a684950d6a124c721413584be02241a6849f026a0bc416b81290e361ad410e413584be127c044834d08de1c6c35a81350929097e04481b0832b178425241618b9e3f520a9c195025104860b088be81db03f47f8832881af151c47740c384e603b2044c0890186077406b8059091611843c140c3860e022477c80c300b228342e482d50cb1031638d8a7281130c1c090808903ca016417880c50b92192423a41218112079418380c502a60af4580812102c6069412880110b5107ce38d823882430c1c0a98b0103220af404481e5018a0bac0f581dd00b213640d784bf083a01d409041538232054a0f1c91107c1054e06b808903ba0c1c02c8461022613ec1c6847103c6044c06b808903ba0c1c27d805908c2097c17581e50942178c0a985eb06fa025c1a141538bc60bac0a983fe83c7044c06b808903ba0c1c27d805904be07b40f283ff0bfa078c0f9868e83c702240ee81e503c5097e04481dd060e07ac06b825f0c4109ce13982a70a8e1872153c4c9145d09ce52185471481097e0448059071a085c1f14089860e3be417782d501120af447a821f06aa09ca11cca4f099228ea044c0590ad20c1c0448ef907fd06ee1b381ba81130c1c06b805905de19242e4808908e106ee75f85ed0215022602c830705de16f42f980d70112197c1c781bb04471c6c21a41bb860e0bbc04485bd0cbe17cc24483670bda06ea044c30705de035c02c864907c5020e0448083081a1f6210ec3d11a9908262fd8601001a1b142b041cd8106022421141bb821639ba0c3c4ad18a504d60c3813507760f3473b41879ce630bc1e08e7080b3061c18380590a9a0bd20c3cfe100b301640c3830900df01bc2754187830e20fc2f2418f837604640c7418780b206a42524059860e01620a9c1e30bfa07344c08153030d078e1698a0f0c7e061a09acc31076a30d202cc059015f03a419c406f8be617e42de846f05e1016610e805905de0bd406285c305aa046c301862100de0e4431182230aed01be037805905de1724238849f0b8e089c15e8517015d016610e8059018a23d415e8461054e089415e88f503ba09cc1aa82d304e60aac2d44059843a082402c80c503c60874062820900b208e40ee81350c4215dc1ba8603001a0d94153423988de0bc406285c30a1e08fc43f8602841308741048471018a1182104c06f093e07b4057c0f303fd01be03782f5015e01bc17785c908e2168c25240af88de097c2f2406f80de02bc25288f5057a) (ReplayFast.packedGroup 6 0x117431b401f803e2a2c205858c851f174426a428b8ba22102144c289103a2212144c54b0a9e2222141c12512c90a064bb892e84ef23fc482418b831605ca0f3c1e7117509ae2798062842f29f43724167859a059a10ac5e1142907d62b585ab03ea085410b82830f5d07d62b5877682bb00b40ae41e783ce261a0bcc259125a11d207fc259125a03fa0a0c5ad0742050408940f7809e03dc0bc811c832f0284140826a803b00c400e81f482e305c40cb419d86221a2c55640fd81fa067413b4285864a0a3a13ec4a704f909de49683e08123093413b8595012103ee08e80fb08e1092e219824a820f294c0a388e306ce041a140c17d04521c1203ec07d05361f3a13dc193050109ce2fe87f51e5d099e2e88f1a84bf0b24584425d8ba212a430287bf03a6183c356829b04521f2205cc0b9095d094e002891e83bf077c48b85471229077e2aa854f1279065e0ef89428057065c000c0010055093e00d888e8497164c22a42478e36265a11fc4a709a508f60038d1a846f201c2024223926e121210ec22b0ec6101206ecde71bc2300c6f180dd1b9102162dd85c50a8214ec14a85bb142a20f40d8846308be05f42ad80850a1a1b72037c01700dd048609088ac84170cec23a41fd984630a42568bee83db001418741e98b7e07a20f3c1d503cd07ae0ea86be838b17440e241e7800a24120f2c49d008502e621080b883c31c7414240a98ae613f40f0851880f30e7c13240519ff602a4028822680d7153c0354001800201e41268d088257043443240d781ae23e208bc0970255015e08b805708e9078e08b839d08e9077e4a985471291077646681d5123d01ae21684c500d5033e22f81e2804708dc01140cd819a033c2c7409b810e0ec202dc09b03ce01cc1ce811700b5075e2fa851a839f1a1c1fd804283870ff421141bf9cfa14c470041bd853614fa0ddc3970ff61e0c22c837b2016108a0dcc49d07bd06ce34b811c835b1a643cc416189e207540b0419b857a16a43fd81fd06d106562818410831f11cc2f3884308e104fe280813e82d711ec794414f800a070a064c04f019104fe16c838a80170e34005412b831a1622093c5e9158d0486436808f1251046e16e8816822b0ac41b883688107169404141138b8a14dc23a41078566181a075c0eb04d904064f2844d140d03b60de83ad0ba900fe507803f062902d62ef80b4816f171c08340b588a623fa055c5df0bb6263a052c595049d0226334831080df02dc03b406987361852031c5cf0ce501160348a588073164c2b1402b80f23402002c0890056001401c830b02a500e60448005069a00e401580630ade0112031c71b01120014015830b1386266c2ab806e808b180c152821b0b55001600288d500710016022800505a617f4015830b023206cc031811a80bb11142764045800a022402282d3016a033c1238443088a00b40904045807201144b88089036212740fc4045800a0b4c32e80390056022437c804503da15ac57c80a4808b00ac01c86f904be017401c8b25000a0b4c32e85fd00560c2c04480a50156088415785e3008a0e140e787fe81570bfc08040a58516091c01f8350808b10ec0df88bf09020e142388699047900162fe8039075e001401c865d02c601142c28114800b00e4233800500720b4c2fe8089031e01142c28583070a1bfc0d886030ff612742d0814510ea04ac110405d842a16a2002c03905a619742fe805d014a079415a856f04da00144d3804f04420e4c15540a581120b4c01c805d0b0a0e142c1871b005603b418586ff047a00143c48031164a0fcc055869902fe077c511405d80722354022c2d30112063c2a1403f819a08f4213403980560c2c38d8a73011200ac185871b007e1ad41a6803903da01141b3810b170a05ac2b98194808b00fc01c802b061602243d8816a807f00e401f865d007207b4093804500560c2c38d8a71133600e40f680050212044c500810b14d6153c27b85dd087e23ec05282290aca1c0c38487010c5e18d430487150a6a14cc1ae805d05f60ef409b4127873604fa089c03903da0b4c04487b102250116044802b0e360c2c4ed403980560c2c38d8a730072022438d802b0616042c022834d0d6a0d9c59881350a8e3a2a022c71b00560c2c539808900560c2c01c819b014a08a4122871b02160b7c1118a7114d62164530885513b6266c27b89e31242177438187010c5618c431a8715082a053c299853509761674022836d085e06e414f81d70ca610e430682d1024d02960f2800505a602241c2832d017a0aa40db826502f202920cdc71b14e62cc42e7871b044629c453588fb13b62a0447941959386276c4cd81559e2e12a434e860506b5046e00281eb03ba0b4c32e80890a1614540aa88f6820308041c240ed81fa22fc0cd832880730224015830b0e3600e435a89c313b615244cd40af8d92187a01cc0af03ca0b4c080802b000a1974044871b00720c2c2e6811b01da136427f837f08ca0fa41148b310d5629c2080c501071502be044802b061605ac015810105d2082c0448195015e150a0cac6ff070905ae38d88fb138629cc4ed899b0d4e05aa080c0890e3600ac18581951662173c35a8100832b065404482d305fa00120cac08905a6044e0c780050226150c057878f0fca0adc090c2b90241063e1028401070904064cd8f170d06)))) (q (q (q (ReplayFast.packedGroup 6 0x7a03fc495093e27ec2798601075e25bc2ef807f070211c422d812280ff27fc24a8215091a27d203dc07b13fe1254529830d13ce0d9c4b7812d0f0901ee02c8001092901de3678681058e0c0c09283050a56121a03ac2a918b101be03780c680030c34000406f860e06fa035c5c9117d01a62b8876080c30b14197400d801a08b2009c00d002501760068f3880b7243c1e94051832e1a2422b404b80ba289c38d8a3b009627840b5805112ce27244bf80051266203c2698061147201a446d812504f21544247887d135a016c07f81d71af635f409f80c280d31c6c51d805112ce272402589e102d628ac002893312fe0a743ba8aea80c31c6c51d805d144e012c4f0816b14560014499897f00d2236c0ea87bf135a143403040698e3628ec028829f0be1018613c887c80bb1c6c51d804b13c205ac5158005126601444bf849b145e285407785bb021211c419e83810cf6135c25581eb1472119c46d40518e3628ec02584a113c1012e025871b1475012e028804b1391014602e8a27000a0c345298001145e28e40358a3480970174513800512660d5c0258a3912fe09e443e850d0aa226b2025c0051266014424f8a27139217444bf855104f226b443e82f90096289a028c591000a24cc2e8849300ba289c4bf8051024a09e4305887d145603fc2aa8d7c80bb085451783ad092625fc092806080a3289c51c804b89261f8c5014045824a091a011c93b0806008a013c0a50439005e08481c480230d8c0d8400d801a005c008401d893a075a00dc5890326033a006c01d0022020403d807f0bfa17ec0bb800d155e006c55d400d82ee1b1c2fd85fd0142009c1428243001a03441fc402782ee3cf4040807f15be2d34821819916a1007603d807f002205dc80f901b155d00460028010803720b40ed401782ca05da008c04b0c05000615e800116020d24008877d028e16ac2d481630ada06bc3978051029208941138a5304061e6400e85a507c6059c206805c8023000415e85a903522c041a48347002e066c09c85830022176200bc2bd0b5206ac5808349068e1a5400b806f00ee045400d8583040d005e15e85a90a7e051c0d581f516020d241d582270b0606b404181148023005c0134001857a16a400082bd0b0a3e0c1b440018756000415e85a906d2062403a80108003021c09a854d134e051c0348087057a0d5c427821f0002026438d80b50e6601142a589a3045627e204cce3319ae388c35283410ce23f746eb871b11d2025404c88ab119604341c38d1b08de3942043c7550ea60af405e8b0706d20046128801080d310040f04061893e03d46b8405d8e362772026d02904d900ee019850911bd00a64d380eb00ed008e170893a8017229c01940078046058a000c96704260004003821101d20da414981910016083410885a90406051c2c180b1014e034c00781848017084429f8007801611dc003804d01d201dc0058042800f083400080290e3608440058203000e029c00082030016084c002896706ae0844106840100760174007808680772b2c3014029841a084400580010406001c07485770c72013403440078136021a000c00b0422084c106896706ae0bfc0d0801b005a08040038001048a06dc132828d06d2038c0728191025206542158061007600a2030cd0f1a1633f4677807f04e206040308f3b01c2345a014cd1b1cd204c46ad4007842600a2000c71b038e0bfc005821104260014106896706ae00045788043134e001c02e823c8003071c17f800b0422084c002820d03ee259c1ab80a70002017401d802980522c0202ec00919ae38cc71189eb115609c40868654805306841008029042203a40c880d30b520174128850d0e5d000653580011a360acc47488ab0bba035c5808331055d071e0d0801b041a03a4034c06900ed06861088213063d03e609588aa810f11dc026840e80173f84005846d07bd012638d88fa801708341088049010e084c074825912ce002c38d836903220a4c39780d300ba16a40bf81f114e5002e7f08211042603a4238820d0092021c0ba81a1001608040e380d3065a09441b4408d8e3623e2043c08d0e6a026c1fb404980920844002820d12ce072407c811d1fc205ec0eb8087001e026c0c2c0090561049e0938aea817f301c600859717f502f605e80bf05821e520b8c077009a11d20a2c5470a9627fa09cc7fb01b6127402e845f028902d6465854b11d100ee084800502e2043438d8a6b007602d42a3857a816b04240028171021a1c6c0ff803b800e0adc535800502e21f5c15c82c70bba04b40c28a5d09e200ec06d81a908b607b40fd8d510c361494182403b90960b1c1d98a4b016a12dc51b8273137e123c16387bf14fa1d44413863d0d0613342658139103600ec18240b588ea1dcc22d80b5146d061653585dd000a05c41638547057e28fc24781850ee60a045144185891e00140b88007072e282410b8184857f29ac003812d000a1f5c06d81a908b607b476c851f1aa10ae64c38a6b0a8e265a15bc89111150ad62a98a6a80c7173c25480630bfe1a6a159c71b11750ac638d877a855f0b1c180833c81f703ec23b427388be0fb439d87ef0e8a058a0b3c1670c25076e2fd82728157175c055413f83b604fa155c71b12a500fe2e4803e815301d41f3401581520052154c12f1af10a7e2db83ae852b) (ReplayFast.packedGroup 6 0x1d22016c02d0222007401f40c38e8e02c2035c1a30309011e0c281a30b9206140d488be803f01440c281a900da011c0d181a7003e01ac07b404786560ca411a85c909b603cc025401f830a06a403680cf054617f41d78b310b9e03cc3ef84f5033e027c1be80d3117e0a4c2de80c50162151402380c3003d061646a8187030a024c07b804b0882047a0c3c2f9014e027c05883f1104603aa0c2c0f1027a0be4058809f07e206040538155091e12d20c0c0c5089e029a00cc0191cbd05fe3a5806682f702941714103800a0a5c0f782970206223403341779a3634540a28d16820706a4081416798be061c5fb4103852e0014019c1ef021a028a00cce63095a3692007c00f14a606c2007c7b10bc20e841ca83a5001e16d4258803308de00640818918803313e42f080190abd059661c812b1cf5058612f80aa82bf143405282e082bb04240adc09308e5056609c8e6482af064c36941339cc2308c09986cc82ab1324053414f812601c2014c3db005105261d48028828b0efc014413f877a00a209cc3c1005104d61e2802882630f5c014412b878e00a2094c3830051048e1e58028823b0ee4014411988a200a208bc3d500510456249802882170eb401441058aaa00a207ec4a709b903ee25383f881f3129c1a7404b87c2012a07bc36b009503ce268804a81e3056402540918bf6012a020c0410121000600280008033006408240eb800a07ba073c387005103961ef826f0051038e31d802881c320ec29c40df8f4e11d2052c2c9058e029206bc1d515fe248c1c0867b0e7e08cc04581bd04a902262ef8088816b02d40ea80bc81ab112c01440d1961607ba067c5730ff10326392804a808b1c6c02240c78e3604aa061c71b0215030638d8854817f1c6c4b940bd8e36234a05ac71b124d02c638d8a2281571c6c4e140a78e36293a052c71b12c9028e38d889c81431c6c455409f8e3629c2012c71b004a096c530409d8a9600a204dc1570095024e22f804a80ef1dcc02540738416172a038c343009501462c4804a809f04340c5404387ea014201fc02d0b0d00f67278e4b095a3682013c2890051006e079802880130bb40044011869a02e416185d509922a82004c71b000a00440048571007a0e5c238804301f61714408400980220f3c53580ab0012012c00d803d007e013c24480271102260c3a5845d00ee19d2013c0110012012c4ac83e906410046004804b003600f401f804f0fae0e5c0088575085208e4013809f0912073a027c93b10d60b3c48440118022013c07c810d0f3e21ca027c0a1038901164ab82c9138500fe01f8575037500fe0f28651009e127401e8005039d00f604e8141072e00f423a845b08ee122400481f30e360d84530817f044500f60a08397023200240f987d709a604240bc801b00960ecc38d8a61007e35646b5803d043234f42838d7e807b05a42048be91ad600f4049817b192900fe14184cf0e7a200c31982768037006c17c809d003700241cb801b093a07940dd8783087a196c23180c880371c6c3fc8571001208e453085cf004e122400d8042804f3c5c37284e5149d006e3fc8009072e15d4238803f000a093a008c943130e28fc13c888a80130b34013801b079e0e5c3b9845f014a00240af83e90e36298447d80050966026a004c3970ee6006c1e78027014a002459380050365002646084890eba0e5c3b98027014a230424e801b079e06c40ae8005023a013c0e180a300e60884102858b0802089c01a80fd08120ecc08b81af0022035400481c111f500261ab8045024a079c45d80090a2202fc03886250c4e3e4426180a71b8e092c6e640a78542166412440a3814a230424e8027072e1dcc54b80a3038606c415d80e7055a0dc40ad827e814b17ec76940278bf63b4c38d88c1093a0b340b183970ee6046400d83cf021229cc4e1895714c223ec0138a708037029446083970ee612740ba801a814b0e5c2f180050ee617ec05280c101bd02961cb88c1093a178c03480050ee617ec02780f701be033c38c8f34814322340f3409b92a2250c35486aa804f13cc202867b04660b240ea80270f51015602a814e8133169401440878a9e00a2041c497005100760f1801c81030754031407d87020e1c0dc802880a3014403e407f889a00a203dc0e109d1011e2a382b4805312540238215005101460848050808f12540148a53138a001402389ff03ea27bc4b789e500f61a7c368874111fe012a023c91f12de0b1c585891f008e21e4040807f13de25bc14781dc8103247c4f2804710f201fc4f7896f058e174403d89df089e2c2c0e981dd02aa269427384c70e4a109203fc96f058e00a403d85d315a1011e12b896e805327d403f84950052041c0414029938a01fc040807b010617f41a6859b16ce0a9410c80470051020e03d86028103094c4b7825710f101fe04081f513fe01fc466829d00f600144b7891f0ba21fe425c89a4810327bc2e782530102233203fc9c500b2247c4e288cd00b2125400085d100f6125425485ff00fe27bc4b78f2b15d216e457b407f828a058203dc25300f62714300807f13de1ebc4ff8ab7119a27ec14e896f010e21e404180f11349021e14e8358810701fc4f78601156e058c24a888d021203ba03fc07f119a1744040c80912dd01fe2ba8601075e01fc4ff85d113be285c4f2401f89e6)) (q (ReplayFast.packedGroup 6 0x1b9c3718275030618a433b862f02e61d2c44c82e705c60b2c202805f0276036401b8345049a16c42d986930d2240d430880131ee63f7400681d9025205241b9814d07d60252016c2791331007600e804d005a005c000894b0216255404381150362127c755402d802e0004026894b003a25540b589450a8e06c400b816b128a1284016823107020b6a026c0170bc22854013404980022432016c7e912a1007600081b1002e127c024802d0039012600b849f050d010e0008579032603f200ec01d002d00fe0778016805b005c00084a3015207e2013c001036100660b38019028a00b200ccc49188612b45f84001802e0c34000400f801e005a000c01712ce000425089a7004d000600b89670942010c237803f052e00040248ed3156e20ec37d8eff036a025c0c88567029e218400c4049820e005a022c755002d009e00b8967094200f2000c027008a005c01f89670942016414b800111722384454827910c5011600b802712ce1284021803f00b20a5c2c880490742011472b81b500d5012600b8967007e128402c82970092237445288b504f2217a024c105009a2392013c01714a6259c021846f007e128402c82970002009c1d081770092013c49d805b02423352027c10d110604647328087112501264aa810d1135009e00b800112ce128402c8a53008611bc1c0803f052e05dc0248027021a24ec0ef804c804f009c441804d82323992024c049004e2224438812710d101260868954808b011406a807f11c1011645788a1119e09e442e4043802e3cac2dd830d008500fe00b830d007d000e14c82f70246000a016c02d17e500fe00b803f0be616ec021c47512ce12847f080170942026201fc017061a00fa010c0210a7a072c2a0403f802e259c25081a5069600f601e803380d600cc72d403d80d6308201ccd73027235e2019c1311cad00960ba81b0803f17e400b401d83ea27cc0c74017803a005c0f48ab6802f001400b82a7014a07d400ec0331662173c00f80c3003e029c01280a31662173c01c8049003a02ac39b86d70f26024c01e807708e20424554806d0e1d00f601c8049003a02ac01280a3003e029c59885cf006602c439b86d70f26024c05f8419053612642ae852f0ade0e0401e808b0b52013445b8268807b05bc03e8416807309140128b31006602fc2e780611e35007e01280a3166200cc058803d017e173c0dc80390156126478d852f007e012400f808f015a0c5c0b7403f88ce0094051803f0092007400280ab04be07ba01fc025008500e600e801f16620e0401f402580ba009401e8033009e029c002804503de02ac59880b1108e19e43df85290a5a042400f80db08b217041c083af013e031427980390fd10176012803d009e029c00281ef093a02fc055815d080a19d4340831100cd013e05f802501562cc401980b10182173c34f869d0dca013c19b833506be123c274807b0fc624bc224809301d612cc02e404f817e0a44598404781220eba01ec047002e054c00281ef009e00f405f8033166202c4073806304ba007a027c0ab008f00140f78b31009e0074019804701ce0202027c01d009100f605a801d004a001402180a1018e00f2021c04f017d00f60198b31011a02f408280e7007900ce019800503de010c00e80ce81a3067c07e4033800a027c00b804316620a9c0f780490066035c052404381d602fc01282df166202ac02280430c96012205fc017054d02d600b80b4809f00140518b310b9e013a052c0bf0189013e25486090b4e10c402782aa80c3028c02480b1011e007c1988b310b9e12a405685a7045205bc09e8317000a02ac03080d0803f012459881d501d5005e08180a5003e055400b800503de029c062811901062a6a067c1610145007e00f80a5802e00140f785d10012030a00fc005003e17440f7401f8126007c00284a903de17fc2be817a803f007c0524017802e029600280ce802f007c00283610efa2cc404f84f30fae034c0f781d502be029433d867509ae111c00b82e481a7051c02440cf83de029c051827900cd030e05880a70302123c41340bf83de0a2c02440b5854e054c13380ea80fb04f41f480f68053042c043802880730fc401c841280e72c44039406d827a131c0284019803207f409c8e591b4612b472a406b80d604ac0a28c2480d70564615404b81ee1f7c025401d800a07bc00e85d10e7a3c440bf80a280af03c4025404785be02fc05a8b0c807f09ac04f403d8b9e1f0c39e403b81ce3a62018cbd11a4604ac68e402d989e12b462b4025803a058c00281ef166200b40ea8025016201f4031402d803a0122012c01d0049007e0b1801d800a07bc0c281a9054e00741988266803b0074078845d003a03c409e80cf166200b419382c506c20a8c04f85cf09e618dc36d801e805b0074078813d019e2cc4114809f09e60a8c06187070afe007e76880b0803b17f40678b310b9e007c00e832b065208a4162809f09e63b4c061870306c20a5200ec185035200740cf801f005e03f200ec185035201b40678b31008e015c151802d007600c400e809f007a039c058403d830a011c0d4806d00ae033c151802d007600c400e8005003e00fc7f0830f005e02c407d83f1026611bc01e403f8bfa061402381a900da015c06782a3005a00ec018801d000a01ac0be89a70ff2098c1308353061e) (ReplayFast.packedGroup 5 0x640098eb902563a9200bc03900363f84074801701bd008601b80210ada00ac01c8428805701ec010807d0d8a1ae2010c03705f201ec042804f00fa162c01081cd00720824015809300e500e64d3801a805700141048423023609f2010c02500f6047c042858b00fa00dc17c812d0046013c23781b50d8a11a41d180611da6107c25e80550482008404b80b7013604f40508a0b00ca00ac05988e0806f011c0124023809e020427c81f5009e01ec25e4003801e000c7ad86c4803b056c00e8050803f00e45f54013803204e40988e9f1d5a12b46d7400f825a007c01e80a7002607d44d38069001d004e00f8023021600dc4c4809d1cb5003e006800f002500de08581251aa1007e023801e8047007c0238037008a029c4c8800d000a252c00f81250aa209e44dc88930046356405080c8806f00dc0228125003e00cc023810b1aa1029e016801e805f00bc068407d80fa0052052c0a7014a045c09f8c30814f30d473b81351d0101261cc8048814b30dc09c8e78800300044ba40a3801e0032050c4c900190006000864680230004008409f800203b2042c0011409002e000800a802f005c0008084805f0004017409980020b0a04bc0011dc9025600080ca811f05ac00b408d8cce005a045c0010b5d022600085d4810f00042ac4081942a005a03fc0010fe101f6000876880f7000441e406d8002144a035c231002d019e794801680c700043c840618002229a02fc6e9002d017650f801680b717c400b40598bde005a027c5e1002d011e2508016807700041a64037800225aa019c00113a500b624f80168053000413d40258626005a011c001028500760008024802b000436a4013802630940198017002612841f34013802e03a40098ee90696393472b811d1cc9004e00088191aaa1fc40c98e630906395a007c119092100360008017139600340fa8a410b9e003c04e8a43062600142448a49130a24ec27982c7024a05b4441850d135e067404488e508ba011a007c00d03ea290400780e7140e0e044c28179024a2bcc35c400f800a24ec0068115130a00040fa8a41024e0494472816d0ade220c30187f905860d3407f8ae6801b00140068381001e290452681050fd22922006c001149a003c5208105139624ec00688e504761b7a006c00f148200345648a4d020a040401d8a06801f0004526800d139624ec2e8847f0952149c30b85ff00260e041d08101022a00a452187b1001e167c4724013903e044c326893b05ce008c084801502c5003600088831396007408a810d001a004c33e8641029604da009c74b1309003608a800d023200b2006c10d09d2043c35186e10dca))) (q (q (ReplayFast.packedGroup 4 0x39c746401582ca3a1a006c99113721544019400b80160264016800d00160264016801f007d0046023800d800e0392005c00d005a00fc072800b003d003601d800d01ea004400380b9014a02ec1a5401188e2024c11f80b8801b011c006400f808e0b6c0334007800e11cc2dd805a8017001c23985bb00d5001e1c6825908da04241ce839b0702000c0108023004a003c0748005012a00ac00b8111005e023403f800b002a001c0668010805f00240018193047e00bc07e805d00d6141422284411dee16f42d481d1045200d401b806f046e252a01bc803009100d64dc88b100de022c00083f1091a26ea015c0090095003e109800e8053016400740258436003a011c219001d008640a801f9fc2038a00bc02700860232009c3e30035000e026804f010200dc00b8013004a00dc010807b010a0014011804f036a1a641f786f7107611a4001801f032600a427086d301ee03c43018825015e01e42bb401f804a01ec01b802108d21bdc009816900e2003c012807b010a06d4001802310761bdc1f7869908de04b4027851d0b1612f458885430a7a0384107803500a6028406e802b003e10dc09788668057006466f8e3700823aba00cc1450256315a009c025006e008403d80230a1a047c00b81b50dee20ec23480710142004c0c680f88027) (ReplayFast.packedGroup 3 0x1c238400981d200147f08170800b00042dd85c900be020402d846b004e018c0a8807f0025000e00180191d4a04c462440039d72317c09c8eac8003004400584df004e01ec08f812d00020014001803b017200a400484c9001a0244028814f021605d408d83191cee01dc301841b0145002600a8e7b1d0e06d408e8e748003002c26f800500921744000808b03ea023c04180270282028c413400180060014024800f0002002404f8089013a2e64769822f010d003e00180890016003c0968017008e11bc0da809d01aa01d401840178016123c00184df00f6047c003801d013e0284754400f8016000c007809f01aa)) (q (ReplayFast.packedGroup 1 0x11bc001805701e201b2001c007008e00b4004807b02ae02840014007800a001a005c0050016001e2388473000e007a005c02d004d00260028009008e) (ReplayFast.packedGroup 0 0x1400080090016001c01680470036))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28129 : (runProg 6 (evenMask 217) (s28129,get4 s28129 0) p28129).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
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
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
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
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2616 := (m.upC 50 0 [51, 48, 34] (by decide))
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
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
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
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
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
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4503 := (m.poolC true [35, 55] [4] 0 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4725 := (m.poolC true [55, 62] [2] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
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
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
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
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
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
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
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
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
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
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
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
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5914 := (m.poolC false [27] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6193 := (m.poolC false [10, 27] [57] 0 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6204 := (m.poolC false [10, 33] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6541 := (m.poolC false [27, 34] [57] 0 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6557 := (m.poolC false [27, 46] [57] 0 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6597 := (m.poolC false [30, 54] [57] 0 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6677 := (m.poolC false [39, 46] [57] 0 0 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6709 := (m.poolC false [51, 54] [57] 0 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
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
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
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
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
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
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h28 h30 h43 h46 h54 h61 h63 h64 h76 h80 h84 h91 h94 h99 h104 h106 h107 h110 h116 h117 h127 h128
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
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have good : Claims4 f s28129 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R Z4634 u117 117),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u84 Z944 84),(R (R Z5707 u63 63) u127 127),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R Z1920 u117 117),(R Z6801 u104 104),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u126 Z3197 126),(R Z7603 u116 116),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z5040,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1148 7),Z5942,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u43 Z2206 43),(R Z6899 u116 116),(R u43 Z2206 43),(R u43 Z2206 43)⟩,⟨Z3572,(R Z7787 u104 104),Z3572,Z3572⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z5323 u91 91) u117 117),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R Z1363 u28 28),(R Z6256 u28 28),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2548 121),Z7083,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3803⟩,⟨⟨(R u7 Z716 7),(R (R Z5490 u91 91) u117 117),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1712,Z6592,Z1712,Z1712⟩,⟨(R Z2850 u63 63),Z7291,(R Z2850 u63 63),(R Z2850 u63 63)⟩,(R Z4256 u91 91)⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z4679 u117 117),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R (R u84 Z1019 84) u116 116),(R (R Z5751 u63 63) u127 127),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R (R Z1971 u104 104) u110 110),(R (R Z6841 u28 28) u99 99),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z3352,(R Z7648 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z293,Z5197,Z293,Z293⟩,⟨(R Z1203 u20 20),(R Z6024 u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u106 Z2282 106),Z6923,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3617,(R Z7822 u99 99),Z3617,Z3617⟩⟩,⟨⟨(R u12 Z499 12),Z5366,(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1484,(R Z6376 u99 99),Z1484,Z1484⟩,⟨Z2619,(R (R Z7156 u99 99) u116 116),Z2619,Z2619⟩,Z3840⟩,⟨⟨(R u80 Z787 80),Z5527,(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u106 Z1755 106),(R Z6668 u116 116),(R u106 Z1755 106),(R u106 Z1755 106)⟩,⟨Z2908,(R Z7354 u28 28),Z2908,Z2908⟩,(R Z4322 u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4715 u117 117),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),(R (R Z5842 u63 63) u127 127),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R u71 Z2018 71),(R Z6861 u116 116),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3437,(R (R Z7734 u28 28) u99 99),Z3437,Z3437⟩⟩,⟨⟨(R u71 Z324 71),Z5227,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1228,Z6100,Z1228,Z1228⟩,⟨(R Z2344 u110 110),Z6976,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3674,(R Z7852 u116 116),Z3674,Z3674⟩⟩,⟨⟨Z609,Z5405,Z609,Z609⟩,⟨(R Z1577 u63 63),Z6448,(R Z1577 u63 63),(R Z1577 u63 63)⟩,⟨(R (R Z2663 u99 99) u116 116),Z7227,(R (R Z2663 u99 99) u116 116),(R (R Z2663 u99 99) u116 116)⟩,Z3878⟩,⟨⟨(R u65 Z843 65),(R (R Z5585 u63 63) u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1825,Z6720,Z1825,Z1825⟩,⟨(R u121 Z2959 121),(R Z7507 u104 104),(R u121 Z2959 121),(R u121 Z2959 121)⟩,Z4400⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4933 u117 117),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1118,(R (R Z5862 u63 63) u127 127),Z1118,Z1118⟩,⟨(R u121 (R u106 Z2117 106) 121),Z6882,(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3517,(R Z7755 u28 28),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z344 7),Z5295,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1310 u28 28) u30 30),Z6192,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2459,(R Z7022 u104 104),Z2459,Z2459⟩,Z3756⟩,⟨⟨Z647,(R (R Z5427 u91 91) u117 117),Z647,Z647⟩,⟨Z1637,Z6524,Z1637,Z1637⟩,⟨Z2738,Z7261,Z2738,Z2738⟩,Z4200⟩,⟨⟨Z897,(R (R Z5686 u63 63) u127 127),Z897,Z897⟩,⟨(R (R Z1866 u99 99) u104 104),(R Z6757 u99 99),(R (R Z1866 u99 99) u104 104),(R (R Z1866 u99 99) u104 104)⟩,⟨(R u121 Z3046 121),(R Z7549 u99 99),(R u121 Z3046 121),(R u121 Z3046 121)⟩,Z4491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4640,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u84 Z997 84),Z5738,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1924,Z6806,Z1924,Z1924⟩,⟨Z3319,(R Z7621 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z5044,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1163 71),Z5968,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2242,Z6905,Z2242,Z2242⟩,⟨Z3589,Z7795,Z3589,Z3589⟩⟩,⟨⟨Z440,Z5338,Z440,Z440⟩,⟨Z1433,Z6272,Z1433,Z1433⟩,⟨(R Z2581 u54 54),Z7107,(R Z2581 u54 54),(R Z2581 u54 54)⟩,Z3809⟩,⟨⟨(R u7 Z723 7),(R (R (R Z5498 u63 63) u91 91) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1734 u42 42),(R Z6604 u99 99),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R (R Z2873 u117 117) u127 127),(R Z7310 u28 28),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩,Z4286⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1023,Z5826,Z1023,Z1023⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6845 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨Z3372,Z7661,Z3372,Z3372⟩⟩,⟨⟨Z297,Z5205,Z297,Z297⟩,⟨(R u84 Z1209 84),Z6040,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2306,Z6947,Z2306,Z2306⟩,⟨Z3621,(R Z7827 u99 99),Z3621,Z3621⟩⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5372 u63 63) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R Z1496 u94 94),Z6400,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2626,(R Z7172 u116 116),Z2626,Z2626⟩,Z3859⟩,⟨⟨(R u80 Z800 80),(R (R Z5541 u63 63) u127 127),(R u80 Z800 80),(R u80 Z800 80)⟩,⟨(R u43 Z1767 43),(R Z6680 u104 104),(R u43 Z1767 43),(R u43 Z1767 43)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z7359 u28 28),(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩,(R Z4344 u91 91)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R (R Z4720 u63 63) u117 117) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1079,(R (R (R Z5849 u63 63) u117 117) u127 127),Z1079,Z1079⟩,⟨Z2032,(R Z6866 u99 99),Z2032,Z2032⟩,⟨Z3452,(R Z7740 u28 28),Z3452,Z3452⟩⟩,⟨⟨(R u71 Z328 71),Z5251,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u57 Z1242 57),Z6128,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u43 Z2402 43),Z6983,(R u43 Z2402 43),(R u43 Z2402 43)⟩,Z3690⟩,⟨⟨Z621,Z5410,Z621,Z621⟩,⟨Z1582,Z6464,Z1582,Z1582⟩,⟨Z2668,Z7235,Z2668,Z2668⟩,Z4056⟩,⟨⟨(R u65 Z851 65),(R (R Z5631 u63 63) u127 127),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1829,(R Z6729 u116 116),Z1829,Z1829⟩,⟨(R u121 Z2963 121),Z7519,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4418 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4949,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1126 u94 94),(R (R Z5867 u63 63) u127 127),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u106 Z2164 106),Z6887,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨Z3531,(R (R Z7764 u28 28) u116 116),Z3531,Z3531⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5301,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1316,Z6204,Z1316,Z1316⟩,⟨(R (R (R Z2480 u16 16) u46 46) u64 64),(R Z7036 u116 116),(R (R (R Z2480 u16 16) u46 46) u64 64),(R (R (R Z2480 u16 16) u46 46) u64 64)⟩,Z3762⟩,⟨⟨Z652,(R Z5431 u91 91),Z652,Z652⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z6541 u28 28) u99 99),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7267 u104 104),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,Z4226⟩,⟨⟨(R u84 Z903 84),(R Z5694 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1871,Z6761,Z1871,Z1871⟩,⟨(R (R Z3093 u28 28) u64 64),(R Z7566 u116 116),(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩,Z4504⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4652,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u84 Z1002 84),(R (R Z5742 u63 63) u127 127),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1937,Z6817,Z1937,Z1937⟩,⟨Z3328,(R Z7632 u116 116),Z3328,Z3328⟩⟩,⟨⟨Z268,Z5049,Z268,Z268⟩,⟨(R u71 Z1171 71),Z5988,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u43 Z2250 43),Z6911,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3608,(R Z7800 u99 99),Z3608,Z3608⟩⟩,⟨⟨(R u106 Z473 106),Z5355,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨Z1447,Z6284,Z1447,Z1447⟩,⟨Z2605,Z7119,Z2605,Z2605⟩,Z3824⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R (R (R Z5502 u63 63) u91 91) u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u106 Z1743 106),Z6628,(R u106 Z1743 106),(R u106 Z1743 106)⟩,⟨Z2878,Z7332,Z2878,Z2878⟩,Z4302⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4696 u117 117),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1047,(R Z5832 u117 117),Z1047,Z1047⟩,⟨(R u7 Z1986 7),(R Z6849 u99 99),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z3382,(R (R Z7690 u28 28) u99 99),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z310 7),(R Z5214 u91 91),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1217,Z6060,Z1217,Z1217⟩,⟨(R (R Z2316 u46 46) u61 61),Z6959,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3645,(R Z7833 u104 104),Z3645,Z3645⟩⟩,⟨⟨(R u12 Z550 12),Z5395,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨Z1553,Z6416,Z1553,Z1553⟩,⟨Z2632,Z7185,Z2632,Z2632⟩,Z3864⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5575,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨Z1788,(R Z6704 u116 116),Z1788,Z1788⟩,⟨(R u57 Z2946 57),(R Z7383 u104 104),(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4360 u91 91)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4726 u63 63) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1100 u30 30) u54 54),Z5854,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2047,Z6871,Z2047,Z2047⟩,⟨Z3458,(R (R Z7746 u28 28) u116 116),Z3458,Z3458⟩⟩,⟨⟨(R u71 Z332 71),(R Z5264 u117 117),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u57 Z1251 57),Z6148,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2429,(R (R Z6994 u28 28) u99 99),Z2429,Z2429⟩,Z3718⟩,⟨⟨Z628,(R (R (R Z5414 u63 63) u117 117) u127 127),Z628,Z628⟩,⟨(R Z1603 u127 127),Z6484,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨Z2674,(R (R Z7250 u28 28) u99 99),Z2674,Z2674⟩,Z4080⟩,⟨⟨Z859,(R Z5643 u117 117),Z859,Z859⟩,⟨Z1834,(R Z6743 u104 104),Z1834,Z1834⟩,⟨(R u62 (R u57 Z2972 57) 62),(R Z7525 u28 28),(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩,Z4464⟩⟩,⟨⟨⟨(R Z164 u20 20),(R Z4963 u91 91),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u7 Z1132 7),(R (R (R Z5871 u63 63) u117 117) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R (R (R u106 Z2183 106) u110 110) u122 122),(R Z6891 u28 28),(R (R (R u106 Z2183 106) u110 110) u122 122),(R (R (R u106 Z2183 106) u110 110) u122 122)⟩,⟨Z3546,(R Z7769 u99 99),Z3546,Z3546⟩⟩,⟨⟨(R u1 Z392 1),(R (R Z5306 u63 63) u127 127),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1337 u94 94) u122 122),Z6224,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u57 Z2509 57),Z7044,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3778⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5459 u91 91),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u1 Z1675 1),(R Z6557 u28 28),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R u126 Z2815 126),(R Z7274 u99 99),(R u126 Z2815 126),(R u126 Z2815 126)⟩,(R Z4239 u117 117)⟩,⟨⟨Z909,Z5699,Z909,Z909⟩,⟨Z1879,(R Z6772 u99 99),Z1879,Z1879⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7572,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩,Z4524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4666,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z1010 84),(R Z5747 u117 117),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z6826,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨Z3337,Z7637,Z3337,Z3337⟩⟩,⟨⟨Z272,Z5054,Z272,Z272⟩,⟨Z1177,(R Z6004 u99 99),Z1177,Z1177⟩,⟨(R u12 Z2261 12),Z6919,(R u12 Z2261 12),(R u12 Z2261 12)⟩,⟨Z3613,(R (R Z7810 u104 104) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u106 Z485 106),(R Z5359 u117 117),(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1464,Z6356,Z1464,Z1464⟩,⟨(R Z2611 u122 122),(R Z7133 u28 28),(R Z2611 u122 122),(R Z2611 u122 122)⟩,Z3830⟩,⟨⟨(R u71 Z746 71),(R (R (R Z5507 u63 63) u91 91) u127 127),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1750,(R (R Z6648 u99 99) u116 116),Z1750,Z1750⟩,⟨Z2897,(R Z7336 u99 99),Z2897,Z2897⟩,(R (R Z4310 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R Z4708 u63 63) u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,(R (R Z5836 u63 63) u127 127),Z1060,Z1060⟩,⟨(R u7 Z1993 7),Z6853,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z3388,(R Z7724 u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u71 Z319 71),(R Z5219 u91 91),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1224,(R Z6076 u99 99),Z1224,Z1224⟩,⟨Z2332,(R Z6972 u28 28),Z2332,Z2332⟩,⟨Z3663,(R (R Z7846 u104 104) u116 116),Z3663,Z3663⟩⟩,⟨⟨(R (R (R u12 Z571 12) u16 16) u28 28),Z5401,(R (R (R u12 Z571 12) u16 16) u28 28),(R (R (R u12 Z571 12) u16 16) u28 28)⟩,⟨Z1559,(R Z6432 u104 104),Z1559,Z1559⟩,⟨Z2657,Z7207,Z2657,Z2657⟩,Z3874⟩,⟨⟨(R u1 Z814 1),(R (R Z5580 u63 63) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1821,Z6713,Z1821,Z1821⟩,⟨(R u121 Z2955 121),(R Z7502 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R (R (R Z4368 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4731 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1105,(R Z5858 u117 117),Z1105,Z1105⟩,⟨Z2055,(R (R Z6876 u104 104) u116 116),Z2055,Z2055⟩,⟨Z3498,(R (R Z7751 u28 28) u99 99),Z3498,Z3498⟩⟩,⟨⟨(R u7 Z337 7),Z5290,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u121 Z1279 121),Z6172,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2451 u127 127),Z7010,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3735⟩,⟨⟨Z635,(R Z5420 u91 91),Z635,Z635⟩,⟨(R (R (R Z1627 u16 16) u28 28) u30 30),Z6500,(R (R (R Z1627 u16 16) u28 28) u30 30),(R (R (R Z1627 u16 16) u28 28) u30 30)⟩,⟨Z2683,(R Z7254 u28 28),Z2683,Z2683⟩,Z4112⟩,⟨⟨(R Z887 u20 20),(R (R (R Z5649 u63 63) u117 117) u127 127),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1838,Z6752,Z1838,Z1838⟩,⟨(R u57 Z3022 57),(R Z7530 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩,Z4472⟩⟩,⟨⟨⟨Z194,(R (R Z5001 u63 63) u127 127),Z194,Z194⟩,⟨(R u7 Z1141 7),(R Z5914 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u43 Z2194 43),Z6895,(R u43 Z2194 43),(R u43 Z2194 43)⟩,⟨Z3566,(R Z7778 u99 99),Z3566,Z3566⟩⟩,⟨⟨(R u65 Z421 65),Z5310,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1353,Z6244,Z1353,Z1353⟩,⟨(R u121 Z2535 121),Z7056,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3784⟩,⟨⟨Z683,(R Z5483 u91 91),Z683,Z683⟩,⟨(R u65 Z1695 65),Z6572,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,(R (R Z7285 u104 104) u116 116),Z2825,Z2825⟩,Z4247⟩,⟨⟨Z935,(R Z5703 u117 117),Z935,Z935⟩,⟨Z1895,Z6794,Z1895,Z1895⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R Z7595 u28 28) u116 116),(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩,Z4548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4635 u117 117),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u84 Z947 84),(R (R Z5731 u63 63) u127 127),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1921 u117 117),Z6803,(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),Z7604,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128),(R (R u126 (R (R (R Z3210 u94 94) u110 110) u122 122) 126) u128 128)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z5041 u63 63) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1149 7),Z5956,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u43 Z2207 43),Z6900,(R u43 Z2207 43),(R u43 Z2207 43)⟩,⟨Z3574,(R (R Z7789 u104 104) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u65 Z430 65),(R Z5324 u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R Z1364 u28 28),Z6260,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2556 u117 117),Z7084,(R Z2556 u117 117),(R Z2556 u117 117)⟩,Z3805⟩,⟨⟨(R u7 Z719 7),(R Z5492 u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1715,(R Z6596 u116 116),Z1715,Z1715⟩,⟨Z2857,(R Z7292 u116 116),Z2857,Z2857⟩,Z4260⟩⟩,⟨⟨⟨(R u65 Z26 65),Z4683,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R u84 Z1020 84) u116 116),(R (R Z5752 u63 63) u127 127),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6842 u28 28),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z3353,(R (R Z7650 u28 28) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z294,Z5200,Z294,Z294⟩,⟨(R Z1205 u20 20),Z6028,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2285,(R Z6925 u99 99),Z2285,Z2285⟩,⟨Z3618,(R (R Z7823 u99 99) u104 104),Z3618,Z3618⟩⟩,⟨⟨(R u43 (R u12 Z500 12) 43),(R Z5369 u117 117),(R u43 (R u12 Z500 12) 43),(R u43 (R u12 Z500 12) 43)⟩,⟨Z1485,Z6380,Z1485,Z1485⟩,⟨Z2620,(R (R Z7165 u104 104) u116 116),Z2620,Z2620⟩,Z3841⟩,⟨⟨(R u80 Z788 80),Z5530,(R u80 Z788 80),(R u80 Z788 80)⟩,⟨(R u106 Z1756 106),Z6672,(R u106 Z1756 106),(R u106 Z1756 106)⟩,⟨(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R Z7355 u28 28) u99 99),(R (R (R Z2925 u104 104) u116 116) u128 128),(R (R (R Z2925 u104 104) u116 116) u128 128)⟩,(R Z4328 u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4716 u117 117),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1075 u117 117),(R (R Z5846 u63 63) u127 127),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨(R u71 Z2019 71),(R Z6863 u99 99),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3443,(R Z7737 u28 28),Z3443,Z3443⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z5234 u63 63) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1232,Z6104,Z1232,Z1232⟩,⟨(R Z2345 u110 110),(R Z6977 u104 104),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3675⟩,⟨⟨Z615,Z5406,Z615,Z615⟩,⟨(R Z1578 u63 63),Z6452,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R (R Z2664 u99 99) u116 116),(R Z7228 u28 28),(R (R Z2664 u99 99) u116 116),(R (R Z2664 u99 99) u116 116)⟩,Z3879⟩,⟨⟨(R u65 Z845 65),(R (R Z5586 u63 63) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1826,(R Z6724 u99 99),Z1826,Z1826⟩,⟨(R u121 Z2960 121),(R Z7510 u116 116),(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R Z4408 u117 117)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4934,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1121,(R Z5863 u117 117),Z1121,Z1121⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z6883 u116 116),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3519,(R (R Z7760 u28 28) u104 104),Z3519,Z3519⟩⟩,⟨⟨(R u71 Z361 71),Z5296,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z6193 u28 28),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7025 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3758⟩,⟨⟨Z649,(R Z5428 u91 91),Z649,Z649⟩,⟨(R u80 Z1638 80),(R Z6528 u116 116),(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R (R Z2740 u54 54) u61 61),Z7262,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,Z4207⟩,⟨⟨Z899,(R Z5689 u117 117),Z899,Z899⟩,⟨(R (R (R Z1867 u99 99) u104 104) u116 116),Z6758,(R (R (R Z1867 u99 99) u104 104) u116 116),(R (R (R Z1867 u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z3069 u91 91) u107 107) u127 127),Z7554,(R (R (R Z3069 u91 91) u107 107) u127 127),(R (R (R Z3069 u91 91) u107 107) u127 127)⟩,(R Z4498 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z4644,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u84 Z998 84),(R Z5739 u117 117),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1925,(R Z6811 u99 99),Z1925,Z1925⟩,⟨Z3321,Z7622,Z3321,Z3321⟩⟩,⟨⟨Z247,Z5045,Z247,Z247⟩,⟨(R u71 Z1165 71),Z5976,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u43 Z2247 43),Z6906,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3591,(R Z7796 u116 116),Z3591,Z3591⟩⟩,⟨⟨Z446,(R (R Z5339 u63 63) u127 127),Z446,Z446⟩,⟨(R u84 Z1435 84),(R Z6276 u104 104),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R Z2582 u54 54),(R Z7108 u28 28),(R Z2582 u54 54),(R Z2582 u54 54)⟩,Z3818⟩,⟨⟨(R u7 Z725 7),(R (R Z5499 u91 91) u117 117),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1739,(R Z6612 u104 104),Z1739,Z1739⟩,⟨(R (R Z2875 u117 117) u127 127),Z7320,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩,Z4288⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4690 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1032,(R (R Z5827 u63 63) u127 127),Z1032,Z1032⟩,⟨Z1977,(R (R Z6846 u28 28) u116 116),Z1977,Z1977⟩,⟨Z3373,(R Z7672 u99 99),Z3373,Z3373⟩⟩,⟨⟨Z298,Z5206,Z298,Z298⟩,⟨Z1212,Z6048,Z1212,Z1212⟩,⟨Z2308,Z6953,Z2308,Z2308⟩,⟨Z3632,(R (R Z7828 u99 99) u116 116),Z3632,Z3632⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z5390,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R Z1497 u94 94),Z6404,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2629,Z7176,Z2629,Z2629⟩,Z3860⟩,⟨⟨(R u80 Z804 80),Z5561,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1771,(R (R Z6684 u104 104) u116 116),Z1771,Z1771⟩,⟨(R (R (R Z2930 u104 104) u116 116) u128 128),(R Z7363 u99 99),(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R (R Z2930 u104 104) u116 116) u128 128)⟩,(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4723,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1082,Z5850,Z1082,Z1082⟩,⟨Z2041,(R (R Z6867 u99 99) u116 116),Z2041,Z2041⟩,⟨Z3454,(R Z7742 u28 28),Z3454,Z3454⟩⟩,⟨⟨(R u71 Z329 71),Z5256,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u57 Z1244 57),(R Z6132 u28 28),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u43 Z2406 43),Z6986,(R u43 Z2406 43),(R u43 Z2406 43)⟩,Z3691⟩,⟨⟨Z623,(R (R Z5411 u63 63) u127 127),Z623,Z623⟩,⟨(R Z1600 u91 91),(R Z6468 u99 99),(R Z1600 u91 91),(R Z1600 u91 91)⟩,⟨Z2669,(R Z7238 u28 28),Z2669,Z2669⟩,Z4060⟩,⟨⟨(R u65 Z853 65),(R (R Z5637 u63 63) u127 127),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1830,Z6731,Z1830,Z1830⟩,⟨(R (R u121 Z2964 121) u122 122),(R Z7520 u116 116),(R (R u121 Z2964 121) u122 122),(R (R u121 Z2964 121) u122 122)⟩,(R (R Z4420 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4950,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1127 u94 94),(R (R Z5868 u63 63) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u106 Z2166 106),Z6888,(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨Z3533,(R Z7765 u28 28),Z3533,Z3533⟩⟩,⟨⟨(R u71 Z366 71),(R (R Z5302 u63 63) u127 127),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1322,(R Z6208 u99 99),Z1322,Z1322⟩,⟨(R u80 Z2487 80),Z7037,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3763⟩,⟨⟨Z657,(R (R (R Z5442 u63 63) u91 91) u127 127),Z657,Z657⟩,⟨Z1659,(R (R Z6544 u28 28) u99 99),Z1659,Z1659⟩,⟨(R u126 Z2809 126),Z7269,(R u126 Z2809 126),(R u126 Z2809 126)⟩,Z4228⟩,⟨⟨(R u84 Z904 84),Z5695,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1873,(R Z6762 u116 116),Z1873,Z1873⟩,⟨(R (R Z3094 u28 28) u64 64),Z7567,(R (R Z3094 u28 28) u64 64),(R (R Z3094 u28 28) u64 64)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4659 u117 117),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u84 Z1004 84),Z5744,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6818,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z3331,(R Z7633 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z269,(R (R Z5050 u63 63) u127 127),Z269,Z269⟩,⟨(R u71 Z1172 71),(R Z5992 u28 28),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R Z6912 u104 104),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,⟨Z3609,(R (R Z7801 u99 99) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u106 Z476 106),Z5356,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1458,(R Z6288 u116 116),Z1458,Z1458⟩,⟨(R (R Z2607 u116 116) u122 122),(R Z7128 u28 28),(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩,Z3826⟩,⟨⟨(R u80 (R u71 Z740 71) 80),(R (R Z5504 u91 91) u117 117),(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨Z1744,(R Z6632 u99 99),Z1744,Z1744⟩,⟨Z2884,(R Z7333 u28 28),Z2884,Z2884⟩,Z4304⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4704,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1049,(R Z5833 u117 117),Z1049,Z1049⟩,⟨(R u7 Z1987 7),Z6850,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z3384,(R (R Z7695 u28 28) u116 116),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z316 7),(R Z5215 u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z1219 84),(R Z6064 u28 28),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6962,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3649,(R Z7842 u116 116),Z3649,Z3649⟩⟩,⟨⟨(R u12 Z555 12),(R (R Z5396 u63 63) u127 127),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1554,Z6420,Z1554,Z1554⟩,⟨Z2634,Z7203,Z2634,Z2634⟩,Z3866⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R (R Z5576 u63 63) u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨Z1818,Z6708,Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z7489,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4364 u91 91)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4728 u63 63) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5855,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2052,(R Z6872 u116 116),Z2052,Z2052⟩,⟨Z3488,(R Z7747 u28 28),Z3488,Z3488⟩⟩,⟨⟨(R u71 Z333 71),Z5266,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u121 Z1268 121),(R Z6152 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6995 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3719⟩,⟨⟨Z629,Z5415,Z629,Z629⟩,⟨(R (R Z1604 u91 91) u127 127),(R Z6488 u116 116),(R (R Z1604 u91 91) u127 127),(R (R Z1604 u91 91) u127 127)⟩,⟨Z2677,(R Z7251 u28 28),Z2677,Z2677⟩,Z4092⟩,⟨⟨Z864,(R (R Z5646 u63 63) u127 127),Z864,Z864⟩,⟨Z1835,Z6745,Z1835,Z1835⟩,⟨Z3018,(R Z7527 u28 28),Z3018,Z3018⟩,(R (R Z4466 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4964 u91 91),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u7 Z1135 7),(R (R Z5872 u63 63) u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R (R u106 Z2185 106) u110 110) u122 122),Z6892,(R (R (R u106 Z2185 106) u110 110) u122 122),(R (R (R u106 Z2185 106) u110 110) u122 122)⟩,⟨Z3550,(R Z7771 u104 104),Z3550,Z3550⟩⟩,⟨⟨(R u1 Z398 1),(R Z5307 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1339 u94 94) u122 122),(R Z6228 u116 116),(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u57 Z2512 57),Z7047,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3780⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z5462 u91 91),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1680,(R Z6560 u28 28),Z1680,Z1680⟩,⟨(R u126 Z2816 126),(R (R Z7276 u99 99) u116 116),(R u126 Z2816 126),(R u126 Z2816 126)⟩,(R Z4240 u117 117)⟩,⟨⟨Z910,Z5700,Z910,Z910⟩,⟨Z1885,(R Z6774 u104 104),Z1885,Z1885⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7577,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩,Z4528⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4668,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u84 Z1013 84),(R Z5748 u117 117),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1956,(R Z6832 u99 99),Z1956,Z1956⟩,⟨Z3339,(R Z7641 u116 116),Z3339,Z3339⟩⟩,⟨⟨Z290,(R (R Z5055 u63 63) u127 127),Z290,Z290⟩,⟨Z1182,Z6008,Z1182,Z1182⟩,⟨(R u12 Z2262 12),Z6920,(R u12 Z2262 12),(R u12 Z2262 12)⟩,⟨Z3614,(R Z7813 u116 116),Z3614,Z3614⟩⟩,⟨⟨(R u106 Z486 106),Z5360,(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R (R Z1469 u30 30) u61 61),Z6360,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R (R Z2612 u116 116) u122 122),(R (R Z7135 u28 28) u116 116),(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩,Z3833⟩,⟨⟨(R u71 Z748 71),(R (R (R Z5508 u63 63) u91 91) u127 127),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u106 Z1752 106),(R Z6652 u99 99),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R (R Z2899 u54 54) u64 64),Z7337,(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩,(R (R Z4311 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4711 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,(R (R Z5837 u63 63) u127 127),Z1070,Z1070⟩,⟨(R u7 Z1995 7),(R Z6854 u116 116),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3390,(R Z7730 u116 116),Z3390,Z3390⟩⟩,⟨⟨(R u71 Z320 71),(R Z5220 u91 91),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1225 84),Z6080,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2336,Z6973,Z2336,Z2336⟩,⟨Z3665,(R (R Z7848 u104 104) u116 116),Z3665,Z3665⟩⟩,⟨⟨(R (R (R u12 Z572 12) u16 16) u28 28),(R (R Z5402 u63 63) u127 127),(R (R (R u12 Z572 12) u16 16) u28 28),(R (R (R u12 Z572 12) u16 16) u28 28)⟩,⟨Z1564,Z6436,Z1564,Z1564⟩,⟨(R (R Z2660 u99 99) u116 116),(R Z7210 u104 104),(R (R Z2660 u99 99) u116 116),(R (R Z2660 u99 99) u116 116)⟩,Z3875⟩,⟨⟨(R u1 Z817 1),(R Z5581 u117 117),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1822,Z6714,Z1822,Z1822⟩,⟨(R u121 Z2956 121),Z7503,(R u121 Z2956 121),(R u121 Z2956 121)⟩,Z4374⟩⟩,⟨⟨⟨Z87,(R (R Z4732 u63 63) u127 127),Z87,Z87⟩,⟨Z1108,(R (R (R Z5859 u63 63) u117 117) u127 127),Z1108,Z1108⟩,⟨Z2083,Z6878,Z2083,Z2083⟩,⟨Z3500,(R (R (R Z7752 u28 28) u99 99) u116 116),Z3500,Z3500⟩⟩,⟨⟨(R u7 Z338 7),(R (R Z5291 u63 63) u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u121 Z1280 121),Z6180,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R (R Z2452 u107 107) u127 127),(R Z7016 u99 99),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3737⟩,⟨⟨Z641,(R Z5423 u91 91),Z641,Z641⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z6508 u99 99),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R Z2691 u20 20),(R (R Z7255 u28 28) u116 116),(R Z2691 u20 20),(R Z2691 u20 20)⟩,Z4116⟩,⟨⟨(R u84 Z891 84),(R (R Z5652 u63 63) u127 127),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1839,(R Z6754 u28 28),Z1839,Z1839⟩,⟨(R u57 (R u43 Z3032 43) 57),(R Z7539 u99 99),(R u57 (R u43 Z3032 43) 57),(R u57 (R u43 Z3032 43) 57)⟩,Z4482⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5008 u117 117),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1143 7),Z5918,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u43 Z2196 43),(R Z6896 u104 104),(R u43 Z2196 43),(R u43 Z2196 43)⟩,⟨Z3568,(R Z7779 u99 99),Z3568,Z3568⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z5312 u63 63) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1358,Z6245,Z1358,Z1358⟩,⟨(R u121 Z2541 121),Z7057,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3787⟩,⟨⟨(R u80 Z689 80),(R Z5485 u91 91),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨(R u65 Z1703 65),(R Z6576 u99 99),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2826,Z7287,Z2826,Z2826⟩,Z4248⟩,⟨⟨(R Z938 u20 20),(R (R (R Z5704 u63 63) u117 117) u127 127),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1897,Z6795,Z1897,Z1897⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z7598 u99 99),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩,(R (R Z4551 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4636 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u84 Z950 84),(R Z5734 u117 117),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1922 u117 117),(R Z6804 u116 116),(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨Z3317,(R Z7612 u99 99),Z3317,Z3317⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z5042,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1158 71),Z5960,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u43 Z2212 43),Z6901,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z3575,Z7791,Z3575,Z3575⟩⟩,⟨⟨(R u65 Z431 65),(R Z5325 u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1365 u28 28),Z6264,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2560,(R Z7085 u28 28),Z2560,Z2560⟩,Z3806⟩,⟨⟨(R u7 Z720 7),(R (R (R Z5493 u63 63) u91 91) u127 127),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1718,Z6597,Z1718,Z1718⟩,⟨Z2858,Z7308,Z2858,Z2858⟩,Z4266⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4684,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5821,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R (R Z1974 u104 104) u110 110),(R (R Z6843 u28 28) u104 104),(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z3357,(R Z7653 u99 99),Z3357,Z3357⟩⟩,⟨⟨Z295,Z5202,Z295,Z295⟩,⟨Z1206,Z6032,Z1206,Z1206⟩,⟨(R (R Z2293 u76 76) u107 107),Z6926,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3619,(R (R Z7824 u99 99) u104 104),Z3619,Z3619⟩⟩,⟨⟨(R u43 (R u12 Z503 12) 43),Z5370,(R u43 (R u12 Z503 12) 43),(R u43 (R u12 Z503 12) 43)⟩,⟨Z1487,(R Z6384 u104 104),Z1487,Z1487⟩,⟨Z2623,(R Z7170 u116 116),Z2623,Z2623⟩,Z3854⟩,⟨⟨(R u80 Z798 80),(R (R Z5531 u63 63) u127 127),(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u106 Z1758 106),(R Z6676 u104 104),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R (R Z2926 u116 116) u128 128),(R (R Z7357 u28 28) u104 104),(R (R Z2926 u116 116) u128 128),(R (R Z2926 u116 116) u128 128)⟩,(R Z4338 u91 91)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4718 u63 63) u117 117) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1076,(R Z5847 u117 117),Z1076,Z1076⟩,⟨(R u71 Z2023 71),(R (R Z6864 u99 99) u104 104),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3445,(R Z7738 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R u71 Z326 71),(R Z5243 u117 117),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1235,Z6120,Z1235,Z1235⟩,⟨(R Z2346 u110 110),(R Z6980 u116 116),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3677⟩,⟨⟨Z618,(R (R Z5407 u63 63) u127 127),Z618,Z618⟩,⟨(R Z1579 u63 63),(R Z6456 u28 28),(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2665 u99 99),Z7232,(R Z2665 u99 99),(R Z2665 u99 99)⟩,Z3881⟩,⟨⟨(R u65 Z847 65),(R (R Z5597 u63 63) u127 127),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1827,Z6725,Z1827,Z1827⟩,⟨(R u121 Z2961 121),Z7513,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4412⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4935,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z1123 u94 94),(R Z5864 u117 117),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u121 Z2126 121),Z6884,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3527,(R (R (R Z7761 u28 28) u104 104) u116 116),Z3527,Z3527⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R (R Z5297 u63 63) u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R Z1312 u28 28),(R Z6196 u28 28),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨(R (R (R Z2477 u16 16) u46 46) u64 64),Z7026,(R (R (R Z2477 u16 16) u46 46) u64 64),(R (R (R Z2477 u16 16) u46 46) u64 64)⟩,Z3759⟩,⟨⟨Z650,(R Z5429 u91 91),Z650,Z650⟩,⟨(R u80 Z1640 80),Z6532,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R (R Z2741 u54 54) u61 61),Z7264,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,Z4223⟩,⟨⟨(R u84 Z901 84),(R (R Z5692 u63 63) u127 127),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1868 u99 99) u116 116),(R Z6759 u104 104),(R (R Z1868 u99 99) u116 116),(R (R Z1868 u99 99) u116 116)⟩,⟨Z3071,(R Z7558 u104 104),Z3071,Z3071⟩,(R Z4499 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4646 u63 63) u127 127),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u84 Z999 84),Z5740,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1928,Z6812,Z1928,Z1928⟩,⟨Z3322,(R Z7630 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z262,(R (R Z5046 u63 63) u127 127),Z262,Z262⟩,⟨(R u71 Z1167 71),Z5980,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u43 Z2248 43),(R Z6907 u28 28),(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z3593,(R (R Z7798 u99 99) u104 104),Z3593,Z3593⟩⟩,⟨⟨(R u12 Z452 12),(R (R Z5351 u63 63) u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R u84 Z1438 84),Z6280,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R Z2585 u54 54),Z7109,(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z3821⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5500 u91 91),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨(R u106 Z1740 106),Z6616,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2876 u127 127),(R Z7322 u28 28),(R Z2876 u127 127),(R Z2876 u127 127)⟩,Z4292⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4691 u63 63) u127 127),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1044,Z5829,Z1044,Z1044⟩,⟨(R u7 Z1981 7),(R Z6847 u28 28),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3375,(R Z7673 u104 104),Z3375,Z3375⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z5207 u63 63) u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R u84 Z1213 84),Z6052,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2310,(R Z6954 u104 104),Z2310,Z2310⟩,⟨Z3642,(R (R Z7830 u99 99) u116 116),Z3642,Z3642⟩⟩,⟨⟨(R (R (R Z544 u76 76) u91 91) u107 107),(R Z5393 u117 117),(R (R (R Z544 u76 76) u91 91) u107 107),(R (R (R Z544 u76 76) u91 91) u107 107)⟩,⟨(R Z1498 u94 94),Z6408,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2630,(R Z7178 u28 28),Z2630,Z2630⟩,Z3861⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R (R Z5565 u63 63) u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨(R u43 Z1773 43),(R Z6688 u104 104),(R u43 Z1773 43),(R u43 Z1773 43)⟩,⟨(R u57 Z2941 57),Z7367,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4352 u91 91)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4724,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1088,(R (R Z5851 u63 63) u127 127),Z1088,Z1088⟩,⟨Z2042,(R Z6868 u99 99),Z2042,Z2042⟩,⟨Z3455,(R (R Z7743 u28 28) u104 104),Z3455,Z3455⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z5257 u63 63) u127 127),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u57 Z1245 57),Z6136,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u43 Z2408 43),(R Z6990 u116 116),(R u43 Z2408 43),(R u43 Z2408 43)⟩,Z3696⟩,⟨⟨Z625,(R Z5412 u117 117),Z625,Z625⟩,⟨(R (R Z1601 u91 91) u127 127),Z6472,(R (R Z1601 u91 91) u127 127),(R (R Z1601 u91 91) u127 127)⟩,⟨Z2671,(R Z7248 u28 28),Z2671,Z2671⟩,(R Z4064 u91 91)⟩,⟨⟨(R u65 Z854 65),(R Z5639 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1831,(R Z6738 u28 28),Z1831,Z1831⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7521,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩,Z4452⟩⟩,⟨⟨⟨Z141,(R (R Z4951 u63 63) u127 127),Z141,Z141⟩,⟨(R Z1128 u94 94),(R Z5869 u117 117),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u106 Z2171 106),Z6889,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3534,(R Z7767 u28 28),Z3534,Z3534⟩⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5304,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1328,Z6212,Z1328,Z1328⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),Z7041,(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3775⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R (R Z5450 u91 91) u117 117),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1663 1),(R Z6548 u28 28),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2812 126),(R Z7270 u116 116),(R u126 Z2812 126),(R u126 Z2812 126)⟩,Z4231⟩,⟨⟨(R u84 Z905 84),Z5696,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1874,Z6767,Z1874,Z1874⟩,⟨(R (R Z3097 u28 28) u64 64),Z7569,(R (R Z3097 u28 28) u64 64),(R (R Z3097 u28 28) u64 64)⟩,Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4660 u117 117),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u84 Z1007 84),Z5745,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z6822 u99 99),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3333,Z7634,Z3333,Z3333⟩⟩,⟨⟨Z270,(R Z5051 u117 117),Z270,Z270⟩,⟨(R u71 Z1174 71),Z5996,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u43 (R u12 Z2252 12) 43),Z6914,(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,⟨Z3610,(R Z7808 u104 104),Z3610,Z3610⟩⟩,⟨⟨Z483,Z5357,Z483,Z483⟩,⟨Z1459,Z6292,Z1459,Z1459⟩,⟨(R (R Z2608 u116 116) u122 122),(R (R Z7130 u28 28) u99 99),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩,Z3827⟩,⟨⟨(R u71 Z742 71),(R (R (R (R Z5505 u63 63) u91 91) u117 117) u127 127),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u106 Z1746 106),(R (R Z6636 u99 99) u104 104),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2885,Z7334,Z2885,Z2885⟩,Z4306⟩⟩,⟨⟨⟨Z35,(R (R Z4706 u63 63) u127 127),Z35,Z35⟩,⟨Z1051,(R (R (R Z5834 u63 63) u117 117) u127 127),Z1051,Z1051⟩,⟨(R u7 Z1990 7),(R Z6851 u104 104),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨Z3385,(R Z7698 u99 99),Z3385,Z3385⟩⟩,⟨⟨(R u7 Z317 7),(R Z5216 u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z1221 84),Z6068,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6965,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3651,(R Z7843 u104 104),Z3651,Z3651⟩⟩,⟨⟨(R u12 Z561 12),(R Z5399 u117 117),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1555,(R Z6424 u99 99),Z1555,Z1555⟩,⟨Z2635,Z7204,Z2635,Z2635⟩,Z3868⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5577 u117 117),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨Z1819,(R Z6709 u116 116),Z1819,Z1819⟩,⟨(R (R u57 Z2948 57) u61 61),Z7492,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩,(R (R (R Z4366 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4729 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z5856 u63 63) u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2053,(R Z6874 u104 104),Z2053,Z2053⟩,⟨Z3489,(R (R Z7748 u28 28) u99 99),Z3489,Z3489⟩⟩,⟨⟨Z334,(R (R Z5267 u63 63) u127 127),Z334,Z334⟩,⟨(R u121 Z1270 121),Z6160,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R Z2449 u107 107),(R (R Z6996 u28 28) u104 104),(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3722⟩,⟨⟨Z631,(R (R Z5416 u63 63) u127 127),Z631,Z631⟩,⟨(R (R Z1605 u91 91) u127 127),Z6492,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2678,(R (R Z7252 u28 28) u104 104),Z2678,Z2678⟩,Z4100⟩,⟨⟨Z882,(R Z5647 u117 117),Z882,Z882⟩,⟨Z1836,(R Z6746 u116 116),Z1836,Z1836⟩,⟨(R u57 Z3020 57),(R Z7528 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩,(R (R Z4468 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R (R Z4965 u63 63) u91 91) u127 127),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u7 Z1137 7),Z5890,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z6893,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3563,Z7773,Z3563,Z3563⟩⟩,⟨⟨(R u65 Z415 65),(R Z5308 u117 117),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1340 u94 94) u122 122),Z6232,(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u57 Z2515 57),(R Z7051 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3782⟩,⟨⟨(R u80 Z679 80),(R (R (R Z5463 u63 63) u91 91) u127 127),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R u65 Z1692 65),(R (R Z6564 u28 28) u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2818 126),(R Z7278 u104 104),(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4243⟩,⟨⟨Z915,(R (R Z5701 u63 63) u127 127),Z915,Z915⟩,⟨Z1888,Z6776,Z1888,Z1888⟩,⟨(R (R Z3120 u122 122) u128 128),(R Z7588 u28 28),(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩,(R Z4539 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4670 u63 63) u127 127),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u84 Z1017 84),(R (R (R Z5749 u63 63) u117 117) u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1957,(R Z6837 u116 116),Z1957,Z1957⟩,⟨Z3341,(R (R Z7645 u28 28) u99 99),Z3341,Z3341⟩⟩,⟨⟨Z291,(R (R Z5056 u63 63) u127 127),Z291,Z291⟩,⟨Z1197,(R Z6012 u104 104),Z1197,Z1197⟩,⟨(R u106 Z2279 106),Z6921,(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3615,(R Z7817 u116 116),Z3615,Z3615⟩⟩,⟨⟨(R Z487 u76 76),Z5361,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6364 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2613,(R (R Z7153 u99 99) u104 104),Z2613,Z2613⟩,Z3835⟩,⟨⟨(R u71 Z749 71),Z5509,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u106 Z1753 106),(R Z6656 u104 104),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7338 u104 104),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩,(R (R Z4312 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4712 u117 117),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),(R Z5839 u117 117),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u7 Z1996 7),(R Z6856 u99 99),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3433,(R Z7732 u116 116),Z3433,Z3433⟩⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5221 u63 63) u91 91) u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1226 84),(R Z6084 u104 104),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2339,Z6974,Z2339,Z2339⟩,⟨Z3666,(R Z7849 u116 116),Z3666,Z3666⟩⟩,⟨⟨Z599,Z5403,Z599,Z599⟩,⟨Z1565,Z6440,Z1565,Z1565⟩,⟨(R Z2661 u116 116),Z7212,(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3876⟩,⟨⟨(R u1 Z823 1),(R (R (R Z5583 u63 63) u117 117) u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1823,Z6717,Z1823,Z1823⟩,⟨(R u121 Z2957 121),(R Z7505 u99 99),(R u121 Z2957 121),(R u121 Z2957 121)⟩,Z4392⟩⟩,⟨⟨⟨Z88,Z4926,Z88,Z88⟩,⟨Z1109,Z5860,Z1109,Z1109⟩,⟨(R u57 (R u43 Z2095 43) 57),(R Z6879 u116 116),(R u57 (R u43 Z2095 43) 57),(R u57 (R u43 Z2095 43) 57)⟩,⟨Z3501,(R (R Z7753 u28 28) u99 99),Z3501,Z3501⟩⟩,⟨⟨(R u7 Z340 7),Z5292,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R Z1282 u91 91),Z6184,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨(R (R Z2453 u107 107) u127 127),(R (R Z7017 u99 99) u104 104),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3739⟩,⟨⟨Z644,(R Z5424 u91 91),Z644,Z644⟩,⟨(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z6512,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2732,(R Z7256 u28 28),Z2732,Z2732⟩,Z4192⟩,⟨⟨(R u84 Z892 84),Z5661,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1859,Z6755,Z1859,Z1859⟩,⟨(R u57 Z3033 57),Z7543,(R u57 Z3033 57),(R u57 Z3033 57)⟩,Z4484⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z5035 u63 63) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1145 7),(R Z5926 u99 99),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u43 Z2198 43),Z6897,(R u43 Z2198 43),(R u43 Z2198 43)⟩,⟨Z3569,(R (R Z7780 u99 99) u116 116),Z3569,Z3569⟩⟩,⟨⟨(R u65 Z424 65),(R Z5316 u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1359,Z6248,Z1359,Z1359⟩,⟨(R u121 Z2542 121),(R Z7058 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3799⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z5486 u91 91),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u65 Z1704 65),Z6580,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2838,(R Z7288 u116 116),Z2838,Z2838⟩,(R (R Z4251 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),Z5705,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1899,(R Z6796 u28 28),Z1899,Z1899⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7599,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩,Z4624⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4639,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z969 u91 91),(R (R Z5737 u63 63) u127 127),(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R Z1923 u117 117),Z6805,(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨Z3318,(R Z7615 u99 99),Z3318,Z3318⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5043 u117 117),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1161 71),Z5964,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u43 Z2213 43),Z6903,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z3579,(R Z7794 u116 116),Z3579,Z3579⟩⟩,⟨⟨Z436,(R (R (R Z5326 u63 63) u91 91) u127 127),Z436,Z436⟩,⟨(R u84 Z1431 84),(R Z6268 u99 99),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2576,Z7095,Z2576,Z2576⟩,Z3808⟩,⟨⟨(R u7 Z722 7),(R Z5497 u91 91),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1724,Z6600,Z1724,Z1724⟩,⟨(R (R Z2872 u117 117) u127 127),Z7309,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩,Z4284⟩⟩,⟨⟨⟨(R u65 Z28 65),Z4686,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R Z5822 u63 63) u127 127),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R Z1975 u110 110),(R Z6844 u28 28),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z3359,Z7654,Z3359,Z3359⟩⟩,⟨⟨Z296,(R Z5204 u117 117),Z296,Z296⟩,⟨(R Z1207 u20 20),Z6036,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2295,Z6931,Z2295,Z2295⟩,⟨Z3620,(R (R (R Z7825 u99 99) u104 104) u116 116),Z3620,Z3620⟩⟩,⟨⟨(R u43 Z512 43),Z5371,(R u43 Z512 43),(R u43 Z512 43)⟩,⟨(R Z1495 u94 94),Z6392,(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨Z2625,Z7171,Z2625,Z2625⟩,Z3858⟩,⟨⟨(R u80 Z799 80),Z5534,(R u80 Z799 80),(R u80 Z799 80)⟩,⟨Z1761,(R Z6677 u104 104),Z1761,Z1761⟩,⟨(R (R Z2928 u104 104) u128 128),(R Z7358 u28 28),(R (R Z2928 u104 104) u128 128),(R (R Z2928 u104 104) u128 128)⟩,(R Z4340 u91 91)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4719 u63 63) u117 117) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1077,(R Z5848 u117 117),Z1077,Z1077⟩,⟨(R (R Z2024 u99 99) u104 104),(R Z6865 u99 99),(R (R Z2024 u99 99) u104 104),(R (R Z2024 u99 99) u104 104)⟩,⟨Z3446,(R (R Z7739 u28 28) u116 116),Z3446,Z3446⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z5246 u63 63) u127 127),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u57 Z1239 57),Z6124,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2401,Z6981,Z2401,Z2401⟩,Z3689⟩,⟨⟨Z620,Z5409,Z620,Z620⟩,⟨Z1581,Z6460,Z1581,Z1581⟩,⟨Z2667,Z7234,Z2667,Z2667⟩,Z3966⟩,⟨⟨(R u65 Z849 65),(R (R Z5607 u63 63) u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1828,Z6728,Z1828,Z1828⟩,⟨(R u121 Z2962 121),(R Z7517 u104 104),(R u121 Z2962 121),(R u121 Z2962 121)⟩,Z4416⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4948 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z1124 u94 94),Z5866,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u121 Z2128 121),Z6885,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3530,(R Z7763 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R u71 Z363 71),(R Z5299 u117 117),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R (R Z1314 u28 28) u30 30),Z6200,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨(R (R (R Z2478 u16 16) u46 46) u64 64),(R Z7028 u104 104),(R (R (R Z2478 u16 16) u46 46) u64 64),(R (R (R Z2478 u16 16) u46 46) u64 64)⟩,Z3760⟩,⟨⟨Z651,(R (R (R Z5430 u63 63) u91 91) u127 127),Z651,Z651⟩,⟨(R u80 Z1649 80),(R Z6536 u28 28),(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R (R Z2743 u54 54) u61 61),Z7266,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,Z4224⟩,⟨⟨(R u84 Z902 84),Z5693,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R (R Z1869 u99 99) u104 104) u116 116),Z6760,(R (R (R Z1869 u99 99) u104 104) u116 116),(R (R (R Z1869 u99 99) u104 104) u116 116)⟩,⟨(R Z3092 u64 64),(R Z7564 u116 116),(R Z3092 u64 64),(R Z3092 u64 64)⟩,Z4503⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4648 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u84 Z1001 84),Z5741,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1931,(R Z6816 u116 116),Z1931,Z1931⟩,⟨Z3326,Z7631,Z3326,Z3326⟩⟩,⟨⟨Z267,Z5048,Z267,Z267⟩,⟨(R u71 Z1169 71),Z5984,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u43 (R u12 Z2249 12) 43),Z6909,(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,⟨Z3596,(R Z7799 u99 99),Z3596,Z3596⟩⟩,⟨⟨Z472,Z5352,Z472,Z472⟩,⟨(R (R Z1443 u76 76) u91 91),Z6281,(R (R Z1443 u76 76) u91 91),(R (R Z1443 u76 76) u91 91)⟩,⟨(R Z2586 u54 54),(R Z7118 u28 28),(R Z2586 u54 54),(R Z2586 u54 54)⟩,Z3823⟩,⟨⟨(R u80 (R u71 Z736 71) 80),(R Z5501 u91 91),(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨Z1741,Z6620,Z1741,Z1741⟩,⟨(R (R Z2877 u117 117) u127 127),Z7323,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩,(R Z4300 u117 117)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4692 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1046,(R (R Z5831 u63 63) u127 127),Z1046,Z1046⟩,⟨(R u7 Z1984 7),Z6848,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3378,(R Z7676 u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z309 7),(R Z5211 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z1215 84),Z6056,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2313,(R Z6957 u116 116),Z2313,Z2313⟩,⟨Z3644,(R Z7831 u99 99),Z3644,Z3644⟩⟩,⟨⟨(R u12 Z548 12),Z5394,(R u12 Z548 12),(R u12 Z548 12)⟩,⟨Z1499,(R Z6412 u28 28),Z1499,Z1499⟩,⟨Z2631,Z7179,Z2631,Z2631⟩,Z3863⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R (R Z5571 u63 63) u127 127),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R u43 Z1779 43),Z6692,(R u43 Z1779 43),(R u43 Z1779 43)⟩,⟨(R u57 Z2945 57),(R (R Z7381 u99 99) u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R (R Z4356 u91 91) u117 117)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4725 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5852 u63 63) u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2044,(R Z6869 u104 104),Z2044,Z2044⟩,⟨Z3456,(R Z7745 u28 28),Z3456,Z3456⟩⟩,⟨⟨(R u71 Z331 71),Z5261,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u57 Z1248 57),(R Z6144 u99 99),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u43 Z2412 43),(R Z6993 u28 28),(R u43 Z2412 43),(R u43 Z2412 43)⟩,Z3716⟩,⟨⟨Z626,(R Z5413 u117 117),Z626,Z626⟩,⟨(R (R Z1602 u91 91) u127 127),(R Z6476 u104 104),(R (R Z1602 u91 91) u127 127),(R (R Z1602 u91 91) u127 127)⟩,⟨Z2672,(R Z7249 u28 28),Z2672,Z2672⟩,Z4068⟩,⟨⟨(R u65 Z856 65),(R (R Z5642 u63 63) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1832,(R Z6741 u99 99),Z1832,Z1832⟩,⟨(R u62 (R u57 Z2970 57) 62),(R (R Z7524 u28 28) u99 99),(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩,Z4462⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R Z4962 u91 91) u117 117),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1129,(R (R (R Z5870 u63 63) u117 117) u127 127),Z1129,Z1129⟩,⟨(R u106 Z2177 106),Z6890,(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3545,(R (R Z7768 u28 28) u116 116),Z3545,Z3545⟩⟩,⟨⟨Z387,Z5305,Z387,Z387⟩,⟨(R (R Z1336 u94 94) u122 122),(R Z6216 u104 104),(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨Z2507,(R Z7043 u28 28),Z2507,Z2507⟩,Z3776⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z5453 u63 63) u91 91) u127 127),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨(R u1 Z1672 1),(R (R Z6552 u28 28) u104 104),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u126 Z2813 126),(R (R Z7273 u99 99) u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩,Z4236⟩,⟨⟨(R u84 Z906 84),(R (R Z5697 u63 63) u127 127),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1876,(R Z6769 u28 28),Z1876,Z1876⟩,⟨Z3107,(R Z7571 u99 99),Z3107,Z3107⟩,(R (R Z4510 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4664,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z1008 84),(R (R Z5746 u63 63) u127 127),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6823,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z3335,(R Z7636 u99 99),Z3335,Z3335⟩⟩,⟨⟨Z271,(R (R (R Z5053 u63 63) u117 117) u127 127),Z271,Z271⟩,⟨(R u71 Z1175 71),Z6000,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u12 Z2260 12),Z6918,(R u12 Z2260 12),(R u12 Z2260 12)⟩,⟨Z3611,(R Z7809 u104 104),Z3611,Z3611⟩⟩,⟨⟨(R u106 Z484 106),Z5358,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1461,Z6352,Z1461,Z1461⟩,⟨(R (R Z2610 u116 116) u122 122),(R (R Z7132 u28 28) u104 104),(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩,Z3829⟩,⟨⟨(R u71 Z745 71),(R Z5506 u91 91),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u106 Z1749 106),(R Z6644 u99 99),(R u106 Z1749 106),(R u106 Z1749 106)⟩,⟨Z2888,Z7335,Z2888,Z2888⟩,Z4308⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z4707 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1054,Z5835,Z1054,Z1054⟩,⟨(R u7 Z1992 7),Z6852,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z3386,(R Z7715 u99 99),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z5218 u91 91) u117 117),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1223,Z6072,Z1223,Z1223⟩,⟨(R (R Z2320 u46 46) u61 61),Z6971,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3656,(R (R Z7844 u104 104) u116 116),Z3656,Z3656⟩⟩,⟨⟨(R (R (R u12 Z569 12) u16 16) u28 28),Z5400,(R (R (R u12 Z569 12) u16 16) u28 28),(R (R (R u12 Z569 12) u16 16) u28 28)⟩,⟨Z1556,Z6428,Z1556,Z1556⟩,⟨Z2652,(R Z7205 u28 28),Z2652,Z2652⟩,Z3873⟩,⟨⟨Z811,Z5578,Z811,Z811⟩,⟨Z1820,(R Z6712 u116 116),Z1820,Z1820⟩,⟨(R u121 Z2954 121),Z7501,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4367 u63 63) u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4730 u63 63) u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1103,(R Z5857 u117 117),Z1103,Z1103⟩,⟨Z2054,(R Z6875 u104 104),Z2054,Z2054⟩,⟨Z3491,(R (R (R Z7749 u28 28) u99 99) u104 104),Z3491,Z3491⟩⟩,⟨⟨(R u7 Z335 7),Z5285,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u121 Z1271 121),Z6168,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R (R Z2450 u107 107) u127 127),(R (R Z6999 u28 28) u116 116),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3733⟩,⟨⟨Z632,(R (R Z5417 u63 63) u127 127),Z632,Z632⟩,⟨Z1606,(R Z6496 u28 28),Z1606,Z1606⟩,⟨Z2680,(R Z7253 u28 28),Z2680,Z2680⟩,(R Z4108 u117 117)⟩,⟨⟨(R Z885 u20 20),(R Z5648 u117 117),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1837,Z6748,Z1837,Z1837⟩,⟨(R u57 (R u43 Z3021 43) 57),(R (R Z7529 u28 28) u116 116),(R u57 (R u43 Z3021 43) 57),(R u57 (R u43 Z3021 43) 57)⟩,Z4470⟩⟩,⟨⟨⟨(R Z189 u76 76),Z4997,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u7 Z1139 7),Z5906,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R u106 Z2188 106) u110 110) u122 122),(R Z6894 u99 99),(R (R (R u106 Z2188 106) u110 110) u122 122),(R (R (R u106 Z2188 106) u110 110) u122 122)⟩,⟨Z3564,(R (R Z7777 u99 99) u104 104),Z3564,Z3564⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5309 u63 63) u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1352,Z6240,Z1352,Z1352⟩,⟨(R u57 Z2518 57),Z7054,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3783⟩,⟨⟨(R u80 Z680 80),(R Z5482 u91 91),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨(R u65 Z1694 65),(R Z6568 u28 28),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2821 u117 117),(R Z7284 u104 104),(R Z2821 u117 117),(R Z2821 u117 117)⟩,Z4246⟩,⟨⟨Z917,(R Z5702 u117 117),Z917,Z917⟩,⟨Z1893,(R Z6777 u116 116),Z1893,Z1893⟩,⟨(R (R Z3121 u116 116) u122 122),(R Z7589 u28 28),(R (R Z3121 u116 116) u122 122),(R (R Z3121 u116 116) u122 122)⟩,(R Z4540 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4672 u63 63) u127 127),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R u84 Z1018 84) u116 116),Z5750,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1969,(R Z6839 u28 28),Z1969,Z1969⟩,⟨Z3351,(R Z7646 u28 28),Z3351,Z3351⟩⟩,⟨⟨Z292,(R Z5193 u91 91),Z292,Z292⟩,⟨Z1202,Z6020,Z1202,Z1202⟩,⟨(R u106 Z2280 106),(R Z6922 u28 28),(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3616,(R (R Z7821 u99 99) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z493,(R (R Z5362 u63 63) u127 127),Z493,Z493⟩,⟨(R (R Z1472 u30 30) u61 61),Z6368,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2616,(R Z7155 u99 99),Z2616,Z2616⟩,Z3837⟩,⟨⟨(R u71 Z751 71),(R Z5517 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1754,Z6664,Z1754,Z1754⟩,⟨(R (R Z2904 u54 54) u64 64),(R Z7343 u28 28),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩,(R Z4316 u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4714 u117 117),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),Z5841,(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u7 Z1997 7),(R Z6858 u104 104),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3434,(R Z7733 u28 28),Z3434,Z3434⟩⟩,⟨⟨(R u71 Z322 71),Z5224,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1227 84),Z6092,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R Z2342 u110 110),(R Z6975 u99 99),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3670,(R Z7851 u116 116),Z3670,Z3670⟩⟩,⟨⟨Z606,(R Z5404 u117 117),Z606,Z606⟩,⟨Z1574,(R Z6444 u116 116),Z1574,Z1574⟩,⟨(R (R Z2662 u99 99) u116 116),Z7218,(R (R Z2662 u99 99) u116 116),(R (R Z2662 u99 99) u116 116)⟩,Z3877⟩,⟨⟨(R u65 Z840 65),Z5584,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1824,Z6719,Z1824,Z1824⟩,⟨(R u121 Z2958 121),Z7506,(R u121 Z2958 121),(R u121 Z2958 121)⟩,Z4396⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4931,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1112,(R (R Z5861 u63 63) u127 127),Z1112,Z1112⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z6881 u116 116),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3505,(R (R Z7754 u28 28) u104 104),Z3505,Z3505⟩⟩,⟨⟨(R u7 Z341 7),(R Z5294 u117 117),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1288,Z6188,Z1288,Z1288⟩,⟨Z2454,(R Z7019 u99 99),Z2454,Z2454⟩,Z3741⟩,⟨⟨Z646,(R Z5426 u91 91),Z646,Z646⟩,⟨(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R Z6516 u104 104),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64)⟩,⟨Z2735,(R Z7258 u99 99),Z2735,Z2735⟩,(R Z4196 u91 91)⟩,⟨⟨(R u84 Z894 84),(R (R Z5662 u63 63) u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R (R (R Z1865 u99 99) u104 104) u116 116),Z6756,(R (R (R Z1865 u99 99) u104 104) u116 116),(R (R (R Z1865 u99 99) u104 104) u116 116)⟩,⟨(R u57 (R u43 Z3034 43) 57),(R (R Z7547 u99 99) u104 104),(R u57 (R u43 Z3034 43) 57),(R u57 (R u43 Z3034 43) 57)⟩,Z4486⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5038 u117 117),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1146 7),Z5930,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u43 Z2200 43),Z6898,(R u43 Z2200 43),(R u43 Z2200 43)⟩,⟨Z3570,(R Z7781 u99 99),Z3570,Z3570⟩⟩,⟨⟨(R u65 Z427 65),(R Z5319 u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1360,Z6252,Z1360,Z1360⟩,⟨(R u121 Z2547 121),Z7062,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3801⟩,⟨⟨Z705,(R (R (R Z5487 u63 63) u91 91) u127 127),Z705,Z705⟩,⟨(R Z1706 u99 99),(R Z6584 u104 104),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R Z2849 u63 63),(R Z7290 u116 116),(R Z2849 u63 63),(R Z2849 u63 63)⟩,(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R Z942 u20 20),(R (R Z5706 u63 63) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1902,(R Z6799 u99 99),Z1902,Z1902⟩,⟨(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),Z7602,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64)⟩,Z4631⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28129 ok28129)
