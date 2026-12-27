import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1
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
private def s35380 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855446045267516456984) (lf 155653) (lf 155653)) (node (lf 53330676293663) (lf 1008918473160097856) (lf 53330676293663) (lf 53330676293663)) (node (lf 1859779) (lf 1130507971483648042) (lf 1859779) (lf 1859779)) (node (lf 58830449360938) (lf 855780693203468336) (lf 58830449360938) (lf 58830449360938))) (node (node (lf 774704907479523460) (lf 8855473069064303984668) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 1368103) (lf 8486511200076538052698) (lf 1368103) (lf 1368103)) (node (lf 130305886871749) (lf 134706147213416) (lf 130305886871749) (lf 130305886871749)) (lf 2007269)) (node (node (lf 117110136283283) (lf 1080962874132054068) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 1130485979237498892) (lf 7449485359) (lf 7449485359)) (node (lf 16577667223) (lf 882806691430170636) (lf 16577667223) (lf 16577667223)) (lf 3293463)) (node (node (lf 50029725442067) (lf 1080976068271767606) (lf 50029725442067) (lf 50029725442067)) (node (lf 1098979476296204436) (lf 1130534358420930582) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332220182560) (lf 855785095008075808) (lf 53332220182560) (lf 53332220182560)) (lf 116556286296071))) (node (node (node (lf 1089541) (lf 8264952078723155656732) (lf 1089541) (lf 1089541)) (node (lf 123705863938193) (lf 125351439925312) (lf 123705863938193) (lf 123705863938193)) (node (lf 1026937276964839618) (lf 1130522265537675312) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 7449960495) (lf 107764488405060) (lf 7449960495) (lf 7449960495))) (node (node (lf 1187857) (lf 1080958476085542956) (lf 1187857) (lf 1187857)) (node (lf 12416589989) (lf 1026943868396666976) (lf 12416589989) (lf 12416589989)) (node (lf 1695947) (lf 828753600028393480) (lf 1695947) (lf 1695947)) (lf 2056379)) (node (node (lf 7822230220957885309060) (lf 918833288083767348) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 134699570298892) (lf 16040583343) (lf 16040583343)) (node (lf 66526963769369) (lf 828747003763834900) (lf 66526963769369) (lf 66526963769369)) (lf 3260711)) (node (node (lf 120409073868947) (lf 123152416636982) (lf 120409073868947) (lf 120409073868947)) (node (lf 34638576050203) (lf 137999044902938) (lf 34638576050203) (lf 34638576050203)) (node (lf 15504023779) (lf 972865487422292000) (lf 15504023779) (lf 15504023779)) (lf 8486204919017992585240))) (node (node (node (lf 13221601413) (lf 7527109337371195686940) (lf 13221601413) (lf 13221601413)) (node (lf 11476967587) (lf 981896877006602316) (lf 11476967587) (lf 11476967587)) (node (lf 7047159889) (lf 16845832296) (lf 7047159889) (lf 7047159889)) (node (lf 62129386946608) (lf 8781532989073698357310) (lf 62129386946608) (lf 62129386946608))) (node (node (lf 11879587985) (lf 8855355984270085161004) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267569981440010) (lf 131949449314410) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 74773770665992) (lf 6107586579) (lf 6107586579)) (lf 17248944352)) (node (node (lf 18143619768329) (lf 8855464075059188760628) (lf 18143619768329) (lf 18143619768329)) (node (lf 16174686381) (lf 134702523645972) (lf 16174686381) (lf 16174686381)) (node (lf 122610245066907) (lf 7969714098252183502870) (lf 122610245066907) (lf 122610245066907)) (lf 3342667)) (node (node (lf 88521223397517) (lf 1026922976333267002) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 1130534359092019232) (lf 35738356244535) (lf 35738356244535)) (node (lf 1099004218327990436) (lf 855785095410728998) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 810731503863889944))) (node (node (node (lf 614411) (lf 8486457122796149047324) (lf 614411) (lf 614411)) (node (lf 12148056227) (lf 981901275053113428) (lf 12148056227) (lf 12148056227)) (node (lf 120410282221763) (lf 1130522267282505802) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023669) (lf 972885278631592004) (lf 2023669) (lf 2023669))) (node (node (lf 1220629) (lf 8486529189186280128556) (lf 1220629) (lf 1220629)) (node (lf 26391299260428) (lf 1103478674856214536) (lf 26391299260428) (lf 26391299260428)) (node (lf 48384216432660) (lf 8191020978444014092300) (lf 48384216432660) (lf 48384216432660)) (lf 3195149)) (node (node (lf 88520954912905) (lf 102262634922038) (lf 88520954912905) (lf 88520954912905)) (node (lf 12550824099) (lf 1130491477466808342) (lf 12550824099) (lf 12550824099)) (node (lf 15101321435) (lf 1071939182069088278) (lf 15101321435) (lf 15101321435)) (lf 94566053412871)) (node (node (lf 4228112407) (lf 8855419042361449857082) (lf 4228112407) (lf 4228112407)) (node (lf 35738356162593) (lf 1130496976098770982) (lf 35738356162593) (lf 35738356162593)) (node (lf 66527500755045) (lf 972878685991010346) (lf 66527500755045) (lf 66527500755045)) (lf 8412634115505134338072)))) (node (node (node (node (lf 286731) (lf 1026904285978066968) (lf 286731) (lf 286731)) (node (lf 35736342700049) (lf 1026937269984591936) (lf 35736342700049) (lf 35736342700049)) (node (lf 55530505150531) (lf 1103500667370799146) (lf 55530505150531) (lf 55530505150531)) (node (lf 15906676941) (lf 972874283515314224) (lf 15906676941) (lf 15906676941))) (node (node (lf 918828892453707908) (lf 1080949680529866780) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 10847144912193109417990) (lf 8486529214475047567450) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129756131049668) (lf 7010429355525432049672) (lf 129756131049668) (lf 129756131049668)) (lf 991351)) (node (node (lf 99516071190661) (lf 8412553066105004310580) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243495) (lf 1130491476795719692) (lf 4228243495) (lf 4228243495)) (node (lf 1826967) (lf 1071957875780075532) (lf 1826967) (lf 1826967)) (lf 3326235)) (node (node (lf 85231410240267290920763402) (lf 1026937269984591926) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 65425170161703) (lf 1130494776270176282) (lf 65425170161703) (lf 65425170161703)) (node (lf 140752589668568) (lf 972878685319921696) (lf 140752589668568) (lf 140752589668568)) (lf 1080987063388209163))) (node (node (node (lf 4630585349) (lf 8855247889082935050268) (lf 4630585349) (lf 4630585349)) (node (lf 1008894837821505680) (lf 1080990361923141696) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 8412670172895966150788) (lf 1130534360165761072) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 132507192058031) (lf 122058139484240) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 5435957261) (lf 8043618180232095678508) (lf 5435957261) (lf 5435957261)) (node (lf 828759099600830600) (lf 1080987063388291168) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1958095) (lf 101164197216264) (lf 1958095) (lf 1958095)) (lf 2105581)) (node (node (lf 10256632915856673923090) (lf 954862084163272756) (lf 10256632915856673923090) (lf 10256632915856673923090)) (node (lf 62126769446959) (lf 137998105378828) (lf 62126769446959) (lf 62126769446959)) (node (lf 15101272217) (lf 7969714097152671875092) (lf 15101272217) (lf 15101272217)) (lf 3244331)) (node (node (lf 981886983818403986) (lf 125351439925302) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 34088820228122) (lf 1130496975696117792) (lf 34088820228122) (lf 34088820228122)) (node (lf 15504007331) (lf 855785095276511268) (lf 15504007331) (lf 15504007331)) (lf 6862963498122637312024))) (node (node (node (lf 73735) (lf 837755299711893532) (lf 73735) (lf 73735)) (node (lf 12013854883) (lf 1008918474770874444) (lf 12013854883) (lf 12013854883)) (node (lf 1663051) (lf 1130514569895690302) (lf 1663051) (lf 1663051)) (node (lf 1153054011731837104) (lf 104460584615998) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570207763) (lf 954857686116761644) (lf 5570207763) (lf 5570207763)) (node (lf 95669055742114) (lf 1130484879457419272) (lf 95669055742114) (lf 95669055742114)) (node (lf 14295916691) (lf 5682263784414951669772) (lf 14295916691) (lf 14295916691)) (lf 3227907)) (node (node (lf 48930482233365) (lf 1080962874132480052) (lf 48930482233365) (lf 48930482233365)) (node (lf 1466419) (lf 1103489670777962516) (lf 1466419) (lf 1466419)) (node (lf 1126021967331868826) (lf 7453250300183650320406) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3277151)) (node (node (lf 87971467575444) (lf 102262634971194) (lf 87971467575444) (lf 87971467575444)) (node (lf 35738356211743) (lf 1103478676735262756) (lf 35738356211743) (lf 35738356211743)) (node (lf 61029942616103) (lf 972878685722574886) (lf 61029942616103) (lf 61029942616103)) (lf 1026904284635512856))) (node (node (node (lf 42334217805837) (lf 981870487788011548) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436579) (lf 8855446078252865290324) (lf 125906229436579) (lf 125906229436579)) (node (lf 119860593524939) (lf 1130534361910591562) (lf 119860593524939) (lf 119860593524939)) (node (lf 2007219) (lf 1071975465952673872) (lf 2007219) (lf 2007219))) (node (node (lf 46731190542357) (lf 1035922480349102124) (lf 46731190542357) (lf 46731190542357)) (node (lf 95119232770189) (lf 1130507969201946632) (lf 95119232770189) (lf 95119232770189)) (node (lf 119311307415701) (lf 7010456379322219577356) (lf 119311307415701) (lf 119311307415701)) (lf 3162383)) (node (node (lf 119307280490633) (lf 123151745286198) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 1130500273559961622) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101321375) (lf 828753601236353050) (lf 15101321375) (lf 15101321375)) (lf 102258474139655)) (node (node (lf 10805829783) (lf 1008908579166224442) (lf 10805829783) (lf 10805829783)) (node (lf 35738289045536) (lf 1130507971215212582) (lf 35738289045536) (lf 35738289045536)) (node (lf 8121032807) (lf 7453340383171314171946) (lf 8121032807) (lf 8121032807)) (lf 8043735262827291246616)))) (node (node (node (node (lf 77978150488493595035746308) (lf 83570937643032) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 87046200935750735069642768) (lf 1008926169741606976) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 55531042086981) (lf 138000118644778) (lf 55531042086981) (lf 55531042086981)) (node (lf 1957999) (lf 909831590682116158) (lf 1957999) (lf 1957999))) (node (node (lf 81605370723245044590002182) (lf 8486313016404165951532) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 15503581351) (lf 8855473103149164445786) (lf 15503581351) (lf 15503581351)) (node (lf 129756131000460) (lf 828744803935240200) (lf 129756131000460) (lf 129756131000460)) (lf 974903)) (node (node (lf 117108525670533) (lf 954862082686713908) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702695) (lf 1103475376589717516) (lf 11879702695) (lf 11879702695)) (node (lf 6510288981) (lf 855760901994168332) (lf 6510288981) (lf 6510288981)) (lf 3277089)) (node (node (lf 87421711769747) (lf 116556286296118) (lf 87421711769747) (lf 87421711769747)) (node (lf 531458844581576726) (lf 138001058578458) (lf 531458844581576726) (lf 531458844581576726)) (node (lf 140752589619360) (lf 7231979448788838760480) (lf 140752589619360) (lf 140752589619360)) (lf 8053932039))) (node (node (node (lf 2483200005) (lf 918820090991263772) (lf 2483200005) (lf 2483200005)) (node (lf 2617548835) (lf 131949449314368) (lf 2617548835) (lf 2617548835)) (node (lf 1892559) (lf 138002266783818) (lf 1892559) (lf 1892559)) (node (lf 131407076245678) (lf 118759604682840) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 3288604689) (lf 981879282807078956) (lf 3288604689) (lf 3288604689)) (node (lf 101166882275464) (lf 8855473108646722584676) (lf 101166882275464) (lf 101166882275464)) (node (lf 7583965261) (lf 7231979435594699227144) (lf 7583965261) (lf 7583965261)) (lf 7986864191)) (node (node (lf 10268893331) (lf 981883682867068980) (lf 10268893331) (lf 10268893331)) (node (lf 11215908654132681342992) (lf 1130491477332590612) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 52232909905995) (lf 7010528441314304147476) (lf 52232909905995) (lf 52232909905995)) (lf 3211569)) (node (node (lf 18143888236557) (lf 1080990361923141686) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1130507970812559392) (lf 105015911211163) (lf 105015911211163)) (node (lf 57181383442500) (lf 855774094523088932) (lf 57181383442500) (lf 57181383442500)) (lf 8412490000317058220056))) (node (node (node (lf 1677860873) (lf 1026906483658850332) (lf 1677860873) (lf 1677860873)) (node (lf 8338730055520019054755) (lf 1026932873280389196) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 58829979639883) (lf 1130525565012131902) (lf 58829979639883) (lf 58829979639883)) (node (lf 140753663525040) (lf 8781623061066245931070) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10403094675) (lf 8486484153190006341676) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 1130488177992351752) (lf 1417261) (lf 1417261)) (node (lf 14698569923) (lf 6272559594774731063308) (lf 14698569923) (lf 14698569923)) (lf 3318163)) (node (node (lf 84122774184073) (lf 918836583665713206) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557187603) (lf 1103500665894404116) (lf 3557187603) (lf 3557187603)) (node (lf 1826911) (lf 999900282413105174) (lf 1826911) (lf 1826911)) (lf 3285391)) (node (node (lf 1302559) (lf 8265096210403906191418) (lf 1302559) (lf 1302559)) (node (lf 4228341815) (lf 1130507971080994852) (lf 4228341815) (lf 4228341815)) (node (lf 131407143526567) (lf 7231979452087373643814) (lf 131407143526567) (lf 131407143526567)) (lf 837753097870065688))) (node (node (node (lf 112709673787525) (lf 1008892085552283676) (lf 112709673787525) (lf 112709673787525)) (node (lf 12148056197) (lf 8855464092651374805076) (lf 12148056197) (lf 12148056197)) (node (lf 44535388921925) (lf 134706147213392) (lf 44535388921925) (lf 44535388921925)) (lf 2023603)) (node (node (lf 46732801122309) (lf 98960341909556) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693907620) (lf 137997836746760) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 1098995421161226388) (lf 828752500785184780) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 3293455)) (node (node (lf 119309428072601) (lf 131948912050230) (lf 119309428072601) (lf 119309428072601)) (node (lf 3557064724) (lf 1130514567211335702) (lf 3557064724) (lf 3557064724)) (node (lf 1843297) (lf 882806692369694746) (lf 1843297) (lf 1843297)) (lf 102258876825611)) (node (node (lf 12819095707) (lf 1026922977675739194) (lf 12819095707) (lf 12819095707)) (node (lf 5570650179) (lf 1130522264866586662) (lf 5570650179) (lf 5570650179)) (node (lf 8121098345) (lf 8781559999676346351658) (lf 8121098345) (lf 8121098345)) (lf 954846691000483864)))) (node (node (node (node (lf 1335443) (lf 774704904928591900) (lf 1335443) (lf 1335443)) (node (lf 123705863954589) (lf 119854821228608) (lf 123705863954589) (lf 123705863954589)) (node (lf 125908377247941) (lf 1130514568956166192) (lf 125908377247941) (lf 125908377247941)) (node (lf 7584211023) (lf 1071961177267748926) (lf 7584211023) (lf 7584211023))) (node (node (lf 1433759) (lf 1008900880973873196) (lf 1433759) (lf 1433759)) (node (lf 11208532105) (lf 1080983765390327898) (lf 11208532105) (lf 11208532105)) (node (lf 7449747535) (lf 828750301493461000) (lf 7449747535) (lf 7449747535)) (lf 8121139304)) (node (node (lf 7822122132367603810436) (lf 1080962874132135988) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 134702523580428) (lf 12819226795) (lf 12819226795)) (node (lf 5973385241) (lf 1071933684510949388) (lf 5973385241) (lf 5973385241)) (lf 3227941)) (node (node (lf 120407060603027) (lf 1080983764853276726) (lf 120407060603027) (lf 120407060603027)) (node (lf 12416614552) (lf 137999044706330) (lf 12416614552) (lf 12416614552)) (node (lf 6778806339) (lf 855771897110446112) (lf 6778806339) (lf 6778806339)) (lf 6641530511643681980440))) (node (node (node (lf 11074084997) (lf 85769020948508) (lf 11074084997) (lf 11074084997)) (node (lf 6644097059) (lf 8855392030659290234956) (lf 6644097059) (lf 6644097059)) (node (lf 5436383241) (lf 138003206307928) (lf 5436383241) (lf 5436383241)) (node (lf 62129856716849) (lf 7453367415764194721854) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10805715085) (lf 7822338316140471222316) (lf 10805715085) (lf 10805715085)) (node (lf 58827831877675) (lf 1080989262948466788) (lf 58827831877675) (lf 58827831877675)) (node (lf 1728595) (lf 882780299124572168) (lf 1728595) (lf 1728595)) (lf 7919747134)) (node (node (lf 1253401) (lf 8855446060660679245876) (lf 1253401) (lf 1253401)) (node (lf 11879702701) (lf 1103475377126588436) (lf 11879702701) (lf 11879702701)) (node (lf 51683154083914) (lf 855765298430066708) (lf 51683154083914) (lf 51683154083914)) (lf 3244351)) (node (node (lf 17594132414476) (lf 131949449314358) (lf 17594132414476) (lf 17594132414476)) (node (lf 1126004372998013082) (lf 1103500666699710496) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 125909316706469) (lf 1071946878650482724) (lf 125909316706469) (lf 125909316706469)) (lf 7822230218754297856024))) (node (node (node (lf 83572548509828) (lf 918820093004709916) (lf 83572548509828) (lf 83572548509828)) (node (lf 55528894341157) (lf 112158239965260) (lf 55528894341157) (lf 55528894341157)) (node (lf 99740291233317385855918090) (lf 134703328395332) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 811091) (lf 7969903274725300846660) (lf 811091) (lf 811091))) (node (node (lf 12013723795) (lf 8486511174787770613804) (lf 12013723795) (lf 12013723795)) (node (lf 26941055082509) (lf 1130493675550572552) (lf 26941055082509) (lf 26941055082509)) (node (lf 48933972254741) (lf 7231790286609372577804) (lf 48933972254741) (lf 48933972254741)) (lf 3227913)) (node (node (lf 101715631349911) (lf 1026922976333217846) (lf 101715631349911) (lf 101715631349911)) (node (lf 3959840787) (lf 137998642249748) (lf 3959840787) (lf 3959840787)) (node (lf 6510338079) (lf 855766399552307222) (lf 6510338079) (lf 6510338079)) (lf 83570936971275)) (node (node (lf 6375612447) (lf 8855392020763685584954) (lf 6375612447) (lf 6375612447)) (node (lf 12819316894) (lf 1103500666968145956) (lf 12819316894) (lf 12819316894)) (node (lf 16040911015) (lf 972868785957175334) (lf 16040911015) (lf 16040911015)) (lf 1026904284635594776))) (node (node (node (lf 95118293049477) (lf 1026906484061798428) (lf 95118293049477) (lf 95118293049477)) (node (lf 125906229502117) (lf 1035944470581657684) (lf 125906229502117) (lf 125906229502117)) (node (lf 43985633099844) (lf 1130534362850115672) (lf 43985633099844) (lf 43985633099844)) (lf 1859795)) (node (node (lf 99516071190675) (lf 1008905279020384308) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 134699302060040) (lf 1433647) (lf 1433647)) (node (lf 16577716441) (lf 7453250294686092181516) (lf 16577716441) (lf 16577716441)) (lf 3162391)) (node (node (lf 7969822190145161576596) (lf 1008918473160097846) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1098979476296319140) (lf 1130522263792844822) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287299617) (lf 828753601639006240) (lf 53332287299617) (lf 53332287299617)) (lf 102262634921995)) (node (node (lf 14966841503) (lf 1080966172667363386) (lf 14966841503) (lf 14966841503)) (node (lf 14161584323) (lf 1130534359494672422) (lf 14161584323) (lf 14161584323)) (node (lf 58830516477995) (lf 999900284157935664) (lf 58830516477995) (lf 58830516477995)) (lf 981868289704280088))))) (node (node (node (node (node (lf 286725) (lf 1008889887468552216) (lf 286725) (lf 286725)) (node (lf 35736342732825) (lf 1026932871938015296) (lf 35736342732825) (lf 35736342732825)) (node (lf 14161633475) (lf 1130514568553513002) (lf 14161633475) (lf 14161633475)) (node (lf 16175177957) (lf 882802290967740464) (lf 16175177957) (lf 16175177957))) (node (node (lf 918820095555379332) (lf 1035913684256079900) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 10846928735012479320070) (lf 1008926170412744794) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 112713566560397) (lf 138004682096744) (lf 112713566560397) (lf 112713566560397)) (lf 2007253)) (node (node (lf 86321931657349) (lf 98964100005940) (lf 86321931657349) (lf 86321931657349)) (node (lf 3154468903) (lf 1103466580496564236) (lf 3154468903) (lf 3154468903)) (node (lf 1827027) (lf 909828289194442764) (lf 1827027) (lf 1827027)) (lf 3195163)) (node (node (lf 50031738724379) (lf 112158239719478) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638307680295) (lf 1103469879971020826) (lf 34638307680295) (lf 34638307680295)) (node (lf 123710025179297) (lf 882806692772347936) (lf 123710025179297) (lf 123710025179297)) (lf 116556286296075))) (node (node (node (lf 872488965) (lf 8412526031313100505116) (lf 872488965) (lf 872488965)) (node (lf 725166411895472272) (lf 1080989262411497536) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 954875284410613892) (lf 1130525564072607792) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 7449927759) (lf 111063023091786) (lf 7449927759) (lf 7449927759))) (node (node (lf 1140957193) (lf 94566053494828) (lf 1140957193) (lf 1140957193)) (node (lf 11879620745) (lf 1035951066711900256) (lf 11879620745) (lf 11879620745)) (node (lf 14966972619) (lf 7010528434717234380808) (lf 14966972619) (lf 14966972619)) (lf 2105595)) (node (node (lf 1237015) (lf 8265096207105371308084) (lf 1237015) (lf 1237015)) (node (lf 8781505959783715651750) (lf 137998105182220) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120901657) (lf 7010456383720266088468) (lf 8120901657) (lf 8120901657)) (lf 3309863)) (node (node (lf 837756402579759250) (lf 1080987063388209206) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 32439015923739) (lf 1130534358689366042) (lf 32439015923739) (lf 32439015923739)) (node (lf 15369789635) (lf 1071944679627227168) (lf 15369789635) (lf 15369789635)) (lf 8855139800492854706200))) (node (node (node (lf 11074183301) (lf 8043618171436002656284) (lf 11074183301) (lf 11074183301)) (node (lf 12013838499) (lf 8486511192379956658252) (lf 12013838499) (lf 12013838499)) (node (lf 5973352457) (lf 134706147819630) (lf 5973352457) (lf 5973352457)) (node (lf 132507192107185) (lf 909831585313407038) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1204243) (lf 918828890037256236) (lf 1204243) (lf 1204243)) (node (lf 102816082665643) (lf 1103458883646619656) (lf 102816082665643) (lf 102816082665643)) (node (lf 1745107) (lf 972852293282758664) (lf 1745107) (lf 1745107)) (lf 3162371)) (node (node (lf 48930482233367) (lf 1026919679140855860) (lf 48930482233367) (lf 48930482233367)) (node (lf 132503030833297) (lf 138001058529300) (lf 132503030833297) (lf 132503030833297)) (node (lf 122610245001371) (lf 720658410730946582) (lf 122610245001371) (lf 122610245001371)) (lf 3178833)) (node (node (lf 86322065875085) (lf 1035930175722225722) (lf 86322065875085) (lf 86322065875085)) (node (lf 35738356244527) (lf 1130494776941264932) (lf 35738356244527) (lf 35738356244527)) (node (lf 9003074083391570215076) (lf 882806693175001126) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 837753097467379736))) (node (node (node (lf 1155085) (lf 954848890023739420) (lf 1155085) (lf 1155085)) (node (lf 15369281699) (lf 8412724220483030745172) (lf 15369281699) (lf 15369281699)) (node (lf 120410416439491) (lf 1130525565817438282) (lf 120410416439491) (lf 120410416439491)) (node (lf 2056437) (lf 999906876395864132) (lf 2056437) (lf 2056437))) (node (node (lf 29139004465171) (lf 8855464070661142249516) (lf 29139004465171) (lf 29139004465171)) (node (lf 97318390292645) (lf 1130500272620437512) (lf 97318390292645) (lf 97318390292645)) (node (lf 119311307530437) (lf 666609717644263436) (lf 119311307530437) (lf 119311307530437)) (lf 3244301)) (node (node (lf 101715631349909) (lf 112155286831158) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824083) (lf 1130493676490096662) (lf 12550824083) (lf 12550824083)) (node (lf 123710025195727) (lf 828750302701420570) (lf 123710025195727) (lf 123710025195727)) (lf 94566053412875)) (node (node (lf 6375596055) (lf 981886981401952314) (lf 6375596055) (lf 6375596055)) (node (lf 35738289045536) (lf 1130500274633703462) (lf 35738289045536) (lf 35738289045536)) (node (lf 7047274597) (lf 101166479114282) (lf 7047274597) (lf 7047274597)) (lf 8486421091800106762264)))) (node (node (node (node (lf 286739) (lf 8855473066865280729112) (lf 286739) (lf 286739)) (node (lf 53330676293657) (lf 1035944469373550656) (lf 53330676293657) (lf 53330676293657)) (node (lf 5704884293) (lf 1130522265135022122) (lf 5704884293) (lf 5704884293)) (node (lf 15906676909) (lf 8781623053369664536624) (lf 15906676909) (lf 15906676909))) (node (node (lf 385035) (lf 810742494550982700) (lf 385035) (lf 385035)) (node (lf 88859811120685952352403462) (lf 8855464095949909688410) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713499443340) (lf 666607517010395144) (lf 112713499443340) (lf 112713499443340)) (lf 8121147495)) (node (node (lf 117108257235077) (lf 837768493851426868) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468967) (lf 1103472078054785036) (lf 7449468967) (lf 7449468967)) (node (lf 2023575) (lf 7231979437793722482700) (lf 2023575) (lf 2023575)) (lf 3178785)) (node (node (lf 85232590831888008332066826) (lf 1035944469373550646) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 65425170161687) (lf 1130496975293464602) (lf 65425170161687) (lf 65425170161687)) (node (lf 123709958062240) (lf 999900283084193824) (lf 123709958062240) (lf 123709958062240)) (lf 123153356161031))) (node (node (node (lf 1409392645) (lf 810733702887145500) (lf 1409392645) (lf 1409392645)) (node (lf 1008894837821472912) (lf 126451891093568) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1026937276964839556) (lf 134702926594110) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 131957436235982) (lf 12348883024) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 2214731785) (lf 837764095804915756) (lf 2214731785) (lf 2214731785)) (node (lf 101166882275492) (lf 123153356243040) (lf 101166882275492) (lf 101166882275492)) (node (lf 16040845519) (lf 972878683709308936) (lf 16040845519) (lf 16040845519)) (lf 2007277)) (node (node (lf 10256632912558071889926) (lf 8855392017465150701620) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 35737416605713) (lf 1130534357749841932) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709622493337) (lf 720657311219318804) (lf 123709622493337) (lf 123709622493337)) (lf 3260715)) (node (node (lf 981886983952621714) (lf 1080989262411497526) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 32438948806682) (lf 1130500274231050272) (lf 32438948806682) (lf 32438948806682)) (node (lf 1876069) (lf 972878685588357156) (lf 1876069) (lf 1876069)) (lf 7527046284777389129752))) (node (node (node (lf 188423) (lf 8855274910680699322396) (lf 188423) (lf 188423)) (node (lf 15235080355) (lf 8486529206778466173004) (lf 15235080355) (lf 15235080355)) (node (lf 50032947060803) (lf 138001460625470) (lf 50032947060803) (lf 50032947060803)) (node (lf 132507124990128) (lf 1071961172301447230) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 1812127763) (lf 8855392013067104190508) (lf 1812127763) (lf 1812127763)) (node (lf 102266259734699) (lf 1103464381204840456) (lf 102266259734699) (lf 102266259734699)) (node (lf 1794259) (lf 5903624713299868942348) (lf 1794259) (lf 1794259)) (lf 3252619)) (node (node (lf 48929945329673) (lf 98964100431924) (lf 48929945329673) (lf 48929945329673)) (node (lf 3691421747) (lf 1130514567077117972) (lf 3691421747) (lf 3691421747)) (node (lf 1126021967331803290) (lf 855785094336987158) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3318163)) (node (node (lf 87971467575436) (lf 7822338323837052616762) (lf 87971467575436) (lf 87971467575436)) (node (lf 4362592311) (lf 1130500274499485732) (lf 4362592311) (lf 4362592311)) (node (lf 61029808365607) (lf 999900283486847014) (lf 61029808365607) (lf 61029808365607)) (lf 1035911484024471576))) (node (node (node (lf 80999653353768227677749252) (lf 981870488727535644) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 12148121765) (lf 1008922872817385556) (lf 12148121765) (lf 12148121765)) (node (lf 119860459299010) (lf 138003608223824) (lf 119860459299010) (lf 119860459299010)) (node (lf 2056439) (lf 130849266532432) (lf 2056439) (lf 2056439))) (node (node (lf 46732801155093) (lf 1080958476085968940) (lf 46732801155093) (lf 46732801155093)) (node (lf 130303739125901) (lf 1103489669972656136) (lf 130303739125901) (lf 130303739125901)) (node (lf 1098997070630109380) (lf 828750301761896460) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3211535)) (node (node (lf 119309428007061) (lf 125351036977206) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557179428) (lf 134702523662358) (lf 3557179428) (lf 3557179428)) (node (lf 14967070927) (lf 828759098794573850) (lf 14967070927) (lf 14967070927)) (lf 4295409675)) (node (node (lf 12819112095) (lf 8486529196882861523002) (lf 12819112095) (lf 12819112095)) (node (lf 4362469408) (lf 1130514568285077542) (lf 4362469408) (lf 4362469408)) (node (lf 66528037642341) (lf 855777393057972266) (lf 66528037642341) (lf 66528037642341)) (lf 8265096191712208519192)))) (node (node (node (node (lf 1204357) (lf 1080947481506611224) (lf 1204357) (lf 1204357)) (node (lf 87046201075363972919820304) (lf 1035947767908483136) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289283) (lf 1130534359763107882) (lf 117111747289283) (lf 117111747289283)) (node (lf 62129856929895) (lf 104465953325118) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 1302673) (lf 810742498980167724) (lf 1302673) (lf 1302673)) (node (lf 126455515504802) (lf 1035947769116541018) (lf 126455515504802) (lf 126455515504802)) (node (lf 1695823) (lf 675614716265152520) (lf 1695823) (lf 1695823)) (lf 7986798647)) (node (node (lf 117110136348821) (lf 1008905279020466228) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 1130496974353940492) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 8781505939988143390732) (lf 66526963769429) (lf 66526963769429)) (lf 3326241)) (node (node (lf 102815008792731) (lf 1008926169741606966) (lf 102815008792731) (lf 102815008792731)) (node (lf 531454995955236886) (lf 1130507970409906202) (lf 531454995955236886) (lf 531454995955236886)) (node (lf 1859683) (lf 855771895499833376) (lf 1859683) (lf 1859683)) (lf 8053932043))) (node (node (node (lf 4630814725) (lf 1008892084880850972) (lf 4630814725) (lf 4630814725)) (node (lf 2885984291) (lf 8265096220299510841420) (lf 2885984291) (lf 2885984291)) (node (lf 15436726466) (lf 16443179088) (lf 15436726466) (lf 15436726466)) (node (lf 1974385) (lf 1071975470918910040) (lf 1974385) (lf 1974385))) (node (node (lf 5436088337) (lf 1026915279751872556) (lf 5436088337) (lf 5436088337)) (node (lf 101166882259080) (lf 1035953266674679908) (lf 101166882259080) (lf 101166882259080)) (node (lf 62128917192781) (lf 7969849198544423469064) (lf 62128917192781) (lf 62128917192781)) (lf 7986733119)) (node (node (lf 10671562903) (lf 8412724202890844700724) (lf 10671562903) (lf 10671562903)) (node (lf 11216124826914795126800) (lf 1103472078591655956) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 52232909905947) (lf 855785094202769428) (lf 52232909905947) (lf 52232909905947)) (lf 3244337)) (node (node (lf 15944730714125) (lf 126451891093558) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1130514567882424352) (lf 102816351084699) (lf 102816351084699)) (node (lf 57181383442468) (lf 855774096133701668) (lf 57181383442468) (lf 57181383442468)) (lf 8486276976612030644248))) (node (node (node (lf 9739988966106397196292) (lf 1035913683047809052) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1351717) (lf 8855473095452583051340) (lf 1351717) (lf 1351717)) (node (lf 58829979607107) (lf 138001460822078) (lf 58829979607107) (lf 58829979607107)) (node (lf 974947) (lf 999903577860980798) (lf 974947) (lf 974947))) (node (node (lf 12013707411) (lf 981879283881033772) (lf 12013707411) (lf 12013707411)) (node (lf 26941055131685) (lf 1103469878763061256) (lf 26941055131685) (lf 26941055131685)) (node (lf 14698569875) (lf 6493920523659648335884) (lf 14698569875) (lf 14698569875)) (lf 3350935)) (node (node (lf 101715094462613) (lf 954865381221548086) (lf 101715094462613) (lf 101715094462613)) (node (lf 3959873587) (lf 1103503964429336596) (lf 3959873587) (lf 3959873587)) (node (lf 53332690034767) (lf 101165136936982) (lf 53332690034767) (lf 53332690034767)) (lf 3252619)) (node (node (lf 2214846491) (lf 8412670162993851039802) (lf 2214846491) (lf 2214846491)) (node (lf 4228309039) (lf 1130514568150859812) (lf 4228309039) (lf 4228309039)) (node (lf 15504007335) (lf 855775195645329446) (lf 15504007335) (lf 15504007335)) (lf 8855274908481676066840))) (node (node (node (lf 95118293082253) (lf 8855446047466539712540) (lf 95118293082253) (lf 95118293082253)) (node (lf 15369412773) (lf 1026937271326900308) (lf 15369412773) (lf 15369412773)) (node (lf 44535388921869) (lf 138004682096720) (lf 44535388921869) (lf 44535388921869)) (lf 2056419)) (node (node (lf 83417800140907063963435012) (lf 918833285130797108) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1062946280693907596) (lf 1130522262853320712) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1098997070629994644) (lf 7010501415318493364236) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 3326223)) (node (node (lf 119309428007049) (lf 8053588022) (lf 119309428007049) (lf 119309428007049)) (node (lf 101716973740181) (lf 134700241387542) (lf 101716973740181) (lf 101716973740181)) (node (lf 53332690018385) (lf 972878684917268506) (lf 53332690018385) (lf 53332690018385)) (lf 102261695397895)) (node (node (lf 14966579355) (lf 1035930175990972474) (lf 14966579355) (lf 14966579355)) (node (lf 6644392003) (lf 1130525563401519142) (lf 6644392003) (lf 6644392003)) (node (lf 13282196226605860044900) (lf 999892582073499690) (lf 13282196226605860044900) (lf 13282196226605860044900)) (lf 8855392002071987912728)))) (node (node (node (node (lf 1597587) (lf 8855211860285916020764) (lf 1597587) (lf 1597587)) (node (lf 123705863954585) (lf 1026943867054456896) (lf 123705863954585) (lf 123705863954585)) (node (lf 117111747289221) (lf 134701986218032) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960551) (lf 909834889216999492) (lf 7449960551) (lf 7449960551))) (node (node (lf 1695903) (lf 1026915279751790636) (lf 1695903) (lf 1695903)) (node (lf 12416589991) (lf 8486529217773582450784) (lf 12416589991) (lf 12416589991)) (node (lf 6375989323) (lf 7010483398720960593928) (lf 6375989323) (lf 6375989323)) (lf 8121139288)) (node (node (lf 7822230220957885309074) (lf 98964100087860) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452267) (lf 138001058463756) (lf 16040452267) (lf 16040452267)) (node (lf 66526426865689) (lf 828744804740546580) (lf 66526426865689) (lf 66526426865689)) (lf 3162407)) (node (node (lf 120409073885339) (lf 119854821228598) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 1130522264061280282) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 7453367399271520305184) (lf 7181492323) (lf 7181492323)) (lf 702645109048705048))) (node (node (node (lf 13221568645) (lf 1080949679992520732) (lf 13221568645) (lf 13221568645)) (node (lf 3422904355) (lf 954875279242330188) (lf 3422904355) (lf 3422904355)) (node (lf 7047159877) (lf 134705074077790) (lf 7047159877) (lf 7047159877)) (node (lf 62129454063665) (lf 882809985938522174) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 11879456909) (lf 8265060173910305767468) (lf 11879456909) (lf 11879456909)) (node (lf 90067113590792198824411146) (lf 1080990361923174502) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 7969876220142187741192) (lf 6107603027) (lf 6107603027)) (lf 7919616062)) (node (node (lf 18143619768341) (lf 1008905280631341108) (lf 18143619768341) (lf 18143619768341)) (node (lf 132503030849709) (lf 1130496974890811412) (lf 132503030849709) (lf 132503030849709)) (node (lf 51683154083866) (lf 855765300040679444) (lf 51683154083866) (lf 51683154083866)) (lf 3277119)) (node (node (lf 15944663597068) (lf 954865381221597242) (lf 15944663597068) (lf 15944663597068)) (node (lf 1126002723126591642) (lf 1130525562998865952) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 130307497435301) (lf 828755801064947750) (lf 130307497435301) (lf 130307497435301)) (lf 8264952076524132401176))) (node (node (node (lf 106507) (lf 918820093944234012) (lf 106507) (lf 106507)) (node (lf 10773132750418740527108) (lf 1080976068808933452) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 99740291233317385788735498) (lf 134703328591940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 811059) (lf 909834883848290372) (lf 811059) (lf 811059))) (node (node (lf 12013756563) (lf 1008900881645305900) (lf 12013756563) (lf 12013756563)) (node (lf 26391299309604) (lf 1103473177297993736) (lf 26391299309604) (lf 26391299309604)) (node (lf 48384216547396) (lf 7453151215494289850380) (lf 48384216547396) (lf 48384216547396)) (lf 3260681)) (node (node (lf 119307817394327) (lf 1035930175722176566) (lf 119307817394327) (lf 119307817394327)) (node (lf 12550840499) (lf 1103512760522489876) (lf 12550840499) (lf 12550840499)) (node (lf 6376087631) (lf 882787995705966614) (lf 6376087631) (lf 6376087631)) (lf 85766202163207)) (node (node (lf 2080595991) (lf 954865383637680186) (lf 2080595991) (lf 2080595991)) (node (lf 105015844126878) (lf 1130525563267301412) (lf 105015844126878) (lf 105015844126878)) (node (lf 16577781927) (lf 1071947978162110502) (lf 16577781927) (lf 16577781927)) (lf 1080947480969347096))) (node (node (node (lf 112710479093893) (lf 8855464061865049227292) (lf 112710479093893) (lf 112710479093893)) (node (lf 125905692565637) (lf 1080980466318524500) (lf 125905692565637) (lf 125905692565637)) (node (lf 43985633099788) (lf 134705073422430) (lf 43985633099788) (lf 43985633099788)) (lf 1859763)) (node (node (lf 117108257235091) (lf 1026919677798301748) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 137997836943368) (lf 3288719403) (lf 3288719403)) (node (lf 14967054487) (lf 7010555458514021908492) (lf 14967054487) (lf 14967054487)) (lf 3211543)) (node (node (lf 7969822190145161576584) (lf 1026932871938015286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1098979476296319124) (lf 1130525562327777302) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 53332622901328) (lf 7010528447911373914144) (lf 53332622901328) (lf 53332622901328)) (lf 7114063879)) (node (node (lf 8191210140627843104918) (lf 102262635315258) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15235326147) (lf 1103478677137915946) (lf 15235326147) (lf 15235326147)) (node (lf 60480320979018) (lf 101166881767472) (lf 60480320979018) (lf 60480320979018)) (lf 8412724187497681911832))))) (node (node (node (node (node (lf 548869) (lf 8486529178191163850776) (lf 548869) (lf 548869)) (node (lf 53328528777241) (lf 112158239719488) (lf 53328528777241) (lf 53328528777241)) (node (lf 15235375299) (lf 134701583564842) (lf 15235375299) (lf 15235375299)) (node (lf 16175177933) (lf 8781560002974881234992) (lf 16175177933) (lf 16175177933))) (node (node (lf 918828891648401540) (lf 1080949679992946716) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 10847144907794593103878) (lf 8855446081551400173658) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 130305886871693) (lf 5460866824533992112136) (lf 130305886871693) (lf 130305886871693)) (lf 2007221)) (node (node (lf 99516339658901) (lf 837768491032854580) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 1130488178260787212) (lf 4228243499) (lf 4228243499)) (node (lf 1728663) (lf 101164465651724) (lf 1728663) (lf 1728663)) (lf 3244315)) (node (node (lf 50031738740763) (lf 981901273039798326) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307680279) (lf 1130491477735243802) (lf 34638307680279) (lf 34638307680279)) (node (lf 141302345490593) (lf 909828290536620064) (lf 141302345490593) (lf 141302345490593)) (lf 119854821228551))) (node (node (node (lf 1409359877) (lf 8486313007608072929308) (lf 1409359877) (lf 1409359877)) (node (lf 8264866511433774596240) (lf 125352379449408) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1026932878448541828) (lf 134701986414640) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 7449927727) (lf 972888582535184458) (lf 7449927727) (lf 7449927727))) (node (node (lf 2214731789) (lf 837764092986343468) (lf 2214731789) (lf 2214731789)) (node (lf 12416491657) (lf 8855473106447699329120) (lf 12416491657) (lf 12416491657)) (node (lf 16040714443) (lf 855785093397463048) (lf 16040714443) (lf 16040714443)) (lf 2056429)) (node (node (lf 84022336846697872777953286) (lf 8412670159695316156468) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1450033) (lf 1130525561656688652) (lf 1450033) (lf 1450033)) (node (lf 15101272277) (lf 828750302298767380) (lf 15101272277) (lf 15101272277)) (lf 3162411)) (node (node (lf 981871590655615122) (lf 123153356161078) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 34088820293674) (lf 1130493677161185312) (lf 34088820293674) (lf 34088820293674)) (node (lf 15369789603) (lf 828755800930730020) (lf 15369789603) (lf 15369789603)) (lf 702645112806801432))) (node (node (node (lf 13221666949) (lf 8264979100320919928860) (lf 13221666949) (lf 13221666949)) (node (lf 15235063971) (lf 1008918473831350348) (lf 15235063971) (lf 15235063971)) (node (lf 7047094281) (lf 138004682702958) (lf 7047094281) (lf 7047094281)) (node (lf 141303419363505) (lf 972881979022901310) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1543675923) (lf 8265096202707324796972) (lf 1543675923) (lf 1543675923)) (node (lf 102815948431523) (lf 1130480481410842632) (lf 102815948431523) (lf 102815948431523)) (node (lf 14698586323) (lf 1071931485487693832) (lf 14698586323) (lf 14698586323)) (lf 3187075)) (node (node (lf 48929945346057) (lf 8855473082258443518004) (lf 48929945346057) (lf 48929945346057)) (node (lf 16174686353) (lf 1103486372243030036) (lf 16174686353) (lf 16174686353)) (node (lf 120410684874907) (lf 828753600967917590) (lf 120410684874907) (lf 120410684874907)) (lf 3244369)) (node (node (lf 88521223348365) (lf 102261695447098) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592315) (lf 1103475378200330276) (lf 4362592315) (lf 4362592315)) (node (lf 1099008066820014244) (lf 909828290939273254) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 83567179120664))) (node (node (node (lf 24740152582149) (lf 8855392004271011168284) (lf 24740152582149) (lf 24740152582149)) (node (lf 99517413499043) (lf 8486511196778003169364) (lf 99517413499043) (lf 99517413499043)) (node (lf 981897982156300482) (lf 134703731245130) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2007267) (lf 1071964470836527172) (lf 2007267) (lf 2007267))) (node (node (lf 46732801122323) (lf 1026915281094344748) (lf 46732801122323) (lf 46732801122323)) (node (lf 97318390292621) (lf 134702523547656) (lf 97318390292621) (lf 97318390292621)) (node (lf 119311307530389) (lf 8781316788803793485836) (lf 119311307530389) (lf 119311307530389)) (lf 3260685)) (node (node (lf 119307817394325) (lf 116553870213174) (lf 119307817394325) (lf 119307817394325)) (node (lf 837768498751226002) (lf 1130494776001740822) (lf 837768498751226002) (lf 837768498751226002)) (node (lf 123710025195679) (lf 7010483408616565243930) (lf 123710025195679) (lf 123710025195679)) (lf 98964099989511)) (node (node (lf 6375858207) (lf 8412724206189379584058) (lf 6375858207) (lf 6375858207)) (node (lf 4362584112) (lf 134702523793446) (lf 4362584112) (lf 4362584112)) (node (lf 66528037642343) (lf 1071957877793341482) (lf 66528037642343) (lf 66528037642343)) (lf 8855355973274968883224)))) (node (node (node (node (lf 548883) (lf 1035911485232824344) (lf 548883) (lf 548883)) (node (lf 53330676293649) (lf 116555346772032) (lf 53330676293649) (lf 53330676293649)) (node (lf 6778626117) (lf 1130525563669954602) (lf 6778626117) (lf 6778626117)) (node (lf 15906480301) (lf 1071953475720249392) (lf 15906480301) (lf 15906480301))) (node (node (lf 647179) (lf 8264952087519248678956) (lf 647179) (lf 647179)) (node (lf 11745419427) (lf 1026940569861783642) (lf 11745419427) (lf 11745419427)) (node (lf 129756131049612) (lf 7969660047360073564168) (lf 129756131049612) (lf 129756131049612)) (lf 8121147447)) (node (node (lf 117110136316053) (lf 8855274923874838855732) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 1130493675819008012) (lf 7449600047) (lf 7449600047)) (node (lf 1108007568621060246) (lf 7453340366678639755276) (lf 1108007568621060246) (lf 1108007568621060246)) (lf 3211553)) (node (node (lf 85232590957989897477251082) (lf 116555346772022) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 279253416822489110) (lf 1130500273828397082) (lf 279253416822489110) (lf 279253416822489110)) (node (lf 1153045214564909216) (lf 101165808025632) (lf 1153045214564909216) (lf 1153045214564909216)) (lf 123153356161035))) (node (node (node (lf 2483134469) (lf 837755296490635292) (lf 2483134469) (lf 2483134469)) (node (lf 1008894837687255184) (lf 131948912394304) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1695939) (lf 138001461477438) (lf 1695939) (lf 1695939)) (node (lf 131957436235950) (lf 130854232637520) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 3288473609) (lf 837764096744439852) (lf 3288473609) (lf 3288473609)) (node (lf 96768164659336) (lf 1080987063925211232) (lf 96768164659336) (lf 96768164659336)) (node (lf 5436465229) (lf 999900281473581064) (lf 5436465229) (lf 5436465229)) (lf 140754267570412)) (node (node (lf 10256632915856673923078) (lf 954862085102796852) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 62126769446957) (lf 1130485979774369812) (lf 62126769446957) (lf 62126769446957)) (node (lf 123159866671256) (lf 6493992585651732906004) (lf 123159866671256) (lf 123159866671256)) (lf 3309867)) (node (node (lf 1286173) (lf 125352379449398) (lf 1286173) (lf 1286173)) (node (lf 105015911276715) (lf 134702523744288) (lf 105015911276715) (lf 105015911276715)) (node (lf 57731139264549) (lf 101166076461092) (lf 57731139264549) (lf 57731139264549)) (lf 8043555118842196099096))) (node (node (node (lf 319495) (lf 837755300651417628) (lf 319495) (lf 319495)) (node (lf 12013887651) (lf 1026932872340865100) (lf 12013887651) (lf 12013887651)) (node (lf 58829979623499) (lf 1103500668712976446) (lf 58829979623499) (lf 58829979623499)) (node (lf 1153054011731837104) (lf 8191327250706466537534) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5570224147) (lf 954857687056285740) (lf 5570224147) (lf 5570224147)) (node (lf 102266125508770) (lf 1130485978969063432) (lf 102266125508770) (lf 102266125508770)) (node (lf 1728707) (lf 6051198665889813790732) (lf 1728707) (lf 1728707)) (lf 3260675)) (node (node (lf 48930482233353) (lf 1080962874669400116) (lf 48930482233353) (lf 48930482233353)) (node (lf 3959857203) (lf 134700107169812) (lf 3959857203) (lf 3959857203)) (node (lf 1126020317460381850) (lf 101165136740374) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3342687)) (node (node (lf 86321998758028) (lf 8043699252721969889338) (lf 86321998758028) (lf 86321998758028)) (node (lf 4362592303) (lf 134702523777060) (lf 4362592303) (lf 4362592303)) (node (lf 65428391780391) (lf 101166210678822) (lf 65428391780391) (lf 65428391780391)) (lf 1080947480969265176))) (node (node (node (lf 81000833945388945089052676) (lf 8412724189696705167388) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11611185285) (lf 8486529211176512684116) (lf 11611185285) (lf 11611185285)) (node (lf 119860593516738) (lf 16442523728) (lf 119860593516738) (lf 119860593516738)) (node (lf 2023651) (lf 1071975465952804952) (lf 2023651) (lf 2023651))) (node (node (lf 29139004465157) (lf 94566053920812) (lf 29139004465157) (lf 29139004465157)) (node (lf 97318390243469) (lf 1130514566271811592) (lf 97318390243469) (lf 97318390243469)) (node (lf 1098997070630109332) (lf 7010483400919983849484) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 3244303)) (node (node (lf 101715631349897) (lf 126450682822710) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557179412) (lf 138001058545686) (lf 3557179412) (lf 3557179412)) (node (lf 14967070879) (lf 792718203792261146) (lf 14967070879) (lf 14967070879)) (lf 8053506055)) (node (node (lf 14966595743) (lf 1026922976736215098) (lf 14966595743) (lf 14966595743)) (node (lf 1597507) (lf 137999850012710) (lf 1597507) (lf 1597507)) (node (lf 7584161893) (lf 855777394668585002) (lf 7584161893) (lf 7584161893)) (lf 8412670144302153367576)))) (node (node (node (node (lf 1335429) (lf 8264916049926136627228) (lf 1335429) (lf 1335429)) (node (lf 87046201075363972919787536) (lf 119853881704512) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 125907840311491) (lf 138001058758704) (lf 125907840311491) (lf 125907840311491)) (node (lf 7584211051) (lf 972881985465417790) (lf 7584211051) (lf 7584211051))) (node (node (lf 1433745) (lf 837764092583657516) (lf 1433745) (lf 1433745)) (node (lf 11879637157) (lf 1080983764853407834) (lf 11879637157) (lf 11879637157)) (node (lf 5436465227) (lf 7969669054559328321544) (lf 5436465227) (lf 5436465227)) (lf 2023655)) (node (node (lf 117110136283269) (lf 1026919677798383668) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 1103478675124649996) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 7969876222341210996748) (lf 53332287332377) (lf 53332287332377)) (lf 3178789)) (node (node (lf 120407194837147) (lf 1035947767908483126) (lf 120407194837147) (lf 120407194837147)) (node (lf 531458844581478422) (lf 1130511268944838682) (lf 531458844581478422) (lf 531458844581478422)) (node (lf 6913040483) (lf 7969849211738563002400) (lf 6913040483) (lf 6913040483)) (lf 131949449314315))) (node (node (node (lf 9463472261) (lf 1026906483658768412) (lf 9463472261) (lf 9463472261)) (node (lf 2886000675) (lf 8486457149184428113996) (lf 2886000675) (lf 2886000675)) (node (lf 5973352517) (lf 16845832272) (lf 5973352517) (lf 5973352517)) (node (lf 62129856913489) (lf 122058139566174) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 5436219409) (lf 94565114052652) (lf 5436219409) (lf 5436219409)) (node (lf 1400875) (lf 1080989262411546724) (lf 1400875) (lf 1400875)) (node (lf 7584096337) (lf 855758702970912776) (lf 7584096337) (lf 7584096337)) (lf 7449862207)) (node (node (lf 10671546515) (lf 8486511179185817124916) (lf 10671546515) (lf 10671546515)) (node (lf 91882494649641645491191824) (lf 1130493676355878932) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 52232909840411) (lf 101165002522644) (lf 52232909840411) (lf 52232909840411)) (lf 3260721)) (node (node (lf 18143888187405) (lf 131948912394294) (lf 18143888187405) (lf 18143888187405)) (node (lf 1126004372998078634) (lf 134700912476192) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 55531914428452) (lf 8781505953182282924068) (lf 55531914428452) (lf 55531914428452)) (lf 8855211858086892765208))) (node (node (node (lf 9731907717) (lf 85769021030428) (lf 9731907717) (lf 9731907717)) (node (lf 29140078338083) (lf 1035940072535146572) (lf 29140078338083) (lf 29140078338083)) (node (lf 99739700883462732043010058) (lf 1103512763341062206) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 974931) (lf 1071961172301643838) (lf 974931) (lf 974931))) (node (node (lf 14161191059) (lf 981879284820557868) (lf 14161191059) (lf 14161191059)) (node (lf 26941055131661) (lf 1130491476527284232) (lf 26941055131661) (lf 26941055131661)) (node (lf 1744981) (lf 828743704692031500) (lf 1744981) (lf 1744981)) (lf 3178761)) (node (node (lf 119307280507029) (lf 981886979388424246) (lf 119307280507029) (lf 119307280507029)) (node (lf 3691405347) (lf 1130525562193559572) (lf 3691405347) (lf 3691405347)) (node (lf 6510338139) (lf 1071957876451164182) (lf 6510338139) (lf 6510338139)) (lf 3187075)) (node (node (lf 2214846487) (lf 8486457139288823463994) (lf 2214846487) (lf 2214846487)) (node (lf 96111964126363120197550110) (lf 134701180911652) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 16577847527) (lf 882796793409601574) (lf 16577847527) (lf 16577847527)) (lf 837753101628162072))) (node (node (node (lf 112710479126669) (lf 1008892086491807772) (lf 112710479126669) (lf 112710479126669)) (node (lf 15369281669) (lf 1035944469642133588) (lf 15369281669) (lf 15369281669)) (node (lf 42336231399437) (lf 1130525566756962392) (lf 42336231399437) (lf 42336231399437)) (lf 2056403)) (node (node (lf 83418980732527781374738436) (lf 954862082686631988) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062944631225090188) (lf 1103503963624030216) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1777875) (lf 828753600296828940) (lf 1777875) (lf 1777875)) (lf 3178773)) (node (node (lf 6789122479188201341064) (lf 954875276826345526) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 99517816152213) (lf 137998776270870) (lf 99517816152213) (lf 99517816152213)) (node (lf 53332690018337) (lf 7231979445490303877146) (lf 53332690018337) (lf 53332690018337)) (lf 102261695397899)) (node (node (lf 12819095703) (lf 8855473085556978401338) (lf 12819095703) (lf 12819095703)) (node (lf 1614019) (lf 134701315325990) (lf 1614019) (lf 1614019)) (node (lf 61030076801099) (lf 855785096081817648) (lf 61030076801099) (lf 61030076801099)) (lf 954846691940007960)))) (node (node (node (node (lf 1597603) (lf 774704905868115996) (lf 1597603) (lf 1597603)) (node (lf 88521223381137) (lf 1080987063388209216) (lf 88521223381137) (lf 88521223381137)) (node (lf 125907840311429) (lf 138000521101360) (lf 125907840311429) (lf 125907840311429)) (node (lf 61030076833871) (lf 107764488208452) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 1695919) (lf 1035922479140749356) (lf 1695919) (lf 1695919)) (node (lf 11879637129) (lf 1026943867457142880) (lf 11879637129) (lf 11879637129)) (node (lf 7449731147) (lf 7969714090555602108424) (lf 7449731147) (lf 7449731147)) (lf 8121024600)) (node (node (lf 7822230218758660702340) (lf 8412634130898297126964) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 1130507969470382092) (lf 12819226791) (lf 12819226791)) (node (lf 8120967257) (lf 7969669061156398088212) (lf 8120967257) (lf 8120967257)) (lf 3211559)) (node (node (lf 120407194820755) (lf 1026943867054456886) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576115755) (lf 1130525562596212762) (lf 34638576115755) (lf 34638576115755)) (node (lf 7181459523) (lf 882793494874718240) (lf 7181459523) (lf 7181459523)) (lf 7822122132363240767512))) (node (node (node (lf 10000375941) (lf 85769960472604) (lf 10000375941) (lf 10000375941)) (node (lf 6644129827) (lf 8486484170782192386124) (lf 6644129827) (lf 6644129827)) (node (lf 5973254153) (lf 138003608961118) (lf 5973254153) (lf 5973254153)) (node (lf 62129789796400) (lf 7969876249829001691198) (lf 62129789796400) (lf 62129789796400))) (node (node (lf 10805715081) (lf 8412634126500250615852) (lf 10805715081) (lf 10805715081)) (node (lf 90068884478223274941366282) (lf 126451891126374) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 5704933443) (lf 882780300735184904) (lf 5704933443) (lf 5704933443)) (lf 7382745150)) (node (node (lf 13745439023113) (lf 8486529193584326639668) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174686383) (lf 1103478675661520916) (lf 16174686383) (lf 16174686383)) (node (lf 51683154018330) (lf 1071938082557460500) (lf 51683154018330) (lf 51683154018330)) (lf 3350935)) (node (node (lf 17594132365324) (lf 981886979388473402) (lf 17594132365324) (lf 17594132365324)) (node (lf 9224227823600260169882) (lf 134700912672800) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1099008066820260036) (lf 7453250308979743342630) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 8412526029114077249560))) (node (node (node (lf 221195) (lf 8265096193911231774748) (lf 221195) (lf 221195)) (node (lf 10773348923200854310916) (lf 8265123246295321624660) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 113813212455107) (lf 1130534361507938372) (lf 113813212455107) (lf 113813212455107)) (node (lf 679987) (lf 972885277557784644) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 8855446056262632734764) (lf 14161240211) (lf 14161240211)) (node (lf 26391299309580) (lf 1130494775062216712) (lf 26391299309580) (lf 26391299309580)) (node (lf 48384216547348) (lf 666609716033650700) (lf 48384216547348) (lf 48384216547348)) (lf 3293449)) (node (node (lf 101715094462601) (lf 102261695397942) (lf 101715094462601) (lf 101715094462601)) (node (lf 12148170915) (lf 1130534358286712852) (lf 12148170915) (lf 12148170915)) (node (lf 6376087583) (lf 882787997316579350) (lf 6376087583) (lf 6376087583)) (lf 1026906483658555403)) (node (node (lf 4228112411) (lf 8265123232001670463546) (lf 4228112411) (lf 4228112411)) (node (lf 12819218590) (lf 134701181108260) (lf 12819218590) (lf 12819218590)) (node (lf 1108016365720846502) (lf 828759099868315690) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 83570937298968))) (node (node (node (lf 112711552835717) (lf 1026906485001322524) (lf 112711552835717) (lf 112711552835717)) (node (lf 125906229436549) (lf 116556286476372) (lf 125906229436549) (lf 125906229436549)) (node (lf 42336164282380) (lf 138003608305758) (lf 42336164282380) (lf 42336164282380)) (lf 1728691)) (node (node (lf 99516339626131) (lf 1035926877187260468) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 1103512759717183496) (lf 3288719399) (lf 3288719399)) (node (lf 2023641) (lf 792710507210866700) (lf 2023641) (lf 2023641)) (lf 3227927)) (node (node (lf 7969822190145161560200) (lf 1035940071326974006) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 9002839869819446395028) (lf 134700241584150) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 53332622901280) (lf 828759099197227040) (lf 53332622901280) (lf 53332622901280)) (lf 8053587979)) (node (node (lf 1318945) (lf 1080966173204283450) (lf 1318945) (lf 1318945)) (node (lf 1663171) (lf 1130500274902138922) (lf 1663171) (lf 1663171)) (node (lf 60480320978986) (lf 1071957878195994672) (lf 60480320978986) (lf 60480320978986)) (lf 8486511163792654336024))))) (node (node (node (node (node (lf 155659) (lf 8855464059666025971736) (lf 155659) (lf 155659)) (node (lf 53330676293661) (lf 1008922871206674496) (lf 53330676293661) (lf 53330676293661)) (node (lf 1613893) (lf 138000118448170) (lf 1613893) (lf 1613893)) (node (lf 16175177901) (lf 972874282441506864) (lf 16175177901) (lf 16175177901))) (node (node (lf 918828892453732493) (lf 85769960898588) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 10847144912192639614982) (lf 1008926171352268890) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 130305886822541) (lf 828743704423596040) (lf 130305886822541) (lf 130305886822541)) (lf 2023543)) (node (node (lf 117108525703317) (lf 8264979113515059462196) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 1103469879031496716) (lf 7449468971) (lf 7449468971)) (node (lf 2023647) (lf 101164465848332) (lf 2023647) (lf 2023647)) (lf 3277083)) (node (node (lf 50031738707987) (lf 1008922871206674486) (lf 50031738707987) (lf 50031738707987)) (node (lf 34638307581975) (lf 1130493676758532122) (lf 34638307581975) (lf 34638307581975)) (node (lf 141302345441441) (lf 101165807829024) (lf 141302345441441) (lf 141302345441441)) (lf 119854821228555))) (node (node (node (lf 2483101701) (lf 810733701947621404) (lf 2483101701) (lf 2483101701)) (node (lf 1008894837821505688) (lf 126450951569472) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026937276495052932) (lf 138000521297968) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 132507192058063) (lf 118759604551760) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 3288473613) (lf 7527109346167288709164) (lf 3288473613) (lf 3288473613)) (node (lf 12416589961) (lf 1035951067651424352) (lf 12416589961) (lf 12416589961)) (node (lf 1827023) (lf 882806691161735176) (lf 1827023) (lf 1827023)) (lf 2105589)) (node (node (lf 10256524826167014998022) (lf 8486457135990288580660) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 35737416622125) (lf 134699570495500) (lf 35737416622125) (lf 35737416622125)) (node (lf 14564368537) (lf 7010483405318030360596) (lf 14564368537) (lf 14564368537)) (lf 3195179)) (node (node (lf 981886983952629915) (lf 1035953265466703926) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 34088820293658) (lf 1130494776672829472) (lf 34088820293658) (lf 34088820293658)) (node (lf 15504007363) (lf 7010555471708161441828) (lf 15504007363) (lf 15504007363)) (lf 774702702415675416))) (node (node (node (lf 13221798021) (lf 8412553052910864777244) (lf 13221798021) (lf 13221798021)) (node (lf 11476983971) (lf 8855446073854818779212) (lf 11476983971) (lf 11476983971)) (node (lf 7047159817) (lf 1130511271360757822) (lf 7047159817) (lf 7047159817)) (node (lf 140753663541484) (lf 999903577189777470) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 1812111379) (lf 8486457131592242069548) (lf 1812111379) (lf 1812111379)) (node (lf 102816082649251) (lf 1103463281693196296) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295916739) (lf 5534689831825006821388) (lf 14295916739) (lf 14295916739)) (lf 3195139)) (node (node (lf 18143619751945) (lf 1035926878395613236) (lf 18143619751945) (lf 18143619751945)) (node (lf 1080961229026328720) (lf 1130507970007253012) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 1126021967331868874) (lf 7010528442413815775254) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3342673)) (node (node (lf 720662262378037388) (lf 1080966172667019322) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 35738356211759) (lf 1130496975964553252) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892455) (lf 101166210482214) (lf 1892455) (lf 1892455)) (lf 954846689523843096))) (node (node (node (lf 42334217707533) (lf 954848890963263516) (lf 42334217707533) (lf 42334217707533)) (node (lf 125905692565667) (lf 1008922871877861460) (lf 125905692565667) (lf 125905692565667)) (node (lf 113263389532354) (lf 138002266128458) (lf 113263389532354) (lf 113263389532354)) (node (lf 2007251) (lf 118754235842640) (lf 2007251) (lf 2007251))) (node (node (lf 29139004497941) (lf 8855473077860397006892) (lf 29139004497941) (lf 29139004497941)) (node (lf 130304007577771) (lf 138001058430984) (lf 130304007577771) (lf 130304007577771)) (node (lf 117112149942421) (lf 828747003226963980) (lf 117112149942421) (lf 117112149942421)) (lf 3293453)) (node (node (lf 101715094446217) (lf 119852807749686) (lf 101715094446217) (lf 101715094446217)) (node (lf 1482805) (lf 1130496975025029142) (lf 1482805) (lf 1482805)) (node (lf 15101321423) (lf 828752501724708890) (lf 15101321423) (lf 15101321423)) (lf 98964099989515)) (node (node (lf 10805829787) (lf 1008908578226700346) (lf 10805829787) (lf 10805829787)) (node (lf 4362584096) (lf 138001058676774) (lf 4362584096) (lf 4362584096)) (node (lf 7584161895) (lf 7231979454286396899370) (lf 7584161895) (lf 7584161895)) (lf 918817894920978456)))) (node (node (node (node (lf 548899) (lf 1080947480969691160) (lf 548899) (lf 548899)) (node (lf 87045020344130017658339344) (lf 116556286296128) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 6778691653) (lf 134701583761450) (lf 6778691653) (lf 6778691653)) (node (lf 1080994217999302828) (lf 882809992917844030) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 647215) (lf 8412526040109193527340) (lf 647215) (lf 647215)) (node (lf 15503515811) (lf 1035947768177016922) (lf 15503515811) (lf 15503515811)) (node (lf 1062962225558880396) (lf 666607518621007880) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 974951)) (node (node (lf 99516339626117) (lf 837768494790950964) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 1130494775330652172) (lf 11879702699) (lf 11879702699)) (node (lf 1777753) (lf 855760900383555596) (lf 1777753) (lf 1777753)) (lf 3244321)) (node (node (lf 85232590957989897410068490) (lf 1080980466318344246) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 531458844581576742) (lf 134702523695130) (lf 531458844581576742) (lf 531458844581576742)) (node (lf 140752589668512) (lf 1071957877122252832) (lf 140752589668512) (lf 140752589668512)) (lf 125352379449355))) (node (node (node (lf 4630618117) (lf 85766202376220) (lf 4630618117) (lf 4630618117)) (node (lf 1335331) (lf 8053932096) (lf 1335331) (lf 1335331)) (node (lf 1892547) (lf 134703329247300) (lf 1892547) (lf 1892547)) (node (lf 131957436039342) (lf 999917876880851032) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 5435957257) (lf 954857684640202796) (lf 5435957257) (lf 5435957257)) (node (lf 101166211170440) (lf 1035953265735155812) (lf 101166211170440) (lf 101166211170440)) (node (lf 6510223437) (lf 101164197412872) (lf 6510223437) (lf 6510223437)) (lf 7986864223)) (node (node (lf 10256632915856606773254) (lf 8265123228703135580212) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 62126769446929) (lf 1103469879568367636) (lf 62126769446929) (lf 62126769446929)) (node (lf 1794139) (lf 828753600833699860) (lf 1794139) (lf 1794139)) (lf 3178801)) (node (node (lf 18143888236565) (lf 126450951569462) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 138001058627616) (lf 105015911276699) (lf 105015911276699)) (node (lf 57731139018789) (lf 7231979450987862016036) (lf 57731139018789) (lf 57731139018789)) (lf 8264916047727113371672))) (node (node (node (lf 1122313) (lf 981870486714056732) (lf 1122313) (lf 1122313)) (node (lf 15235113123) (lf 8855464088253328293964) (lf 15235113123) (lf 15235113123)) (node (lf 58829174300739) (lf 1130522266477199422) (lf 58829174300739) (lf 58829174300739)) (node (lf 140753663541424) (lf 972881980096708670) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10134659219) (lf 8265123224305089069100) (lf 10134659219) (lf 10134659219)) (node (lf 102266259726498) (lf 1103466580228128776) (lf 102266259726498) (lf 102266259726498)) (node (lf 1728659) (lf 6124985642184786214924) (lf 1728659) (lf 1728659)) (lf 3293443)) (node (node (lf 88520954929301) (lf 102258876825654) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557187619) (lf 137998642053140) (lf 3557187619) (lf 3557187619)) (node (lf 9224371956382669815962) (lf 972878684648833046) (lf 9224371956382669815962) (lf 9224371956382669815962)) (lf 3178857)) (node (node (lf 87971467526284) (lf 918836586618650682) (lf 87971467526284) (lf 87971467526284)) (node (lf 34638576148527) (lf 138001058660388) (lf 34638576148527) (lf 34638576148527)) (node (lf 16040911075) (lf 1071957877524906022) (lf 16040911075) (lf 16040911075)) (lf 83570937217048))) (node (node (node (lf 81000834017446539126980612) (lf 8486511165991677591580) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 15369347237) (lf 1026937270387376212) (lf 15369347237) (lf 15369347237)) (node (lf 1679437) (lf 16845176912) (lf 1679437) (lf 1679437)) (lf 2023635)) (node (node (lf 46732801187861) (lf 1080958476622889004) (lf 46732801187861) (lf 46732801187861)) (node (lf 792728653582860428) (lf 134699301863432) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 9002984002601856041108) (lf 7453205258689818394636) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 3260687)) (node (node (lf 119307817394313) (lf 7114063926) (lf 119307817394313) (lf 119307817394313)) (node (lf 29140413874196) (lf 1130507970141470742) (lf 29140413874196) (lf 29140413874196)) (node (lf 1008928926708908190) (lf 855785094605422618) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 8053506059)) (node (node (lf 10671579287) (lf 8855464078357723643962) (lf 10671579287) (lf 10671579287)) (node (lf 5033730115) (lf 1103500667102363686) (lf 5033730115) (lf 5033730115)) (node (lf 8121032805) (lf 8781505956480817807402) (lf 8121032805) (lf 8121032805)) (lf 8486457120597125791768)))) (node (node (node (node (lf 1597573) (lf 8486276978811053899804) (lf 1597573) (lf 1597573)) (node (lf 88521357631641) (lf 1080983764853276736) (lf 88521357631641) (lf 88521357631641)) (node (lf 125908377182403) (lf 1130507971886301232) (lf 125908377182403) (lf 125908377182403)) (node (lf 7584211047) (lf 104465953521726) (lf 7584211047) (lf 7584211047))) (node (node (lf 1695889) (lf 94562295398444) (lf 1695889) (lf 1695889)) (node (lf 12416508069) (lf 119854821359706) (lf 12416508069) (lf 12416508069)) (node (lf 6376005711) (lf 675614717875765256) (lf 6376005711) (lf 6376005711)) (lf 66528373178456)) (node (node (lf 6641530511650192507012) (lf 98963160563764) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 1130500272888872972) (lf 11745452199) (lf 11745452199)) (node (lf 8120901717) (lf 972854492306014220) (lf 8120901717) (lf 8120901717)) (lf 3195173)) (node (node (lf 102814874558611) (lf 119853881704502) (lf 102814874558611) (lf 102814874558611)) (node (lf 12416622745) (lf 1130514567479771162) (lf 12416622745) (lf 12416622745)) (node (lf 7181475939) (lf 8191210140623480274976) (lf 7181475939) (lf 7181475939)) (lf 6346382606463792283672))) (node (node (node (lf 10000343173) (lf 1035913683047727132) (lf 10000343173) (lf 10000343173)) (node (lf 3422871587) (lf 954875278302806092) (lf 3422871587) (lf 3422871587)) (node (lf 7047094341) (lf 134704671424600) (lf 7047094341) (lf 7047094341)) (node (lf 62129856913457) (lf 130854232637544) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 9731940489) (lf 94566053576748) (lf 9731940489) (lf 9731940489)) (node (lf 32438747504683) (lf 125352379498596) (lf 32438747504683) (lf 32438747504683)) (node (lf 101553901350691461298487312) (lf 8781505937789120135176) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (lf 7919747166)) (node (node (lf 86871620378770) (lf 1008905279691817012) (lf 86871620378770) (lf 86871620378770)) (node (lf 11216124835161333678096) (lf 1130494775867523092) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 50033349713947) (lf 7231979442191768993812) (lf 50033349713947) (lf 50033349713947)) (lf 3309873)) (node (node (lf 17594132414484) (lf 8053932086) (lf 17594132414484) (lf 17594132414484)) (node (lf 1126004372998078618) (lf 137999447359520) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 57181383196708) (lf 972867686445547556) (lf 57181383196708) (lf 57181383196708)) (lf 774702706844860440))) (node (node (node (lf 10268778629) (lf 85769960554524) (lf 10268778629) (lf 10268778629)) (node (lf 55528894275619) (lf 1080976068272013388) (lf 55528894275619) (lf 55528894275619)) (node (lf 99740291179273090748661770) (lf 1130534361105285182) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 974899) (lf 909834882237677636) (lf 974899) (lf 974899))) (node (node (lf 10403111059) (lf 8412724198492798189612) (lf 10403111059) (lf 10403111059)) (node (lf 24741897609229) (lf 1103472077786349576) (lf 24741897609229) (lf 24741897609229)) (node (lf 46734814781461) (lf 7010429357724455305228) (lf 46734814781461) (lf 46734814781461)) (lf 3211529)) (node (node (lf 88520954929289) (lf 1008908577555300406) (lf 88520954929289) (lf 88520954929289)) (node (lf 3691405331) (lf 134700107366420) (lf 3691405331) (lf 3691405331)) (node (lf 6510338127) (lf 7231979443291280621590) (lf 6510338127) (lf 6510338127)) (lf 3219847)) (node (node (lf 4228128799) (lf 954865382698156090) (lf 4228128799) (lf 4228128799)) (node (lf 12819316910) (lf 137999715794980) (lf 12819316910) (lf 12819316910)) (node (lf 135805726941351) (lf 8781559997477323096102) (lf 135805726941351) (lf 135805726941351)) (lf 954846689523925016))) (node (node (node (lf 112711552868493) (lf 8486529180390187106332) (lf 112711552868493) (lf 112711552868493)) (node (lf 99517413499013) (lf 8855473099850629562452) (lf 99517413499013) (lf 99517413499013)) (node (lf 44535388872717) (lf 134704670769240) (lf 44535388872717) (lf 44535388872717)) (lf 2056371)) (node (node (lf 86321931657363) (lf 981883680853508148) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062946280693858444) (lf 1130525561388253192) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1827033) (lf 828755799320117260) (lf 1827033) (lf 1827033)) (lf 3195157)) (node (node (lf 7969714099905612644488) (lf 981896874993221686) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 101716973625493) (lf 1103500666028621846) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332689952801) (lf 882790196339834906) (lf 53332689952801) (lf 53332689952801)) (lf 102262634921991)) (node (node (lf 14966579351) (lf 1035930176930496570) (lf 14966579351) (lf 14966579351)) (node (lf 13624713411) (lf 137999850209318) (lf 13624713411) (lf 13624713411)) (node (lf 61030076604459) (lf 101166881570864) (lf 61030076604459) (lf 61030076604459)) (lf 8855419023669752184856)))) (node (node (node (node (lf 106663500726404) (lf 810733698457960476) (lf 106663500726404) (lf 106663500726404)) (node (lf 123705863938201) (lf 123153356161088) (lf 123705863938201) (lf 123705863938201)) (node (lf 125908377182341) (lf 1103500667773452336) (lf 125908377182341) (lf 125908377182341)) (node (lf 7449960527) (lf 999906881764573252) (lf 7449960527) (lf 7449960527))) (node (node (lf 113261375897744) (lf 94565113970732) (lf 113261375897744) (lf 113261375897744)) (node (lf 12416508041) (lf 8855464099248444571744) (lf 12416508041) (lf 12416508041)) (node (lf 7449862223) (lf 720650714149552136) (lf 7449862223) (lf 7449862223)) (lf 2056411)) (node (node (lf 7822230220957683957892) (lf 8486421107193269551156) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 1130514566540247052) (lf 16040452263) (lf 16040452263)) (node (lf 6510288921) (lf 675621314945531924) (lf 6510288921) (lf 6510288921)) (lf 3227943)) (node (node (lf 120409073901723) (lf 1035951066443415606) (lf 120409073901723) (lf 120409073901723)) (node (lf 34638576115739) (lf 134700510019610) (lf 34638576115739) (lf 34638576115739)) (node (lf 7181459491) (lf 1071944679627030560) (lf 7181459491) (lf 7181459491)) (lf 8412417942723020161048))) (node (node (node (lf 11074117765) (lf 837755296893321244) (lf 11074117765) (lf 11074117765)) (node (lf 11208532131) (lf 981896876067078220) (lf 11208532131) (lf 11208532131)) (node (lf 7046995977) (lf 16443179112) (lf 7046995977) (lf 7046995977)) (node (lf 62129789599792) (lf 882809987549134910) (lf 62129789599792) (lf 62129789599792))) (node (node (lf 11879456905) (lf 8486421102795223040044) (lf 11879456905) (lf 11879456905)) (node (lf 90068884532267570048622602) (lf 1080990362460094566) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5704933395) (lf 972852292208951304) (lf 5704933395) (lf 5704933395)) (lf 17248952545)) (node (node (lf 48929945346069) (lf 1026919678201331764) (lf 48929945346069) (lf 48929945346069)) (node (lf 11879686289) (lf 1130500273425743892) (lf 11879686289) (lf 11879686289)) (node (lf 50033282596890) (lf 828750302432985110) (lf 50033282596890) (lf 50033282596890)) (lf 3195211)) (node (node (lf 88521223397525) (lf 1008908577555349562) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 137999447556128) (lf 1564735) (lf 1564735)) (node (lf 1099008066820260004) (lf 828759099599880230) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 8855247886883911794712))) (node (node (node (lf 352267) (lf 8412670146501176623132) (lf 352267) (lf 352267)) (node (lf 11611185315) (lf 981901274113589332) (lf 11611185315) (lf 11611185315)) (node (lf 120410416455883) (lf 138002265931850) (lf 120410416455883) (lf 120410416455883)) (node (lf 64877763379250) (lf 107759119499332) (lf 64877763379250) (lf 64877763379250))) (node (node (lf 7748434236364146507923) (lf 1008900882584829996) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 24741830492172) (lf 1130496974085505032) (lf 24741830492172) (lf 24741830492172)) (node (lf 46734747664404) (lf 7969660049559096819724) (lf 46734747664404) (lf 46734747664404)) (lf 3178765)) (node (node (lf 119307280507017) (lf 1080966172666970166) (lf 119307280507017) (lf 119307280507017)) (node (lf 12148170899) (lf 1130488178931875862) (lf 12148170899) (lf 12148170899)) (node (lf 12913153249393756454942) (lf 82470352060438) (lf 12913153249393756454942) (lf 12913153249393756454942)) (lf 85769960259595)) (node (node (lf 6375596059) (lf 981886980462428218) (lf 6375596059) (lf 6375596059)) (node (lf 105015844126878) (lf 1130534359360454692) (lf 105015844126878) (lf 105015844126878)) (node (lf 62129454243941) (lf 855785095679164458) (lf 62129454243941) (lf 62129454243941)) (lf 8265060162915189489688))) (node (node (node (lf 112711552966797) (lf 1035913683316555804) (lf 112711552966797) (lf 112711552966797)) (node (lf 8412526040113556504708) (lf 1080980466855444564) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 43985633050636) (lf 1130534363252768862) (lf 43985633050636) (lf 43985633050636)) (lf 9224480056518695862450)) (node (node (lf 117108525670547) (lf 98963160481844) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 1130534357481406472) (lf 4228259887) (lf 4228259887)) (node (lf 1777815) (lf 855785093665898508) (lf 1777815) (lf 1777815)) (lf 3277079)) (node (node (lf 1269787) (lf 112157300195382) (lf 1269787) (lf 1269787)) (node (lf 1098977826827436180) (lf 137998776467478) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 53332622835744) (lf 792721502327144480) (lf 53332622835744) (lf 53332622835744)) (lf 112158239719435)) (node (node (lf 35736342749209) (lf 954875276826345536) (lf 35736342749209) (lf 35736342749209)) (node (lf 1728707) (lf 138001058709546) (lf 1728707) (lf 1728707)) (node (lf 60480320782378) (lf 7231979457584931782704) (lf 60480320782378) (lf 60480320782378)) (lf 1008889886529028120))))))
set_option maxRecDepth 524288 in
private def p35380 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x30b237acb91171a03cc7848b930d421bd47f88b8705a62e2c18d8f5713f20cb44e24ff181e63c245c98b8d0dea1a841688297054a2b440568fe5171202745c98b8d05fe1a843ba877317160c8c11a82c10e521c9c3a987570e3e1cc47838f710796171c7f7c3370c6618aa37ac2ff0d4203cc3ba877305a20b2c5c582d30dea2e1c5688297015a2e245d0823505821ca439387530eae1c7c3988f071ee20f2c2e385c9066e2e8c319862c9fdb30b47f5c29705362f441698c169fd33e8c6244fe79892127462b4fe38d423f8a7f2c24105993f8e16682cb003202647764fe1845e0b32079c0f30def0f441e2896e856f079c7a140f3874e0ea41ac8353069a0adc37b8f0901e51bd615382a5171a0b4c5c340f385a22e4c5748f0b16de3f8458e80b71efa3f740e08b47176204ec7858b6f016e3df40e08bb103aa3f745a3804b024a1be437f87550ea21bd439080f31e0e00c45f4829917a13f8616b82d517a20a8c60b46f78d3e1a847848b931e162dbc7f08bb103ce06ac7a180d1163a2d1c051813d0ded3f867858b6f0156050437b4f0b83de3c2a37bcfdf00920b4402986d50dae1d543ab871b0dee3c1c5f480f3163a0b5c16a8bd1052a305a079c69f0d423f745a380f3035a069c0d48093002602027eec69f0d423f727efc69f0d42008c0128b1d168e3f7606881c303513f6e24d8fa3172d3f660f883da9faf0c841ef4fd586a60f441d34f4f81723d3a7e9c34d074d3f465c585f7172d3f3e25d865e9d1f3a3c5684fcd8d461a942558fc69f970bec17e8be09f93026c7e3c6510c5d3f1624d8faa9f8702dc7be4f2381a23c8a77bc0931ded2cd659a813b16c53ed60fa8136961b3ed45868b129f831a7c7dfceb318053ef63a9871e9f772d9c59d8adf1f7304f40924fb7815a029c5624fb585b20b545e34fb38e1e3ec63a986d89f3301347cc4faf8bee2faa7d6c69f093a3eae7598bea8d97012c3654fa9816a02427d3c34d06d53e961fb84909f471a7c7594fa1816202b456a4f9f944e185c51446cb81221bb436586fd025d3e763938f5d9eba0cca586c2d316193aae01b8eaa9f3726d430b89ae9f3300940294f978eae1b82780cf0106653a5e7bc8e969f2b14246354f938a122c927c8c03f01013e3e7bc8f7c9f1b017c02682351ee20af438e8f8b8eae1c9a39bc7370e3d3e260268f709f0f18547b34f85812201b47c1c6e90eaa1b7a7c0c04101093dfe05382d906653df601a8080902f205c412825910ed3dee350861513e53de67bb805902ae05440e44f77806a00dc0e646d381221b4c3794f758dda02427b9c22f059d3dc611a82849edf0ae44fa4f6d80320b3a7b5cf4317553da634f849d1d663062637c6390c6e31ba7b3c8e70c3623aa7b2c6fd02493d8e029800102490cd619a80909ec301ac1988f5f8dc23d763ab87309eb73d540484f598ea61bf2514ca2d0c3628a27abc6a50d4619227aac6fd0e6f1d4c37643358de20cd4368c6d10e6d3d4e2fb8b709ea3017402f8b8a9e9b3d345e74f4f838a3bda7a6c2d317fd3d2e3aa86f89e93012c01380ab02823bf602980911dfa1b52383c7510e0d3d1e3508247059d3d1618e83de9e8707047954f418eaa1c6a79fc7570e053cf617b8f3b84820b3a79cc18b01223cde38187570dd53cd60f58f338d423cc618983da9e5f1c2c1084f2d81223bf43854f2b8d421a7c0d346c58d8a1b540294f298d4207ac1ed4f2781221bb4792c6cb0dfa049a791c1f11dd93c8606781369e3f0a0c78ec6ff0ea21c8278dc12500a61be43aa86d49e331d5c37b4f179df631ca78ac6a107bd3c4e380823505063c4636887229e1f165c2fd4f0d8e46024436886f09e171a8434f8f049e131a841eb4f07846a0a0a782c0d703553c0e1988f0181223bfe3978efd8eaa1ba277dc69f016a0cc439786c50dd2024424a8ef29df306b40d781b116ba2cac77bc03d01013bd634f849b1de73acc6344ef1812602541ef4eef8d1e1ae2776c6a10d3e06aa775c6890d313ba633a866b0866129c28643d98ce619ac2ee43d787b202641eb4ee78d420c84318809b07b53b9628e8ee38be21a5a125c249049619fa770c65d0a753b7e34585e90d2d3b760c181b69db71a2435d4ed9864a0f9276bc245003d3b5625d853a9da71a4435d4ed184160f9a767c6830986149c08384ec9d9b081c1f34ecb8d060d6c086837a9d931a841db83b906c20b22763c0750442072a762c24f1d870c6c1644ec1862e0b2275fc6090832122275ec69107960e3a75dc0130036108a75cc3b70776090475bc31905913ad61ba80d3022d3a461fe8e909d6712841fe846c9d630ccc757c71b0eaa1cba1ddc6a107753ab634a84329d5702f40b080589d531d4437f4ea786b60de2122c243048a19fa752c695094210ca751c4a308d93a8605e81e902ae088a74fc6470ca20c5474ec4ab013d3a6e33686790a193a6624a84b69d2f02f40f4815704493a5605e816f00b108b60678118844f08b404982269d2703041a34e9189421192747caed0a6a2bda746c68504e61712745c3f508653a2613e8269003d3a1e34685210d353a1633386ac9d07113429c4e81889a17fa73fc60d0d5939f6226853e9cf703740d24e798d1a1a6a73bc4c70992007a73ac69b0cae0daa320c32d0c8139ce1a983c1074939c61238317052539be25884b51491) (ReplayFast.packedGroup 6 0x414602f9041200e079c0e8869f060a3d248215041a012401c0bf80f303ce07c40e88061208217dc6008ba9061a2ffc14b90479e922f1a820d041208e1764824cbdf052e3112823c09b01320a4c318823f17bd41060309009200e079c0f881d1013602643b58c571782304c1828f48a00f022c0bf80f31e162d948048b671f462dc42fb8b811ee7026c04c876b8bb218c2045c1e703e607c478581d101320124045900716c22dbc5bd80ab061240e43b5904101221bb43a9871f01321a8478382831ee62d9a3b5cf0b03e2401c5b7830903ce2d84055808b00922da41f0876b1fe9401e0f3804f2092401c0558fa11755401e04581e703e63c2c0e88049208e0c2478d900302822cc45dd8fdd1612016c82687230e96401a826c0990d423c1c1418f7317513c6e0248f630e961c8c141800b00063c6a824c08b03ce07cc0e8809900921a848238309209a41245dd81411ec61d2c3918f070506413e7b98c0c9ec7012436e87011ec5413682383090116079c0e88099009202ac0518b091fba409c5988ba9027a03147838f1d0249412682383090116074404d8099009241243a886ef0e420a0c14480090b8e0244318904b893e3bd2824c08b207a412239bc737051141260f38bbf088a2eda823c08b03e2079c0e880491fbe2ec4055814100a61b543aa86f90259411634f86a1078a2552821ceb3176540f637f81d100920504096477183a2012434f86a10282049410780c32079022e04581e703e23c2c02486a116c22dbc0558309208640d41f08ff507a21dc27facf0b03ce2d840f88b6f07c207cc5bd903903a2026404886e90eaa1cbc19b86331fe9410e78581f316f640e40f88b6f0612079c5b080ab03a2026c04c80490d3e1a8482080910dd21d5436f90431602008c8229003165a03440d481ad00da11bc2348b7108e62dd2822cf0b20862c0401181f316f640e40f88b6f0612079c5b080ab03a2012404c90411df91b1636286e8a0873c2c0f98b7b207207c45b7830903ce2d8405581d10092026482080910dd21d5436a8fdd165a00940a38052a083017c02d8b67207f409c58050398d3e126c7598b708117079c0f8809900921a7c35083871fbe2ec4055814100a61b5436b87550eae1ba437c86e12072022c17e8303182e30047f19027059e0b4458e801900d640f60d681a8a07307c40f38bb1028207440249039168e0314093503b8936024281cc1f103ce2ec405581f318a207440248fdd163a016c048903789363fa281acc17070e2da2819cf590e0940c63a5872ca05f1a845e58f3b17f940b618a8630a05740ac5d142e384820b8a815c3a1182540a612082f29f6b033c7da50278d420b9416550259f060242811c75720431bac0484f378742024479b8188a03f0c5432342b78156028c5d382b7161d407606380c517123c2c5b2501b97fa0e8460b42e38d420b8c1665003827a400a36cc6730cd61b6280ccfb10dc5405e065812495132a242268a4aa02b017c15d4f479e8e0242809c6270d461a94323501182960514596500f83ce073a806c3c507c9402e18782cea0131a8418b50078de2024424d8fa31765401602480ab03aa083c0928f590e1d400e0a38b60a0031cb47ffc74b0dcd3b963448ee49f2302ec1768f908da71b4c3a34317848e0c5c1674ffb8e961b3a7facf0b013607cc3178b7b0d6a2e027aec013006a073c0d44f2d9e5a084a7a3c7510ddd22d625d851b09b91dd637880908e632e4c7858b6e8e4b04ec1b641a7869a0db2079c69f0d4203cc45a8f090eea3c2c7fa8c1716de012c3928bb1016207540d38099013607cc628873118020b3c7a3801d17d211b417e8c4900c2126c78086330c5e3ff2398c2fb0e62315c31885c71f1a17645f44731893e1cc20d3cf0b1fea2dbc3928bb103aa012c60b869f0d4206ac0d38019003603440e78ffb18023d747ff8c570e62124c24e846d18911cc617d805f01621cc27ffc4a91ff31a8c3528fc69ebb305c60082fb00be02c434f809d08da31247fc831f17d23e3411a85c7057a18ac39386331eb93fe660b8c0105f6017c0588ff918ad3fee7858b6f03aa02c4025869f0d423f8c167807f013a0be418d846918ae31240308ff9893a1cc67fd8f008e4b3fd460b869f0d42079c0d581a71e86006406881ad163a2d1c02d80a7005601ac37086df0eae1d5439887251ff20b3c17c831b06663ff662b8ffb8c72312a7fccb1d00b6305c60082fb057a08d41198be917a20a5c6164ff7859e30027fac9f30def1a8437b47759e121a845c98ff50def1bdc3ba4ff59e1227cc5c94ff3869a0eaa4f9c6a113e53fc631c89f8944f1a8451388aa93e71bdc4e248b581e63c244f986f71169289e1e8889e916b3fc41928c5307ca19cc33182a10d4a16fc14d866b116a28841a08339145a177c36c8a269fe327cc7f8896f07a230b27f8c9f3078a30b24f9c6a111560d0419c89c51e123fc435089f90cc619cc33586a505360a842df895d13da0f2c62985df13e61b662ee84a90c5d03ce36c80f3064a1a844ae89c50deb0f2c1f246d981e61a8478486f50db2305c7f5c77513891b6635089c51fe61a8436c87758796257236cc32b064e0b447f18f0b0d421dd43b98b6f18023fac16982d517d22f4458e8235054a3f741608ae9168e1ca47ef813d0ea61b640294ff38d4227147f8c95d0796)) (q (ReplayFast.packedGroup 6 0xf8e143808b0132255c81783e317263ca45c2502f83da07e45d843e38132048c14389571f621ce404d86a11e1240f41f182fd06060c2c817903487c73f2c0249055050a1c8c3a58fa31892126c1f15055813602642e3863118ae41162e48c5287c701740e880490de2024405683e2a07b3f2c06581d1009240f48038282a07b026c04c86a105fa0c0c1858c17205f300462b82cb068218ba803c7230e961c040974fb198a23ca45dd49578e720a1c04589571f623fdc803501d83a21a7c80e82890e461d2c378809108a2418280ec09b0132171c30d863118fd401e63e844518d53ffe02e83090132012435083a10306303416782cb204e08bc1688b250506028c011806b1ffe1c8a7fbc38706123fda801c2d105753fde0f68fc581960744024812f0dfe1d44390904c9f632e740f68b8492af0e1c184808b12ae3d8e5d084451731255e1df8123011615440fd9045078a2416065805d03a21a842ad85550d96255c10d80510f851ce6143808b01321a7c5c48ba71e5207b45f48bf3120a1ce4792c3cb208924161438ba703da2fcc04c8f2917d2022c5c4809b0d3e1a844828be1059e00742368beb0a6a2f0e34f86a112ce0f444de4905850e2e9c0f68bf301323ca45f4808b17121a7c35083a10e7226f23b8c6b517d11ce629a8faa850f3c2414343cf80923d8a143cfc503a20f3c143814101560c2478d4287879e022c14381410156074404c804917122fa406590170ee2401437e8b0f035a06bc3a98b370e723bdc7d88be1060a0f561d083d4879f022c14381410156074404c80491fee2e245f4805d01960e143b88b0f079e06b40d78b371dee0b447d88be1060a0e844828f91178608cc15d8f250e5124160458b8917d22f841d08b3717ce1a9435082f106ee0db44824fb185a2012481382e917c62f0c17f80270662014c7d88732879f1dc4587808b17120a1c0a080ab03a2026402486a1041e0adc38883cf07421d445f087350596409c168833117c51dc60458b8900ba0a1c0a080ab03a2026402486a10362083c15b871107421d445f086e505960b44011806a856f032c02e82b6878706b43b8820e850f1a8414383d707863fde1c38fc49f970264350822f046a3fda7e2c1fd1f7f048c04581fb18963d9622184f7189d1dc6792870e87871a8414383d707962fa215bc1891e4a1c12143c1410156022c0e88049056e0a1c5c4805d202e1be437f87550ea21b5437783c301221dc45e18f63804e014a3b8c0ab01260124029802100462c3c7c8808117c60ba47e5470d80463d921e1c69f1f8a2fcc0fc8be9208a1bdc2288faa850f0504055808b03a23efc1e18b8d050e2e1c171870d17150a1e0a080ab0116074404d8099009208c478d8f6306161d2c5d18723050d0f0e0e88fbf078605040558049202e1be43aa86d50ee22c5c01180529f7f050405582fd1e351dc6024814103a2405c37f87510e421be43aa86d50156026c04c87711e36014c1858003004e3d6c143c2870b8e18c27b2c1b100d53d6e60982e317bd1dc60a081d101561c361818f1a856f0adc0fe808b03960f0e024814103a20f0c80b86f90eaa1b5437f87510e42050405581d1013602640248f1b00a60bf4181830b0006009c8178287204e171c3188c1287870504055808b03a2026478d82fd06062e348138b8a856f022c0d6814101560744024869f1712017406590170dfe1bf43a887530dde1c140c4818b1f5601740e8853517e607e45f486f707861144048408b83a2026c04c869f0d4207c40f981e70116401c3868771056e2fa45f98ba720b641745f08fe3059e0b4400c801d035211b40d68beb00c23d6c1f08be3207a409c3a88b0f0dca01aa7adc14120b60adc10790050e2240743a88b370dca3f740358b0e8ee3026c04c90090ee23d9482c8f5a9ecb1a7c02f80611f7d3d6e804870d200e079c0f881d100923d6c6008ba90156050482a80910dda400c3a980011ec94156804809b01320c343b58c12a007401c0f390091752050405586c49eb7401c0f381f11e160744024869f0d4241947ad900302822ebc5d8906716620c1401180d1012206a437481ad0eaa1b7c03582d520a93d6e832870d200e07c40e8804920d600047ef8125060a3d6a77ec0491df941b618282fb182d41ae0f881d10136026402490650d8a0244834c305060e1dac62b46c580921b12833cb091fba2cc2832c1e720c702ac7a4c0af176d1dc6804870d200e079c0f981f103a201246288bbb181a02ac02f83051e92024437486ed0eaa1d4c38586fd0ee20f8461e829b18453d260f9869f20bd1c36803808b03ce07cc0f881d10d3e1c345f98c51177640246068c3d00be0c1414b8bdb1e92417e82f90619d66318a82fc09b013212743b58c7ea08317dc631470da00e022c0f381f103a2026c04c80490d3e1a8482082b717d22e9c0a08fc520b641745f08fe3059e0b4400c801d035211b40d68beb00c21c343ab86e100d62c3c8138be307c20bfc781470d8dd61c3404883c7041d4176045905b1f8a401c0f38ba7028207c45f482b703a2012402f83051df9416e0118025161e3f7459b4fc58d3e3f12820c09b0132410482cc49f0ed63bd282bc30d1825415614d8baaa0a30f8419b50418d3e41048289055052e3acc61850558d3e3acc5e9505183e241047f4900920a23f02829ceb31891) (q (ReplayFast.packedGroup 6 0x413e143900901360264386862f1e120f8c04581d10092413c7a886a1066a271c516861f2056315a827c3e118ae413c24e8fe8a09f022c14390091ea207440248f00a07f31440fb8b6ea0730b4c6004ff78dd2024244bc8a507a2225a5efc3e107422292386c6a30c3b1a9432843e3a0da0bfc6004287850e2fdc2228bec850f2f7c04d80990e1a18c42e3861d03d20f8c0458049050e2e745dd805d01563fdc80ec69f18d63ffe759849518c53fde0e880910dda1d4c38f80990d423c347b8904e850f2f7c04d80990e1a18c42e3861d03d2022c0e880490d3e1a841438b8501563f6c7a482cf003a08bc2368f0d00c22e5a7a4cf51171608d4786428797be026c04c870d0c62171c30e81e903a2012434f805d050e255c7a48f0d0936410a4abc0990d4208bc11a8956850f01741438bdf0136026438686310b8e0744024869f0d4202ac7598ff7045e002c11a82cf1f82126c29a80910dd61bb43ab87530e061c7c0c783d105113fde78684971f97126c62f4eff81220f8477f83369f3f0e844ee428797be026c04c870d0c62171c30e81e903ea0f8c14381d100921cc45d88fcb18a2017405590371e192f7e04d80990e1a18bc30e81f50d422f7c18482fd060630044828c1697bf026c04c870d0c5e18740fa86a117d20c1417f8be117c624161a082ca8e1b18740fa870d06172414185830d17d124165fc830918ad1c36482861d03d207d41f1808b03a2026402486a10e1a2fe45d18bc118ae31fc77a805d01221ba43aa87151f3e304c16782cb045e09041688bdf004e3c3412e85e319053e7e0458ba300ba07440248ef501221bac3ab87270e06024c34f83a1046a0aec1688ef9031a1dc629a8ef28e1b241430e81f507c6022c34f870d17e631445ce8771181a0e847cf849d20c13e7e3b88c0d046a022c5ce805d03a2012434f80910dd61d5c39382c11ec717dc830477181162e7402e81d101360264024869f0d420b3c00e822f08da318c24e8fb08e1b241430e81f50e1a3d8c7cf87711fee07d435a8fca9fef127c0e8804900ba024437487550e5e07d478686b501321a846008c1705960b4430b83329f3f18740fa808b0d6a2e4a7b1c61d03ea07a4386849f0116074402f8f6317122e4c5c28b8d046a0f847cf470d893e2414045869f0e1a03cc5c48ff71d663f427fbc08b03a2026c04c80490d420b3c813801d045e2c1402d8fb19e1a171c219470d8c3a07a40fa870d0d6a2ec2386c49f120a0744024805d01223d8c37487550dbe18740fa86b500ba02643508c010596409c168870d16393d8e482861d0d3e07d424f81d10092017404886eb0eae1cfc759805d093e1a7c35086b5189214d42fb89df08b63ca61d187398d5e1ce2757c38907070e0c32f49698bee277a482c61d03d2418a30ec3e3050e022c0e8809900922d7c5b28b7b00ba241481c896916ce3abc5c0830b0c3a3c3405680a3207e2da2757c28701162d7c1f18b7b01361a8404c896916ce2d941659039120a01740e880490c6218bc2e38eaf1e1a0bf41a08b689e1b3c341424969850e0f8c5bd903916ca24140458b5f00ba074404d809900920c0c4b48b810c62171c14287230e961bc40488eaf815e2dd24b4c28716ca0c0c1f18b7b2072022c5af805d03a20264024869f0d423e8c5b885350bee277c35786b507462dbc7948b610156024437587570e7e116c39cc3f107e6197a1f1c28703ee2d94482808b16be01740fc8b6f061207b45b080ab03a2026c04c80490d3e0f8c37b8f250e722e0431885c7050a2dd43918eb30e962dc4378849501211ce6482808b16be017418480ab03a2012439c87230e961bc404884511f462dc239cc309050a18762e48b7e87c70a1c0fb8b65120a022c5af805d03f22dbc18481ed16c202ac0e8809b0132012434f8739050a171c30e863116d22e047598b71093a024437486eb0eaa1d5c36f872707c62d9c1d085f705811876482808b16be01745b080ab16de074402489f320aa2e0430e8f9e920b0264350822f046a0b3c5b3473983ee0a1c0f68b610156022c5af805d16ca07e45b7830903a20124391874b0de2024434f8b751d6612545b843e3811607dc5af805d03da2d8405580990d420b2c81382d10e1a2c02143c2870e720f8c7d88905070e3d8c18483bf0246022c7fb81fb12d23aba7e2c69f093a410a757c6a118462f0c7ff894e920b0a1c39c83e31f620e1c7b18309009202b475789051fee3f1463f4ff79fee3d8a7e2c05d06121a7c3508fc5181a0e844aa901d12b93f160e8809b01321a7c35082cf05960074168846d1e061274631490580920c241c380ad1d5e3d8c02e808b03a202647e289050d6a1a8478b902b207b0b441654eaf81360264318862f0b8e18cc75782889ec7022c7b14969920a2f0c0c18555105e08644b449058d3e1a8448289549f63022c7848b93050e1ce47e58123013240bc7d883e3009240f482c8c5720ba40d40569054a0bb026c04c862f0d3e1a847598c490a6a26f450a8341059622c415c8c00a0b3022c5c9805d1f96048c0e8809900921a7c185849f1f3e40d482282850e461d2c37880911f46028c6248b1d0a6a409c50a85f718013e7e1858049015a024437486ed0eaa1d4c397871f066e0a1431986130b8e3e7a82ac2fd01360264318862f0b8e18cc1428eaf9d5e0cda4abc2cf1751) (ReplayFast.packedGroup 6 0x23c29a8087015e07b4635408fa0c6021e143809b01321a7c0438eb30ed63fa2043c08b050e40247a881d1013602640248087011e07a40f581ed056e417c04886eb0eae1c0c393873f0ed61a7c759902f08ae4104065818f07420e8c6288c490e72116a22bcb8118ae032c1d0818e811f021c045828720123d440e8809b0132012434f86a1207e07e40fb82b71ee63bd4759808f08ae1c0c3ab86eb01223d4c7f383a113be1c3430f8bc088af062c0c680cb07422dba047c09901360a1c0fc82b7011640247a881d10092115c04780909deb3dcc81f81f9010e1a7c35081ad1dea3be47598fe70742277c30f90029df306b477a8f730132026c143903f03f20adc0fb8087011640247a881d10126012434f80910dd61d5c38187270e7e3be475990410196063c1d08fbea0832dbc5b8877108b53bd67b9809901360a1c81f81f9056e07dc80484571de940fe143903f0132026c78482b6a07f3dcc143905f010e022c8048f5103a201240488f090dd61d5c39f87270e063d440e8869f207e06340c5800d205e0e8462b8eb308b6312281fc1d101261a7c0d6902f1df240fc5d88eb3035e06c46248b47163a17dc01e845908de020a81fc69f0d420e844ef8eb30d6a410277ccbc118ae3be41d082d1031e002c15d502f9802405e60686b518251bce3798090810f022c14390091ea2074404d809900921a7c04381eb03da416415b905720be024437587570e4e3dcc759818707163d8e35a8c6287170e8411dc5f7047508f65bd853516e1061e63f85351de5021e14381d10136026434f8f6303f207dc04382b7030e0e2c759876b1fce0e847a9870d04793d4e5c0849d16e11c36024870c871740243b58456856f41a48048c010ed62f6a0c3c0871ec607dc045828720123d440e8809b0132012434f80910dd61d5c38187271d661dac04781870312002c06582c11ea62e020c3cf63010e023c37687530dfa07e42a881d1030e0e8481f8bb0811f1bb43a986fd0dd21d5438581f9050e402460082b71751021e7b181f7010e3dcc047823d87162f02047c2872012115c0478181030606b411e808b1ea207440d781b1200612747d18b7116962c7c7c88ef717a60b4411982bb0e521d4c37e9016a0073bcc596c49518e5115e7e0849d1825021e7b181f9050e40247b98087057f2f6c82740879ec607e40fb8f73030606b4045828720123d440e8809300921a7c04886eb0dda1d5c3a987030e4e1cfc37e8ef51d662cb45e0902f17661dc42fb8457057e11bc03482d1010e2c22596c181030606b40fb823d01160a1c8048f5103a206bc0d89017165a2c047c890029deb022c14390091ea2074402480910dda1d4c37e86e90eaa1c2c11e8c0117522d9c6098ef51f22411a7b1c08b1ec63c240fd4f63850e417c804905701163d440e880490d3e07d482c83a1060a024483086eb0eae1c0c3938f730312002c160905d1ec631fa82fc09b01321a7c3b5904b20bd41860d682872012415c0fa9059060a0e840458f5103a2012434f80910dd61d5c3938f7320c231fc5dd8eb3035e06c46318b55164a17dc77b82d1057d418682c905d8a6a1ad4779c69f1de53dce7b98286a0b31a7c6288eb30a6a312282bcfc10a6a303282ac5f71891413e600830718ad40fe80b903ea093026c049869f0d4a02040438017008211b4244415589d20554296504380820202801cb6716022d8c77b82332005405e0248141024d40161fb846c9fd30a1c804808b1e2f03cc7e88ba288b717dc22d42b781160a1c8048b8b03a2012415b4ef5850e40245d4808b171607440248b1303621ad460682b783ee2d9c0a09017056e0f041074bdb860a415a386c141056d08f6386823d1e12305a11ec70d0136026435186a5047a3da47e38c28847b0a1c804870d17fa0c140458b8d07423d440e8809b0132012434f86a101221bac3ab87271d6630643b58c290bee277c11dc2c10d6214dc11e823b0cbd1dc618283a1001a003c0c7845305811c3604d80990d461a947e3870d01160a1c8048f5103a2012478483e31e2e1dc414390091e120f8c386808b0d423bd41c58bdb170a2ea41d0904313890e2e24e838a97b707b438682871e1240241f187711dea022c7a881d10092024437487550e5e1ad46068c3d052e3fa45ed4ef581160a1c8048f5103a201245e08c1303da31fc77a80910dd21d5439790491fd30b4c1984771850e402478483e30e1a022c7a881d100921a7c7f4900517462f0481581e903da2e0463f80cb1dea024437587570e061dc40c750058092022c143870d1e1240241f18fe90dee4014821c5f70d3e1ad47f681ed20853fb634f906087171a7c7e2849f1fd90e161c583850cbd40165d48ffd83da1ad46064fed83da41827f4d0091ea2074478bd02f17622e4c62b8c0118a207a481b8b6f0122032c37587570e061cfc7f485f70a6a116c1f8818f07e61abe35783a30cbd1c3604d80990e1a18bc7848fed1e2e0f847fe4f178e1a0a1c04d80990c5e3c247f6900520120f8c0458f5103a2012478b808b050e40247a881d1009218647815005813602643178ffd065a27cc04d80990c5e0a1c804861518260b4c8244fed850e026c04c870d0c5e3c24804808b0d3e1a848278fed142e271c51682b918262e2c60086b5030e060c1e88c0d03ee2d9c0a090049fdb40241f08fed1801)))) (q (q (ReplayFast.packedGroup 6 0x3d960c0907520fe3d94840c6a30d4a0c847e34f65830208dc7b2507f80a23cca774c6a30d4a3ba283ec6a103a60f7c5d8507b8d3e11b283ac4a703013dee4fa861713f127d63508f7b13e908de0c08051046e028405680a3015e307483883a1094e41cc7d19074a0f30e1c83bc5f712b941d62a886a118be3e545f683871e6625742fb8c72a0e70c4404f507196460e2c603506f98260e2c595423b8e4e08ea7b9c6a30d4a12647748ef2846f1a7c759823685831a7c23683f708d21a941888f73013d08de11b81dd03020b04249906f0a1213dc5b88c61028a41c482a8c690932317a838cb71060a40fc5f5506f846e0b041d084510d4241ae37b89c49f9b0f844e242c1846e0c140ee818100ba012404886eb0dda1d5c3a987270dfa0b0411d850916e2032c27b8127028a3182160c237060a01740ee804901221bb43a986fd0302129c8348fcd04720b04225850916e13f3618f90651f9941a6024906309ee032c093814518f14196188876a85831a7c0c08051094e15bc2b88237060a01740ee804901221bb43a986fd0dd61d5c39386e90eaa1d0c1d08551047208d4160844d0896418c045862b0c663a647cacf9516e9022e024808aa0c714245c0444b83ba0174225408f8092023a11dc3a1060a017411d505f8d62197a82ec03f01113ba618f8fc6981712ac63942379f46417411b8499093a317a11bd05d061a07740c0805d0092024437687530dfa08dc8048bf18a122d9c06584f7024e05146054237a0ba0c3402e81dd0092024437687530dfa0604801905f047208dc284844b16e108de0c081dd061a017402480910dda1d4c37e82390a6e08da11cc0490a122d9406584f7024e05145f84237861a012404886ed0ea61bf437487550e5e0efc350850909ee308477482cd05a20cc419986f70c263c3411b82389dd31bb43a9871f0092007411782850b8e3ba2610c049206a30845b481450259418609c8136a0bf0604028830f1d5f1a7c35184a71d5e15ba801c30d00ba07745f08509200541760c0904f18d22cb4609900917f20efc18581dd00ba14242258b809eb71bb43a9871f0dd21d5436a8c1320122fe41df830b00a201243508f5b061e08c41e782cf050604e400c8387026e2e02827c4ab209e415618f876aa09f014425581dd1e6640bc28484f71ffa2f846058b67208f051481fc3871e3540be17f830917c5409e25581dd00ba14247fe8be12007112c5b34ffd8d461a9418d8fc69e671a7c255856f0d460c54757c4f70b221736060809e8897032c1c386ca83033e8c7578181015e31aa1c5c30f204d06067578c6303023c24628418580a23cca0c0c1851d5e31fc24e805d0092077418680910dd61d5c393818120120e2c6064181830a3abc63f849d00ba0774024830d01221bac3ab872717e6060460685f7074208d416041819d5e2fcc0c28c7f093a01740ee8049061a024429b818118460e0e1c1863718f90e0e18680910dda1d4c38f86a11e020b44166822f1e1a0a0c2e685cb0705060637587570d8e1ba43aa86df1d5e017402486a1061e409c16582cf164a0b4411780231df201ac225818100213abe7d18eae9fd31ad46394f35815602b40578c4b183a3cd45db4fbf87ee3dce05d849098af3c2462b4ef9804601ba1c4c5c918cd08e604886ed0ea61c7c786828904720e2432f4eaf830a14d47578f0918913abe29a82878d6a31a20c2c69f1d660a1c6318537030a01740248c6b015e125477c82f9063e0c8418d8bf318a2303411a81dd01221bac37687570ea61c9c38f82c11e0e17e47574ef9850e31ac02886a109523be46068f7303ba3fa27b9c28718c601443508fe90c62171c24a80af00ba012418280910dda1d4c38f876b1ee22fca77cc62f00a21a8c35286a10596027c1a186508e1b014478a4533815a028c58b4287850e0c8482c8287063e0be4299853503be061402e869f0e1a3acc0248c5f17d602bc24b823501223c3437586ed0eae1d4c393871f05820a0c2cd8eae8e1b0a1c18d85351f810a1e028869f0d4a12a438682870a6a01443508f7297bf2c7c17983a385aa2f7a143c0510d3e1a94143830507461294386c46908da027c1fb8fbf09210e8e29a81df00ba012462f80af092e024437687530e3e12a431885c70ed63dc45f542878a6a077c02e828707463f02143c6a118064024167822f050d06160c2870d1ffa0c8477c8c509ffb01443508ef91fd30f7c6284f7387be3122386c70d1ee60c8482c4f738d4a3dcc34f84a508d211b41fb849100a2027c7dfc0bb1ff13dce386853500a21a847eb8c489df3017435083a1181a402418d83a3059e2fcc631822f061231ac02480af092a3c3477ac5c7095218c239cc0bb0ca11c3629a818500ba1a841d0905720120c6c167822f050e0e8e350831b059e007434f84a508d90a1e0248c5f17d612a405784970612023e318808b8b8e3c32043c31b059d01460458087015e2e64143809b01321a7c350808f03d607b47d183a30ed61c340288c5118c631fc1d0896880a31c341d18fa3011e07ac34f86a10e72277c02886b520a901460e8808b050e40247a883a3011e07a40f5870d0132026c043876b08ae1c143a986fd1702032c0248051024d1ce604781eb010e02bc38683a118951c3604c809b050e1dac8048c13011e07ac7fe8c008747021c0578fa318be) (ReplayFast.packedGroup 6 0x3c9416682d106612fc616682d11e01278635a8bf292d3012404886ed0ea61c7c37487550e5e3c1c04583cb1fdd1dae006877100ba0124047876b20da024437487550e5e12a439f818117da312c11a808b1e2a18aa3b8c1dd18951dae39f800d0d422fb46038c4b06120c6c16581dd05a21dc239fc08f183a003604786a30d4a00342498499092a3bcc7b990810ca2126424a8ef307e6124c0c0869f0d4218bc18d8fc11d6614246248beb16e20c361d082bf870e2552006cf09011e1a8c352800d0c9a060402e80490d3e1a841868c2120120afc5f881dd01221bb43a986fd0e7e18e435a89e1056e0e844b4473f801a308480482bf00ba01240c0808f0d461a94326830d17e2077404886eb0eae1cfc393870302fe1a7c350876a98433174006830b061a023c35186a50c9a060402e80490d42308462b8be917e218e462785c71e023c341688fe098430034185805d0092024437487550e5e0c3404786a30d4a19340c0869f0d42308431c89e1066f0f1419b4c21801a0c2c5fc844318f213fc2258b8097e31a7c62b8c010c723acc5f8477180ba01240c08f251e051dae7798c1320561dc44f084b108a90c3604786a30d4a0034326818100ba012460b8c290ed60774186900901222f8c37687530dfa3084798c6b51845308628484f71841003602886a11fae023c00684a91dd100360068c5d83ba076c22d8b6f8a122dba006cc5d0952023c0c0805d00921a7c0068be91d663ff417e8c491802024411a86eb01161d5c318862b0e061cfc04a86331e020b4416a82d3163a2f4401f8085010211bc0d6845905720632006c08f0d461a94328805d0092317417f80910dd61d5c39f87030952060434f86a10c563cc41d0818f13c2003400584b1011611547d54f31895218bc18d8f29888a304278ac6331e4a0cda62ec08f00ba1a8c3528c1703ba12a47fe905517fa2f8c8178235011619443154c4f8c7208da5f8cc490bee2a523b5c69f0d42406c61489df058318544f042378d3e2a5430d8a90811f01440479009062208dc2498c4f0ed62fc462b849d05812fc68258bf085830b0462f4c4f8926126424a90551de508de047831100a21a841ef8237011e0c4480481810e6e1dac6258fe9189d1cde25384a90b9a312c35a82b68b9b12a46394237811e0c440288737046e07742e6907c846f08dc047805106223c5211bc737011e0c44028823720aa313c7578c50989f0c448048bf18302014475782b692d301245f842b78d3e1a846068c7f1d660e844b48c62846f01740248737011e0c4415b80910dd61d5c39f900903021a7c3508c5d046e300462b8eb3189e312262ec73720ca023a11bc737011e0c4402885cd0aa21ad411b4737811e0c4402886a107be1cdc253845a8e6f023c80484a9057e060402e80490d3e1a8404886eb0eae1cfc39b8c0118ae3acc2538c4918a2313e2fb8f9f1e52277a39bc08f201212a415f805d009202440c0869f0d461a943508c5d0d6a1cdc1d089df0c2a191c4f04737894e303222dc1dd03be3142047c0510d423cc404743f18e6e0242047c3f118960fc40c080510d3e023c22d8f331d6614247a98c731f5a0e1c30f899688b71a7c7598fcb18d5023e0ee805d00a201240478f330616024437687530dfa08e404783f100a23ccc185855108963e52047c1dd00ba0fc4627845b00a20c543178c7517da301c1848235011d313e1f884a908b73fa463543f187e2116c24c849520fe3bca22dc45b07e20174024907f0616313a594c7570e7d116e1f8805108b6126424a8f331de5116e0ee83f10302017402880490d3e1a8c22d856f1e660c2c04886eb0dda1d5c3a987030e4e1cfc37e906904723acc28484f7089641042c88b2920053cd6187809e88b7129c1f8c3f307e2111462943f38d3e125c7ff43f187e20fcc185845b1e692ca618785cc88b71a7c759805d03ba012404886eb0eae1cfc0c084431e8a2ca422d81dd00ba060437587570e06115c27f8c789e8b01740ee804907da003c7d8445b88b63d8a594c6eb0eae1cfc0c0805d1e8a3d6a1f9c69f062a18c475985c707e641d40ee818100ba0144024830901221bac3ab873f088a319c22a8473165202ec04f43f387e641d62228bf698eb1a8416586af8686027a1f9c00f03ba017402483091e190fc60c0805d00921a7c04e849318ea31440ef8eb3095231241858c5701221ba437587550eae1b7c381873f1f3e001400683f107e6063c83a86af180141d6350838b05962c74168847300dd3e7e22d8455180211cc1c58b1c9e8b1ad46318c0d08aa0e2c2398b2498eb0124254849300ba0774185809118ba3cd4221849308961ad45bd84ff18e9317637587570e4e1c0c0ee805d1de63d6c3b88c5c9e6b2fcc35a8bf898bb1bac3ab873f0e0607742498097030201747798f5b08aa0e84237847108e6063462e8b2b035a1c360208082846f1a8c2c781810d3e1a8463f8bc11eb615dc7cf4181846e3cd402886a10e1a3d140c0470d9e121c3430882370d3e420c7598fe68e1b08dc0c08c5706421c320c0c2370302312a7b2c4f70b21060683a82371eca415462b8499210a3c2460b8301030142160288f650d420c441ef823720ea3d9482a8c5709320adc0c04f65846e3d9462b84991e12420e1858181830208dc02e8049189f142427b8b6f189e032c0ed81451e4d)) (q (ReplayFast.packedGroup 6 0x17dc5bd8b3a80531ba43aa86d500922dec5ae4003811604ac00080510d3e1a8c35286a1061600a47858f2b0356034400181e103ae06045b48b8116e22d84253856f1e8613dc10f864d16ea12345808b790c7211cc80887e4800704ac045830b00521a7c3508051035603441c48f0b07e6022c185812b005217340018457893a2cb2001cfe300c21a7c35080510356034406183891e16012404886e90dda1d543a986d50dfa3bcc22b800320b62d944f08b368007018402480910dda1d4c38f86e90eaa1cbc36f82d1000203cc1998f030c263c947868289089a000c118838700de2d8c1748b0088af01245b48b3f08ae2f8a2e6c69f0d4201440d580d101863c2c78a8f12805300045d182c1171a2e5c5c48061093a00a41f1c1e1030214245af4029815a000407980490d42024437486ed0eaa1d4c36a872f0e3e00a45af838707e20a0c309822f17e100a605680010d4200a400c82cd05a20ccc31c8b988053000402483e3079e014c5c380210052090400f83f517290f8e028906083cb30845c0418598322ff42fb8c28811704ac2548ee9095204ac00085cd1e16022c0f081e5030213dc5bc84431f29022e09584a90b9a3c2c02883890d3e1a840d580d11ff20c6c061902f0092022c5f08b65166e2fac02f813d024e1be437f87550ea21b5437781850121022e254869f00a204ac2e686a10356006c21984a90d3e014409585cd1e160e2435081ab01a23fe418d80c3205e01242e383e31ee2017c11a872301161d2c36e8701030a2dc44b4c387025d061624a818487c72cec1f18b668b9b40bc0008b8d172e2e2405685cd0a1213dc5af8b9b03c2411a2e6c0011ffa2e2c11a8061171a02b40c08b9d1fb625a2299c5310cbd0fce5f58b7116960f8e1c3813d1e350e2602880ab015a3dac29942bfa0da0f8c5fe418597862fb45ba8b4f027a3e62095c00101e61a7c1f9812b18ae06142fb9052830b04ac0c2830f180104ae1f980510d3e1a9415f812b20120c442e682c108d211b47df907282571a7c75983f306160afc00080f300a2012434f86a118f23c2c0d585cd018603441878f131e6617dc5f58b71169608d41c3813d02561bfc3a8872107120a2a799cf0b18062d9c0f08f149e2701245c08c1317f207841c38f131de53c5634f86a100a206ac06880c31e160004079804900c212742fb8be116762d9c09e8387024a1bfc3a886ef012202ac0518ba91e862c4a63cc0510d420b0418782cb0e7f0cfc04f45cd8d3e1a8439f42c180023c5a15fc00101e61a7c63c82bf201217341608c06857f000463c8f15030202741f980510d3e1a841858b991e1606ac00c80c301a20b3c7598bc3057d3c5604e800101e6014434f86a11816128c5cc8c5f035617dc00c82cf180d31e61f984a718f2402400080f3202e3c542fb8f298d6a3fb278ac445190531e600084a703020fcc18580af013a014434f86a118f23c2c0d58019018603441678eb3057f124c00080f300920afc02f80910dda1d4c37e8ef30bee2fac5b8845716953bce0248b8116ba115c5fc42bf89260274024804f057e2f845b38061070e02447aa8fba98f302bc249809d000203cc024869f0d422e8c7598fd1172e0b8c1c582cb00c22e1c58282d10122009c2398f8300dd313e0f08b8116e230862fb8b6688af0e1c7dc43f38002014434f86a1062a115c1f9877097af0c245f043f3862a0004028869f0d420fcc22bcb931e5606ac06884a908ad0fce18a800100a21a7c35084a907e62e6439fcf2b0356034422bc73f013d0fce34f8bc309523acc18a862f08ae0c1402f800100a20124799809f03020fcc06080910dd21d543a18bd7088a319a5ebc63317860004079844d1d32111463e8577177d2f0e00080510156028c0578bb716463d0c5cc4b7b804a278609e80528e7f02ec06081ce830b0004028869f0d422e4c0c28c0088af0c5402884a90c5e31d47948c06857f0004028869f0d422e5c60181859eda06aa0c0c1e103ca2dec7858b9c8003000405680af183a06140c08001015a028c05782bf0d3e1a8460e8c4b18e641c41d089df058317dc22b42bf800202bc05680a100a2307418a808f8952027a000cf0900021cfa006c3e11379000616080010926003404781810d3e1a846258ee907422fb47598c5f09360afc7ca47719e4a2f0a160c2c10e7d1dae1f08bc28e7f0004006869f18e6127422bceb318bd0cde7b48c2885830004047823918023f0424d904f181908e62498ffc80033c240068c4b000208e4006808f03020e84350869f13be1a8c352864d058231ca000c001201200346034239801a1dc402e80490e7e023c000900907c6024437587570e4e1c0c11c8c4b001a023c0c0805d0742063c0c6800b018e06b415d82d105aa0b4c5a78b2317ae3ba40218097010108e68048c06800300343b8873f00ba01243b5830b01221ba437586ed0eaa1d5c3a986d50e5e1c0c38f823918960604185869f0d420e844ef8fa300023ebc5fc4001801a1dc402e81810742063c00080c300a201247b88053066e04e409b845684730034625800d0ee20174024876b0616024437687530dfa30845fc823913c13086006877100ba01243b5830b0e7e023c0c08c20866f1a7c350861b0c2e0cdc4ef4c218d461a94603864d18e630842e38617046d308604886e90eaa1cbc3508f0d045e) (q (ReplayFast.packedGroup 6 0x1a8c35286a10c8e177415b83a1169619cc33585dd0d461a9432386a117f22e04641838712b6179c4af42b798262f841f885c9182101960c381fb056e0ad41c586730cd6177403242b7a02e0e8436e86d8830f07ec010809301321a840f481f70e6e3de415b8015006a0b3c0c342b7812604cc02c41878d3e1a8480b83a1030e0adc35a884316be2f020c3c6a10a6a061c5dd8b250bee06c442446d98d3e1a844ae89550bee061a309c5350d6a2cda0fdc02103a2026c04c86310c5e171c0fd8beb18ce1b645b886130d4224146014613870e032c184804d046a184a36ccc5f088213fc63041fb8042026c04c862f0d42241436c80210132026c31885c70c5e01740e8838903f607b41f183f107421be45b28bed174e012c06584950166024437587570e0606240d687298682412237cc1ed00021ca41c386f915991ca611a804d0132026c31885c703a2024c331869f0ce61a9435086b312ba2554145848908a21c8c38f83f500821d2c3a986f10e52024415d85cd05a2412402c82a31d9e16fc21343f183da01740e88c0717522f845b38495016601341c383f087c71a94350848d03960f8c1d086b310620e1c5f68ba7105a2c3a418c6a116c22dd44168b0087c7301c5d48be116262d9c23981b1070e20c20fdc66b0db20084000867503f60f8c3b88e8f006a3a5428643e38d4a0f8c246886907421b7435948698d3e301c5f08b1320ae11cc1c389768db3008404d80990c5e1a84482802103ee07a402e838910d200a45f98235009a07dc0f48099013618c42e381d1203a2eec36c8c6a90d31a8c2c7869f0d42301c5d49057181a21062bb899307a2277241fc6a1164a2eec635882d836211cc42047738d46163c000869f0d423a3c57b8af115aa15dc4ee46b38d3e1a844ae8955089a25421ecc00108ad04ae34f86a112b626540c1883681170e8483b40218042000409540218d66008418786a30d4a022c62b8eaf07b24164625864718a618d411b40658d461a94323848d07c620b43b98065070e08dc5f6863517ed1dce3b9861b1f3520b65fc83870d3e31cc837818708e625da045c021061e3abc04547738d3e26544d7844d12f91da61cf905e8e6f000457f872b8d6a2bda359c02109520c3c63a862e8a6702a436543e38d4a123434f86a1047a2dd4580830d88e627341e88976847740940374021804231741f18b9280433d44000823b061a3c5c299845707121a841d0802117d62dc4634804d046a032c1c3895d0c36184e803828a80430e241d08613017e008435086b3070e1be61538b6c8dbb1dc4032c535047a0e1c5f9402187421a7c350876912aa257422881e50bee114c0658bf9046a112c09786ff0dfa1d443a986cd0e561c1400882bb0312008403282d1035a0204595445788ae2ba2362c82d079620fa359cbf90bee41aa309c0010d422b74566907915fd14ce1868f1704760e240008adf18022f845b3804d01960e1c09786ff0ea21c8415183f3978e08c4141430d80020c5418686f8873b1acc1ce8532861b0c5411d83f309523abc18a86c50619115e1538c2c861b000434f86a115ba2b345748e8f06190fce18a80010dba2b7a11dc4570c263c5c59680bf13c2115c3098f170e6e142459680bf07121a7c11d8c491762416462b85f7013e3de41f9886903622c7211dc5091e2e3d445bc8f290742142405f869f0d4212742fb877313be14d411d809f17761d5c3758091014a0fcc5924b798742142405f869f0d422f040c3809f1ef20fcc4218b5f83622caa59bcc7f0d462cda5aec33d013d2cde2c78b3718e51cde04b861308ae1a8c5968737094e13fc2c48e96969717dc7bd473788ae184c7a885090e6e3124541c28718c51cde351858f09260e2439b8c5117e631fc5dd8c6b056e0134059902304751cde34f85350e6e2cdc5d88c570aee17dc5414b378d3e1a841d086b513ba15dc5e04b2d80021a7c3508ae915da2bfc1d085f713be14247474613862a184c060808e93c33de47504613862a000430986f995a21b7605f808e8c270c5422b83891ea212a431885090b8e184c5f98c63177631ac0268235092a1b660598f0c8c27142418a80010c261b1474746138d4614242c783150002184c1d08ae90d8b02fc04f4613862a000434f86a113ba027c27f80bf15e615cc57845cd80022b540598af088af000456f82a717fd0fce05f8f7906723df21c4c389060a0c0c5f4438997ae3002095cad1054e2e42045c0010ee23a3c1538c310a6a30f2028cbf3005314d43b840038db218b2000cf090d3e000c829800100061cc45c9869f0d4201440d580d1168e04f409583891fbe03cc030802917d2402460082bf0bee315c0458efd03c63144160c4ab1dd1022e24990548053018400080030e622e4c34f86a100a206ac0688b47027a3cac0d6812b07123f7c7cc86d70eae1b8401481d51762312c7a18b1d08e601b2014c12b000600043988b930d3e1a8402881ab01a22d1c09e83891f321b543aa86f90186012409340038d3e3acc00080f30116000c80482c11e16313c045800320120b0434f86a100a206ac068812b07123c2c5ed804900522dc45a58c03004a04f402f86c50122124c7b98c5e8053022c001900905821a7c35080510356034409583891e162f6c02480610052115c0484029800203cc80481e500921ba43aa86d50052) (ReplayFast.packedGroup 6 0x2ebc2848b6100b20e1c0b381c90bba2efc2e4812a861b17d43b4894e856f40bc0ee805d00021a7c1f080b1056e2fe456e8fad094e15bc17187110ea21bbc048804b0a122d9215bc0b107c2077402e869f009a0adc24e80910dd21d54385830d06460b8c2b74323809a1a8404e82cb05a23c0a186c0b1093a0004225850915990ade02680b107c2077402e80010d3e2bfc15b856f05c61c3c3a986fd20c6032c4b442e38ae202dc01a8215057704e402c42b7809a1a8404e8c0b05960b4477d42138aa240bc34f81cb031a02742b7857104262e9c5e08fc51612029c225850916c1084e0ee805d07c202c415b8b0f03621d6c10942b783ba0174026821303622cac24e870284271a7c10940518042019415d82b700a10aee5e086b517750ade34f83e1056e0aec50a86151eae285a15dc0b1005214dc24e804d03ba01741c142b798fe14d43b541fb8d4640bc000869f15c62f8c5d583370052308c0fd8035016e129c1714239809a0a120fdcb17014a112c2848b68831b1a943508f3d0595055e0108065064606140068157031a02dc253809e831b1a8c006869f094e07ea0abc0010d422bfc56f8ad50bee0e847e6400d8042019415b8157001a40bc0c6861317e50616350818520363faa032c0210d4a1a84032831b05960b3c12082f7047202e404786a50042019418d86a31f9108e603286a106360b2c1688021205e077402e82bb17d630645d9804d07c202c411c8f0285771a8c01086a500ca0c6c7e482ba8253171c1178015205e07740008ae317c62da481a804d01960a2c391874b00b21c0409c812885771a9418d86a105960b3c12082f705a240bc0ee805d000208e415d84ab013e02dc1868ae2857740bc0ee805d05760c3405b808e8c3b1944316430d80022b7456a8fa1009a0f8478142bb8d3e1a8c3508bab184614d42c7884118390196032809b013218bc35180210c390ade01082b680cb008481781dd00ba01945f58c03009a08d41d0830d057600045768035074612b60b68c30874702f402c42bb9806306435286a105e62c7c16a80a705761c9c3ab86eb0122317c24684ad114d0c3660183a117d601340008aed1832184481781dd0d3e2ecc1f080b1061a02dc01a83a30aa212ac2b7857100b204e410a870f0ea61c7c7b883e38d1e1ada1d1c69f0d4226f40008aed0d46318c2aa89bf047a1632186cc0318321a943508bde8427084c42a884f0e2211447a341878052308a0abc6a50d420bcc0e581570742061c186853517760e8c592430d8d3e1a844de88a907c20b5458441878d3e1a845d58b17184606c429a884282af1a7c5fe8b13175230340d883e10a6a213a006c0010d3e1a8456f8ae315aa3a3c1d0800c80cb008434f86a500ca055c5f083a1030e0144255856f061a1ca417882a517cd0c365f18be117da1a9435082f3091a2c3c23982d5114d061e0ab8be1074200845f180650d3e1a8c3508187174e02dc01a83e1137a14d41f18bf282af0084032902f03ba017434f86a5009a1b6418684ab0ade055c36e83a1046a1ca416882f10df20aec152872d0e961bc461a8737892a3ea2394c035017a3df410f80588df31a9417882a518291b768178bfd180e02d436e41578d3e154481786a50d420bcc24686f90742055c60e8b2305aa22ac454844d114d055e24a8157162e02d4381c44b1f262c020abc495074202f435080a908e6112c45382d505ae2da45e58157007300e402c46f9a05e2ff45898c07014e1b7624a9026861b013481781dd061a1b741d08235005231ac24a80bd00ba308c05a80910dd61d5c381872705760b447be8f4f035a2d5406381888dbb00a4606430d8d3e1a9435082f3091a0c341d086f90dba307463582d50a6a22a237cc02916491b7634f86a108e6229c4e682d50a6a308a186c69f0d422c4c6068c070a6a0c3236cc02100ca40bc34f86a3030e02dc01a818d07c712ac171c56f0b2208f62948058831b02dc02681dd00ba0adc1d0823507c61bac3ab87030e4e0aec1688f7d05c606b40c68189019608f21f1c3d9183a2edc63580b120750f6624a8091016a02cc5d542e3816e3e3a15bc6a30b1e1a7c5fe8ba9181a301c1f085350aee28420c3c6a300421a7c352848d0396061c25581fb8ade164427d83e2830f1a94179869f0d461a842c78187074220fc29a8843139a27744de88a900d2081c58441878d46163c5fe8b1317523034603847307c215dc5004065a05e077402e800115ba2bc456f8ae3009a02d424a83a1046a024437586ef0eae1d4438187270e760aec16882d505a62b1456c803f00ca3d3c05c8ac90102031c0d6818880cb0e840ee80010d3e1a8c56a877307c212ac2b783d50b220e1c27d8acc80431a84010809903a201945c98b97171201840268309030e3c5c5d182e307160b2c24e8b87160a0b4401681fb047602a45cc41fb88e62e620c3cb89061201345cb806103a2026c04c86a10c622e642e3849503f60e2c1678b05045e061a0fdcb971732125404c809b0c62171c5c4800115a2074404983d9015202cc5828b85006a0adc0fd43d9861201347a4406580ca0f6215bc21700b107ee04d80990e5218ba0c3c0a91e190196032800115da0a9c61840658d42008404c8065059e007433581fb013619cc2ee843280cb0084032818703f60c2c15b43f18bee3faa15bc6730cd6))))) (q (q (q (ReplayFast.packedGroup 6 0x289c45881f3114a17e41ce8af6846f01841ec8091183a02c45db4181818a04ec09240038002000c14d829d15cd0146018801080070034000869f0d42000c0f381ab003208dc1c484570d3e1a840f381ab003208dc0608f4302fe03cc785805103f60604352848d050d01461538050846f1a8480541818d3e1a840d580c302fe03cc78586a5062a027c2468493095606041098c0316e2317c58f805f0a65084e109877083f707ec5b6412b80022b9a028c77100021a9456e8aed159a0e1c226848d0255000e0008457001a05fc78580f300a20a9c001838b0d4a123411b4003801a0144153800305460c2c05f82c1027230c4785808b02fe03cc0f281e103f62f9c09686ff0ea21c8478383f2861b19ac15b8f0b0cea034477681f300b205a428642c1856e016215dc0d1003d0ade01b82b6850f0a1c61842b78d3e1a847ae42878ee20794226812b070e2f842fb8bf88007003402880bf062a0a9c00183411fc600341c48c310ee23c2c045817f01e61a940308451089a2ffc5b681e103f604ac2468fdd006a2f9c78387230e960aec3788701012204940628b3101662d3a11bc771186211345b681fb0255084e226812a83f70e1c5f3412b850e258a045c04b009a2d92028c17f01e63c2c00086a115ba2bb456a8acd0612075c1c3805115fe17dc56f830f059e006477681f30e550146030804d00021a8418a8af10b9a125404886ed0ea61c7c028828b045e08d41678ade80a30c5477a400d800200340288ad1053e2e42028c00d000207ec00690090d4a084c11b8051053e0a641788c3101160b04095408b87421a7c3508c15187a14d445482d3179d014611b83a104260034804800101160adc028829715cd01460008ae30d3e1a943508ad905e2014215bc00105823a3a045c00115c62bb435186a515fe19340454237801a40240008adf053e2ffa109c00d053a000414d8ae683f72ba414f8c2c82570adc62240298162029458b402189524152006c00d005200840f6800115a207ec5c84021805200345cb806100422e4c5ce812b0d6a2e8a095cb9d1fb62e4c0c08b89009a40bc5c6800115a21a8c3528b99016a2e440b682a5170e19441188f0d0256171c04c862c805300345cb8021172640bc5c68b8517262e24079802902af11443b5402980c2055c0148b9882af02c40eb804d1dfd00a631d8ba0801b008402e800d18922fa460b802918ae3f9c0ab8c4b016a084c616800115d20a945e8823105fa01348228f0c82af055c014cbe9182e00045748029189608dc5e882a5185908de255805d030e084e0ed8b6e830f08c405a849505fa013439b8f0d0dd2171c3aa862b0c621cbc319831b20720cca014cbe900ba116c628849b185a305c0008ae9054a2f4411882fd009a1a8c3528c4b016a3c342e3802906361872014cc17016a2f4460082d300523c020c2c6910cbd055e628853518ae305c339866b0d461a9432485dd18a618dc11b4065863618c2014c63b18a50036000800d005207b40328aed095a04ae05e818680cb019401086a30d4a1a7c00680290c9a07b481781dd00ba084c09581570ee2061437b8be7186a113402680b50c721cdc37487550e863a642b882e3894e15ba0c2c1850d42271c1e88970830b18e461a4157801a00a40f6800102ae07ec56e4157804240bc032800d00521a8c352864d03da084c24e818502560b8c33186770ce619ac18680bd02da0a9411185dd18de055c0e2837f0731055e02681dd00ba1a9435082f7059a3d9c117832b1e1a112c2e48156861b00043508af10c7214245668387078a257a171c6730cd617746378a28825704ac60a4287878a1aca0c2c02100ca003401481ed042606141438bff056f1a841d083f0850f1a8c352864d03da084c0fd808a842731140008aff03f702f40b6818784463ddc02c41578a122dfa095c6a30d4a193400086630ce619ac5718be3183a0a945e585dd0b7e309c2e4863513ea2ac411b839f0d6216b4094c5370cbd022e00086a115be2bc41d085f71fe100a60328a8300ca0084014808b0d6a2fcc339866b0d461a9432485dd18fa18dc2e48a29078a27d2014c02918fd022e7988c2880a30b4c454400d80ca008481781dd00ba1a840ab8099001a2fac60c8c69176601341f080b1050e318c0fb8b7113e60e1c4a783a10c3e1854601903d066900360ab809301321a8c01080650d4a1a84006855103ee014416582cf031a04a45d38bc116c20e1c04586f7078a192430a895e82530b443b88537205e077402e812907c202c44f98451030e17d40958b65070a022a0c3cbf90257013478141298ee214dc3508be3185240d404586f71d060f144a8807f0c3604a4095408b8ee214dc350830d13e5014681786a1030a01445d38ba917822d841c3808a80a31dc40ee805d07c202c44f9845103ca012c04886ef0ea21cec02885f708962f82028c1dd17f2304c1c383d4801b00840068051030d055e0108065205e077402e80010d3e055c5768beb183231a45d9804d07c202c40fd828718c6084c15b856f05c61c443a886ef0e6a024430c9050856f124c191421398322ecc058805d0d3e2c7c0e5818d0362027442a856f0c3e15c479641fb98322ecc1f08c690d461a943508c030742271430a864d138d055e0108065000219cc335815703f6014410982b7174e2b545e08035016e) (ReplayFast.packedGroup 6 0x11ea3a0c05d00b61cf610381b88e77165c300473782260e72398c4bb0a7d1cbe18c83b11fb11cb62348fa508d91b7e7a586de8e5733bc23b8d9a8e5300d404147278ad6132c1c1472383de035c0d1471f8c1a123a2a0c5411cf51c6e04b80950c5d1c6606d835b03451c5e0f7871182a604da2a5c67f048a152a092c1e1070e0492381c4cb0ac20e0a380c13709f605f237fc0d103ce06fc0d142bd85a608cc15e46fd80fe072a2eac5cf0baa19fa37cc313068d1bde20083ff0cfd1bc602f83051e6d1bbe2de84228ddb130c191414f838a053a375c1f5013d1ba60a981168dcf07dc09b414f829e088a370c0a30046014a36ec3a103ba0622366c1f90d991b6608c812101a60afa367c5bd084d1b361908e9c8d933ecc10846c78b7219fa361c47700d91ace75483d48d630d341d2467587ea108a335c01d084918761a983a68c330bf42e486371d6208e2228c4511e5d184e0939033031517e6122827e8b9b12a474545c58d0a0e622e1c1db0196049a15ec2fb1f3a0af22e0c3f5084d16fe7ac81268b7b0fec1fc867e8a9f0c841ee454d80a61b547a581268a67029c01682d90a65152e13f85498b46007a2a3c4bb0816136a29bc7211d5204ba299c05b1ec108ee02d823a89e7013478644f1806e0162277cea50a1913b617f905089d71a8475c44ad80b63be222dc3031f19014e0248052831301740c44283809a0a0a037c05b00dd0af602f82bc831701740c5418f80ba063a035c05b00d50a2e026828a85130134144412f809604ba093c04b024d04b6025812c824b012c092445580c2115222cc06108b101b602d806c88af12cc23c43c38ea60f0a229c7530e3111463aa8ff687731d541dc444f8e7a1d32225c73d0e8d0fce3a8874887e31d4438843bd8eae0ef21ecc7570e2d0046367801087ab1b3400843c38d9200421dec6c700210ee63618010876f010c75a43b58d0216fa1bec68506f90dfe342837e873f1a841db439d8d0613b21c5c69f0a910e2634f854a870b1a7c2a643838d3e151a1c0c6810b790dee34085c486f31a042e043378d02170a19ac68309e50cc634184ee86471a0c275430d8d0613c2185c68506f50b063428380857f1a141bc42b78d420ef2143c6a107710a1635083b4846f1a7c2a7422588920082109c6851d4d083e01d8e948003000457f41fb80022bca0f2c00115d9075e0008ae8831b000457d415983d2056409b418183d2053c79041578d821ab2079c60d05e1024617f80b107c20cc2045c60d0911014601a80b700b100a60f68583044900867848002801b1cf43a0400380a230c400180511859000e010800d03ce3cac0df8f4300c205fc785805101e6000c0f2877108a211340149009057e2db402581e101160a645868bcf16862c6c01880a70475022e0018051182900a6006817f1e160144079802103ce3d0c35281fb091a084a010c051185a00340018051025601840bf80f30ee21144014900905320afc01082bf182a2ebc0f0804b01620f847a68f02804301847858b6116d2075c1f08020805300340bf8f0b00a203cc001877108a204ac03086a1011607ec817802902ae026404981d1031a30541078baf1e761a8405883e11e0602444a786ed05721d4c59d86fd0301083e186800c831b3c2c5b08b6901623fd20abcf0b02fe03cc81781fb01161dc422882b70d3e1a8479581ab018603440e780b700b204e45b681e1024a3d5411b405180060034785800100a22bb46248c1916e20a7c152902f00962fac5e9838704620a0c391874b0dce055c0f38f431e562c7c0d6818780b6029c16c802d00d5055e006800300a20004576829f17d60a945e98231189240bc7858b7100960e1c141871b0eaa1cbc60c817f01e61a845d980b107c2253c19882b905a23f8c60140518d3e1a840ab829f054a01440f380bd02da06ac009805880a33c2c045806102fe00a43988be91762305c6298bd103aa0bf4058823100a23bb404c809b03e6314481b8f0d0b8e17243188c5680a308c417e806102fe03cc06180d1168e00c40288f0d050a113c185405180c2172462b84a9030e312a014cf0b0116055c030817f01e640bc3b8845108a611340eb81e105820264049802917562e9c5d2838712ae4134391874b0de21b3c04880a720ce0314028402983c240bc785808b00523f7414380b107c2024478186e905a21d547f18f7d0e1606b410740298052063419183e1161a3c0a191cb1717962ff416b802d04750b06785808b205e075c34f86a10356030c06882c1174e2e945988387046200c4141830b80223fec39142c18d3e1a840d580d11e5606b40f0902f1e16022c14380b107c2024478186e905a21d547f1870b041f083c09d8b3505a62cea143c08b17c62cfc5e5903504623c7c0c041d79e162d845b48b6303ae02c41f08f0305a20b4c7f18b6682af01840bf80f31e1600045748ae3159a079417f804b03c23e8456a828707c23f8c16881571e05079603081e71e5606fc0d68f431e1600045718acd1f6e2b1456482ff0096078401581e500d61b843ab86eb0e6e2bc20f2c00105a20b547f18ade804340243bd802103c90a1e0308f0b00022b8c7d08acd15aa012c0f083e1050e2b24062813b058207cc57b849b1e4d0b060008f0b159a012c1e18f2a850f000456f8ae30d3e1a943508fdd01a22b141798eed05aa)) (q (ReplayFast.packedGroup 6 0x24222f5c2e50e0217ac32586c092170ea448545eb8c9a0ad42248ea1171239e434b88fb0bd62402750c51317111c06172831b1f8e1a9c3804b89929a253c4a54b1d8d2e246a380c631003e1a5459f46f1840e16020fbc1f70e0107760ee86f08bc3178458e4b8797122e1a649c40d178d31a60168c6897a718545e94bf983be2fe2361c0a90d852bee1898afa8b7f032c2df44ed816213b2622c1f3188931ce05d8c928e2f00ac639454f83f2153a256c0d70e2d028e05184ac9d2b0d6c142454183e615026f4cde91d2a021274ec46908ce131474cc3f706193a5e153864a9d2b005400b82c9013a119a747c19b1d170e2c33e83ba9bd3025404b82c9003a119a6dec4ab0636027a6d3c59b0c01366e07083709aeb066c67b4d6580c2017c4a74d498bd61a72693c35b073d348e021811e9a3710445864d0d81de145c3e04cfb8f3a145c3d2406b8bda179c2f88ab28047008c035412d9e3a04b2394c0b70e5133de262838a99e707cc09044998152126411d4cef8cfe16f4676c5a9003d33a61dd83de9957091c760406b814601ac029414f83d202e40a74c4589463112112c6bf04491c4606787108c5b08fc149462b8c5602743164c9385ca410a648c34b0cbd1536062802501561532645c1d519152cde80a9031166d322e0588af6990714ac1114c7f83aa31f6062812698f3078c0934c75865a0faa625c1e118951b260ea80ab0d9131ce0da80a500d931be1c08679061931ae628852c8d930504364805298d30b640374c678c062f2a379c1411ab91b4e36984b6889f1bcc227855e98c70ae47394c618c2e0f2c7774c5f846a13ca62ec25906e1315e1818f88844b181c35641e5844a0792629c65706d93146261830c989f16841da4c4b861240fa4dec4c31379312634486b6988b150c2b749c58c1a271261ec231180d30d60b584e90a5930c625d84da9853180c1c04c278c161ab2611c68f0c2e1ada610ccab0286324260ec13b1921306660c8141028e346a60ccd25027a34fa29bc5370515305e649813b191530560a08d8a98270f2c7694c1183360722606c0c515ed302e305827913bf277c15f4c0785fa13ca601c6790cfa0942600c4a908652ffe04d809702b608aa5fec097012a18c25fcc535031d2fde02581e30ee9193e26684050cfd192e32586a90c9d2fce0f0812e8c27076c06581af0276184a5f8c1fd07cd2fb610183e697d71dc42c74be980d206f25f1c6a10d592f862f58eea97bf103c5edc5970b612f5e0f58b0097a72efc5e8c6590bf51a5e344869689af196426b85b4979f072c0e4803d01092f2e2d08380978f178c5e1c5950b6127ce1da8381008e27ca5e0c35f02020dfa5dfc5550a712eee306807f05e52ede1e583e6976714ac4e64bb19b7637142fb8dce975f09ac1774bab84d60b02349c6930b36197a5d4c353174f0f445a54ba585b233da5d1c25906dd2e8620884da973b180c3564b9b9a4a34840d88cd4973303bc1b64b978d1a1a625cac34b01ce0db25c9c34b06d92e4607081cc971b14944ab4b8b9a220b5c6d94b8985ae0b4c67d4b8799e60b546d34b858b2e16ca5c0c51310852dfe22685fa8a2b14545844b7b857211346f48d49070e36f25bcc44d0c012dd6262838496e3168433f4b6f857217f25b4c35316952d7e1a98b6896ab2d7c5aa8d27036633b25afcb5f1ac92db634286ac96d3060c1d34b678aaa14ea5b2c4cb07092d8e10f81ca96c3144c73c4b5f9a4606d46744b55835e06c466b4b4f8c363bba5a5c2b907492d1e35386a3167f0934127867e967719fc12783ba966f017c17d8774966b36440d88d7496631dec2364b2d82120b02595c47108ee343257dc0c115f52c9624086ac964703040f6809e963f1a2c2f48698963b1a2c34c4b1b8bda103c2db45e58bca1a6258bc4cd0a0e100433f4b138a4a1cde2618736961f148c73c4b0d8b2e16d2584c4bb09b90e5619683e4871b0e3432b8394857b18e42fb82bc960b008c239806c80d740640354b018632027a57fc0db03552bee0f5809e95ef012c79345bf83b616fc382818895e708cc16b9014945312845144af180d211fa576c5fd15d30efc15a828495cf194c35b4ae3857218546f74adf8ab6187c35b4add80fe073a56cc5950b652b56082830a95a309ac15f412181a2068a08dc1210026046a566c6150d712b2633c8380958b0c641ee4a83898a0c8a514c3fd0865289e34f86ac942f096416f4a018cb616d2215c6030ca110862108017085527d6020848313e70fdc21149e186960daa4efc67b066d27762aa857c939b13141ce49c7898a0c321d4c3c50751271603f8490937f066c0e649bd88320c324bbc51d0d3525c6344876a92d31afc356496386960f2c1c843f98cf20ed41c0804707f2108a4aec263003d255e261839c92ab106419b49518a1e16224a7c6150bfd2416289884e9163101c19148ab83360e2a454c34906d9229e2d2801e914b155429e486980ba0184398484f8d121a6a421c4dd0caa1a6a420c20b0b0120fe088830c8a9316942a44831898a0e0a416c19b0ef7132c1c546af86761aba3b9c5250b111dc61108219013d1dae287869a8ed3044c1bf475b820e0e7216ec32d05b91d5e07781ba8eab09cc15f47538d021ab23a8c16b03911d3634186ac8e970904164474780c2016c3a3474980c2017c39d47478966) (q (ReplayFast.packedGroup 6 0x12943184fcb881e21427e4c26f05e13f1e3578fc504ce0bc27dcc3dd05090cfe19f845f1d16067c0d084611f713f16357801f00fa0bca7dcc6af05e20bcc03e825f003d3c7e3608be29e2f081c10187fa9dff39dc191839d07ee3bf607f801e9dd3065c0e64eb1840a1602624c01f022e3a625f0cf1f10a12e2628e85230ff52d6e07d801e968f026c1ee42bb86460e741fb82ba87570eac75949e7954239e44ce483f8a4e045a2ffc5ed0b6d0eae341869f098a118422f838b075606642f5801f1d5a2cfa2f5c41b107d0eae262838b1f72118477f83ab08320c34068801f1892093c19b43ab8bd613141c58fb9075605fc15a84490bfe17ac262838b1f723bfc1d5817f08c21a7c34182b50892068c00f81e7167e1a1c5a38f1713ce1dac2c545ff81a20e7428785ff168f3fcc5f045ff909e3c5a2f5c3ab098a0e2c7dc8eff02fe118434f82b5089217fc774841906460c3429585ea8bff3bfc15a84490bfe007c068839d0a1e213c5c445ff8d060ad41278241167e255475885ff129614745a345eb81a2045a1d5c4c507163ee422f8efd075600640ce82cf1e6a3c721d5c69f0d0613141c58fb91dfe05fc23082b50892007c1278241167e255434389ed0d7e0eac4f3873b0bd625dc7f98b5a9f832aac7898a9c93cf3c5c7f989e6875711241d58fc093db1a0c51349e793da279c7dbc5ef1f6d3f064a58fbf926e23fc7ddc51d1cf13ee622f846110513ede28e8696905306841628829003e01dc7d9c41b09210cfe19f8eb29ee7026404d8f729f6303840d34faf8036005c08e4fad86960dba7d5c6891f53148c34d4eb99d722a727d2ce7913513e8e73c89b49f43133400f4f9f8d1225da7cec2b50e753e6e35f85889f33304c4d64f95982626da7c9c34105ed3d6e4a68f5b12753e3e3488f8d87961ae27c4c217013d3e0e10e811c9efb1a8434081569ef710142364f7981de069a7b1c4051ec53c1e1878f069eef093c12083b49ee70b3c00e846c9ee31a242f886989edb0f9c1e5898c8bcb1a2c2f24f6b8a2e213a7b4c1ef01ae06927b3c65d09b93d8e1fb83809ec339e447f4f5d894a18ba7adcbd312613d5e0bf8ef29eab2d8440f4f53840e06f27a8c5950bbe16c27a6cc7b15293d2625d84de9e8f0d241cf4df99bf229ea7a2ce71055537e630b8a749bef22140778a7a9afb37dc6be85771bf13d0e30a861b15493cee30a861b14ed3cde00f83631e63133c33f4f2b8682192a77dcefb15553c4e2f78eea9df7155454b4ef58aaa304a75aca6710e23abe3a989a09d43081c2be4c7b89762efa45ac0e911692d9e35f858e8a8b12ec5b3433f867e1512624c24104f6007a5f0c73b129e27ba5adc73b13e10cfe230845f00fe20b419f81cd03960e2c2698b5b05ee0904021801e96b70c3c06082cf1e6a005410b811c867f117c2308199032a01fc5ad82f7067e3cd25adc24116a709b400f49f9813208aa2a2c5450ef5243630a8c4892170f144f8490984820cda2ffc73b0bfd211e73c88348ea703bc5c945ff8bfe18544a04545856a11240bf85450ea61afc423890912163ad45a98ea092170ad4485826f121a0bdc1878ef5059d2436241837a92173c5c4858be11e25242e7f989f89213112415a890b1212253c15a890c908f0b140d0845f08c2211a5a9c0ef0c02246632d836c908f20a400f807718f51d4e3a98f2b1dfe3bec34f8449056a05fc22f8f311dfa3abc38088470d59212644480ef14fd211e34088490e76211c5a980ef1d6921264248b5301de24625a9cb53168a1ad45ad475382fe1a7c15a84491e561d4c774490d87522432799c6171ddd3cc677e858f03ce068c00c82cf1e6a3c1a797c1e7013d3cae22f846103420b14414801f00ee163c24880c11e553cb620e84909e57011c17b4f2984a60dc275ccbe115512a6e2f48a9a8bd73fcc4f245458bd6151475c4f2781de0dc2792c2071e370f141f34f139fe627b2771c26f06f51b1e2078b0c8a8b3c4c77f84910a8a118434f8f1b0d8e19b413783b4968f1a1c4a48ee312951b1e3538b47059e0c3c00f82f701b61b1a423cff3108d3c7e10287d89e3b0c6c3254f1b9dfe109a78bcff313f53c4e16281a10922118478a849108be11847894f15883a007a789c427008e241c4144f0d8bda2f7a785c4b50b013bce10381b69d733ae477f8ef29e0f0c6c3244f0381de081c6944eff802a004c167809903453bf604a8093059e00640d14ef38d3e1d4c7794efb81a2047a77cc20714613bd612783b49de717ac2488461084d3a8675088489dd30eac485c90b122d3b060f382289d7317ac22f846103420b14414801f18f712440238907867e0bda422cbbd18f615dc63645eb82fe117c23082b500c6120c03e80770bd620a442289071faa23e2422ceb90eae211275ccff313a121167f988449d6324cc39d89368bd70ba403185eb06f605fc15a84491d621cec42f873d14113ad67f9894f13b13ac6431873d14193abe18c89d783e2027a48ccff313ad17ae174837b00c624642f54ea789ba3a9632e836c9d433fcc4a7884a90933fcc424491982fe0ad422488290eae3fcc424873b108d20a6161819f013d1c0618d862e8bd70b94031854502fe1a7c15a84490bd600640d082cf0636192c38089090e7a253c4144909929e2462380c827122e081c0dc88268757180432d85970756) (ReplayFast.packedGroup 6 0xbca7fec6071ff9402e35788431e1d3f167e28361201541de1038ef301c2039c1ce850f0afa41d478786b507cd41d62938808a0e3223455348a981c222a2837cb931cf20384287839ca0db011c021830ca07740ec4644f638c063d8a484c909059141ae23c906988823baa833c17f20cb0efc1434b61864a2d82822c5551826264240cd045103128fe5228c7b147d24262d28908940328041b550559ed62aaa819c81d111621f280fc047084d0f8e30d83e2a007102c2888c309fef27844cd4fcd89b20da45864f9d87ba3b227b6c3490509234e4698c7b11b524460bf8286915f0b24142433f867e3aca445c2591709217e05c808090bb23c47e648438c22192a170c06905c10cfe19f86051fb51d761a28650867f3f6c19f875d1086217c7fb88671f3e222c42e485f8eba210c416885f1e26219a421c1ad1f3a1d744218a071f3e283a421cfdb115e1d747f58461089224447b68a7d111a29e42d088429edb3db4533851d1cf226327b6cfdb1fd6118445382531ed9229e1bd83b5083a229a7b6c44906d6196c1a486010bf60ad430882850c963b661df8ed892231d744918f9f125922be3ae88af0d7e16242878449203e213c81f8a72915f112419f875d1eda24444579003141e40cc82a503b84b227844c65033a02e09642f78b84a02f14745315003909e283a488c449067e1d744888f6da006405c53382071ed9405e80b9033207629cc12c9061970a10ec586503b8d121a6428e85ef14c540ce466902d8a3a231280bd017203f213c53e5017a02e213c5398a6b04b2081c5c28b0d086e160280bc84f1199400e4948925124624b41038f0f0a3a3fee308857d0d6a400c3254f15840e0faa478d01f0ca1208681686508ebb208419f8fdb0eba3fdc78a8f6b0892221c4468883189e094c4784821867e3f6c3ae8ff71e2a20847cec6bf0b123e745b34821867e3f6c7fb8821120a20aa7fbcfeb08be066c747838b0cf219f4275839f066e120c20e81cb00ea2f5a7e5c67b09d53c5678a8b670d7e16240d68f9d9eaa1dec294819f04453d5606086509e2b3d547ce8a1f0eba3d5478a80ef1f3a1124517851109ba223432e8a2b20820dba7cecf1501de3d5480d80ef1fed3c567ed8f550eba3fac350894b08c211244468681128e132c2d08c4f0d2a0e041228f149eab1d747aa80ef0a2e3e0e26e84e10cba101c80b836e9eab3f6c7f5875d08c2241428b86970bd224d4757cc4f12bb09d44ae4843989e0e0420e895c902b19ec1c0475d908620543ae86bf206a112443e88870d7e40fa419c09904451d7640a8843067e1d745178a25089220cc512882b103a09647e58b0c8ebb2054421875d105a221a3aec81510860cfc224875d106620ac82d881c91e3278441e475d905a1d72413c3bf0d751d76411886d0eba20d41a5869107962edc7c7839106da0f9410586210c3e0314645481590862054413888b8d7e25c42c44827905a3fea40fc449207d205640f8843067e112440a86bf0b12143c81a903f108d20562248827102a20ce7ce8e8e902b213c2898815209220ca413c82d2065207e421882710861a84224888b11e21afc2c4850f103e066c742481f9cf2207a478c5970c020ad47478f551041222e416882280eb01d40e58f830399210e19f888b11e2210c7574f6784b23c9a757c0ef18bb2adc62e88ec908703bc421850f1f362e047574f579ece0dba478c33f11161124478903b0e763c3c15a86110c8e03bc7ab905b84b21b1a81dc0ef12a32e4c4d642b7877e0ada478c33f111640ec83080ef11e22544421503b81de1afc4788b9318ba2e0444c48f181de210c2898b931339222e445893f11e2252a5b0c1fd07d523c628b8fdc9117112444588f120762d8282cc31b050940ee830891a9d1739e447e4b6188922454478d03f11f640ec7c7488b8d7e222c478891316c2246a5aec34516b9222e22490590e763c3c15a8e8b02fe222c481889312760f2c82d488b911641941e588f8a0cb144c10386b50af9222e445905b11f2418e28b8e78a0c317bc5ef505f880e17bc5ed505b840e1cf416a83e8a0b3250c4828932a0af232482ac98d209229ba829c99120922332828c40d08f90b8678782e10c22413e192864aa09b2234441504b86960612824c25913c1411e208873b08fa0b5c68d504581de2e4c44f504184a6313a7abc6bf1d16237c7ab88b6a00f3bac1b8836d0b5e401a479ce7911e52dc634a8b70911b166c30d85fa911722342898e79111540fe787903b8c22191a229c45304b540e60fe8b669d0b3a141c5503793c220e281ac19b17c6199c1c55033920a21b2817c21f0239209e41688269e0f3c1c164502b80d211f2813c34b1ff13ff6103900b07d60d241928ffd06d54096803836ea0470d04178501d864a0bc280dcb931349405e129837a9f930d047e450118c363e3a805c20707760a140bf83bf0e7a0fa4031832505e540262088fe6a00f197426f5003864a0fa27ffc06305e93ff612982f0970303bc5c04ffb920a21c27fcc25306d53fde7f88ef29feb0acc39482f69fe305fc3bd4fef87ee007a7f6c6bf17c53fae26981a1071525fe5c9897e90f321e40778b9313513fa603182f6867f0cfc7ed4fe781de3f8e75284de9fc303bc4214fdf895e11e27eec5ef0d2d3f6e1fe84a108cd3f5e33e839e9fa3250c39d894a9f9b)))) (q (q (ReplayFast.packedGroup 6 0x295e47584c11d6928fe2d0837891d720b4469c5e1098211244758c5d11a6295c53e8a3f142b102c22b48d391d618242248bcb14ae297c4698c7b151e285430b8df3865a12d431f4a5f94be37cc53a4c5d89823e7c4754a579e9a29ea475d05514cd20fe350801f06c233ba2ffc4b115e113062f088eb107e17fc26049a190b2115c44245ff880e17fa260c4c1098a0c34070883f11d6317241fc8eb0bc213046ba8449155626842038419107e115c52c49a1898235d4262838b11d605fc22489a1110e296480588ec934313042628d75071623ac2628609061a03840bf88870376018c248493f85b20dc2475c5e111d63e8c75c48eb8bc213046ba84c5071605fc22489a1127e42442038ee5107f295c475883f1109424626084c512e13f462f886969343131420c897089833f4420385e1134213042ffcac111da2adc12c85fe9fa317844d084c11fa2130c1868a9701c211244768ab704b2320c1b74fd193422aaa260c4c108323e961fb846a898311245558fa508d211ac04e8493003a2a5c16484c1158137ce2aa8c22898323b43c88a59096615545df88a508f637cc32a84c100ce01a40ee86ba9f4b2aac54b8fa5061a03842248ea5177d3e963048ac89eab17c42f78ab4934317844d08f551f4714747d18d491f493d567aa8a9d8c1210642618381080b106418686090cf616942028fc708da034404d8fd10349268654e909108d6100c1fb89a106961a341b6869b01c2143c19850918d120eae20c908d0cf20eaa846c419211718241c045e18bc23aca7e2cfc506d93f062aa86ba953b236c54e8fb784b227844d04c4986e2143c3ecc0e112ad178619f87d90d7e13141c5819f1fd635d462486050bc125be3038be28fb31f647ed493f948a21c480588da907f12bc578482986da0d2c4b78ef310711f66076833f098a35d41c5845f08c23fac3ec8fc1107e120c414908b127e3edc4a5508b898a0e2c0bf908b0a1e2734070908ca11f1a54677508d8a3a221c7798a2ea117213c55b908991da421e82489b6905318140cf86af10520bca41fc33f1aea3fac2628605061a0c8c248803d107d1f66262860508321f64633830d092200f4040809501764216318864aa10716941c050818c0a2f8a83fc259161941f612c8846a0f3304c481507793360f2c50c5075916e3bd4451505fa0922692827c99b20922352826c03d01760202819c5551f3140060e189bc9ff701641594fb380f63eca7e8c5eb003e0fdc24881c306193f1e1dd8eb7073d3d5623583f7080625c2641c65d177d2c7658e828698df041c6374c53898625c258ec2b50c0125c6191830d0a1e245607086f081db03b475948fb8a1e1bb2423c36f1ffa16d21d5c76b064503b67ed833f098a0e2c22f8461108e03b47f587d90832319c6ba844911f60eac82648fb8832319c4468a2a8757180c20c84c5061a0eac070838b02fe11247798c6720e1222e2d282630769211e076833f1fb61064262897106451f66301819f10523f1a378cc530d350eae5b38f4f09210aee2d28267076903b619f8d75075613147f5838b033e0aec42388fb163a2454076887510ae207412c9033161a101c21d84370646160410585270f4903b66ba84c50716067c48a80ed143e22dc12c888b161a101c21d84370646160410285270fb903b62248d75098a0e2c0cf891508de05fc1cd80ed11be096426287d881db3c3c39d83070e7a3bcc07080ed073a0c3428784070de22c34054825915e640040374b1d91f60cfc6ba83ab098a3fac1c5819f0576211c58e885b103a09642068b0c963b23ec1d582bb08922c745028c83116d2c7619f84c51aea3fac1c5819f189223ec1d582bb108e112458e88df1492320e0349050963b13141c5817f20ed23ee19f8d75075613147f5838b033e0aec423817f10fa23ec35f8b670b1207f4295880901ce06da47dca251aea21f4262838b02fe2a8477980e101ce41d41ce484782fe1124449884711f6245630286bf0bc32d9c2f0858891f720ac4a1891b12763f4410381b70372038416b88d7861a101c58648479056246c0bf8c49124224ec411c0690e79205e34a867e8fb32c347fe83708bc314ac7aa822285770eac19f8823122a1f6419f8d75098a0e2c2248847109e1cec2f0850f056a0c8c203841b161a0aec129881706c20a3c2d48250908f211c287851d1f3621b23ecc8d720f213141c5817f1f3e286c35f8b670b1207f429581b701ce1f6246bc4c50892417c262838b02fe235c35f8b670b1207f4287852b037206dc1f58e7501ce0b643d848d7898a0e2c0bf88fb03763bcc1b8836d11ae196c16b8600922b0cfc4b884c5064627341fb80450849244e103904f07d523ee07089710739208e19f84c51aea23ec82f882291f70cfc47d89151906244a48ac9150bde147458e48fb91f63fec83cc4c520bf25c482f83229ff724cc641c6bf0ee523ee262838b02fe11241038ef301c20e742878e7911f63fec7874c499906119c00e8017189214ac15d4c838d7e025c5b38c830b11402e034847d03763ff62038fc581c20c321d5d0791fb6117c2308607067e1a0c7f684c50716067c7f58d7508920eac7e28ffd201628927fec44920fa3ff4805887ca0fb11248058aa09f8b181c48d893b1f8a20aa83ccfdb0c0e0cfc1d5845f098a0e2c0cf8607109e143c19184830d5e) (ReplayFast.packedGroup 6 0x113423e898d03be167c2ce802b01ca062438383d492f3145c73c89790a8e264a420c97f10823ad67cf8a6090833e7c53e8841147525fe5198a6b130e2974533844d0d1a1a6c775843b12fd3a665248a9d150e39f45554e87979613ac7e38015003a108c1bc4e4d8392073405c80849c8f12ec73e490992120b246fbc015003a108a6cbc03b0559364e34d865509b531ee5e584eb0769317613a837a950b16942d18a8498a71464247468b8d1a1a2c4c54c498d221ae25e9c60900f63cb258fc51113490cfe42c86090d820cfc58f8bcb076a13ac33e8671083a10545df4bcb8cf616947e34a078a3a281a5dfc6810d42295c33f4b1f90b21b0419f841d082a065c576826315092bb630488a6953b2a1c25d8a6a931b137c53547bf8f7e24ec288892c8f7f147428b89228d2f145c4c3448f900614443fa433f8c1226343048269067e3114244433f832e182434086a1067e123c03d838106f619e433d866d0a95101652b828484d32c7c20f8417080a0d6c089837f04d22a12202cb1f080a13146ba819b070a128c50e4405880a2c7c20c8aed153a3b3c34b851d0f7d1a5e3dd869695db101458f841f082e10642618ecf15da2f2c5df851d0a3e1f025dfcbbf15d92f2e30186810d42313c34a824515092efe5df84af1796252c49889a1128d2f2e2bd855511ef39e447b4bbf91e62482576c93b15da1eee29187ba963f2c7c2628d7509ee0c8a486c90d1723240c49cc6150d221ada34bc93b12721a5a58fc40509863b3c191830d0a1e044c58f8b91153a1efe34b89390be21efc7438900972318244758380963f30a4475c4c3061a04444754aed909e24ea564c8a9073e2aa60f581c8929317c44a449398be224e254ec94b126224842268f5a951f295c1cf4a8594ae2a0600f8579832e3f1a2b9c5731c8e15e46cb45738aea15cc6c94a5f9b2a39142bb8e4c94af0d841b1801e945b169412848a98392073405c822a89f30c3c1644405880a13140cd83851aea128c50e830d064613e441388a91f8d287620c8a1587ee119a420c44d0f11209e34086a106c2169433f4815889a2f4a392c44d1fbd101620284190e4a20544138a151482286425788411d9e1fe2420c51f108128562aa8789089a28146098982904f20542028725152e101c2aa8827095e11fc2bf806303fa072c0e7817f01c226d6752853a904f106452c48159f3e1c92329c59b0c362bb47774405880a314c261830d01c20444475837904a63eb44cd440598a61c9420288150aaa3afc4138789089a296c30a86b70d7a194c32a83bf0bfa14ec488c2b51221209e560882709662962413c555136a14ec0bf857f0af607f428781c90646038433e836d073e195c41348158aaa319c40a8a150f120f8c2268a54942b15547ca8a2e941b143c19a49b5897219747e249a1889a223240ac60313411c9640a8725150a3dc454349a38c5638b2475c6790b4a1ffe2d18efd06191c964d184190ffe23ac40a89b50e49268e3ff88eb102a10144d18aad136b292430a844d1d0220642fd82b5077e1964143817f1cf9268e30489a1891e40044c6c3811f960dea475c81511d6101c20c8f71131926667b6836a931b291c226898c92e311344a782b5050a0efc40c47ff902a2aac55485f10ffe1a5a475c84f12e2143c33c833506f2234e0708f28902b180c40a8a87163e2a04627825313c2264a40ac405102a234c30188eb089a292458f8a43189e094c4f0897891d7180c47589a513c2410483848eb8c0623ac2038999189e094c624884e93332234521898da0d6213a4bfc44108f123ae30188ea902b0d9c40a48d39556213c3ffc5231d9e1ffa40ac6030832205446948eb959225c2469c6030d021a8420c848f00f60e041bd86790cda13ac0cb854a880b10142518c450ade21e604c886383f23b22202c36708092166340860917c513067b88a68880b178426084051aea1124446878910c6185454e85fb08d6164c32d840307ee0c34070885906dd218e4cc8a9106962a742d0836b08d6094c1fb83788f1315544528bbf02fe196432a86010d7614fe15a9064880b17846ba84c1089214fc1a587890696182420c84051ff20cda29fc9a30a7e264a202c679080914fe30a894f103217ec15a83bf0cb20a1c0bf853e8f130db423580e108063a62392c789150a28744d1834b0d220f2c1c88f8f15be0f941b683e7018a1c943108c8a9053196c1b548198c2a17ec32986b88983218c41484c120ae2064260882910c6415c43c8259206e03bc207902491930dbc16f8063172121c61a5836d07d603840fe81c890c720b475948399f6e236a414c8d31052101c26085e10892218c41c88db10e240ac522486391a620a420384c10c1223ac2f088631192144420384e101de221a464ca5f10c729ec4648863096a2834103832d07d215fc35a863e91d7299c7f3887091a720a41fb85e111a61a043048f1e91a720b4235487f865a3c5242cc25306f120a647584c10bc2112452b8829107320e443f844910b203bc50a897e90b3216420589a090ff37dc5c989b4907329ec4648a3710c612cc034847a9053295c2f084c111d6234c4c68609145a2f2c41c877b02fe20a242ac32d0c7d20e6077885510fe185c7c78838945b37dc442877b02fe3bcc516498d8c1229ec5e58a750c2e28347c7898c94bf144c7e88df71f05)) (q (ReplayFast.packedGroup 6 0xcd22b5c2df0ad601d4261868307761d444bf82b510f21a546ba8a93152e1e2630d89168ad7066c76445158ada1d4216fc51500ea241416f45158a2a1a2408985210d35156612984c311ad148628789568a2b044c1bf82530af20984138801f098e0c342038b0d145e14544db438d84c209c400f42df922201d442785210fae26141e586891f821fa203ac06705be2a8403a835b135a28941958c130aaa2a3203ac2df00ce2a845128ab70ca62acc03a8357a0662a3203ac57903360e7c1dd8fc7002a007441684cb0d2a21e42b5838512fe2c04233868500e90b7e1ab88df05be417c49d435786ae0e342ac45f59826228a1c6c35717220b7c1c683491d723b242a2817f0976165c32f8789146e1a442fb88c912050e3616f8eb917220b7c1ab838d02fe1514764438d97220b7c1ab859707760ad41cf87511d9207ac25d855503962a540318a1712050d5e16f89110657066c33e836311560e142b68f9d012a2b14081c1031fb50b7e16f8aab0b2e237c1ad8b91143e17d45438a9d0ca60cac4d243558c0a1242195c78d0d220f2c6098f8f0cbe2b7c1f283e70aba18841aa83570656301c1c68af70276050c26e491183361d4443c882c8f0b13342d3881685bf3d1c16f8559a0ea235216fcb911e8e0b7c4db899b0b2e2444308861b0a8a26cc0bf86951d310b7e1ad82df145e14561e58e5885bf3d1c0d68f5b1a4e3a540bf82b50d223e0c1e5873b0d7614542a280610ab2155c12987851f1e0b7c16d8b0d1a3618847b84f838a8a28627b8c0a7005e3e127adcf47077e145412986c68a2b0d6c1bf80e1020a1a4428a83e70d76082c7a6c5550ff114563ee851514313d1e1ad819b1a4e0eec3a883bf056a21e41c484490e763962796c6911f812e465358b911e3f414c4964b91941e2e448228a6097230d6c0cd8d27077e2e4278ac8cf0b2e12ec44c868d19213b9678688ee9d93413c4984eb9a10e252a75ad049130529162088a449d330d6c342897f077619e465585dc9d0f2e1431e82d3122d396651783e7041615ec4084d1584e20dfa59bc23505f62cda4c2c57b0f8d1f5e2bd87d68fd3261473c85210af61fa263dc92d04b22f2e4f089909723283c1f3820b0af61fd240fc81f09112dd615a86110bf92cee58684d906e12b9e28c8c308af300642bc4993925e41244c9407b80f6073a56cc8c5130f41244c34103833611840818a56958b08ac19f4a958d223b4c32f83bf1e8d2a462a886ba950b05fc0e44a6786c63f1a52ec44d208d29162708d1b01c2094c1bf4a3d8caa14ea51bc55515ce2442519c20b0a3e15f2488c5550d7a15142fe83bf1221284e20385b4932f185448b48c984b223224c6c1c9115202640f58ec892ff1a8459d8fc68207040c03d81cc92f317ac2098a56922f165c2fe4909889a3c3a480c25906d523fe2f18ad891ef066c5ba48f58a2223ce2078c3091a303ac5c9487184b2346a171c2e30a1921062058e5d1cb211cc68a433f8392072c01e811c80cf0cfc03385f586b6066c69383bb063220b443c83dc82530cb4094457b872e2b522a3c917182623fa1e1c27306f109a6049875080cf019c134835b0c1231ec0cb827d150a0e041da84151d1109a6033835b04fa09a435083c30a8e299c52e8a3312e229a430186530bea29940cb88408a8f0f0c438857b1556291428b854690e33dac543457b84d2019c1ad83c31d0e05fc7238f6b14910f0e134806706b609f4743819707863ad44388555146e29f4257851d0af521c61ad86a110e23e7c51d48718aaa1134257888d0af614744208a78878709a4033835b1d0e065c13e83c30c0621c428888d1152e39e44cb48d189760d6c13e84db080e2a141c0487180ce09a4438851106b609f474381970d422104033835b0ca62a4c73c899490e309a4033835b10e23a1a1e1c35b1d0e05fc1e18545152e3b9454a43c386b63a1c0bf86a1078621062d086810d2a19fc266884090e315540bf8ed49083108c744837884fb043c13e837e88f301040e643e38c2a3e3a1e1c3e3078611e425786531522234430a885487c71e242aa8545089a0f8c51a475187762b141cf463f865a18f223ec2d708f913060b88750867f019c134833f108218fc260894d129620b42a88b908c7f1304438833f04d2019c420882d0aa218fc4798a05146212cc288857a91e7066c43c855111ea23cc259857f03fa2f3c04a8f9c91e7260c1e588f291eb304c4dc48f394b2185435e463f94fa233451d8a0f14fe0cb425986150c7d21c6260833f04d2019c420819b11be287c556832d10e22692420c19b0c0620b42fa867d070a3d8c3c5c4a308cd17d61dd839f06322422260c067067e3dac7cf826903362f2c260860313e60fe41c2459f856a17f22cece79120111e63298a128787194c51e42558c06313a0c4c60306f504a610583ea80cf0cfc03382690f7e04a4490892d0a8e24c2094c067067e09a43df812911ee151c479412980ce09a43df8e7911e9019e19f806681e3102c6c9406784d221040c489050252266c54b87850f0e23545208511081612bc1a584db09c211fc2bd84790cb212f425f80f100ce126c2ac836b04aa0b5c1e185fd0c423dd2094c545200629644c187890d2215541a581290bea1ada0c4c269108206b41cd8979134a29243c6878b153a2a1c5558e990696102c3488e830cbe) (q (ReplayFast.packedGroup 6 0xdfc522c0fd003d28de1ae835f003d263620b898c942f237c28888cc8b7f0e842df4a078ad22d9a4f3c6bf12d219247738002931b044c4c649bb93920f444b9448f98a6123c28f8a6a931b2f041bf835d003d261e4fd861b13ed261671686b51c250c6e301831b1eee0b3a4bcce77003e03fc1ce47b98f72287a4b8c1cf039a085c0d54937926e276a4b2c6bd1dde2a4c2aa8aa6926f102c4e7492f93d215144f1492980fe1232491c1050581245658f8990922324445078511143d244628b8a06920b1a3c4d948db93760f444b248c587960f144b0487193b6278c4e7900313d1211e1e283a4903f034c06a867e8f77025c04d822a843b08747c447b9940a28648018a0e8ab312bc2ac457989a60e2a2b5c1f907b9156620585111cb90d5e496854512750b7e03a850f00ce0b7c35f8605210216442c4866904320d5c3a881c10a631234396845d1d450b7e78982de88fb148c3dc42df85be211c3dd884710e241242ac89b885bf14c42b582df1dca23b216fc47d136e2b0416f8a2e88fb0d6c03a85310ad615ec2ac8519102502d634a85dc80eb11f405a867d118a0e74088832300ea154e1fa842488fb231405a806708fa1afc4678b8c88fb15e405a88c508fa24544ab447d8af2154c23e45798aa602d43418067118a15e435f908111b619f41b0839d0646041c088840704fe0e646d5881f1dfe389447c890511da09644a54905889a24c483f88d491f3066c1c248db816a15e403386bf171a2314467c8c90b2115e62a988c5016a1a0c03388470af22e342618ecf0fd2044407f83230732233c1b08eb304fe38946d5881f089a3b22467c407108e1a84467904f161a207c12c908f089a3e1c78748cf929a24c44b88920919308640df87508af3211c34180670d4223242bc8b8d09863b3c0888323073221c4203908f161a18ac12c8f871c65232633e89790645231605a852500cd226604a809307b921e64748259128d21c64a685591125211e75c88ec9073246c12c88b6905b087c2c8481f918609644904713856200e4155459d8bc62afa2a9c0b50a632c4c033447d9a9216721e3c31307b902d642780b4830b0e3415f40b5816a061403386690d7e42041ad83c71e3e11f484485970a6212ec2a9904b1145154e61884111d6914c646a8871148106160c280b488fb24844a5889314ba24c20c2c34900ce1fa40c2855300ce1fa4389418594fa264453f8a610b2e061430a8f0f0a6224e21e3c35b06c619f4033819b11560e142b285631f3a119c04a8017179e40bc72640b580ce0f1c3f4847d103e2a5c25d80b4903f0f1c23e80670fd223cc46a8a411a360964522893088fb0f1c03388cd147629f43f48a61089a165c206860108fa2c323f4c5611059144e477825912990f1e28a856b0aa614542b587e900ce181435f86a116da144c25d83c68fd31454389856a8f7722dc47786151f1e228a389c8f320ee266c54c8691159915ae53e88cd00ce1a842ac8a7f0d7e18145b68c7a8ab317b430a8e868aa723cc54b451391aa416c49843c9832621e21e3c60509b6101c40f43578c0a019c35f819b206a0e7c1dd8ec70ac6159458042df87960e52081c55116cd02d653e8ba114b101d633e897880cf040c05a806700ea2a8416f890512662674195c4c320dd0b7e08180b500ce01d4550851714c5040e05a806713ce01d67cf80b500ce289403a89ad0d220f2c1e48fc1151901d605a8067144a01d43f48356816b02d416f835b020620e449b4103816a0b7c33e810306560f1c287839d0646041c203851320fe148c3d7451382060b7c33e83c70a1e0e74083832b016a0d6c3dd43c7909e0cae05a82df06b624ec33e810311be0d241e341038656285c03a80b50206144c78a88c482070cac50b80b50a260b7c33e819b070a285c03a80b502062612289c911130d0cae03a8597016a0b7c1ad834911f2248c346832b1f9e24ba195c2df06b60caa05ac2df0cfa02d428985530a1e0e74083851d0a3e20422a9c2df016a154c2ac834906d6096438945598aa602d4476851305be19f42fa4553816a0b7c1ad8f611295144e05a82df06b601d450b8513207624a205acf9f01690f261ad855906550f1e2cb907c816b01d476782df069219f42ac856b108e096445b88a30ec61d8446a87b704160db40708ed107d6255c18683c9078e143c203857d0b022f6c2a980b50c763c02423c597108d15ae16f80750ab23b3c1ad856b12611566767836306c219f46ba819b070a15b44c68f9d0222025400f822b08c202140e542df919e156416f88991192236a44cc8cf098628dc2ac82df152a22641a585ef17b63ff41b64a95919e130c2fa8558946f156416f88df1192233a519c6950cfe264e2d38cec919f156416f88cf1071244612c8b3a919f0b7c2ac80751222285c34485971466233c25d865f1f9a401a467c3671326233a519c2df15b2156250bc84f00e9284e0cd839e930b231428d87ae8ab33c4c2ac49058a1e1cda46bc4130619156616f893b05be01d455581130ab20dfa44fc17f1dc11f5e07087d68e2739e444f444b88961c4a16fc2df0a3a213c16f45158336145441648c9898617d23f4cd75033614522fac2590fd115ae2aa891b14661f0216fc075098615ac16f855511921fa412c85f5116d232683c891a8fd30dc41b580e10cb6284c18647d7880e) (ReplayFast.packedGroup 6 0x366301831b01b21afc328834511e2191c340841d1116085c0e0862703ca064210bc6030d7e19441a285290d7e16242c882191d3d079635f8651068a23c432381c1094a07920e0c771140e027a06cc31b083a180c44580d908321ffa06cc31b0c06036463381999452122206cc1c106361074301888b01b216842dc81918732064404a833d1ff506461cc82931c5e0d1415540d98382036418d86031116107420a801f0af21a0460381990af21a7c34a856d103e22a206cc603076a094c0e080670dde019c301888b059a06441da831b083a070420a801f0a5a06b43408217099e1a5414a80d90732126214ac4cf1d66143417183db012607b40018039103e32341cc8d731bc2353c2df8e14842f019c301888b03220c6c20e81c1082a007c29681ad0d02133c14a80cf01b2085c1eb80030a1619fa14ac603076a030c301888b059a0e641eb8d731bc2353c70a86dd0e0a3d645f983871b920a545c841918c060ed412981c100ce0644377c7bf091e3e9c4e8419180ce180c445831b083a070420a8191003d126661c867e8323037406b81910a5a0b8c34a839907ae38546038c011675070618d86030382106463741c186361074301888b03820e0433c867b0b4612640e0831b0c063acc24441c186361074301888b082a070433c867b0dde126600f80f703321262377c1c10b720c6c20a8603114e1bbc07b866d0cf619e4287813105c6064406f46ef8c060c6c0e085b9082a229c07b867b0cf2126418d81c1082a1684033817f0dde0c945c846ef909e07dc56c83e486af0cf4314864a83830c6c20e86031116105400f80f70382134c0cc8385042f27d40e641c186361074301888b082a0ed40338eb3003e1bbc24683570262133c07b84070382085c06f867105c6143c129884f137630c463d4357826203dc12981c906ae05e2377c253054a12343778131099e03dc0e0821702e2037c33882e28ddf04c407b81c902ee0d5e0bf850f109e26ec4978c7b1f4e0d5a20ec603083a31721fcc19b16c90c6e301888b0d020fe413783411f920dec1da82f70ce619ec33685a3008225a4377815b0636192a438c0b70109152e2d18417070107964f3896905460792271c37b076a168c21143f98c06152c1fc8c67082e325444589791cb2152c43886271aea18a463383f909d2138c3018417192a222c2d086811c9a3f64001801f01b6205a438c8710c95152e4388603122a180c44586810c060fe443886510d46325473b89f306f60e04186867b0cda03fc2a549f387f2325420b897910e20fe464a84e91d9e27cc0e78e49012a3ae264ac60312e3107c62e48718c0621c462782a3054204ac14a85a10d021ab432280b490e33ad415182a10256180c34089691d6a098c13a83f90c0621c43ffc3810cf21ffa438ceb505420a8c13182751cb20cf41a283f9082e3254438850f12f121c677e808510e21eec4b84eb9810a39340e781e704553ad619e834507f2180c1bd83b5083e16941498c951c5f0e6402c82ae992b3b3c1fc49f39c5a021248ac6bf0ca121c60e38c9d19290fe630183f918ba0dec1c085a30ce6094c72c908318ce1a044b489151c5e21c21fcc3f90d7e180c4f986509d33175c33f49f387f2180c3408e990b720a8c4f981e512d132560e38c1902fe213c64a47c3878a1f0a74cc3f91d0f180c34083b50ce625a24b8c09f201e07321fcc3f912e209d433a49718d02180c62783b50ce619ec33685a50dde00ec1568293063e192a1fccebb0c060fe472c8681068a0cf44b8825304ea16e413182a3054224544f983650256423c4388383070a1c9c0f9809e92e339641a28f81067a3aec30183f90d02313c1da86730cf619b42d185a50dde0a4c01d8045055e25c45148c07070525c64b8839890e3213c4384e598c061a04729cfed00cd056e52b815a922b1efc4f086978d2e24524c6c41f1319056e73b815b003d27e604a89f88357079c0d54e498f76421271ac045023938be564801e9bc7007c0cb8a8e893304c406f402380463292017c02f09310cee17a82f706760b3a6d6c1eb0ea10ea615c83a8990f15843bd4c1d9b5a341c16b8de29833306464c8c1d190d377616983e49a930b4c35849378d2a3cc2438c7b9126e31ec6a483c510e1369630183b4974b37745d28da495b32b641e2892e9c5b2ff43254e298ade3114712c1f9073d36ae0cb80fd039922561e583c511291ad671a8e370d6a385a2bcc1990af135d67b18466926f276c49b8c3113c535066fa8cff05b236a2694cd991c9215dc72946c3805e1b0a68ec35b061532760f780d7026d32563ea88110f821edc15c8ff293a3147428b89d0991b32546948c8d0282347264acc9d192a051c6a04c9d827604f464e48719aea155443886bb0cae1a3c5a58abc9aeb230c46a90031199352649d8fa713d133b683d800298f724c47d389e28d2f147434b49058d763b4c4824c53864218c2603c4a708652e860c881c903d2037a4b1c69112c50f6e0fc856f013a0f6a0fbc1f7116d2e46600864a967738bc35a8e329593134c0cc8ac9163f1e2c1c24ac98716066400f4195832a0e2a0adc97901fe065c06f81c902b62b224ddc9db1f4e24b2462c8c513752b7e1fa8a3683ef25cc4e48ba9145d05d60fb817495b3283c1e289da930b26147144ac5876a19ec15f4a9d876a19ec2d18a958b4a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2e2418f8080130d6c1bf400799c6001c1458c84800f186466e800b19c6001c66384ff0882337a003c0091996075417e804d19c618ec0568007011a337c18887750da213b466b8cd5046a0a9467283f319990c4624b83a2811b1104671400780c2336c02e8cc900be334404682fd015a28a42e380070e5e335a06ec3110525036e06d80dd0d95002e0058cce85070e1c14146cb8ba6176c33f455f8ba23a621f9c009199612a41f985c708660fd436543f385fa02c40ea823104721c8478883f309ee338424b8bf70aee018466d8eb30a5e157a144c6bf0b2104b61c3812d05111b2e66c843719c514de59f82ce815b02c40568ccb001232121d1c4f719c10a2e2228cdc80170a7c66a400980121fac01d83a280133364671843719b9001e0f0804b070e001c7ba86cb1f7a002c1454007800e002429b4b9b80160a0a3f5c16d19a9186666982a719a913ce02f8c5e846b18dc2e4823500be01740048cd1199218641d88319207908d617e804d09e63c04117823505a23adc668448f891e145c291851d0fd5259635c868912c9270640887d516d21f3a1a8c60706820d4212ec25d1735242e4858a2492db25b44b583d1138125b61e583c512b1256e4b683cb078a256a44bc4fd09ea19fa44ac895112d18b631682b29ff7362464c81451a7d3fe6507885701de246a7efc8a31726224a696c25d174a34b466a4fd997b2015c599411f808a047a7ebc0411e253f460cf8d268f8b0eec0f882848437086c2c547c38f861f127e7c20b1e350df61c6837c96ff166c5bf4fcd8986205a7e5c60304e62b127e4c3c116953f16226873a9f6f09cc12a46f181ce1bc27d6c2b9122d34b616b82d51a593e8e6c081411a953e7609e8d329f2b13a42134f89945212327c3c01d00360d927c2c26b12453dde17a8f3505ed3c7e00d84d118bb0e1462e838293af0b9418989d70775101677082c508093b8600f81a1151d3b2605d808286a309ac17840e386a2038c1b647ff8d4e14a42c847c7900612cc3f340a3a032028a3cec0bd00711e6621c8f768a371a9c3558650815f02bc0568c1a88fb41cc2ee405788fa3c7c02b84d90a3603ac775868110122f6c408451b8a2e3b8223ec0571e3e11f43418eeb0fe911f623e805701c204fc0a5879900a2146a3ccc685039a0e6464e8b6a8a371a141cc8ae488fb015c341847d0a361e640778cfa8f33146c34287ff0f31146e342851b01d603a4415447d80ae1a0c3428ec90f3a1f1c23e479d9d921a0c291879c8f8f015c76486831e3e039c5cb87c69eef316c0238f1280af3ddc02b8f131e3e316c21a8c6c9eef3ddc78f844318d93e0e3408685128603bc43e4f779e3e2be27b8c6a7043615a42c64f5b90ea03bc5354f478d0a1a0c3df8681142e0964798ca730a222a82478c517202d023e35386ab0c8e23c40474f1f8882111c21d86810d0631645778f1580761702789c6810d06170277fc69107a21aea773c6810d0629cc2f68a7e9dcb20242f688129dc31a1428c87c09db31f0412c88089d931a0c342892d0fea039c4334ec190ce03ac4154ebb8aa2304a75cc2531f4d3ad6760839e83cb07943234e9f8d220f4435c4e959b9a354c1c38e169caf0bc476c8e949c930f0473983e5056a4072497c325125d38be40f801e99e70e14679838288d711342358e569c4b0b141dd466b802a19aa6f0c2591f4d35d6137860b076935ce20c832283cb12ac0f24d5183e638921a7c34f06d914ce1f082ff0a65343600e8015080921c601a8870995b33b41fb800297072e3429289c3808a0c8a2dfc3d106a60e922ccc6150bf9102630585be84bb270c6568d0c801f0b6400780050e3a3e5c1ec80a704ba166420485b0960f18241bd49c3836a3432144c309051125b64e183d112d92c0e5838b83036a2c0a583c1b3035e2c1a686cceb035e339a656c1b31ac51cd6190862e87e30fc439a4c21984205340a08d4e993f0c741564c7f903e045a63dc52f03491ba606786e898df01a43db4c69834630560098c1498bb07cc0d14c15803610925f9c01d00360d942de4a5f8a561642460c60b0701214e43787a10416214a2b9c57314bd22a645481e9039122fe01b811c917b02f411548bb87ee1e2a1c9c04b009a0e4a45cc6a905e11ace30382f0824f0e4c093804b0d651eae08682c0863f0c7c3164275918617bc2f485f1117a22fc4608c670c060954445827517e6145c291851d11721eac45d841716b72d6c5c64bf3909e230a1fdc39707f52cee51b801f01f20c2a1fdc60304e6222c74683b506fa0fec02280f9003d049e1c7839303c2049a56cc67d0ce2143254ac2b50d61281e01d8058925f165c49785b293eb011c7f749f383ce068a1eac3ef00660f52281c5070a062cfa4f3c1e318f927466e483871c2926ee0cd8fd689bb354460a8cac819b033406284dc92ab04f409d8c9e927f0d4c1e0838e925f245c12982b505e1245623486050e59229e09d8c7e8e3f01fc38f48218c122552053c0a718d10aee30582ba8fff03a46864705927e0faa377c34104d60aca36ec0451d7604622dfc26f189d16e6022842289330d7c18543e98a52162a1edc2c3050d0c6e295839c852b0cb41f44217897603a426e41e5862a2c8a0e0c8210c8d064604c809b0c5d036630180d904e60ed433d85a304fa2a5206cc6030636036403f826f1f25) (ReplayFast.packedGroup 6 0x5fc0f044658a5e11926a7c67d06193506305874c9a5b09ac3b44d09878237747394cfd81d63f8a372c07f0dc927464e88d4e99e30d6c5094ced82260c3433e830a99d3180c7464479808a11e2673c4c51cf5336e2f68aac99931c7472a4c1d9caa390c2fb8dec974b1a0c40f84e71735086e294821a95471aac35386468c6b18d431d8e0a8d6b0c5c17845e58bda27f22edcf55156e17b456044cf9e1233b206dca8d0aaa2a82006c29f001a133c1fa803b053210c427f80db0f2e01640498f20899f00ec1fa82990866027404b805902a20a4c1888cd6801b00ec1fa8299053a00342678e71180e10cc51485cd1722027404d82930032092466b8ed70a4e3b3c674839f0622058466685db083201ac35a45db8cd61ca415d85db1546236446f85e511b92a8e60e8d091e861c742f48aa28bb715cc6be889519b62e941698cf0899f003401d82990862036e1fa86c50bb63c4c26185270f2e03ec06d8cc8801b0a7401d8f1307ea0a6402c8051012a024c04b80bd1d5a10cc2e9828f003e133c06d86cb1c5e1e5c56f84f700191e5e4ab86c481b73c24656400d87ea10cc362801f099e3c4c006869f01b60e2a362c42708460f7e3048c4e801b0fd400f84cf1d5a1434274800d02fe037c52b8ffd05de1b141ef81c706122d546a087968d8b0bbc0e384951a5a2252006c3f5003e10cc7898cfd077e32b406d86c519ce35ac6b1800d1acd33f61fa801f0866174c7568f131ada109467e8c4e9adb11b400f85d3091a33f635280db1e6e0f5c6b741b19afe33f40d88d6c99f3017c02d806119f1348e73b830c8fa7104423f44d389a6134400f41ed8b2207b42c447339a46047c19b41258a461f4a048c38701220bfc09287329f3b3e74652503ba0d2213a81bc1a109a6037a74dce9b016940d651a840f149540ce2f08830a05f301c74d4e2f806e38ba0cec19d0ada1dea812c4cb0a1940760358e309c0f39a431b8e06a0330f5c2efca570ea102ae47488ef0bbe2392029c0250156051c029482d8d5220b27eac6bf1eff194424680bb1db93d7e33e84c709920e343b44edd891a410c2444d219dba1fe2053c0a71ebe3dfa5a9cb3f05dd08ee054823a8307060c7ea442b868210aa362c3991a41125624a86c4905f097c5a94495878a0f44417423b88e6125411d501790fa17b4444500f8172088a760d00f1d8203a4073892ca01f1fd43d280ef0f81402e33d80b4989702ac625445b9ba6116c6f641e187821872096c1e10259350e20584af0a2213842c081b508fd34ae69589551a853b4e2658ed292bf069c5c9895e9fe3080c78d4ed3a0160e0a699ced31faa15447f84a2394463f3c4f743099a66360409d8d4a860b0c241828dba9df32ab477c8888a017132c3bd872309dd401e0d78f1aa00b09bc0c45003990e15844f9858e89f713ec391877aa0030f147e94ffd8ce219a433b867d0a6d3fee2f7887a9f9b19ec33886770cfa2cfc18b80870bb9042e07d810b003d0a0e18482829e3f1a0c7e64ac988c23c7a2d5c01915910b7e2d582de80eb16ac03a4f8582d213c27b8c3971f093c162948f70990b07146424b8389862e0a76dc1ef1e0938a62518e28920b3b6c482433b8c0e0cea564c01315913efe1fa83ff061918b631682b09f7b02e43864ed789863b3c1c181a49737010c76b41259eb23ef45cd81249f47150c751494b821a0c422a3c54712953e867ed88309f2b0f5c70b4f93984e019a77ec6090832152c61486790b4a0c342f58efc8a8f151c7df4b9d8d022e722a3c54712951d6e295875a929318343a645478a8e25247754a8581c22a12410c5a1104119062f6864088a7114c3714f61843e163a613c60d17c524a63408c268a8f252c49485471f3524a62878f6084c7098c4944f818d0625a22a3c5510a8d37f674c8e71050906de07781b69bcb01042464d099bca342416a8dfc8e3b1c7455f861b15811c7630a861715790ef67d18ca4801f08c402682d9005a016c38e800f1f2e0f641de818701c6096a0cac56d032907960f286509eeb01147ca4f11898a2e3429285610e060fdc27781810b150306060822a9d6f35e46a2814119413a6618e82929bef07c41ee4d7384063b72672c4c312ae0c8c671c0450aa520a641485b299c3103c2704cdf895618ba322c40f081a28e2321c6450c861ab20f9c4a32009068e0d181a903e60e0a66ec0451f5e109a66dc06305aa2e9266cc01500320462419c0951065335e00c801d1bee2bb42134cd5821e03f44c94cd3808a1b3a668c1cb007a072201fc043007e0732667c0d51f4133362b3858a99970e5c629c10d06fb0e7433e84c709920df2032c06518a60a12664c24b003d331e06881a4990b02e462fc03d010530863428a3719da19fa035c06b0b3a17bc2f48ab08b3b01ac55c85ab00d616725fbc01d0599248e1cb8922925315241bc47eb8c0a25a2368c10f0da11f46303826d1f251f0e08780088eeb28dc1bf472186f219ec1bf471f88360c32384c2b507491b9630682f68da309dc00446198c0e1942279c01b002e045a276cd4d1a6a04f46544455889a14f2181c30309e50fce6108ffa8747130c6b943118a4e255a145c40708921c7a11ac277022a0dfa0c5c6a10e9902b63068928811b1f0c1e583d10fa100360da8532800b125c05484730a6a062c3848707001a1b9422a800500d9)) (q (ReplayFast.packedGroup 6 0x423411a85f1109e10ec29184410a3a1dac40047fb84e626345cd47e184e6248a3e4c41706ba41523b5c8dd148e3b3c57888728cbb08d42f885ef21290bb611a85ef199e17c47dd89aa846b197482f865d081208d2136c2ed0c9508d632e826d04d61974136812317821dac350835b046a1ec63418d028ed71974136860706820d4452782f7062e0144156426d8ed6197409187b11e5619741368123085e130c350868314ae17523d8c3410c0e0bc417b82c50f62149c3e48ce48f630e6402882b28ed717bc32e83410c0e048c3b582530f6214744998fa713c91ec6091876b04be1ec4293842f0216255a3e4c52720d11dae178831705560ab41cc817302ce255a32ec65d0246213c2878c67083e180c2a585a104aa1a542618431177e28741eb8003174a0e7232ec1230ed6197428781e50f7b10bc82b465d8bde1974091876b1cf2297c7d587c88ed7197409187f300ce17bc3b587b19cf225ac4ce87c91f9e25623b5cecf02451976091865d0ed617bc665884f0a1e10ec291844103ca1ec43cf8af10fc11dae32e85ef0ed62e2441a476b9296048a32ec7fb0d7e17bc32e886510e2143c21d8523088207943de876b0f3d21c63fd8e790cb9219609187fb0cba1a342f786bf0a56079473c843b088221943b5888f15e22472432c87110a11dae1a5868d0bde1dac534847f11662edc0da836c8ed721c4501465d8d1219743b581e48cbb17bc427903b087619723fdc1230bde1fec41a851d065624ca41ac5ef1cf21fee7cf899c8fe7147429185ef1d9e1fea32ec89b106a2bc44bd41238cba102409147bf891e1a6a091c65d0f7e048c2f8892504e6263c34688cb10ca248c7d487f290cb17c41398c4f0c1228e42d083c3080e263c346886515e2110434d49258f7e048c2f8898f1256409c32e81230f7e17c44c788cb124a28fc62784070c1228e453488651cf2143c291882d0fe529a657884411cf124967dd8a6887bf09cc1ef47ed8236001a3dfc517024617c432e85a11b26101c205908b1cf22602091c65d04aa09cc427850f0cba095463380470246079433a41238a1e1a5c48887bf0696048a2bdc4071b2505d635f9024820b0e5c342857b020a19dc0ba465d8cba249442785ef0be21fb428b8a71149f1a141358f13072e0d447e682be9413102c527465d8cba2822438c3cb10e1298e1c6800893a7025414887128cbb249484b85f10bde0e5c32e843b0a3a143c28b898914e2274c53183d703ca0f442108e0e8cbb249484b83d70be217bc4b690951cf217bc4b5889b131226a44ac865d133a14a40f2842112f6102c71e465d8bde2d2c32e834920f215ec1038834a1332ea44f75097872e1a14350835b04263474130827101f2264c40b50959cf226aa504c5ef109e1fb629185170fd92496427850f0bde145c4c4892506962824091c3cb0245424e04b8346918f17a44635091882a422a847c81f02312bb63048aec928b17c42f48944973709cc5cd4f1d9e3a0c8c26384c912b9035606a8e349e3b0de433c832297370de439085a30b4a415218dc10b063519ce842854b0d020e0433c86730cda2e6a716c2c9061e3c72429c70d017638b23fec8530406081c3fe5089819e045c0219084a10f1e2c2f0508586f60ed4841c41f0a9130a600f8549082a30a2576c37b082a2bb2840c54b083226f41c085a5021541f629383a2a05f168c817505f8d7e0d0430c4fd58d423cda52fc6bf043e297a42ec6bf20be181442e8fd4953717bc54d4a8995122aba83cc581086e136a83acb5d05592c5e58b8c06a0e72cfc178419589960652634c9c718d233da679c4c519e541c616282f0a0d719e42d3839d20ab045482a5069a0d20e741918413021541a62638e770216106c19a50658b5219e42d3810b0739417e35f86050c8d415e5c190569387270c1ce41e58d7e18147cd81e5051128262f78a08a0b72e0c2929057884a1bb25cdcb9b0619365e0238d96a0ab040400f504f8cf21772667c5f1153d205e6678816899b1334519504984e213ac68e904781a20462822c07908493ae675c86e4a0870f44796417586be05d23b9c5510ee5409630286509d3714943764e238ac24092438c3e703fa24ba0bac21f039e08943f5887102ea2d9a699c607204524be548858c89df13bc2178a2887230f4469942818c2a24ba091c6910d7615441c783910d720a0409186111d351b260358e16804f009c3644d4f967e0b32665c52b1995341638281bc941b101c0708a0c9a07130c51942779cee0e72132c30d1a9e1324263827704ca007a0d8c32d0361340619c873e88eb025c04d822288e311d4681847308e23402681ce1b08ee340a23acd051c4611d470e41ab83560732820c1131a3940f61ad8d2c97e72fcc2124c03851e300a7aac2af05563d4605f8058915332744544aa983e22aa27a1ccd906fd3cde11280749e270d6c1cb8ad096c327845c9825301c21b945b08adc9e133f6c11b482984b220a2542ca851fa53a3e3428e7e9cc7183403f82f4925f24bc31e4e5b88223d426bbce631cb614d46bb49bb937623e273dc67d11f1390e1cb82129c5f03e40c248ab9d1e22ac16284d2835706ac0e74e0b83ce06fc1114ddd88260c8a522c10f148935fe00c82c503552b1613c860b158935f6302874c9a9f353c1bf4d6f82760e426b6c113061935ae35f8b9c9acf) (q (ReplayFast.packedGroup 6 0x1a142618b8d1706040451946cf8d0a334c68a86ce824b1a8409247bf8f7e263a405c84b110a20ec5d4881a84ef0984138837704ed201634f84cb14651fde3428adf14651fce33e87ef91ae1c7a1c6d055071a0b023f1c35b0d0a1b3c669827100111c7e1ae90550e3e28da3f0d04904251f6e0788eea8f970e5c51b87ca8fa3131c0c247cd8d8227b231ac6351c0d1c9614787248f972cec00c81848f7f29ec4658ba913b11ed61cb8e2f1a3905860b085908e4b0b1412846f19cee1ad61628c028d37335440b41c78086071a346ce7105e11a2e03c87d0833f067c34583890cfa3542345c19f070919be35a82ac8cbb17841c445e984fa09cc54e457b8342299a271c363206d1326090830a88571324138826108550eae7ed83aa89930afc160810f146d10ae5228a3706150eae1c1866f209d0cae1ad8213065637dc275432b86b6084c3a5828485db0d747a141238cfa0e0a078c123065601ac17685f10bd226c40788ac5072e0eaa078c123065617c42f489b105da01ac07887e1075503c62f8832b0bd2048c47389b100d60bb4440842b154a03c453b8ccb07572c3c40540f18be20cac2f4812305da01ac1d58a530a2e03c2215c5f10bd20eac52984af1a862bc453b840717350eae2f885e9136209cc583841920c629da195c12305da0fec1d5832b0c0609cc54e8da50cf609f2195c5ef024617a417683fb134e0eac195810508550fee303835104d60d0473882f7055a0aac1cb805087570eac17683fb0992180c2a5888b20aa2e321fdc3ab05da0cac1398603178242121d5c5e905da048c1d5860304e63a346d284070cf60fec27185170a461fba271c69b1b261a2a1d5c4e3075617a42f7812314da21dc4708a4b0816292c81584490e062a22271c1230756138c17682731b4a19ec1fd848f0bd239e44c5883712fa350c4cf44e38bd217bc53688771496350c54d43ab8756048c42e43ab87561a34302832b05da10744458c2906be0fec3df43ab8c0a0cac2f482ed02461a5c4c5857b1d190cae2f485ef02460eaa06fc1971bc607341dd81c901be01cc2c38bff17ad0c6e25c839c85db0bb409185ef0bd20c6c4a2893d01b217bc2f4893d0c060cac77184190f650cae2f4882511220cac48f806909c610ec220847e89c717a4745432b8bd217bc49e88fd0d1a138c3e6431b8bd217c41768123063626c4346832b0d36148c767880a8657048c2f485f1063626c42f78ab105da0cac6ba867920dd0cae09185e90be20c6c44089b10bde2ac417688e70656143c21d8f1d14d21064529432b8be217a418d81230f690c6e18d80d906360bb41958a5f0bd217bc09189a708572c3c402432b85da0c6c091832b0c06152c4b88efd0856143c4458978885725c42a585e91116007c07f85ab1a46101c73c899f135e25f43928994865717a42f781230fe6197218dc2ed06361bc435f842b0bd217bc091832b134d1bc609186f10f421ece30383411dc609bc42982f68f43181c20c8ee28de317a42f783ab934e3eec54d431b85da048c26486030756138c37889710a9617a421d85230882222c73b831b0f421f8c57887b28de3048c17684c9075639e430189710a9617a441b888b1cee0c6c3e585230de1138e35f8603083240942488f9103110eae26485e905da048c271868d07561f6c21d84410a3a21bc46c8af114851f6e17684c9024639e427143ab87560bb2271c6030a9617a441b899f135e227428e8c9511161bc400f87cb01f642044be84af00d22bc423d8407089a271c4ca44c98bd217bc09188e1134e21dc34689771536213c287843b03ca29a452542ed824617c42f482ed14ee145c3da42ed8992048c17684e30d7e17a42f787f70fb610ac53647f78bd217bc215893c8fb71afc21585170bd217bc7f0887685db132409182ed09c73dac30385e90bde29b41a0826f0dca0bdc03c84e285db132409182ed0eb735d41a085a3172113263ad81230bde17c42f484c90a1e145c21d851d14da231c4c58a7714ca1a0430181e51ca628d45348860899317a409184c91d151f364bb89348993048c26485f10bd21ed673c89b0899317a42f7875b0d42048c26486bf173a1972264c5e90eb6048c2648e791315132673c806709911d6e09185e90eb6145c49388c713aa262c53a8a0b06963f223adc5e902461d6c74585e90be2048c73c898b136239d46c98253080e06223adc5e90bde197673c89a689933f8441b42ed8bd217bc43b8a6d15362e0449e4235971a13cc82b412586b63c7c2d4906a8247048c2f785f1046a0bb4092884f0a4610244d58807171a332c0708b931281049617682350be217bc09181250992148c432887089930494176812310ca1972092c2ed046a17c42f781230d06213c28785230eb61fdc26481250fb61ed440787cd0e6e0ae434a84c3171a2e0c37683c107320f5c07f84171bbe30b459f801e8fef08d409185ef0be20bb4427850f0a461d6c3b58441087621cc78e8f11106a1fdc09281830f4520d678e84170b422e3407d810b1d5e257414786a9016a10c431783150b22058c155475b935627bc40386ed1d9e3fec78881831515132641a875b0a9613247574871900e332c438487391422604578883a90e326ac195894090cb168434a84c30a4a2e0c3768417177d20d6295882c8ed7168484642ed85da102417681230b42) (ReplayFast.packedGroup 6 0x1004010889685270f5c0aa87db044e1a1416082bf1782038408a84e509d219dc338835d146e06246a782950072014405f809501260d5409b84c9118a0a6414983310f6e2024408880d170e1e22198c7db1c260ff45018331110e2134435883d103a2dec42d4331871a2cac198438d939e29046b98a0486632cd46854299885e28da14ac2c109d2062414a904d05650a561eb87db044e0d5446284ff077a1f9c404842f09ee280c64984dc82ab05541ad82131a3a0cac130827304e2040482a8095013239dc04086410532377414a429989d20a6423082948533122c14ac60f0f9906a63508695126905561eb838d04a6098413982711cee1f9400d81550072014414c80970e3626340d48ddd052a402c3d841a982aa00e41c6826104e21f9438d829900a209cc12981a9061621dc80582958fb601ac7158e6f14e906a604b868506ea13f41eb898d0ded05561c6826104e21f9473b815503520fd419841a984e20f5c113837503520fcc14a41a980361a1409b809901361e6c77b898d099a18b20aac38d04c209c43f2801b1cee09cc11381550a0221dc60c80890352271c7f78c5c8a030e34139826104e2055428086950c9d14061c6837504e6098413881551cee1404327c227052a01ac52745018d0a25bc3d641558fca006c1eb8685026e29ec280809b1dee1b040aa8375131a193c3564295811a1f6c3db87a51026200c3ee820705290e3615f835d17820e341608115151200e41ae842f012a0a4c7aa4a89857e0d745e08a8907192a6e04a829295130b0415f835d022a1c8621787208f4f301c56c47a38d0a00e402880bf012a29323cfc95b0bc625b2116c22d19311e6e04c8093068d19060d28750896b32747da839e835302341eb822703521e9c5aa879b0f461e7c25a864094f70c2c73b8adf09fe0cc2390c7211ea929de30a8ab694eb2b045c28ab894df2b2400f4a6d8f4a34843ea4a6988e2216c51d8217148129965328aac94cf0ae430d85fc94cb29ac5248aa11cb62a9a3d7ca5b0f5e2ae42088a7e94bf2a4c5848a7889bb2a4c40684dd154d293e6578d8d0282354a3d7ca7f18622a623d6c12b0cfd1ea64778ac113fa2ea44dc47a78f4e1ea43d790430f5900e601c8059006e0b02526c53705dd24162a88904949710bc3154a458b8210f2327c64f0916183a4d5cf9d1a95238e4718a45135528265048a70948f29bc2058a4c89bb155426e4a45a1322ad2521cb4b147323942f688ee946b17944f8498d8d3e1a940018cad131928765a78ab2943721f454689f1142f060c4d6498f931e26da4e5c9cb136d282e342852d112e100459d44998302126409b4a0389ee3e824f7cc350a5a1fbc1bf40c7818e00124f5ccbd1c7e36746ea86f3189527961fa8eac93bf34ac0a381411a3d10f621e8955088e10ec2208cb89003200464b452399f61464291886693b310844aa49d5926e133400f443d92aa275421e84351981275665e84431cbd269e46685190f6d267e00d84268de736743798cbc8f3b1e744d3472181ba0aca1bcc3790e4216942d18a4492ab267c4aa84370872330a4aaccbf087e399a499c955192d20066af84391ab91f7e41e89a5126626e225ac4b5100212c43ef49cb910e27ec0c18a9692d711c452c47e5946e25aa25ac4af096a1f924d8cdc9028a35124d7ce2b1c4211dc68345599cde296c53f85591559269e75582c0933f398472e8445197526760228426932b0ba41dd422d845a361a4c7c88713f62d7c54b498d892211a24c0c01b002e04624bec6d9058125ee304841513bd25de38e862b1cd925c64668bdf11c923862f385ed134e23845d489ea927b24f44b88445086e329a4b8ccaf0872388238fc03900b2045416041858e3e061231ac6351cda382431c8e66926b1a141ad8d1d126a25be33d85a70b5225ae82a830a91cf3dbc4734959857223324a2c4af14b508b621c8d8280870afc18580430459227638e889c928301147ba801b023124f67158ca9087e387249ac4e50cfd09e6605827910df21bc1604933896a3ac2495c40f09b619642d849278d7e0a2449381ed201d249e2988f9a86871b94731830f0a6d0cee8009007034d020e1a180830675132638c84c8924b3c4474d46ed8a4e1bb20becfbd02f9248e1398e429197378c465801e8f6710243d9491f883e15246d24107820e042c1b082c507761f14663491d803a0d04417860720e1241e2628b1f19ed23f62038c5091bb0ad42df48d98b423c7a46bcea30bc1232e0cb8aa92031231e4e28fef01590d0e303809506863ff417848b3881209bc3058f4505e1228655a8c61155d22763158e328f7b14943de427d8c0609f454e489b8d0a25a2448cf5f1ad921464288f1717c2286a38fc67d0e3d1ed61ad87b4911f168481748858cd23f3206ac4e701a9086e2b4821a8b57006c2d548818b46424243bc4c711ad11ae297846a83bf005466b400583be00123ccc4450f310f5603083d490e321c450b485190a21e7c105886c90e71afc4b748718a2e40b2437c0450db121963038f8090c30a4419c82a890bb183403b8906902f04543d846b581fa335435088170d6a28ca429c7c51f7120ee17b883b05e9212e73186e510770ce416747ef8cfa0dcc3f74429808a10a241bc771039120d604d8c688b7b19fc2de84e70b7120961388b2c9037103c20689ca901f)))) (q (q (ReplayFast.packedGroup 6 0x10c412859d074e09cc4bd87ca874f010c2ce87db01f223141d3852b0fb623142d882530b72272c56485290ac23b4a2dccb850d8e17b43df45b185820afc0708349077a103c26f86590b62176c52185e48b3b010c07c852b07ae2094044859d04e60b0415f835d0fb60b3446285b90c561c746898def1b6a0b5c77788e88b7328fc1fa85b88b3b1674364c96d0fb60e9a34ec7db0e3a231477784128c6b231428b85008b3b010c412808901f214ac3ed88c507ae10843168d0b0b3a094c2dbc5b7161a176a2cecc470d0a0b0415f8daf01c219f41a486711a9e0ef46f384df05ae196451c85b08a5714ac629450191b60f141e5895289bb16dc5cb862c81bb0acc06e82ae893325b44ad879f0a01104e3ed871d14563e3c4d943a793e226b455b835309b903e607c827104e60984129841300861f6c46283a7093215ce5648b3a8933263c50d86c714d62644530904313b50e9e20980f904a609cc3ed88c5074e09c4130849900850e9e1d38a1d156d0e9e316810991fe2c3455e40f9874e0afc1ae867b0692010c160810901f2038420983d70b3a36943ed88c5059a0ef42b98a6f131e137467088710d2e14445d489e88ae71084044840b1b5e342c71e85731bcd102e205840f14a118b6206840f147516761d382bf06ba0d2402182c1021203e420983d70fb6231431687a9059a16744bd8b3a8c5b23141eb87a9059a0ef42ce8a6f131e3c3450d459d811239bc6d88e451a1e37ac2b9c2d710e1118e5d48ab6874f143c15f835d0cf60d2402182c1021203e4070841308c636943ed88c5074e29bc4c783bd19c213764f88b4b11c90ef61de88cc874f0b0415f867d0fb623141a480e109ba0e9c0bf84f71e110e9e1d389e9109a3bcc4e444dd857e0d7402182c108261f6c462850f021203844c7849912ca186c52f446380860b0415f835d021203e41eb87db118a118c3d484dd12f6007a26ece6f1c25118e0218413058203e408482bf06ba1f6c462834907ae118c53787a91396286c2f6897117be0ef2231c2c102ca0afc1ae810909ee118c24cc42f1675118e2ce8d2914c9104e4a5804287e721dc62e84631d390c2e31b82da85332a2c53888b510f50a262c38b6c840b204c799880c835320443ea881315c61eda0c2c2050406287a0aacded1c020b5468840559006081c3ee404382aa010c01c879d0126015444c81a9030a25f4139828907e60c2a0d4c0430072024c02a81a912fa09cc04b889900a226340aa83f30d0a0c2c3f5842105310fce1ad8d1d208e1d42185c299084e1f6c21788c50d910a663278e131c2e10dc707411987e63b92021c04306b63474109827102aa0a640c2811901a21d441cf8d5103d6162a14cc04306b63474109827115a206a408c80d109d509e615889d31bf9010e0aa818504f2010c568826b17560d7c4c0829915b215a42538c0710c21cfc159429989320a62021c043058209c413981850b820c2a021c279030a26042098273057e21bc0c48a3f00861e9a209c1851302267418543bd94fa2d2c4ed437d9c7a32cc21f8e4e861710f413cc18502aa143c1858ad104d62eac33e86770db221bc0708017007a09e40fe84750b06161c37f8e8f071611b43ed8a6914d909e613c86ef0a1e0f5c27f837d077a1374209880889bb13742f78ee489bb104c49587f4861706140aa84dd0ae60b04185827304e2217c2c1867d06be27cc1c586850b0e19dc356847515be18b224cc1e9093118b631686348c9f1f6c46246358a1e417430787db122a29a43fa880911e61fe22b9c4dd08ea06142b982730db221bc00b8a3f086515ce0aa84dd0dfe06146438f4f0ae62504316ceb3091515ce0aa84dd0dfe061464384751e9e143c21087db08d229a44b587f50f6e20243f38a5d0ff114062ca85b11926103c40d8975078227fa272c8c50e3a386226ec3d709fe1f6c46283bd0719104e34e83f38be217bc403437d92da3f74462418583520df40d48101022a0fcc19181850aa61f243aa43f38cfa1f4214cc6e70b1506162098184835314940aac15504d60a6456886770cfa0d6c33887a303510a660aa8bab15a20d7482a81150cee09ac33e835b0ce21e8c568835d04d61c820aac15505320d6c3f0429982aa0a641f944c98fb61c6c24786350f510fce3ed848f07ae231470a438d93821eda14cc1550a590a564958b850fe10a4e2d985ed0c8a16d20d4c86f1279010e0218f2106ea1e6c15941558fb6089c0aa829306b6084c68e84eb0656038425a817f012a1c7c0d483f30f4a200c77987dc83530d6c1958213012a1c7c19e8261035237f4158429385260df414983d70fb6089c0808115052a3f0c0408ef7012a04dc16583f3011a1edc3d287d510061f7440882b9040e35ea14ac115020203840aa829307ae1f6c1138685053209841ba8e77071a0a541f980390546025c325898d0baa2ff214cc11505260afc14c8a370072024c08081370ce219f417183fd19e50e363ed83318faa1f3c1a98330852b0f5c1138c9d0dce33dc462857313d20a544014299820203841eb87db044e0afc1a48331118a0fcc64e86e719ee15cc4f48295950e287c6b9887485270554149826104e21f9414a830b06920cc414c822709fe3062198c7db011a1edc3ea8b4b10210a56149826104e20a543f2429980720a8c325842f17f90a561ba868507fa) (ReplayFast.packedGroup 6 0x1b04215837306be130c2878a1b18a2010c08c8cdb0bda1f7c7968a9888bb17b477c442b87ae1f6c46281d71e3e164c2d485a720aa0dfc129826b0c1e1b244f685b3030617b4405421383f600e41cb8277098604941eb86c10fb623140eb874d1d1e10ac3f78c6b06fe101c2408253042613dc1c1427783f609dc21e866b07ea41544ab4277824a00e40fd827708b90b8e7228cb3088a393a092c1fb024a40f4033412586b61a840fd8039072e04942878f1f0b52169c3ed90550012094c1718c51080e16da171cab910a23c2c5504125824a07ea14ad05514c507ee01c86c1072e1a14247852d13b207ec14a83d71cfe1f6c17188c50f5217b40d1429580720e5c247852d13b21b04342835b1f2612541bb826b04a6089c296848f0fb613ac64e8c8d02320a54404449580721b041cb848f0a5a27643428f9300120b044aa445d8fde0dfc215c4c307ae1a141b98101022a1f6c46281d7146510062ac83a71cb9010e20387db008631741ffca1b17b6272a1dec88917da28c2195cb8b1bd90b064c0899c84f3364421f8c9a83db00ec3ae805882cb07b4111859081d318ac3ed83d701d105560aa845a811b1254280808d02c9060e2f785e50bda26e40c18a9884271f6c4e58b0d0d91068e296848f1c9d04163ed862b01d323141dc40dd9fb6068a046c0e90119010e7d288bb106a3a7201cc68500860ef420080dd10e60cac1ad8213067a02541308105007209e206ec043077a1a1420087db118a0f5c08286bf01ba18143f58a270006075c215845d00a21cb206ec3bd01ba09cc02187db118a2c4c1eb8421074e383a06ec043077a100408282bf06ba0b0408783ff01b9081610287cf07961f72231ce311b1a050c6a94401880213741ad82131a3a010c56a84b5077a2324139825315a241043ed832b012a00e40358a4f08c51376200862b0fb6135e1eb84e4897f379c6d782d71a15037606e8f55153600e224cc09d0e6a4162231c81310122c6c3fa442d886e37aa200c04307ff10bc21543bd877a0d6c0218ad100cd0fb63228a0887b302745a343bd808610ac1de83d915a20d4444283fa87b3010c1de80d907b21f6c46283d707da101c21782e307fe261c5e3840087ff39542f1840113ed0fb600e82cd0fb60f5c6768ce9118a0b8c1f6842f130e0ffc20784010bc638fa200c8e9157a2ea44d943ff94fa186c53c43ed9c8237bc207842c877b0f641eb83bd0fb610bc44083ed080e0ee44ad846312d90fb61ec83bd0086126421783d7110200741f683ff11c6100470c43ff99da00741f68bf707ae12fc1ff840f1c7e379c2f185ed11ce2aea25fc3d71c3112660218ced077a2204217896d0a02256c20784638f3e2f0a216ca7d12b2276a200c615144222844d443ff9e7637e21f6c26b10950ef6217840107ea0f0c0218ced07ae0ef400183ff003a0f6424c842d15a209ac7b883ec885b0f5c166842d08c6238c2f388e1155d118e2f685e314a6191455284af1c7510b671f8e55183a291c2078df8881734e464484391a6d0fb633887a301b90f6602183bd07b210ac1fa8a4b0c0a12221ecc0430856010c1de83f519da292c00e808706a21f6c462801d010e0fd400b84a907ae03641d38e391bce10bc5fe8631010a0c5471d8d0b1bfe11cc16a88c2877b0ff421542e393e226b4158c46311c903e627084d709b5020e40887b70faa3eb4404404381060d6c350868500861ed437b83ff01f2006c789832b013219042838382846723c479840f981f2020c02187b500363c4c1ad84610656026432040f98086020c07c835b0f6a0ff400d8703043619020bdc6bf125d03e6021808312463b2c07c8f13104a022468e80e104261ed400e835b0d421a1484b8dfd14521bdc34384fd0a1610b40bd82a30c96184411942a98d2e0f2c488423384660aa4210884109c2102c76f9034846708cc154c6971f1a2442119c6b9077e27444ba89891926262a0bdc2b102f60d1457d8eb481f3020c02187b5003a0d6c1198ecb104a084c12989230d4201ac505901d0d2e13745cb8f30810703e4568867b1aea020a0b0ccb71c8210e4725408381f22b4433b83d70d0a020c0b087eb0fb62314119825b8e3a18ac0358e548467010c412842f0f9505a630a8a7e82c303e413581610682181c7fa4161810603e45d580e1008609ac3d583d7084205943ed83a702c201ac38e862b1cc90586568835d0ce219dc33e8bab04d6209409c868506ce171c0b082331b5d05867fa8161055229320b0c6a910c205a40b0423385a20ce476482cf1a16379c016823304b61c541ec8f410dae315c3708dd1053a32c2154c7290565020e07c8bab008609ac568835d0ce219f441280830ae60ef41a08351062e0b3c154809902d2054417143bd81f22b4433b80830d823a3a1dcc06b199105964b685010c6a3382041c04301f209ac3d58ad106ba2eac1eb88250fb6020c462842102ca0e9e316840b14e5059671d85591cde059477c8d9081f30e9c7e583a701f20f5c02188250d0a0ee43f586050f961a7c00187db08ba1cb44628fc303ad0ee602180f90a561b2421087db118a010c412808901f214ac1eb862d1c7e342c3e5801d07da0b346f383b904a62c344768a5900d2221a1dcc7db00b623141eb8367057e36bc1a485ad005a0b5c11983bd0ec2228c12d86910e2a197c25f83b8874f)) (q (ReplayFast.packedGroup 6 0x64438d8719044604dc5aa8119202e34ec6ac813b1b3101ee01c8397005a010c15382a5053e014401b8eab06e6016404a8093012e226438d898d00f60bdc3548f650b1d01ee041812105961f6c462880f016a321c7bd807b02d1020e3a8880f208d01ee0fd8140808700b43428083008601ec135811500120dfc33e86770ce20d0c3de842080f700b40418b13022a010c04187db030623141eb81d700f61a54367407b8d0a00b40418043022a00e40c187db118a0f5c0eb8421072e0d7c0a38adf008201ec0d58587164a1c0a0a3c35f0ce210bc21384790082327471181aa822b010c0418113085e2672021c08300720e5c3428891022a09ac0b2800906fe0f5c33e86770ce20d7c3ed8343118a0e9c0218e3f1a6e32c40a3813d088a05646ad4165810600e434283730fb6059401c8083022a09ac08783730d0a1ad208ac11501061f6c4488039072e1a140c183d7118a10f4021840b09fe1a5427a81870bb6084c51a41838d0a1a841ad800904c209c427588cb032e133208ac08300720dcc3ed8685022a05961eb88c503ae33540d44115887a1f6c287807511ca045410b4155910a0dfa08aca25011b0f2c4d64083807200b40418155011a2e34135839706e6045427483f5084a21740b286a3101d05a660e89ca82ab00b404187db011a05545c64161813a0f64457415580720ddc1b981150202139c0aa83d7118a075c407415587ea1a14350883f052a1b2c4c98ead04a20b1c84982ac8283405c0c18a1a823304640d8408d805a3a6c041c1a3084205840a0808304d618340ef837f1076010456f40838346101c0b0814107ae00e41cb87db011a05a4041819d1a7632d41ff813d09f63562041c155010505a601c8397011a0f5c52282e3002a09c402089a702d20b3408c832a834705840a083d700720e5c3ed808d005a010c218842f1d5a05a41cb837d09fe13d402186850816061c2ed8a35042609ac0d187750d52004c11c90030349084e0eb8d4f14720ae413b41a58bda06920d1c1d7087a010c27f82890426051c13c843f086e305a0cec2691471061e400813d1969010e08c80431c7d05a62918519141e3fc44ed416182d20b443428039072e1f6c0a0837706e60f5c04682c10d2a10c466c898103ae171c21e81a90a1e13d427b85d30b9e0ab40b083391a02061c29b8293075606740d14293834a17b430a845a82d300e43ed81410d0a0e5c016837706e60f5c04682c101c2075c21e81a90a1e174c2e782ad02c21e6c0c38121190e272c670816884d309a410bcab9072a28920a0c0390fb60504004826b054209c4130825306b61a841cb8685148a143c34a89d5085e13ac3f185931326327410b84e3086211b41498285056a1d2c04a88330102084c24585db14721ebc18585fc85270efc44c808109160a4c11c42178086204c3ee87b7065a046470141b18f4a204c3ee81b10f6d050601c839706b612d466c82c113020ddc35087db005a1a1421e843109ea175436582ad042e04642ed8299073e0a1406884f905ce068c6808289074e3f440a09077062617b451883cb13710c4e55c8a51096211aa0a0cd5704f205046584299877e08e4134c5ed077908e643e8bed1449085e21e835b096a1a844008217073e0a1406884f905ce068c14483a713d5085e21e84f711320c4c57d83dd03e20d1c59889d709160e9c73286f302a907ee08c85f10bde0a620d4c8970879051e69b8cb1028e36420d2c889102629fc10b8a9883471834248807d003d061e53b8ab882ab204430a8812824b08c400782388087202420787f4805b00e41cb804300d6049402882a7054a0a7c0aa802d0a5a044c448820f039d00b60d683670e6e123c6db8d171c123764016818705b208c4229415581d20554028835b00122f0401b805901261d443208ce7034613a45018a290915068e04b8a830aa63774219415582aa0d6c004803700b2411c1344125808603a401c80430d0a1b040d18397024a044c4488f93001219ac13883f502b5068e02180e900720e5c021806b06b60694004826b0fb613ac64e81a2834b0d6c03584b50fb6068e113862b0e3a368c6628d610282015602a87a4824b01ac247852d01bb1f6c4bb404380720e5c02182a7054a0a7c0d280dd0ed206a444840dd824a014406e837f2016073c0c888bc81bb14b424781ad07ae014401b8eab00b2025c4c681fb0842100406e81a31b6e368470485331a2d07ee29686c10d0a39fc26441a580720e5c02182a5024a05545e081a506fe19f41ae842f003e00ec18641a980762b7a0d2c12502aa2f041eb8051006e0dcc02c80971326263478f4155844e0f5c247852d011a3654727885101ba1172092c6c10d0a0d6c004803700b2024c3a881251f26044c210848f0a5a1f6c200412581a2024c40281a4808700e436083970d0a07ec09283d70086044c4488f5f0e6e22a43ed88c503ae1ab40aa8c150c1e34b444281a9039a073c5d787bb03ce34020d4c0790fed055634286c103ae1ab41cb86951ebe224408985c70bd627bc3f98e8f0902121c67782a1052e3f940e78ba104561c6c0d481550bb628d451c82b91a6209de6a3813d1945055660e81548427277c4998c8e81bb04642f885ef14462a7a021c12503f600e436084c3042610ac1af837300860fcc06e8906808700e41cb81fb024a09dc10987db118a) (q (ReplayFast.packedGroup 6 0x2ab20ebc91d003d06c62068a5483570b1468641a98cfa270a0d2c1970775068e0cb80f70391067671a8490830f2a140d3418584b20b6a0c1c3bf1f8105a607080dc82cb149411a41418b5205020b0c01504c505662638ddc82ab422408d4147801217e20a0c3610e4903f600d80fd0ee904964478da4824311d46664119885e007a06fca5712f239dc00f84e901bd028e05186e0822b1afc51340e98ff211343f340dd8a4e0cd2041ca51151a113455b407b954221f41038a2480cb103c07c4043864a3fa201cc1ed055900b62f18aa6801f1f541e087ce80130024016800f1f6e0fea004c0390012003c01682730fb623146d2867b0b26180c7db83970bd2010c1c6806500f62fb44438a67110501ee5f6881c80cb25844c38f8e80871f6c45b8a2b145e299c4e4402d8012193c032800907ae003c01c802d0c0e0372016c03900121f6c03d806507ae003c041802d035a0374302804313061db44b0876f135a228c4db83e703fe082415c83e5122e2d2c39d83270c3e0d642268f390751010e00787db010601ec31980e905620f9c0ff820906a61a441f286b90d760c0424f893f072616fc02f830300863c02074c00f007200241eb8065005a037430287db010601ec2b889fb13e222b44e783e703fe082407487770ef227ec34883e50d721aec193861f089d03a652e8b1313b5037635f889b03ae0a9c328402d810601ec3ed802d17da20f2016c08300f600e400487db072e00b45f6888716d22072041c039072e1f6c004833080f7002400787db12e627241a9807b0e120d4203dc00901d1019603d80090fb623140078065155627a44d28b6911be09ac3038e4880cb01ec01c80090fb62314007839700ca020c1a882b51da239cc3e7408380f600243ed88c51da200e41cb87db00ca20443db8ba90f9d019603d803900121f6c462839700c901ee00487db001e28bc4b989c900f622dc46e835080f723144b98b691391010e2ca86910d7224fc684804280cb3b443ea40438b9216ca013c1850086082c43a40098012003c01383fa80130d6c007807b001209cc13e4009801e01ec03386bf0d0a009c1ad86a102323cdc287800900ca12ac2c440098072003c03d80670d0a1a8401381191e6e143c04181150011020e007807b00ce1afc1ad88ce80f7009c01c839701060d6c032809d0136058425284ab01ba006403d82ec82331f6c55b8ab3135a404451240838072003c04181158542192a041c039001e3a5c013835b072e1a1404182ed003a006435081150c82026c21940839bfa05840419074822b28a458b883080871f740c28856804f0d6c350800f0d0a010c013826b0d16046434d8008804f010c007835b0d421a1403386bf004e18a4313885317d6140c1644043801e0d6c3508039072e1a14021811504d60d0430382f70012014401e82ad0bae157c2e886f1211d04561ad800f008618a44298039072e1a843a582c91d8a3c7c1764043801e3cac013c00f06b6010c21880b50b52009c041c09905921f12013cb5d0c95003e00787db004e2b0451889b9010604544fe89b908122ea4477408381061f6c0138a311372045638e8f8e810704540414027804e1a7400787db004e231420480e902420e5462488a2824318541ca88ec804f00e400782730242009c3fd811506f2101c3ed839708263ccc1df83cb19e21f3c4c88ae7133504560078273001203f43fd87c306b61a843428125147d009e090800f04e600241ad87db00720e5c041871d004e01140a084171782139c14a88270d0e046420986b90796045441e4119858a04620a0d047073e0efc7998412804f003c5cd803901060d6c0078273072e0bb46fe8039072e003c13982ed00120d6c34283c31d1a19e4336860b12fe411c01b80268107003c139800906b600e41cb83df0b4228fc20486dd00862f0404180b482431f6c51781211456166c4b986910c2a0d6c35c83bf050a0ad42cc4121801e09cc004835b0d0a28fc02281210ff603f43508125899a1b12090c7db001e102445b8273147e0f7c3ed8a0510ae101c2ff411984d600241ad88530776025419c80f305de070c62f411598c21f3c451820318e9043e5db89b281d31f6c0fb40dd8e96214a013c2ad09f2009c1424083893206447ae8cdf00f720c43204043852232ac429402d909a1f545f689c8804f226437c400f80720e5c021806b0fb618ac074871d06b6003c0048d3d054a09ac275820502323312007c043007203a41ad800f0fb61c7431581ad00d600b42b8839706ee043c46484b51b72368c6b08027198a014415380591a32383444c85330771003e01c804300d60e5c3ed862b01d21c741ad807b198a014415382a5053e346470680091b72376c25a80370462003c6b08059050622641dc407b808600e4074835b072e1f6c38e862b00d601ec732808301ba04540048d3d04d613ac1028119993a04f46b0411589d20b02041c4431cd501ee3ed871d0c5610e47354043805a00e41cb85c70086014415382a5053e01ec3ed80830012073c1bf83d7118a0884805888500b212a431782ef00760be408a85db146a28e415c842d097d04566e98e011b6604946884083806e016438d8cd5016901ee01c8043054a0a9c1cb805100f600240418155175d020e01c839700860a9c152829f0fb601ec00488c507ae01441bf835f2016) (ReplayFast.packedGroup 6 0x13c6bc8139012e328406080cb1a5e07140a789b10052022c1fe84a10446079c598408b9e9e022c64240cb81963282060c005009e35e404b80c11a5e032e09e814b05163512060c3f5027207147a7822303d226c4274899d158a046a002c04f1af204e45f28be7029a370c1818d45000a026c0f580c1194226c409e8d2f008a13a41fa899d1d5a10cc27a85a11842207c15540c1829a370c09c8097140d00161818d45009e35e40028dc9136204fc6508eab1a5d00160a68dc305da0c0c6a2804b19ea02a40278d790272025c5f28be705b6328409e8d2f008a0f1c6e082230182382c0d685830b0e35a43568dcb0196125c00281dd1b8a36ec1fb830f05ce2a3c1654303809e35e40f48139012e04dc79080131a5e13fc6e4814b00b23282176c139012e1c4a0a6c4371b99013e0a68d45027634bc0278ca1012e050c7c28dc8829b0534697814905150b6e01d8f5505461c4a0a6c139009e328404b84f0809f07f4027814d05163ada166c00902390aee21c8ca0851713fc6e440979b8e025c132cdc904c311046e640979b8e025c5f28be71b9a111421b8ca11b8602fc05b80bd07ea13dc6df8cf51af210cc27f84f51b9618ec2bb81d91a8a012c13282ff06020bec6e08dcf1b7617541d6826084cb371c24b805b01421b4c227846f08e614bc7488dc484c30bfc7788dc0842710fc6e64205888e37320d8cb5916ae1ab20d4c597040906761e08350832f17742548700830b0f1414540a38272028a087c10f0dfa2b74068826f15d9043e087818500fe182c13782bb04c220ec07b8ee8830b10542d188c0821f043c00e801b02eb005c463410f801209bc087801900fe182c5e9883b14ae065c139410f80fe182c246810f17a605d422f89c50832099c00f819d1cc635fc0e641758442086430586810e5a289c2c2857904ce3dda087c0d90f7602b434086c11cfe220483d410b8d423dcc7764043840e0fac0218f528213042c5538a2b0212220c103810e82172af4085905f157e28ac1f189b282d305641cf81a9151d042e084810b0012084c4a3410b945623a40c2832d157e0c9400489470212220c0d88ab30c0632544458169021605d483e87fd1a09042e4748009128e28ac0c2832d157e06c45598c950c06222c0b4854b0212220c52a808900d2001c08581bd040620320b4c6030a9628ac084888301c2039c4de880d14aa2d6c0348aa7095e081c0b441b18012251c084888310f20dac1b8865b01c2039c17685b4830b28ac37a89b282d32bc4203816882130c0c4fb81b11456042455f88e9065a09945598009128e21e40c283e5056a0efc4cc41b18012251c0848abf059a2a9c18189f705b629540d884b3157a11fc22b8063089a0d7c5498a79137e03847f141b184ca06c45594265859a042418189f700ce182c7be40fd8da20d6c0cb8dab132a03f2084c10901b22aca084c2cd157a0d7452a810914f20c0c4fb80671a36099415a873b089211341fc8a9284cb094c6994109957a0d7452a82cd060627dc033860714560364559835f0e760ad41898e57022604241324313957a29541af830313ee0cac549831320660efc482432b859a2a9c18189f70656419c452435f860627dc224844d11ee2a4a1aec30313ee0b3403382db85b628ac5b089b2859b0b3416d430b858a0b7a166c2cd061628aa166ca2b060627dc1668a9303360d7455f839511d20f9c0fe8c1119a20384455836d0cae2a421aec2cd15260c0c4fb86a11456417c6b588e9156609641f381fd1b363042166c367059a29541af8ab306ba2afc82f887906e70dac32d836f881a16d21aec2cd06ba29521afc30313ee1a846b58abf06bb2af41acc44d10310b3651582cd157e0e5447483e707ca07f41928add11a61b92166c30313ee417c35f82cc86a73e9c12983e50d620c9415a86b286a33ec45f88adc86070b6c51583c50606061e78d81fd030d0cc680683251d710cae52a8555157a3a0c193c6551f810c4e5158a13033619f44d98ebb07150c2e1e589b28607220c19d8a2a82d305a40de421384262e4c4d942ed880e037440642e3923217f216dc009128d0b3642c82df15650b263ed8ec0858320f407789908573094c5e542b18012151a155c4e91c690a36146824910a50a663ed89b8852b0824449427b83f22c02133c27b04ce007a149c1cf0396034445f42919802191a145c61510321af429a9000851319a41dd427d84b209f2141c3d7000509f6004890284f31edc15c87d4805b255c0708009127609e443a802d04a60a2213cc27d09860c8c20383a315420564004893b050609e466d8bdb155500b60d6802c85130dbc1a589a4805b130c004893b0646101c1d18aa1005a0a0e46f8259161a2aaa016c4c31386002413e8957022e056400f8323080e0e8c550860d15562f6c66d802d0682075c147866f02ce0aaa13ec0091276255c07d80ff100621d45ca89a484f30d0441786e484ef0ebc57f4251839e09440e642739b5a0e7a138c013133d09ae76c87b684d30b1451642638f8e204a130c2bb003e09ec576425183ce030211cc60311161074440801e846b12bc2bf4231a10623aa10bc3f512b904060808816842729e4077888284132334077881c840b2f6c14585fa83ff207407387b683f713cc43b41f7822211e4186415b8bd6056a084c40704a604220f6ce6f128a))))) (q (q (q (ReplayFast.packedGroup 6 0x2eda01ec0090176271c060803d06a9030605d86050182122205dc60501ea379403e80f500261afc03380c30d4e18142468edd0176192c5fe813106c22012098c013018603de1fa801e81eb0024009845f08c203042f08015008e00ec7d180f51c5a0a1a07ac1f907ba2d7464f40c3803215ea060c5e10ada11847d185de80fb004c302807d0186030206fc68116e1030e34f819b0d5a19a427540c181ea030c03e80130d3e18145b680df00923e8c06082411e0d030e00980c281eb004c34f860516da178406140df8d3e2e7206bc6ad0cd20a12061c6051efd01f606180130c0a01f47bf819b0512394a065c27d1359030e03e869f0c0a2db42f0854301830a2435640b3910e151c5cc8a7c80fb181403e80b30d3e150c35686850bc102ce009807d0c0a11840598f0708be19440e0824f049a005434f856d1e6a02ec78f86c506a902ce34f8e8480fb181434f86ad0c0a123433388f90026181439c8edc802718140598013033e01f41a080c105ee0bc403b8dbd0c99030600986050d3e01f435680b301820ba424640c1868219a430282f3050a01dc366864880fb1a9c00980c3016601fc03e80c10a82068434f80cb1466034e2178a568197032c00980c3033e02cc06986af01e61f6c084855104da1a3c30886b681a7004c39340cb8026030c0cf807705861c9c04f40c1870a19f471284d2802702cc302869f0a86117c00980c101961ab2060c669068235441cf83bb160201dc06040cb8682004c2308605105e0bdc45c807d058a007a009c0b308c2150c00c801306c63b846a89018816702cc7f5838309a2030c03e81d68187181424640c18c0a0bcc17b8355058a27d2059c0090bc1025e73d83ba811718540d440819d821fb2036c0510525013e20b895c8093007400b827e808b01e417940358fb629aa012c095062a11f2002cdc71b9a00142228ca0800b371c1328dc7000a35e4107814d1b85001601a81d91b8e15dc00280b3011633d40368dc3012e0124237870d035a08443878f59008202142a881fd004a37140228d2f17ce0fd40698425106224a40e4813d1db6035c52b80df04ce09a2024c08b19ea371c027804b00923514650805102be0992027c0351b8e15dc05980251b8a126c0ec8061008a34bc002804f204211447c581ad035e35a40368dc31b8e02cc0128dc5006a126c0ec8061008a34bc00283f5010230346a24081812e022c67a806d1b86010404082d101ae3da4391801f080a0e6c1d8822f202a36ea027c08b19ea01b46e18041006a371c2bb80b3004a371424d81d9008a001404b8be517ce0be40278d450186373c18083071b7e36ec0608c730c6606b425b844b0421030e1fa85cd09521a542e7809f0dd613fc2828c210cfe04d43cb8a5704860d92027c08b19ea01b46e180351b8e15dc05981d9000a013c6df80c31eb21c3c1088215035a31cc18283e4818701144538d2e81830be40458cf5012e0c1c6dd82e5068d013e0228d2f006a371c2bb80b3004a371424d80c1096e013c3a240c1808a34bc06280351b8e15dc05981d9000a0ca410a870f1eb231e2036c14d1b8d00d601a8dc91b9607f41028ca1011633d402280f500a100d627b8dca804b01b46bc8025011633d2012c0c31b8e01b46bc80cb1b9615dc24b80b3090a11bc0128dc301ee025c5f28be701821d0c21c84b7194218cc01a823d02ad032e27b80f6818703dc27b806d1af2371c05980251b8600146e581d90aee030c10881ad0e520aea061c0c10e1501b66e380251b8603dc21c8ca102de01b2060c0f71e9613dc0658dca80db01b40288cf480db030c07b84ff1a8a13dc6e584a1004a370c0228d2f00da06cc6b48dc708ee030207bcdc71b9210d40128dc28183125c060408b808a34bc0da806d80da022a07ac50902f101b66e380f701520114697802b000a13dc27f8dcb1a8a032c06286fb1f2e3c64361806d01ea370c23784d5007619d207bcdc7194210e46e180a9004a13dc6e28dcb160a1b8c7ac80cb808a34bc00284ff01ed013e7ac88a6804b009427b808a804b28a41fb80451a5e001404b8dcb019635a40c7802508de1204241803b1b8e33d402c802b036602a4188806d084e1b8c7578f590262013a065cfdb145212841fb804508de12042418dc719ea02a424b80c11a8a13fc06580d712ae00ec75784268183016c0228d2f000a025c06281e315ee31f417c86fb1e5e3e5c38b8d78804b328409f80451a5e00940028d69031e11bc2418dc7019633d40548d4503660304036418f8ef63a4209fc4f7040a372209ec8a71a8903de4f38d4481a711bc2398423008233d2022cdc7008a0992068c409180d011604b80448197371c65084430515030e0548dc681831b7c2e14037819e00dc0a882cc808b3e1465080450426370a022c04500522f945f385c107ea108c23780c11ad2032c06880190186034c0678d4501ee168449b40f783b60fd40028a290866301c2e68dc5013a124c6e585c30a6a1bec79f8b29031e11641cd82cf17610346004811e8197025c06580f709e232846e684451b8d032e01480450b820fd400f821703bd030601480450b8203442a483f50846182406081c31d5e3e22060c0450b820fd4211860900121cca014c029011737241308dc6809f170c6a240299b8e13a46e1809708723e1465040059b8e001409c8051000a) (ReplayFast.packedGroup 6 0x1f9c1b38597004609ac1b7405f90120d9c68d825304d6181c1a082f1056a01764218916809b013402e86890099017607886990099016e7b180f480ab046c3418c7e809b017c3be804d0ebe017402d81bb03721d0407082030f1a1d645d9805480bf01343af877d00ba016c3c387410f1a06ec0708869171a1e0a02ac7830eae0152026c79300de01543c6804d0ec6018402f87930e761e3c087877f0e8e03643ca404d80ba017c02682d100cd01de642859080df1d243c780711aca1e5202ac0090ecd01367f9877880831a0c296848f186d00ae3ed8108805300a40388e9b082e14945c6800309861f6c492802b0b163aac0c0850d005e1a5423a83d90952041c38e88c5196e392c2218e50805700a474d841701a100a674d8525124a00a47cd81f3008100a64928eb30006008c4928b8d005601542b48cc70a4a2e0c0ac901902d2159c03b80210c1a1f6c462825b005241940e284f1009900a634a8b83171a130c341881f18423404014405580463a6c2928159000624945c684c30b16053c286802f0d2a11d41ec8107020900ae011860d0919008e0158ce30056008c07080031d36089c293810d00dd008e01580e10006008c0e28527021a015474d806f95061f6c0fd806f0aaa266c5c9893080df01bc4b9883d1306081c11a406f98262e4c48d405599c600aa011c02b19c6008a020c68310ca21cc14140238082008c0018e9b0482149c5418e910fb611c4025c85b140a081c52440418056361c6718d83086e3632015c02300062e344ab8527038a09040018b8d0a4e089c16884ff09ee3f6c6c28d3f1b16078c69280c5009633ac01580411b0e02a411d847305f201bc3718f5918fa04bc1e98df70611010612e8d251b0e362c6758d63018e3612017c9e50a19008e001872900463214020805519c63a6c01740558046338c376404180061ca40e2852719c610f2011c02306220712011cb8d00061ca4011852702fa0372011c729044e008c017c2410459008e60a866b008203da001c4c300460c3400181cd00fe3b3c1ce81f702b60714095825f1f7e0852011c4c3005e0c8c767800303ee008c07f81c50fb601541fa821680ab0f5c462804d9c2a32942238e16805f3b3c00184c303ee13a401182388053130c34186951e3e0d94121907280473aac02c80b70395000e0018023022606fc0e180ff0222038476784c30d0600a401785c70d2a264c0268f5102563c7c02a83651f0e090c59f834305ea182c5f9905b045a3f6c3ed847119f2088c0438a0502ae2482026c0230052044407f802f13261f6c02680a50d42231461640a58046044407f89930d2a044c0e184c30d063c7c02a836504862d4a02ac11101a5013679183d7075e3c7a017c0290006008c0df81c302223b3c64e82d10c56013402a8f51116601ac71b8d531a0e37ec6c68e21135e38ac02581d5060200ba02ac04d005224f2026c0230222013451483f5015a1092026c02301fe182c20b8267210900a676781c480070d0401180ff0c0e044c0e1811102fe3b3c341822f05e6007c39780030d461afc0e28029188a178402a40298046181c0e180ff045e0bcc397800305a23b3c0e286bf0d461cbc08880ff003e044c0df81c3193a05fc341805507661e146fe8029009a2ff4389404d8fb60714319804d014a35546c78387010d02963ed8109038a17246c681c51d2a021e4b987cf04162692026c04d1a9633fc7088df51b0238640ea805b014a0bf424e8f0080ab1f6c15a8f87010e23143c280551c31000e3a6810b0005056e1078059016e073a011c4c3061a2e347678c9d038a1f6c7df80230d42066c0c9825f02b6109410a906d04a2073c17782f70f7627e439786070ade07b4317898482b72e3476784c30c1a01fc0ad8251045d008e3ed8ecf038a2e341eb88c5185a097c011860d00fe2b7412889f91e7a2eea12fcb8d049f350406c86c080470f5c76781c509860c340d682d1084a085401d8cff1356008a126c1c5044e3634120c7db004d08e60e2893c845f40a417b422392be068210bc01f14ae38920c6cc41054a063210ad0450619015608489871fe601f2013c02700a906ae0d5806684272d045a186ac840b06845c9829883f7406c0a641e98fb63f7a0f3c0c3034e07020efc2ef062e0ab20eec0090341076e3ed88a2812f066c04b41d794a22a344d08ab6838b00241cc41c18fb61f520dac1fb083203d424441b387ca3e9c1928253152a0bc20d4c5550d79055e1e586f507ce0cbc0ab40f581ea421a085c69f0215006600c891c8283097c0a04161803205820d0c7db1299067e0f88276831f1814493417991f6123a0b7c5cb071d010e129804282bf03bc7938fe304a6101c583415786963e3c60989e11d7a127c0ec8c3c829b1f6c49d413f8fb627a209ec7b7112603ac46640cb8196228a098c0e710e903d600988d681d318542a340c38fb61f02060c5f70a8d02ee44988cd052a3f8a059c0e9102101f630d854680f70b0448140718d7e180c3288e8705420a8c0958b9c807b1f9c63787a4802701f400986bf00ce02ec30280c100e23b7403e86bf017603040388013018600f4004806708be08e435f85e1002e3e8c3ed80151f8e0d242a8844901ea042434786bb077e0a1c15a87db00f61cec059407180e20d5207ac35710c6027a060c009018101ee51289ad00f6)) (q (ReplayFast.packedGroup 6 0x21c286817102d601040518bf516fa211401e404195a62bbc5658af515b615dc01ec12d07ca287a018c7db000a00941a08345067a10c404f803d179a30fc31985c7064a1a0434280cb0062250c2f9809d0e9e30ac7a586eb15f62dac5d688a7172500c63428031107100f601283410d021a0c34282a30092407c49e40318b8e1a04341803d00a6010409c8f0502662dac1f2840f055204b407c8fe309b6033401880cb04ae0da432a84bd01850106020800e80a71a0c82940418d021a9c34186ab0d0a03ac207821319ba30ba01ec6850dea240a012c03d000a1e6c0128347017e028474986650d4e1aac098829b0b8a02d409c87ff0c2201045de8c6d15f2056c22183cf18ee1b5427f816b1e962df445381b080831a1402080530fb6144c5568ee70a220192029c6810d062ae4119909480831a042f685f1144a23946f98aa0804b19943308024807b1a9c01e808f03d607e402981c50b1e0102029c005007a1a9c04781f903ea10bc33086670a1a07c40f581d10d021a0c3558f0500a6047c06b8c33042610dc04c40d783f207c40f5868101c22aa461d8bad171e035c619411f82721a0415384c102d6028c5678aef15a62bd456380d78aee06bc43a85ef10d9028e2228bb5169a15345b9405382721a9c3558bbd173e2df42e18c3f1d520a9c0b586db15f2014c0d84099933a30ba047c33907b900f601e80050cca0a6c05a843103223402043c00508621a043418b2309ee10f44ce8176807b00140478c2b05a2198c35386ab0fb6231406b82e51632026404e803d023e2b943408683010e010423780a2823f1994330829d032d027634083cb1449026634183cb141d00f634086a70d061aac342840f185e10841388099023e00f410985291d81026633486ab0a2a3acc246408f8fb630ac34086630d4e1aac4dc88c5135a035c4db82b5132d009604e8024800b0264002808f0c561c7464040999dd6023e00280378d0201aa002c00502ae02fc04740058132055c05f86a70d061aac34282a7000a30fc2f78137026600dc09a812f0592084a09bc1370d061a04119884e826f198435386ab0cce15a4286823d002e0a42002c13702ae0a9c151809b02120d043408bcd000a30fc2e48c431866032c0af8b6b070e30ac2a78afb18762eb45b385770bc62a820afc683006e13fc01e415b97ba0a8461f41578fb604243478aa30c22055c2f1814e82af1a045128f8d1359053e57c8c6d0b9a10e462d4137853a0a6c098cae5187e1114619412f826e3274454809b106d03061e285550a723f040d4865701820e92064c3c50365010e0218370814b1a3c2ca8c911f1e2e4c1e5896307ce1bd406486250c4604ec052404d98c20132063c517018d04ae098814c824f27c412c890e8217189405241078cf635d2082c4090eb503de0098e290bc102ce7c78c13093e0f2c1a583e507ce278475e80b103b202ca06ec7db141d03464cd89e11261031e28e8034818b002415c892c809b01340ab40c3809a049a059c04d187902960268c8a802301340084089809a3c0201ec03d186d021e21081ed074e3872037cfd500cd01862078fe280bf017c16b82d917f5017e5e282d5179100f602b8b40804f222430a8886801f1f7400480c3001e00f40138061014a017a030c00f004e021c409860700de002406186bf00c21f9c03f80ad0a62178419881c080c3204401e8809010e204c007860700de1fe4226903e80b711bc0114027807a2024007800901861e9401387e72012008c3fa4027810e204c01386bf00de1fe4004818f0a1e016c0f38b090d4235f43fa405b801203845c68ec0804f0024061803d00de1e94043880300be009c030846f07d60bfc044805b01c214847a6857c80b7016c1b840898012030c01e87a500c2009c1f582ff00be11bc40180870fea3b04793805b814e3d4a01ec00f010e204c00480c300e2200c01e87e7021e1e9411387a10fea046c296848f1e0500f6043881301b2003c043881308de1eca007c0871026204403780090f6e003c3f380b3018a031c3d2803d205611ec20380d100e2016c4018027044e1cac7a98089192a3b02068c7b70012202413582e0818f0314037800f0fce20443db808710261fe400480c300ce01c4404826b0b2e297403a83710b6a28343fa40c580de003c0598811010e204c00480c3038209e40628fa71b4e202412982550211003e40887b7010e204c00480c30c0a031c404868101a2394c0e0834d001e2d2a068c0090186021c40980c7101218143d2815f0fea06d44de80e103cd031e40887b70012030c2cb8259018a0b7c3d28f6706e216d43fa80e111f903163db8009018637840e040a98b322ba456640a596c21f3a037c06f1026021e40883e30f9d01be03781c10012004c3f3808700e2200c05287b71cb21e9401e8027104606f40bf8ec1098a3f6c1c240a580de070404380d900261eca043c06f0382004c3f3869f0012030c40480870f6e02943d290090fea219402f40a580261a7c00480c3033616ac02f865d10e621942b18289067e0b0c3b8408790120024061825913c21f3a037c009018601bc19d87a480df0f140048187018501863ee802707cd017e40187e7101220441b380610fea40242088d1b00be1e947f1825304d6204c13180e108ae1f4c0598063032a09440e789bf117a077a030c8091022) (q (ReplayFast.packedGroup 6 0x3a607481a081f315e401b40db898a00da052c0a51d5d035e30a844d17a239f2066c389006d030e1c18036817f33dc01b408d937226dc40a89828107289405f808d0106036c7cc4083811a00dc041887d0186075c05989ac810703e406b8083019903e648589f1030e0cec43e40c78e0a3d4a046c08d0012250c4a880f9018d023604680f915423b3443e40f9944a00244a180f913e2242c0c340f9944a1fa406b40f19a923e9a06bc9ad00121a440468aa11f82023401b8c13099615441c58aa1144a250c0bf80d1006e066c80089f081a3155451e8fc081071fa401b86a101321afc5288ab7010603440bf8e7d097614f43b98a7281a3034452887e9006e035c55c8607156e2684078809304322f3a078ca25135a1d44059835b1285035e51289ad009a02fa068c7e9006e2894046808f157229441ac8ab6818714bc0d680c313e21a8404c80cd957201344d640c790fa038407380ef10122ecc53940c3806e285c43e40bf8012250a037ce1f1c3614d46b84005800a01ba05bc005022902be00285bc815700144ea40a7800a1e12052c005126d028e002887281430014112409d800a3e4a04cc0050fd502460028642811f00147f6408b800a207a043c00512d10206002897e80db00145f14065800a092a031c0050489017e00286ac80b3001433f40578c561f6c0e284d680a714947184051a01a0b4c4234049800a41b40a34047800600d201cc3c506a500de3ed8049008e00dc5208039151a103412980510c0e0d0417b806308fe12bc32886bf150d01460048931006e290401c8a8d11aa09641b9403d84b2280201cc04701b200f201bc03d006e2a6401c80d9151900e602989e3007a266c50c803911aa0674028403980a600e44f14053807a00dc54c80d9151a0b7c00483410dca094c0684037807a00dc546810f0c122f4c029841500ae295c4458a8080af2a5c46a89e3001224c41a68ba71335014e54b8615007a00dc5468bd3021e235402985930cf6168c2d28a8116de278a029c03721162a32024cff700a100de2f6803d009200da028c009126101260458a96807b1f6c01e80478092266c54c804d008d012600487db126100f63ed800912621f6c023899b007a171c059403d808e00f403887db151a266c0528108808f1f6c50c400f8fb6003a020c0a5016500f601e8a111432147473c8966807b00f43ed8a86807b3e7c43590771d9900ee0028c26807300246f08930806f0024498882911a900c647585a30b4a107c540402581160b7a003c5e70be20422002c031000e00943328661000a0a7c2ee40058082001c00286a70d561934340868300d628a46408c2518da316c244863907d9001e01880250d4e1aac01c817302ce001c5a881b1087601045a44007807200c401280370d56001400382f7053e02dc168815d02e604e401d86610cce015c5dc8c1f16ee2fbc0488c4d0d9a143201bc2a50049001e01280310072059c0b9803b0fb600143408007006e015c63b851b147100de3538b3316a21644024400780760094018803902ce001c7e181c90fb6001401b8b33167a2cbc01e82d307c22ce43978b44806f00ec01280310072059c0038fc3039205cc3ed8fd9007a015c0028c1f00be0b4c3978c08800f0094018803902ce05cc01d87db039e011c0298007006e015c5ec4037804a00c401c81670076073c3ed803702e6011c34282591056246c581872f00ae017a003c00516662cf416c8006808f009434086830d0a23944668295081e3c545a4403980761f6c0188025000a1a0435386830d561a14152805100da0bdc760804701022ccc59e82d9053e01940d88039147100ee3ed8031004a001434186ab0d0a02f40b682a51d560164028801500760bdc032813d1d86014a032c6ab000a0bdc34086a703622ccc59e8b49000e16bc16c88e480bf00146268c1f07c22ee2023c0250d061a140b3811a8083009434086831e2900c601286810d0630cc61f84371e2a30ba012c025000a146a012c025000a0ab434086830062010457583f5203d01060188aef086e2be2018c041008e31640188c6c808f1a043418025000a365c2e040418f32009402040378d021a0c7c18a72804b011c00280251836017c01b82d31ce2301201bc005008e00946368087052e1aac346808e804b011c01280651ce200dc0028c2517ba0b4c6074065808e39c4012800500ca02bc02386ab05e2023c6128bdd181e053c5148c81057a3192047c68101e202aa043c025000a0aca01ec6810d0a00f45124025847e011c334831f1d3237f43ed871d00490196032829715c901960238af901e21a040028ae115de18ec55c86850d562b5c3468512808f019402380870bb231b4640808f17ba0a5c61f408f8c720c0434086830872316c2108fd708de029c5934087808e2be2032c047000a3092023c005008e2b842228c1a808f011c31b863b0bb231c2023c04700c9017e5ea82971865011e34086830062111462c85c10bb210847eb804718e211bc590805f17a90196340868315de18ec0188aeb08423f5c2e085d908de2b0c0238afd15ae017e18080a680a7001402f8b1516160b4c58840498d06031c7a34041800a0ab201ec259123500c621f843715dd00964628c54800b00142e383250cc2199c012833d068a10c404f81d100620a6c15385c5085e04e478281330fb6) (ReplayFast.packedGroup 6 0x30a0cec14d026e004c43f8138823f05fc08f819b810e00da0bcc52f08d100de1c5803682e70e1401b416f846e00da091c461006d041e2b1803681af159401b40c18ac200da05bc19b006d02262688036810f132c01b407d848e0a32009c0d70342004c06b81a1037a05bc303800500fa00ac0438037016e035c0b786210c3e06fc1e282d1041e053478d83e5041a08040444087837e0f14043814d064e0302043c0d70342181c043842f2026133a076c3cb0371035e31980e901ae020c0028f0f0892165c07681b90d2224e474f8551037a048c05440ed800a035c01b80830c2a3c3c22681e30c1a17b414040d78812035c002802b020e194a06bc0d7037a0e440dc40d7806e035c0b981a101da00a40a64173837a01c406c81bf02d70534792813681af00dc0de81b50976035c03881bf0182053206bc16b03c600dc0de81a1000a03a41ac80d707423a020b5c16b01d205be07981be82d7043c09b8071002606fc0a6811b9e4a06f2076c0050aaa2432025c6910371004e00286a1020a06fc04185970236004c15a804b006e2de40f18099023d012e08d81050106001400982b5122e184409b81bf0c0e02dc489814c8027020c09b8597037e181c00c8287050a05fc1a481b90d220f2c609865f0aa203b40b580371062004c05b804b029a094c7ff873c82d71a847e084bb029a21940da411b8032046c4dd8037037e1a843038087023f053477a81b882370ff407a40f39f1e06e2069c00903c503460e1820702ed025e1a6834b02b501860dc81bd0272318c0df405d83c609640f340198032028c02e8009018d017600c81050045006608f860720460efc00c804580562d3c0024019877e028c0308253000a0414025811f00323f6c04b4019823e0efc051806104a60014082804b0156181c01b805d02fe067c00c8045064a034472383e503b10346068803480bb0efc051806104a60014082804b023e01741dd80d300f2071a055c3630349012e041804b1a36046a00cc6a11326006405540618012004c051805d00c21bf40cf80f280c3028c1df80608237046c01a411f800a0ec415a81050106047c01b873b08922d9208fc3bf01460ad4002811f00120414041816f0f1205aa0b7cfc5009505ae29781050106001400182131f8a078c05981f0823f028c1d8805d077e1bf40048061802600dc08280c70106047c0a68035046a018208fc08311ea046e06e8ecd0261012e02580f187ce076205ccbdb000901761a080f103d6181c08d822901720bcc15a8005020a0174041411b82360c84325411b81e207ac08d88990455046e1ec821c81e703dc05640f18d7e1862063c105000600140418013006e031c3768c51048205e407089dd03f5031e2038b0d04a60d042cb864b16ea03ca02dc04103e10016002805b018e04140d740c7818e001402d860b023618cc01487cc818f046c002802903660854078405b800a046c001811b000a06cc0e0805b02d60f1476680290351016e063811b00b6077c002803b00521b02063c05b018e077a078cc13023d031e002811b005205bc08f405b800a016c08d400582e606cc00281af065a0f940d983cb023d00160d98005038205cc063850f033a06a41038bb7023d031e00281c1036605cc08d80f1033a06a410380090a8e031c2be80e1139a08520cec11b00e2020c0ce82b081e300140e081b302e6046c07881a9040e00242a380c701ce149c007416f8366304c0b7821481e3149408d400582e603c408d80d9010605cc03380050a1e06745898546833b09641b887d7140105be0d98c130aa2004c3bd8d6702d5046e0d8811b038208e408f411b82de05cc08d80f181e205aa08dc16f00ce06cc08f83cb02de046c15840f183660f141f2800901e2151a0b7c2d1036606740048547023e0f2c348816f03520f941f386bb0d72013405980b10402155c312808882df047c0b780370012151c34f81b3014201340d7417b840e031a08dc1b302e60f9c1ca81fd035e01c404182591f4e046c1b5816b00ea195c287817a82df06c425d81b3023e0f2c34880090a8e3244059834b02de1ae211cc753056108d63ed8f5a811b1f6c04640838fb6020a062c7db0189049e3ed812682571f6c095407b8fb601ea013c7db004d012e3ed804a83f71f6c0fd40cb8fb6032a05dc7db017500b63ed802c84671f6c44e41ff8fb607fa104c7db041108be3ed884883db1f6c0f6422d8fb60e9a112c7db0e39088e3ed8ff8842b1f6c77d42138fb61ee2107c7db0ec9082e3ed89c884071f6c50f41f78fb628c20f9c7db147507c63ed898283cf1f6c46141e38fb624820efc7db14b107663ed8a0483af1f6c52d41d58fb629220e8c7db10b5073e3ed888883871f6c40e41c18fb6221a0dfc7db123506f63ed890e83731f6c48141b58fb624b20d9c7db145d06c63ed8a7c835f1f6c56041a98fb62aaa0cec7db0f21065e3ed8972832b1f6c4c841918fb623320c7c7db11dd05f63ed88de82ef1f6c45b41738fb623b20b8c7db155905b63ed89a482d71f6c4fd41698fb6273a0afc7db115905763ed89fc82b71f6c4b041578fb6276a0a7c7db0eed051e3ed8856827b1f6c42641398fb6224a09bc7db105504d63ed883c82631f6c433412f8fb629fa096c7db0f01047e3ed89b682371f6c53e8f27110d04561ed809e82131f6c4db86151371)))) (q (q (ReplayFast.packedGroup 6 0xd43508005097600540038197004a00ac2d0805f014e029202fc0150016005c01a80050976001c0cb802500560d8c2178eae804b194c1a48692800f00540058017006a00c4002802500be185431f8855000e16841c08407088230c202fc2991f1e186c05981dc8063036400a4017802a005c129801b076a19ec01840178012062c00a80d90d8200945c680e106e2005a00ac01b002a019a023c5f50341005e00b81a0807706e41e581be802b005400d82df0105005e07681be802b020c00d80750a1e011c05b800b00761aa400a867d06b600dc0b9878b002e393403b8b631f5d005605b839f07763f1c18c80151c9a01dc0e58771020e1622023c04701a6009400d808300ea011c12c850f06e2280407084d912ae07ca023c0050106006c03a80470049016e00481be808f113439d906105ae4142012c01b03b6006c004813902ee0094023808300e201340c740478036002401fc139008205da01dc0db017e05cc1918107142900d600d8191001206d401a808304b200ea01ac035005600240da8c4f04a600ee4f08194806b00d409780dd18c2065201ac01b032200240da800b011e036401a80830aaa00ec44f89008077006c005819112020d2432b8183073d002e05b801b001619e433d866d0101002e012800b018203da005c02500761a8402f801b001600dc1e485850396334401f83bb01fa295c04a8123010900fe6f48ec702462c04547400b804a00ec00d867d01120eec2758fc708ce0b1c1858ec70ee2020c0e5800b066d00ee083819a804b019c00dc0050036009401d872f016e064c0bf86a101420f641ee83c70e6a0c745dd8179008e00a4168839b007e185422684550e6238146f88dd70aba156c06e812d065e2cda023c0250d42028404f808303ee0a6402081aa80770094014803b050a0ad404f80830d420094050801b016e011c002817f1cfa165c3008917089202b40cf4047800a12ec4cb812e8077006c05b80250d4202841ad8013007612ec06e812f009a065201fc19f03b23e3c0f8403b813e0d6c009801b07660d2405b817f010600142cb836b1cfa094c731801da09607c200dc0250d42028404f8083008e006c1438d27073e0ad41628363000a165c00e860d00fe1bf40e6821f0922231c7d98e348037009400d803f0076161437e403f804a006c01f809f010600142cb86a10142011c03580ab056a007201fc1f900f200fc02d875080d71a8401280a1077e085c217802b044a3bba00dc0250052006a02dc3ad078e0bba00dc01b004a016c306807f0dfa00240e6821f1f5e124423c901880b70efc02d81fd00d601b41f380dc80db027c041841101e101ae012805b043e011c04f83d9038a05e4210806e80b7006c0128cd103921d4480c835b07d23eba00ec5fd16f2067a00dc047004a027c04d821915521bf4668801b08ca085c0d180ff038a10a4116806e8037009466886fd008e1a84050809f003a006c0148119045a108403581791aed011e0cd802500b6072c0368221008d01b6143839f058619f43b88107006d016e012807900e6016c083806d01ae0452036c07900b601cc023405b81f200dc0448216808f009402d810704f6011a02dc02500120352012c08d013e020c0028597004a02dc02d8019073e19f40b984491639016e01280b70d8201b402d82871a4e0e7c16182eb0cfa0d8c0e581cd02e600dc3c584a3002e0874001811c80b7009405b804705d60eb413981ca808f02dc1dd867d1fb605ca012c08d004a027c0418005008e00646938013013a113402d81d8813b165c58e4047800a023402381710532075c226809f0106165c3488c8303a1023604e80f50d81011e31980470d820272023c09f0106001430a804712120752023c0050aaa205449c81f0804b06ac012809f038e020a012c09f010605fc0238009002600142cb808d0006077c2f6802483bf155476a812e811b00142aa808d0d220d2c49c81d18cbe12ec001812e808f05fc07a804703aa15540018ed503e5011e002844d114a391c02341ab8012004a04fc6a1021e041404f81d1049e0014204802b044a166c4d0859f03550746204809f020a0014087802b044a2dfc0e841ab8d1e06aa0e8c59b0d1e17f415a8029035707cc77784bb077e3db432f40fd8ad60a1a04fc1050d4202dc07e89290d82035c083858519a2072c039809f058602ac1dd85490cfa0d840b98fef118103f605b80f701f200dc33c840301f905d62f3863c81fb182c10b826708f20cda07bc0b7019903d600c81ab01ea03f436888c681eb00640d580ad01ee03d41b18174838f080c020816c81ab00ec03f80b7039a1bf410f8585006e03544e241a982fe06a2034c1db00d207c2054c2990cb60d2432b80a90009070e02586ba82d3069c0af816917d204f2084c36d0cae042435b41c1881e020a04bc09706d906ce2f3820483632e4c0d7cc23053106a672380b6834b068425881e281cf078c07381d0833f18540eb406580ca3d52010cfdb004101566108054833b04e40ff81e882d72c34002411f8056178c04140539c56047c657844300a5047e0078a07017a14942c5850908c5030e009813901860684076c0ed0729030e06180ed07cd030e81c80c281e703a407940c3826e0534103816b037a047c77980e1033a0774061855513ba151429d850f063606d2061c5e1010e) (q (ReplayFast.packedGroup 6 0x253a011c021000200240da4021800200840ca800d000e019c011800f0a5220b2014c087018202dc01b402381d6001400a836d19fa0dc41a4840704a6194c51f802a8043003400a80070c060d2c30486a900ce000401080dd03b20db446880e1001e087c01a4021800a0004010800f07c6234409740218a52087c75d858c801b00040068021004600b40388029010500b603880830002076c09a8f67032900a61a5804106ce05dc1118ba2804700040068367004601ec09a816d032e05ec0ed4023804200341b380010696008c104822307962404041902704aa0112011cb93001900860108299000200341178b928043003401081db009a05da010c001001a0d9c00f802300f6065c014802100d20b740dd82b502fe0db41ca8349056d00a600081951ece020a010c36700f63ca40cb832d0041008e1b38001009a088c5c940218c12313c015861702e9007e09a804d028d0036004805e800715440664001800200a42928527003e000c00a8241001a06e45db81be801b00a42938003038a1a840008053023e0d6c0808d1c800700a42938525001a000c1138241038a0f5c3278d80801b008c01485270002014c08f86950106130c0e283d70c9e30b40248da90b5e383c20d802f088a32940068f54803f00a4293800f0a4a0004029811f0d2a020c261801f000600540e283d70c9e30b40248da904b205f47688176803f0d9c01080290a4e007c1b38021004600a429385250002020c26185f5018e00fa010c0010042130c04180530bda002402340218052014c00080830bda0a6400481a10a4e003c0018020804700a429385250a1e000404180530986008c016803b007e00240b5825900ba0154257814c807f00240ce403b801e00b400a80090076076c09c8275112a05f41a58691095e0db46b785808077020c00a800500762c345d48126807717d40dc402d810610342d781f1001227840f14029898622c40168001010600a4065816a805b001400480290002020c01f800900ae000404180530bda018483f81a103ca00b4027803b1d9e005400783d70a3e3852027c0010106165c00485b504b20162014c7d90002008c004801300060004029811f0052013c8348141012d015e261806102b20c8c4ab800100a6047c34a80830bda07148349065021a059c0a9850d051e129c05a854f195a2e94156809100ae011e023818e80c3000467240578002008c01486c11291014e02b800100c2005412681c500a5007e0e2864f07ae30b400f822700c5007e04c801e80c709046c0405380a63a6a02bc6ed080e000402b4061838a193c7ca405f83720166348806c80af02e40414055801e067412c814d026e147c758402f801e002400081c5005e005402f8b8d1706149408b80cf00ad00be0e28054803f0594000c001062207140078001171a26f400f81ed1a6a01642768ca9029600ba02cc001171a016405e8a0718d60cd202cc00f00022e344de801f03da34d46c3813b02923534017c4ff1c4d007e00089bd171a007c29380d9001e0714113824100be3494004806a803f255c000c01f00020364038802f09d2013e0e28227048236346c4844100bd00be03880d9038a089c1208d831b1a10dc02f40018002182420c876b0331000600080e1005e018408980ff009e3a6c02c867304621a940338063036600aa02cc04f1d36130c191806101fe044c017800102c206340338365046213f402c404f80c203fc027800080c3007c007800109860edc032841709d207142dd806100de015c2208c3901be08ca037c0cf1d120552032c01f1d3607b402f4061838a014c0f68e2a805f09bc000401f8dda105c07d895d0003007c000802f09d20492017c189003f007c410802b000a3afc224888c80432e540e7401f80420d2400f800101c201840f6805f0a4e043456c836d0aa200ba030c02106920004070852515b215441b68009005f06e460981be8043000403080210056007c0708065005e043407d81a5043600a429284c300de13bc2c58ed703fa1d440b4406f8aa206c2017c01f0a4a3a6c00080e109860484004802f034a15445c9810880cb0184292800100ca003c0e2805680cb0184010802b0d1e007c086806d00ca086c07d852501c2058c2c580c118f61d4404b4061803e07b402f8527004200ac07080090d1e0894315806503f639a40b1806d1b3e2e4c2ba81ae8043008446c405f838a089c1208d8680ab0f5c3278e12803f3b3c007811101fe000c0028055003e036408980e100be0182032c2251345015e6a68e27028a050c6548eab1b0d007e08880ff1d36105c76780d9003e015426183d7038a015c3278695185a019202ac00300ce3a6c20b8ecf003e071403e8f54800301d40378419083e015403b82bf00e605441578419083e01cc0a880cf0a92105c00f828f044a18ac000850b015d01ce0c080cf193a3c8408b809300e501de0c08153095a3c84049800900e61ba203ac0cf123e01ba02ac06f0832107c20b80cf0a92015479081510e22007c12482ae80ab19c433b81810986024c04d81f503de04cc02a807380062f3a037c4c309fe0c8a031c4c30d2a2364045806306ea0d92036c1bf00762a44061406b81ce12bc095405f834e057c09f820b0252057201ac00503520722012cde10105005e0bf80b703c206f2005c13d01de055a003c00b002e) (ReplayFast.packedGroup 5 0xf9c1f282d302fa076c821861312c5002e00e800f001600640188157027e33f40104019802a001c005802502ad005600e800f0016006400a8cfd003e008409f40259fce04f2010c15b0c9e304c7c78b9312c602cc37a83e70aae0394085401f8072007200ac019003e0072007c01d0012003c0da80150322006400fc03902ad00560078009036a01c4041800b0079003e00e8009002a007c0de83c50d7e070c2a8804b01863d8401a800e803f004c0034015803a00541cd8571001618cc1e2802519fa40040bf802b01de007c010402b89be3d2425c8655152200da012c071010615c431981ad034e3e9c075825900430d3478d900d2002211c05881d305f60ccc1f88210802b00740388083004201c400a80830082056a010c00b00123f9c500813d04b2006405d401d804201c40418009037e0074105800b0c9e1ac415a816b00e2020c12982591a6605da010c197003a082c10183d12086187477f808702fe154401b401d8032001a005c009001606fc01081770032082c00e800b004205dc06e802b005a0762010c00b001206fc20380250062082c0108fa6804b002400581bf05a203740a38f79000e082a005c4070012002c018802f02ae06d401c819102ae009430180c506f500be017800a806b0f1478d8fcf0d7607f4081814c805f103c06c8082805b101c2089005010500ae08781c08043094c12c81890105002e005802d0056101c0178009006a00842078511010606241298f57000e03bc00f4021800e008200fc13d003e0d340284035826e030c10385510a2215f2015c02b005900be004814d046a069c003813e805b002c0048131036a0cec00381568017002400c80130016055c19d81308017006400480130c0e00b4017800b008604f2017c0090072004a016c0190012004c30380c9027e00ae03881c0805315440cd402182be05dc0be80d11e35007e7d3800b06e1007611181a68033002400c8087003e020c00680190146004c00081c70036020c009801d028e010409a401d8036020c009801d005201047508207004100a606e82231d4d007600d8013003a008e1118b93032d00760098041003900862a885e102de05fc0db8194803b14440ca4019801200640bf801f01060014006801b0d42004c0008021003a02640e38555136900762cb8ea51cfa007200cc001001a006c00f80830032349c009839f06920db4010c07b0082088a00fc105001b00240068005000204bc06e83e30329003600d8013001a03bc5c980a906d9003600f81ce800f003403380290042008c00a8007000a182401680d3097639f40bf802a805b0054003860303b900ae22683590a7e))) (q (ReplayFast.packedGroup 3 0x154400480c280070014001861501de0dc400c83c5079a053c5cc8fe701c60d3c171865b006617ec1f783d500221c1c8188af30cae1d5c5fc86b680331ae432b8b988007001409e8027078a40040c288190d7a05fc2248002802b002c00a8157001203740078131067606d200bc00b002b0034003400f801e006c003400f8c9e002c00781f7032e1a4435c86150009003e3278015030e003a00ac00f00160574105804d02b5004e00481bc801f016c005800901e5002e004801d001e002c0a68013006206f40dc90431826005c0144013829a004c09b80070235002e0058fa700160e6c3278015003a003c7e986b1034e) (q (ReplayFast.packedGroup 1 0x69c006815c800b002c007800303ba08bc0d3800702b9000e00780030012008c0df40038016003c00a80170006001400480e8800b004c00783c50d7a) (ReplayFast.packedGroup 0 0x2002c00181dd000a003c0058003045e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35380 : (runProg 6 (evenMask 217) (s35380,get4 s35380 0) p35380).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1.H2 := by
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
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
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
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
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1883 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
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
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4665 := (m.poolC true [47, 59] [2] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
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
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 51] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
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
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6598 := (m.poolC false [30, 54] [57] 1 0 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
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
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [23, 36, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h36 h46 h54 h58 h61 h63 h64 h69 h84 h91 h94 h96 h99 h100 h104 h107 h110 h116 h117 h124 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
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
  have u191 := (R Z3882 u208 208)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u209 := (R u210 Z3333 210)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u142 := (R Z3456 u213 213)
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3759 u208 208)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u185 := (R Z3833 u205 205)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s35380 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4886,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z768,(R Z5601 u96 96),Z768,Z768⟩,⟨(R u99 (R u65 Z1701 65) 99),Z6460,(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R (R (R Z2744 u54 54) u61 61) u181 181),(R Z7703 u116 116),(R (R (R Z2744 u54 54) u61 61) u181 181),(R (R (R Z2744 u54 54) u61 61) u181 181)⟩⟩,⟨⟨(R Z294 u69 69),Z5048,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z917,Z5818,Z917,Z917⟩,⟨Z1956,(R Z6710 u116 116),Z1956,Z1956⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z476,(R Z5324 u91 91),Z476,Z476⟩,⟨(R u7 Z1139 7),Z6036,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u107 Z2225 107),(R Z6993 u28 28),(R u107 Z2225 107),(R u107 Z2225 107)⟩,Z3428⟩,⟨⟨Z606,(R Z5461 u91 91),Z606,Z606⟩,⟨(R Z1340 u94 94),Z6232,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R (R (R Z2480 u46 46) u64 64) u176 176),(R Z7444 u28 28),(R (R (R Z2480 u46 46) u64 64) u176 176),(R (R (R Z2480 u46 46) u64 64) u176 176)⟩,(R Z4581 u124 124)⟩⟩,⟨⟨⟨Z35,Z4945,Z35,Z35⟩,⟨Z799,(R (R Z5639 u96 96) u117 117),Z799,Z799⟩,⟨(R Z1759 u100 100),Z6520,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u63 Z2840 63),(R (R Z7746 u28 28) u116 116),(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z334,(R Z5219 u91 91),Z334,Z334⟩,⟨(R u84 Z1007 84),(R Z5841 u124 124),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u99 (R u71 Z2016 71) 99),(R Z6808 u28 28),(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,(R u126 (R u121 Z3157 121) 126)⟩,⟨⟨Z492,(R Z5371 u124 124),Z492,Z492⟩,⟨(R u71 Z1175 71),(R Z6082 u104 104),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2261,(R Z7058 u28 28),Z2261,Z2261⟩,Z3503⟩,⟨⟨Z644,(R (R Z5490 u91 91) u117 117),Z644,Z644⟩,⟨Z1461,(R Z6288 u116 116),Z1461,Z1461⟩,⟨(R u121 Z2535 121),(R Z7484 u116 116),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z4746⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4968,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z5730 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u36 Z1835 36),(R (R Z6564 u28 28) u116 116),(R u36 Z1835 36),(R u36 Z1835 36)⟩,⟨(R (R (R Z2904 u54 54) u64 64) u184 184),Z7775,(R (R (R Z2904 u54 54) u64 64) u184 184),(R (R (R Z2904 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z368 71),Z5265,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1049,(R (R Z5869 u117 117) u124 124),Z1049,Z1049⟩,⟨(R u57 Z2102 57),(R (R Z6876 u104 104) u116 116),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3315 u96 96) u124 124) u127 127)⟩,⟨⟨Z551,Z5405,Z551,Z551⟩,⟨(R u84 Z1221 84),(R Z6130 u28 28),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2334,Z7198,Z2334,Z2334⟩,Z3670⟩,⟨⟨Z680,(R Z5515 u96 96),Z680,Z680⟩,⟨Z1554,Z6348,Z1554,Z1554⟩,⟨(R Z2610 u116 116),(R Z7588 u28 28),(R Z2610 u116 116),(R Z2610 u116 116)⟩,(R Z4797 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5016,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z892 84),(R Z5766 u124 124),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1902,Z6660,Z1902,Z1902⟩,⟨(R u121 Z2949 121),(R Z7813 u116 116),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z440,Z5298,Z440,Z440⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z5986,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2162 u46 46) u58 58) u170 170),Z6898,(R (R (R Z2162 u46 46) u58 58) u170 170),(R (R (R Z2162 u46 46) u58 58) u170 170)⟩,Z3373⟩,⟨⟨Z583,(R (R Z5429 u91 91) u124 124),Z583,Z583⟩,⟨(R u121 Z1279 121),Z6176,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u107 Z2428 107),(R Z7292 u116 116),(R u107 Z2428 107),(R u107 Z2428 107)⟩,(R Z4245 u124 124)⟩,⟨⟨(R u7 Z722 7),Z5563,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1614,Z6404,Z1614,Z1614⟩,⟨Z2668,(R Z7648 u28 28),Z2668,Z2668⟩,Z4853⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4892 u124 124),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z775,(R Z5611 u96 96),Z775,Z775⟩,⟨Z1718,Z6478,Z1718,Z1718⟩,⟨(R u126 Z2815 126),(R Z7728 u116 116),(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R Z298 u69 69),(R Z5054 u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z942 u20 20),Z5823,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1971 u104 104) u110 110),Z6739,(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,(R u63 (R u57 Z3019 57) 63)⟩,⟨⟨Z480,Z5334,Z480,Z480⟩,⟨(R u7 Z1146 7),Z6044,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u107 (R u99 Z2233 99) 107),(R Z7000 u28 28),(R u107 (R u99 Z2233 99) 107),(R u107 (R u99 Z2233 99) 107)⟩,Z3449⟩,⟨⟨Z620,(R Z5467 u91 91),Z620,Z620⟩,⟨Z1359,Z6244,Z1359,Z1359⟩,⟨(R (R Z2501 u104 104) u110 110),(R Z7449 u28 28),(R (R Z2501 u104 104) u110 110),(R (R Z2501 u104 104) u110 110)⟩,Z4663⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4949,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z808 u96 96),(R Z5644 u96 96),(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1763,Z6532,Z1763,Z1763⟩,⟨Z2858,(R (R Z7760 u28 28) u104 104),Z2858,Z2858⟩⟩,⟨⟨(R u7 Z338 7),Z5227,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1017 84),(R Z5847 u117 117),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u99 (R u71 Z2022 71) 99),(R (R Z6843 u28 28) u104 104),(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z516 u43 43),(R Z5378 u117 117),(R Z516 u43 43),(R Z516 u43 43)⟩,⟨Z1191,(R Z6096 u116 116),Z1191,Z1191⟩,⟨(R u107 Z2275 107),Z7078,(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3521⟩,⟨⟨(R Z650 u69 69),(R (R Z5495 u91 91) u117 117),(R Z650 u69 69),(R Z650 u69 69)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z6304,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2548 121),(R Z7522 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z4770⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4975 u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z851 65),(R Z5736 u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1871,Z6580,Z1871,Z1871⟩,⟨(R Z2926 u116 116),(R (R Z7789 u104 104) u116 116),(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R u1 Z396 1),(R Z5273 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R (R Z1072 u69 69) u117 117),Z5960,(R (R Z1072 u69 69) u117 117),(R (R Z1072 u69 69) u117 117)⟩,⟨(R u121 Z2119 121),Z6885,(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3321⟩,⟨⟨Z559,(R Z5412 u117 117),Z559,Z559⟩,⟨Z1235,Z6138,Z1235,Z1235⟩,⟨(R Z2344 u110 110),Z7232,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3754⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5519 u96 96) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1559,Z6358,Z1559,Z1559⟩,⟨Z2620,(R Z7593 u28 28),Z2620,Z2620⟩,(R Z4807 u91 91)⟩⟩,⟨⟨⟨Z267,(R Z5032 u117 117),Z267,Z267⟩,⟨Z899,Z5771,Z899,Z899⟩,⟨(R (R Z1921 u69 69) u117 117),Z6672,(R (R Z1921 u69 69) u117 117),(R (R Z1921 u69 69) u117 117)⟩,⟨(R u121 Z2953 121),(R Z7845 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z453,(R Z5305 u124 124),Z453,Z453⟩,⟨Z1108,Z5996,Z1108,Z1108⟩,⟨Z2177,Z6923,Z2177,Z2177⟩,Z3382⟩,⟨⟨Z587,(R (R Z5436 u91 91) u96 96),Z587,Z587⟩,⟨Z1296,Z6192,Z1296,Z1296⟩,⟨(R u107 Z2434 107),(R Z7322 u28 28),(R u107 Z2434 107),(R u107 Z2434 107)⟩,(R Z4313 u91 91)⟩,⟨⟨(R u71 Z736 71),(R Z5570 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R (R Z1630 u30 30) u64 64) u160 160),Z6416,(R (R (R Z1630 u30 30) u64 64) u160 160),(R (R (R Z1630 u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2674 36),Z7654,(R u36 Z2674 36),(R u36 Z2674 36)⟩,Z4860⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4899 u117 117) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z780,(R Z5625 u96 96),Z780,Z780⟩,⟨Z1729,(R Z6488 u116 116),Z1729,Z1729⟩,⟨Z2825,(R Z7735 u28 28),Z2825,Z2825⟩⟩,⟨⟨(R u7 Z317 7),Z5203,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z950 84),Z5829,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R (R Z1976 u104 104) u110 110),(R Z6754 u28 28),(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R u63 (R u57 Z3031 57) 63)⟩,⟨⟨Z484,(R Z5342 u96 96),Z484,Z484⟩,⟨(R u71 Z1161 71),Z6054,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u36 Z2253 36),(R Z7007 u116 116),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3472⟩,⟨⟨Z626,(R (R Z5471 u91 91) u124 124),Z626,Z626⟩,⟨(R (R Z1364 u28 28) u155 155),(R Z6256 u28 28),(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,⟨(R (R Z2506 u104 104) u110 110),Z7453,(R (R Z2506 u104 104) u110 110),(R (R Z2506 u104 104) u110 110)⟩,(R (R Z4713 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4955 u91 91),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u1 Z814 1),(R (R Z5650 u96 96) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u107 (R u99 Z1808 99) 107),(R Z6548 u28 28),(R u107 (R u99 Z1808 99) 107),(R u107 (R u99 Z1808 99) 107)⟩,⟨(R (R Z2877 u117 117) u127 127),(R (R Z7764 u28 28) u116 116),(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z342 7),(R Z5239 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5854,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u36 Z2042 36),Z6848,(R u36 Z2042 36),(R u36 Z2042 36)⟩,(R u63 Z3229 63)⟩,⟨⟨(R u107 Z523 107),(R Z5395 u124 124),(R u107 Z523 107),(R u107 Z523 107)⟩,⟨(R Z1203 u20 20),Z6112,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨Z2306,Z7109,Z2306,Z2306⟩,Z3546⟩,⟨⟨Z654,(R Z5500 u91 91),Z654,Z654⟩,⟨Z1487,Z6316,Z1487,Z1487⟩,⟨(R (R (R Z2581 u54 54) u58 58) u178 178),(R Z7534 u104 104),(R (R (R Z2581 u54 54) u58 58) u178 178),(R (R (R Z2581 u54 54) u58 58) u178 178)⟩,Z4778⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z4985 u96 96),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z859,(R Z5741 u124 124),Z859,Z859⟩,⟨Z1885,Z6592,Z1885,Z1885⟩,⟨(R (R Z2930 u104 104) u116 116),Z7793,(R (R Z2930 u104 104) u116 116),(R (R Z2930 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z418 65),Z5287,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1076,Z5968,Z1076,Z1076⟩,⟨(R u121 Z2126 121),Z6889,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3326⟩,⟨⟨Z574,(R Z5420 u91 91),Z574,Z574⟩,⟨(R u57 Z1245 57),Z6154,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2401,(R Z7254 u28 28),Z2401,Z2401⟩,Z3823⟩,⟨⟨Z705,Z5544,Z705,Z705⟩,⟨(R u63 Z1566 63),Z6368,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2652,Z7597,Z2652,Z2652⟩,(R Z4813 u96 96)⟩⟩,⟨⟨⟨Z286,(R Z5038 u117 117),Z286,Z286⟩,⟨(R u84 Z904 84),Z5776,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1925,(R Z6686 u104 104),Z1925,Z1925⟩,(R u121 Z2957 121)⟩,⟨⟨Z460,(R (R Z5314 u91 91) u96 96),Z460,Z460⟩,⟨(R Z1124 u94 94),(R Z6012 u104 104),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2187 u110 110),(R Z6949 u28 28),(R Z2187 u110 110),(R Z2187 u110 110)⟩,Z3388⟩,⟨⟨Z591,(R (R Z5440 u91 91) u96 96),Z591,Z591⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),Z6212,(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,⟨Z2454,(R Z7354 u28 28),Z2454,Z2454⟩,(R Z4371 u96 96)⟩,⟨⟨(R u71 Z745 71),(R Z5575 u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u1 Z1677 1),Z6436,(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u36 Z2683 36),Z7677,(R u36 Z2683 36),(R u36 Z2683 36)⟩,(R Z4864 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4933 u117 117),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z788,(R (R Z5630 u96 96) u124 124),Z788,Z788⟩,⟨Z1755,Z6512,Z1755,Z1755⟩,⟨(R u63 Z2833 63),(R Z7740 u28 28),(R u63 Z2833 63),(R u63 Z2833 63)⟩⟩,⟨⟨(R u71 Z330 71),(R Z5215 u91 91),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z999 84),(R Z5835 u124 124),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u7 Z1987 7),(R Z6783 u28 28),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R (R (R (R Z3093 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z488,(R Z5349 u96 96),Z488,Z488⟩,⟨(R u71 Z1169 71),(R Z6062 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u36 Z2257 36),(R Z7036 u116 116),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3491⟩,⟨⟨Z632,(R Z5485 u91 91),Z632,Z632⟩,⟨(R (R (R Z1443 u91 91) u96 96) u124 124),(R Z6276 u104 104),(R (R (R Z1443 u91 91) u96 96) u124 124),(R (R (R Z1443 u91 91) u96 96) u124 124)⟩,⟨(R u57 Z2515 57),(R Z7459 u116 116),(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z4735⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4962 u91 91) u117 117),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u1 Z827 1),Z5714,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u36 Z1831 36),(R Z6556 u28 28),(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2888,Z7770,Z2888,Z2888⟩⟩,⟨⟨(R u71 Z362 71),Z5258,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1032,(R Z5860 u124 124),Z1032,Z1032⟩,⟨Z2083,(R Z6858 u104 104),Z2083,Z2083⟩,(R (R (R u63 (R Z3233 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z546,Z5400,Z546,Z546⟩,⟨(R u84 Z1209 84),Z6122,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z7140 u104 104),(R (R (R Z2316 u46 46) u61 61) u173 173),(R (R (R Z2316 u46 46) u61 61) u173 173)⟩,Z3609⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),(R (R Z5506 u91 91) u124 124),(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨(R Z1497 u94 94),Z6334,(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨Z2596,(R Z7566 u116 116),Z2596,Z2596⟩,Z4789⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),(R Z5008 u117 117),(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨Z882,(R (R Z5748 u117 117) u124 124),Z882,Z882⟩,⟨Z1895,(R Z6610 u104 104),Z1895,Z1895⟩,⟨(R u57 Z2945 57),Z7804,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u65 Z427 65),Z5293,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1088,Z5976,Z1088,Z1088⟩,⟨Z2151,Z6893,Z2151,Z2151⟩,Z3353⟩,⟨⟨Z578,(R Z5425 u91 91),Z578,Z578⟩,⟨(R u57 Z1254 57),(R Z6164 u116 116),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u63 Z2411 63),(R Z7263 u116 116),(R u63 Z2411 63),(R u63 Z2411 63)⟩,(R Z4043 u124 124)⟩,⟨⟨(R u7 Z714 7),Z5548,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R Z1602 u91 91) u96 96) u127 127),Z6386,(R (R (R Z1602 u91 91) u96 96) u127 127),(R (R (R Z1602 u91 91) u96 96) u127 127)⟩,⟨(R u99 Z2658 99),(R Z7628 u116 116),(R u99 Z2658 99),(R u99 Z2658 99)⟩,(R Z4832 u96 96)⟩⟩,⟨⟨⟨Z290,(R Z5043 u117 117),Z290,Z290⟩,⟨Z908,(R Z5781 u124 124),Z908,Z908⟩,⟨(R (R (R Z1945 u46 46) u54 54) u166 166),Z6700,(R (R (R Z1945 u46 46) u54 54) u166 166),(R (R (R Z1945 u46 46) u54 54) u166 166)⟩,(R u121 Z2961 121)⟩,⟨⟨Z469,(R Z5320 u91 91),Z469,Z469⟩,⟨Z1129,(R Z6022 u116 116),Z1129,Z1129⟩,⟨(R u107 Z2221 107),Z6976,(R u107 Z2221 107),(R u107 Z2221 107)⟩,Z3422⟩,⟨⟨Z595,(R Z5457 u91 91),Z595,Z595⟩,⟨(R Z1336 u94 94),Z6220,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2472,(R Z7413 u28 28),Z2472,Z2472⟩,(R Z4415 u124 124)⟩,⟨⟨(R u71 Z751 71),(R Z5581 u117 117),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1694 65),Z6448,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2738,(R Z7694 u28 28),Z2738,Z2738⟩,(R Z4881 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4887 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z770,(R Z5602 u96 96),Z770,Z770⟩,⟨(R u65 Z1703 65),Z6472,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u126 Z2809 126),(R Z7710 u116 116),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z295 u69 69),(R Z5049 u124 124),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R Z938 u20 20),(R Z5819 u117 117),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1957,(R Z6712 u116 116),Z1957,Z1957⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z477,(R (R Z5325 u91 91) u124 124),Z477,Z477⟩,⟨(R u7 Z1141 7),Z6038,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u107 (R u99 Z2226 99) 107),(R Z6995 u28 28),(R u107 (R u99 Z2226 99) 107),(R u107 (R u99 Z2226 99) 107)⟩,Z3443⟩,⟨⟨Z609,(R (R Z5462 u91 91) u124 124),Z609,Z609⟩,⟨Z1352,Z6234,Z1352,Z1352⟩,⟨Z2487,(R Z7445 u28 28),Z2487,Z2487⟩,(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4946,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z805 u96 96),(R Z5640 u96 96),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R Z1760 u100 100),Z6524,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u63 Z2842 63),(R (R Z7754 u28 28) u104 104),(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z335 7),(R (R Z5220 u91 91) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1008 84),(R Z5843 u117 117),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u71 Z2018 71),Z6820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u126 Z3195 126)⟩,⟨⟨Z493,Z5375,Z493,Z493⟩,⟨Z1177,(R Z6084 u104 104),Z1177,Z1177⟩,⟨(R u36 Z2262 36),Z7059,(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3505⟩,⟨⟨(R Z646 u69 69),(R Z5491 u91 91),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨Z1464,Z6292,Z1464,Z1464⟩,⟨(R u121 Z2541 121),(R Z7488 u116 116),(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z4748⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4971,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u65 Z845 65),Z5733,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u36 Z1836 36),(R Z6566 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,⟨Z2908,(R Z7785 u116 116),Z2908,Z2908⟩⟩,⟨⟨Z387,(R Z5266 u124 124),Z387,Z387⟩,⟨Z1051,Z5954,Z1051,Z1051⟩,⟨(R u121 (R u107 Z2112 107) 121),(R Z6879 u116 116),(R u121 (R u107 Z2112 107) 121),(R u121 (R u107 Z2112 107) 121)⟩,Z3317⟩,⟨⟨Z553,(R Z5406 u124 124),Z553,Z553⟩,⟨Z1224,(R Z6132 u28 28),Z1224,Z1224⟩,⟨Z2336,(R Z7200 u116 116),Z2336,Z2336⟩,Z3689⟩,⟨⟨Z683,(R Z5516 u96 96),Z683,Z683⟩,⟨Z1555,Z6352,Z1555,Z1555⟩,⟨Z2611,(R Z7589 u28 28),Z2611,Z2611⟩,(R Z4799 u91 91)⟩⟩,⟨⟨⟨Z247,(R Z5017 u117 117),Z247,Z247⟩,⟨(R u84 Z894 84),Z5768,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1908,Z6664,Z1908,Z1908⟩,⟨(R u121 Z2950 121),(R Z7815 u116 116),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z446,Z5300,Z446,Z446⟩,⟨Z1103,Z5988,Z1103,Z1103⟩,⟨Z2164,(R Z6899 u116 116),Z2164,Z2164⟩,Z3375⟩,⟨⟨Z584,(R (R Z5432 u91 91) u96 96),Z584,Z584⟩,⟨(R u121 Z1280 121),Z6180,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2429,(R Z7297 u28 28),Z2429,Z2429⟩,(R Z4247 u124 124)⟩,⟨⟨(R u7 Z723 7),(R Z5564 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R (R (R Z1627 u28 28) u30 30) u160 160),Z6408,(R (R (R Z1627 u28 28) u30 30) u160 160),(R (R (R Z1627 u28 28) u30 30) u160 160)⟩,⟨(R u36 Z2669 36),(R (R Z7650 u28 28) u116 116),(R u36 Z2669 36),(R u36 Z2669 36)⟩,Z4854⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4895,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z777,(R Z5612 u96 96),Z777,Z777⟩,⟨(R u36 Z1723 36),Z6480,(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨(R u126 Z2816 126),Z7729,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z5193 u91 91),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z943,Z5825,Z943,Z943⟩,⟨(R (R Z1972 u104 104) u110 110),(R Z6743 u104 104),(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,(R u57 Z3020 57)⟩,⟨⟨Z481,(R Z5336 u117 117),Z481,Z481⟩,⟨(R u7 Z1148 7),Z6046,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u107 (R u99 Z2235 99) 107),Z7001,(R u107 (R u99 Z2235 99) 107),(R u107 (R u99 Z2235 99) 107)⟩,Z3469⟩,⟨⟨Z621,(R Z5468 u91 91),Z621,Z621⟩,⟨Z1360,Z6248,Z1360,Z1360⟩,⟨(R (R Z2502 u104 104) u110 110),(R Z7450 u28 28),(R (R Z2502 u104 104) u110 110),(R (R Z2502 u104 104) u110 110)⟩,(R Z4665 u124 124)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4950 u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z809 u96 96),(R (R Z5645 u96 96) u124 124),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R Z1764 u100 100),(R Z6534 u28 28),(R Z1764 u100 100),(R Z1764 u100 100)⟩,⟨(R (R Z2872 u117 117) u127 127),(R (R (R Z7761 u28 28) u104 104) u116 116),(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z339 7),(R Z5231 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R (R Z5848 u117 117) u124 124),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u71 Z2023 71),(R Z6844 u28 28),(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z517 u43 43),Z5379,(R Z517 u43 43),(R Z517 u43 43)⟩,⟨Z1196,Z6100,Z1196,Z1196⟩,⟨Z2281,(R Z7080 u116 116),Z2281,Z2281⟩,Z3522⟩,⟨⟨(R Z651 u69 69),(R Z5496 u91 91),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),Z6308,(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,⟨Z2560,(R Z7527 u28 28),Z2560,Z2560⟩,Z4773⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4976,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z853 65),Z5738,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1876,(R Z6584 u104 104),Z1876,Z1876⟩,⟨(R (R Z2927 u104 104) u116 116),(R Z7790 u104 104),(R (R Z2927 u104 104) u116 116),(R (R Z2927 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z398 1),Z5274,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1073 u69 69) u117 117),Z5962,(R (R Z1073 u69 69) u117 117),(R (R Z1073 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2121 107) 121),Z6886,(R u121 (R u107 Z2121 107) 121),(R u121 (R u107 Z2121 107) 121)⟩,Z3322⟩,⟨⟨Z561,(R (R Z5413 u117 117) u124 124),Z561,Z561⟩,⟨(R u57 Z1239 57),Z6148,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2345 u110 110),(R Z7248 u28 28),(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3756⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5532,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u63 Z1560 63),Z6360,(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨Z2626,(R Z7594 u28 28),Z2626,Z2626⟩,(R Z4808 u91 91)⟩⟩,⟨⟨⟨Z268,(R Z5034 u124 124),Z268,Z268⟩,⟨(R u84 Z901 84),(R Z5772 u124 124),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R Z1922 u69 69) u117 117),(R Z6680 u104 104),(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R u121 Z2954 121),(R (R Z7848 u104 104) u116 116),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z456,(R Z5307 u117 117),Z456,Z456⟩,⟨Z1112,Z5998,Z1112,Z1112⟩,⟨(R Z2183 u110 110),(R Z6936 u28 28),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3384⟩,⟨⟨Z588,(R (R Z5437 u91 91) u96 96),Z588,Z588⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R Z6194 u28 28),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2438 107),(R Z7343 u28 28),(R u107 Z2438 107),(R u107 Z2438 107)⟩,(R (R Z4319 u91 91) u96 96)⟩,⟨⟨(R u71 Z739 71),Z5572,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z6428,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2677,(R Z7655 u104 104),Z2677,Z2677⟩,Z4861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4901 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z782,(R Z5627 u96 96),Z782,Z782⟩,⟨Z1743,Z6492,Z1743,Z1743⟩,⟨Z2826,(R (R Z7736 u28 28) u104 104),Z2826,Z2826⟩⟩,⟨⟨(R u71 Z320 71),(R Z5206 u124 124),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R (R Z969 u67 67) u91 91),(R Z5830 u124 124),(R (R Z969 u67 67) u91 91),(R (R Z969 u67 67) u91 91)⟩,⟨Z1977,(R Z6759 u104 104),Z1977,Z1977⟩,(R u57 Z3033 57)⟩,⟨⟨Z485,(R Z5345 u96 96),Z485,Z485⟩,⟨(R u71 Z1163 71),Z6056,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z7008,Z2254,Z2254⟩,Z3475⟩,⟨⟨Z628,(R Z5481 u91 91),Z628,Z628⟩,⟨(R (R Z1365 u28 28) u155 155),Z6260,(R (R Z1365 u28 28) u155 155),(R (R Z1365 u28 28) u155 155)⟩,⟨Z2507,(R Z7456 u104 104),Z2507,Z2507⟩,(R (R Z4715 u117 117) u124 124)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4959 u91 91),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u1 Z817 1),Z5710,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R Z6550 u28 28) u104 104),(R (R u99 (R Z1814 u67 67) 99) u100 100),(R (R u99 (R Z1814 u67 67) 99) u100 100)⟩,⟨Z2878,(R Z7765 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z343 7),(R Z5241 u96 96),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5855 u124 124),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z2044,Z6852,Z2044,Z2044⟩,(R u63 Z3230 63)⟩,⟨⟨(R u107 Z526 107),Z5397,(R u107 Z526 107),(R u107 Z526 107)⟩,⟨(R Z1205 u20 20),Z6114,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2308,(R Z7128 u28 28),Z2308,Z2308⟩,Z3547⟩,⟨⟨Z657,(R (R Z5501 u91 91) u124 124),Z657,Z657⟩,⟨Z1490,Z6328,Z1490,Z1490⟩,⟨(R (R (R Z2582 u54 54) u58 58) u178 178),(R Z7537 u116 116),(R (R (R Z2582 u54 54) u58 58) u178 178),(R (R (R Z2582 u54 54) u58 58) u178 178)⟩,Z4779⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4986 u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z864,Z5744,Z864,Z864⟩,⟨Z1888,(R Z6596 u116 116),Z1888,Z1888⟩,⟨(R u57 Z2939 57),(R Z7794 u116 116),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z421 65),(R Z5288 u117 117),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1077,Z5970,Z1077,Z1077⟩,⟨(R u121 Z2128 121),Z6890,(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3328⟩,⟨⟨Z575,(R Z5421 u91 91),Z575,Z575⟩,⟨(R u57 Z1248 57),Z6158,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2403,(R (R Z7255 u28 28) u116 116),Z2403,Z2403⟩,Z3854⟩,⟨⟨(R u7 Z707 7),Z5545,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u63 Z1571 63),Z6380,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R u99 Z2655 99),(R Z7603 u116 116),(R u99 Z2655 99),(R u99 Z2655 99)⟩,Z4823⟩⟩,⟨⟨⟨Z287,Z5039,Z287,Z287⟩,⟨(R u84 Z905 84),(R Z5777 u124 124),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1928,(R Z6688 u104 104),Z1928,Z1928⟩,(R u121 Z2958 121)⟩,⟨⟨Z461,(R Z5316 u91 91),Z461,Z461⟩,⟨(R Z1126 u94 94),Z6016,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R Z2188 u110 110),Z6950,(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3390⟩,⟨⟨Z592,(R (R (R Z5441 u91 91) u96 96) u124 124),Z592,Z592⟩,⟨Z1317,(R Z6214 u104 104),Z1317,Z1317⟩,⟨Z2459,(R Z7358 u28 28),Z2459,Z2459⟩,(R Z4405 u117 117)⟩,⟨⟨(R u71 Z746 71),(R Z5577 u117 117),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u1 Z1678 1),Z6440,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R Z2688 u20 20),(R Z7679 u104 104),(R Z2688 u20 20),(R Z2688 u20 20)⟩,Z4865⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4934,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z791,(R Z5632 u96 96),Z791,Z791⟩,⟨Z1756,(R Z6514 u104 104),Z1756,Z1756⟩,⟨(R u63 Z2836 63),(R Z7742 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u71 Z331 71),(R Z5216 u91 91),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1001 84),Z5838,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u7 Z1992 7),Z6784,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z489,(R (R Z5350 u96 96) u124 124),Z489,Z489⟩,⟨(R u71 Z1171 71),(R Z6064 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2258,(R Z7043 u28 28),Z2258,Z2258⟩,Z3498⟩,⟨⟨Z635,(R (R Z5486 u91 91) u124 124),Z635,Z635⟩,⟨Z1447,Z6280,Z1447,Z1447⟩,⟨(R u57 Z2518 57),Z7462,(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R Z4738 u96 96)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4963 u91 91),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u1 Z828 1),(R Z5715 u124 124),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u36 Z1832 36),(R Z6558 u28 28),(R u36 Z1832 36),(R u36 Z1832 36)⟩,⟨Z2897,(R Z7771 u104 104),Z2897,Z2897⟩⟩,⟨⟨(R u71 Z363 71),Z5261,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1044,(R Z5863 u117 117),Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6859,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R (R (R u63 (R Z3234 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z547,(R Z5401 u124 124),Z547,Z547⟩,⟨Z1212,Z6124,Z1212,Z1212⟩,⟨(R (R (R Z2318 u46 46) u61 61) u173 173),(R Z7143 u116 116),(R (R (R Z2318 u46 46) u61 61) u173 173),(R (R (R Z2318 u46 46) u61 61) u173 173)⟩,Z3610⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R Z5511 u96 96),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,⟨(R Z1498 u94 94),Z6340,(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨Z2605,(R Z7568 u28 28),Z2605,Z2605⟩,Z4792⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z5010 u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z885 u20 20),(R Z5750 u124 124),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1897,(R Z6622 u116 116),Z1897,Z1897⟩,⟨(R u57 Z2946 57),(R Z7806 u116 116),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u65 Z430 65),(R Z5294 u117 117),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1098 u30 30) u54 54) u150 150),Z5978,(R (R (R Z1098 u30 30) u54 54) u150 150),(R (R (R Z1098 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2157 u46 46) u58 58) u170 170),Z6895,(R (R (R Z2157 u46 46) u58 58) u170 170),(R (R (R Z2157 u46 46) u58 58) u170 170)⟩,Z3355⟩,⟨⟨Z579,(R Z5426 u91 91),Z579,Z579⟩,⟨(R u121 Z1268 121),Z6166,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u63 Z2415 63),(R Z7267 u104 104),(R u63 Z2415 63),(R u63 Z2415 63)⟩,(R Z4069 u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z5549 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R Z1603 u96 96) u127 127),Z6392,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u99 Z2659 99),(R Z7632 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩,(R Z4835 u96 96)⟩⟩,⟨⟨⟨Z291,Z5044,Z291,Z291⟩,⟨Z909,(R Z5783 u117 117),Z909,Z909⟩,⟨(R (R (R Z1948 u46 46) u54 54) u166 166),(R Z6702 u116 116),(R (R (R Z1948 u46 46) u54 54) u166 166),(R (R (R Z1948 u46 46) u54 54) u166 166)⟩,(R u121 Z2962 121)⟩,⟨⟨Z470,(R Z5321 u91 91),Z470,Z470⟩,⟨(R u7 Z1132 7),(R Z6024 u116 116),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u107 Z2222 107),Z6983,(R u107 Z2222 107),(R u107 Z2222 107)⟩,Z3424⟩,⟨⟨Z597,(R Z5458 u91 91),Z597,Z597⟩,⟨(R Z1337 u94 94),Z6224,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨(R (R (R Z2475 u46 46) u64 64) u176 176),Z7425,(R (R (R Z2475 u46 46) u64 64) u176 176),(R (R (R Z2475 u46 46) u64 64) u176 176)⟩,(R (R Z4453 u96 96) u117 117)⟩,⟨⟨Z754,(R (R Z5582 u117 117) u124 124),Z754,Z754⟩,⟨(R u65 Z1695 65),Z6450,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R Z7695 u28 28) u116 116),(R (R (R Z2740 u54 54) u61 61) u181 181),(R (R (R Z2740 u54 54) u61 61) u181 181)⟩,Z4883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4889,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z771,(R (R Z5606 u96 96) u124 124),Z771,Z771⟩,⟨(R u65 Z1704 65),(R Z6474 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2812 126),Z7722,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z296 u69 69),(R Z5051 u117 117),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R Z940 u20 20),Z5820,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1960,Z6713,Z1960,Z1960⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z478,(R Z5327 u96 96),Z478,Z478⟩,⟨(R u7 Z1143 7),Z6040,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u107 (R u99 Z2230 99) 107),(R (R Z6996 u28 28) u104 104),(R u107 (R u99 Z2230 99) 107),(R u107 (R u99 Z2230 99) 107)⟩,Z3445⟩,⟨⟨Z615,(R Z5465 u91 91),Z615,Z615⟩,⟨Z1353,Z6236,Z1353,Z1353⟩,⟨Z2490,(R Z7447 u28 28),Z2490,Z2490⟩,(R Z4641 u124 124)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z4947,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z806,(R (R Z5641 u96 96) u124 124),Z806,Z806⟩,⟨(R Z1761 u100 100),(R Z6526 u116 116),(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u63 Z2843 63),(R Z7755 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z336 7),(R Z5222 u96 96),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1010 84),Z5844,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u71 Z2019 71),(R Z6839 u28 28),(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u126 Z3197 126)⟩,⟨⟨Z514,Z5376,Z514,Z514⟩,⟨Z1182,Z6092,Z1182,Z1182⟩,⟨(R u107 Z2269 107),(R Z7072 u28 28),(R u107 Z2269 107),(R u107 Z2269 107)⟩,Z3517⟩,⟨⟨(R Z647 u69 69),(R (R Z5492 u91 91) u124 124),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z6296,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2542 121),(R Z7502 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩,(R Z4749 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4972,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u65 Z847 65),(R Z5734 u117 117),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1837 36),(R Z6568 u28 28),(R u36 Z1837 36),(R u36 Z1837 36)⟩,⟨Z2913,(R Z7787 u104 104),Z2913,Z2913⟩⟩,⟨⟨(R u1 Z389 1),Z5270,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1054,Z5956,Z1054,Z1054⟩,⟨(R u121 Z2115 121),(R Z6883 u116 116),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3318⟩,⟨⟨Z555,Z5409,Z555,Z555⟩,⟨(R u84 Z1227 84),Z6134,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2339,(R Z7217 u28 28),Z2339,Z2339⟩,Z3691⟩,⟨⟨Z689,(R (R Z5517 u96 96) u117 117),Z689,Z689⟩,⟨(R u63 Z1557 63),Z6354,(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R Z2612 u116 116),(R Z7591 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,(R (R Z4800 u91 91) u96 96)⟩⟩,⟨⟨⟨Z259,Z5018,Z259,Z259⟩,⟨Z895,Z5769,Z895,Z895⟩,⟨(R Z1919 u69 69),(R Z6666 u116 116),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2951 121),(R Z7817 u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z450,(R Z5301 u124 124),Z450,Z450⟩,⟨Z1105,(R Z5990 u28 28),Z1105,Z1105⟩,⟨Z2166,Z6900,Z2166,Z2166⟩,Z3376⟩,⟨⟨Z585,(R (R Z5433 u91 91) u96 96),Z585,Z585⟩,⟨(R Z1282 u91 91),Z6184,(R Z1282 u91 91),(R Z1282 u91 91)⟩,⟨Z2431,Z7298,Z2431,Z2431⟩,(R Z4305 u124 124)⟩,⟨⟨(R u7 Z725 7),Z5566,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R Z6410 u28 28),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160)⟩,⟨Z2671,(R Z7651 u28 28),Z2671,Z2671⟩,Z4856⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4896 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z778,(R (R Z5613 u96 96) u117 117),Z778,Z778⟩,⟨(R u36 Z1724 36),Z6484,(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨(R u126 Z2818 126),(R Z7732 u116 116),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R u7 Z310 7),Z5201,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R u84 Z944 84),(R Z5826 u124 124),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R (R Z1974 u104 104) u110 110),Z6744,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,(R u57 Z3022 57)⟩,⟨⟨Z482,Z5337,Z482,Z482⟩,⟨(R u7 Z1149 7),Z6048,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u107 Z2238 107),Z7003,(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3470⟩,⟨⟨Z623,(R (R Z5469 u91 91) u117 117),Z623,Z623⟩,⟨(R (R Z1362 u28 28) u155 155),Z6252,(R (R Z1362 u28 28) u155 155),(R (R Z1362 u28 28) u155 155)⟩,⟨(R Z2503 u110 110),(R (R Z7451 u28 28) u116 116),(R Z2503 u110 110),(R Z2503 u110 110)⟩,(R Z4667 u124 124)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4952 u91 91),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z810 u96 96),(R (R Z5647 u96 96) u117 117),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R u107 (R u99 Z1802 99) 107),(R Z6536 u28 28),(R u107 (R u99 Z1802 99) 107),(R u107 (R u99 Z1802 99) 107)⟩,⟨(R (R Z2873 u117 117) u127 127),(R (R Z7762 u28 28) u104 104),(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z340 7),(R Z5233 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5850 u124 124),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u36 Z2031 36),(R Z6845 u28 28),(R u36 Z2031 36),(R u36 Z2031 36)⟩,(R u126 (R (R Z3210 u94 94) u110 110) 126)⟩,⟨⟨(R Z518 u43 43),(R Z5380 u124 124),(R Z518 u43 43),(R Z518 u43 43)⟩,⟨Z1197,Z6104,Z1197,Z1197⟩,⟨(R (R Z2294 u100 100) u124 124),Z7084,(R (R Z2294 u100 100) u124 124),(R (R Z2294 u100 100) u124 124)⟩,Z3524⟩,⟨⟨Z652,(R (R Z5497 u91 91) u124 124),Z652,Z652⟩,⟨Z1484,(R Z6310 u28 28),Z1484,Z1484⟩,⟨Z2564,(R (R Z7529 u28 28) u116 116),Z2564,Z2564⟩,Z4776⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4977 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z854 65),(R Z5739 u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1879,Z6586,Z1879,Z1879⟩,⟨(R Z2928 u104 104),Z7791,(R Z2928 u104 104),(R Z2928 u104 104)⟩⟩,⟨⟨(R u1 Z402 1),(R Z5275 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R (R Z1074 u69 69) u117 117),Z5964,(R (R Z1074 u69 69) u117 117),(R (R Z1074 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2123 107) 121),Z6887,(R u121 (R u107 Z2123 107) 121),(R u121 (R u107 Z2123 107) 121)⟩,Z3323⟩,⟨⟨Z564,(R Z5415 u124 124),Z564,Z564⟩,⟨(R u57 Z1242 57),(R Z6150 u104 104),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2346 u110 110),(R (R Z7252 u28 28) u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3757⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5534,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u63 Z1562 63),(R Z6362 u28 28),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨Z2631,(R (R Z7595 u28 28) u116 116),Z2631,Z2631⟩,(R Z4810 u91 91)⟩⟩,⟨⟨⟨Z269,Z5036,Z269,Z269⟩,⟨(R u84 Z902 84),Z5774,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R (R Z1923 u69 69) u117 117),(R (R Z6682 u104 104) u116 116),(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u121 Z2955 121),(R Z7851 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z457,(R (R Z5308 u117 117) u124 124),Z457,Z457⟩,⟨Z1114,Z6008,Z1114,Z1114⟩,⟨(R Z2185 u110 110),Z6937,(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3385⟩,⟨⟨Z589,(R (R Z5438 u91 91) u96 96),Z589,Z589⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z6196 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,⟨(R u107 Z2440 107),(R Z7351 u116 116),(R u107 Z2440 107),(R u107 Z2440 107)⟩,(R (R Z4361 u91 91) u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5573 u117 117),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1659,(R Z6432 u104 104),Z1659,Z1659⟩,⟨(R u36 Z2678 36),(R Z7658 u116 116),(R u36 Z2678 36),(R u36 Z2678 36)⟩,Z4862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4930,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z783,(R (R Z5628 u96 96) u117 117),Z783,Z783⟩,⟨Z1744,(R Z6496 u28 28),Z1744,Z1744⟩,⟨(R u63 Z2827 63),(R Z7737 u28 28),(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R u71 Z321 71),(R Z5208 u91 91),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z997 84),(R Z5832 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u7 Z1981 7),Z6760,(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u121 (R u107 Z3058 107) 121)⟩,⟨⟨Z486,(R Z5346 u96 96),Z486,Z486⟩,⟨(R u71 Z1165 71),Z6058,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z7012,Z2255,Z2255⟩,Z3488⟩,⟨⟨Z629,(R Z5483 u91 91),Z629,Z629⟩,⟨(R (R Z1366 u28 28) u155 155),Z6264,(R (R Z1366 u28 28) u155 155),(R (R Z1366 u28 28) u155 155)⟩,⟨(R u57 Z2509 57),Z7457,(R u57 Z2509 57),(R u57 Z2509 57)⟩,(R Z4723 u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4960 u91 91),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u1 Z823 1),Z5712,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u36 Z1829 36),(R (R Z6552 u28 28) u104 104),(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨Z2884,(R (R Z7766 u28 28) u116 116),Z2884,Z2884⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z5243 u96 96) u117 117),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1023,(R Z5857 u117 117),Z1023,Z1023⟩,⟨(R u36 Z2047 36),(R Z6854 u116 116),(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u63 Z3231 63)⟩,⟨⟨(R u107 Z532 107),Z5398,(R u107 Z532 107),(R u107 Z532 107)⟩,⟨Z1206,Z6116,Z1206,Z1206⟩,⟨Z2310,(R (R Z7132 u28 28) u104 104),Z2310,Z2310⟩,Z3548⟩,⟨⟨Z663,(R (R Z5503 u91 91) u117 117),Z663,Z663⟩,⟨(R Z1495 u94 94),(R Z6330 u104 104),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R (R (R Z2585 u54 54) u58 58) u178 178),Z7538,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R (R Z2585 u54 54) u58 58) u178 178)⟩,Z4781⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z4987 u96 96) u117 117),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨Z869,(R Z5745 u124 124),Z869,Z869⟩,⟨Z1893,Z6598,Z1893,Z1893⟩,⟨(R u57 Z2940 57),(R Z7796 u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z5290 u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1079,Z5972,Z1079,Z1079⟩,⟨Z2136,(R Z6891 u28 28),Z2136,Z2136⟩,Z3351⟩,⟨⟨Z576,(R Z5423 u91 91),Z576,Z576⟩,⟨(R u57 Z1250 57),Z6160,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u63 Z2404 63),(R Z7256 u28 28),(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3866⟩,⟨⟨(R u7 Z710 7),Z5546,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1574,(R Z6382 u104 104),Z1574,Z1574⟩,⟨(R u99 Z2656 99),(R Z7610 u116 116),(R u99 Z2656 99),(R u99 Z2656 99)⟩,(R Z4824 u124 124)⟩⟩,⟨⟨⟨Z288,(R Z5040 u124 124),Z288,Z288⟩,⟨(R u84 Z906 84),(R Z5779 u117 117),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1931,Z6692,Z1931,Z1931⟩,(R u121 Z2959 121)⟩,⟨⟨Z462,(R Z5317 u91 91),Z462,Z462⟩,⟨(R Z1127 u94 94),Z6018,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u107 (R u99 Z2217 99) 107),(R Z6961 u28 28),(R u107 (R u99 Z2217 99) 107),(R u107 (R u99 Z2217 99) 107)⟩,Z3412⟩,⟨⟨Z593,(R Z5454 u91 91),Z593,Z593⟩,⟨Z1322,(R Z6216 u104 104),Z1322,Z1322⟩,⟨Z2461,Z7362,Z2461,Z2461⟩,(R Z4407 u117 117)⟩,⟨⟨(R u71 Z748 71),Z5578,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z6442 u116 116),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2731,(R Z7688 u28 28),Z2731,Z2731⟩,(R Z4866 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4935 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z795,(R Z5635 u96 96),Z795,Z795⟩,⟨Z1757,(R Z6516 u104 104),Z1757,Z1757⟩,⟨Z2837,(R (R Z7743 u28 28) u104 104),Z2837,Z2837⟩⟩,⟨⟨(R u71 Z332 71),(R Z5217 u91 91),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1002 84),(R Z5839 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u7 Z1993 7),Z6789,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R (R (R (R Z3097 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z490,Z5367,Z490,Z490⟩,⟨(R u71 Z1172 71),Z6068,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u36 Z2259 36),Z7049,(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3500⟩,⟨⟨Z638,(R Z5488 u91 91),Z638,Z638⟩,⟨Z1458,Z6284,Z1458,Z1458⟩,⟨(R u57 Z2524 57),(R Z7466 u116 116),(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z4741⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4964 u91 91) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u1 Z830 1),Z5727,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨(R u36 Z1833 36),(R Z6560 u28 28),(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨(R (R (R Z2900 u54 54) u64 64) u184 184),Z7772,(R (R (R Z2900 u54 54) u64 64) u184 184),(R (R (R Z2900 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z365 71),Z5262,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1046,(R (R Z5864 u117 117) u124 124),Z1046,Z1046⟩,⟨(R u57 Z2091 57),(R Z6861 u116 116),(R u57 Z2091 57),(R u57 Z2091 57)⟩,(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z548,Z5403,Z548,Z548⟩,⟨(R u84 Z1215 84),Z6126,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R (R Z2319 u46 46) u61 61) u173 173),(R Z7172 u116 116),(R (R (R Z2319 u46 46) u61 61) u173 173),(R (R (R Z2319 u46 46) u61 61) u173 173)⟩,Z3613⟩,⟨⟨(R (R (R Z678 u30 30) u46 46) u142 142),(R Z5513 u96 96),(R (R (R Z678 u30 30) u46 46) u142 142),(R (R (R Z678 u30 30) u46 46) u142 142)⟩,⟨Z1499,(R Z6342 u116 116),Z1499,Z1499⟩,⟨(R Z2607 u116 116),Z7572,(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z4793⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5014,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z887 u20 20),Z5761,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1898,Z6628,Z1898,Z1898⟩,⟨(R u57 Z2947 57),(R Z7808 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z431 65),Z5295,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z5980,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2159 u46 46) u58 58) u170 170),(R Z6896 u104 104),(R (R (R Z2159 u46 46) u58 58) u170 170),(R (R (R Z2159 u46 46) u58 58) u170 170)⟩,Z3357⟩,⟨⟨Z580,(R (R Z5427 u91 91) u117 117),Z580,Z580⟩,⟨(R u121 Z1270 121),Z6168,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u63 Z2417 63),(R Z7270 u116 116),(R u63 Z2417 63),(R u63 Z2417 63)⟩,Z4099⟩,⟨⟨(R u7 Z719 7),Z5559,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R (R Z1604 u91 91) u96 96) u127 127),(R Z6394 u116 116),(R (R (R Z1604 u91 91) u96 96) u127 127),(R (R (R Z1604 u91 91) u96 96) u127 127)⟩,⟨(R Z2661 u116 116),(R Z7633 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,(R (R Z4836 u96 96) u124 124)⟩⟩,⟨⟨⟨Z292,(R Z5045 u124 124),Z292,Z292⟩,⟨Z910,(R (R Z5784 u117 117) u124 124),Z910,Z910⟩,⟨(R (R (R Z1949 u46 46) u54 54) u166 166),(R Z6704 u116 116),(R (R (R Z1949 u46 46) u54 54) u166 166),(R (R (R Z1949 u46 46) u54 54) u166 166)⟩,(R u121 Z2963 121)⟩,⟨⟨Z472,(R Z5322 u91 91),Z472,Z472⟩,⟨(R u7 Z1135 7),Z6026,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u107 (R u99 Z2223 99) 107),(R Z6990 u116 116),(R u107 (R u99 Z2223 99) 107),(R u107 (R u99 Z2223 99) 107)⟩,Z3425⟩,⟨⟨Z598,(R Z5459 u91 91),Z598,Z598⟩,⟨Z1338,(R Z6226 u116 116),Z1338,Z1338⟩,⟨(R (R (R Z2477 u46 46) u64 64) u176 176),(R Z7434 u28 28),(R (R (R Z2477 u46 46) u64 64) u176 176),(R (R (R Z2477 u46 46) u64 64) u176 176)⟩,(R (R Z4463 u96 96) u124 124)⟩,⟨⟨Z758,(R Z5584 u124 124),Z758,Z758⟩,⟨(R u99 (R u65 Z1698 65) 99),Z6452,(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z7696 u28 28),(R (R (R Z2741 u54 54) u61 61) u181 181),(R (R (R Z2741 u54 54) u61 61) u181 181)⟩,Z4884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4891,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z774,(R Z5610 u96 96),Z774,Z774⟩,⟨Z1712,(R Z6476 u104 104),Z1712,Z1712⟩,⟨(R u126 Z2813 126),(R Z7723 u104 104),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z297 u69 69),(R (R Z5052 u117 117) u124 124),(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R Z941 u20 20),(R Z5821 u124 124),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1969,(R Z6738 u28 28),Z1969,Z1969⟩,Z3018⟩,⟨⟨Z479,Z5333,Z479,Z479⟩,⟨(R u7 Z1145 7),Z6042,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u107 (R u99 Z2232 99) 107),(R (R Z6999 u28 28) u116 116),(R u107 (R u99 Z2232 99) 107),(R u107 (R u99 Z2232 99) 107)⟩,Z3446⟩,⟨⟨Z618,(R Z5466 u91 91),Z618,Z618⟩,⟨Z1358,Z6240,Z1358,Z1358⟩,⟨Z2499,(R (R Z7448 u28 28) u104 104),Z2499,Z2499⟩,(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4948 u117 117),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z807 u96 96),(R (R Z5643 u96 96) u117 117),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R Z1762 u100 100),(R Z6528 u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨Z2857,(R (R Z7759 u28 28) u104 104),Z2857,Z2857⟩⟩,⟨⟨(R u7 Z337 7),Z5224,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1013 84),(R Z5845 u124 124),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u99 (R u71 Z2021 71) 99),(R Z6840 u28 28),(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,(R u126 Z3200 126)⟩,⟨⟨(R Z515 u43 43),Z5377,(R Z515 u43 43),(R Z515 u43 43)⟩,⟨Z1184,(R Z6094 u116 116),Z1184,Z1184⟩,⟨(R u107 Z2272 107),Z7073,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3519⟩,⟨⟨(R Z649 u69 69),(R Z5494 u91 91),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z6300,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,⟨(R u121 Z2547 121),Z7513,(R u121 Z2547 121),(R u121 Z2547 121)⟩,(R Z4769 u91 91)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4973,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z5735,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1838 36),Z6572,(R u36 Z1838 36),(R u36 Z1838 36)⟩,⟨(R (R Z2925 u104 104) u116 116),(R Z7788 u104 104),(R (R Z2925 u104 104) u116 116),(R (R Z2925 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z392 1),Z5272,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1060,Z5958,Z1060,Z1060⟩,⟨(R u121 Z2117 121),Z6884,(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3319⟩,⟨⟨Z557,(R Z5410 u124 124),Z557,Z557⟩,⟨(R Z1232 u96 96),Z6136,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨(R Z2342 u110 110),Z7229,(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3696⟩,⟨⟨(R Z699 u94 94),(R Z5518 u96 96),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨Z1558,Z6356,Z1558,Z1558⟩,⟨Z2613,(R (R Z7592 u28 28) u104 104),Z2613,Z2613⟩,(R Z4803 u91 91)⟩⟩,⟨⟨⟨Z263,(R Z5019 u124 124),Z263,Z263⟩,⟨Z897,(R Z5770 u117 117),Z897,Z897⟩,⟨(R (R Z1920 u69 69) u117 117),(R Z6668 u116 116),(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u121 Z2952 121),(R (R Z7844 u104 104) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z452,Z5304,Z452,Z452⟩,⟨Z1106,(R Z5992 u28 28),Z1106,Z1106⟩,⟨Z2171,(R Z6922 u28 28),Z2171,Z2171⟩,Z3378⟩,⟨⟨Z586,(R (R Z5435 u91 91) u96 96),Z586,Z586⟩,⟨Z1288,Z6188,Z1288,Z1288⟩,⟨(R u107 Z2432 107),(R Z7310 u28 28),(R u107 Z2432 107),(R u107 Z2432 107)⟩,(R Z4307 u124 124)⟩,⟨⟨(R u71 Z733 71),(R Z5568 u117 117),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R Z6412 u28 28),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160)⟩,⟨(R u36 Z2672 36),Z7652,(R u36 Z2672 36),(R u36 Z2672 36)⟩,(R Z4857 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4898 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z779,(R (R Z5615 u96 96) u124 124),Z779,Z779⟩,⟨(R u36 Z1726 36),(R Z6486 u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R Z2821 u117 117),(R Z7733 u28 28),(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨(R u7 Z316 7),Z5202,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z947 84),(R Z5828 u117 117),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1975 u110 110),(R Z6746 u116 116),(R Z1975 u110 110),(R Z1975 u110 110)⟩,(R u63 (R u57 Z3029 57) 63)⟩,⟨⟨Z483,(R Z5338 u124 124),Z483,Z483⟩,⟨(R u71 Z1158 71),Z6052,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2242,(R Z7004 u104 104),Z2242,Z2242⟩,Z3471⟩,⟨⟨Z625,(R Z5470 u91 91),Z625,Z625⟩,⟨(R (R Z1363 u28 28) u155 155),(R Z6254 u28 28),(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,⟨(R (R Z2504 u104 104) u110 110),(R Z7452 u28 28),(R (R Z2504 u104 104) u110 110),(R (R Z2504 u104 104) u110 110)⟩,(R Z4687 u124 124)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z4953 u91 91) u96 96),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z811,(R (R (R Z5648 u96 96) u117 117) u124 124),Z811,Z811⟩,⟨(R u107 (R u99 Z1805 99) 107),(R Z6538 u28 28),(R u107 (R u99 Z1805 99) 107),(R u107 (R u99 Z1805 99) 107)⟩,⟨(R (R Z2875 u117 117) u127 127),(R Z7763 u28 28),(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u7 Z341 7),(R Z5237 u96 96),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5853 u117 117),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u36 Z2041 36),(R (R Z6846 u28 28) u116 116),(R u36 Z2041 36),(R u36 Z2041 36)⟩,(R u63 Z3228 63)⟩,⟨⟨(R Z519 u43 43),Z5390,(R Z519 u43 43),(R Z519 u43 43)⟩,⟨Z1202,Z6110,Z1202,Z1202⟩,⟨Z2295,(R Z7097 u28 28),Z2295,Z2295⟩,Z3545⟩,⟨⟨Z653,(R (R Z5499 u91 91) u117 117),Z653,Z653⟩,⟨Z1485,(R Z6312 u28 28),Z1485,Z1485⟩,⟨Z2576,Z7531,Z2576,Z2576⟩,Z4777⟩⟩,⟨⟨⟨Z141,(R Z4983 u96 96),Z141,Z141⟩,⟨(R u65 Z856 65),Z5740,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1883,Z6588,Z1883,Z1883⟩,⟨(R (R Z2929 u104 104) u116 116),(R Z7792 u116 116),(R (R Z2929 u104 104) u116 116),(R (R Z2929 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z415 65),Z5285,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1075 u69 69) u117 117),Z5966,(R (R Z1075 u69 69) u117 117),(R (R Z1075 u69 69) u117 117)⟩,⟨(R u121 (R u107 Z2125 107) 121),Z6888,(R u121 (R u107 Z2125 107) 121),(R u121 (R u107 Z2125 107) 121)⟩,Z3325⟩,⟨⟨Z573,(R (R Z5418 u91 91) u96 96),Z573,Z573⟩,⟨(R u57 Z1244 57),(R Z6152 u104 104),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2347,(R Z7253 u28 28),Z2347,Z2347⟩,Z3793⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z5540 u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1564,(R Z6364 u28 28),Z1564,Z1564⟩,⟨(R u99 Z2651 99),(R Z7596 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩,(R (R Z4811 u91 91) u124 124)⟩⟩,⟨⟨⟨Z270,Z5037,Z270,Z270⟩,⟨(R u84 Z903 84),(R Z5775 u117 117),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1924,(R (R Z6684 u104 104) u116 116),Z1924,Z1924⟩,(R u121 Z2956 121)⟩,⟨⟨Z459,(R Z5310 u124 124),Z459,Z459⟩,⟨(R Z1123 u94 94),(R Z6010 u104 104),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2186,Z6940,Z2186,Z2186⟩,Z3386⟩,⟨⟨Z590,(R (R (R Z5439 u91 91) u96 96) u117 117),Z590,Z590⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),Z6200,(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,⟨(R Z2451 u127 127),(R Z7353 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,(R (R Z4363 u91 91) u124 124)⟩,⟨⟨(R u71 Z742 71),Z5574,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1666 1),Z6434,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u36 Z2680 36),Z7659,(R u36 Z2680 36),(R u36 Z2680 36)⟩,Z4863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4932,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z785,(R Z5629 u96 96),Z785,Z785⟩,⟨Z1746,Z6500,Z1746,Z1746⟩,⟨(R u63 Z2830 63),(R (R Z7739 u28 28) u116 116),(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z5209 u91 91) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z998 84),(R (R Z5833 u117 117) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u7 Z1986 7),(R Z6762 u116 116),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R (R Z3092 u58 58) u64 64) u188 188)⟩,⟨⟨Z487,(R (R Z5348 u96 96) u117 117),Z487,Z487⟩,⟨(R u71 Z1167 71),Z6060,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u36 Z2256 36),(R Z7032 u116 116),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3489⟩,⟨⟨Z631,(R (R Z5484 u91 91) u117 117),Z631,Z631⟩,⟨(R u84 Z1434 84),Z6272,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u57 Z2512 57),Z7458,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z4734⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4961 u91 91),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u1 Z825 1),(R Z5713 u117 117),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u36 Z1830 36),(R Z6554 u28 28),(R u36 Z1830 36),(R u36 Z1830 36)⟩,⟨Z2885,(R (R Z7768 u28 28) u116 116),Z2885,Z2885⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z5245 u96 96) u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1025,(R (R Z5858 u117 117) u124 124),Z1025,Z1025⟩,⟨Z2054,Z6855,Z2054,Z2054⟩,(R (R (R u63 (R Z3232 u61 61) 63) u64 64) u191 191)⟩,⟨⟨(R (R Z540 u67 67) u91 91),(R Z5399 u117 117),(R (R Z540 u67 67) u91 91),(R (R Z540 u67 67) u91 91)⟩,⟨(R Z1207 u20 20),Z6120,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2313,Z7137,Z2313,Z2313⟩,Z3550⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z5504 u91 91) u117 117) u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨(R Z1496 u94 94),(R Z6332 u104 104),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R (R (R Z2586 u54 54) u58 58) u178 178),(R Z7562 u116 116),(R (R (R Z2586 u54 54) u58 58) u178 178),(R (R (R Z2586 u54 54) u58 58) u178 178)⟩,(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z4989 u96 96) u124 124),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z873,(R Z5747 u117 117),Z873,Z873⟩,⟨Z1894,Z6600,Z1894,Z1894⟩,⟨(R u57 Z2941 57),(R Z7803 u104 104),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u65 Z424 65),Z5292,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1082,Z5974,Z1082,Z1082⟩,⟨Z2145,Z6892,Z2145,Z2145⟩,Z3352⟩,⟨⟨Z577,(R Z5424 u91 91),Z577,Z577⟩,⟨(R u57 Z1251 57),(R Z6162 u116 116),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u63 Z2409 63),Z7257,(R u63 Z2409 63),(R u63 Z2409 63)⟩,Z3868⟩,⟨⟨(R u7 Z713 7),(R Z5547 u117 117),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R Z1601 u91 91) u96 96) u127 127),(R Z6384 u104 104),(R (R (R Z1601 u91 91) u96 96) u127 127),(R (R (R Z1601 u91 91) u96 96) u127 127)⟩,⟨Z2657,Z7622,Z2657,Z2657⟩,(R Z4828 u96 96)⟩⟩,⟨⟨⟨Z289,Z5042,Z289,Z289⟩,⟨Z907,Z5780,Z907,Z907⟩,⟨Z1937,(R Z6694 u116 116),Z1937,Z1937⟩,(R u121 Z2960 121)⟩,⟨⟨Z467,(R Z5319 u91 91),Z467,Z467⟩,⟨(R Z1128 u94 94),Z6020,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u107 (R u99 Z2220 99) 107),(R Z6972 u28 28),(R u107 (R u99 Z2220 99) 107),(R u107 (R u99 Z2220 99) 107)⟩,Z3413⟩,⟨⟨Z594,(R Z5456 u91 91),Z594,Z594⟩,⟨Z1328,Z6218,Z1328,Z1328⟩,⟨Z2463,(R Z7375 u116 116),Z2463,Z2463⟩,(R Z4413 u124 124)⟩,⟨⟨(R u71 Z749 71),(R Z5579 u124 124),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1692 65),(R Z6444 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2735,(R (R Z7692 u28 28) u104 104),Z2735,Z2735⟩,Z4880⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4937 u91 91),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z797,(R (R Z5636 u96 96) u124 124),Z797,Z797⟩,⟨Z1758,Z6518,Z1758,Z1758⟩,⟨(R u63 Z2839 63),(R Z7745 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R (R Z5218 u91 91) u117 117),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨(R u84 Z1004 84),Z5840,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u7 Z1997 7),(R Z6791 u116 116),(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨Z491,Z5368,Z491,Z491⟩,⟨(R u71 Z1174 71),Z6080,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u36 Z2260 36),(R Z7051 u116 116),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3501⟩,⟨⟨Z641,(R Z5489 u91 91),Z641,Z641⟩,⟨Z1459,(R Z6286 u116 116),Z1459,Z1459⟩,⟨(R u57 Z2525 57),(R Z7482 u104 104),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z4745⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4966 u96 96),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z5728 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u36 Z1834 36),(R (R Z6562 u28 28) u116 116),(R u36 Z1834 36),(R u36 Z1834 36)⟩,⟨(R (R (R Z2902 u54 54) u64 64) u184 184),(R Z7774 u116 116),(R (R (R Z2902 u54 54) u64 64) u184 184),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩⟩,⟨⟨(R u71 Z366 71),Z5263,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1047,(R Z5866 u124 124),Z1047,Z1047⟩,⟨(R u57 Z2093 57),(R Z6874 u104 104),(R u57 Z2093 57),(R u57 Z2093 57)⟩,(R u126 Z3304 126)⟩,⟨⟨Z550,(R Z5404 u117 117),Z550,Z550⟩,⟨(R u84 Z1220 84),Z6128,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z7192 u28 28),(R (R (R Z2320 u46 46) u61 61) u173 173),(R (R (R Z2320 u46 46) u61 61) u173 173)⟩,Z3663⟩,⟨⟨Z679,(R Z5514 u96 96),Z679,Z679⟩,⟨Z1553,(R Z6344 u116 116),Z1553,Z1553⟩,⟨(R Z2608 u116 116),(R Z7578 u28 28),(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z4796⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5015,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z891 84),(R Z5764 u117 117),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1899,(R Z6656 u104 104),Z1899,Z1899⟩,⟨(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R Z7810 u104 104) u116 116),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185),(R (R (R (R u57 Z2948 57) u58 58) u61 61) u185 185)⟩⟩,⟨⟨Z436,(R Z5296 u124 124),Z436,Z436⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z5984,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,⟨(R (R (R Z2161 u46 46) u58 58) u170 170),Z6897,(R (R (R Z2161 u46 46) u58 58) u170 170),(R (R (R Z2161 u46 46) u58 58) u170 170)⟩,Z3372⟩,⟨⟨Z581,(R Z5428 u91 91),Z581,Z581⟩,⟨(R u121 Z1271 121),Z6172,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2423 u43 43),(R (R Z7285 u104 104) u116 116),(R Z2423 u43 43),(R Z2423 u43 43)⟩,(R Z4115 u124 124)⟩,⟨⟨(R u7 Z720 7),(R Z5562 u117 117),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R (R Z1605 u91 91) u127 127),Z6400,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨Z2667,(R Z7643 u28 28),Z2667,Z2667⟩,Z4852⟩⟩,⟨⟨⟨Z293,(R Z5047 u117 117),Z293,Z293⟩,⟨Z915,(R Z5786 u124 124),Z915,Z915⟩,⟨(R (R (R Z1950 u46 46) u54 54) u166 166),Z6708,(R (R (R Z1950 u46 46) u54 54) u166 166),(R (R (R Z1950 u46 46) u54 54) u166 166)⟩,(R u121 Z2964 121)⟩,⟨⟨Z473,(R (R Z5323 u91 91) u117 117),Z473,Z473⟩,⟨(R u7 Z1137 7),Z6028,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u107 (R u99 Z2224 99) 107),(R Z6992 u28 28),(R u107 (R u99 Z2224 99) 107),(R u107 (R u99 Z2224 99) 107)⟩,Z3427⟩,⟨⟨Z599,(R (R Z5460 u91 91) u117 117),Z599,Z599⟩,⟨(R Z1339 u94 94),(R Z6228 u116 116),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R (R (R Z2478 u46 46) u64 64) u176 176),(R Z7442 u116 116),(R (R (R Z2478 u46 46) u64 64) u176 176),(R (R (R Z2478 u46 46) u64 64) u176 176)⟩,(R Z4547 u124 124)⟩,⟨⟨Z764,(R Z5598 u96 96),Z764,Z764⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z6456 u28 28),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R (R (R Z2743 u54 54) u61 61) u181 181),Z7697,(R (R (R Z2743 u54 54) u61 61) u181 181),(R (R (R Z2743 u54 54) u61 61) u181 181)⟩,(R Z4885 u117 117)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35380 ok35380)
