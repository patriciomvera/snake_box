import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1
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
private def s34536 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408255) (lf 96768432144426) (lf 57349)) (node (lf 125905692565667) (lf 981870486714155036) (lf 125905692565667) (lf 125905692565667)) (node (lf 98531217785703672605851654) (lf 105560230330426) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 132507191877809) (lf 1103496267847827476) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 94568470126724) (lf 125351037075463) (lf 94568470126724) (lf 94568470126724)) (node (lf 97318390243469) (lf 864785692092792876) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1080969471202066496) (lf 7449862223) (lf 7449862223)) (node (lf 2056381) (lf 16443015204) (lf 2056381) (lf 2056381))) (node (node (lf 30238247673875) (lf 9150395792063801491480) (lf 30238247673875) (lf 30238247673875)) (node (lf 1499191) (lf 98961147248692) (lf 1499191) (lf 1499191)) (node (lf 6107521051) (lf 1117012562409111628) (lf 6107521051) (lf 6107521051)) (node (lf 3244315) (lf 1130517869235929162) (lf 3244315) (lf 3244315))) (node (node (lf 846764701413228692) (lf 1116976278525526040) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 34638576148527) (lf 864791189114060854) (lf 34638576148527) (lf 34638576148527)) (node (lf 195719848296484) (lf 1080987063388291168) (lf 195719848296484) (lf 195719848296484)) (node (lf 3539273) (lf 855785094202769428) (lf 3539273) (lf 3539273)))) (node (node (node (lf 1335443) (lf 85767007469579) (lf 891817192172601406) (lf 1335443)) (node (lf 10847144907794593103878) (lf 8855401011470265925660) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535120453641) (lf 136347495530554) (lf 44535120453641) (lf 44535120453641)) (node (lf 2023669) (lf 1103496267982045206) (lf 2023669) (lf 2023669))) (node (node (lf 5435957257) (lf 131948912214023) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1008900880974053420) (lf 4228243495) (lf 4228243495)) (node (lf 6107603027) (lf 9150611986836148224064) (lf 6107603027) (lf 6107603027)) (node (lf 17248952545) (lf 16845684774) (lf 17248952545) (lf 17248952545))) (node (node (lf 18143619768341) (lf 83569997725720) (lf 18143619768341) (lf 18143619768341)) (node (lf 105015642841255) (lf 8855301945472603127860) (lf 105015642841255) (lf 105015642841255)) (node (lf 696349) (lf 981902372551442516) (lf 696349) (lf 696349)) (node (lf 3309863) (lf 828744803935240200) (lf 3309863) (lf 3309863))) (node (node (lf 35736342732825) (lf 7896017197248293535772) (lf 35736342732825) (lf 35736342732825)) (node (lf 106115691323553) (lf 963870381587398710) (lf 106115691323553) (lf 106115691323553)) (node (lf 135805726941351) (lf 1130491476527284232) (lf 135805726941351) (lf 135805726941351)) (node (lf 3408215) (lf 90170020102166) (lf 3408215) (lf 3408215)))) (node (node (node (lf 13221568645) (lf 98961684070411) (lf 1071971072872398928) (lf 13221568645)) (node (lf 12416491657) (lf 7084360466799689891884) (lf 12416491657) (lf 12416491657)) (node (lf 936859236700815496) (lf 1026943867054456890) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 2040053) (lf 1130517866014703642) (lf 2040053) (lf 2040053))) (node (node (lf 12013723795) (lf 702645110390882328) (lf 12013723795) (lf 12013723795)) (node (lf 132504104607917) (lf 8486466138791496826924) (lf 132504104607917) (lf 132504104607917)) (node (lf 1761367) (lf 963880277192114248) (lf 1761367) (lf 1761367)) (node (lf 3482023) (lf 1103496269726875696) (lf 3482023) (lf 3482023))) (node (node (lf 10268876937) (lf 8043681219631762702360) (lf 10268876937) (lf 10268876937)) (node (lf 136901614297241) (lf 1008905279020630068) (lf 136901614297241) (lf 136901614297241)) (node (lf 123160269373654) (lf 1117015860944044116) (lf 123160269373654) (lf 123160269373654)) (node (lf 3506485) (lf 114358336749576) (lf 3506485) (lf 3506485))) (node (node (lf 123708011454617) (lf 8486322014807327686684) (lf 123708011454617) (lf 123708011454617)) (node (lf 13356277955) (lf 8043744286519220420662) (lf 13356277955) (lf 13356277955)) (node (lf 16175177901) (lf 1130484879725854732) (lf 16175177901) (lf 16175177901)) (node (lf 3457383) (lf 855785094605422618) (lf 3457383) (lf 3457383)))) (node (node (node (lf 79791760533807327459983364) (lf 7114014727) (lf 114362497499206) (lf 79791760533807327459983364)) (node (lf 90068884532267570048622602) (lf 8043600165833586163756) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 5436448843) (lf 8265042170506912530496) (lf 5436448843) (lf 5436448843)) (node (lf 16712130743) (lf 1103496268653133856) (lf 16712130743) (lf 16712130743))) (node (node (lf 83418980732527781374738436) (lf 8412490000317058220056) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12282388627) (lf 9150620983040286703660) (lf 12282388627) (lf 12282388627)) (node (lf 16711868617) (lf 126450682986572) (lf 16711868617) (lf 16711868617)) (node (lf 3244303) (lf 1130512370872401982) (lf 3244303) (lf 3244303))) (node (node (lf 119857237680274) (lf 83569997938712) (lf 119857237680274) (lf 119857237680274)) (node (lf 1414164371814563866) (lf 8855464075059188760628) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6778806339) (lf 1117010363385987158) (lf 6778806339) (lf 6778806339)) (node (lf 3375425) (lf 1071957875780075532) (lf 3375425) (lf 3375425))) (node (node (lf 15235113123) (lf 864776895999770652) (lf 15235113123) (lf 15235113123)) (node (lf 55531042086981) (lf 8855464076158700388406) (lf 55531042086981) (lf 55531042086981)) (node (lf 7449927759) (lf 16442818572) (lf 7449927759) (lf 7449927759)) (node (lf 3473779) (lf 828755800930730020) (lf 3473779) (lf 3473779))))) (node (node (node (node (lf 548869) (lf 3539327) (lf 12349423658) (lf 548869)) (node (lf 12148056197) (lf 85769021128732) (lf 12148056197) (lf 12148056197)) (node (lf 118210990497987) (lf 109956800512058) (lf 118210990497987) (lf 118210990497987)) (node (lf 1153054011731837104) (lf 1130534358286712852) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 94568470126724) (lf 131948912148487) (lf 94568470126724) (lf 94568470126724)) (node (lf 8707709976289488486564) (lf 864785693569187884) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843418185) (lf 963875880487796800) (lf 62127843418185) (lf 62127843418185)) (node (lf 2007277) (lf 1130500274633703462) (lf 2007277) (lf 2007277))) (node (node (lf 10256632912558071889926) (lf 819738700165857304) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 65425170161687) (lf 1026919677798334516) (lf 65425170161687) (lf 65425170161687)) (node (lf 1126021967331868874) (lf 1080987063388209228) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3211553) (lf 1130534361910591562) (lf 3211553) (lf 3211553))) (node (node (lf 1319067) (lf 7379472334386467536924) (lf 1319067) (lf 1319067)) (node (lf 11732417495893935570990) (lf 8265006136212335362102) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 1099008066820260004) (lf 9150621013826612281444) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3342667) (lf 12349243412) (lf 3342667) (lf 3342667)))) (node (node (node (lf 1089541) (lf 900814488306286599) (lf 1071961177267748926) (lf 1089541)) (node (lf 12282290339) (lf 9150566931048665137180) (lf 12282290339) (lf 12282290339)) (node (lf 1477224663142154248) (lf 125351037141050) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 2007219) (lf 16845553686) (lf 2007219) (lf 2007219))) (node (node (lf 1204243) (lf 1035953265466703879) (lf 1204243) (lf 1204243)) (node (lf 35737416622125) (lf 1080958476085723180) (lf 35737416622125) (lf 35737416622125)) (node (lf 5839151123) (lf 1080969471202246720) (lf 5839151123) (lf 5839151123)) (node (lf 3162371) (lf 1130507971483648042) (lf 3162371) (lf 3162371))) (node (node (lf 1261025489527685140) (lf 864774696439644184) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 9076653869361651925142) (lf 8412616116499787612212) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332690034775) (lf 1080981565829988436) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244331) (lf 7453205256490795139080) (lf 3244331) (lf 3244331))) (node (node (lf 10625756950164750401552) (lf 8486313007608072929308) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 7121298999747529801888) (lf 1035927976699068470) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1108016365720846502) (lf 1130496974085505032) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3211615) (lf 882806692101259286) (lf 3211615) (lf 3211615)))) (node (node (node (lf 11074183301) (lf 100061195714571) (lf 107764890763326) (lf 11074183301)) (node (lf 96768164659336) (lf 7896017206044386557996) (lf 96768164659336) (lf 96768164659336)) (node (lf 58829979623499) (lf 1080989262411497530) (lf 58829979623499) (lf 58829979623499)) (node (lf 991351) (lf 1103472079396962336) (lf 991351) (lf 991351))) (node (node (lf 7748434236364146507923) (lf 8486204919017992585240) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691421747) (lf 8265123224305089069100) (lf 3691421747) (lf 3691421747)) (node (lf 12618104422856248672326) (lf 1035937872303784008) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3178761) (lf 1130534360165761072) (lf 3178761) (lf 3178761))) (node (node (lf 12416458905) (lf 963853888912982040) (lf 12416458905) (lf 12416458905)) (node (lf 12416622745) (lf 1080962874132299828) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 1117018059967332436) (lf 53332689952801) (lf 53332689952801)) (node (lf 3424567) (lf 828744804203675660) (lf 3424567) (lf 3424567))) (node (node (lf 2885984291) (lf 864776894657544220) (lf 2885984291) (lf 2885984291)) (node (lf 13624729795) (lf 8855401025763917086774) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 1130491476795719692) (lf 62129856929895) (lf 62129856929895)) (node (lf 3457387) (lf 107762474844186) (lf 3457387) (lf 3457387)))) (node (node (node (lf 13490004101) (lf 105558753935371) (lf 122059347443786) (lf 13490004101)) (node (lf 1409195) (lf 9150404810258172526636) (lf 1409195) (lf 1409195)) (node (lf 5436448837) (lf 1008911876090331200) (lf 5436448837) (lf 5436448837)) (node (lf 1117028512710705334) (lf 16845635616) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 99516339626131) (lf 6715425574329711493144) (lf 99516339626131) (lf 99516339626131)) (node (lf 169328347856932) (lf 819754092120686644) (lf 169328347856932) (lf 169328347856932)) (node (lf 16711950489) (lf 981902372551442508) (lf 16711950489) (lf 16711950489)) (node (lf 3178773) (lf 16443228222) (lf 3178773) (lf 3178773))) (node (node (lf 2214830107) (lf 8412679151501408124952) (lf 2214830107) (lf 2214830107)) (node (lf 12953559197) (lf 900819985864540214) (lf 12953559197) (lf 12953559197)) (node (lf 7181459523) (lf 1026940568922259546) (lf 7181459523) (lf 7181459523)) (node (lf 3522881) (lf 122055186694156) (lf 3522881) (lf 3522881))) (node (node (lf 55528894275619) (lf 864776897476165660) (lf 55528894275619) (lf 55528894275619)) (node (lf 125907571875973) (lf 9150620988537844842550) (lf 125907571875973) (lf 125907571875973)) (node (lf 16108085478) (lf 1130488178797658132) (lf 16108085478) (lf 16108085478)) (node (lf 3375481) (lf 855785095276511268) (lf 3375481) (lf 3375481))))) (node (node (node (node (lf 548875) (lf 83568521052171) (lf 8781505956480817807402) (lf 548875)) (node (lf 125905692565637) (lf 981870486714220572) (lf 125905692565637) (lf 125905692565637)) (node (lf 117661167575234) (lf 5637767226) (lf 117661167575234) (lf 117661167575234)) (node (lf 1153054011597390000) (lf 1103473178237517846) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 647175) (lf 117653516222471) (lf 647175) (lf 647175)) (node (lf 8707709976289488437388) (lf 900814489111822380) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 101553901350691461298454544) (lf 981890278997311552) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7449862207) (lf 1103489671985922086) (lf 7449862207) (lf 7449862207))) (node (node (lf 10256777044238822162438) (lf 819738702179123224) (lf 10256777044238822162438) (lf 10256777044238822162438)) (node (lf 11437512784544503578646) (lf 864790089602433076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 794715) (lf 1080989262411497548) (lf 794715) (lf 794715)) (node (lf 3195173) (lf 16443490398) (lf 3195173) (lf 3195173))) (node (node (lf 1269911) (lf 8855211860285916020764) (lf 1269911) (lf 1269911)) (node (lf 35738356162593) (lf 8855301946572114755638) (lf 35738356162593) (lf 35738356162593)) (node (lf 1892455) (lf 1080990361923174502) (lf 1892455) (lf 1892455)) (node (lf 3342673) (lf 108861583835156) (lf 3342673) (lf 3342673)))) (node (node (node (lf 4630585349) (lf 963864884028997639) (lf 13154844740) (lf 4630585349)) (node (lf 11879637157) (lf 1026906484061798428) (lf 11879637157) (lf 11879637157)) (node (lf 110514274869385) (lf 136347495596090) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023603) (lf 1130494776270176282) (lf 2023603) (lf 2023603))) (node (node (lf 1812127763) (lf 131948912394251) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672337) (lf 1008900880974118956) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134467) (lf 963880277192048712) (lf 14430134467) (lf 14430134467)) (node (lf 3227907) (lf 1130525563669954602) (lf 3227907) (lf 3227907))) (node (node (lf 101715094462613) (lf 8265006119719660945432) (lf 101715094462613) (lf 101715094462613)) (node (lf 106115288719541) (lf 1008905279020564532) (lf 106115288719541) (lf 106115288719541)) (node (lf 6376087639) (lf 1035947767908483156) (lf 6376087639) (lf 6376087639)) (node (lf 3211569) (lf 891813890416492552) (lf 3211569) (lf 3211569))) (node (node (lf 12953329821) (lf 819740897981153308) (lf 12953329821) (lf 12953329821)) (node (lf 9445602264933327044768) (lf 963870381587464246) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 9076870067985174806694) (lf 1103489669972656136) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3375461) (lf 1071957876451164182) (lf 3375461) (lf 3375461)))) (node (node (node (lf 73735) (lf 105557411708935) (lf 130854635290686) (lf 73735)) (node (lf 1400875) (lf 8855247897879028072492) (lf 1400875) (lf 1400875)) (node (lf 99740291233317385855918090) (lf 1117019159478976570) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974951) (lf 1130496975696117792) (lf 974951) (lf 974951))) (node (node (lf 46732801122323) (lf 6641602569237720039448) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405347) (lf 8412724198492798189612) (lf 3691405347) (lf 3691405347)) (node (lf 14967038151) (lf 9150611991234194735176) (lf 14967038151) (lf 14967038151)) (node (lf 3326217) (lf 138001998348358) (lf 3326217) (lf 3326217))) (node (node (lf 50031738724379) (lf 1035911484024651800) (lf 50031738724379) (lf 50031738724379)) (node (lf 16711688377) (lf 9150548929844295155764) (lf 16711688377) (lf 16711688377)) (node (lf 15101321377) (lf 131948912394324) (lf 15101321377) (lf 15101321377)) (node (lf 3391803) (lf 90169349013516) (lf 3391803) (lf 3391803))) (node (node (lf 3422871587) (lf 981870486714007580) (lf 3422871587) (lf 3422871587)) (node (lf 15235375299) (lf 8486484158687564480566) (lf 15235375299) (lf 15235375299)) (node (lf 62129856897103) (lf 1130496974353940492) (lf 62129856897103) (lf 62129856897103)) (node (lf 3375473) (lf 891813892027105312) (lf 3375473) (lf 3375473)))) (node (node (node (lf 221195) (lf 109956263641099) (lf 221195) (lf 221195)) (node (lf 26941055131685) (lf 94563637608492) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1080969471202000960) (lf 5436465223) (lf 5436465223)) (node (lf 25233924214) (lf 1130500274499485732) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339626117) (lf 810731500911099928) (lf 99516339626117) (lf 99516339626117)) (node (lf 101716973740181) (lf 819754093865517108) (lf 101716973740181) (lf 101716973740181)) (node (lf 136353804779672) (lf 117654858416204) (lf 136353804779672) (lf 136353804779672)) (node (lf 3227927) (lf 16443277380) (lf 3227927) (lf 3227927))) (node (node (lf 2214830101) (lf 8486484142194890063896) (lf 2214830101) (lf 2214830101)) (node (lf 864795044384964764) (lf 981884780365168694) (lf 864795044384964764) (lf 864795044384964764)) (node (lf 15369789603) (lf 8855473103149164445786) (lf 15369789603) (lf 15369789603)) (node (lf 3162439) (lf 82473304375316) (lf 3162439) (lf 3162439))) (node (node (lf 55528894275589) (lf 900805693018800156) (lf 55528894275589) (lf 55528894275589)) (node (lf 125357547602052) (lf 900825483422728250) (lf 125357547602052) (lf 125357547602052)) (node (lf 1958118) (lf 1103473178103300116) (lf 1958118) (lf 1958118)) (node (lf 3473785) (lf 122056797306916) (lf 3473785) (lf 3473785))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1116976278524854283) (lf 12349472816) (lf 77978150488493595035746308)) (node (lf 56628003266595) (lf 85769021194268) (lf 56628003266595) (lf 56628003266595)) (node (lf 126458200121538) (lf 125351037075514) (lf 126458200121538) (lf 126458200121538)) (node (lf 811091) (lf 138001058545686) (lf 811091) (lf 811091))) (node (node (lf 3288473613) (lf 125351037141003) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 9150485875051465343020) (lf 7449485359) (lf 7449485359)) (node (lf 16107839688) (lf 8855446067257749012544) (lf 16107839688) (lf 16107839688)) (node (lf 210014103650366) (lf 1130517866820010022) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 12282159251) (lf 83567984459800) (lf 12282159251) (lf 12282159251)) (node (lf 105015777091751) (lf 8265006135112823734324) (lf 105015777091751) (lf 105015777091751)) (node (lf 794709) (lf 1117019159478976588) (lf 794709) (lf 794709)) (node (lf 3162407) (lf 16846274670) (lf 3162407) (lf 3162407))) (node (node (lf 1826967) (lf 7084360458003596869660) (lf 1826967) (lf 1826967)) (node (lf 175926222913568) (lf 8043681236124437119030) (lf 175926222913568) (lf 175926222913568)) (node (lf 13208400242012121219142) (lf 1130480481410842632) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3473749) (lf 122055723565076) (lf 3473749) (lf 3473749)))) (node (node (node (lf 4630814725) (lf 900818886352863239) (lf 13289062470) (lf 4630814725)) (node (lf 11879637129) (lf 1116978477548781596) (lf 11879637129) (lf 11879637129)) (node (lf 14027399365) (lf 1008926169741606970) (lf 14027399365) (lf 14027399365)) (node (lf 1859795) (lf 1130507970409906202) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 702645108646051864) (lf 10134659219) (lf 10134659219)) (node (lf 91882494649641645491191824) (lf 1080958476085788716) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 5704933397) (lf 1035937872303718472) (lf 5704933397) (lf 5704933397)) (node (lf 3293443) (lf 138001058758704) (lf 3293443) (lf 3293443))) (node (node (lf 12416393367) (lf 8855301930079440338968) (lf 12416393367) (lf 12416393367)) (node (lf 106115288719513) (lf 1080962874132234292) (lf 106115288719513) (lf 106115288719513)) (node (lf 123710025195735) (lf 1026943867054456916) (lf 123710025195735) (lf 123710025195735)) (node (lf 3375413) (lf 104462731952136) (lf 3375413) (lf 3375413))) (node (node (lf 15101075617) (lf 819740899725983772) (lf 15101075617) (lf 15101075617)) (node (lf 5033730115) (lf 1035927976699134006) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098538) (lf 1130525561388253192) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3506533) (lf 108861718052886) (lf 3506533) (lf 3506533)))) (node (node (node (lf 1122313) (lf 5100748811) (lf 8781587035567761784900) (lf 1122313)) (node (lf 58827831894059) (lf 7379517379178834346028) (lf 58827831894059) (lf 58827831894059)) (node (lf 1786059) (lf 900825483691229248) (lf 1786059) (lf 1786059)) (node (lf 7986798647) (lf 1103489671583268896) (lf 7986798647) (lf 7986798647))) (node (node (lf 46732801155093) (lf 7379472332187444281368) (lf 46732801155093) (lf 46732801155093)) (node (lf 12282405043) (lf 8855464070661142249516) (lf 12282405043) (lf 12282405043)) (node (lf 9076798001593970114710) (lf 117653516222540) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3260685) (lf 2007224) (lf 3260685) (lf 3260685))) (node (node (lf 10404369013426299748362) (lf 963853888913047576) (lf 10404369013426299748362) (lf 10404369013426299748362)) (node (lf 34638576050203) (lf 8855419039062914973748) (lf 34638576050203) (lf 34638576050203)) (node (lf 1153045214564843680) (lf 981902373625217110) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3244351) (lf 96766418878476) (lf 3244351) (lf 3244351))) (node (node (lf 11476967587) (lf 85769020981276) (lf 11476967587) (lf 11476967587)) (node (lf 55531042021443) (lf 1008906379203444790) (lf 55531042021443) (lf 55531042021443)) (node (lf 61030076833871) (lf 1103486371706159116) (lf 61030076833871) (lf 61030076833871)) (node (lf 3482023) (lf 108862389141536) (lf 3482023) (lf 3482023)))) (node (node (node (lf 80999653353768227677749252) (lf 5637767179) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 97318390292645) (lf 1080958476085575724) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989323) (lf 1008911876090396736) (lf 6375989323) (lf 6375989323)) (node (lf 1153058410315284664) (lf 1130511269615927332) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 810731505810817156) (lf 8412526029114077249560) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 9002857885867424759956) (lf 819754095341912116) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 6376087627) (lf 1026940568519524428) (lf 6376087627) (lf 6376087627)) (node (lf 3424537) (lf 1130525565549002822) (lf 3424537) (lf 3424537))) (node (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 4362592315) (lf 100062672142390) (lf 4362592315) (lf 4362592315)) (node (lf 1876069) (lf 1026943867457142880) (lf 1876069) (lf 1876069)) (node (lf 3293511) (lf 6493992585651732906004) (lf 3293511) (lf 3293511))) (node (node (lf 11611185315) (lf 8486403079600620503068) (lf 11611185315) (lf 11611185315)) (node (lf 56630151028807) (lf 981890277923356730) (lf 56630151028807) (lf 56630151028807)) (node (lf 202317723713584) (lf 134702523645972) (lf 202317723713584) (lf 202317723713584)) (node (lf 3219847) (lf 104464745218086) (lf 3219847) (lf 3219847)))))) (node (node (node (node (node (lf 90117) (lf 3441023) (lf 855785095679164458) (lf 90117)) (node (lf 12148121765) (lf 1008892084881031196) (lf 12148121765) (lf 12148121765)) (node (lf 98531217821732469624815622) (lf 1080969471201902650) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 132507057660081) (lf 1130525562193559572) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10470137988) (lf 125351037075467) (lf 10470137988) (lf 10470137988)) (node (lf 130304007577741) (lf 7896071249239915102252) (lf 130304007577741) (lf 130304007577741)) (node (lf 1712209) (lf 1116998268757901376) (lf 1712209) (lf 1712209)) (node (lf 2105589) (lf 16845668388) (lf 2105589) (lf 2105589))) (node (node (lf 47830433718291) (lf 819738698957897752) (lf 47830433718291) (lf 47830433718291)) (node (lf 34638307680279) (lf 98961684119604) (lf 34638307680279) (lf 34638307680279)) (node (lf 52232909905947) (lf 1026943867054456908) (lf 52232909905947) (lf 52232909905947)) (node (lf 3277083) (lf 1130525565817438282) (lf 3277083) (lf 3277083))) (node (node (lf 846764701413228684) (lf 9150666008041444212760) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4228341815) (lf 864791189650931766) (lf 4228341815) (lf 4228341815)) (node (lf 130307497681093) (lf 9150666047623862812768) (lf 130307497681093) (lf 130307497681093)) (node (lf 3195211) (lf 882806691967041556) (lf 3195211) (lf 3195211)))) (node (node (node (lf 1597587) (lf 85767544340487) (lf 909831590682116158) (lf 1597587)) (node (lf 10847144912192639614982) (lf 8265123215508996046876) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 44535120437257) (lf 117653516222522) (lf 44535120437257) (lf 44535120437257)) (node (lf 2056437) (lf 1130517865746268182) (lf 2056437) (lf 2056437))) (node (node (lf 3288604689) (lf 131948912214027) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 1026915279751970860) (lf 7449468967) (lf 7449468967)) (node (lf 5704933395) (lf 1035933474525855808) (lf 5704933395) (lf 5704933395)) (node (lf 17248952513) (lf 1130534359494672422) (lf 17248952513) (lf 17248952513))) (node (node (lf 13745439023113) (lf 1080947480969297944) (lf 13745439023113) (lf 13745439023113)) (node (lf 105015642742935) (lf 900818886621462580) (lf 105015642742935) (lf 105015642742935)) (node (lf 630813) (lf 1026938369496236116) (lf 630813) (lf 630813)) (node (lf 3326247) (lf 82472499068936) (lf 3326247) (lf 3326247))) (node (node (lf 35736342700049) (lf 8043591149838238384156) (lf 35736342700049) (lf 35736342700049)) (node (lf 141300197744817) (lf 981884780365316150) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143297191) (lf 1103472077786349576) (lf 131407143297191) (lf 131407143297191)) (node (lf 3424599) (lf 828755799991205910) (lf 3424599) (lf 3424599)))) (node (node (node (lf 10000375941) (lf 864791188308672519) (lf 14899675230) (lf 10000375941)) (node (lf 12416589961) (lf 7379508371979579588652) (lf 12416589961) (lf 12416589961)) (node (lf 1663051) (lf 1080987063388209210) (lf 1663051) (lf 1663051)) (node (lf 2007269) (lf 1130525562596212762) (lf 2007269) (lf 2007269))) (node (node (lf 14161207443) (lf 7895909108658213191704) (lf 14161207443) (lf 14161207443)) (node (lf 16174817457) (lf 963864885371519020) (lf 16174817457) (lf 16174817457)) (node (lf 52232641470535) (lf 981894675970031688) (lf 52232641470535) (lf 52232641470535)) (node (lf 3514795) (lf 1130525564072607792) (lf 3514795) (lf 3514795))) (node (node (lf 12416393365) (lf 8412616101106624823320) (lf 12416393365) (lf 12416393365)) (node (lf 12953526453) (lf 1026919677798547508) (lf 12953526453) (lf 12953526453)) (node (lf 1843297) (lf 1035953265466703956) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 122054918258696) (lf 3522869) (lf 3522869))) (node (node (lf 1008911880453062808) (lf 819740901202378780) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 13624713411) (lf 8412679167994082541622) (lf 13624713411) (lf 13624713411)) (node (lf 15906676909) (lf 1103464381473275916) (lf 15906676909) (lf 15906676909)) (node (lf 3359083) (lf 999900282681540634) (lf 3359083) (lf 3359083)))) (node (node (node (lf 9740205138888510980100) (lf 7114014731) (lf 8781650087062056714310) (lf 9740205138888510980100)) (node (lf 90068884532267569981440010) (lf 8486322023603420708908) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 44535388921869) (lf 105558754033728) (lf 44535388921869) (lf 44535388921869)) (node (lf 16577781975) (lf 1130517866417356832) (lf 16577781975) (lf 16577781975))) (node (node (lf 83418980840616371454885892) (lf 8486276976612030644248) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 819754100241744018) (lf 1080958476085968940) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 14430052505) (lf 7114227788) (lf 14430052505) (lf 14430052505)) (node (lf 3260687) (lf 1130514569895690302) (lf 3260687) (lf 3260687))) (node (node (lf 1286173) (lf 1080947480969510936) (lf 1286173) (lf 1286173)) (node (lf 1414162721943142426) (lf 8855473082258443518004) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6778806307) (lf 9150666042126304673878) (lf 6778806307) (lf 6778806307)) (node (lf 3408193) (lf 104463000387596) (lf 3408193) (lf 3408193))) (node (node (lf 8338730055520019054755) (lf 8043645193033766928412) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 55531042021381) (lf 9150611981338590085174) (lf 55531042021381) (lf 55531042021381)) (node (lf 7449927727) (lf 1130534357749841932) (lf 7449927727) (lf 7449927727)) (node (lf 3506547) (lf 93469494558756) (lf 3506547) (lf 3506547))))) (node (node (node (node (lf 286727) (lf 83567984181255) (lf 1071957877793341482) (lf 286727)) (node (lf 15369412773) (lf 1080949679992700956) (lf 15369412773) (lf 15369412773)) (node (lf 127007083520195) (lf 981894675969933370) (lf 127007083520195) (lf 127007083520195)) (node (lf 1085498367919390896) (lf 1130488178931875862) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 139271) (lf 131948912148491) (lf 139271) (lf 139271)) (node (lf 8707655931444491223180) (lf 8855301941074556616748) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 62128917192777) (lf 8855401031261475225664) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007229) (lf 138001058676774) (lf 2007229) (lf 2007229))) (node (node (lf 10256777027746147745798) (lf 819738700702728216) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 65424633159703) (lf 98963160514612) (lf 65424633159703) (lf 65424633159703)) (node (lf 1126021967331868826) (lf 1117015860944044108) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3244321) (lf 1130525566220091472) (lf 3244321) (lf 3244321))) (node (node (lf 1319063) (lf 774704902915325980) (lf 1319063) (lf 1319063)) (node (lf 12953575607) (lf 8412580088802280210486) (lf 12953575607) (lf 12953575607)) (node (lf 1099004218327990436) (lf 1080989262411546724) (lf 1099004218327990436) (lf 1099004218327990436)) (node (lf 3391821) (lf 7453340371076686266388) (lf 3391821) (lf 3391821)))) (node (node (node (lf 872488965) (lf 94563100622859) (lf 891820490707484740) (lf 872488965)) (node (lf 15503515811) (lf 8412724189696705167388) (lf 15503515811) (lf 15503515811)) (node (lf 1477224663142137864) (lf 126450682986554) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 2056439) (lf 1130534358420930582) (lf 2056439) (lf 2056439))) (node (node (lf 1543675923) (lf 1080989262411497483) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 1116987273641558060) (lf 62126769446959) (lf 62126769446959)) (node (lf 6107586627) (lf 1116998268758081600) (lf 6107586627) (lf 6107586627)) (node (lf 3187075) (lf 1130512369530224682) (lf 3187075) (lf 3187075))) (node (node (lf 1261021641035644936) (lf 864774696976515096) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 9076626847213796245654) (lf 98961684267060) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6510338139) (lf 1117010363385823316) (lf 6510338139) (lf 6510338139)) (node (lf 3260715) (lf 87970057289736) (lf 3260715) (lf 3260715))) (node (node (lf 10625756967207516209168) (lf 810733701947621404) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 9445602264933595545776) (lf 100062672289846) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1071983720075411622) (lf 1130500272620437512) (lf 1071983720075411622) (lf 1071983720075411622)) (node (lf 3277151) (lf 891813891356016662) (lf 3277151) (lf 3277151)))) (node (node (node (lf 13221666949) (lf 1026920777309929479) (lf 108864402407486) (lf 13221666949)) (node (lf 101166211170440) (lf 8043591158634331406380) (lf 101166211170440) (lf 101166211170440)) (node (lf 58829979639883) (lf 1117018059967332410) (lf 58829979639883) (lf 58829979639883)) (node (lf 8121147495) (lf 1130493677161185312) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 702645111867277336) (lf 1220629) (lf 1220629)) (node (lf 3959857203) (lf 8412697176895033917484) (lf 3959857203) (lf 3959857203)) (node (lf 12618104422856248672278) (lf 109958277005384) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3211529) (lf 134702926594110) (lf 3211529) (lf 3211529))) (node (node (lf 12416393353) (lf 981868287690899480) (lf 12416393353) (lf 12416393353)) (node (lf 16711622837) (lf 1116991671688134708) (lf 16711622837) (lf 16711622837)) (node (lf 6510223393) (lf 126450951569492) (lf 6510223393) (lf 6510223393)) (node (lf 3473719) (lf 82472767504396) (lf 3473719) (lf 3473719))) (node (node (lf 3422855203) (lf 900805692213379100) (lf 3422855203) (lf 3422855203)) (node (lf 14161600707) (lf 9150548930943806783542) (lf 14161600707) (lf 14161600707)) (node (lf 7584211051) (lf 1130493675819008012) (lf 7584211051) (lf 7584211051)) (node (lf 3285391) (lf 114359544709146) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13490135177) (lf 105560230330375) (lf 130855440597066) (lf 13490135177)) (node (lf 11544125602) (lf 864785690750566444) (lf 11544125602) (lf 11544125602)) (node (lf 44535388872717) (lf 1026926274868248640) (lf 44535388872717) (lf 44535388872717)) (node (lf 2039929) (lf 1130534359092019232) (lf 2039929) (lf 2039929))) (node (node (lf 86321931657349) (lf 810731499703140376) (lf 86321931657349) (lf 86321931657349)) (node (lf 169328347856916) (lf 7084369478396991160372) (lf 169328347856916) (lf 169328347856916)) (node (lf 136354475983048) (lf 1008923970718318668) (lf 136354475983048) (lf 136354475983048)) (node (lf 3195157) (lf 16845881406) (lf 3195157) (lf 3195157))) (node (node (lf 15944730714125) (lf 8486466127796380549144) (lf 15944730714125) (lf 15944730714125)) (node (lf 12685058221) (lf 100060658876470) (lf 12685058221) (lf 12685058221)) (node (lf 7181459491) (lf 8855464095949909688410) (lf 7181459491) (lf 7181459491)) (node (lf 3547567) (lf 828744804740546580) (lf 3547567) (lf 3547567))) (node (node (lf 29140078338053) (lf 8855301932278463594524) (lf 29140078338053) (lf 29140078338053)) (node (lf 125357748953282) (lf 1080963973644107830) (lf 125357748953282) (lf 125357748953282)) (node (lf 16108085478) (lf 1103469879568367636) (lf 16108085478) (lf 16108085478)) (node (lf 3408249) (lf 12349374500) (lf 3408249) (lf 3408249))))) (node (node (node (node (lf 286739) (lf 963853888912556043) (lf 107763548586026) (lf 286739)) (node (lf 125906229436549) (lf 1008892084881096732) (lf 125906229436549) (lf 125906229436549)) (node (lf 126457260597442) (lf 117653516156986) (lf 126457260597442) (lf 126457260597442)) (node (lf 974947) (lf 1130494776001740822) (lf 974947) (lf 974947))) (node (node (lf 9961593105863934033926) (lf 117653516222475) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 3288719403) (lf 8043681230626878980140) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353737) (lf 8855419045659984740416) (lf 132506252353737) (lf 132506252353737)) (node (lf 210014640652382) (lf 1130512369261789222) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 12282175639) (lf 8855256894083166552088) (lf 12282175639) (lf 12282175639)) (node (lf 11437512780695877238806) (lf 864790090139303988) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 745557) (lf 1117018059967332428) (lf 745557) (lf 745557)) (node (lf 3227941) (lf 16846143582) (lf 3227941) (lf 3227941))) (node (node (lf 1564827) (lf 9150359765465805717532) (lf 1564827) (lf 1564827)) (node (lf 175926223028272) (lf 9150449851752004452406) (lf 175926223028272) (lf 175926223028272)) (node (lf 61029808365607) (lf 1117019159479009382) (lf 61029808365607) (lf 61029808365607)) (node (lf 3277139) (lf 8191264177221939052564) (lf 3277139) (lf 3277139)))) (node (node (node (lf 1409392645) (lf 981879282806915079) (lf 1071964475802632260) (lf 1409392645)) (node (lf 12416508069) (lf 8855473069064303984668) (lf 12416508069) (lf 12416508069)) (node (lf 14027399367) (lf 981902372551442490) (lf 14027399367) (lf 14027399367)) (node (lf 2056419) (lf 1130496975293464602) (lf 2056419) (lf 2056419))) (node (node (lf 3422740499) (lf 6346382606463792283672) (lf 3422740499) (lf 3422740499)) (node (lf 62126769446929) (lf 1026915279752036396) (lf 62126769446929) (lf 62126769446929)) (node (lf 14698569923) (lf 981894675969966152) (lf 14698569923) (lf 14698569923)) (node (lf 3252619) (lf 16443064362) (lf 3252619) (lf 3252619))) (node (node (lf 10268893333) (lf 8412580072309605793816) (lf 10268893333) (lf 10268893333)) (node (lf 12416639157) (lf 1026919677798481972) (lf 12416639157) (lf 12416639157)) (node (lf 6376087631) (lf 119853881704532) (lf 6376087631) (lf 6376087631)) (node (lf 3244337) (lf 936849886690279432) (lf 3244337) (lf 3244337))) (node (node (lf 15100813469) (lf 7084369465202851627036) (lf 15100813469) (lf 15100813469)) (node (lf 9445602263833815416992) (lf 981884780365381686) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61030076801067) (lf 1130512367248523272) (lf 61030076801067) (lf 61030076801067)) (node (lf 3391845) (lf 7231979443291280621590) (lf 3391845) (lf 3391845)))) (node (node (node (lf 188423) (lf 105557411708939) (lf 108864805060676) (lf 188423)) (node (lf 32438747504683) (lf 9150395803058917769260) (lf 32438747504683) (lf 32438747504683)) (node (lf 99740291233317385788735498) (lf 131948912394298) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 974935) (lf 1130500274231050272) (lf 974935) (lf 974935))) (node (node (lf 29139004497941) (lf 6715389545532692463640) (lf 29139004497941) (lf 29139004497941)) (node (lf 3691405331) (lf 1008900881645305900) (lf 3691405331) (lf 3691405331)) (node (lf 16577716439) (lf 1035937872572366920) (lf 16577716439) (lf 16577716439)) (node (lf 3178765) (lf 138002266783818) (lf 3178765) (lf 3178765))) (node (node (lf 50031738707987) (lf 83569997873176) (lf 50031738707987) (lf 50031738707987)) (node (lf 16711622809) (lf 8265123228703135580212) (lf 16711622809) (lf 16711622809)) (node (lf 17248821457) (lf 136347495776340) (lf 17248821457) (lf 17248821457)) (node (lf 3440955) (lf 828755799320117260) (lf 3440955) (lf 3440955))) (node (node (lf 6644097059) (lf 1008892084880883740) (lf 6644097059) (lf 6644097059)) (node (lf 8338874188302428700867) (lf 981884781439172662) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 7584211023) (lf 1130500272888872972) (lf 7584211023) (lf 7584211023)) (node (lf 3408241) (lf 12349341728) (lf 3408241) (lf 3408241)))) (node (node (node (lf 352267) (lf 109956800512007) (lf 352267) (lf 352267)) (node (lf 26941055131661) (lf 981879282807029804) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1116998268757835840) (lf 6376005711) (lf 6376005711)) (node (lf 3080313) (lf 138001058660388) (lf 3080313) (lf 3080313))) (node (node (lf 6641530511650192507012) (lf 810731501447970840) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 103916265447589) (lf 7896026217641687826484) (lf 103916265447589) (lf 103916265447589)) (node (lf 136354475868312) (lf 1080981565829988428) (lf 136354475868312) (lf 136354475868312)) (node (lf 3277079) (lf 1130534361507938372) (lf 3277079) (lf 3277079))) (node (node (lf 88521223397525) (lf 981868288764755992) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 1008906378532044854) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 1080983764853407834) (lf 15504007363) (lf 15504007363)) (node (lf 3211591) (lf 828750302298767380) (lf 3211591) (lf 3211591))) (node (node (lf 10773132750418740527108) (lf 7896107269240841109532) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 125357748953220) (lf 105558217064506) (lf 125357748953220) (lf 125357748953220)) (node (lf 1974385) (lf 1130494775867523092) (lf 1974385) (lf 1974385)) (node (lf 3506553) (lf 999900283486847014) (lf 3506553) (lf 3506553))))) (node (node (node (node (lf 1204357) (lf 810733698323546119) (lf 104465416306736) (lf 1204357)) (node (lf 56628540137507) (lf 1080949679992766492) (lf 56628540137507) (lf 56628540137507)) (node (lf 1646665) (lf 126450682921018) (lf 1646665) (lf 1646665)) (node (lf 811059) (lf 1130507970141470742) (lf 811059) (lf 811059))) (node (node (lf 5435957261) (lf 126450682986503) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 94563637755948) (lf 3154468903) (lf 3154468903)) (node (lf 131956429430984) (lf 8486529200181396406336) (lf 131956429430984) (lf 131956429430984)) (node (lf 17249018097) (lf 1103503965637296166) (lf 17249018097) (lf 17249018097))) (node (node (lf 14429905047) (lf 83568521330712) (lf 14429905047) (lf 14429905047)) (node (lf 105015777091735) (lf 8412580087702768582708) (lf 105015777091735) (lf 105015777091735)) (node (lf 794701) (lf 131948912394316) (lf 794701) (lf 794701)) (node (lf 3211559) (lf 7453115184498247565320) (lf 3211559) (lf 3211559))) (node (node (lf 1827007) (lf 7379508363183486566428) (lf 1827007) (lf 1827007)) (node (lf 106115691421873) (lf 900819988146356278) (lf 106115691421873) (lf 106115691421873)) (node (lf 13208400242012121219110) (lf 1130484879457419272) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3490133) (lf 130851816718356) (lf 3490133) (lf 3490133)))) (node (node (node (lf 9463472261) (lf 98961147199495) (lf 1071965575314260038) (lf 9463472261)) (node (lf 12416508041) (lf 9150666010240467468316) (lf 12416508041) (lf 12416508041)) (node (lf 114912455598217) (lf 1026940568519524410) (lf 114912455598217) (lf 114912455598217)) (node (lf 1859763) (lf 1130511268944838682) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 7084252369413516525592) (lf 10403094675) (lf 10403094675)) (node (lf 11216124835161333678096) (lf 1116987273641623596) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 46734814781461) (lf 109958276939848) (lf 46734814781461) (lf 46734814781461)) (node (lf 3318163) (lf 1130507971886301232) (lf 3318163) (lf 3318163))) (node (node (lf 88520954912905) (lf 9150449835259330035736) (lf 88520954912905) (lf 88520954912905)) (node (lf 136902151184567) (lf 1116991671688069172) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101321435) (lf 1035951066443415636) (lf 15101321435) (lf 15101321435)) (node (lf 3391797) (lf 107761266884616) (lf 3391797) (lf 3391797))) (node (node (lf 106113677893785) (lf 8043600157037493141532) (lf 106113677893785) (lf 106113677893785)) (node (lf 5570601027) (lf 100062672355382) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545428901930) (lf 16442785800) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3539301) (lf 111060741341206) (lf 3539301) (lf 3539301)))) (node (node (node (lf 13745036271621) (lf 5637619719) (lf 122058944790596) (lf 13745036271621)) (node (lf 58827831861283) (lf 819749695282135084) (lf 58827831861283) (lf 58827831861283)) (node (lf 14631395522) (lf 900825484228100160) (lf 14631395522) (lf 14631395522)) (node (lf 7986667575) (lf 1130511269347491872) (lf 7986667575) (lf 7986667575))) (node (node (lf 46732801187861) (lf 774702703892070424) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170915) (lf 9150611975841031946284) (lf 12148170915) (lf 12148170915)) (node (lf 15101255881) (lf 119852807913548) (lf 15101255881) (lf 15101255881)) (node (lf 3293453) (lf 2056376) (lf 3293453) (lf 3293453))) (node (node (lf 10537361555) (lf 981868287690965016) (lf 10537361555) (lf 10537361555)) (node (lf 32439015923739) (lf 9150566944242804670516) (lf 32439015923739) (lf 32439015923739)) (node (lf 1859683) (lf 8855419057754612645974) (lf 1859683) (lf 1859683)) (node (lf 3277119) (lf 855785093665898508) (lf 3277119) (lf 3277119))) (node (node (lf 11476983971) (lf 1080949679992553500) (lf 11476983971) (lf 11476983971)) (node (lf 46734412161093) (lf 8855446061760190873654) (lf 46734412161093) (lf 46734412161093)) (node (lf 61030076833839) (lf 1130507969470382092) (lf 61030076833839) (lf 61030076833839)) (node (lf 3359091) (lf 111061412429856) (lf 3359091) (lf 3359091)))) (node (node (node (lf 81000833945388945089052676) (lf 119852807847943) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 97318390292621) (lf 1116987273641410604) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731147) (lf 1026926274868314176) (lf 7449731147) (lf 7449731147)) (node (lf 2056411) (lf 1130512369127571492) (lf 2056411) (lf 2056411))) (node (node (lf 810733704834072708) (lf 8486313005409049673752) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9002839869819446395028) (lf 8855256909476329340980) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 6376087579) (lf 1035947767908483148) (lf 6376087579) (lf 6376087579)) (node (lf 3490073) (lf 16443293766) (lf 3490073) (lf 3490073))) (node (node (lf 103914386186389) (lf 9150611964845915668504) (lf 103914386186389) (lf 103914386186389)) (node (lf 35738356211759) (lf 1080963973643714614) (lf 35738356211759) (lf 35738356211759)) (node (lf 195719848542276) (lf 8855464099248444571744) (lf 195719848542276) (lf 195719848542276)) (node (lf 3342663) (lf 6494019607249497178132) (lf 3342663) (lf 3342663))) (node (node (lf 12148056227) (lf 8855337961075482624028) (lf 12148056227) (lf 12148056227)) (node (lf 56630687899719) (lf 1008911876090232890) (lf 56630687899719) (lf 56630687899719)) (node (lf 1657386792661942320) (lf 138001058529300) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 3416479) (lf 111061815083046) (lf 3416479) (lf 3416479)))))) (node (node (node (node (node (lf 155653) (lf 3473791) (lf 891813892698193962) (lf 155653)) (node (lf 11611185285) (lf 1026906483658948636) (lf 11611185285) (lf 11611185285)) (node (lf 98531217821735768226848774) (lf 1116998268757737530) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 141303419117745) (lf 16442884116) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 11543879812) (lf 126450682920971) (lf 11543879812) (lf 11543879812)) (node (lf 130303739076749) (lf 8043645201829859950636) (lf 130303739076749) (lf 130303739076749)) (node (lf 62127843434569) (lf 8412679173491640680512) (lf 62127843434569) (lf 62127843434569)) (node (lf 2105581) (lf 1130534359360454692) (lf 2105581) (lf 2105581))) (node (node (lf 47832447000599) (lf 7084369463003828371480) (lf 47832447000599) (lf 47832447000599)) (node (lf 30239992635415) (lf 981883680853540916) (lf 30239992635415) (lf 30239992635415)) (node (lf 52232909840411) (lf 1035951066443415628) (lf 52232909840411) (lf 52232909840411)) (node (lf 3293467) (lf 16443326538) (lf 3293467) (lf 3293467))) (node (node (lf 846763051944411276) (lf 6641602571436743295004) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 4228341807) (lf 7896071254737473241142) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 1035953265735155812) (lf 125909316706469) (lf 125909316706469)) (node (lf 3244363) (lf 891813891221798932) (lf 3244363) (lf 3244363)))) (node (node (node (lf 1597603) (lf 85767544340491) (lf 999903583229689918) (lf 1597603)) (node (lf 10847144912193109417990) (lf 8486484144393913319452) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 1477224663142154308) (lf 119852807913530) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007267) (lf 1130525562327777302) (lf 2007267) (lf 2007267))) (node (node (lf 5436088337) (lf 136347495596043) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1035922479140929580) (lf 7449600047) (lf 7449600047)) (node (lf 6107619411) (lf 8855473088855513284672) (lf 6107619411) (lf 6107619411)) (node (lf 17248821441) (lf 1130500274902138922) (lf 17248821441) (lf 17248821441))) (node (node (lf 18143619768329) (lf 1116976278525132824) (lf 18143619768329) (lf 18143619768329)) (node (lf 7010591510958326464662) (lf 900818887158333492) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 12839366270349736509468) (lf 1035945568885194836) (lf 12839366270349736509468) (lf 12839366270349736509468)) (node (lf 3162411) (lf 84671522357256) (lf 3162411) (lf 3162411))) (node (node (lf 53330676293657) (lf 8264952078723155656732) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115288670369) (lf 1008906378532192310) (lf 106115288670369) (lf 106115288670369)) (node (lf 135805189808295) (lf 1130493675550572552) (lf 135805189808295) (lf 135805189808295)) (node (lf 3490135) (lf 828759098526138390) (lf 3490135) (lf 3490135)))) (node (node (node (lf 11074117765) (lf 864791188308672523) (lf 1071978769453793374) (lf 11074117765)) (node (lf 828759099600830600) (lf 810742496027377708) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 50032947060803) (lf 1035953265466703930) (lf 50032947060803) (lf 50032947060803)) (node (lf 2007221) (lf 16845586458) (lf 2007221) (lf 2007221))) (node (node (lf 12013756563) (lf 8043483061248158040088) (lf 12013756563) (lf 12013756563)) (node (lf 131954281685164) (lf 8855401020266358947884) (lf 131954281685164) (lf 131954281685164)) (node (lf 52232641470487) (lf 1008916274136907848) (lf 52232641470487) (lf 52232641470487)) (node (lf 3547567) (lf 16443113520) (lf 3547567) (lf 3547567))) (node (node (lf 101715631349897) (lf 900803495471939608) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115288703129) (lf 1035926877187506228) (lf 106115288703129) (lf 106115288703129)) (node (lf 6510338129) (lf 125351439925332) (lf 6510338129) (lf 6510338129)) (node (lf 3359031) (lf 130851011411976) (lf 3359031) (lf 3359031))) (node (node (lf 1335331) (lf 8855256896282189807644) (lf 1335331) (lf 1335331)) (node (lf 14161584323) (lf 8486466144289054965814) (lf 14161584323) (lf 14161584323)) (node (lf 131957302001836) (lf 1130485979237498892) (lf 131957302001836) (lf 131957302001836)) (node (lf 3391851) (lf 12349292570) (lf 3391851) (lf 3391851)))) (node (node (node (lf 9740205143287027277830) (lf 131948912001031) (lf 130855172161606) (lf 9740205143287027277830)) (node (lf 11544125602) (lf 819749697295401004) (lf 11544125602) (lf 11544125602)) (node (lf 5167996997) (lf 963875879145537600) (lf 5167996997) (lf 5167996997)) (node (lf 16577781943) (lf 1130525562998865952) (lf 16577781943) (lf 16577781943))) (node (node (lf 86321931657363) (lf 774702705905336344) (lf 86321931657363) (lf 86321931657363)) (node (lf 1482805) (lf 1116987273641803820) (lf 1482805) (lf 1482805)) (node (lf 16711950537) (lf 131948912214092) (lf 16711950537) (lf 16711950537)) (node (lf 3293455) (lf 1130517868430622782) (lf 3293455) (lf 3293455))) (node (node (lf 18143888236565) (lf 1116976278525345816) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953559221) (lf 9150666023434607001652) (lf 12953559221) (lf 12953559221)) (node (lf 7181492323) (lf 8412724223781565628506) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 108861046964236) (lf 3440961) (lf 3440961))) (node (node (lf 1351717) (lf 8265006121918684200988) (lf 1351717) (lf 1351717)) (node (lf 97926090784102505085681668) (lf 1035927976967716918) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 110620845065368920025317422) (lf 1103464382010146836) (lf 110620845065368920025317422) (lf 110620845065368920025317422)) (node (lf 3539315) (lf 828759099465662500) (lf 3539315) (lf 3539315))))) (node (node (node (node (lf 548871) (lf 83567984181259) (lf 7231979454286396899370) (lf 548871)) (node (lf 15369281669) (lf 1116978477548535836) (lf 15369281669) (lf 15369281669)) (node (lf 127008023060679) (lf 1008916274136809530) (lf 127008023060679) (lf 127008023060679)) (node (lf 9445818464107209818288) (lf 1130491477466808342) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 385041) (lf 136347495530503) (lf 385041) (lf 385041)) (node (lf 8707709976289488486540) (lf 9150449846254446313516) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 62127843385361) (lf 9150548936441364922432) (lf 62127843385361) (lf 62127843385361)) (node (lf 1941693) (lf 1103486373450989606) (lf 1941693) (lf 1941693))) (node (node (lf 10256777044238889312274) (lf 7896026202248525037592) (lf 10256777044238889312274) (lf 10256777044238889312274)) (node (lf 11437260579116744491030) (lf 1080962874132086836) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1126021967331803290) (lf 1035953265466703948) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3277089) (lf 16443375696) (lf 3277089) (lf 3277089))) (node (node (lf 1564833) (lf 774704903452196892) (lf 1564833) (lf 1564833)) (node (lf 12886466742) (lf 8486367065097252634678) (lf 12886466742) (lf 12886466742)) (node (lf 9003074083391570215076) (lf 1117018059967381604) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3178833) (lf 104463537258516) (lf 3178833) (lf 3178833)))) (node (node (node (lf 1409359877) (lf 94563637493767) (lf 936856486981271620) (lf 1409359877)) (node (lf 15503646887) (lf 8855446047466539712540) (lf 15503646887) (lf 15503646887)) (node (lf 114912455614661) (lf 7114227770) (lf 114912455614661) (lf 114912455614661)) (node (lf 2023651) (lf 1130491477735243802) (lf 2023651) (lf 2023651))) (node (node (lf 1812111379) (lf 1080990361923141639) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 963864884029325356) (lf 35737416605713) (lf 35737416605713)) (node (lf 102157552558725185994768402) (lf 9150666030031676768320) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 3195139) (lf 1130514568553513002) (lf 3195139) (lf 3195139))) (node (node (lf 1261025489527685128) (lf 7896071238244798824472) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 9076653869361651826838) (lf 963869282075770932) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 6510338135) (lf 1008926169741606996) (lf 6510338135) (lf 6510338135)) (node (lf 3309867) (lf 855785093397463048) (lf 3309867) (lf 3309867))) (node (node (lf 10625756967207516176400) (lf 8855247889082935050268) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 9445602264933595545760) (lf 1080963973643862070) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1108012517094375590) (lf 138001058430984) (lf 1108012517094375590) (lf 1108012517094375590)) (node (lf 3318163) (lf 999900282413105174) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221798021) (lf 1026920777309929483) (lf 111063425695806) (lf 13221798021)) (node (lf 101166882275464) (lf 8412526040109193527340) (lf 101166882275464) (lf 101166882275464)) (node (lf 58829979607107) (lf 126450951569466) (lf 58829979607107) (lf 58829979607107)) (node (lf 8121147479) (lf 1103473178908606496) (lf 8121147479) (lf 8121147479))) (node (node (lf 29138736029715) (lf 8855139800492854706200) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 981879283881033772) (lf 3557187603) (lf 3557187603)) (node (lf 12618104419007622332438) (lf 1080973869248577608) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3227913) (lf 138001461477438) (lf 3227913) (lf 3227913))) (node (node (lf 6789122479188201341064) (lf 1008889885857775640) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 136901614280857) (lf 8412679166894570913844) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321425) (lf 1080990361923141716) (lf 15101321425) (lf 15101321425)) (node (lf 3522871) (lf 7453205258689818394636) (lf 3522871) (lf 3522871))) (node (node (lf 6644080675) (lf 85767007715356) (lf 6644080675) (lf 6644080675)) (node (lf 15235342531) (lf 8265123229802647207990) (lf 15235342531) (lf 15235342531)) (node (lf 62129856929871) (lf 1103473177566429196) (lf 62129856929871) (lf 62129856929871)) (node (lf 3309935) (lf 855785095008075808) (lf 3309935) (lf 3309935)))) (node (node (node (lf 109961364447364) (lf 105560230330379) (lf 122059750096976) (lf 109961364447364)) (node (lf 1400994) (lf 900814488306401324) (lf 1400994) (lf 1400994)) (node (lf 12248998395249496195084) (lf 1035933474257207360) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 25233924214) (lf 1130494776941264932) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516339658901) (lf 7084360455804573614104) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387137825643986964) (lf 7379517383576880857140) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 123159665246360) (lf 1026938369496236108) (lf 123159665246360) (lf 123159665246360)) (node (lf 3277077) (lf 1130534361105285182) (lf 3277077) (lf 3277077))) (node (node (lf 1946378261) (lf 963853890255241240) (lf 1946378261) (lf 1946378261)) (node (lf 12685058205) (lf 100061195747382) (lf 12685058205) (lf 12685058205)) (node (lf 15504023779) (lf 9150612001129799385178) (lf 15504023779) (lf 15504023779)) (node (lf 3178821) (lf 7010438369321756573716) (lf 3178821) (lf 3178821))) (node (node (lf 55528894341157) (lf 9150449837458353291292) (lf 55528894341157) (lf 55528894341157)) (node (lf 109964384813188) (lf 1116992771199942710) (lf 109964384813188) (lf 109964384813188)) (node (lf 1966319) (lf 1130491477332590612) (lf 1966319) (lf 1966319)) (node (lf 3424633) (lf 104464611000356) (lf 3424633) (lf 3424633))))) (node (node (node (node (lf 548883) (lf 1026904284635267079) (lf 855785096081817648) (lf 548883)) (node (lf 8412526040113556504708) (lf 1026906483659014172) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575462789314) (lf 119852807847994) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 974931) (lf 1130496975025029142) (lf 974931) (lf 974931))) (node (node (lf 1140957193) (lf 123151745449995) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 8265042159511796252716) (lf 3288719399) (lf 3288719399)) (node (lf 131956429430984) (lf 9150566950839874437184) (lf 131956429430984) (lf 131956429430984)) (node (lf 210014640652350) (lf 1130514568285077542) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 14429659287) (lf 9150404799263056248856) (lf 14429659287) (lf 14429659287)) (node (lf 11437512784544503480342) (lf 7896071253637961613364) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 745549) (lf 126450951569484) (lf 745549) (lf 745549)) (node (lf 3260709) (lf 1130534363252768862) (lf 3260709) (lf 3260709))) (node (node (lf 1826971) (lf 6715425576528734748700) (lf 1826971) (lf 1826971)) (node (lf 175926223028256) (lf 900819986133090358) (lf 175926223028256) (lf 175926223028256)) (node (lf 56631493189671) (lf 9150666050922397696102) (lf 56631493189671) (lf 56631493189671)) (node (lf 3342675) (lf 111060607123476) (lf 3342675) (lf 3342675)))) (node (node (node (lf 2483134469) (lf 1026915279751708679) (lf 909835988728627270) (lf 2483134469)) (node (lf 11208532105) (lf 9150620974244193681436) (lf 11208532105) (lf 11208532105)) (node (lf 114912455614601) (lf 1008923970718318650) (lf 114912455614601) (lf 114912455614601)) (node (lf 2056403) (lf 1130500273828397082) (lf 2056403) (lf 2056403))) (node (node (lf 5570224147) (lf 6641530511643681980440) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 1035922479140995116) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569875) (lf 1008916274136842312) (lf 14698569875) (lf 14698569875)) (node (lf 3260675) (lf 16845717546) (lf 3260675) (lf 3260675))) (node (node (lf 88520954929289) (lf 8486367048604578218008) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107974297) (lf 1035926877187440692) (lf 101717107974297) (lf 101717107974297)) (node (lf 6376054863) (lf 1080983764853276756) (lf 6376054863) (lf 6376054863)) (node (lf 3260721) (lf 12349145096) (lf 3260721) (lf 3260721))) (node (node (lf 12953329817) (lf 7379517370382741323804) (lf 12953329817) (lf 12953329817)) (node (lf 1597507) (lf 1008906378532257846) (lf 1597507) (lf 1597507)) (node (lf 61030076604459) (lf 1130514566271811592) (lf 61030076604459) (lf 61030076604459)) (node (lf 3424613) (lf 104463671476246) (lf 3424613) (lf 3424613)))) (node (node (node (lf 319495) (lf 109955995090951) (lf 111063828348996) (lf 319495)) (node (lf 58827026571307) (lf 819749694074175532) (lf 58827026571307) (lf 58827026571307)) (node (lf 14631395522) (lf 136347495776314) (lf 14631395522) (lf 14631395522)) (node (lf 974903) (lf 138001058627616) (lf 974903) (lf 974903))) (node (node (lf 46731190542357) (lf 774702702684110872) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840803) (lf 8855446056262632734764) (lf 3959840803) (lf 3959840803)) (node (lf 14430036119) (lf 8855473093253559795784) (lf 14430036119) (lf 14430036119)) (node (lf 3195149) (lf 138002669437008) (lf 3195149) (lf 3195149))) (node (node (lf 10404224881745549475850) (lf 1080947480969445400) (lf 10404224881745549475850) (lf 10404224881745549475850)) (node (lf 9150449853405433594008) (lf 8412697181293080428596) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 15101206689) (lf 1117024657037197396) (lf 15101206689) (lf 15101206689)) (node (lf 3473723) (lf 93467883945996) (lf 3473723) (lf 3473723))) (node (node (lf 3422904355) (lf 1026906483658801180) (lf 3422904355) (lf 3422904355)) (node (lf 1613893) (lf 8855419040162426601526) (lf 1613893) (lf 1613893)) (node (lf 7584210991) (lf 134702523580428) (lf 7584210991) (lf 7584210991)) (node (lf 3441009) (lf 1071957877122252832) (lf 3441009) (lf 3441009)))) (node (node (node (lf 614411) (lf 109956800512011) (lf 614411) (lf 614411)) (node (lf 24741897609229) (lf 1026915279751823404) (lf 24741897609229) (lf 24741897609229)) (node (lf 7449747535) (lf 963875879145603136) (lf 7449747535) (lf 7449747535)) (node (lf 17249018103) (lf 1130507971080994852) (lf 17249018103) (lf 17249018103))) (node (node (lf 702645114753925252) (lf 7896017195049270280216) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 101716973625493) (lf 8412535051706494795828) (lf 101716973625493) (lf 101716973625493)) (node (lf 1794139) (lf 1117010363385823308) (lf 1794139) (lf 1794139)) (node (lf 3293463) (lf 1130514570432561222) (lf 3293463) (lf 3293463))) (node (node (lf 88521223397517) (lf 8412724187497681911832) (lf 88521223397517) (lf 88521223397517)) (node (lf 35738356244535) (lf 1026920777309962294) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 1117012562409242714) (lf 15504007331) (lf 15504007331)) (node (lf 3227975) (lf 87970862596116) (lf 3227975) (lf 3227975))) (node (node (lf 10773348927599370608674) (lf 8043681221830785957916) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1630279) (lf 105558753935418) (lf 1630279) (lf 1630279)) (node (lf 62129856716849) (lf 1130496974890811412) (lf 62129856716849) (lf 62129856716849)) (node (lf 3539321) (lf 12349390886) (lf 3539321) (lf 3539321))))) (node (node (node (node (lf 1335429) (lf 810733698323546123) (lf 107763951239216) (lf 1335429)) (node (lf 56628540203047) (lf 1116978477548601372) (lf 56628540203047) (lf 56628540203047)) (node (lf 44535120453701) (lf 7114162234) (lf 44535120453701) (lf 44535120453701)) (node (lf 679987) (lf 1130512368188047382) (lf 679987) (lf 679987))) (node (node (lf 2214731785) (lf 126450682986507) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 963864884029259820) (lf 4228243499) (lf 4228243499)) (node (lf 1728595) (lf 1026926275271098432) (lf 1728595) (lf 1728595)) (node (lf 17249018081) (lf 1130525563401519142) (lf 17249018081) (lf 17249018081))) (node (node (lf 963870386017198226) (lf 1026904284635545624) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 101717107859607) (lf 8486367063997741006900) (lf 101717107859607) (lf 101717107859607)) (node (lf 794653) (lf 136347495776332) (lf 794653) (lf 794653)) (node (lf 3227943) (lf 828743704423596040) (lf 3227943) (lf 3227943))) (node (node (lf 999903581619568790) (lf 810733699934355484) (lf 999903581619568790) (lf 999903581619568790)) (node (lf 106115691389105) (lf 9150485880549023481910) (lf 106115691389105) (lf 106115691389105)) (node (lf 13208400238163494748198) (lf 1130485978969063432) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3539285) (lf 828750302432985110) (lf 3539285) (lf 3539285)))) (node (node (node (lf 10000343173) (lf 98961147199499) (lf 13557497930) (lf 10000343173)) (node (lf 12416589989) (lf 6715425585324827770924) (lf 12416589989) (lf 12416589989)) (node (lf 13490495625) (lf 119853881704506) (lf 13490495625) (lf 13490495625)) (node (lf 1728691) (lf 1130512368456482842) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 7379400274593406222360) (lf 12013707411) (lf 12013707411)) (node (lf 12953460909) (lf 8043744281021662281772) (lf 12953460909) (lf 12953460909)) (node (lf 5704818709) (lf 1080973869248512072) (lf 5704818709) (lf 5704818709)) (node (lf 3326211) (lf 1130512369932877872) (lf 3326211) (lf 3326211))) (node (node (lf 10805780629) (lf 900803493458673688) (lf 10805780629) (lf 10805780629)) (node (lf 12416639129) (lf 963869282075836468) (lf 12416639129) (lf 12416639129)) (node (lf 15101321431) (lf 123152416637012) (lf 15101321431) (lf 15101321431)) (node (lf 3424565) (lf 108860778528776) (lf 3424565) (lf 3424565))) (node (node (lf 123705863938201) (lf 8264961085922410414108) (lf 123705863938201) (lf 123705863938201)) (node (lf 5033746499) (lf 1080963973643927606) (lf 5033746499) (lf 5033746499)) (node (lf 1630361895557480490) (lf 16845438984) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3359079) (lf 114359276273686) (lf 3359079) (lf 3359079)))) (node (node (node (lf 40133852274697) (lf 5637619723) (lf 130855037943876) (lf 40133852274697)) (node (lf 90067113590792198824411146) (lf 819749695819005996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14631395522) (lf 7896107289032050409536) (lf 14631395522) (lf 14631395522)) (node (lf 16712130791) (lf 1130512368859136032) (lf 16712130791) (lf 16712130791))) (node (node (lf 46732801122309) (lf 774702704428941336) (lf 46732801122309) (lf 46732801122309)) (node (lf 12148170899) (lf 1035922479409578028) (lf 12148170899) (lf 12148170899)) (node (lf 16711950551) (lf 123151745450060) (lf 16711950551) (lf 16711950551)) (node (lf 3162383) (lf 138004682702958) (lf 3162383) (lf 3162383))) (node (node (lf 14698127515) (lf 1026904284635758616) (lf 14698127515) (lf 14698127515)) (node (lf 1414164371814629418) (lf 8412724202890844700724) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913040483) (lf 8486529212276024311894) (lf 6913040483) (lf 6913040483)) (node (lf 3309887) (lf 891813890684928012) (lf 3309887) (lf 3309887))) (node (node (lf 12013854883) (lf 1116978477548388380) (lf 12013854883) (lf 12013854883)) (node (lf 55530505183301) (lf 8486529194683838267446) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960527) (lf 1130514566540247052) (lf 7449960527) (lf 7449960527)) (node (lf 3391859) (lf 122056528871456) (lf 3391859) (lf 3391859)))) (node (node (node (lf 81000834017446539126980612) (lf 123151745384455) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 103915460059301) (lf 7379562415175108132908) (lf 103915460059301) (lf 103915460059301)) (node (lf 6375989319) (lf 1035933474257272896) (lf 6375989319) (lf 6375989319)) (node (lf 2105595) (lf 1130514568150859812) (lf 2105595) (lf 2105595))) (node (node (lf 810733705035423876) (lf 810731502924365848) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 9002857884217955877012) (lf 864790088797077556) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6107586635) (lf 119853881704524) (lf 6107586635) (lf 6107586635)) (node (lf 3162395) (lf 16845946950) (lf 3162395) (lf 3162395))) (node (node (lf 88521223348365) (lf 8855473066865280729112) (lf 88521223348365) (lf 88521223348365)) (node (lf 4362592311) (lf 1116992771199549494) (lf 4362592311) (lf 4362592311)) (node (lf 195719848542244) (lf 1035951066711900256) (lf 195719848542244) (lf 195719848542244)) (node (lf 3424585) (lf 828759098391920660) (lf 3424585) (lf 3424585))) (node (node (lf 15369281699) (lf 85767544733724) (lf 15369281699) (lf 15369281699)) (node (lf 56630687948871) (lf 1026926274868150330) (lf 56630687948871) (lf 56630687948871)) (node (lf 202317723467824) (lf 1103486372243030036) (lf 202317723467824) (lf 202317723467824)) (node (lf 3359103) (lf 130853024677926) (lf 3359103) (lf 3359103)))))) (node (node (node (node (node (lf 286725) (lf 3506559) (lf 999900283755282474) (lf 286725)) (node (lf 15369347237) (lf 1035913683047907356) (lf 15369347237) (lf 15369347237)) (node (lf 98531217821735768159698950) (lf 109956263641146) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1153054011731837136) (lf 16845537300) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 11544002701) (lf 7114162187) (lf 11544002701) (lf 11544002701)) (node (lf 6936768500368374268044) (lf 8412580083304722071596) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 62128917192783) (lf 8486466149786613104704) (lf 62128917192783) (lf 62128917192783)) (node (lf 2105533) (lf 1130496976098770982) (lf 2105533) (lf 2105533))) (node (node (lf 47832446984211) (lf 7379517368183718068248) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 1008905279020417076) (lf 34638307581975) (lf 34638307581975)) (node (lf 122610245001371) (lf 123152416637004) (lf 122610245001371) (lf 122610245001371)) (node (lf 3178785) (lf 16845979722) (lf 3178785) (lf 3178785))) (node (node (lf 846764701413179532) (lf 6715389547731715719196) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 4228309039) (lf 8043645207327418089526) (lf 4228309039) (lf 4228309039)) (node (lf 1099008066820260036) (lf 8855473108646722584676) (lf 1099008066820260036) (lf 1099008066820260036)) (node (lf 3260747) (lf 909828289731313684) (lf 3260747) (lf 3260747)))) (node (node (node (lf 106663500726404) (lf 94561892663303) (lf 12752191550) (lf 106663500726404)) (node (lf 88859811120685952352403462) (lf 981870487788011548) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1477220814650114056) (lf 123151745450042) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 2007251) (lf 16442900502) (lf 2007251) (lf 2007251))) (node (node (lf 5436219409) (lf 1026940568519524359) (lf 5436219409) (lf 5436219409)) (node (lf 1450033) (lf 94565114150956) (lf 1450033) (lf 1450033)) (node (lf 5839151171) (lf 9150620994035402981440) (lf 5839151171) (lf 5839151171)) (node (lf 1157561459784024256) (lf 138001058709546) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 18143619751945) (lf 7379562404179991855128) (lf 18143619751945) (lf 18143619751945)) (node (lf 9076653869361651925158) (lf 8265042163909842763828) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1826911) (lf 117654858416212) (lf 1826911) (lf 1826911)) (node (lf 3195179) (lf 828750301493461000) (lf 3195179) (lf 3195179))) (node (node (lf 10625612834976674545680) (lf 8412526031313100505116) (lf 10625612834976674545680) (lf 10625612834976674545680)) (node (lf 141300197630113) (lf 1026920777310109750) (lf 141300197630113) (lf 141300197630113)) (node (lf 1108016365720846534) (lf 1130494775062216712) (lf 1108016365720846534) (lf 1108016365720846534)) (node (lf 3178845) (lf 855785094336987158) (lf 3178845) (lf 3178845)))) (node (node (node (lf 13221601413) (lf 100060658843659) (lf 15973417070) (lf 13221601413)) (node (lf 101166882275492) (lf 810742496564248620) (lf 101166882275492) (lf 101166882275492)) (node (lf 58829040083011) (lf 125351439925306) (lf 58829040083011) (lf 58829040083011)) (node (lf 2023543) (lf 1130534358689366042) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 8412417942723020161048) (lf 14161240211) (lf 14161240211)) (node (lf 1466419) (lf 9150548925446248644652) (lf 1466419) (lf 1466419)) (node (lf 52232641372183) (lf 1026930672914825288) (lf 52232641372183) (lf 52232641372183)) (node (lf 3383707) (lf 16845766704) (lf 3383707) (lf 3383707))) (node (node (lf 10805780617) (lf 83568521478168) (lf 10805780617) (lf 10805780617)) (node (lf 136902151184565) (lf 98963160727604) (lf 136902151184565) (lf 136902151184565)) (node (lf 6510338081) (lf 1080989262411497556) (lf 6510338081) (lf 6510338081)) (node (lf 3408183) (lf 81373255860236) (lf 3408183) (lf 3408183))) (node (node (lf 2617548835) (lf 9150404801462079504412) (lf 2617548835) (lf 2617548835)) (node (lf 15235326147) (lf 963870382929657910) (lf 15235326147) (lf 15235326147)) (node (lf 1957999) (lf 1130488178260787212) (lf 1957999) (lf 1957999)) (node (lf 3441003) (lf 1071957876719599642) (lf 3441003) (lf 3441003)))) (node (node (node (lf 10268778629) (lf 105558753935367) (lf 114362765934666) (lf 10268778629)) (node (lf 11544125602) (lf 8855256905078282829868) (lf 11544125602) (lf 11544125602)) (node (lf 42336231399437) (lf 981890277923455040) (lf 42336231399437) (lf 42336231399437)) (node (lf 16577650871) (lf 16442982432) (lf 16577650871) (lf 16577650871))) (node (node (lf 99516071190675) (lf 9150359763266782461976) (lf 99516071190675) (lf 99516071190675)) (node (lf 29140480991253) (lf 9150666019036560490540) (lf 29140480991253) (lf 29140480991253)) (node (lf 15101141145) (lf 136347495596108) (lf 15101141145) (lf 15101141145)) (node (lf 3326223) (lf 1130525565012131902) (lf 3326223) (lf 3326223))) (node (node (lf 18143888236557) (lf 8043744270026546003992) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953559213) (lf 864791188308705334) (lf 12953559213) (lf 12953559213)) (node (lf 6913024067) (lf 1008926170412744794) (lf 6913024067) (lf 6913024067)) (node (lf 3473729) (lf 111060070252556) (lf 3473729) (lf 3473729))) (node (node (lf 55528357404707) (lf 8412580074508629049372) (lf 55528357404707) (lf 55528357404707)) (node (lf 125907571876035) (lf 8855473083357955145782) (lf 125907571876035) (lf 125907571876035)) (node (lf 16108085478) (lf 1130485979774369812) (lf 16108085478) (lf 16108085478)) (node (lf 3252619) (lf 96768029491236) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 286731) (lf 83568521052167) (lf 104465013653546) (lf 286731)) (node (lf 125906229502117) (lf 963856087936303132) (lf 125906229502117) (lf 125906229502117)) (node (lf 127008023044291) (lf 1035937872303685690) (lf 127008023044291) (lf 127008023044291)) (node (lf 1153054011731607728) (lf 1130493676490096662) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 385035) (lf 136347495530507) (lf 385035) (lf 385035)) (node (lf 8707709974640019669132) (lf 900814488574951468) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 101553310987325458780586000) (lf 8412697187890150195264) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1153058959936815292) (lf 1130507971215212582) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 10256777044238889312262) (lf 8412535036313332006936) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 11437512784544503578662) (lf 7379562419573154644020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1126020317460381850) (lf 125351439925324) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3178789) (lf 1130534362313244752) (lf 3178789) (lf 3178789))) (node (node (lf 1826977) (lf 8043555121041219354652) (lf 1826977) (lf 1826977)) (node (lf 1581121) (lf 864791191127326774) (lf 1581121) (lf 1581121)) (node (lf 1099008066820014244) (lf 9150666049822886068324) (lf 1099008066820014244) (lf 1099008066820014244)) (node (lf 3244369) (lf 107762072190996) (lf 3244369) (lf 3244369)))) (node (node (node (lf 2483101701) (lf 94563637493771) (lf 999906881764573252) (lf 2483101701)) (node (lf 126456052375714) (lf 9150593952646429409308) (lf 126456052375714) (lf 126456052375714)) (node (lf 13490512069) (lf 131948912214074) (lf 13490512069) (lf 13490512069)) (node (lf 2023635) (lf 1130493676758532122) (lf 2023635) (lf 2023635))) (node (node (lf 5570207763) (lf 131948912394247) (lf 5570207763) (lf 5570207763)) (node (lf 62126769446957) (lf 981879282807242796) (lf 62126769446957) (lf 62126769446957)) (node (lf 14698602707) (lf 109956800544840) (lf 14698602707) (lf 14698602707)) (node (lf 3219847) (lf 1130517867088445482) (lf 3219847) (lf 3219847))) (node (node (lf 84122774184073) (lf 8043645190834743672856) (lf 84122774184073) (lf 84122774184073)) (node (lf 9076653868811560468630) (lf 981883680853688372) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 6510338127) (lf 1026940568519524436) (lf 6510338127) (lf 6510338127)) (node (lf 3178801) (lf 882806691161735176) (lf 3178801) (lf 3178801))) (node (node (lf 10805813401) (lf 9150395794262824747036) (lf 10805813401) (lf 10805813401)) (node (lf 9445602264933595480224) (lf 1116992771199696950) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1108016365720617126) (lf 1130507969201946632) (lf 1108016365720617126) (lf 1108016365720617126)) (node (lf 3514795) (lf 12349259798) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7231862348606289805445) (lf 1080963973643681799) (lf 114361960628286) (lf 7231862348606289805445)) (node (lf 101166882259080) (lf 8486313016404165951532) (lf 101166882259080) (lf 101166882259080)) (node (lf 99739700883462732043010058) (lf 1080990361923141690) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 8121147447) (lf 1130494776672829472) (lf 8121147447) (lf 8121147447))) (node (node (lf 29139004465171) (lf 9150287705672744402968) (lf 29139004465171) (lf 29139004465171)) (node (lf 3959873587) (lf 8855419034664868462636) (lf 3959873587) (lf 3959873587)) (node (lf 14430134423) (lf 1117002666804412488) (lf 14430134423) (lf 14430134423)) (node (lf 3293449) (lf 134703329247300) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 1026904284635693080) (lf 1269787) (lf 1269787)) (node (lf 12953526425) (lf 8855401024664405458996) (lf 12953526425) (lf 12953526425)) (node (lf 17248821471) (lf 1117019159478976596) (lf 17248821471) (lf 17248821471)) (node (lf 3359035) (lf 828752500785184780) (lf 3359035) (lf 3359035))) (node (node (lf 2886000675) (lf 85767544586268) (lf 2886000675) (lf 2886000675)) (node (lf 14161633475) (lf 8412697182392592056374) (lf 14161633475) (lf 14161633475)) (node (lf 7584211047) (lf 1130494775330652172) (lf 7584211047) (lf 7584211047)) (node (lf 3342703) (lf 882806692772347936) (lf 3342703) (lf 3342703)))) (node (node (node (lf 106507) (lf 109956263641095) (lf 130855843250256) (lf 106507)) (node (lf 1417261) (lf 94563100737580) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 105560230428736) (lf 5436465227) (lf 5436465227)) (node (lf 25233924214) (lf 1130496975964553252) (lf 25233924214) (lf 25233924214))) (node (node (lf 99516071190661) (lf 7379508360984463310872) (lf 99516071190661) (lf 99516071190661)) (node (lf 169328347742228) (lf 819754093328646196) (lf 169328347742228) (lf 169328347742228)) (node (lf 136354475983000) (lf 1035945568885194828) (lf 136354475983000) (lf 136354475983000)) (node (lf 3162391) (lf 1130525565414785092) (lf 3162391) (lf 3162391))) (node (node (lf 18143888187405) (lf 8855401009271242670104) (lf 18143888187405) (lf 18143888187405)) (node (lf 12684992669) (lf 963870381587251254) (lf 12684992669) (lf 12684992669)) (node (lf 15369789635) (lf 1035947768177016922) (lf 15369789635) (lf 15369789635)) (node (lf 3227973) (lf 7231799298206673846292) (lf 3227973) (lf 3227973))) (node (node (lf 55528357404677) (lf 900805692481929244) (lf 55528357404677) (lf 55528357404677)) (node (lf 1026930679425286276) (lf 9150666024534118629430) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16108085478) (lf 1130493676355878932) (lf 16108085478) (lf 16108085478)) (node (lf 3449251) (lf 108862657576996) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 548899) (lf 1116976278524854279) (lf 891813893100847152) (lf 548899)) (node (lf 1368103) (lf 1035913683047972892) (lf 1368103) (lf 1368103)) (node (lf 126458200129735) (lf 123151745384506) (lf 126458200129735) (lf 126458200129735)) (node (lf 974899) (lf 1130500273559961622) (lf 974899) (lf 974899))) (node (node (lf 2214731789) (lf 125351037140999) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 8486403088396713525292) (lf 4228259887) (lf 4228259887)) (node (lf 15034097864) (lf 8486511185782886891584) (lf 15034097864) (lf 15034097864)) (node (lf 210014640521278) (lf 1103496269055787046) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 118209782161559) (lf 864774695634288664) (lf 118209782161559) (lf 118209782161559)) (node (lf 101717107957911) (lf 8043645206227906461748) (lf 101717107957911) (lf 101717107957911)) (node (lf 745501) (lf 1080990361923141708) (lf 745501) (lf 745501)) (node (lf 3309861) (lf 16443621486) (lf 3309861) (lf 3309861))) (node (node (lf 1564823) (lf 810733698726395932) (lf 1564823) (lf 1564823)) (node (lf 1441187619047604256) (lf 900819986669961270) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 61029808136231) (lf 1117024657037197418) (lf 61029808136231) (lf 61029808136231)) (node (lf 3391829) (lf 8781559987581718446100) (lf 3391829) (lf 3391829)))) (node (node (node (lf 2483200005) (lf 94565113888779) (lf 936857586492899398) (lf 2483200005)) (node (lf 12416589991) (lf 1080949679992946716) (lf 12416589991) (lf 12416589991)) (node (lf 13490512009) (lf 1080981565829988410) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 138001058578458) (lf 2056371) (lf 2056371))) (node (node (lf 5570256915) (lf 6715317487938654404632) (lf 5570256915) (lf 5570256915)) (node (lf 11216124826914795126800) (lf 94565114216492) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 5704933445) (lf 1026930672914759752) (lf 5704933445) (lf 5704933445)) (node (lf 3285391) (lf 1130534359763107882) (lf 3285391) (lf 3285391))) (node (node (lf 10268893321) (lf 864774698452910104) (lf 10268893321) (lf 10268893321)) (node (lf 12953526455) (lf 98963160662068) (lf 12953526455) (lf 12953526455)) (node (lf 12913153249393756520526) (lf 1117012562409111636) (lf 12913153249393756520526) (lf 12913153249393756520526)) (node (lf 3309873) (lf 1071957875511640072) (lf 3309873) (lf 3309873))) (node (node (lf 15100813465) (lf 819740899189112860) (lf 15100813465) (lf 15100813465)) (node (lf 4765294659) (lf 1026920777310175286) (lf 4765294659) (lf 4765294659)) (node (lf 1630363545429098570) (lf 1130517864806744072) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3457381) (lf 107762206408726) (lf 3457381) (lf 3457381)))) (node (node (node (lf 581639) (lf 5100748807) (lf 114362363281476) (lf 581639)) (node (lf 58827831877675) (lf 7084369473998944649260) (lf 58827831877675) (lf 58827831877675)) (node (lf 1663170) (lf 1117024657037197370) (lf 1663170) (lf 1663170)) (node (lf 7986798679) (lf 1130507970812559392) (lf 7986798679) (lf 7986798679))) (node (node (lf 29138736029701) (lf 7084324427007554584600) (lf 29138736029701) (lf 29138736029701)) (node (lf 3959840787) (lf 1026915280154820652) (lf 3959840787) (lf 3959840787)) (node (lf 16577650839) (lf 1080973869248757832) (lf 16577650839) (lf 16577650839)) (node (lf 3244301) (lf 138003608961118) (lf 3244301) (lf 3244301))) (node (node (lf 10404368996933625331722) (lf 1116976278525280280) (lf 10404368996933625331722) (lf 10404368996933625331722)) (node (lf 34638576115755) (lf 981883681927544884) (lf 34638576115755) (lf 34638576115755)) (node (lf 17248821409) (lf 8412697199984778100822) (lf 17248821409) (lf 17248821409)) (node (lf 3522875) (lf 828759097855049740) (lf 3522875) (lf 3522875))) (node (node (lf 11208532131) (lf 1035913683047759900) (lf 11208532131) (lf 11208532131)) (node (lf 55530236715075) (lf 8412724203990356328502) (lf 55530236715075) (lf 55530236715075)) (node (lf 7449960551) (lf 138001058463756) (lf 7449960551) (lf 7449960551)) (node (lf 3457393) (lf 104464342564896) (lf 3457393) (lf 3457393)))) (node (node (node (lf 1155085) (lf 5637767175) (lf 1155085) (lf 1155085)) (node (lf 26941055082509) (lf 94565114003500) (lf 26941055082509) (lf 26941055082509)) (node (lf 5302214727) (lf 981890277923520576) (lf 5302214727) (lf 5302214727)) (node (lf 16712130745) (lf 1103489671851704356) (lf 16712130745) (lf 16712130745))) (node (node (lf 810733705035423890) (lf 8043591147639215128600) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 9002857885867424759972) (lf 8486322028001467220020) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 6376087635) (lf 1008926169741606988) (lf 6376087635) (lf 6376087635)) (node (lf 3408153) (lf 1130517868967493702) (lf 3408153) (lf 3408153))) (node (node (lf 103914654638235) (lf 8486529178191163850776) (lf 103914654638235) (lf 103914654638235)) (node (lf 35738356244527) (lf 1035927976698921014) (lf 35738356244527) (lf 35738356244527)) (node (lf 1035953273856082082) (lf 9150666044325327929434) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3260743) (lf 6272631656766815633428) (lf 3260743) (lf 3260743))) (node (node (lf 10773348923200854310916) (lf 8265042150715703230492) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 47834058006599) (lf 963875879145439290) (lf 47834058006599) (lf 47834058006599)) (node (lf 202317723713616) (lf 1130500273425743892) (lf 202317723713616) (lf 202317723713616)) (node (lf 3187075) (lf 1071957877524906022) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597573) (lf 85765799510023) (lf 882809992917844030) (lf 1597573)) (node (lf 10846928735012479320070) (lf 8043744272225569259548) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 40136939708425) (lf 131948912148538) (lf 40136939708425) (lf 40136939708425)) (node (lf 1666396739890462770) (lf 1130514567211335702) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288473609) (lf 7114227723) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 981879282807177260) (lf 7449468971) (lf 7449468971)) (node (lf 5839167571) (lf 8855464081656258527296) (lf 5839167571) (lf 5839167571)) (node (lf 17249018049) (lf 16443031590) (lf 17249018049) (lf 17249018049))) (node (node (lf 1253401) (lf 1035911484024504344) (lf 1253401) (lf 1253401)) (node (lf 135802102669463) (lf 864790091615698996) (lf 135802102669463) (lf 135802102669463)) (node (lf 696397) (lf 1117024657037197388) (lf 696397) (lf 696397)) (node (lf 3260711) (lf 81372987424776) (lf 3260711) (lf 3260711))) (node (node (lf 1318945) (lf 810733700471226396) (lf 1318945) (lf 1318945)) (node (lf 106115691389089) (lf 100061195894838) (lf 106115691389089) (lf 106115691389089)) (node (lf 127008828350631) (lf 1130488177992351752) (lf 127008828350631) (lf 127008828350631)) (node (lf 3359063) (lf 87970996813846) (lf 3359063) (lf 3359063)))) (node (node (node (lf 11074084997) (lf 98961684070407) (lf 13960151120) (lf 11074084997)) (node (lf 11879620745) (lf 810742494819418156) (lf 11879620745) (lf 11879620745)) (node (lf 14027399305) (lf 1080983764853276730) (lf 14027399305) (lf 14027399305)) (node (lf 9224480056518695862450) (lf 1130514567479771162) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 702645109854011416) (lf 14161191059) (lf 14161191059)) (node (lf 16174686381) (lf 8412679162496524402732) (lf 16174686381) (lf 16174686381)) (node (lf 1531270608053633044) (lf 1117002666804346952) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3449251) (lf 1130514568956166192) (lf 3449251) (lf 3449251))) (node (node (lf 101715094446217) (lf 900803493995544600) (lf 101715094446217) (lf 101715094446217)) (node (lf 16711622839) (lf 981883680853753908) (lf 16711622839) (lf 16711622839)) (node (lf 14967070935) (lf 1080987063388209236) (lf 14967070935) (lf 14967070935)) (node (lf 3473717) (lf 111059801817096) (lf 3473717) (lf 3473717))) (node (node (lf 123708011454621) (lf 8412535038512355262492) (lf 123708011454621) (lf 123708011454621)) (node (lf 5570650179) (lf 1116992771199762486) (lf 5570650179) (lf 5570650179)) (node (lf 16175177957) (lf 1130534357481406472) (lf 16175177957) (lf 16175177957)) (node (lf 3424615) (lf 122055857782806) (lf 3424615) (lf 3424615)))) (node (node (node (lf 9739988966106397196292) (lf 119852807700487) (lf 111063962566726) (lf 9739988966106397196292)) (node (lf 90068884478223274941366282) (lf 7896026213243641315372) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 44535388921925) (lf 8043681241621995257920) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712130775) (lf 1130514567882424352) (lf 16712130775) (lf 16712130775))) (node (node (lf 83417800140907063963435012) (lf 7895981166252251250712) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12282388643) (lf 8855473077860397006892) (lf 12282388643) (lf 12282388643)) (node (lf 15101255833) (lf 125351037141068) (lf 15101255833) (lf 15101255833)) (node (lf 3211535) (lf 1130511271360757822) (lf 3211535) (lf 3211535))) (node (node (lf 120407060603027) (lf 1035911484024717336) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414164371814629402) (lf 8486529193584326639668) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 7181475939) (lf 1080981565830152278) (lf 7181475939) (lf 7181475939)) (node (lf 3350935) (lf 12349177868) (lf 3350935) (lf 3350935))) (node (node (lf 12013887651) (lf 864776895462899740) (lf 12013887651) (lf 12013887651)) (node (lf 55531042054213) (lf 1026920777712959542) (lf 55531042054213) (lf 55531042054213)) (node (lf 7449960495) (lf 1130525561656688652) (lf 7449960495) (lf 7449960495)) (node (lf 3424627) (lf 130852622024736) (lf 3424627) (lf 3424627)))) (node (node (node (lf 95118293049477) (lf 123151745384459) (lf 95118293049477) (lf 95118293049477)) (node (lf 95119232770189) (lf 864785691555921964) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 105560230494272) (lf 7449731143) (lf 7449731143)) (node (lf 2056429) (lf 1130525563267301412) (lf 2056429) (lf 2056429))) (node (node (lf 1237015) (lf 8855247886883911794712) (lf 1237015) (lf 1237015)) (node (lf 9002857885867424645268) (lf 900818886352912436) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 6107586587) (lf 1080983764853276748) (lf 6107586587) (lf 6107586587)) (node (lf 3195163) (lf 1130534361642156102) (lf 3195163) (lf 3195163))) (node (node (lf 720662262378037388) (lf 1080947480969691160) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 4362592303) (lf 7379562420672666271798) (lf 4362592303) (lf 4362592303)) (node (lf 1603336999258325028) (lf 8855473106447699329120) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3490121) (lf 96766955749396) (lf 3490121) (lf 3490121))) (node (node (lf 99517413499043) (lf 963856087936237596) (lf 99517413499043) (lf 99517413499043)) (node (lf 98530627489893313900199942) (lf 1035933474257109050) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 141303419363505) (lf 1130507970007253012) (lf 141303419363505) (lf 141303419363505)) (node (lf 3383707) (lf 828759099868315690) (lf 3383707) (lf 3383707)))))))
set_option maxRecDepth 524288 in
private def p34536 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4228b0c05f000a042215cc2b90125457e03c82b522bb1b548a4c7f90e6144fe89f8233227e076c70486810cfa066c0cb8193031a0ecc1c68301046a38648a48eb8a2b745540495149a29e45228acc7e70de1329665485d71949455e33f867d0c11455637891538fce1b828a4cdad00a60a6404f8e551c6e452409280b10dc6426c08442b98dca0ae48a8c6bb0e6d002600484008e4b0a6433d82b521fe1cbc005805300ae1aac70a8e1d0e4a429c12f85b51c3d453e03880731c6545360228084a29739cc1388ea6a28f1fdc377513f8d0219fc0ed82891c12066c0cb8193031a3ad4039829f227e39c47078e2f1c9639fc0518481228e448c0928e73047636928a3c16302ca02040218deea27f38240ed8eb5053e01cc0c68197033644fc7298e171d8612048a191471b55448e0299122a28f08ec75c514380a600bc04e812521f3017c04990f90d9144fe70481db227e3ad40e4829f00e606340c9819703361a0433f82890cf618cc31582712286451c18c838d045e0e3c15a85a70e5e429c355872504be16d470f805321d5450e33d808b0146450c22c8e5ea293386476b80530902024a8a3c67b1c32014c8a184591da545163e58702a2870a7c039867b08f616d4566825f0e4e1abc36f8093014638b42828e64a27f0074340867f03b6444e14480849cf339e46d2841f1cf543ae14f80731d7e39f472f8f0304e2028c24090fe9c131a0433f8e0921d6444c89f91418512076e0ed826ca27f444c89d8edca27b1644203513b873a44e618c838ca263428415a51139d4644e4764913b1c1244c413d8eb7053601cc02a819b1e2a43c404986e10d661c748808301222544ee89c8ec9031a39ac04e8dbf032e44ec889d113071944ee31b862b04860caa89cd0eb1d0a3a8c0e38e0904de064c7238071227244dc051818d1cd544e6878819b1e2944de14a8055012643fc370838f0d660e3438e8301043d43ae8988e0904de09fc1408eb71d9201cc149819b032e063478a8e2b1cd643c402980a301261b84359871d21d63a8c87f9101071e0c041c650eba262382413f8eb700e60a04764829303363c5487881971c56014c0c68e6b0146024c36e86ab0e5e09bc15a838f21d60e32874d0e90e31440e87f90f1220544d63fb8718a263378c704912f031a39ac04b806f0d0219fc8988eb7051e066c0cb81931e2a38ac7238167226e049489a513780a643c48908093053608c47515135847e36fa899c7f90dfd44c66f18e09225e0634735809700de09bc33d827904da3a1401280350326391c0b380790da61aac37e819b032e117478a8e2b1e1202c42828156a25f1a0433f828d225b0a44895c1d904d944a63fb87708f0f1bfc35bc7f90dbd00360ab86ff0e061abc35b86df0f0e024c006844e9c13382476e51278e0e06a2890c0b100a64482704c2691d6e06347358e091d920e741c6830106360c647158ea300a6073c14d823d0486087c7428dbf0e3200bc04e8125224b1aac364805e9c1309a475b8e0904e23a141398de3008a39ac1208dbf224a058c040512580a2028c14980730336065c0c98f151c56391c8788125224702c404991218dba1b7c37086ab0d5e1acc38386ff0de206a40ab85290215447e0518055034e1c1c385870d0d561acc35b86dd0e321b3439a80930442019402f82bb0b220fe424280311dfe3c3c2168ef2a23b087c88dc6f322331f2c38f51178212017c37790e98fee1b22704d0e90cf618d4315819b032e064c0c68f151c56382478490a71dfe13642638abca22b1ffc3ed5113873a3b72888c03b0109443e35d8720a21b06fc2ac510ba14e1362884c8010f8b1fec3e251078e42441604986bb0dc9440e0c78f14a203073c10f50ff856a43f604990fb8e5e43e63fb86dc9c13391c7358e090d0219ec282898f21ef060c87ac18100860212704c16302ca059c7048de321e7010c04050f18cf611f423c87d79dfe429c78446c18d821f5a877c5270ab143b610590a4a0fb192483e50eb86323b72874c19b03263c5427d8e468e9b17c430446c58d8a1d32860d0c10e9d439e86590e58d8e1ff2871c11706554386325866ca1bf192434b50bba1761d3a86ec2cb21b719c417590d98fd6435e3fd873aa1a7191486946bf8fda1afc3b283928d8f1b1c3f48670a1ab195c1fd84c8a1a70b6417c50d18c821a6c33c50cf8c9219c2866c6c70ec1432e32a8696a19306941ca50c78d8e1d841ca50c58ec21d163ff87448e7b1cf41ca86bf0ec9430e3fe90c18ffe1ce285fc2c905d542f608283108fbf2b4428d8aa28df71f7c30f46c38d861bea85dc7ff0fd142e635f874906211e7e3ff879ea16f1fbc39e50b5820a132a859c2b303460e62858c3e500321db43fb86a8a15f1a4c2fb90ad8ffa1ffc3e850ab8caa0df418750a98036008c1f6427d83b209f413250a787921172852c64506860d9417b50a3856e428638c87f70e5d427e1b3868ea13b04ec036509b8f961bca84cc14909e5425e0a3843f00d942560a3843d00d9424e0c7908ea1231fdc3c6508f9b6a14146dc445587861152216c42d211b0f04209508b886a104a844c43b00d9421e21a8410a10b0da4347508383b60992840c66f0afa41fe3f587b38ff61eca83ec66f0d2a1fa483dc7ff0ff941e63268670a0ef193c3385075855e17f2839c2cf06ea0d72838c1db045d) (ReplayFast.packedGroup 6 0xb2c1744b1f95f247643a787ff0e7209bc1678b1f032609a4754825301be3a3c8eacecd23a308cc11b8e7504e23aea06fc19304de09a475480730322386c76680df04e23aec1218daf032a06247738e572286468623c919ba25e3b8a06fcecd04de39d41748241047a36bc75d80df1bb609cc75481d904d5037e04f91dd0322386c8ed8dff0156048c8cd91d101bd2c7e167830115f247643a787ff0e7209bc71c8269071a38cc0cb818d1c1638b471b91a306860e743748e351b3e09c409282e911f92be61c191a123b21d3c3ff873904de2be41bc8b1f04d23a9a58fc6230c6619fc8ea833706662c7c17481e50b1247a28eac6230c6619fc5c791d505d207948f04af9a3420dcc31b862b15f1476631b862b23b20dcc8d08363059e2be616591ed03220de457c91e3046647541978b8e95f318dc31591ef23aa42941948af8a3df1a043118637163e2e3c19982f6a3db09bc8f3c2691c65468613791a107060de48f38e2f1c6e47ae31186330cfe16248f48b8f17be07b48ea51e9866e0ccc58f81ed1939479e71b823d1c6a09cc8a68dc6a3430e0c8d04e8383da3a0a8efc6810cfa477a8d0c19106ae0dcc31b862b06f246840f291e304660cbc5c791d506a22fb417491e58c9245928f1c1910d0218dc315867d23c546860c886810c6e18ac33e91a123c70ca45c791df83120eb28d0c63723420ccc8528b8ea343064431186330cfe477c57c8b8f06a22fb432491a123c307b42c48bdea3bf188c31b86330c5619fc1978337067e08b458f8cab0b12328c3248c9d03da157484051d986be0d8416b82cf0596094c0ba46eb83220ca20bac6eb02ea064c6cf8e370dd3090c1208e3504e238ba0bac26f1c7236bc0c88e1b23b2376c8bc91db02ea37fc72b81210322386c8ed8dff00a6042437786f30fee1f2c374871f01be440401b8e8f046a39d28ecc27504e639d411f8eba8dd7476471c86eb0312395a375c1911c36027409291dd00a209bc02f86c90d961fdc3fc87190dd6440474780df1bb609d41398e7504623aea06fc67b23b637fc06f816302c2006c04051db8cf6476a8eec67b005600b46ed8dff23b702ec0bc8160a3b301440398193032e066c0c68e0b1c8638b404e812502121bcc3e586e30126475e23c912f1c7d475619b834315f1474e167838306bd1ff63ff87fd21bd474637587f90d951b1e165835f0d8e1d3a8e7ce330b6a38fa847d08f1b3d470630885eca307460c15386810cfa473c8e0838ca39f460c8d486370c5647360cb832aa39718cc31591c98b5a17c28e3c293052a3a1a8d4c2a70d561a0433e91a9238306341d951a9871a08b42f8518384d20a9c8c186ab031a065c0c9819b0be217b48a785f3235208ec2d186af238e38546ce8e25052601448e090fca38f1abc8e2c0531d6a0a4c87e91c39e26470623e8479237f44bc77a51a98cf618cc3158e131d0e393c74e85ad00a60a4c05190a721fa11e474a4dc188fa11e48d4416b82d646fc6e081651b8d46fe0b781671bd105ae6f68e2d02d637228c1d1a3230546f60518dc8a30746fc8dd818d042e09a4319862b237a026405380a30be2372473191830b5937be6f781211c1d46fe8dd818d04d21abc8dec295042e0154319862b033617c42f685f3032616b48a783f5237a43f48db84791d6146f614a80550be217b42c885f3214644fa8ddc2a70d5546ce02a86e30e3e024c2f082269b9746cc6e58dd0a373049402f51b78cf63ab48538eaaa36b1f9c38e51b384ee09cc73751b18e1646be3f386cca35b19ec6da90a71b65466e02a919aa35719ec23d847f23533a548538e92a34f014c049915502211aae35591a5a25e3c1a8ccc7ff0e9d44de1348eaca1d709b4012845c8d5f028c04f8da08d573b1c87586ab01461abc1cf8e688d5f1aac8cc9137039e38242da805500ea3b1c14c867f0cfa0e3418091010e361abc393825f055a0ac43048ca88d57382489b919908f601d43558ec6994b328c2e78ca4a3470d3c359c33d07191aae02a829901261b7437086ab0d661cbc38e913f22020c041c6838f0b9e0aea8d0c2e922cb43643375137a2ca3ad413791991c1211ec03a8ec704da06340e29137014639a28cfc72722920ada875c091032e06348754dcb84e2372a84ec03d213946765f585cf17c9466e016805ea333024475051979d2a165c77a51958ff21b5287ed0fd056d464e2cb8efca32319ec7188e3f0b2e429c71e518f8146063c727518d8dba024a8c5d07b0f61445630f91150f6146260228080a30f01cc02a81cf227e097c8c2c71b0ff21c9a8c1c03b086a01b28a9d1530e3946060df83b2a2ff015489f517d82ce024c03d917b8dba1fdc3695179807602028bbc5cb189904d6340917500da04d40978180a2eb1a048b9c03b007a061256fc5cb15bd1aee23d847f1de9002638c87210d561aec3648779001145c6370809280130024031516f8fce1dd28b6c7210f5a1de28b5c05500ae3a4a8b3c1c504d944fe0e78220a25f19ec22c50eb8d0219f431b862b06560ecc1c64725877a131c20340919c12459c89f818d1db60a7c039912f04d208cc18c823b071a0e3c0cd8197012243ac3928dc91b8a372c8a18d98a1d7394c7388dab2286385a392c07304e6026439240918cf6024423d848108fe43ac8b4d0a71df1459e89f912f22cb09a475a51638de2)) (q (ReplayFast.packedGroup 6 0x62433d92150d222e1c42982c30bda39aa6f3c08f032606240ca80510cf6477472b8ee7013a049402f86c90d9a1fdc3f386ef0e16042408780a90a5a379a90ac67b06f22dc2909ce5f214e3972906c70d0de6014433d81250212043c05485291bcf05840b181a88eb71f2c3ad485380a219ec0928109034e02a4906408f811e06240c9819100a21a0433e8e0d1c3602741508de7075e48241c890c70706214a863c191031238340c98e1b07220654712920f01261b743fb872f057617cc8634de783220654712920f0326386c15081891c1a02740a780df00a219ec90880930dba1fdc36992131b8a00ac90a91d11bce02ec0b0816300f601e4137845904d2387c70a84630b6a388c8518e2aa42b06449098dc500560654712920f0326386c15081891c1a0274028921121f1449689286dca42706440ca8e25241e064c70d82a10312383404e80512422024c36e87f70d92476c6f3802d024e017a908c07300de38548ff8dc4a41f19ec23c847d1c3e429c70e408f8312064c028867b060e477472b809d024a017c36486cb0fee1fe436e86ef0daa482c047829505363aec754826923fe09b41378ddb004201e4906c16302c1482e0c981891cae049404e81951dce014433d920b1bfe02ac08584c71dc2429c771807508f2024a905c1930312395c04e81951dce01448ed8ddb00de468404952099d760c1c70b5207816201cc1ac830702aa47bc8ac87008d6f006404986b70d594816372825d0e5b1eb4396512b9ce244ac75252038636382a900d2011c8d09e60ec8278a4030d6475b476f8fce1dba3bdc75f0ef547fe13d8268a2f745ec04951fd8dbe024a3c3c35901261e1c0aa50918126124484886dca3f702740c48e4ea3f302b40558e310322384a8fbcea506b23aea8fac9ab0731375e0b181672352375a13cc27904d5474609191d0a3e746c40d351f1813a02547298e4b235237228f7c0b1021147b6039825ca3d706240c351e986f20e4a8f1c6e5012611e48978e5ea3bf20043a8c7fb0ea14766028809d034e04248ac870a8e571f2c39551d1824e383236dc7ad0db546a6140918893571fb43b248fd919623f45a380d51355232e46580d301b22862465c96101b6232a8c1c72d003243363d686b8a18f06440ca85ed1c4a1a4471550a38c0217b2705c39d07191d3e863874e8fdb1fbc3f64bd98dca024a436ce390322386a403c7a50f5e201a3cbc7fb0f2d1ba609082ea82eb0b2c17540df81be05d4851886d0dd23baa585c26d1d511ba60c886810cfa1ba458591d11d052c2e34086370c5619fc197832903b608cc19b828917b11ba634086370c5619fc1c78bd910c60cbc19481db0dd1218e1c78b0b10c52f6653b8379151121b68518e3902ea037c340867d1c1638c443683ab075e0cdc5ec4e0b9c721a0433e81db1c16433453b837915120cdc1d550cd8d0219fc8664e0b9c721a0433f8e0b219b0a241198e369d072c2c6004e0b9d0629da5ecc67b0316063c0dc8e0b1c860c1c5e9852b17b121b685190cd10da062c71650cd9c6238e431b862b1c160cbc1838b0b16f121b6718805502ea38d48518e39052e037c33d86370c560e440518c0110da324458590ff065e14cc0cc8e42a14705d406f86ab032638d48668e3100aa0a548c1838d0be20c040c685910bda38b411285f30146428a8c1c17501be064c71a90cd0d560e3c718829500aa19ec0c6819b1c5a472c72180a3214e38fc03a847921fd43368c186810cfe076c8d486e984660a220bac0df02ea064c72241759c8a05d431b862b03221ba411b832f1dd62c2c15e8e8387062992585c38306f22e3a490c393219a1d3a374c19102ea18dc31583290dd20af44908a648dd318dc315832902ea1ba45c7892187063b32374c17506f23b320bac6370c5629dc15e8c0102ea39140c886e906524762374c6370c5608dc1978b7906fa3baa129c5ed0b5105d60c9825281bf037c0c980df0dd205d4129ce37031a38b48d18243032e094c49040df8dd205d431186370c6619fc06f8e391c6e08f47178589188e07b458590a506662c7e600886386fa2de206fc6370c56064406f832916f2477c58f8c0081bf064415386230c6e18cc315867f046e08f4197858916f2311c06f8c0106863a0c58540df84de09a40c8837d0726386c7548e8f0ec60a6c18290d701bd1ba60ba86230c6e18cc315867f0dd239140c891e310c63aec8f48c0106fa2de4197833304662c2c738858903da311a8f4c6810cfa4742431c6810cfa218c60091d183120eba86cd0d905d1218e8f181910c6e18ac33e867f055e314c431837d16f20cbc116874c90c70ab4154826f04d2064443188611c363aa48e8827104e63a3c73a8ddb039e09048ed82631b5e37fc39491dd02461f9c366805ea3c7064434086370c5619f41d58329180247665bc8b1f86fa3b32374c26f04d2064c7198e37234606340cb86e9124238b4129ce0b024a367a0bac1750326094c71b4af98ca614b434b425382ea09bc1348b1f23b21d3c3ff87390cf6468c0c681970326066c7168e0b1c66453c72182530dd2367c092891112e60ccc29988fd228647820bacb1f15f247643a787ff0ec205d475d91e3047a39d41c991eaa3c72be47664175963e2be471c81911c3609bc1348ea904a647643a787ff0e7209c41398ddb23b637fc055817523c3) (ReplayFast.packedGroup 6 0x38c403891ef0dde1bcc3fb87cb0d921b8c1118093070a39b4429c02f00bd0e1604e805100be00a40158dcf23520204744827f238d0dde0158852844719ec31b86330c5646ac6e08ea31d3a17c40cd832f1d1e4854431844b1d2a429c2d64161824a0274047840302c238d41118e2f04f20ddc7194223824a02740478051038e445c8b082a30f5a391c390822282c3100c0b08125013a01448f786ef0fee1b241c28dd30056017a201c125013a0a5488b438580a204948f786f30f961c7c37787f70d9202741c2911700be0a8c003802f0806088e1118c358b2217c2429c16700f1100e75b82791d090e16092809d06ef0a6c88b4107820e1a040cf808f03060586028812502c247bc37787f70d921bcc3e5871f024a0274028911700be0a5414d82a3000e00bc895822323fe16442f88eb682c3049404e808f222e0a5414d8e3523fe38ca083c08f02c6049404e80ff00a219ec7188071016247bc37986f10f961f9c371870102aa055c08384591d29041e03886370c56141474e819b065e3a3c43183770896024a047c67b0c6e18ac0c88193032a062404790c7020e0e1419791fb1d1e3a7472791b924163a1c134826d04de0084012816108ba058c74a807508060e4490a8e89241a47fc3e58dcf0db201e2201c125237247ec0d391d90e1a47e43e58df30db2476c03c8dce870b19ec0ed840310a639e41c2485380e601d436ad12f1d590e1620181db020e431c0c481950326064402886d51d52394404e8125070a024c37088530fce00148b1438583b63944315867d0c6a0a9414b8eb71d4a17c42f686010b46156475784d91d56152426383851869214e863818903b63944092809d10a51b56863818903260644028867b0daa39bc8e881251caa395c3b88ded053a00ac05d809302c21b740b187f70da601e413991c49cdf1b5408390c703260144737800523ba042414e915a8dab062402c809d0d5e1b547294e6f8312016473791e3032639bc89290f980a243e2892c29d05263aea737c403218e053c06f8189032a064c0c880510c5619f431a86d510a6024c14e829f04b2395c77685f10bda18042d185591dca13647708549098e30d2429c05122491dc66e491db1bd91b560a780df031202740508e63225e39bc72f440383b6041c8638189032a064c0288ee71cca3ac404e8073053a100c04986dd0dc21fdc3f387070de2214c1c88ed7046e3b0a201c195241e44bc7814107a18e023c0c481950326014433d83010daa3a747738e6503b602740928eb11dae01cc14e82331cfe00bc0e4914300be1b243fb87710d52483c78190a708ba3be401283b5078608bc00c8eef0b22041c20f8402a41f11dc23d8ef91e2a1dde2d185f08dab431c04781890326014433d877723f63a3c72781251b8246e49058e8704d209b41378021004a058422e81631d2a01d490787f90daa01e46e791ff1d120e4414b90fea41f1b7c384809306f6069a905c08f2372370486381891c9e04940c98e8f23f60144039829d21f146e6015802d1b9e476c6f94dc18cf637023bbc67b0eee39e623c848108fa43c42f885a308b23bd23bbd0c70312064c0288e790ee21fdc3648777005e482c8dc8e56a4171ddc0178e790ee21fdc36481db218e0624028920b1ca246e604e91b8a41739e43ba87e70dc20624028805900e60a749088093013a1abc8e2c2371ca539be2da90a31cd51dde73c87750fce1b840c4819300a21ddc1198e6f1cea392c039829d241d1dde73c87750fce1b840ed818903263a9c3bb8073242239d23bbc193218e076c7538e790eee1f2c37987750fce1b84180814f01be06240ca81d7045e08c48978ed300ea16d490b85ed0b4617cc9088e5724163aec04e825523894846028829d1caa483e04e80929cf70e4415d4e79a18e483c9088e7904663b6a73cc05100b219ec73e90a708ba39ec1da83c3098e39e41ff4e6f83b63a9c1198e6ea423431c02881930602483c89e81db24223ad289ec67b1dc6429c22e8ee1004a0ed4263913d045d484603990c703120a748a18e68a41f076c863814f01be06240c98075241e16d47548e51054a3a9c11991431cdd483e18090c700a2483c90885910e4a485c2d18e7b04663b4290bce8504663b72908c22f0be2075c742520f80ea076c8638189032648442f8807503b601442c887250b463b8472e920f1d5548467768e6b1d6e483e14e9142a2cf107c20050c7832238a26f3c5490921023e0c4819503260644028808f1bce383470d8e25013a0a8490790c72422024c37087e70e3a440410f91671c29431e0c881931bce386c15081891c1a027404786370c56085c19780510d0219f41d78e17072221148634de78312016490b8de723c702743578e529bcf023c0c48195032201446f382a1222e47440928ded1cca476c6e4806f243e1c843d691e2a43f440410f921ba2ce394288bc05122c21eb4390821f0026001c88b5217811e06240ca80511bce0a8490d92171cca04948b087ad0e42440410f921da2ce3ac28b0c0510d9e1bd48b0521b9bce0a84047818900a2027404a8dc923b647fc6f68e51024602ac880911b0211485e6f382a1011e014490b87cb0dc61c7c10f8225001e164404985f1243312048785217811e485c9069218a2a7454c1125219831239a290bc70d0de6379c0478191032618dc3158217065e))) (q (q (ReplayFast.packedGroup 6 0x104c20d80628e3f1fec3ee861e8de703cc001818d071a0c0402d829505360a8c7298e511cd609a415f85ec80b7014405886f31cbe141423c807100b2487c39087ad0dca1ae437a8705012647bc08881570d5e028402d84c1098e058c7318e5d23e210cc0e38411076a0062379c67b214e117472e8025098e09b40888e510de60a6c88c91008d9b3b9c0c68e648ba303cc00180ff011e18dc3158373060e0cbc90a88630ba21b3436c8f128ddf19ec37782250e421eb43728093089617747818f15214e472a377c5910bae17c478a46db80e20a84028835902a23ac4136826923fe07141378ddf043e025401580790db61c8236cc3070542063c058807100a219ec3778e5d0db2398c2a685410982044437987cb0e3e487a36cc18f00a2028423886d88ddf063c03880510cf6429c2688e5f0a82112c2a68e6301421b6604986e10fce1c7490f46cd9c86063c71645d1860e0a840478e4506e603fc0478527033a48541bc81b7816201c4299852b0a62469c5b98b6f036e136c481805d16d103ce00180ff011e19ec31b862b0c6a38c4727818d031e0cbc7478e9d01e6041c2828e95214e117474984d9004a131c1368e8706b20e161be8b6e820f0df490a40f38006393c0c78e9d1b8203fc0c68e8f0c6e18ac197808f1c6201c4028867b01e63a8c2f685f3020e3a1c1368269004a09bc22e8e950a0a0c0c1608e89013e0a5c15c43038cf62e1c1c18bf8820f000c727818f1d3a03fc0c68e8f011e38c433d862b0c6a0d640838bf90a0a14c474a910b17ed041e0018e4f031a3a3c14e80f31d4617b42f9818f1d3a37040d881071d1205861d28e8a820f023c718807100a2027c15c826f04e609c46e791891cd903ce0018e4f031e3a740c680658d223a3a001c303020e000c750400587820fb2001c19b024a027402883850db203cc385870d0fce1f2c36686f10e3a1b8c39a805f024a0144002810b0982049404e805100ca106c001912b1d860a6c89f84c70b22105c75e40038056001c0018029013a014414a88530576024c11081630be617442f6911e81e70e14092809d00a2069c0b180f30dde1bcc3fb87cb0d921cbc371871f00be00a4001800700560584429c295056a0aec049822104de17cc2e880810bda378a0b0c0831ba503ce04e8125034e058c0d686d90cfa0584180838d0d02067c1c283b30336023c02880f30162059c085852d1bbe39fc022808281e738bc721852d021602a40558de900920bd40a180f28db30e14092809d011e01441c086c90d9a1fdc3f386ef0e161ccc0d681a70db238d414a82b504de09c48f346d982c6066c058816502ce042c2968ec31bbe380c14a82b504de43ca1c2c1610602066c092809d011e01447058e371dae01c405883851ce600bc0e383810d921b343fb87e70d521bbc3858019021606b41da84c1098e15247688ed5086610421c2c08f1c6e01c4092809d00a209e46eb8ea722420a6c0498479225e3b4a1c0c05110a50c0e0838125013a023c02883030702100c1c28e391d7602c48f791d90dde058c0b387f722c6376c3648061235200bc73a438586060e04092809d0542445a1c0c303033e03fc047819d020e049404e80511c623a3c05891ef0db247643788dcf02c605943f38df30eb243cc8ad8e87053a0c261ac83888607067c07f808f033a149c0838125013a01441c28e311d1e0c241818e8b0db2373c1c0816302ca37cc879915b1d0e0d648d58dff0286245a8d5c08f1c623a3c7438359053a09bc6f98e8b00e20144340867d0cfe3a241d7828905ea2bf417587430ed6202487f91ab0d25456e137805123fe09fc7448e6d052e00bc15a805f1bdb46bc39943818db2373c0478e31020e049404e8051034e37b4386838106b21f2c743873504d247fc13782b51d111b660478e3100e2041c092809d00a2059c0d38ded0e1a0d643e58e870db209a4137802b00f137fe03891ff23523a1c736829d06b207246f681651be643cc13782c104ba17b43938ea30ff246ac8fe4ded816201c46f68154870b067c0478125013a0144340867d060e38e47668b0b00e202c41c281630306456c0d383af0e161c348ff87e70f963aa435886cd0de21b8c14d810b012613046ff80610032106c1fb83b508223b826ffc02f047a39d21c2c3071bfd041e1c7810706020e341c2830722b637fa8dcc42f082137fe8b1808f1c7202c40cf80ff033a049404e80510cf646e403086c90fee1bbc08584c10a82150c6ff51b9805200ac0418dda9bff023c71c809d00a2018436687e70e1637fc0d44b0b838a073c5855163833e03fc047819d0836458c8dc8ee4a2c710848b184d11dc146e60478e390162067c07f819d024a027402891b902161bbc3fb87071bfe06a42a184969bff05940b38dff0446376a8dcc67b098215342a0515b811e0c041c683071c7202c40cf80ff033a049404e80510cf6058c8ad81a90e161f9c36686f1218e042c260854122c615347725163883610842118ee11dbe45861e08410a2b7067c0478301071a0c1c71c80b101fe067409280510cf6150c2a084c102161bbc3fb86c9218e106c2688ee10842125c77250c7824a39e604e8e6f80a201926f6c67b0e021bfc3f387f90de21c2408581a90982150c2a04385871e041c180838d06fa3a3a111c0430105041e092809d01fe023c028810702c2) (ReplayFast.packedGroup 6 0x19ec2808c3c88a3076c8a7815390c6395c71c8eed1d523b9c0c591a11c36024c05886df0ff21bfc3c181530b6a14140ab852308a1054e8d080930dc21f9c3ba867b1dc644f485383011dc2131c8d34015800600542f6809102a60e447754153802a000c2f680910cfa1a040cf83af02a632940ed8453011e453c028867b1bb6174c9008bf9180243fc225912f1e11174e047800303b6453c02885d29bb7023c00181db229e014477685d38ba643fa652ceeb055e17b400181db011e376c6008e83240208b46524ddb8bda000c0ed85cb1d6e09c490b41538cfa1a040cf8003002a17b404883af03b6023c33d8ddb1bd2324c6018ca904ae3adc7198ea90d22054c0a883831d62066470a812523b137a60ed839123aa3aa26edc00303b600542f6809108a619f4340819f075e023c0288ddb229e0ae46018ca90bba48047764ddb87223bb46ed847b2335376e047800303b6453c02890fc802b19f433f80150c111aee35d8eff08ee3c2200ac0030be2168c2f9808f03b6453c0288efd002a11dc8d2486d87220d645354453a24a0a5c75441b78006016e0ed8eb4802b076c75a829301261b743fb872f1cf60aec775838f22723b6a001cea108a600542f88591036e062c02d808f00a2000c4368e431cca01c404e8de91be63b0c1c88853038a073c6ed4df38bda17c433d86330c5618042d68f0b214e11bc7814de981261b843f3871d01fe44fc90e4ddb84da3ac2436c453002a17c42c881b70316023c028867b10da38b404e91d71bae09b401281c508ba03fc03a8e3e9baf453c71981cf01fd21b622980150be216442f681b70316014433d807110da2c2c6e080ff08f211f49094dc1813e028472986011cc52c2e0e281cf1b8121b6038800308a600542f885910bda014433d86330c5602742d683f5214e21b40e28013039e09b48db84790a0a024c36f86e10ff21f9c37f871d02b20e0c112486d8be603fc110847308f21c6478087f70c021cbc73d8ebe8db3024c1c890fb0575000e22980150be216440db818b032e016c001805110da395c5858ee700e202748d080fe88a700542f681b7032e114c150829505363aa41528eba88a700542f681b7032e3a3c14e82971d0e3a24152c2bf04d100560db8197002a019603282a3054a3a3a032cea305423bb200acf1908a606dc0cb805b011e19ec00a8e9d1dce390c0328eb106b21b6423d847f0db745a478146d980ca3ac40e7808f1c8601c4028867b01261b7c37087f90fce1c9c3ba82630b6a3c0c853845d1df20ed41e1859706ef459c7774065811e390c03880510cf609b401281c503b2117473f8f03005e11ec07f80930b22165c36e8ef90fee1b6200ac453036e065c1bb80150db601946eb81970d222c2a6ebc48100a201c404986dd0fee1cbc0cb80ff0d223aa475d826904de173c15b47dd8a0a3afa36dc1b7032e023c3488e38802b19f434081b7032e062c1bb83af0902023c03980151c6238e47168e35039e0e446eb43778902114c04780510cf60ddc06f8e310db6453c71991cf012616d4853845d0dc2464471e83b507861f9c71d877522cd1b6e047805104da47fc01281c51b8e01bc015809301fe1b742c885970fee38f436cc6c90fb90dde0db818b032e0ddc3488e5686ef1204229805100e2024c00a86dd0fee1b4c0db81970d2201c4754826923fe09bc1bb8dda8d9b16a420b40158902114c028807101261b7c3fc87830dfe06dc0c581970cf61164038848106121a4477185050b6a0052184c67b0612395a2e8c5b51879114e0db818b032e016c047867b013a027c04a8e2d1cae39947358e531b9247fc8978e510613397c1ac85b50a0a30f20dbc0031c5103fe883822081e7027c0508e170c02388a00ac453002a05a40ab405b80060664714400380a218dc31580ff000603cc2e886cd06e60a84183832f1be6016c6f48095036e063c36c921f1b921c748ff87e71ca21d6418441b7860e0dcc07f808f033a1b6c0588307054201440db83591c06089410f8591038a17c41368e758d223ada701c67b0e421eb437a81110a5a14c418181b9179937a61838df3016201c4150837301fe023c0288e03033a1b6c6f481c7043e1c843d686e50dea024c29a81109c07063c73446ef8cf611ec23f92128db70dcc047819d1dae3b0c1d283030db62d9a02dc00301e61744366830701fe18dc3158373065e37cc1508051054e027c379805b0db21bbc78a46d9860e37cc1b986810cfa063c1d783030db22e3a377c071054219ec7018eb106b22dc43778b789c0719ec1368269004a09bc22e90ff08f63c0a02dc05105420c1c04f86f31be601c4047805b036e1a4488192011bff09bc13446f38be217b42c885f30de608926f9c08f1c8937a60db8359225637a41d2830302a214ac4d981b3171137a675382791ce506de33d81b716e11b363668eea9baf0a8c028809f01261b7437087f70fce1cbc38e82bb044217cc2e485911949214e14a85f10bda16442f982210de7428415d46cd8006218c36685d101e6023c0c68e2d0de6214c14a829b0546394c7288e6b04d20b042f6485380a239541ce8e53013e214c73585f10bda16442f982bb0e661f9c38e8221227e486a6e0c26d1ca1214e2e386aa8ba3000c04785d110c6214c71c818d1c59218e0c7819b1cad214e00185d10d9a0e3c3798eea8fbb)) (q (ReplayFast.packedGroup 6 0x37a477f511993620de44d95117800636fc885c6911b71441e15e83028faf1f5c36b48638cf6218c7118dc508c630541c18ba2a207000c6d38db71b4a3664150803508c6026c87dd17b00f904463d686f5022143ce1218e18a1e3429c2e883030d220e9476e50a78a0a218c1838e9ca12342446d750a193620df44e44c0b860e38747158eed181538a60018da71b3a38a46df4ee78cf618cc3158eab0b623b9c2808bd0a123090c7664ef988922daa753c6370c560cbc001867b1b4e36746d7908f1d4d378e0b38de29def3c5433e8ef8994b0d6477b85b50d22329277bcef71e293be62ac8ef91e1d3c062da8e3518a53bf628085d09df319ec1ac8691187215247354ef78d223c6277ac243064d3b9605280fe9d53000c6d080a51b6d3a3e754829d05363a3a754cee51d513bce18080030606423c1218ed302b3141476b401384ba004c0e781591d2a141474e46ed8f961bb2776ceed1c553bbe249861088a744942298ea49ddb16d470a4ee79d6e165c7434ee585423a1a770d1290d913b561c88bf89d7b09cc5394303820e0c0a75dc39106053a9e1ac830716e139d633e867f238135c633d8d730bae35c23c1c0930f061b7a2e8c67b1df23ac478a90a706b217447814c338cf630e42968c329cc7454c0494e5d8536440272dc2c104d1395e3b987838ff21e0a721ce8723fe373a71ec09322aa042a71ac5f30b9e45dc6274e33983a175c60d4e29860e38962da8b789c373adc8ff8de29bbb108c2474dc186e61a0433e8ebd031e39741d78391180100566e080151d5537061fa8477002a3ab26acc29705423a22652ce9d1e2a18cc3158ef90b62302e2cb8c4c8ddf38247764451a35e1ca2184c46f00a20ef42108400836f377414680f384e621b2047c26d004a023633d845c802b18cc31581db2391000e0478015013e02840018e351c8244bc851845080070054050809f000619ec184818d031e02348978d591b8206dc0798ee71e063c541ac85d081e706dc6ac912f0612063433d80f3187a302c34886ee9817356433d80f30006005404f80a1011a37041848f0f181630cc29685551871302e047800303b6453c6ac8309031606340db8015013e02840468dc1194a1c043f386f11c5602c47878eff00a219ec260810b0866017460540f38612063400a80a1011a06dc1ac8ee501e63b826e0c5ed0eee3af43008ef69ab302341848015014244bc6ac8f0101e63bd26acc08d0612063c2828ef9002a02840c78f0b01e710cc2aa8496811b0c240c7818d0316000c0ed867b0c5618d41fa84d901e602346ed8d5906b230f46198de90b6a44bc6e04de99e2a131c7154d598c6a18ac1fa84d90cf63b9c70d8eed098e44bc3778d589bb73aa436ace751d6102360798309031e063400a809f0daa44bc6e08505011a3b0a6e0cf09088b1a44781408d8006076c00a8309031e09840c686d506b2062c22280b101e60234047914f077a141478a85b51bb608c473f46d59dce14148cd4445a25e218a130ceb10a0a1b52079c6350612063c315818b07ea13640c680150142027c00181db0cf617b4079844504c237a430091f71b823b0a6f4c67b1dca3c2c1ac8dc1898e30ca130c015013e17b4184818f04c21f763008ec3225e1f72130c309002a063c050867b1e16141413044459d4a18047574309802a027c04e80031ca60c2489d8e548613005404e912f1cbe000c0ed8e511b8239ac2da867b1cae0c241ac8c3d088a3072184c015013a44bc72f800303b639446e08e6b0b6a027c729808d011e453c72b830906b239940cc8e0d0162376c1188e4a9bb7014401781c92306098a6e0c015013a37042f64ca59c563bb4058835902b11b9e373809290c738942828e1e8eeb3c5428287748faf1f9c35847758cf61f5a392d1b70a0a3ac2377c5b51dc51b6e04986dd0fee1b240314015800600542e9c2371db5114600181db011e101e06f91cf1c8d0dde042818284c3116478041538a924242048d1af0f1d0056763808f0006076c8a780510cf602442f885910b46054c14b80150316063c8e180930dc21f9c3ba82611e2638a439284c71e0e101c1da845c84c3023c00181db229e0a5c02880930dbe1fe437f8e3d1df23aac70e83590162056428291be802b00547344153802a39a40c68eea81230054047800303b6453c028809108a6054c130800303b602442298015011e453c02886810cfa174c36d809308a21b847168e51075e1f9c1ac8c010eea16d41bb46db88f61b6a228c18f002a000c04881db08a609842e9808f229e014404986dd0fee1cbc3488eb11dae08cc2288e7e8ba7023c00181db229e01447358eb7031e3c5487880930dba1fdc397921708a309c415a42618006076c0488453002a023c8a780510cf611441308e471cd648040c5818f1c563c5405890f101261b7c37087f90fce1bfc3ba81590a0a3c24853845d1dfe0ed41e184c707fe107c779426180a2023c00180150122076c2298451229e09842e985b50db6024c37087e70eea0dde36d80510cf61a442eb8377031e397c853845d1cba0ed41e18401083e396a1bbc0510cf63c0c853845d1df20ed41e183768db719ec37784810db509868a780df04c2174e728818f0d223ac2130c67b06b21a442e982610e4e1fe436f80930dde1b6e23f818f0db5098633e867f04c20abc3048c528ba7) (q (ReplayFast.packedGroup 6 0x1414183815514c209046e540138bda17cc2f8859100ca356403886810c6e18cc315867d0cfe0ebc0098199065e0c0c079844506b218d401d86110b5a10d4036811f0d9a0974727918f1c260e4473d805318021cdc225910484bb0d640388055039e44fc390871d0f5a1f9c372872904c60974225826f012645e40518163240e3832366cd591d12385c9048055227e446c8f746358006369c6d58da11b3a0e441838b66888b066422240f38cfa1a0403283af0c6e18ac2f8801303320cbc18185911ab201c433f828d030611141ac86350d9a393c0798dce8d9b015489f81cf00aa1c8438e87ad0fce1b94394826304ba112c13991bd012518d631b862b065e3a2472992090d9a374a222cd591d4a3a1c7288e1500aa0e4405183070de5004e032863506b2004c7638e9d0a0a111231ac0131d0d06de7568ebf0d0219fc0db416186b201946ac80710d0219ec33f828d0c6a0584139809914e6209c53b850508963a7404981cf240918d6001867b211e3af46cc45d186b219ec0c780030d0219fc6d58ec30a0a055412082891ce229cc13a91111ba515261ac8391180215245fc45b1872230042a4c44917e5101e37180928027015433e868100ca0ebc6ac8071080e3ad41ac8ec7088a141473283910146300422580930dbe1fe437f8727002609c473f82411dad111633e8681075e19ec5fc83911cd1101e001867b1b5236ac6d0908f06b23b520b0c6810cfe0a3433d8dd31bbe14145398dcb0482055634086370c5619f419383ab060504d626f84db00d9019600180651c7238fc6cf8e3100ea01541508135080e391c13c91ff04d209b423d8e2f1b8e09bc00e803502aa43ec04d80971c82425c71641558006367c23384631c76390421d82bf093104d671882a100aa38fc03a90a30be239042c8846f02aa47fc1368dc7038a04d20aace3f2146390423785f10b22472c71880031b3e18dc3198635088a026c0528dc71c5a00ec0aa818b02c1111615080551bad019603285b082c306bc0be806d047e032420581e3004d055660585ec826b026c07f406580ca000c6da82431da501960aa8065088a1a0431b86330c5604d41978161031e152413c91ff04da060c01287750ba201c4001867b1b4e36746df8da11b4a366402a830708f600d40b38097138645f422489ba8eeb1524136802504d209bc8ff82790c56055422280710c66440c2d48437082515260b086370c5604d41978155088a18cc7148549086a16a426884168e4b16d458f46d580aa481a366c16713611526319862b0cfa19fc30385a91d6a0d647808ea31c560c1c4e041618c6e18ac09a832f02aa11141fa8633033a058412891ff04da00942a491170ba316a4845454987ea18cc31585a91c35058636a835921e2152209ac155088a0fd40c5819902c2445c21a81350d9a007401d826d0ba11b36319862b00da045436645d18cf61b541ac87250ba21a444e88de31cd51c9628287751cca377c2da816713b1152633d8b7916e216d43ba41618332062c0aa844507ea1a0433e91170e4a15248ff818304860eb477981608a93152477e85050d223bda392c6370c563bd20aac1551e0d044618380b10542015433d8359039e2dc4113853102221c82152c4d5082105562f682a502a9058618189c102a244620aac6370c561f5c19785f10b2217b485180711d1e05840c7872510c60d645e88e131d32393c02980b108de029404986df0ff21bfc0aa816318170afc0434bd18006270418390f31b39218e0c780711d5e39447438e1508de029402a83071cc51c9634081830e4a0d644e08863060e3a647278c0b1b9d218e7068e2318163712392ceaf1ca23a1c6e88e1508c6059c18389b682c318dc31587d7065e428c22283f5033a058443183030e4a429c1ac89c090c717b40d882c1010d05864318bd106b22704853830702c12f4633d8eaf1d0e37443928463060e2e8a3ebc5ed054a0664851818b088a0fd40388e8f0fae15241ac8bd1194a3a740e78c32994b062c340867d0a0a0c0c12183ac986701540cc818b0be216448518df31cca3b9478545498cfa156433d8eaf1ca21c947588549179a0e0c61c4c0b82ce118c4e64bd18cfa1564001867b211e36e46db8da10a9230e24e0c67b16f23be45b847d78332428c33e818b0ab218dc315811b064e090c001908f1b7236a41ac8c32888b11142d8c0032121111631591cb0c6616c431b87d71d2a3c248cb8e5b23963c240cc84448faf472c032862b0c6616c435d916b00e21a0431b8ee7065e32940c78f191816094413c91ff04d209b40c1826f038a27045e88e931c26393c7218e6d077a02c40b38035012e00643eb807897a30c1c70e8e0d1b8a165c04b80fe93833a848c9867b16ee2f440a889c0981718ac31985b11c4a302c7504ca58c6e18ac773832f239632946ed8de904d13b9e31591cb0d0218dc33e818b0332445c1218327075a05641814e5b865e387c1838b7717ca0d641bc85cb1d5a2e3472d8be698170c1c60583591c29389677383591c4938a60018da906b238a20b0c1610605386e33e867f0c0e218c70d8eff060e3a8277fceff0bae467270dcea3060e19ec7878e1b0eea118c5d15103800636fc23d8da700aa440a77fc67b17a22f942248ba89bd337a485391069bd318ac31985b11d4218d431584d90cf614045e88bc12326) (ReplayFast.packedGroup 6 0x28c1c8914b21fd044603a81911c1a385c12e8391044d0436009814f0c6e18ac0c880930652037c33e805b0d020eac08840938026062404940f380de026413b803500f1024e009805b0126000c6da823b1d2a090473e81c71dc635640c88e1f00a60c1c10f87190fee1cbc31b862b065e3afc0a780df0d0219f41d78e5f01460e445b382b504ae09bc89b4093844208ec12081891dd619f434083af0322043431b862b065e088403a814f01be3564181844b089a112412e80f31ca6393c72583071616487c39087ad0dca1ae404980990ee202ac0b540f39ab2064408680f323b609840518391012643fc36e826f0fee09a48bc870702c6069a079c5b101e60ae41c88dcb21fd0ae66e98e711d4a09d401a90fa84c700648668720834f069c0908def04e237d2130c10d1d1237dc7389209038e44740e2425d8322383470b8e0f01460e4487f826f04e209a470a422180ea053c06f819100061a0431b862b0cfa36bc6d58d9d03120a5c02983af0d5e3684110839104d2076c137832f21fe112c75d422783b6015c4358e1d0eee3bb2110c0750322000c6d586af1b3a368402983910442366c0558121032a36e423c80930dba1b843fb87e70e0e1bc40d6810902160c0429483028443000c6d48dab0d0219ec33f91db1b320a341398a85032a13e46dc41c581560484084405b8006016c11b82391b5906de01183f082d700dc00c405b8026062402d4155800636b202dc00300b64242088c1110605016e009805b04861a0433e83ad0026064431b862b065e3b4c1818191029e037c088c4491c3204441838e8a822305545c0410d80a60154709405b8322000c6d38db51b3a0a8418380151b7e0654885401580ea015400190a31b6e3aa423780930dc21f9c38e8c35044e07140e7826d1b51004e0018013002a367c11d8e36802b004c0018111002a004c0ed86810cfe088402d810d047608d41448ed3031e0d6433d8eb91dae141453982711ce5043602d83590442005400981db000605ac08682331b5904360018dab0d0219ec33f8da5051204320b5c0032125016e02d8012802b00540098003022336bc11d8ecc802b19f43408221075e004c0ed8003002a36d472f81b70076076c340867f04c5005633e868104420ebc009867f04ba0054088816b086a182424c416b8026088433e8681075e097400a805b06b205ac0ed84530cfe1aec1308263846a444a130c35903b6453c319862b047608d42d3844504c61a0433f828d1d9239ac6e5886c8223005400982210cfa1a041d7825d03b619fc130835902d608d414482b9010a044215cc46f08f63c3a088c01303b6088433e8681075e005413083590cf6044442f88610892215a088c6810026076c110867d075e097411a801504c20d64229914f057208b40888f1885733c64131ce350571098633e867f0c1a19ec7528eb71ca23abc1c885f50a02324a00ac013044219f434083af04ba076c229914f0cfe1ddc13185ed0be217cc130801506b205ac116823b046a0c0c14484450a92021415cc2b90b62394c04c8dc88b63028c04b8dd28a9311dc2258dc0888b015c76842b981261b743fb86d30572394c7388dd302ce00d413a80788573372c87e416b8cf600f401d917502d627444ec8449139900567528e51002a3aac05180570db109862f685f10cfa1a041d781db045a0c0c28282610fba39941ac85b084c7088473a425d83b6000c33d8da91b5615246d042218ba6004a0b0c0031b79004e0098e4480cb010484440139dd601940c7801282ab0de44e0411186b21c92009c0131e321a44789410d84e229ca032c01300ca356403886810c6e18ac33e83af021a3a5475f8f091cbe01541c880a302aa3c0c0cc832f1c3e3a0c1838b6706b217742e58ead1bfe0ae2086c065021a066431b862b065e19f434083af022104360328013021a3b243488ec282ab1a4478441118a020c0a086c0650026445c734810d1d461a4474e410d8cfa1a041d7867b072204342808c910b96455c649410d814601546ac80711e2a4864282809302aa3aec37083010fce1c74120821f038e3a12083c055044103ce340867f225a09a2009c67f00ca004c13680f3038a00746ac86370c5619f40c585f10bda0cbc2c8825d031e062c0018da7211e36e46ce8055020e088405883071c0503ce009826d038a019408680f31d29043633e80650cfe004c134826d038a009413786330c5617c42f68111033204340b086110b5a10d4843853d092d05860018da71b421abc02a839110a504362c881c5004a00746ac80030c6618ac33e867f1b563a2470b920900aa02c411386110b5a1c8421a90870f5a01b426086f5023e0432088c67d0d020ebc012801d1ab201c4319862b0cfe06740b081110c2216b421a9087022a01b2088c0031b7211e40884161804a000c319862b0cfa19fc6d58ec30a0a18442d683030236421a088c0031b4e36843578055072243fa009c0650c6e18ac2f8859100263a5475681610316063c1978e1f02223c0a0b0cead039e03ce02a8ebf1cbe0e440518852802717b42f880650c6e18ac33e867f0026062c0c7832f01e60584753803b04bb425c3084161831e062c2c88d591d0e3ac470a80550a0a02c418381071c060892079c06501e605842e840f38d0219fc14686370c560cbc001867b1b523a947438eb11c2a))))) (q (q (q (ReplayFast.packedGroup 6 0x10162cb84049bef0a848b84df58ca21a521adc35b0e3d37ce7af80331f1100fe01f806c9aeb35d46a94d778a2635da3fec7fd0fd137be2af90809bd316046f3d07f0cdd378e2af857e9bbf14546714d758a2635d2680c51f1a0137762fc8ddb8d821fc218ac7f720ed0c3618686170629375e02480f89ba7168c11746d78ed21b5a6e8c5d10d95373e0298e3c9b97051c036422785260ad411391ec9b930a4c0e4827104bd371e8ae82b69b8b0b641b682f89b8315442854dbfa16e1d926dec2570b964042142c28502fa0bf26dcc38321cd36de2ac84e7093136d61a682f89b6715742be4daf8b3636b636c87b09b570af41d94da981da0be26d3c20305ed369634f868e9b43198486840fd895e142a07bc0fd003603da6cfc5cb0d2936761e484129b3715ec6ccc7110f8d35c634d868e9adf0bb430d857e87e716fc30843eb87d6007c1f94d5987860fb2652c6f505d130d61bc8360841f083c17e4c33822e302e33384d897a31a8c1618608963f0d9410582fe96171a8434749c185920df418849738c7216242c3804d078a0fb244ec3650d1d221616c82fa90db0d9417c486b8ea642dc0ba48638a4e142a2ddc5cb0b7521860df83ac90bf1a34343860690a71a8c16183b28fff15c42b780268ff701d403985ba8ff306cc2ac47f793560e523f7c8850a3e22723f3c2cb06c51f9603a80730fb91f8e3f687c68fc30af41d547dd8abe16f2007c0550ef245bc8879171001e041a3edc3c123711dce8ca87728fb310043ebcee100c51f3e3e78f29012a3d323e7c09d012e3c6a3e6c4af0a111f2e25785390a111dc613881c90ee11f2602380848f8700bc031431f89aa10cc08e8411062e0c7c3c3c3cd079618fa14ec073053a1e1a3e0c36d05ed1efe35d86788f7b011c3dbc75707d91ed621f849a85070a0c04247af8c5a14023d6c2d905ed1eae23987028f4f451c89347a58c021262302d10f0b1d180e30286030d1d1e8e2ae857e8f370114140c28101091d0e0e4825f0e8607da3cac0f501fa02f417b4709835201ec8ca87088f2746c40d4479185960d723c6c2e921ae1d8c1c9478b8216426c31a47898e06449a3bfc02104291df607086ed0c691dde8d780628eeb1914320835485170eec2bd428785161a3414347718526467c12f476b8f1a123a379c02101820be410a46af8de61aba3b4d1af00bd1d7e362861e8ebb0f041f7445188a2018a3acc6ff07291d5e1e383c50c7d1d263a287388e871c1c394432d80920cb239bc099006a09dc39b432d85ea03e2192c3250c620cb239dd16d0801016e02a805a801b01d4006473780de457a07fc05501fd1b1e32786c68e5f0a8c8d9400980ae0022395c0a11bb91c9e2398de68e4b0a5c73d47218536461a001c003211d018e028806280bf014402f406180a2018210fc055043d01f6037807c84bf01cc12f415780e2055a200c057080101e6037807887ff015c1ff440580ae1012112c0550449042e029810a821f014c087444f80ea113a03dc06f00f51bee3f786fa8e3b1fbc3df47198fde1e8a38bc7ef0ef91c4e3f787488df31fbc37c47118fde1ed2386c7fb0f15174e3f385d28e0f1f9c38947038fee46322d8c7f70b611bfe3b587688dfb1dac3ab46f58ed61d0a379c7af0f491bc63d7879a8dcb1ebc3bf46e38fb21f22370c7d90f811b7e3ec87b68d531ffc35446dd8ffe1f0a36cc7ff0f7912b63af84ac8da71d7c3e746cd8ebe1e4235ec7ad0f991aee3d687168cfb1f2c33e46b98f961eaa35ac7cb0e1917463fc85d08d631fe4388461f8fca187a357c7e30c3d1ab63f0861e8d531f6c30f45258f4e1492256c795095919f63c984ac80331af400c46798d72006231ac6b50031174e35880188ba31ab400c45b18d52006215cc09d00a20ae22c7c0551cb9042602981088b1b011c04145898c86162217dc64505f50bf632282fc8a1719ec285450d8cf61432287c67b0a1d142633d85088b0f190c2c3458b8c86163a2a4c6430b1514a6321858c85f3191417c42ff8c8a0bfa17bc64505ed14063208678802b110c00a4453800646b2226c3c90821112e0209094888b000c6da4435800636ca1d8c0031b550ea60018da886b3000c6ce4303800636ba15cd1f300bd09861b3828884bb0a5c05183910569089e8a48726844305f411141a78aaa070a0b5c72b0e0505663d6875c81bf1c743f3875881270ec434383a8802b004c0c98013002a0e3433d86330c56024c06f82c30bda35cc2d4816b1c11037e04980df002600540ac4093802600547058e37002600541c686330c56069c16185ed0125069e00981598336382c0ac4015802618dc3158015239905ae2e78d6e82231d7c3c440938b5238242e58d70802b004c0c680750336024c08882430602005406f809300260e740cd818d054e0dcc001867b1b42423c6d48c91187a0d6c1c987630ff61cec8d1833312e61ba45ab40158126004c0cd818d00ea0054088c27923fe09a413782430006367c6d0908f1b4a3664058803502ce025c03c81570da604363fb86fc802b004c0c682430006369c6d4829b0b6a00546df40938026480c00182431b39004e04980131da5016e88082572261004e02d81890025016e0498ecd0026016c049815500ea053c31b862b03220ca406f867d0d020eac181844b021a076c11a84530222114c75c8e5500a6) (ReplayFast.packedGroup 6 0x45a289bc37d226d0a36144828d040a020a2bbc3d10aed45de15f8610a2eb198c2d3516d8792115a8b5c5d71be91d663ac8808a2d3081c14450d9859243628b3c17505d60b245ba45af8b5e19c287bd0f70ea51c463e387111cf545961ba8314a2c70df418a515f8046007c07c42ed85920bb28aec6410d3a1a3a8adc4b1004d455e1538398a2ab47d433851538caa0df434a514f8aca192c776514b89061562860d0c10f2145261bc90cf21761e423dcc6f10f7107861e883c30b0d07660f081d90b11426e325909b1cd544fe896913da1ee200a89dd0c30d2944e62e7907ca26f1cf485f4e958fd619ca22ece9508b944c63e287d30bed418e2989062a25b19442e78692a24f449c6a8512b8cba169a831c3fb20c5449e2e78d4a99ab172c2eb8cd4a24b04147d84d7f8b96175c6bf51218b96175c6a6511f8b963c1a2d7c5af0fd516f62af85bd1cf944762eb907ca233036c06c88ba9ae319046b851178d421562889c6210d1d36963208da49b331f9c86091e08b7b36642de510b87f61662883c5cb1ee5441637d87c70b79335e6698cd6a207172c83e51018b76172c87dc6e3100a1a5287bc7ed219d43ce0e084f0a1e3173c6fa50e78fc64382872c2070b1537a61ef8de8a1bf10cc2d550d58b9638aa866c38323a6423e8ef86949e0f175c5b1477781421dda74ec06f1d3936e632a8db8863f04e418f46f381721bca3b7c6511e0d0ee61dc876e850b0dbc1424df780aa37da790c64d211d01f62418f20806b00d403e4f1980aa3c62202c47f08093bbe3508eee8e4f0294393472581461c9280bc46f202d36a61b68da8a1730df48654b1f86862c7a0e2c053038939d60768e748013165c00450af80e201cc3f350a789a21f6a851c2a7075d427e41e851f1081426e3f18670a12f18ec2d64ddb8bfa376c33950958c7a0caa849c27104b900263ec80089403144c5005091a07a411c2da9008a11f127c2664a018a42147c5004f2188423c82669c5cf0b96334a845c56d0b4d42266a783e11a31421e0e382a1043d41fe31f8757205b15d40134f738c923dca80bc3b908be113a1a6c69b069a140277ac36f0d423bd2808c1d7045d40162e7869510061c4c38e830f0c36166a6d7c55d1b66173c6d74fcf80e202c435b4ea38b2e3a8a313c6270c4213627cec50b08b93dce87286929ed71c6c0834f538146373a705d1ed0e5a382a3c9c09d005a1e4a4d5c9ab0ce53d3627d81569e530abc1cc4f21a0a6108c8304f1b813a1e4a3b4c7690e15154e2a9868e9e3301cc0e785d09e2b0c1c2014793824a1e4c02f407d84ee01f2789c5bf1cd93c3e3f886729e17071c10f4f0984ae41ca783c5cf0b311b962e7837d1be901ee092807a884b1b94212479d8f3a1bd41774f038c7a18c426c407b813a01ea780c1cf01fd3bfe0f682ef1dfb38bc2c04ef9853645fa3fec7fd219d3bde35887309deb17043474ef38c9e0e068b290be802b005422241d3898213c20b3c793070101ee0b3807a83a3074c0e886a89ddb19b435487e89dd715b42c446e58dca1fca2d7d0d705dd16ae2d7862d0b553b9e7d481251f9d3b9620f902c8daf4014139901680f700ac36b807a9d07157c74186729dc719243494ea5838e3a923c1c075077a1e0c2274ed786f2437a76ac3bd089d3b4e86b82e89da315742bd4e399c7219ca764c1ed0b013b1e75f8f309d871cf40ba47d9802e001c3ec46af8aca1aba75fc421084640aa3b9c77300f53af6330833b1c813aee2e1868e8f1b0b243c64eb9994a36ca6f6cded056d3ade32885cf215d3ad60908f209d633ac409281271ed53ac67b981231f393abe1be90cb1d5b0e4c755c6ff10113aa686b82ea9d4f15b42d646af8cae1abc86a4ea5852a03fa004c009020d3a8e15181068eef123c3bb878e9d4300ec036476f88de117c22783e50ede1e1274ec035053e072413a85d30e52097a74cc05317b13a562588e9387a218fa307c04b07e1182e30586850c1d3a3e0d28e8b8fee19ca744cc2f0a3e307a743c3d108ad3a1674285150a263392742cd3519ff147c67f48f9829e0d7a463c8f91d0a231c06c8a149d0b034c06d895c91f323e44d380d516853a0e3f587b30af539fe2af85651a1935be333863e8f331a9484f461987be1e6425f86190c3a15fc71782ea8f331e643ce86df0dea35ba73ec3df1cf7157c2bd4e75866a37126cec4af0a12367426c4e0987ba15ea2f4c5e91c1139ce1a88e409ce31a3487b4e6d8ada161a6acc5890b0e01346ac4d9b8abe366c2db4e6b8b9215942db4e6987ce0fa401341b7803606da732c37d0729022602380889cc71c443ea4e5f8cba390272ec55f0afa329665287ba9cb7080c1434e5584060bfa729d0091ebe09cc80c4e518bae3ec2727c36505ed392e13b8f529c8f12242fb4e458cba1402721c3bd0d6d390634f85009c7f07041d94e3da0f61a526dec3831b7938ee2df868e9c731fac71bd0d702e938d606c90da9c6315f4717c6df0e7d38b616480d305d538ae1c1907c9c531fac86b91e09c4b157c2be4e2384ae16e270fc65b2179387637a879c9c371b042fb4e1984ae0d8c2dc8e178dc61d52707c64f1c1d38563a887469c2742e44014e0f862219c436287f4913b191444e4e0d8df6200a6d5c3671b55077e0ef81e10c7d382e039829317b1380e042836f010537fe02a81c70b61)) (q (ReplayFast.packedGroup 6 0x13aa1c2c37907094bc68a992f10d294bde1bc835ca57f4afc97acbf507062e0a979c37d25e30de45be52ef83320c928efc37906ba477c34c52ed97f214545f952eb8e26200a05ec0bd017e18fa5e5c64917954ba60a48186a18347841bc90c0a5cf0b2c1648b729c5338a486752e586f243c2971c4b50a154b8629e811b09b14b7e575838315f94b762e592db86fa41f296cc7b31cf54b5e33185a8a5ab3bf417452d3951e145454952d18abe38225abc19103012cde59b851516ad4b3e2e2915ca59b0f0420a52cb8abe16da964c24d007e091a252c53109494b1e1a18852a58b1a942e2889ca147440c937837321454b0e86c92c18a26147c5d152bf8a26147c63352bd8926182a85ac37d0725129625290b4a5630f849584b47966e147c5a351f9a3ce47e2885c5c922154ae632a837d2571347e28f8d1e9bbf33f42898dde99fb33f428f8d32a577348428f8ce8a573172c95bc2af24592f2e329865517954ad67558694a5670df48ffc75922a53406680851323fd34066808d36a323149c8c852b187be32fa957cbb50a3e2e92956c5190a362e7a816c573205949662ba9258a557194c08290b9100f201c265507f8cc641fa776ceed0af94aa614b80a721fd46e624f847aa27b1a8c8dc4de3a27a2be2652cca51bc54a9e0fd8209004d4a96332822d0ae6102c2d652a38b8e16aa950c2c90caa1bea94fc34f10a5438e33390e29a07340c69c4cdf8a32337a787c5151a253bb636f8f0e9c170a4c705447b8c9e3bb2227c47b089d38f61f083df1979340e28f8d028fa338f43e851b386fa172c8d951e585d64794265529d880e1ae429b461981b21862756c2af1d594a6e16480d905d54a160f69284a533053c0c0477f80921dfa94bc3511cbd0d061a08500a52b144428c8aaea52742e48618e92a523194c32a8af2a1f743ec947c55f0b714a361648e5d83da397293cd27907254326864928b9b7e0baa944c2c504914a1e00e802101f1337e28d8cdea50b0b2475c5283847e1102940c787083149fe2e2868ea4fb060493dc183008603e2910d2211a7949e63608766a4ef030c08e5275869236a2939c3451b5149c61058548a4df172c915421381e2084c17e526d887a092a935c35110a549a67348586a4cf172c8a95265855e17e2931c3e90a91498615682a9080d350628f8d08929b03644a64b418a32146c5954b319682147c5984d0b9a82342a92fc8010d25350628c851b19cd342e6a0851f1a15497628d8ce2a4b7172c157922aa4ab15b492a524f8cc6493a92cc22b0b59438e19e90e2a4af15b42a45255881a45d2929c5bf1dd549462df858aa49f10342d6524d810a0612925c5cb0bed492600e802507d947ee020824899ef33dc8fd5247995e146c6625245841a162a5e6c5130a322f32802c6552009490e164864f061d23de47b851311e549062b881fd0a5148fe2b285c90b7148f62f685a696a72d4c28d8511165d48ee327864d170948e64b68449129148de1068548a46b192486d4ee38b963b8a919d20f08ad48c6332822d0ada16a2917c5bf1ae148b675686949c371fc42448e1aa457377486752298b9e17da913c4110b5948968a9837d1d592b2656485151541488e0f68ed38c923b4a8f2d0d70f4142068f282ee9da7433c84087eb0c363b4a910c51b0a2233f290fc5c70c1133e628d851119f1487606981a1226d2d4e598851516a5486e68185151ac948662b881fd0b11470e2b291c2a42f198c31f5215a36e378a517c22b0aea078a506d215141a146c51752158a4614746854ea581463a92515c37d20ee458c3f4854720f6432a502ca2b0a36147450249e5a42a31a429189e4a42b146c28e89de9457340c2918a2aa4271f1c38e859a933b26744d2cb310a4626924cec51b0a3a2672908cb330a46269a907c5bf03c148362eb9197221237d2905cbb30a222ed2904c51513f934b65cf85151765284e69685110a2e284a696cd2d0a3a284235fc6bf0cdd481e63b92058a2a318a698cd310a2a3382901cd2f0a2a337a3c6c37d0f1948066f38e7aa3ff145467351fba3f614542888cdca3fb338428d8d3aa3f7336c28d8d2ca1cf439c8cb51f9967e14545954c958a2632524f3c52113cd288e2908a22a3ef144c28f8cf8a3eb0f841ef8cbaa3e7144c28f8cfc9acf144c28c8d669447144c28c8a22a3cf144c8f351f1809a0fba8f7c5d70ca21a4a776c2c91dd9479e28f8b2e99ef144c28f851919ed478e31086250b4d47762918a9aa3b72cac291899ea3b3147c50651d78a3e2aaa8eac51f14114746290898aa39f147c55151cb8a3e14844ce51c98a3e2bba8e3c51f1665471628f8b34a3870fec8e149bd8a3226f28e1d1c30ce11b6636c87e8a3871fc43708598a38315743259080a37f0b2432c86a8a37b15942eb910aa3730b0c1d551b79c5e0bba8d9cead22a546c62b68d9ca35b157c16486551d261cfc39c86df0d5212dc6f148bd81b222f28d5c1ed21b3436483b51a78d364696330833f0a01468e2918cdea343147c502519f854e182a8cec1ed1d270b2417443cf879e3a4a8cdc1ed05dd465e2b285d70b6d464e2498606a323067c88b4a039406463c4fe851b1425463e28e852319b9280e28f85190a42280a8c6ca1d0a46339a8c4cc630a4627828c3cce30a4628628c1c2bf051145fe1538288a2fb08b42d6517b857e) (ReplayFast.packedGroup 6 0x3d25b8c03d00d92d461b58da6966f161c90c8e6893872eec28f8baa90bf0dac34747f780960fb23dec7f70cdd1b5616580d321b517fe4e1852317550b86945931685bf0b8416f856d254a39a491b8fc2851f09b414745af808e012c0bf407b8b7e01ec1b6820b0b1218ec10993048a830de4916407b8b7e190c03d836f040e0afc2c58589052218cc31d862d0f79134e1b481bf10a5119e75a832b98ce147c63b41d78b1616242b783ec82f70c94118858902ef18ec316832880f716fc0eb8f1300f6490492285870ade3fdc269407b8b7e075c2c3862d0c76162c118823d239a16fc0eb85870c66190c4b99241248a3c4c2c581e50ade0a9c16184d3161601ec042823d047e18b40bb80f9017213c40bd85f110bd05ee209854d09b105de0bd8177033e13c490285ae82f705fc0c88b7080f716fc0eb858b047a08c42c3862d0c7601ec089832a80f716fc0eb9245010a162c11e8231047e0b0c2c3856f0c6649041358f1302c6190c1c684d30d422c2c0de854102f648cc2f88607023e04cc2a68fc70daa40cc3488fa71f9a3d6c79690231f82119c03d4541837a05fc26bc1910299134e9a58cf683af16fc26986a109ae18240eb85ff0be1075e26986a10b7e135c30887c90c1248cc85489730c8615049a680650cd20e341aa8013049a093c0eb858505c617c42d0863e8cd30da40df81868a83190c2df84d30d42135c3e493450d02182485489730a82012c1f680250ade0b8c31f8b3709be19a259bc5a10c8f050c0a0824c8a8316fc26986a109ae1f2430481bd02fe053c32185bf268a0da42e385f10c8e3bac0f28d01219e41f43f5932d06fa0de499f92c316d9135e26b90a90a824d3426987c90bfe16fc4b981b302fe13c40ca866725c210b488b464782ba05fa2d7cd01219e1fac3fa90d70dfe0e6499791e125d9150626987c90a82135c2ff85bf067a2d441f6856f241e16240f2823f0462191c065925f02660c941b98d010c9234042d7907d166e479c2eb8b448c8f06f43234b51837a01040258647822605322a0c6a1215216fc321868f268a18cc9a68d592601135e16184d3215216fc4b986430a820794106858503fa08fc118823d07da35641718015078218fc58586470f920a9c1ea84d70cc616ac27885c70c0206f488b81990a4e05340658b5089af42a433484df0f96135c9a68b71033e155442f85c71a02433c83e87f50dfe0e6495f4b7182fe3ac40a79325219e1fac3fa932d0dfe0e4c85a890386f2240a2a0c7c905860a9c26985bf0c863bac2c486330c7618b42b785710f6e08bc020804b04960d540de817f029e137c20a815d032a17c468090cf0fd61fd43a886ff0a820e4c85a837916d24c645bb8b7120c62dba2a0d2ed1d6a474c5c344d389a615042ff8fac8a83134c2ff87c90a8117fe2df8eeb0ada08b49a8820d000915062df89730a820834118823d07da0f0427984eb1866066c97d45418b7e190c2c486330c7618b43db804b0be2125c42f8185a3d60612269d0a90b7e25cc32185ff261e0e349a9820d0b0a07f46ac82e30026134c83f8541266e33da269c5bf0bfe4d4c2c28d5912e6190c987838d002642a40fe82e30c7e19a467b84d3266d4d4e32185bf1dd61624319863b0c5a15c43db8041269308bc124530f8d464c3a2ffc5bf12e617fc2c28d5919ee4ba628481950a1d17fe3e482c30b7e190c77585890c6618ec31685710f6e08bc020804b04964ba42ff9348a5d30d549a9868725d1491e92385190a3e32d29a9c4970c0d4d4633285ac840315c4100858883b30764136534f830e060c05d8dd69f5b125c7d6534d809603e29a5d315004d4d2624b93478be2181a9a2c1bd1616060c33d819326854c762b88fe0a2770de489d91e0a61b095c61a525f809605ec1f683c50a1d481629c80fc9e4f3fac7af827520113ad6289920496a33dcc986925f21ae1e5c98e84bf093e2d42758ceb11e4e3ad478e534388b2004a9a0ca710a3e29ba99fcb030a3e2c0299ec27107254cee589851f16214ce699c8c390a2a305a99cc5110a3630527ffc2710f213f862df85889c973ffc7258fe0992b32546415033a03e40bc3489032a66f16fc4b992330a114cd63438608a6670df41bc8a54a6630de41af532f9626144c58b532d8ea2435c99691d323c22baa996cafd21b22d9a971c5190a36318a0afc15f25c535be2578d6ea657095c1ae532986e641f280ad0151eb609dc7f45327809a161a992c9251302240447382571b314c8e1e1802688b7116c2b783c30a514c86055810aa63f0b04148408d811a004a98ec2e923c20b245be473d8e7a0ba298dc7510e3e140c1af53199c66147c28a8c248193056c0c0818b01914c369868aba938319544e0531786f20e5298ac4b502be115c287531388ae14223a4ce930e922702988c15d0a154c3e24b8610a61b320c6188d5316964c0e12b90c0a5e74bcc981530b86f22da2984c3c11fe54c1e641837918614c162c4863b0ade15c417e900781d2009a7f9c2db05ba009a7e1c2df05c2009a7d6c5f10c151b568038ff31f5a3f0c36a9024a0173c8c2638f3c9fef1a843a645418a8205742874fc79f8e402c7fb90290daa3ec2981cc0507062e4a8e6d1cd064d4c0600992ff831a31560c9818098a331542eb8c50a5fb05740d78180a5f7045c19252f981da0bfa619c4f31866))) (q (q (ReplayFast.packedGroup 6 0xb3c0828e0e90c7474c1c1814f10c61ff2a01c257271d467e867837d0fea41f437f85c7233e0e4a5abcb57029950062af847aa0f30b249b487eb20f10c9e31d862d064d4fde2e182071dd54e5e08f80f71d61245e05193f69207240c1be8383122d40060b793969fcf0da41d74fe39fc6400413a8fe69fc709dc1398fe2a7ff180416253fd810a007c22b53fb814a1eaa9fcc26f21054fce14993f2a7ef0a648b8421fa586001c10f45a5860e087a2cfc59f0b4a18fa9fac01f00d9421e1839086a1d31354278415388e6054a112d0e904494fce13882b69e0301cc78041ab84ba0e440d553f18b820afc95a53ef810a05fa462c8c10a2623129f6cc7b06f230a29f0d3e117160e0c5fe53e186fa0de45ba4bff97fe0df49f05333a666295c1c18a6aa02340441274b89971226161c18bfa916722cc9f6898d01b226129f6c0d301aa291a459c8dd1166036c4684ee79dce3cba087c125021d1dc60518770a7d7253c06c8b329b1342246c447158dda1c529f4cf171df6165c74f53b7809a0fc24d4c0470c864eda07dc04b01f523264648a1701b226a2481c90312094f9e374839496e70de41be8b72a6170df498553e583424aca4c4ca910a422622658ccc10a3e32c29f1c51f17290d063308340913b22741b480f6a7c30de45bb53df8842107479d53dd8a42148c6705349a4a64d229edc22d049942ee83b90bb20e54f661059252a7af029c9b84eab9d5642e27bcc27504e63de29eac2bf0c114f4e318863b0b4d4f4612b8920a79f3f340928fa6a79b048c7c042e185960b82721c4771c851b5e36b8f5ca79708ec2d653c9887a162a84bc631212d1f861b387e0a69718b4318934aa78f009401182e2a78b080c75a4d718b8235c24e9d3c513a614644e753c58a3a148461349d193a2145c28989ce93a327442908c24a78719ec61e53c18a36148c4e952b586d6080c14442cd86f24ad498b40cf859a033c175528b86f23b06945931696cb0f8473d476d9b761db478648f58c8219145b288f51aa923a621084231d8122de474890b01b622da9dfc1c109d545f63128621081a45f29d5c6830d121842760d3ab1df51db62108efa8143028404f8ec08b63186c17443e5877616c400c876d095a14541f253bd895a006288ad1150af54eee1f58ef0a773148c4a353b787860fc29d5cef1009a4eaa9dac295020d4ece238848e80c30284030529f83824a7a9d8ca290a2628729d7c64307d54eb63a891d28ebb01043ae53ab8c861d724d7ca1d01b226ba9d4c51b19c123d606c8982918723d446180db12b14e9e332832e86c70b2c12b8362a74b0d443f0517f86ea41cc1c9825122fd4e8e1539062a74302f4013539f8cd613ca9cec2072737170c2c446078b7e181a9ccc247049201ac1aa539787220a5c39b53958d1a060a9c9c67b0d1d201e32988070d2d4e466f38e7ca71f0e0c167835ca71b172c2dc538ba6e24a3a9c4c52300694e1e19987aca70b198c92c9345004d2ffe5ff83831719002623f8008812b02540314921a0e60dd44905383866e4e061168246a0d71c4c38c83110c3a1332755ceab1cc93fee7fd905f0b2e41aa39dc47f0e754dfe3ab83ec835706ac39ac6b50e6944ce8998156931f14544c7476980561da2085c0b102154df60588156a6f70da40c14f9980563c6a7c8cf99098e3e429bcc27305260ad21dec3bd08ee10029bbc4430a110d7e167835ea6eb29440ba8a78a6e70c8c18e8092a6e3072413882269e330a6c78c4757804a008c1718756a1ff01cc149827121fd4dbe0c58180802f00f407c4011823a006c036400f801e1004008801701fd405e029805506253dae2fb901725953c6678c8f6aa6db3a8412242618b8209828acd1590ba6129c990413182624dae05c811ca6d303647544ded813e37b4031536783760da494f536583ca43629b1c04d04294d8606c8a9aa6bf146454d535d8696082c9ae82f70d1a1a1c3d78588a6bb18c431d85010d0a16229adc3651d460d0c0c6913ca6b30ccc9abc2d926ab19949a9c22d23994d46105856d26970bdc3468588a68b15cc20785ac9d0f18e4743850e9c1b383434b533f8a6e055c89987a8a66f173c715532f89120f74731c5f71cc615ea7e3d07d1f8e48aa996c5cb24024b2c22f85f69f8f0dcc7e352a988e64aa2992c373042e0c9a98cc6e110091096212866ca5f70d9497d530f870e4be2980c2c30d46494c3a6518ba1e2462c6d950d3867206ec04943318662434a97dc3310f594be6053847321fd418e2af86df0dc6418c2be5131a26216da3a4c6550e914bb62cb90389c27195470990ca8db7014436d52c788ee0ef41ff528ba5161d8a961c09f00c523e616788f8a57f08742cd52a588fe071c39d528b8ea2490292fc66b09dd4906165835ea46f127c264520f8b2e3dca8f5c14f23a5415e20f9056a31f04841ca4f2b82460484795512385961aa2886c0a1014a04b26e8cdd100c541fe1678375061d418e94781e504a20a22819c5c10d460b04304502381060a427e3c2a707553f060ef826c84c7071c13190869b5f19446d74fad82424c8275ac36d25f13a8e1b292c684270db41094da78d4a4432511c521231d284e5118a129ab3170c8724035813200d2100c5c30401016e12c805a986701c48914167813a059a39dc5970e763a8a030c423006201825c3c04b2152) (ReplayFast.packedGroup 6 0x26c610382bf24a21636100858d28a108461088586919f259429088ce934b144c51449a39c6e1d8a40dc81b0a2e148c63342118ffe08442c548f7840249a20a8c4df02a122ee45d90a0918b07e410280268e6b028c15a8735035922ee1bc88ba81f742a407d48bb870626ca45ac8b528f623aa45ac0d301aa2c0a36ac41b00c505462cf836f06d6137436a8151116a4ec446289d10c9219c43f590d702ea43dca3984fb1ea9054636a84dd06d6167c1b7815111ee068445d89a30a262c124d1c1a10a2e51a45ad48bb969651a4581415182a2068406982e113a1054645d89af01b651ec87b815112b522ee29089651c72246a45cc5171a6d22d64d18513133d20769048a108dab13742cf836706d60dbc36a881b93c6144c4f0459f86de0dac1b394810b3e206c36a89ed1392266445d82cb286e48d236ac52112562c4c5fa86d51905206e26f89a48b3f269426f9205029e150c1b784f509820daca1d859f103622d440e9136916b034c605481b916a206c40ed0f728f5167ea1d89a509be136c1b5836f240a06440a7854309ea13042cf88b51172206e4cb881d1036433c1bc947328d21fd483e848103461bfc94e829923d122e61b5836f134a48140a784df2876064426d859f0a721a2c867923521ee1fac30e82c70592273c4e58797097e26c41ef86671ade46c44ea48b5916a43dc45c459fa40a053c2cf91370a4243dc48d51378a4223ca2cfc59f18170684a3485211605167e0d08539095e14848679469226e48d43fa8b6d058e1bfc3338c0b072a36741b9859ea8770dbca4089a509be0dac90281910a721f2c1b384af287645b460549afa90a26bc06a80d3169550ee07b838d06aa4bcc7c0943b290b259446780db120150ee0c8818928f14f061be928b86f22ba24d2d485134a0d9c1b789e4934b26941b7836b133926961b789a50a3a4a2a4d2c4af134a142c293947306de4f0460b528b8a364a2c4e649a586de5204506836f06d60d9c0a789d313ca50ec87b89a4a90b52041b78a0c945b146c2918a2ca9070dd41af548189ba0dbc501547fa0f637d27bacf751e563e7aa3ec6510bae0b3287bd0f728dd167e34586810b3e0cbaa3dd47b139e036445c547b81b6034c48d54799f023f340908fa6a8ef071c9c485a48dab192436a547585261d0a0b2c165262d51ce1bc87fca8e3481429c81890ab151be1bc9240a23714844ea410b86be0d74085911b1df13f0631886370c7a3f02a36c38321954c463289310a8330694a3445a5854216929bcc09926f14e961b393a4a60316fc9804ed588ee3b523c3c6250f0d4f16331941884c30d249e2409585820982015c02b01294d163319344a2f717048bd546b887e5092982c36d26094c7e25792e8a5c30d9c1474fcf80a63f3a252c65309491bce00d86f29adf19ec6b7517b86ce4c7a84ac66725c140462e1917a9b8f404412643a3827e2dc2132c36f04c90e6e1cd83a30d1d01e604c8dc700f140de31790949d8f3b1c81b47878c5a18ec3198786a8d326ac98b5467890617f2a32c37528b1518e389830ea8370414a0d4e3b8c8638eaa30c65d1dd608cc753545f86de35c2a2ec56d2479516e19d8860a8b30b3c70f4ddd9bba19ba94cc0cb2531515620e9454a8af173c32887d08207040c35b4ebb8c863aeaa2ac55d0b313ae62e18367057a45a26cac1ed1d71364e6c98d950bae365a6c9c5cb0b9e364a9e7d3cf1e59514e7ea8fb1024a3cda9c4c71b232a4e2407953118aca175c2cd453f8a7e4c422bac57504d951461368286a89f13bc24984f0a89b081ca25d2530be151261b39447a27a063442947d18fa217da731c5cf1cc54c662e790f12632166aa22c1050625510e02590a901f15106548851f151d3c660e78f18a87f44440a650c5a18a0c3aa1ec2cf0e3d2b1e52f8ac7234e2b122d8c1ed0f66435c2d8857ca8770de486787fd0fea151ca1d528b86f24a2c3fe543b8dfe4c5a945c5270a8e03f40a7928aa87310f41f54e3d9c7a33341ee8ce4a86f034c06c89e0a7ab1a6c9ea52d585964b523b9c36d22b90fbe025915f07dd026e04d802b0ee60c2203bc07704e6392aa1acb2928672c8c1f08b24a86303c4074902c91932324a1880d501b623eaa18c95f01a62d12a17c5cb251d50b61a28e4ea85730340d28bf08faf107c3eb40438306010c0c047d78fae4b1a721c0751c8550a612b923ea2b702fc8ad4e178b72385c1ae47878f0e10525c2c3851709509e29d9310a84b05045b8542386923ad2922c7ff0a912cde59b92190ffe39a492250c39d26430c8a9542186d63fcc17e52638a92162c31d868d05f90cd62b6926286630d9497d8049066103be16c833501de0beaa0fc1a11d1550761b78180a83719cc09486c30fe550662b9840f0b4d505e2068ea6a4f349e42fc541586d6080c9c354138a3e32caa08c2572011330e28f8cc29fc7147c67d4f599eb2035406c89ac9eb3286c0698b489eab3d5450880d3167d3d5606a80d913453d467f18f591ea209c47aa43ab8d0a1a341d5540f9d7a13ba909c62f0c7a0ca254ad1970aca484a430c6a506d22182549ca950a222a4a037c06f052609cc87e540d8b821262731c55d1cc53c0614d8f00841f0dac16e80e9041d217e322885ea81717242fb54098b8614a29d6d0cf275a1faaa03c0a321f905ae9c791d304be05ac0ab54058706)) (q (ReplayFast.packedGroup 6 0x3ba62fd15b242d3176324918110c20a9c1b9866d0ffa1fc429386c128ce369a619cccb0a3e32ea4f1d3d70bed241e1a78cb691f342fc5a348d98a5632fa431c1c1291d14ae29592728d8f085c2e392d68a5714ac9234671895e218a295c52b0d8e23e482d9367120e0e0c167854302c636e4867907d1c1e149c3f584811b4e1d44a2784c113c6236449f8caf164a0404338924091b3433c3f587510706193c59494851c5246ac3c881e511b2094404a4b298a3e2c8a493c4430f95241e66393670c9e250ca4289e3165123e629586c716d24d9c324890713c62bb2439c1bd030e3bd48a646718a2a4cfa295d3e30c9e4c2c82d8873124e31846dc86711bc6149c29587eb18ba317c3a888f901f9249e0b1892718663312493c163124d3b2e12885c106de460a493c2cf20ee36e496d8e0f124e1fac2409419280a04043a88513267e4cc2619d419124d21ce82d86c7071a4c2c9f1949d10e6529c62d487390e6058c9d68c33164a0d547658ecd1dea46ac54853ad82c6504c619c11f124f0b3c83b8db925b651a470787eb0fea12043a886ff271e4cc48f48293186521ce2a182cf02c64eb4439892718b6501483b8db920fa383c3f584810202144c3a8933f06bd21ce2a1941310ea21cc665893f0abe5014167864f20ee36e496d94690fd612042ef81a326364a729d6c36d275952f628f893ca8270b3c83b8db928d21fac293819f0ea2445c998944f029e4814a0953ad837a03b40c0814f275952e624085df0346144c94e4907972e521448353e3a7c62e5aa55c25721f5524e08285311c2530ce0518c329c7f095ca174ccda4de09c4a174cc38d4a06fc7f34cc186863952363ccbf0d8e49ca65bc6a51c7d1b1e82d8cc102c632dc6638b97199a2c941c190cf0d8e3b4c9118e391c561ff43f584fb03d202b42ea85cb0ea205aa65bd05b198232dc9f18cc307061924867851f0ffa1fac3f485270ea21d148e9938f029e142c24e943d0aba157c59191ab199f1c849214cc1998232fe65f8cce99833304939d49329553c061c182cf0c924b6c83b91650fd61fa43fa8db90ea21d1437f8481271e0c3c8f480a31e01330682d8cc32972433c3f587e90ea241eca5e8b970706474c865814f0a4e03f42858cc10c7a5014939893ea97b433c3f4907b0fd61d4428f8b950706474c865814f0a4e03f4285863d24e613c2a5cd05b26164ac4867910322721fac3f487f50ea21d1437f94b92977147c66554b98c9231645ca938f216a41fc1578720a93f0abc85a4b99972e144c5cc530ba616527c5bf54b7805e3c6aa4fd30b07062fc20efc1df04d544161ba949e9967095c8824b278a3a2c9a4f7ccb313dd27d612b928e93df27d428a89ee996b095c3ee49f793ee148c28e8cb493ef27dc28d89eea743272c2918c06981b4e8460651e58cb64792a5acc590a363182a59cb270a362c8aa58c19709b152be020806ca6df06449b7444b88963a840c348bd91de22f2a56c1e51b6552ae4f88523195d23be06d80d511dd52a61f0893ca827144ca094497892e182aa53c51f18b1524e2909492a94b12bca134ec38342034c76154a383ca3892a50c55f293f095c70b4f919f223dc2958d2b11999149624c87f8821b0b3ca4183751c1e0e54058816902ae04342924cbf8a3e32faa4eccc7196f147c65b549ba34e2962a4cd1a716d1525e3a38e1ea92b0b2c90084bd21b54e8e36093a30bf14f562e093d4a0b7301c28f8c08a0ab157488a4cb38a46145c6594cc3998632cc2898cae998714546614fc9a0b641542828fc8a927147c4f752b18a3e32f2668cccf25623342a48c3e118b536760c88d9c913b1a3444e548f869e024a803c0f1200d464e35091929c37386c336548d8c621402885c5652215522e1db92a4a9130d141b286a503820eb2a43c6a307e5460635283692301521606c90dca3cb041416491e4a903053ca41547b8b924992a28d1350d924b0aa1fc2ab279950ee164865506fa454c40088032566435c38986e906214f7e2308d9aa77b13fc9de533d86ea4cf483953cd8c9617246ee53b18b8645fa8aac36f0b864572830c09d013e455242fc6a10b82217a82bc3d5097d3d0612893f080fb01f47a0905720c101f603e93df1e794e8628d8c06a5db0644a1f45cd820a1d22242c5cd090a17da826c5c91d533aa42fb45b5a0a241342da900ea4d3076c1435235a86a2d0c1ed8b32a4133d7c0b78fd2a3b304dc0084f4f84e23d3a8d8c391203146362e08eeea26f102c9e950e58cf618fc259c4b5096543160de941c896712cc01344918a46339223ac4750bea1242850c66f0fd61f146ee82710b71417632585c921c21f8c8e08ddd0fe24dc436080a70bed404e3d987c51cf61194735500b8a4235520e7c1cf0536097a7bcd00b1e853d569e68f2c9cab0dac72a4d099afe3602516ca2d141614746844ed5997233841ef8d0c9d53117c2db47e3a1c21f8c91f4e57a0ba404c2da90549c6f00f49d04323864608ba704d04725da3fd269bcd37231937167ac88cd01b623fa69bc52123b1302e7bc8f4696b701cc1499170960b3b5472b92c68423170c10882011cd128a61998dc493c70d0c26947598eb243c24eac1e523c127262ae8e08936743141ca458d857e0dbc34682070b1a43923a7c3750e9e520a2cfc6171d5105460a8859f06de284a085c10b0621) (q (ReplayFast.packedGroup 6 0x440c5618a77280a239249bc6491ace19b43fa86ff293e300449b94051911403e6168f0118fd359e324866d0fd241ec96e89e313a530e696e9528979b0de48814ac9a4b62e0a288d3cb09b6198c206925904d60e3433586a715922f34288900f27c20df41c189e318012b261b686450cf649fa288cac90a22359c12b8c388a23488412b8c250a22309a5e6cbcd2415278e327866d0fe21b043f587c51bde157c88185cb24de4e341c189e2a797284c1a18a031db64b1292ec38328b1486e693810512c13be62e5926493d348044f44cc593b214846164a13aa46282c96e89de930f2974290898693d327a42908c7e93cb4f2c22049d3a7c233124dec9bd142627944e9864f09ea0dd4167866f062a1fac3f487510e8a41cca418ef920fd2d769758d9e96af33e490d4975819a041a38dc369069e06ec5ab42a18a322d7471a8974820f1d140828e1f0626071c15081070e3617442b484a70d5134f692e8d3c929b146428f894caab7401c115941784d2078a62fd54b04163bac34682fd0cfe08342b68643282e08ac62f55598a3e38d44a85557aa122ef2a75cd511572500c61742fb8416552c1a482fb05ee039ca75554f9b1654846c348b1aa9e2c82455c8b10fca22aaaaac36d068606fc8c088612a620af400f80852aa7064c0c155518a323262783cf07168d553e83c8c8aaa9b5194617554b8c760b6c16e8e6924e1552608289c0808b01141405547832e062c1d65545a80a33ca8eac34306ca191410182bd16a23f0414449eb938a28dc4c889eb1e12276a19ac19f025908361068334903b280440e85230a2e336a505ca0b23aa2862505c5210a46338a40eca01103912465058490aa1f543c599554386ce0af44834a319a8a148451853998c9a193c5e45133921e0df44994ef99df20c440b480b122661c6a9c2c40d2709480e9cc9071051145068a08248a04700740fc90229c33159470c51f7a3ee480aaa0cc292a7f147c60c553d8a7e33daa64d53b18514f76a6493dcaa772edc6a28ab31e1231ea5e2c64b178954e624994daa9a7008ca695537887e182aa9ac1b91d452d061618dc696632d045985501a66654048cf837916d6147c5b65501a5ea147ca808b80aa672e0c28f8b80a55b4ab49575531aa5608240fd9188aa5f52fc67b552d8926369c161819b198554ae1b687c105fe03c47f955018a3e549a8c4c36d200e3fcc17c49dfa312148428f89de937b26f4a80552995022fd4a018c7eaa4f2fcca018c6eaa47548ca92cb9f0a4626e2a91c5210a3e26daa0bc663282d54862eb92da99670b3c659551f84164c147f0863b042554761b585c127e2080c15f90710522092412383491d412f16326864f1789546e68a8ba9154a31b4a828c1a96532ca459255198a3e2ea2a8bcb4714a22c84a828b0c95b3362c5f08ad91892541464f55158416508a976c18725da0602a89c3551d42093aa88ca87193a500c5fe550f8a2a2d5269dcd3b1881543655c9505185d12462488a1aaa17541460f53958506064c9ca4c999b0232645ed8ad52a0a310aa84c51f1759282e290851f1415541e39c8745215554065da851d137126f629089bca8030df496d95010ff9446e24f940093cf279c780911a90e7191493a836d01da508c31b8872aa0b095c85d5503909a2edaa80c5df29fd4f162f693c4a9ff41dc3fa86ff25b612048b19407216953f6322820306924fc47e082f69c6b193c71a4d1187b63442a5cd0bf138204848b15419a05a31ea426c51f174d212e5c5890f109a212c5db8bdf16ea51cca0c9469297241f2a7dc38d036a3a8aa7ccf01188d35ee6a385191af553de5db89bf8a4226faa7ac66b0a553f9e0d88fe6a9e703648b34e35859238d2a78c13d02860eb294ac36f1d75404688881868b1b16348084ac9a52a2b22022c0450092061a753c56d1d4e0f049134319849e0c6412451fb858a47eaa77c51f19dd53b62908a20a9d71a3459b54e98a3e345a842c6a52109539e2f69230a9cb082c9c354e3857a46029d4c5c30f3135064b1851f12a934169d48d049a7f34fc28c8d4083fb08340fe8026a6ef149c9bb4cff8a2633faa70cdd7269a1522a6fd25708725376775868524ae53742ac48f78b8623da192c3250322062c73854dda14e5172a6dc6a1268d4a0e9419250a9b30db45854cfb8a2e148c67d54d7862e1edaa6ac18d272d534e98a8cf6960f2c1c1bc8b189fff0b0ca434ff7857e17047fb4cb9a19e1fd437f87eb0ea20de47148fff23d127e64fc8523197153466868aa31a1e175c2b285b904ae3062a67d1832347468c50a54cd8a3e2542a65cc7d0a3e31b2a64c5210a3e281a9eed3dd142d531e6a1851f1a195316664851f1971530e59a851f16894ea628c93a89a771464614457f8f7215fa682cd050a3e34eaa60c5271ee552fe0d8836902ba523e021808526f514fe257853ea8cf06c41d6527ba2be03dc98a815d24f5504e0238186a66b1a3499a4c398a26146461c53b9a00e061a8fdc04d23f5476e33584f0a397472c8ed53ad857e4632998d3b91181485e33584eaa39b1ccc15b48cd8a42233269fcd3f0a3633928d5cb492343147c59c49a78a42269a8c1c521234136fe8f08dbf23d1456e28f894ea05b147c6354ecd866e383e1c588609a07337c6814de386f241f2663d02d21c933166cf8c9c98c30b648e640ef8412) (ReplayFast.packedGroup 6 0x3ce420f9048809f12c4101836b0c8a013c8ea83431982429415e86851f82396c11083b282f310344e9404f8962013c2d3941516a20b6c13d84e313b254c2027c04f0b4e136c2588663081a49640bc827b84da4fc20bcc4b1282a54f4271404f8962505432483f10b4e080c1b5866b09de19b49d687eb0fea1d4437f84e3009e0bf49b584b1282a0e349d684e3009e05e4101836b05fa50c41428251137a10dc12485ed03660a9c13d85a9030618bca13814f08ce30d485a8b7b24de2de2142c20306d64eb4a0a84e3009e0bf4a18838d02f2078c803840b137905e6101836b05fa08ac0ed82370476401c95a8e5b08160a140bc84410a9a0672027c2030c8a0b6c16e8fc105e227a484b840b086e009c03f804e93d30bc410182371cb601fca1089d98816274e2f693d2909f06cc0c043f18962169c33583f10a234eb427743f18962169c9fb820306d6144417e804b07e20f0c20583c50cd613bc21c884f137b17b42d5484f84060dac17e941509c6076c11b92b51cb61a1414281790ab2143c29384670ffa51cc7b9837d16f6172c5bc4511a82a138c3228fc10bda14422d3c4b1282a0dac10185a7109e39548ed8b5105b64f1427180f1231126461ef83dd128d213e25893f706d6080c2d383eb282a19ac27184f1109e0bf407880e928624f14013822b0bda4b5a427c2030c8a3f0417893c51fe601fc02782431cb5169e2e082bf22823a8414845118c7618c42d485a7046e4c2403f8e5a896312c42b6820b24e23bac346851106924d2c17f884f0fee0f0484592530bd9213e1a4954b26a11446258820b24a615b4938851106862c7c876934b00964c24a2e45118962082c775868d29ca19ac929856d24e2144427184f11dd61a349298663109e0f04a2e484f8fee0fb402381848a2312c410592531dd61a34a7284e30ada49c41f3820b1dd61a34aa5955b05f9138e509849089634d64258851109c60d241b294fb2279138e28883490962138c439852b871a277c425952289c714442c8866b09c626f42759423041203b41b6834900d649340c881af0299138e288859109c619ac29583eb109e4ab2425c37d204d1446258935b09621444425866b289e0e5e32486a10cda1fac3fa87510dfe540483e85c713221ff43058527054e15640cf83972a6526468cf89d29097164426084db0cd614ac1f5884f0c92212c86787eb0f6626445cf93911755264628f83dd1cf62eea427c38d0c9e19b43f58751109e26444e9d5291377147c2ff499186fa3c04824891787be0f74608484fa44255022ffd52714fd14462c8866b137a54f427744b18bfe12c473a8511092117fe25885110bfe213c1b294890c9219b43f5875113b214844c880ed25fd213e2888d3e8bff12c428885ff2732239433687eb0f661d4456c86710a4227ac1b680ed284606f40f281811c4a053c5f58c53290632a2258d3590a22164432484b10cda1fac3a8884f13b2146429089d32aaa2642432cbbd1376286a427c6490cda1fac3e288ab0fea1bfc3f4907b0ea2276456c886517d6213c5c88a6717922dec7418def126e3b5c0f391e907c60f6416b8535055a0aa435b486590ca314c7808ca890cb19b43fa86ff0fd2480449b83e307b20b3c16882d3180621942e992db22c642d42ee8916926f157c90084b70d5112c628886490cd6198c2ff8343126e19b43f5875113b214844c888612a62103c258853d296124de1a18a2d2a6224dc27945ff8a2217fa4ddc37d137517fe324866f0fd61d444ec85210a2627ac29f85fe93b353ac5de499193b628dc4e294031321041e01c810693a72b546c08bdb2806310a4ddc521283e258a472cc990a3219c66408bbd2a1a35422ffcd7319262f5461f9505159d14469ac85110b2219ac46c867111ca17fc1b286490cda1fc43608a19242d17fe32489bb0bfe19244e9900f07be37a429081e52846276478089e894331a9448381c129120a9c2fe819b2295279ea51942291cb38fc338c8e509be19c22ffc5ff17762f7ca1181e51bd126ee86787eb0f8a192488185cb24de4f84999928f056237bc157825726e119c647285110cd623642c889bb06ca0d0c8678c5d0fd61ecc3e286710bfe261ca7b8ccd1c4919c686787eb0ea23174352838f13ce278c50c85210a2627643388a26943330b450c91d30a2e053c9028d3293cf3f1c2e58a30937713044dd90cf0fd61fd43d986ff13ce212c61c8b79171e299261cce7d15932b2452e484ba7c2212a4f3d0cf0fd6274c61c900f0a2614fc6488f011879274e86787e920f619249f089d3220653e24ddc6730fd61ecc4dd9205029e279c2ff898729ee39f456449e78ea2474c4f38cc518731d443d98e7d1871279e4f38c28937719cc3f587511376274478095111b72474c4f184fb19212396288866b11b219149058a0306da49d407694230c6e0b74953840f11ca06ec0c3849507d6444403e48e58cd62392910cf012a21482e288939e9377482c29085131375482e5d98517137138fe28891da9acf2edc28c8bd68a234d649e5851106865554a98893724be01ac644c0ed0e3524de20585730cc648f2288d3cb06da1914335851100d6058427388e58d4e49fa288c51111ca24dc999910314c924de324866d0fea1bfc49b8b79171f2e3c5c5c2af23d124de324866d0fd61f1492d8b671c7e2e2a472c9372666)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1fac70f871f06260dec2b4856b0e76003c15985f8885f127c83b87eb0c9e157c90083e30e3e12f416982d113d50cd6327809b20ee013c3f886e10fd61f142ed82b51156553c327810520ee1fa43cf849f09963c8423e87f30d8648041f184bd16f1038e3278105013641dc3f4879f0152127c265852701c6148483b87e90e8a5194083c51f1399038e33584ef289e1a843fc40a9813641dc3f4874528ca026402780a9185e0ad461540a98cd6026c04c90770fd241ec277944f0d4202a430385c722a502a6350810520ee1fa43cf864f083602a426684cb07ea149c3fc86a120ee1fcc361864f299e48041ea84410ab2016419a40a985ca41dc3f487450fd61f14327861d0952405c07194cf1bde48043f281070c9e041483b87e90e8a1874189821b0fe21b842ec8e1f06f6405c25384a90fe61b0c3f587c51bde48043f280a9007228dc83086b681c741dc3f487450c3a193c80b84a928ca0b943f587c502c630a46f792010fca041c054c64f020a41dc3f487450c3a0c4c10d87f10dc2176470f837b202e129c25487f30d861fac3e28def24021f9401c8b790c6a1bb40714099813602a404c92dd1a810a764be88ff0592453a04cc0a9013219ac1aa809b020a0a7425881f51f5d0a7683b87eb21ae4a6c8d082b5238902a604c866b06aa026c83b87eb0ea213bca2793ad207e02a414e855f0aca10bc8ad925303ca43642d3442faab223ea14ec49f08f6030e28f88f0815341dc3f986c30fd21e7c29081051e423ebc886805708e204740c8819714ce02a47e29027053a402204cc66b06aa026c04c84b1018607d47d7810525ba258a0fac191032e4dac0c590271fa6507416291b0818719ac0614099813641dc3f886e10fd61f1486b864f03ea10bc4af896311e615942ed85c91cd64f3474990bf08f6166c2cc82b3038e00dc2548098885f41dc3f487450c9e553415a87ef10da2d1215ad0770fd21d14a3287f10d821b8432785650bb251ec3f185c9279a166c15980550436382a0fac66b0136030ea27919e813719ac278809b2a650306109930481370304027892d018212c4335804f06aa026c061820d27ee07d47d7810515f907d60c8936b03164fba061c0c3125623b488d893281870ad44f188b0813719ac277804f06aa3b6c76c81630b223bd4a2786a1207e235c789820d010a10bc21e92331ebe40e479a809b2079030620d923b0cda1fc436086e10fd61f14060925f0a86030c63a8c87191615942e48e6b279a502c2cc846f258e029c8b7878f0a3e123a061c0c3018248ec54194cb15fa1594105857905ca48ec33687f10d821b8408289350b924f340fa859b054e3fac7d082170262092421e92629507532c33687eb0aca24d45418c7b093e50f45fe4a838cda1fc437085650b92166c02a86c128164f3405387e30bb243fc6f749359902147c63840c3818219ac1aa80c31f5e24d4496cc75125a38d458a4935820a24d2061c11d032206640108023018609b47ce85eb212122c663d907916350ad64588c8083eb15942ed87e30b924f34a0581c92142029c15a8ef703e924d649588ed093e0b248a789348183497c9d684931506030410585bf1fc218cc4ef80c98c8a5362060d25f275a124c20d8bc91506532c54a8afd020a48ec33687f10dc21764a0c89df247648046f780390cda1fcc361836d17b6047409880c1018603225edc5431f7a11a46318777097a04aa54aca951f5e2bf40828bc998ea147c6324afd9256147c4944a958332062c88b4a838d4248ec33687e90cd60d5454a856511ae16fc90c8bc915fa24ac8dc88ec91af19ac1aa88d715fa2a0c64292231629235e47689332446235a57ec1051f5e06649b58f890ff250dc57e420f841e08425e4ca8317ee09aca084b8f8b9239ac23085f695fb2d1c4768a4115fa041412b8faf14ce4022475c8eb15ad2de6082941b0256068c36d45d98aca17641fe85988bb715942ed92be93d719b43f986c30fd21e7c082941b099a04ac0d183b713d52b165628f09186d2a563f78b1d126a2a54643486d8fd6435c3f48e9310da42fa56cc9771aba51946224ad585120a44838936c952b43644368ef294cf0474010826694cb06848b14a378342507c183812c946315943f185c9279a09442cd82a7050e085c9b64a2d8b925154a054475814e11d2474c41b11d12276340889c944f1a7c9d24a1980464c5201dc681007600f40c2410380a6040a509c0b522b1098e02a826293d701446e8409980ae390a037c09900dd27a62eb8a948faf196c835446380621f5a03bc2a700ed026e231809a843f0a5410f41ab814606aa44ec68711390026151800893b3195c885499fa5a24e445954975857e1704712906303ca171ca9b824e91d74cf462348d1a6d64dba2d3c8d11e1223aa225c54303ca3bac346844b0b4e455c127486d806e1d14164901712e90f5e1eb85610af5169e0b1819f030e060475081911e6a52dc7d744b1809e19ac1aa80f723b63e2427788fd09c64eb445986490cda1fac3d9866b06aa03dc7c484b1118e494c8e593652a4512c633583551cf6488c07b8f89097a267c0b8816d1fa606247e243f196722c4496e8aee85e34dac08e82dd10d9013e258804f05e20daca7e42f18962013c13082f12a86280a178c4b1282a013c13084e2850b0f4c31785ac84f708ac0f14221a096) (ReplayFast.packedGroup 6 0xdac327920125a233845168ce50b8245fc48b44adaa4233221ccc019009e10bc00784ad12ba0e64258ce8f06ea30a2256c41b20ee1fc4360804f0c9e003c6f7920100720cd426d8cf723fa34fc27a909b0772502a19ac3350fe110be3278c7b18fa157c33687eb0fe21ecc3e286c11cf6318c9688c5b066a4134640433584060dac15f93f10b82418c83885c72a6e092212dd0770fd21d143f587510c9e0b3ca4190bb04b650f480b80b727790066327800f0cda1fac86b875100320cd4a64864f0cda1fa43a287eb0f8a1d4486b87b3098239ec7128397148e3c245814397a33a0f9219acc7b1502467458940198c9e19b43f590d7001e0cd41cb8019168642fc463853f23ed0066260864f0cda1fac3d98e251cf609bc3f487450f8a1d4486b801907cb00e43f2855f0c9e0b2485f81e908f6405c1dd80af0cf218d4396867d09fa13fc96587dd29060a7c8f64397872e337c1ccc4db1a710e5e20d864f0cda1fa43a287eb0f8a435c3d984c10abe1f9473d8e25072e136c59843978072193c16490bf03d211ec80b80af07c90cd6327866d0fd61ecc63d8c6325a2316c26d851b18f10ad615f85c12a260a42109c2bf0b822b52007c213001e270a109c00f04260e5c6934213801e084c0278bc50cda1fa43a282b5073207d45e283350cd90e6628f8c6e856b258415a8c7e872f147c67843358fd21d14a3282d38a3e307215ad4651859084e00789c3001e19cc3f590d7168e19ac1aa90bf1196084c67189611a4e14540828d331f5e286408e4213a1ae4a6c0fac51f12a507ce5788bb7244629720ead2d1173d040e2e185890c76030204dc8ef117a266a007c66b001e13c200cc99f1649003e00c800f2a45006610981f501360064027800f02062f1433687f10d82147c5d68a5b28f62ea2081c019042607d404d804f001e106c1078bc50cda1fc436086e10fd60b940f9849f0a32147c4238bad1cfe2e9c5d4943f0fc6502c38f920107b20f8c2ec81d50eee12f448487f50dfe1fcc36190b3020604aa0f9cbc50cda1fc436086e10fd607cc5e14213801e07d410985190a3e2e942498396842719ac28841f581360064027800f2a4a2ee42b28bc50cda1fc436087eb0f8a07d45de947b14ba083c5db8b9f209a48020facbc506da19b43f587c5173e07d452e8515255a2ecc350867b1c762edc9008465196a2db20fad3ad0a362ed200cc00f00322ec404cc51f1741006600c800f0152006400791c90c9a147ca428b6a8033193404d800f00322ef4335835501322edc091925b14b9048e9fb82071ab20804071c22f24d9026633987eb0f8a48045cf84650b964b2a00cc6730fd6003c00c890d15e62ec406c859f21ba2dba00cc66b09de003c00c80990153147c48440998136003c33584ef289e193400c849f0d4219cc3fa86ff0fd21e7c3f5879701320fcc1538399033e445c293923709960fd409090572505026624f864d0ce61fac426855f0a3e1c7c57782cb16d500669d6866b06aa2bc452e9223176e16fc90c82672012095c5b6400f801e00644ac851f12910066007809b20ee1fc436087eb0f8a1ecc00c804f013202a4071809b20ee1fac3d987c50fe21b040078019009e026405487510836048c1078ac50a3e33bca3d8a9c82470b9483b87f10d821b843f5864f024607ce3e28def0abe480428f83e319e633bca3d87e30b9239ac0e48599258e07cc35d8778815334a4692856528f61f8c9e68aad04a20a9c95a8cd90b86413473d8d228133006404d800f013202a4071c5210a3e27fa054c0e3001e02a4091c51f19d902a632790770a3e1fa460982cf126d0266611950521763d045564019801e41dc3f590d7015202643358355001e026c83b87eb21ae2cf474990bf1c5a035c0f280cd141e006469181f519b23ebc28a81231a423cd450c843d00d2491200cc8931122193c2af920103d211ec1dd801919b2145425640998cd6003c04d90770fd61d4486b84ef275a0264054d29b0a3e2cb204ccaad1e12308a007c09b20ee1fc436087eb0f8a1ecc04c804f001e02a415a8313093e41dc3f5879705a6082caa5836d093e0bf410980cb01d212fc1ea924485a7533417290770fd6193c2b2914f287a0b4c168891d20ee1fc436087eb0f8a193c6f792010fca147c1ec83e3066a248ca3d88d4866b09bc0f9880b0f7d0ad64af89630aca51ec3f193cd11ba094415392b5128e170c8268e7b12b902a605482b50627147c29088be856b41dc3f5864f056a0c4c07189768627127c2af943d123d0ad624f864f20ee1fac2b2943d0a3e2462054c95f266202a4071c5bf0416552c06040a98c9e41dc3f886e10bb2176c2b287eb12ba02a4a1e891a8153193c9008def007241dc3fa86ff0fd21d143f587510c3a129c48d83752906459485d825b07260c440518fce801f0264027809b20ee1fa43a294650152148400789d7001e038c04d80a90a4241dc3f4874528ca0ad44ed400f81c6026c83b87e90f3e04140548f21093e0264027841b06da0cd43f7842f041653a400782c705a60b4417e80cb062510be04d804f0fde10bc83b87e90e8a2b6219ac0e30152127c04c809b08360ad48a78335058e0b4c168820b05fa032c189851f11150c4e24f810520ee1fcc36187eb0f2e193c25f812b006227aa007c64f020a41dc3f4879f099611f43a287f10d82)) (q (ReplayFast.packedGroup 6 0x3c150864f09ce379c2178c7a856b545400742a1a5c631e428f8c6884b7193c33687eb0f66279a0f9c0a9121507561899330824719ec42f4019a23250dc495400f8032270c00c95230032048c027800f03aa433c3f4907b04b607cc92d9333220507ce0f98b7a84b7295c5c88b8d04b62d9a0eac00f0246013c00c81d483e72f9c1bc916a83ab09bc86787f10d821fa483d81d503e6147c5d68b6b25ca2ea20f9cbbd17724b945b641d5908621142b58b90801f0ad4007866b03aa136c03d41d58032003c09182b503aa013c0f9851f0a260a843e387ed21c22ea2150ca5b174e2dac5d18257124e1f720f9ca5d17722edc5b6867304ae1fac3e285d7251d07563228ef50cf605461c6934282470064091815103e6075457d8bcd15d1075633987f10d820a8456483f103aa32e446943f19df22952150c91316f607545de41f395d624145c180d91c722d9a0eac0d91c710546335800f056a136c03d800f0032048c33987eb0f660ad426d90d703e653d473e83f0824719ac1aa8019001e054415081d5040e170c9fb812315aa0a9c937955683ab0ad400780190ce61fac86b81d507e32edc57a94f3121d075633987eb0f66136ca7a8e7d03a90ad600c92ac854319cc3f587b302a219ac15083f1275a0ad40f28e252a050fc633582a102a20fc46b3456b8b9649bc8818ee3255217da1f8c55f0cd60d543398eed0fd61fc40f287b312ea0ad200cc3f10032282a2b4cd3d0a3e144628c8d0687e30064007853f1bbd0b4e1698c2c877331bc28f8c7e8427122c55040198032013c1dc8213053b54849ee42138772277a00cc3b90032193c007866b06aa19b43f887f50d821bfc1f882130a220a742b6866301ee3e2422588b324ca3ca415790750b8e067c80c848324aa16a4279823129b914461dc80190a22494c0f290d9239514461dc83f10cd60d5407b8f892a422322109c66b07720064007820727ee054410984e2889737147ac896287e3193c33687eb21ae0ee41f8892b162638b44f043f18a42266488c90be87730fc496e83b907e2112c02795211e02313a27ed2db2a42458c85a85dd0bbe1fbc456940688970fc41dc801909fa0a7496e866b06aa193c33687f50dfe1fac86b800f11ca136ca8b8e93217e0794065844b24ad12b637489c0853b193c33687e920f61fac86b92dd095a42fc288929b09720a72288d5211a9913f6335835507e2193c33687f50dfe006400782070b864fdc0a8812315aa0a9c85a44ad9e0e454a1f8c64f077219b43f587510032003c26083f1009e13f428885432a5215a425685130fe21b0437087eb0f8a193c2b285c92136176ca0585990b3617e43fd80a708de015c94e920e8ad32a2ca018c028a23193c33687eb0ea254a4aa88519192e4cdc5fd44ff9502320463e942917e913f610581028963122ca0543f18772003c1f8864f0cda1fac86b816309b612c433583550c9e19b43f590d719022c4c937910305920ba4153829703ca1cdca898f5e895b2ffc88143f187e2193c33687eb0ea2435c2569528896312b4a528513162e4a6c49744ad8a3212c458c43f18cd60d5432783b90cda1fc43708019001e081c2e193f702a2048c56a82a707e249bc49c8b21290a300a1f8cc81146231f21dcc0190b7e547c335835507e200642df951f0cd6003c00c83550772146425644b1a53624c2256c07b071a136c4c29026877300642df951f077219ac1aa83f1871a212a1dcc0190b7e547c335800f00320a842df921904d60d548048bf504ae2a02150c20727ee040c0a8821284b7095c3f140198032096c150804f0c9e147c33687eb0ea217fca90951a866b146463442a184b60064327800f098219ac1aa866d0fd61fa43fa90d720f61bfc15083b90a32144c28f90b925b617742ef9163216a028c29b86b91102220c20342a18c9e19b43f590d70f6639f428c94f5071a409c99984db233a2c1a12dc2a1009e0cd412d80190a3e548468642a1866a41dc3f590d700320a8446390bf134d0a8619a800f054219ac27f84f285430cd400c800f09b60a8219ac25b001e00641f8804f07e2193c900851f20ee1fc40a884ad057e170419a90630bae3b52256d52125ba345a1f8c66b06aa0e64327851f272241dc3f587b30fe20544591897507e10e6683b87e90c9e0e6212dc01904b612b40278c9b0c9e19b43f4907b0bae4f846fa44ad8c9e19b43f590d7077324cc94d8b1a84b7096c027800f0032193c26083b90a3e4e4462c43b98c9e106c1dc8335866a19b21dcc55f0c9e19b428f87eb0fe21b846388c6d20ba172484d8599287a1284582425b84b60062109c355057e1704901821287330b2449b425b8c9e147c588892901b243745f94019873241dc3f587512992003c00c804f07320ee412d9521142e29944af425b8c9e37bc900803920ee1fac3e287e50abe1ecc26084b1095a0f5c12d89168963136ca9e43b98c9e19b43f587512a510e6600c804f07320ee48d184b125ba2192258d0770fd61f143f287f106d609bc2f982bf0b82418c2eb889b28010ee61cc8019009e193c63d89e10cda1fac3d983b9085f316c9688c6287731fac3d98e251cf600e43f886c118fa106c19a8c812136502c28b83b887330064027800f085e0e6425684fd12ba12c469c84ffa94a47da27ed0770fea1bfc3f886c10dc21fac3a887b30406) (ReplayFast.packedGroup 6 0x6fc1b287290502554a394c34710c246040df87c10c6e4e543b9444f82761c5434f844f09d91c5609d84eb0d4a13c4227c1bb01da1c521a6cf2b1e450d16227866c836b335466b41ada97a24fa09ecebd09e104ee1b281ad027604f47518343213a0bfa09dc13b007e04f609d81ad09e20d1c72f8ebd168104ee0d68365068a04f409d83450d460d9411f81b5076504f60d6834d027a3a8a1a6c3450d460d9417c8631069a4efc38ac34506ca1b641d6413b85fe04ec42946ed9c8218c401f82f68d770d141b28e41028218c46da41ad941606b433586bb09e1113e3f886e1089d1aee0d686ed068a0d9435d83450cd60d9411f87148ddb0d140d683650dda393c3d682db009e1c86117824a8e2b32dc27546ed8416080c0d6866b09d6058496241ad871e06b236cc19702991aee0a082fe8d5f108483746718b961f4231ac45907a5176676385d91dca3cca0e3c1c727124ed22ffcf35207e108481c42f18c760f4a0d6c1ad09e20bc41a392970bce172c82342f19d7a17fca768ebd0bfe0d1c17888cd0c6a271408292970bce394451946359d7a14842ffcd2912c60d1c1788bbd020a4a5c2f391211f6106b60d684e91a6d167e12b8aba8a2f145c29089a48a2f22e450e4341a01628ea0d6ca0d0d3e0d041a28e5f0bce06b42f385ff068a167c28b849b0b964114820848b0a5a27ca28bca210a5a145a2ffd2970bce14740d6cd7f0d3e0d1408f83651c8218c4a1682f9027a05041d98fd51e6e46a404e8f610ed206b22eccebf083a3cba2cfc69f068a0d940cd94f1291a0be228bc9c513f6288451989db14360b3c24f86ae8a230f7c24f911489fb28e42908d5289c719741a58500896319ec75d447b8db219ba227c9ef0c9211ec22791bd19d2145c4ff447b8a2a148c50f91bd1449113e67d8a0687e312c44ec8cea87cb47744c643138626148c4c743139316145c54f429da32e4ddc8f7425b8c9a470a0b2cc6907c231e2067d46f02ca05d2007c00f019e270a007c25b001e137c06795230626096c067800f0cd654cc1dc8a19053a0f941f8851f175a496c52d43f1801e033c12d83132a660ee450c829d17622ef452e864d055e172c6ee429d877219ec32185c31dea192433787f10dc21b0414e851f17422eb459b93f7172a27645d4429d973e2ef41f8829c86270c4c06795028627003c12d84df06250ee69608d2c8627096c067800f0626147c5d0864d2722139c5ca4313973e2ec4326920107ba0a762738b9684bf0794769425ba55a033e12d829d019e193c00783b90cde1fac3a88a0b037a03b41b682d32902060212dc0cf168e096c2bc83b905a6193c33787eb21ae3a4c3fa86ff0ea24cf4189425b819e282c14e825f0c9e096c33787eb0ea2033c00781bd01da0db40c0814f2906311c12d864f0cde1fac3a8825f001e03b414e81bd06da06040a794830f66033c0279423295a313215acad30a322ada12fc00f023e033c15a825b168e4364327866f0fea1bfc3f5875111d6193c33787eb0ea21fa43a282c921b6436401b9017244607a441b8a7706ea41cc83f86bf06220a4c12f87210e5215745099122885f0e0c87843138c9e19bc3fa86ff0fd61d4486c82c921b600dc1ba907328ea0e4a15ac2b5019e282a15ac0cf0626003c14e825b0c9e19bc3f590d7056a43143a8814f29063072189c25b0c9e19bc3f5800f053a033c86b82b5218a193c33787eb0ea2053ca4180cf0a3e30b215ac0cb01da23e214ec29d019e144428f829d819e34f212dc0cf077103861ee9490819f03840678313009e0a72070c0cf06da096c00781bd01da06040c8818701c244441a4814c84b7280c12d82b5019d096e0678313001e10bc501825b0b3d10be50180e1801e0984067c0e123960384271831321b2079407080cf24a60a721f2c4e700f50386070800f019e0c4c273842f07ca4b74338851f2a162aa21f2c64f0cde1fd437f826f27ee4b7427e40e181c20c4c96e8d3e872f147c55040e194062cc4067831321b20794929864f0cde1fac86b90bf02c615e43f4800f023e34142b291bf09720384613810d8a363042070d0d90c9e19bc3f590d7217e00dc16487e90e8a1d44a828375290642ec18880b1039207dc38a80e0819f0c4c00785d90bfe472c08f8543299e193c33787eb21ae42fc86c80370fd21d1416490170fea1bfc3e287510abe48043f28397251a07a41cc847b0a46033c28b817107ca129c0868e8b0ba60dec394878523da4a3c22787dc8bff17fc31a867da38e2d0a31ac5ff0bb2003c27386348cf3147c52346358c9e19bc3f587b32402267ca1a45ff801e176432783130cde1fac86b90bf0196047c0b18397001e193c189866f0fd61d442ff90c5290255022ffc64f062619bc3f587512a8254148e7953a8bb317644ce85d90626003c08f8a0514460e5a2eccd0302c60c4c007811f16620e5e3278def240200e433787eb0f8a1f942af87e90e8a1d4486b82c9217e07a423d8399202e0e5c25384a90ef9169e593899a8b3f34eca8287de87e3172c723431393be003c18995150542003c189859f0c9e19b43f583f10b4e1d444dd45a78ea243140a7851f23a62fca1f8c64f0cde032c1f8459f8c9e139c2178c6318b632042e58e1a885f19ac03d43138626003c15084e70c9e19b43f587b3283239f4a5343f18fd6435c85f933a8627))) (q (q (ReplayFast.packedGroup 6 0xd9407184e901c60d949ae84631caa0be431b92ce88c7038c1b284dd26ba01141c6826109fa032c23184e316a21f040f284e106064b3a271c0e306ca18ec31e84dd26ba0984035c3eb00d50d9613085e7008a003c1c6836489c31f7c9f0930b07be15fa26bc69d0a01098627e82612a610f364c0892512f652ac473426189fa09841e68da901c60f3c26b857309fa09843e0804501c6138411a85ad0c5e509c42f889a89c313f407181b301c60f3427e82611b524d445a887c10de601141c6854302c61024481914d1e5a3f347d38f991eb5098607184fd09c2098407681bd25d9138627e9531079a038c1e789d309af102c278440f801e34021e7c69d09c50f3627e93c52a610f1e71e873681c713f4a9880e3109601141c683c70fde434432e90291a0a175c2b443c998e62ebc5558f091a390f1e02287f286eb15742cc8dad0af902fe0b285191a1235fc05f41af9aa6167c6184165a242449a071c02501c606bc1ba83cf004a038c1e083cd24e20114425838d04d61cec07183cd078249c401281af06ea05941e381e50d59059627e80450792212c0b283cf84060f1e21b872082cb09ac3ef93e10ad24ab428c8e5706fa05921bac1af01c60f341e0927109fa01141e483cb004a212c1ba8881071a09ac923904920a216d438a91f5224d0dd60228374835f038c27e884b0816103c275840f08160f3400f865d0b5213b413080ed1d6a06bc926823509ad0dd69f0930b17fe0dd43d8907b0dba195a071c02509c20f3c1e386030406038a32bc569053a33da301c023004a13841e78e69078e0114a1c8602878f0f3c1e38045001e212c8958d0a879f0f3c1788b511096009413586568d5b34fc8c58d048caf42442b444e189fa195c9ae84e08caf0fac1e78025109613f402282f116a21f04135820b092a0e3432b87ad248d195e9f087df26160f7c72b856885e318f417844e1aa2a13ca1e7c045076a0094425838d07a21fbc9ae912b10ca106c27083cf16a2080c16386310a021a1432b822f20a2412c7f692a51ff1195e9f087df17fe0e142ae849f0cae34fc2b486ad0b9e4e8a33ac18924990f3e02287ef26ba110c42583d122562194270864519ee19ec2e293930cea0f3c163888b11351cee39d8d7a91370e34813488ba7c21f7c5ff83850aba127c32b86fb0f8e465c2b4486590960f443f7912b26ba13f41e1801f004a011432288651103080c130886d88c61c82432c495071a171492387ad00fa4f843ef8bff07be414c1fd8385222233dc6e59393030619d40ca8d9c8f5b412c3d6904e90bf1f7c28f851318ce0de460a484b8bda1fbc868865d0be11fbe02287ee87930f24a9848479aa630c4a508aba8aff4f843ef8bff070a127c2ae857f097d21160c8924c908744440a38186850b15cc1424837893e41523f9c7df255a14641be89848fdf003c6854459803e009487284588f7f195434a946310050e165c28383070a2fda295c52b0f7e35223f6c649211219645d747dfa5ea0de41be8b6c8fa3003c6c98ca722a62fa23dfc3db07be344a295c3dd07be339a27ec0450a550d061a08bcb1b3e13f2379c6f302390d0e2f383428f5b1074824463584ae477a301c2c51b8d0dd62ae857b13920f7c48b8b9f06ea318a1b2d2f30687364c814406b882e18d2022c04500d6139c00a40f58b96363205fc5cf1af901ae022801500d63224501404586860d94a2383650686011432280bf163e395417c86370d4a49fa05fc7ad04060d0c0228645017e460411f81550c0502fe3d68209008a03d405f80bb06ca0d0c3df86a50aa2066c1d647ad8fa2064c0cd83430c8a011485286370f5a18f43df47d186860d940228645214a18f431b87ad0d4a0eb40c485510f7f142c40e47ada3020af4301c861037e180c842479795b63864625473b99be1cea3cacd930bd11e3e167877984ae175c70b4045808a080ca978a028eef0bfc68e47739e1e35b2301c1931ce10e9e1d3937a889f347c6aa44099e6a3f4c0928fae86ef35dc6aa42ff8a3e354a022c3431c9e18c472084ef002a0ddc1a18e4f008a19141b282ff0c6e18c431d82db1c6e18f4204843d07a614fc22c437786860d9417f8045002a01a43ca40458686011412741b192ae147c4b2404586864bec1b2801505fe393c501952b01e2180c15e86311c8218f420584ef0362011426c819506ed01160c88376802b113c00a804506ca0d0c26f8463807e01b401e82fe889f0d0c501801506ca113c0dd80ed04c24042227d531003e01b400a43a1813e118a00ac3a106860d943b99181089e18dc17b8231225e0052227c3a1008a1dcc1a1886123021a941b28645089e0a023b9c3a1068601143b981bb01da04540a6477386860114279865f1c811da67aa8fa68e772f5c6208d791b7a2b4239bcd111a8d1ca61ee83df15351c566a283db1a1d1aee1ee83df19b90e86501953514061a941a18365074206e41d943a194061aec02283a10d4a1bb624c853d0ab11aee1a1836514061a940dc83ac8d5f41943578f448c07393c12582db045d0ec666183b10bda46ea227c6030a7a369a1a3c5051e7d04ee7ba8127024a3dc2022c365008a0d0c09d86bb0dd904ee1a18045027613ac8c0823f1d6a13c2140c19b0a49011609d8715068e113c1409181037e0d9417f80450cd10a0609d80f10e2a113c1a388612302) (ReplayFast.packedGroup 6 0x88688b849309e223641f587cd22da4ff411083a3030d0b6e28f8aba82030b3c32a83950e9e3aac166876509f6120438994590622040499f427b80d60be41a58c210a3e30c2064c64506da1a8406493932685088e0d083950ec61d4429081af271d083e0ef82f9050a150c0358349069624944738819122a205c32a820f02c626041e6940304ae177c2ee875112421d8c15687890729083e035834906960be446741e3854e487a0efc285001a01ac1a5804505f2077c0918c9483bf0114035834b05f232845468b93180a0b3c32a834912760e343228cab05ee157c12b87530eaa385c38986fb0dc6171c2eb9459061e12743ee8ca7191a085c22185ab0cc6004c20681df18e60fac070900c82071204a0340b196e62e22013c0b1267d0036035834906960114013820b001e00346cb8983195a2fbc32a8c570206364c8a982cd100220240d087510dfe28eca01836d27622b9a081cc5717de19542b693f715ce500c3a986fd0e262024a32907f25e21b1c6b1400d808a009c035834b001a040c0f1808384160dac2e1820f1ab208041f48083051d078e00792f304f60b740f1822282070114007806b0696009c00692f327ee09ec62f82db17960b7475692f0801b0114013820b00d60d2c178834302c6040c00792f304f6088c32890f11002201440487510d821bfc1c982ab05660abc54c8ae514f629a455d8565241a50f41af851f0a261214251800c85e3009c022806b0696003c97993f704f60b6c3bb82dd055e0e4c3b187670ec21d44360907b079217ec933848917390b768eb8aba85b7172c17f846284f7003c6558b9305ee172c32a908e8447003c5f487d115c20df475642038a3e2efa013c027008a003c035834b1b260e3497985e720a1078e2e790f1215a499207acd4f0a3e3462074d3dd0b9e1242071c06b06963402013c3650686038c14280e90c6218ec16d82dd247a0dac205802700fe06cc9dc40e981d201ac1a58bcb008a0d0c071820306d60a140f1800f25e60bf407a80f12862103c3bb822304f612cca1341e3801e05e66a4851f1a2503d6022836500d60d2c1a180e304060dac17e9431050a003c97980e90816401c11581e304a205e4a1380f4850b01ac1a587ee844709440ed92a321f505e631c862f03b6094a07ac773179635d487d85cb06ed03a6071836b04060d94331840d24b205e417e80f506ca038c101840d00d626f411b822324d1038e022800f00d60d2c1a480e925e6038c14282f106960d2417984ee85ef003c6558b93151a500c60242f385e6090417a884f0366064409d428580d603a41198365081a26f2071c04500d60d2c0748241041207ec17a836506920a1400792f305e213bc1a088010ea2145c25982f70a16053c07185211aa62aec6188bbf1e12320a17bc551033204ea142c045001e01ac1a5850681d30114035834b001e0d941a4838d25e60d0c074822b04760a1417b84ef06da0bf416e811d0a86058c0d984ba85ef003c979838d06060db40b1864526d613bc2a185c50d1e155c25d428586da103407a89d305f903d69e2900681d30114035834b06860db400792f301ea0d941a4834d05fa0b1406580f101d250c4124938500b210f421b82f1179616ac2e382690d2a078c17b900708860a1217bc80110061f1437c92cb05ee04aa178c2f117960f32283c4db14190d36022909708160b147f98069049103d600780f5069a363c56d8be319423ab48a944fda5d22072271c16f1e35138667a851f1a5512ee79c8fd71fda52dc7da44638b9634721b2c3eb00d60d2c022838d11b2003c979852b20910d36650837d17c50d0e035834b1a6e0be6022800e81eb03d46c742f797da04146b042f19302172c4c1413b82760d3478f4173927e52a44a1406b80d60db427e40ed81da0e0c1be8bf281db2dac1bc8b8081c728e44ee89ed261a264a035c2f70416080c07184fd01da21cc1a186f3041201141c6800f00d6139424992f306ca05cc17c924d2a62053c0d88769047e182c2e3838d25e61da4163843d086e0bc42218f8d203e362423187971b19118e979884709760f842ae8d1d18422aac5d787ed19650f261e48c2086cb011427e80e301da003c03584e525e6124c17b820b040621cc1a186f3071a1a840b982f9058e54c42059137212e171c11a87f90ed2149c4928981127618d4473417381da038c03584fd05ee08240fd8365079e05cc2a883d38966142a1e7c4930a76445a1b2c4fd0c8a038c0768045071a0bdc101806b092606cc1b29343161501ae07184fd01da0bdc105820310e60d0c379820903ca01141c683cf09e24344042862f0c6218b41f582f90196138403584172a620f4c27183eb0306141c88b946b279e08840d6406b81c613f407682f7041621cc1a183cf09e24344316862f00d654c21e7c0e309fa03b44398343079e13c21a1c0e309b6011407184dd05ee082c46c800f25e60e341f5852b203d0bde27e80e30c8a03b443982f70c6e18c458590d10686118c27844e382e63702231c4930c8a18dc77a81b306cb445c0ca8e70868713f407682f70c624344022800f0a7e3402130c8db0a3e2372076c4fd2a62011400780e301da1394979838d04c20d0a076c0e30c8a0d949ae869d08c64e4c0768e550b8903b627e826101c60d9423186450d3a4e4c9ae802501da21b410185c488c7)) (q (ReplayFast.packedGroup 6 0x19e50181b900cd03be793831280cf1a94335824505fa019c34680ef1039019e194800d01f61a941d686d900ce0bec40e4245858603960e980e506524e02100c20104d9076632185890c661a3a0a0c45b00250396192836901ca170c08bc1d90511039619282f70cd601ec07286730fd61fc43e286e10d8234fc2b492471a0a2e3c1f840e58cd60bdc0e98325065201ec279866706d2190c86981bb022e179c35583b30d0a05040a6824501d6039419087b70ffe14a20a0c14110850ca619b81d2864b280c17bc1d305ee0cdc8c042f99d0a44e411042f78d4a074c33582f70d1a16fc17c82fd903a0bcc27842f78b16074c00690a905ee0da40df8cc305f2064c93e42f9867232da17bc81d05ee003407d81d30cd60bec02084f103820be217dd0a924920fb499183c525d10be619b824526e60532077c1d712e6007c07742f7a6021a9440e82f3893251c20e9c2f7255a0bdc0e9800f06d21a940df82f32aae428c4e142f785f633dc17c81d31432003c17b939a85f30be467b82fb85e6190c17d85c305fa003c22d8799002617b417fc2bd0d550bf617d81d306de170c32181cf001d0bee0e9800f037e1a941b482f30c9e19b43f5875121ae003417c8e8505f642fc17e80cb23d6060217ec369214647cc61642fb86d2428c5a342f983a652fc00742f383a60bcc1b4800e85ef170c2b887ff00fe4b82179c5bf0c862c2c3198fe085e34e3c60841d39406074c00785c30c860d9c0e7881c83a7003c0e992511fc24c7416194870ade4d24020843b07d9074e5018491050a150c0e9841b001e0034a918a0b0c92433c93791072206172c16490d91de61fac3f887e9054e0dcc1c387c50d821d1443187fb0bee405c45980a708e61b9c13886cd0b7611842474285801a472a0e9ca030922003c2a1800d0cd6207427a91cb2a46282c9398649219e49bc88391030b960b243f587f10fd20a9c1b983870f8a1b043a288630ff612142fb9017091a074c94e4213852e0e4439a420b870a4c2c1fd8bfe8413120c87742038bee499410941df97e629bc7199264824719cc3f4907b0fe21b043f587c503be048c10141fb8d424e4a0e7c6a5272504063ff90e481e316fc77740ef88ae4ba2035c58f230a073a022c51b26bd0036080804526ae0032027c75f28c9012e3d084cc808b040403582d900960db451480f1008a50543308085009e0ca40c8818b0305013e0c9818d03050116080806b00960db49c381fb29ca39d416c80450c8a082402784db1a15013e0228d0b00961914022810100d6505416c836d29ca39d4514938703f60824078804f04160a1433f8d0101de08d4259827b064903be07792810c5e509a105c60f078a509c680404f809604040358a29008a0db49c394e50c8a50540fd80f11a0217149c9854f009d08262788d010412342a064c66109ad012e1058101009601ac50184e909ca0322105c04b09ba280a073c52b19a1032633085010d3a13b2027c15d07a5012e69b8045808a50540064045809e032410582f90666539434680450a5218b431c82d90f822074743827b0dd50116064820b05f20ccc44294e50d020b643e08645008a039c17d804b0f6e4924317932309f90116064820b05f20ccc44282d90f825394343868d008a2e1c1788439268d0bc6162843d049d0b766058f768193013c06442099ade15dc3e540c9819208240fd81e50c920bc48fb86490cda1fac3f487c520f60bc4a6394d10a3e0b746a242f18cda1fac3d98def1b66345428f8d4a81df513c22040c9801a0b6408080450c8a1f04179800d270e1a1c34682d902021f0406480ef14060bdc17840ef85fa19ac07742fd801a040416c87c1270e1a1c34680c914060bde249934685e7199c630822905e6274440d83791416447411042f39ade15dc98f40ef81de13c2178c649068a282a077c00d0202221407782d90f8204cc179844325d240dc909822905e10bce50590e727b90bc6259827a850b13bca2794da84f7064c0cd850a8447462c9928dae8193003416c810126aa003416c810101921f040f28223008a00340648a2905b204043e081fb01e209ec86787eb0fe21fa43e286c120f60a1464f8bfd150e326ca148c9c850b0a146c28c45179a361a142c2851b160b76259829c850b4b942e7926514e909ee02281e504f619b46f787eb0fea1ecc37f8db31b22313456e8b8b194509ee3098eec844708848e091f6844334c42898fe28193003416c810126aa0322107c5cf24c9032602280c8840705946f18c2e83bf13fc63f412382ca499453892e51569032633987e920f61fc436089df09224f742e792e524ca03245384107866a318a080c3330019038e4e7852318210326290810681832fec28c8bf48107147c613400d8182032400693d901065472060c04500d60d2c00680c90416003c9798fe10c76156c2df93d90692030407188cf0202048c4e38bed17d20684a3e412382460b3c1118a390ef228d2091ca690446264a080cb7d13ba31449f240e3801e4bcc5468ca719562e4c3c78c048183082c06040c9808a0324035834b001e4bca064c285008a0e34006806b06960be407185c10246032428b40e380d60d2c17c80e3175e0d2c10140e3801a01ac022838d050a0d0c1a582f906da058c10781df0a860d2413d82cf0202067c07182210a4e14e4709810509c1) (q (ReplayFast.packedGroup 6 0x1141cb8ab08247048caa1828f02060da40df82bd19860dcc33986490fd241ec97f80cb24f60a046cf8e8485032d1c86e82d2829b198c26c863922e9048e0a6828f020606fc35281230501053608186a5051e0a741444123854e0a24a5f81951b4e36dc2418ddb09b6555c091814d1a810a061408102853b0654292428f82060a741479032853b0a7417982b5255a2cc41cc9223008a2ac215acb4724460ad217bd22314e10bcea968102853b0b0c14e857929ea4ab41798e2b0b8e125a179c64905a6245c900429d82060b0c140428f8b8e4ca416186a31fcd0a06661825b83260a22122c2cb126d088643f887d0dcd040e0068102842736cca3f87b082f7097c04a4103812a079476991ca819f1fac3fa90d70ea21bfc067409582f6003408180952396277c50590cf0fea1bfc3f5875121ae192410989cd292a27f2109c521019e3042081c00d239602544ef92230a46147c50589cf10462094324914906f251a412c87fd20fa1afc2e5810284072c4c9118a80840314844104095812a280a0efc94f12ba0f6c4a14173932205ca0bdc0eb299d025607594cf012a08040bd81de84030cdc352838b0fc1077e04a92fb2395076651e8105149105ee91183e50a3e474204ac0eb012a533c00691cb1da607a40f895231416193c164855f0cde0e0440e92010fd61fc43f484f50f8a1c7c36087450fca02bc1dd90170ba61e142e58f6a812b02542484177968642fc5db4095858605dc04a917b275a550c75081db049105de1618177253e218c99a837302f5074e32c85da82a7014c50940a5814a054a0d5c685050106760b188b4830b19444f4417781d6533c00681770c9222cc4c38381239505de006815ba446472a0a6d545183d048e86787e90f3e136c28f8d41177a34d42528d288233172c754411785824632083c5cf1c8d009e2408026820338bc76440fb87c21602077c369272503ae07193f700cd03a61b784b080cf074c071866524a615b403380e924ae08b42d68431251103a60e980e30cca494c033822d24ae3a9c9a291fb07d9038e07480e301d603bca69821081df019c07480ef24a203ea077c0e900ce03bc07dc1230a32147c69f8569020e2f3460b40ef81d203ac1f480e31fc24c7431d862d19ee190c50c810081d719ac074806701c601ec35380eb06de12c467b40eb824619cc3f88d3f017e147c92386c10406041a074c0e91ab2038c074836f0b8603ec07581d307d24e6c0ec87ff1432155c2a7815b0232045c0ce40e980ce03ec33987f10d820034091851f0a2603a40a6854901de2a7c2338cb923cd05360ef8e8881df18e4091851f0ce61fa483d87f10d821fac3e28e87029a053c60f8b3921ee31c2074c0fb00ce048c07186730fd61f1407583e902ee2864074868d0ffe1622074c0e301f6019c33987eb0f8a048c0e98177143203ac074858301dd05de289851f153e33fc11091f328523052077c3e907ce3f0c7348229282d03a6006806701c6150c07d864902ee03a42ab81d881d3048c28f86730fd241ec3f886c10fd61f143a885e702c603bc0ef80e90b9e44e49728ddd1fbe06aca148c6e82ef139c075411786e60be2075c66b022e13c407181bd023e19ac0e980fb022e0614075826f0bce150c742833d0442173c1008fd481d728640bb80eb09e105de1b785c302ed03ae0de836f0962286492480eb264612cc2a78508840341f4109922a830b019c07d81170c9219bc3f4907b0fe21b04370800d0246147c0c281df01d24b942e78c6518de096c62c418599e6346c65e91bd1a2d03ae0759412822f074c07d80e300ce003408b85c30b160dbc85484df269a061403f83ed078a0f0484a4177a81215c43ff807f051d045e091851f0a26045c742846723e62f3460a41178a3e192433987e920f61fc436087eb0f8a12bc26f814d183e045c59c414d83be03a414e92e518dd03ee071866b0b7e54e403d40e9954a306c59a8cb918d9038e07d80670c9203a433787e920f6277c24893dd25ca038a07dc06701d2192433787e920f6277c24893dd0a3e148497289cc81d326c4033800d01d203ec07b89df141612449ee85c9279a0abc2f388b31f3503ee50185bf0c860034033881d06e207ea074ca0309ce280c03380e924a2003407d81d302ee16fc350931d06e60cf40eb804104960c8c0a685550c0e05ee2e3907c82ef019c074925100ce03a40e986430b7e3f84319863b0c5a1edc020833d049e044c0bd40e98c9219b43f886c113be124493993dd245203a42449265131614841f2408983760eca033c06704023ae2033c1d3071602240e9833710c2019c0bb82a706d244f41224177866e0da412783ab00d2162459b817701722112077ce851d12286493e814f01de045c6a883631571045e28f948512a903be5a394c314a2159488f8e228113022450140e5858603c2044c0e501de0222072c2c3011302242e18367022d022603380f1001a139c07b81d301ca09a417992570cca0224a6f8f51073e22cc7c442f3801a03dc0e985e7066e093c8bc8f51116603a47cd40e580ce074c19b824f07564f22033c66b00ce01ec07282a703a63b341224289837e0da4a4742459a7e49bc2b440ef854e282c937849080cf039415e8a03048a1a94194806704d2021c33584f105e603ba033ca0303a6019c19486a503820e2c1d6868d0b15) (ReplayFast.packedGroup 6 0x9e42c682c3001a0dc216fc2331d4d0a862aa86a12896181a0aed25107e601941274133826605720c1c0d501a62bc2088c4c711bd010e0c18043022109ee750801684a7190c9d44247a4022d1a114c4e5008908862b685870fb65182061c0c311e5085616987ea8423192c23d859a840b009400f8214809b027c6e4802f08a1001632e8e6d1dd61404a30804d000904be2b285d7025d07e6a328e151e1107760c8819924ee142a097c257059e0dd2088d40d0109038e26884ea81231a6c722406180c20244071403d817200f4097811083af0b24a8390be83a748e44b3415d81724d32088c00d01f102fe028847316b646bc73c408382de1e9c7d640679c0e38143474045808a02fc15081111a7e0abc03392ad0ad24f440414111801a2cc405f82a100ce4ab41648045001e15a40888d0b0106095c72e87530d36248468190b7054e16fc749860903ca171c7f0855b2209044605f82a1008a15a4784808280cf011405f82a1001a2cc40338d0b234e34fc157833f04de0b1480c4067808a09bc33581110106488c3f58d0321ae2754033411384ae04362e5835d1c2e1bf430988091b3d02fe67b8a03008a09bca5f4069a52e0dac51385e705fd011605f8045140633dc33d806928be34fc2b483690d3e3aec681855f252e289c1a882bd1a0a0dcc1c0834303ca085c1234069801a342c08681110fd6435c0418b3102ea032c67b8a030a7e0bcc034410d856a043205fc0bf008a04443f582a11a16280c1b7808306f251a40cf82d305bd04463398d0a821b0db468140bf817e0112060c801033e0b4a05fccf7079202fa041c10d0106305a05fcd3f0ad20574682856502264ab40068a03143202fc27a81d7248e0844681827b01821b7c37086e30d823b443b781d31ed6502c2fc8b8f08e204442a280a70441030632a88051b3e0e0c1be80c083af106c0ae85e7017e044c0068a030ad24ab45988d05092a195416485650a7e341420d841703ba170c6ac820703ae010435741dd8836340c1f58229265e41642458cdd0a2233aa0aec65d02ba076c2ba825282bb044c0068a0302ba077431e93c726250776501811302ba057c32e864103f207741028cc683bb07e4501811302ba4fdc32e800d0cf619042b48d031a7e4ab4598855f0caa0b242e581dd0c7e439424e807f0e3e1bec14387d310021f1c15385fb24ce1a4c965854508c231a20eec6390ae64c4a0aec1dd02ba07e60fc8a2e82bb1974320832702ba3a1a0eec00d03ba286417141dd8c7619740ee8252864f43941b7807f031e06540c1427b9a0634fc9568b311a0a1954164855d1d6e44b440088090f661c7c37f8ed1096e11a466e8c630a963992089cd3f0ad20cfc5018a190226172c193833f0bce411a089c33f001a280c1b7815d031a09ec021927d022612ca1e4c0451406517c33d8cf6878b197433184f08137026c49f89f101a62c921e0c7ab0ed50ece0a481c2875b4d0c34743a7866e36aa1d1c00d168d0b760068b2884ef09dc16e41bb83760d3c1b482bd033606541d690f5074d042e5f7810b17c10e660068068800744bc00143978caa0c3c97590ca87170b241be90c88703175c1094377869a43621bac3831c2d0db610380ea86d70d44a244365a4d6051c5a0435f8bf611842db434d83ca03aa1a0c65516ba0c3a191caed03da2962190c2951e1502ee9b49496802f061c0c180bb002d0c0e15a800e85bf0034598410d8a32043213ec19f262d004e1c6801282b707b43d1413d83da0b2c65240e388de117c3954087871a004c22183030416114a040c1051f6501a619b815b010e04f420d940f0d4a039416f834106420c8c03480e3047e460407b80811f12112c1a488b31ca609f47e34323866e3fd4180824d04963cd413c90090b1e44d4364832286830cdca718340864700ac3cd8f5e86433af419b8323281d056e19b940f0d4a0c841c58337281e1a9475e88610fc23e244d788c702b622ca043d40f0d4a0cdc0438321864203da043c38b066e2184116834d0c9219b43f886c1010e0a9c1618f8908960d242fc40878d4a0cdc3f088612106021c7c48e5311650d3619b88611d7a26bc7c4434b8042006c10a43498896173c4644345918a0a1a1a1c65126310d062e18367057a3ae4811826c8673066c97742558d3a469206fd311247e095406f858e84ab50a491f825507110b7e33282df26a50cd62af85cb265d09de7a38c0b04ee3dea193c661045a0c9c1294333a27a0ca62f89334864b1a1434683b286471a9469b832186d20e2ca33431387be2caa17ec1ed06e90bee37884be84530f7c1ee86bb19b2122c2968eb6822708a408990368093012410a42f9a23e2d1a179c36f25f90bc61ef83dd18c50b4e86b87510245025e04b8708856b0034085428f857a0222140c62b222502261b4834f0111048e0ba92992481042e15a8281057a0a3c091810305a60d3c0dd809306e6040c14782d30376047c86787e90e8a41ec3f587510c920da41788af91a7e4ab428d851921e20b24921810b18210bc686787eb21ae040c95790bf01963152169d0cf0fd21d143f5875104de0e3c1698d3f255a146c28c82f118220e0c86a9337199d0b4e86787e90e8a41ec3f886c10fd61d4486b8649255e4b9c80b8d3f217e253444a8c270ad60e0c99b8ccf271d0ad60918b308503048c5989223008b))))) (q (q (q (ReplayFast.packedGroup 6 0x1d606082cc80e301c474a800d0ea201d442e90af108101d63a8851f107a42bc42c407181e601c4022407381b20e2a038c071001a1374274869d213e024c43488111126217485787530e2651948d2884880e3011407984e509d2005403880fd06d206fc13d8073105e147c415407380ea01cc0ae83a9011e11120aed15502ba21d444f889910f21f941ee871082bb01d4039851f10e2220c2de888681fb057428f820080e303f4038815d904a148c43c407189ca005407e84dd1126210403a80730ca601c444c8005113e228c17f910080e301c403981ed1b32217207ec4e5002a427c27480938126147c406409381b2024c28f885881e7229428f888e812721ac8574079801a2c4a037c0f7006b01e41f94011858600d4037801105861a8c12693db04560c945e886110b42374c079913d0126063c0c5818903720da434581550586047c27984ef113a10e42608f0301fa117478980791e3a3e147be8f8307423e1a079c11f032e0634429889d1d6101be1618333031a01ba01ac6a3075600d2037c2c30652214a01ac11f007e047c750944904d2004416186a3071e057408f90191ebe402472993790e6246547f5806f15b600d40798a531532058c06983dd1f122e1c818406f9fd603cc0b1809480230b0c2f9811f234e397c868836b0cbe2d04134840d082e3a84008840f07d204147d28fab1f463d2402b827307fa01ba139c27300ae2a5c1fb806e87d3047c750826907d2394c56043e99962047c750841704d210c41f483f90be240ea1fcc8310be60fe480c8f5f00de4022218cea11ca5103e750841704d210c42078e5314bd10c67508b7717ca298c12b803f1c95103e7508269081e29641fd9038881f1b5c1fd93e2881b397c8d38b4105861a8c1d5c43f0c220c96192818d0755102e26d804487e737e46fd868e820304048ce43f19c5e3b421f6c175217e29520c1c8b7030626e406c899487d3175c56143e7801a46aa1e9c69b0b8245da1e7ce25168d0d560068354879b246428f891a8793150c022433b867605521e0c26106d6469c2bc83eb035a2644481838d20910ed62e5837d24ce0b2432a88011012435c3e2871f0dfe42fc2db83bf015e0e5425c81710ef90c5e86785cb24de1fc428e907d1ee60a5c29186c1062e17da1d6d1b702b50e06326939080f74f8c03d949c86eb00bca28832086e3147c62d407b80f606d612a804480f7011465f90cf0fd6435c03d80eb03ca38a417789cb01b6302203dc07b06da06d403d92b106e2433a0dad2b106d21a9419b94e7036a3f1a1b8c7eb0fe2435c360835d17e229b41579265030a171c9188c0e86bb0d348f04343869a38a203dd1a700f600144fb43398a3e2e5a193c3691b490c5e053847307810bfe1b9835110c10bcea26903285c719642e7829b86fa4ada13cc5550935086619b944883a73b443d987d30f6241ec2e790f11cc644b4372930f0bf106162e7922a82c30cf476c40f19b76039677d841f1de1020e3ce84be80f326bc08188c680cb079404a404789ba0112020c045000b09e400283cf000a16fc4b992330a761422002c08307ea16fc023806505c6115403c84dd0536010407880e504f2190c0b0800505e60fb41da831703a604ec0c2832705fe0864834432787f625c428a89508433131c7dd4185830a32c20e9d0a909ba0474064866129ad061602b813b03a625ac4b688131fb63cfc7dd83f9005a02740558dcf030a08643c54317a152058422a8f951f1219dc3db831702760c9a18bc31702390c9e7c881d28137026c46483fb118500162df86a10009020e2df807901e21a84002807904aa16fc02380650c8603c403c804109ba105c21a82f301060b8c85483270cee00349bf4327808210d42df804700ca0b8c22a807909ba0a6c07882790c86150c6d090351fa23cc408e8127005a3eac17f85ff0aa6380c2718f5c85e70b8c14d80f1001a510a041c04100f213742df80f1082e10d4023806505c6190c7c283ed001a095433b8756808f0b8c03c84dd053603c4854804704aa0472023c08305c601e432186330c7603c431687b7008e15bc3fb856d09ba1e1c2c2829b0082039413c854305e50c7638581a885ff25044a2844912790bce09d81d31ef23e441798fdd1ed23efc17f8ff085e70bcc2638f651fb23fbc17fc16f296d0bce7a58f9f1f4205bc0b3408380f2137407886a10c5a140400682e30c8618cc31d87b7008e42a42b787f70ada1e1c22a829b0082039413c85430f9e0bcc7ca90691fb6417c7b3813b01063eea179c4dd0322065c08e85af063a17c47fd88c91f263e2c3488f968107131c04142e38b7e1a8403c858b1e26161c3168501047a1d32150c51f12b507f62c585870ade07f214dc4e900f303c403d881c80cb4c9c2c4404181e216fc32180650b124944319863b0c5a01043db406580ca08fc11a8241040e444432382790b7e486413385f31fea01e49048f8880f3402480c8f5f1ca637cc14d807880cb03c407282790d4200fc92880650ab103c607286a104f2124c2ac40e584f216fc00682a1232603c407282a70be2494c27281e5046208fc11e819b03320ce400792f3279e139c49d89011b7e2492150c2a10d4216fc2a68005268d0a86350854d0b7e184415f8fff001a190c03d819b06e20eb213cc1b30d4216fc2aa8611054208f411f81551c76) (ReplayFast.packedGroup 6 0x1ecc38e87231da21dbc36684692765056e109815b2562079c0bd807b1b2a07b416382cb16d2198419f822285030abc2a04213801a079c0f7caed02f60954a59415b83ce05ec00691a715da056c1658b6882b705ec8d3800d05ea06b41eb826f008252741918aed0aba19440ad82e883cf084c140949d0aba0034328817b06e24ac42e7928510720ed457f80471bea462ca2b82cf018232c440081ef03ce1c7c05b849f094e1ecc768849788d2125a1b8c55d001a0c04137865102f60bd40d683d7161e4674164815b8e7e1ce435486df02b612dc25d4213801a0a04a4e855d0742084c14dc5d7168d084e140949d0aba0e84006837d0ca2454c9168213100209c43a8938f15fd0a0632880412562173c14d804125620dc43628809085e0a045f8437182f60b741408317035a0dc426cc04719610dc616483012616387a18bc2f502f50a060bd80710d3e39cc140836924e50b760bd800d00e22c3c34f8e73076a2bfc023828119620da4a2c83710b4d01c616e8071293a0c5c26c8c590d1a1a1433f8ebb0a3e01e226cc68d0cfe01c4a4e86851d76136428f8a9109b2147c346867f00e252740bd922f25620abc03d91b31995136634686850cfe01c4a4e8ebb02f648bc9588cbb151e0abc8d9807a86e313a40d64071862e0dc462c837100e22a3c0f68cbb2606301a03ac37900ea4b921b8c071062e05ec1b892b1234e147c17a81ad097705ec548804509762e5c0f684dd0e920414658437186e21a140bd851f234a01c454882af03da1e345cb4371862e0dc2038c07100890ce608284e080e305ec0388685234901c6346817b0cfe35c4958831706722e5465d886f18b20b242e5855f24ce0df486184e1100220240f881e921ae1bfc9f3807086731a340bd867f1ae24ac4a5d84dd09d232c40d6831702f60ce408284d909c3499c97589c089b3147c25d4365a52e05ea18bc68d062e0d94958817b252e0d4466985e71ce6197c9f182f519621a3434281ad2a8e44921b2c01502f64a5c1a883d706ca06b21bbc0a700b50c5e75e817b997e003418b949d0ce61fac3d9817b168e0c4c73d417b997e0c5ca4e817b1da6488ca20864903ca527433987f10d821fac3e287b3186639ec1bb8caf265a11949588ecb0fb90dde33986490fd224dc165905a862f32fc02283170af20ddc03d4317800a4ac40068839168e136418b899a89b300345a38005256213643528369037e428a26cc00d06da290c5a380052562496c5874123a8d2067c09144d79d422dc40c3412386f2048a236c6e508d9133e35280e9252a330c3cd8140896743cc2ac40779c9601dc7a78f5683770ad48fb406580ca4782044c1bb011112be74991e116d511b68a990b909020df416486ff0dea1b141c983951d26122c85543d786a20042101d4ef1a4903862578c7d00f24fdc00cc04518f6318c25d8c830ce61fc436087eb0f8a006464080e118ea19349968c7e81c331ec00680191902318c25d8c830ce61fa483d87f10d821fac386875121ae1ecc03c826f10ce2c4c90384df240a1f2c26d8bf51256053c2218c5b01c238a40ba80cd09221f9c723848907ae3a742364079840606d42598c7b1502320c9118078896712ec2598c82897706d410144af840612bc0da8c8284a309448b442b1814e11cc2064185a27e06149148159852e0ac42398159071112be2578c7b09670d3433987eb21ae003458991e117e912be1018019190212c464184af0452316a190c6510b9e157436f86e11b660c842cd44b18b9e15741808673042206148e0907d0fe20c8437086c1236a1dbc9148471014e1122257c55d003232042e784b08407318c2578c7d0406316c00c8c8109121f7ca2b44af803232041018c5b095e31ec63f855f0b9612c69978c62895f00349fb8a8118fe00646408b8316260b245fa87df0225080e10182291905080e1018b8301d6079400690d91625080e63d82290606320a0eec00d040631ea00cc00d0032320c022800518f62c4c0ee86730fd616c49d68a8083bb316c00c8c83008a001463d8c7f05e23a0a00cc04509ca003427484dd18fe469c4958c751706041458982c918b619040028c7b18c60fac178851518ee19ec0ee8ca503da2a0477a80f700323dba252d33d1d2505660ac840c894730a417bc2f71605126e7fe8233208d0ed61c18afe80e301c41da431780e20c5a24bc07121611246038856a891f01c4a7f448d80e21e22245c0711d49121603893fa88f701c43d5446f80e243e2231c0712539029603880a482a701c40a9426380e2098a230c0710d6d117e03886da88bb01c497c445b80e2498222ac0711ea5114e0388e9888a301c46ff444980e237da222c0711b9d10ee03885d0886b01c4373440780e2101a218c0710e05103e0389170881b01c45ec43f980e2174a07fc07101fd0fde038872e87e701c487e43e980e2450a1d5c0d9210105062e18140862750cc1ee83128753153402243a183da38c4749438b893e0bea199cb55000a2d4a194c00523ed0c960068b52863f2d6456792231ad50bfe00691f885eb13a402242a5899e49da03bce4b00ee09d47f242738d061a2c1d7877484d349f407b415d827210cc26a815d00460c7c100c64109e1074e19682f50efd057621982a481fb187440340f3a7ea104a060c6552199024e0df86a5053a4dea047c07103a5)) (q (ReplayFast.packedGroup 6 0x59e01a8ec51dd200bc34586830d12399c1398391023e050c0b382b88273190427984f10a9a189a099c0091d0101be320813921d101a60048683008a36ec740802f1dd200d4762868b0aaa0ebc733839102663bec034806e82670384321842d08663bc402383db05e231aa078c035049101c601a8ec51dd2424c12e93f91d6501be01a8ec5052e027c77d80e508be11fc09a403983de36c401c8da280d336ec01780351d8a0a5c321868b0d061a24733806908ee3c144d483c31bc2183c800806680d336ec01a8ec5013e04cc2374009893210cc24c841b1db236ec11980351d8a027c77d86250c4216b474f80090269018614a8225258500d60b48dbb0c8601a41f5803501e211343208071023e13ac2a1806f09320182037c07100de190415f82c3035a046c16d40619e0a3c340308ef0835b01bc0348047006a190c3208a9b15562a8c5538381153903c603480470c8602161f580e480df01a402380350c861894310864504de01bc102823f23e208c4913841501e101be137806f00d200d40d68411003e02146f041ef806200bc73b41ad835a01a40238de10f9203c20d6c24322223752038c069006a0802037c06f04de01c477d8069006a1044012826680e301a402381ad083e01c477841ad82d236ea0bdc0470c863c340b0c41d277501c603493ae80df3a0413a8eb280d302dc0378ed90486058434586830d1219147338dbb00d201c20b0c2430c8a00d434586830d1205ec7338dbb02c2058c07b816782e2019a0b0c1610a86059a037c0b7035a01bc0f1c1b3008906b605b82370c820e941aa86210c52062c0c6832e82c3190427741338d161a0c34486451b76399c093812500ce04cc713411b82c2003a05bc4e7008901a609282431b7500d603480b7006a0d3c76c4035806a1894320924f09e600d405b811b0c4a493c34181b90dd905a61218ed880df190c34586830c821a24322806e82370b0c05bc11b1db202dc3ba411b823600d431286290d061904116917d21c64e9c0c6819b25ae13cc3d2855880e3049c71380670172064413440358c8201c401a85ef1b263c5a09ac5ef1e2d00f62eb803c822b04d46c24071806a179c78b8165054e01c408a851f1a2904563218115026b172c6c3411582ca19cc3f587b316ca49bc68b40718bae147c2e78d1a807b173c6c5403582d2190c34586830c821a243228243026a045401e8071006904d6022853d0c4e04d421b801f082505a60b4817b9d0208f476c4169858602dc034864103ca092c3ba8e9f00aa36ec18084c102d2180478b82a31e161c8c8da877b02f613cc2a685551e22399c240809d081d05ee20d8433080a3bea0b4c40b01773c346dd80470eda42342118ef0816f137c02240718d164dba034c2371db1011e006817b008a1a74038864100d213a426e81ad1962011c8428369037e03bc13d833b11a20d640828b98808f011c4fc836500d1023e3298383217901a60478bf102f6011418b81ad00d2023c6048b2901b2023c0bd80450d3a150c42a815b234a2da2047c16902f6011434e80bb06f2137465884e9035a469405b949d011e4ac40f1865316520b2c9b487471002387c6cf8b9a83c72ca45cb83391995023e022817b09d206b426e8cb10ca60de4594869d0a8601c404781ed03c60afc52c8a91105203640ad41e3808a05ec27481ad09ba32c43298b2905961a7403886110c1215542e38695100249cc9b482d306de2a4205dc17b008a13a40bd80450d3a46940d68b2905964c2c5bf804502f6137465880bb18b505a602394c482b70df416482eb21ae1d8c1ca852100f502de0bd865d008a1a7428084dd00e23bac16f8e6c811f36fc0f1913a80f70df43a38763100242ac70f83932172454c15180a30a6a123203ac4c508a901a626e8cb0808f011c034800d03dd011e0348047001a2bfa023c06902b601c402380412562173c21780c11002200c404800d0ea21c4c37f8a4305ba4c5c103917f02d20dbc4cd404787060b3c034815b0ca205eca4e8075008e32c400682f5148606b49ea81050b8e0c449758df480eb15741c1815b0ca24ac42e7842f23164014a2b80c11002015410d943d011e12dc1dd80b70072125a023c04702f501a60ad817b00ea01ec0348041293a0bd40d684d90aba0e0c164865128b2524c3a386c521ae1d44a1e88091d2638b43c884a91bea07a414f85d702d501a603a807b07060b24180815b0ca2164495885cf085e0304400880321ae1d443e287131d2605d43c89017061e0c4401b816d015a072410e804500d213d49be816b0e02159473583f9077e50f2034c9ef00d24b4a03dc15b288201d49d0807b2562173c1808591181a01a61b7807102f645742f3806926161bba03dc59102f60bd41b593d5035a2fc42e392b31fee50aa03ac17b00ea4ac4a4c815b00ea4ac403d817b0ca2469c17a836b27aa06b45bf930b0b8e0b346fa8ec3033e20044da81e786de0b4a03dd49b02f501d60ad821314da296403d8a7d131201c40bd8075064d01ee0ad821314da0de40f3807a80eb173c2f9859102f619ec34085e9152601d4a2d8a7c8427173c2f9859100e205ec320821324e60dbc34785e70dde3b7419f817b00d24c2a109c17b0d3a27dc0bd869f0d3a1a1c60694b500eb173c328807483cf15742e78df50eb249e4a2b88011006201405183210a96) (q (ReplayFast.packedGroup 6 0x30ec0208c3e8073355c0208d5a806b280466d8523142100a636986bd086a114c02a830c804b192483e8e391c521afc2ea803704e21d0a004c0a307e5001e01480350d061a243048009000e3b641208007086e10f420d80291e2e001c77d8ef11d0208eca458e9e8013002401480070d161a0c32086890c8a04dc75084f109aa478c78b8efb02f651ac13c8067030e0d22004c0250052001c01a86830d1200243048039009a106c0228543005200d478b8e271d8a3c3477d8053053211d405384710d9a10d2026c643008e3c340b08efa807315343da4009804a001c32084370012429c26884f10296011c3458035196e190c320811b0a563b3a012c029000e189432080251db200e421f813909e208ec96b80f2807300e476c402580a2017c0268627004a011c01480350d061a2430686431e2e3b147868ef10bea0f1a02fc007086e3bea028ced907ea00a48f18627000e08ec9f482031c4e131c788404d800e1a0c32084f109d6051c2ac40298052001c01a86830d1210fc3088ed90c4a10f4310843713ca17aa01cc14b000d00a676c8007029601440148ed9000e1a2c320864504f626bc01c804c80a300a476c80070d1619043228145213a01b402689af031245ca014ced90052171c7b9907d00a2001c120803504763b147408e9f087e0a5c02a8f0d0562443c843818b1c4d01462e38ed920fa001c0148241028a3a8411d818b006a37847628e811d3e51dc71340298b8e5304014404d8d061a2434580668073001c322813f01ed00a60228ed9000e1a2c3418559087e052c12084d70129009600386430eb9002632080e2800f00a432183eb00123b6401481691b76001c7788e670c861904023852b083e00c42f980350c461a0c344809d004a182477d85c702ba389c092805f0d9e4544392907c8057027423740298012001c24980448013001c01a93aa800f01bc02380b7000e00d40048dbb014201bc0128039005200ac01680630d9201443208f0d0bea399c74f8127052a06c42428f72805700a404f8035001236ec050806f004a00e4320864500d200ac74b8e611c02375c05c8e2108060c1418581250362436c061402b8c861a2c34186890c8a399c0338e9f01ee375c0e9934f017209fc7138eb31e2a049405f8ee903363c42014c0091e1a009401a80091b76028403780390d161a0c34486451d3e00a4364802b00c63784016807100cd00a614a8051031e11ec7884007806a00e412680610c8219148d58035001236ec050806f004a00e4321868b0d0600a414a804d071e0cdc1a783af0576042c1b98733059246bc8da87c300c6001c0168031276a0bb432c87390e8a0c448638e491bd639648af93b6809b0094004803900de36ec03080290c8219148d5804d0eea0c041ba8f0d1cce021465680e1075624e2042c301052a014402380a508060e443fe86411aaa06c40d28d8309b6358c24f8806805300d40508e971c9a0214059802d0052050c6f840b380c61b24367914722a21c9474686b30c8219148d5877506020c6c7088125038a043c0d881090c9a02cc86d40859c9a00d43458683069e0ebc01480630da21b34393819b1d3500a63218645005200b40188df11d2206dc07c4061806a00246dd80a100de009401c86430c82191404f8061071e0cdc1a7839f021602ec746829705761ccc8d7802b00c600b404240bb852a0aec39991af236a00ac0318007005a02ec6fe83070316379205dc64501ee062c0be8dc30b4a3762042c6451b9a01c46f84061806a00e412480391d3e027c01a80091b7602840378025052a018415b8733235e46d4737821f023e0212030c025013e36ec03786430c8a09bc1a591ab03ca1a2c341868900c243649118d4717c20cf4196897901b2019a030c6410c8a46ac3218d8f0176039496180610d920e8489a85632769039601680311dfd02ee32186411b1e19148d5855d1b660e843dd8bef0dea0cf447a82ee813f00d401c824c810b0c043ba404d809a01be6dd800900de3c32038c17d01ed01be4748069807203c2026c0b7008d00e60048f0d001200e4026841b0175013601c80851b7600d47628e8100de04d201ccdbb006a002402680250b221a2c3448f0d00e23c5c2d18efb0eda01a476c82330071013601280091b7601342d18f0d1e2e01c60388e81010b08cc76c40718c8601bc20d8423277501be01786450bea46ac14c86431bda4b0c0f686d11a8e1b3428c8474809b00d40048dbb014208ac01285910c8619147868efb23c61db403484710b8e0f549b187d91d0200bc96186c90d9644a435883bd1e0a26a48418eb31ea201346cd81f680d31db4220804680730a4474089a9005e4b0c7828ee10611009601a8ec48013009420d8dbb001210e401c80351d8a4b0c364912900d2066c2198efb08723bc41db841b1e2211f41ff84c7032e389a012cdbb008e01a4004803500de0c64124822f004a492420980e480df02140388dbb04f2002401a8ec51d02399c12791e31e2e01bc14c848107d2389a042c0691b76002401a8319008e00d43218249010a168c6e98025082501c61d48f1080d336ec0348591006a1894310813302ce106c21984390b5a3bec7788ec5076e027c3e186c90d9e44a48a8840108fa3c440c780711ccd05a6320816882cf04cc0348009006a19041278249045a059c0b4c5552131) (ReplayFast.packedGroup 6 0x1bfc00691ab020e147c07082f71716291a083ca4516222e2c580401589ce005207cc29907e503a674591910ff9024e1ed8046808703e412980e900860bcc0498ea1099e05541ce83b081d31a9407c80e904a60bcc2e184e5020e3bac07587950281041e10380f98d4a06fc021800d074e0af4a71836919860d4497f927b03763402021c6a5051d000e0de84e710c2066c0c980030086369a079c1cd08c103c62e58393245a1d8c3b386130f8a1b041af40ef85f61d0203ec07d008d03960f683ac81c71f143d9855f023239ea05fc51f01c1001e00381fa817b001c0e740bb800e116205cc0071de902de00390e48167001c1cd40a5800e02f2050c0070d1d027e003863e811f06744e780d9132d022632d944480b7159433987f10d820c043f185c928164f340e48211014e016a03ccadd15c612c456b405b80b6089a001c0070d4a42141b4886101de066c0c9803525fe50940014015802a003a034c3950726028c3279243202e0a5451592db0ffa0146240848c8073003433e4027a19e1fa43a287eb21ae009c137803900de2edca5c80e08073433c3fa86ff0fd21d1483d890f102a44cc49990b908da490c85a8295091d009e17290cf0fd6435c03481630fea1bfc3f4907b004e243c40a913312ba238449990b9072641f418a82ad0552120428c848c804f433c3fa86ff0fd21d143f590d700de01e45db89c11cca048485f4015802a00e402882b5004e02168ad895c804f06ec15a90cf0fd6435c03481630fd21d1483d875109ea01142a18085176e0b240138c28810b0ad4037d0cf0fd6435ca794069918e05dc85f89be80a319ac028804526ce1a9426f8089093212ca028c039012a079486c82b529ed013628980348073011400a8039056a2bd4327804716c219b43f487450fe21b04352804d06d206fc5998489020e386c2fe8b5f0b8e0a9c48383af01860dcc0cb87fd0a4e01445a6814d16860fd41ed842480a35164584404d802a0ad49084039802a0ad401c8a4d15ea00545a390cf0fd61d44a018b088073005400386a3056a0d9c2e093932a1d00d601a8039065500d60228035009a0d44a71869f05120da40df926b00a20a7202fc5d9008d0146114804c807300348fc803905ea013201cc3c900d2023c028804d008a00e42f9804100be229c69780d902b6021201cc051077201340228069011e01bc1be809f01b24a6c0eb90d700aa1d8c26e815b07260abc01c409f9a6a0abc8d98d32811f011403781ed00d2013427280470c3230949818d3280e30b241be873c80df0114038809f14c220cc2a1806900de0132038c071011e027e12a804c811f013427291f7009a00d41b7838f011e05446b8408f808e023c1be8bd517460cd45e9408f808e023c04f8bd517462f4c5e084890ca619c204fce8500d24aec19c8cfc811f1374026408589ba355a038c04d006a011434e8071252a18cc9ce4071809a01142a1806900a220cc530806f955e03640ad84dd157901a6150894a80cf028c2314051836a01360288d01001e3404026806724460bfa033c06900820134038806704ae34040288c8f001a45245aa406780d20ca499c404d80d217cc033804d00ce00d4042836f1a0219cc3f5875121ae014403791e103ca03ac0918c8e80df019c006833300d1019e0068035010a0dbc0388d010ce61fac3d9806700de2cbc5b28b3e80df340433987eb0ea2435c0378034810b29cc0288a851a0251a433987f50dfe47a4051883300d217cc6f1829900e217741f9407180e2340433987f50dfe1fa483d87f10dc21fac3a890d70602192403485f300a200d40b18c91187a2b348f48de31dae0aa41568481001a02145a3827123c101c6003803500d201c49e18ef5008901c603883a2810b0de497b83610c360b5c16a81570e0a451435e83f7080e179402b859c80e300d41b78d010ce61fac3a890d700df0144091846680d33404034836d00de01c40068b5480e33404324806f0ce61fc436087eb0f8a01c40068b59265a2cba038c3a300df3a1467e80511a0201bc5fc926f056647dc0348d0124de192433987e920f61fc4360924b1dc611cc13787eb0f8a3b4c0f4932d285e21ec705406f9a021924028803500d20dbc33987f10d821fac3e2875121ae048c6478c91265a319a034cd0100a201bc0388069010a2a1456685cb1bc629ca042cd0100a2488c647925b1ad101a6042806f1a0219cc3f590d700e2478461e926f1a0219cc3f590d700e24784172806f14e60abc0344085869a3402038c06f1a0201440068b17168e496c525406f80de00345ac406f9a020b9418f834d1a0219cc3f590d723c230fa030c2cb00c20ba2012c379004a4522034c051162e47845fc405180a201a45ab806f057a01440348c3b001a2d54680803506d206fc6618373042a433a037c05100d230ec0068b551a0200d41b48acb00e235940df806e80e301440348cf880df01bc6b440699a0200d415a83371c1e0112033cc150a3e3092028c0691a0200d41b68579001a0da40338005037e2d645678d7300a201be86787eb0ea238e494c836280d301146808035001a0da435281bf21462d1c1a18c3c80cf340407581e5064a38a499c40278caa0e0ca36808f23a61a54013831080c70f7c02340618fea1bfc3f58751262e47a43b892f680bf2f3c0208bd480a330fc0028c3a809b)))) (q (q (ReplayFast.packedGroup 6 0x1924007826f20fa1ff43de80150d7d009e0079543008900960038d4718f64fb433987e920f6001c32480391b3e0094614400f801e011200ac4810099003e86787eb21ae003c00a8039004e03ac0f2851f095d009e0078015000a0c0402d80270a42147c60e8e890d4a0e3c86787e920f61fc4360864924de441c6cf924b00ca0a5c2398389014e06fc3ad881f080d016e180800f002a001428f802700b629bc74490cf0fe21b0410782af24ca49bc2e392311899016e86787e920f61fc4360864914d621446008c0324de441c6cf81592495009e86787eb21ae00541ae8038801f0054002800f29ce009a007d0cf0fe21b043f590d7001e005400280390bce059483e805b01d607948f0849b00aa3a4c5de8a5d030a2ee202dc015000a05942f3800f01c20cdc823400f802a00141c7800f002a539c0b28de3185e41f41bf8f73219e1fc436086e10fd61f141c7800f060219249328ddd0bee20b455a8ab70562159498886050b71009e00a803901d6079486c8e2916d9005600a8007234619cc3fa86ff0fd241ec3f5875121ae0054003802718f600e4006805b0945009e0038015156600e461482cb008a009c33983371c721fac6a2875106c64cac0b6837310c22852013c045000e0054614864900722edc1c190dd219e1fac3a891d302da28541b481bf05a500560358039000e0184013804500d60052030c06b00c2011403c834f000e00e4037915a80f3096c430406b80c2011401c80070ce61fac0358369066e21848c081bf09a60dcc15382d3188e49bc624406b80d601e4003953e80f300e403086730fd6435c3fa86ff0fd241ec3a8805a80d7001c8164061800e533a01cc285008a0034030836d00d6291c01c91ab168e172c937907d054e0abc1b98cc301c101ae0228061007200348d58b47219e1fd437f87e920f619241b6800d24de367c15383731986147c0834061801a001c33e4039800e011400280388033001c00c8b4300c22852032d0cf0fd241ec3f886c11dc608249254061819e30a202dc0bf23c1013605180f8800f0c0c03086730fd61ecc003804d00ca01ac2bd84b700b615f428f87e90fe21b043e2826f0c921aa40e58c1d183e215c0748bf280d7147c2af8c1c80cb018428f804d000e016c1c786730fd241ec3f886c104de307460f885709210136030800700b6013428f80650ce61fac3d98e7b07b20f8c71286490fd241ec3e2893703960b5c0358c711b3e0d5ca17406b8ce61fd437f87e920f63b5c98b91e91bc62f3424080a30532222423040658a4228241b7800d00c9013600380610ce61fac86b87b300b601e403581e523c20f3c07d805b03fe0cc416c86730fd61ecc0f2857d0ab6346c2588d150cca02dc02640798ce61fac3d9805b1c4a0794035c06b0129018600386730fe21b043f587c500b609bc0308ce510ee3044671926f220e492c2e5942f0526378c22e406180b6040c00386730fea1bfc3f4907b0fe21b043f587c50ea209bc00680450086038403c8ed300c207a4056885b01d230b2056c6730fd6435c3a8810300b6011402180e100f20dbc09140798ce61fac003800d0fe21b045a480e3168d01ae021804480c346ac05f8c2e800f003433987eb000e07943d98e2504be2d1a003c0610ce61fac00380350a260384006805b012a0dbc3a890d70a2a2cac0918c10800f016c04a836f0b82001c02240658ce61fac3a890d7183a2d1c0918c6e80c3086402dc05b00c20ad40358079008a003419b86730fd6435c2698b4700ca29da03cc00d00d619cc3f585b1168d01ae022805b00c20b0c15a83370ce61fac3d98e2503ca460404a405b821219cc3f590d70f66003402d806b1cf64dd425e8ab880d70424571805b8212016c0358a7680b7018408482b50ce61fc4360805b015a17f415385f70fd61ecc7128adf03ca4e0a02dc06102120ad433987eb0f660e3c2bc85911b66016c03c40ad815a01ae0858061056a19cc3f590d723c207c40848175066e1d443d987e9060215e43248119023601ac03c411b8c9219cc3f587c50fd2157c2e5910722464b2c29384f9093a110c087c509006902b603081090ce61fac3e287b3071e29dc712942f27ae49ba035c22d1fea01ac3f38791015a098a085c061056a0cdc00681090962293c1168ff5147e2d1c15a86730fe21b043f587c506020e3c925942f06ee49ba084c6730fd616c4084810b001a172c5a3410b8ce61fac2d883e6821319cc3f585b107ce018400686730fe21b042fc85f7014e1fac2d887c50f660e3c5a383cf13ea4e2a030c10b24460184084410b821e018408581088233158414591228217018476981e90ce61fd437f87e920f61fc436087eb0f8a1d4408180bf14f2209c53b80e9a4de441c925942f056611cc70540bf82c60de4a348e392292490476b91e9014602b47a687050e5a45446e48bcd27e5018608593410216011433987e9001a04640748e950ce61fa4085800d02321ecc2498047017e1ca473d8060823329ac5208a8901c21924122410b9d2a01142d8810a81d30de40744061a1ae17cc030410f94fe15e428f81dc8217003405fc0bf16222c04324810b0626091a085c379092603a205fc0bf135619e42f986730fd61fa428f87b320f60bdc41f83791dae47a46f180e909020ab41548493081a011c35e89c925a21792084c6730fea) (ReplayFast.packedGroup 6 0x28602d8a8680ff0dbc0c380a100fe0a0a075c229000503a65de8bbb0b9605545cf406f82c601ba071c003067e13745d840df80b64f0496f404380060cfc1a981910332010a069c05b071902de17a8002801f003c03181648167000c0fe85490d0a1eba056c04500df000c274806f014f1394001406f812a01bc05381d500b60254070921d2a45029e02d800d0ca6038457880c306fa04140d080fd1cca14d43b287610df21c4c3eb907b025a0c44186812322a6017416882a301fd00e68b0844d0822007c1e58dcb0072043a04ac1b5000501be291804519b201ae26e800280cb0cfc0014061862648d202dc045000613a40594051a59a004201ec02106961c8201cc44d0312009a012c0251e7604dc79e4027829a3f2409280ea804b049409990528023051481c400592061f7c45d933301aa09da001c0e3000a0da4022812f00060042003c49f0ca61aa2002c0e3001a01440538027000a172c01280070abe00f402d806b007201bc165851306f20dbc70b8259008a14640308ec105c2053c06580d9218a03d2030c37900c2157c2e5819f05a61d8c40091e91b3e1a64159865308c611cc23c913080b7147c01ec025000e00142e58155012900960538027000a019402d8025012a00f405682cb06de170c07882a704a20432032c005014e009c28f806b007201bc032851328de053c2e1811902a2078408d4027814e001408480df06f20b2c0898050800b03e402280b7000a00f407480e2800b02dc006805b000a001c01381ed25aa009205bc00d020e009c05b8005000e147c0718513022e02e4037813d00a1009e053800d01c6009c02d80e901a600f2074c095008a145408b80b881a700941378041000e07b407490c0804f034c0718027017b011405c8513022d009e05e80270082001c02283e100c603ec07a80d923361cfc371810b054e36fc01c410ba57a01442e389f5007102f61ea81e524a2001c1f080bc81f70014273810a80cb019437e880901f505562af81550bee44c43e9846525b1055623493de8233170c31c811911ee25ca0a2c1451e69054622b811a82130034084412f869e004208ac2c90caa26ca075cfcb20da141483340e581b2039203cc5cb1b3e44249654043854a0062008c0eb0022330c12d80b30086038a008c011057a02cc03c80e280230b0c2f68011046e0e9416180b30d4a04bc0ca811501c504be2ac90df0931042e031800681d702cc07140df804a02de28f8038804f147c0374011858602cc05b80eb00221f4c16182a70166009a008c0b300a20b0c08582a700221b04013401181660b0c15380110e3a1f54013c5f901f1004640280b30022435c0ba82bd05860e3c6fa802701be03e2013c0b3004d037e3e290d7217e037a085c0b3001a016c05980d3801a041a067c10b03bd02ce06784e506a2003406981bf06d209ec8c0886102aa06ac05940d386a200340088068819f0d44006801109a601a607b8f88802305440068157025e0704067835102ba060c0ac8005002201a446380c31166034c080415982a2003409781c1019e05740c18159011f0e0c047415982a2003409781c1019e4a5c464815708960d24328815d03060d4434a88050d8217e41539005042e4b22097c00d02a20564274812f011d057627484dd073104be0a8800d02b213a435283511b56137494b812f0732060a097c00d1166232409788fc82b305440714157801a054427284e7019d03f607e8e1281a7018c189810b01ce034c4fe408f811e0f320a8c0cb037e0da40c081930196010c33491110e3606fc1b48181032221841a8813b01e905367a183471e49052e3eb8802828f003458e4145826640fa0a1c4f10d3a050627883c50a01011e2138046827f10a402341398856011a09bc41d008d04d620f80468267108402341258846011a02ec05d008d048e1fd8046806b143401a411b8a1e00d208cc4b50069045e33d8034822b010c1444011801a0042034c36b00d1042e2bc817281770f4405d40fba5ca03ea084c05b020f147c035410385020de430b811280f70df43b1807b0729029e032851f014d039e1ee8046809f196c02740bd83da01ba034c5c106ce011405e8035008601a417982c10d460a3407383eb03720ebc0c9819b21d63f22034c11700890146028851f00d103ee9fb80ea800f001c0bc40f9800e113a07ac007036103ae00380f481cf001c07340e9800e06ba071c0071a6d033e00389ae817f001c56340b7800e364a056c007260d029e0038c82812b001c673406f800e2aaa035c007167501a60038d1c80cb001c6394061800e223202dc007169501460038d52807b001c55d4039800e3082013c00714f500960038c308033142c01a401582be00d2007c03d0229001e003836d001d001e00a8007010a00e43248019290a001caa04019804a003c01c800701c200641b78c2927da19cc3f587f505a61bfc13e4019804a003400c8672804b011400780070086533a00ac00f06da01140128027002a0cf433987eb21ae139c023800f06de010c3a88039000e0fac81883db18d6048c60c4027802a00e4013800721b22132013c00f004a0dbc02281bd004e058c08f8039000e433c3f587e90fea435c3a286ff27c2459c16982e716ea01a45fe404d81460a640284025802a001c8c14015801e0db40038897004e31ec01285f327da)) (q (ReplayFast.packedGroup 6 0xdf401b80530002002c04590170e921c4c0fb87650e0e47341c940378b8e173c2eb803b00720df416485e10bc6194401f90ab1382164c10d8597007a1d8c3b290d70e3e1c5c1758e93015e00dc0fb870f0816451c2188451264201741dd804680770b242eb85e10b9e178c2e3803b0085002675580091d5d00ee020837d016e058447088350075010e05b837d12fe22bc01dc03f1c3d00e66af804102c22afa011c11906fa4a1416485d70b9e171c01183930ec6435c175803b007203640b08aac807702dc4b780d91a51008e08c86510bc6173c2f0837d250a00ec02a821b0aba0b242eb8009072a3aac3b190d70ea21c7c17580af004602dc61b896f26363b0c0b540238bc20464328837d250a178c2e7803b00aa00fc4e080091d560b241ca876321ae0bac2ae871f00e2171c01181610a362a7201fc7130eca00f61ca8009072500ee2ae82c906fa194408a830f0e961c4c37087650b3a0e4c02b8008807302dc4b6403585922004401880921ae1c4c37f82eb231e2702007c0e3001d00ce021800e805b04c400740278476003a012c133001d0086121800e8027090400740058c6e009c0094003801e00940a481e30216029c1f5800f0292078c08580a7030201ac2a8803902be003407b80650b22008403e823b048609040c685ab0bda09b4001800500573fe47b18fed038e406a010c00f02920624750802100f9009e05d808c804b003c0a4812d0ada00349fb8025014e102c106818702f619fc346802729c219d2013c0a5013e4932012c04104f215b4096804500d6154401c923c8047120426280af0f6607c40f484f71da214dc1dd843b0f51007e10e82990f7d00762ae801d03d207c4051801f03da0b2432a802300aa015c80b874b0dc21672011c0a3003a0b241f984070dca1ad42a38801100606a486b87130959007e1648655090214bc8a988011006435c38f8713217e27040908153063900762ae837d0592195494990b9072e384c7068eab03d207b40f8880100aa087405190d7217e1ba40a9870b0e66103c0d482b7090e3ada008c07125261d24861878d00a60132007c00f01920112007c011014e003c0cc8197003a409c821852d01610076008840b001e065c0b99026802302dc00880910082003c006816d025e476408e803d057e371a008c01f081601ac24a800f003e1354205801d0021007e05b801e804311343ed80270069007e00f81450089007e007811d004600840c5819726d60074078812d045e17bc20c8ff51c1205748148f2d1f0240847e6847f054600b4093802a803b031400780eb23b1006e5dc80d915ed003e0078044802f1484056400f803601ac0538417029a0034007801d002e01ac0538543003e009401980c301363cc4810802d031a3f4478d80db00dd00ce006814d001e03dc9cb818d0ed1009600f801d002e003c035814d014e00347d58fa729aa026a00fc14d001a003c00e8183002e01ac05380331fea009400f8fae804b003c0a680a70a8600947d540339d4200348388235047201dc14388b2804b3a8402c90211eba00cc0c680c71fa204840b788c10126025a00fc8c90136048c2cb812123fe046200ec00d029a003c0344017801a003c0a680f71f12023c0c1400f81a6003c0a68017003a007c7c480510aaa058c2a181591e5a3e9c3c98fcc803f053400680a72885007600b800f00a21554204400f803601ac0538017010e05340a2800d0366007c07880250c5a003c01d801d1d624a1c0248720807715242c3914d0d1a4d3a00ec0a7029a033c818400f814e01ac00f805f0a9a05340b48167003a003c067401f814e105a007c0a70bce003ca29401d80d605347738fa9205640bc263820312d2398c4b74017814e0534a578016803701ac0a680a70285005e0a680a700d60514069803f047e01b40a0801b003e10540598017207e04dc0c2805b2055005e0a680a700da007c03581450282105401d801d284a08fc11c80d31d4200342aa801700fe09940aa8e0902ba3fa47ad9479200609d4471403f81a605340538ea100d600340c7854d0aaa51ac00b806d007e0dbc00e801f082204440ab826b00ed0446035814d1f4e4054a3c9025022240820c7c14d014e2dc40c74137a03e04dc810418f829a029c0c8803f031d0646069814d02b2409a0c7c14d014e3a840c78dcb0036007c0c8834503b64b220c8d03f01a605340538ea1001a064480f8f5b1f0240542359361148906460a8851f01d9063e0a28559032a05fa028c06b029a029c0a2814100a1031e81594af1e6103160358044813f031c062809e82bf04b492c405b82a2018c0af400580b600120a3c05b028d061e02d83b2830b016c105418180b6069a009c05b0025000e1e9800281230244001417d8782000a0bdc221000505e602d9132810f016c04340c98192000a0bbc05b058902c602d80b082e7016c1c2416da1a2000a076c05b01d905a6a2f800282cf45540014161a7aa000a0afc05b27c1057602d8bfe82b3016c481415780b64cca0aac05b27fd054602d87de829b13a400141458d3a000a099c677000504be32f8002825b1974001412580b6327208dc05b1701046602d8bc881c3016c070411380b62c42087c05b18d5043602d8c9e8217016c0e1410980b624a2083c05b126503ee02d8b2081f3016c65440f580b62baa078c5010005) (q (ReplayFast.packedGroup 6 0x98495c81f2803707d44b0400380060114000939d0c66059c0ea401580020052001c0130006000400680c3012a0054022806b010a150c0b1801b128e24244a4880b0592195424f807b0e3e157c4a9401b8a86058c28f890b101e2564164837d0caa004403d81f121ae1f1485f896109c2404c1a08079285e111c0558f18802b038428f8108802700046a0400786fa42fc0eb873921ae41ec3a2876322a642e41c983950016120414c80a3091600a48d685e480070754000c00d012a001c00080d901c2004c0018bbd002a55240628d28802b000400380d901c200d48a990cb09020b2445087470e26435c3a8876505d20e541c981a305320fcc99e8c2e8007004c003800101b2038406680d701d601140358003033e048409381a3002a0b2401a926722a619544e090cb0e9211b42ea84810e261e043b283930bea04fc09c8d2700ae130c1db80f30c3d005603580e12a4a2ec43298b6d1776367c2e581031002079c52e40038002001c06c80e1002601140358145072a1d643b287670ec21c4c360907b002a000c01085270ab2120c00d907501b2038469380232a9203a200dc0e11b3e499c00d402381b2038469380232a922972011d3f71a89008634b90cb0037194c5d8401581b2038400d95490405004e003800101b20542003c0070026025494580f48027001c18080de800f011405380070026041418080fd0a6200cc0698fb4802701140358015000e0c0400080cb169e2cf406a89a10046004c28980328027047c09d80210026009c75080d30055008e08c8301023e0b8c524836f04f6234409d4015800e0114035800300460be4001819f002a4acc0a340158316067c00a875902310056082801480472d8c5a7800b024604140a58df4800f001c04a8af0800f02548e44001800202540068023008a01ac006809500022d1c06f9291000e2d2459e8d9f10061c4c92e8b02800f0114035800d012a00040038b4701be003404a92910a3e2cb428981170a3e127c08288070a6a472c59c81131076059c6cf91b31666200c15982ab00f21e0c3eb400780020f9c0758177001a0254000800701c200ec5a34007800e003400091c70002003404a8007023e00b41f78f7f0a260114019806b00723dc2016c06300023e3c80e80c5001a02540168fb7007300e415781d88073003404a80f5020a0462003c00d000d008e8e48af0800f0004003809500462d1c01c803b95e24ae452340398a3e2bbc95c8a4480470004070851f022500562c88123082e3ee2003c04500d6000408f800d16922d3c07d8b0d093e0de404a8afb01a6041428992ab0a420b3c02780330a4e26b42ad8f6d002a5382000c095000e0004070851f0235001e0228095007600e40038001007a008c28f8a5a807b147c5b5403b8076001c000803d093e147c289811702ce02545d58ba7014e018c25f87b91cf500f600380c50002025404c403b80020254a914039800e000404a9508800f03140008095000d008e4d18b8a800f2ef45d8865302a22db40ba873920f6367c5dd40018002038400387392535001e32a800101c20b243a2879f008a01ac08c8007020a387c044849f26d2132c1c381d1099a1bdc29a8595025204ac04e80fe8003000485f87390e8a011403595490045009685f87410d86041409481a305921ce43a28e1f06f6022432d879f0dea074430f91e5099a11f42ca80fe804701142a190bf21ae1d8c39c907b1a5222440eb86552172454c1be90b321e2007429984f70546074407f4001a17e1d0437887390e8a0b242898519000212fc30a849f202e007685f90d70ec61ce483d81d72172454c1be848105460e4c03383948003011403590bf0e7241ec37a82c9096e0094053801d03ae19548a982170c3e171c000855b0b52080a00ec7410d861ce43cf81050cb6133409a812a8033149c32a875128de4e3c0a784fb0b66006424e835a801700042eb809513850006000800d0535002625c84b707e20baa000c0010072007402a800b0002157416485e10b9e178c328837d007e2704004803d0ec61c7c26280c50045007600082c90bc600ec1be90ab03ae04543a3871321ae1d94749839302e2007201dc00100730b2432880eb01c200dc031883680174a14000c5d70002002c0924037818a0462005c0010b9e175c00540018bae173c2c88037016e00e41648739216e1d1400090aa807301044bf929b02c9000632885e30bc2000402a8593043600e44e0837d0eca200c1ca839321720ab41648547007642fc39c86a9098a13dc231403b824205c4246403986fa0b243a386c50e26435c38f88090eca3a4c85f80af21720e541c981eb055a116c23086b9094e12ac2a38536806f000416485d7007242ac01b8c4680730df416485e10bc619442c9803b0ea61d4485b87130ec627041ca86e9007100ee32885e30bc2000402a8593007602dc02383cd271e010c1388eae808f19442f185e1000201542c9803b06fa175c01a90b9188e010e293837d0592474c99e814f0ec61c7c98d849d003100ee16482e900e21d24949878d0e720ab48cc86a9016a131422281a508c6140c25091d3185100e61be82c90ea61bf43a890b70df620243b190bf015e42e41ca8075072500de3a3871321ae1d443b284a48003175c2e785c70002002c08681610141002e02080f880030b242e785e30ca2) (ReplayFast.packedGroup 5 0x75800d002601140018001029a01ac28f8009002a4fac4a78ced093e009404a8ba6800300040018017017a002400080170006058c00a8045012a02dc03185f30a8601ac00281ed000e03641e68011027a2442003c0070106485424f8bc6800b025405b80630be605f406c800f000e1d041c580be8007000c00b8001002a00240058045025a000404a80b702c6150c035815101a6006c00c80050171006652e88dd105a29c455b8aad059250ec01a946d003201ea00dc095016e07b400d93031776486c3a4401b812a02dc5b683cd0b9a308a005c009012a02dc00a895d176e3514a1d85c702c22acc022806b1a4607e461440038006002c00d80b712bd006e00580031a86002400a8095177250ec2e3816502c22ad40f68749008a041403582028017025405b80150012000c00d88a912ee002c5ee401b80065464031801500363bf4749401b802a000c0f6801b0a3e2a9200dc3eb00120df4031801701a63b7c0b480008017036403985130015005e05b80170002533c0048015012a006c0ea85f3002a036428f8007136d006e4fe9331230e549407382c9287632942e381ed02c20f92005c15b00390026075804500120fac070806300d6002a007d19b07d9002e08c809501a602dc07085130a3e00cc084811b01da0202004c0e10a3e043a001c00b01d615740018001016e005400483a1004205f2004c00b01d6000c00a8009001603ac00a800300c6040400080b702f9002606c82c90011002e0018013012a02dc00a800f0816002c00d801f0041006e00d8118803f036432c82c9093e04149b486f70e8e1e8409581291c3e0224266809d07fa11248d786d5005e00c407782ec80171964164895d020e20540bc8969001648948a987bf003e127c40088031012086c95090d70e321bfc2b38595217e0e5426480dd01a2028c29a8460801f003c00a80030592004c04a80b7020e05e400590c3244a454c3df81e5054e2004404821721ae1bfc12490bf072a3a8406588c7033e05fc0a780c10799003e0018015001e008600d80e0801f0054001800f003600da007c6590592127c082812326d2012a001c0950026540c00080950b2200540018651001603ac0228ff7001e297409182fc8007025405b8015000607b401083e102361944005913b16d5000e0008003012a011428f93ad14b5000e0008095016e005403180210a3e144ca91800314b5008607280a880134a6c70e8063001212fa00dc00b28750056000804101d601841f5809501be034c824401380820002001c11702d1000605b80950002005400980030036)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34536 : (runProg 6 (evenMask 217) (s34536,get4 s34536 0) p34536).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z313 := (m.upC 6 0 [2, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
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
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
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
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z516 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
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
  have Z930 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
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
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2732 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [11, 37] [2] 0 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4009 := (m.poolC true [11, 41] [2] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4065 := (m.poolC true [13, 28] [2] 0 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4081 := (m.poolC true [13, 41] [2] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4217 := (m.poolC true [21, 42] [2] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4265 := (m.poolC true [25, 35] [2] 0 0 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4373 := (m.poolC true [28, 35] [2] 0 0 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4381 := (m.poolC true [28, 41] [2] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4389 := (m.poolC true [28, 44] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4409 := (m.poolC true [28, 55] [2] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4513 := (m.poolC true [37, 41] [2] 0 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4521 := (m.poolC true [37, 44] [2] 0 0 (by decide))
  have Z4525 := (m.poolC true [37, 47] [2] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4541 := (m.poolC true [37, 55] [2] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4569 := (m.poolC true [41, 50] [2] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4577 := (m.poolC true [41, 55] [2] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4673 := (m.poolC true [49, 50] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4697 := (m.poolC true [50, 55] [2] 0 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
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
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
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
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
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
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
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
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h63 h64 h79 h84 h93 h102 h106 h108 h116 h117 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u72 := (R u79 (R u71 Z320 71) 79)
  have u69 := (R u79 (R u71 Z324 71) 79)
  have u67 := (R u79 (R u71 Z327 71) 79)
  have u87 := (R u79 (R u71 Z330 71) 79)
  have u103 := (R u79 (R u71 Z331 71) 79)
  have u15 := (R u79 Z705 79)
  have u20 := (R u84 Z970 84)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have good : Claims4 f s34536 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3882,(R (R Z7641 u52 52) u116 116),(R u1 Z3 1)⟩,⟨Z897,(R Z5004 u102 102),Z897,Z897⟩,⟨Z1788,(R (R Z5517 u93 93) u117 117),Z1788,Z1788⟩,⟨Z2914,Z6150,Z2914,Z2914⟩⟩,⟨⟨(R (R Z294 u69 69) u72 72),(R Z4529 u102 102),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1114,(R Z5237 u106 106),Z1114,Z1114⟩,⟨(R u7 Z1997 7),(R Z5614 u106 106),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u126 Z3199 126),(R (R Z6394 u52 52) u116 116),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨Z496,Z4797,Z496,Z496⟩,⟨Z1341,(R (R Z5329 u93 93) u102 102),Z1341,Z1341⟩,⟨(R u46 Z2304 46),(R Z5730 u102 102),(R u46 Z2304 46),(R u46 Z2304 46)⟩,⟨Z3445,Z6656,Z3445,Z3445⟩⟩,⟨⟨(R Z701 u110 110),(R Z4899 u117 117),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨Z1564,(R Z5432 u102 102),Z1564,Z1564⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5847 u117 117),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3660,(R Z7128 u28 28),Z3660,Z3660⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4079 u102 102),(R Z7734 u28 28),(R u65 Z31 65)⟩,⟨(R Z940 u20 20),Z5026,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1825,(R (R Z5540 u93 93) u102 102),Z1825,Z1825⟩,⟨(R u121 Z2949 121),Z6214,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4577 u106 106),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5261 u102 102),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u57 Z2089 57),Z5641,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3304 126),(R (R Z6444 u52 52) u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨Z547,(R (R Z4822 u93 93) u117 117),Z547,Z547⟩,⟨Z1378,Z5349,Z1378,Z1378⟩,⟨(R u62 (R u46 Z2367 46) 62),(R Z5753 u106 106),(R u62 (R u46 Z2367 46) 62),(R u62 (R u46 Z2367 46) 62)⟩,⟨Z3505,(R Z6754 u28 28),Z3505,Z3505⟩⟩,⟨⟨Z770,Z4943,Z770,Z770⟩,⟨Z1640,(R Z5455 u102 102),Z1640,Z1640⟩,⟨Z2657,Z5972,Z2657,Z2657⟩,⟨Z3718,(R (R Z7213 u52 52) u116 116),Z3718,Z3718⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4275 u106 106),(R Z7762 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z1010 84),Z5195,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R Z1867 u116 116),(R Z5566 u93 93),(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6276,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4741 u106 106),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1223,Z5280,Z1223,Z1223⟩,⟨Z2189,(R Z5663 u106 106),Z2189,Z2189⟩,⟨Z3335,Z6514,Z3335,Z3335⟩⟩,⟨⟨(R u108 Z587 108),Z4841,(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1430,(R Z5375 u106 106),Z1430,Z1430⟩,⟨(R (R Z2448 u103 103) u127 127),(R Z5772 u106 106),(R (R Z2448 u103 103) u127 127),(R (R Z2448 u103 103) u127 127)⟩,⟨Z3569,(R (R Z6876 u52 52) u116 116),Z3569,Z3569⟩⟩,⟨⟨Z803,Z4961,Z803,Z803⟩,⟨(R u65 Z1689 65),Z5473,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R u126 Z2813 126),Z6032,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z3789,(R Z7353 u28 28),Z3789,Z3789⟩⟩⟩,⟨⟨⟨Z163,(R (R Z4405 u93 93) u117 117),(R (R Z7825 u52 52) u116 116),Z163⟩,⟨Z1047,Z5214,Z1047,Z1047⟩,⟨(R u46 Z1926 46),Z5591,(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u121 Z3048 121),Z6330,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z462,Z4778,Z462,Z462⟩,⟨(R u121 Z1277 121),Z5305,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2276 108),(R (R Z5712 u102 102) u106 106),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3385,Z6576,Z3385,Z3385⟩⟩,⟨⟨(R (R Z650 u69 69) u93 93),(R (R Z4864 u106 106) u117 117),(R (R Z650 u69 69) u93 93),(R (R Z650 u69 69) u93 93)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5405,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u57 Z2515 57),(R Z5812 u117 117),(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3614,(R Z7000 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u65 Z856 65),(R Z4981 u106 106),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1729,Z5496,Z1729,Z1729⟩,⟨(R u63 Z2842 63),(R (R Z6094 u52 52) u116 116),(R u63 Z2842 63),(R u63 Z2842 63)⟩,⟨Z3839,(R Z7502 u28 28),Z3839,Z3839⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3886,(R (R (R Z7650 u28 28) u52 52) u116 116),(R u1 Z7 1)⟩,⟨(R u84 Z904 84),(R (R Z5008 u102 102) u117 117),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1793,(R (R Z5522 u93 93) u106 106),Z1793,Z1793⟩,⟨(R Z2926 u116 116),Z6168,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R (R Z298 u69 69) u102 102),(R Z4541 u102 102),(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1124,(R Z5243 u117 117),Z1124,Z1124⟩,⟨Z2042,(R Z5621 u117 117),Z2042,Z2042⟩,⟨(R u126 Z3204 126),Z6408,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R Z514 u15 15),(R Z4802 u102 102),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨Z1360,(R Z5334 u93 93),Z1360,Z1360⟩,⟨(R Z2342 u110 110),(R Z5735 u102 102),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3470,Z6672,Z3470,Z3470⟩⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z4925,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,⟨(R Z1574 u15 15),Z5436,(R Z1574 u15 15),(R Z1574 u15 15)⟩,⟨(R Z2608 u116 116),Z5855,(R Z2608 u116 116),(R Z2608 u116 116)⟩,⟨Z3670,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3670,Z3670⟩⟩⟩,⟨⟨⟨Z35,Z4205,(R Z7740 u28 28),Z35⟩,⟨(R u84 Z945 84),Z5034,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5545 u93 93) u106 106),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u121 Z2953 121),(R (R Z6228 u52 52) u116 116),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z387,Z4673,Z387,Z387⟩,⟨Z1184,(R Z5265 u102 102),Z1184,Z1184⟩,⟨(R u57 Z2099 57),(R Z5647 u117 117),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3317,Z6460,Z3317,Z3317⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4827 u102 102),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨Z1390,Z5357,Z1390,Z1390⟩,⟨Z2402,(R Z5758 u106 106),Z2402,Z2402⟩,⟨Z3521,Z6787,Z3521,Z3521⟩⟩,⟨⟨(R Z780 u15 15),Z4947,(R Z780 u15 15),(R Z780 u15 15)⟩,⟨Z1653,(R Z5459 u102 102),Z1653,Z1653⟩,⟨(R Z2661 u116 116),Z5984,(R Z2661 u116 116),(R Z2661 u116 116)⟩,⟨Z3752,(R Z7249 u28 28),Z3752,Z3752⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4331 u106 106),(R (R Z7774 u52 52) u116 116),(R u65 Z69 65)⟩,⟨(R (R u84 Z1019 84) u116 116),Z5199,(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1879,(R Z5574 u93 93),Z1879,Z1879⟩,⟨(R u63 (R u57 Z3019 57) 63),Z6294,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z436,Z4746,Z436,Z436⟩,⟨(R u57 Z1239 57),Z5285,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2210 u44 44),(R Z5667 u106 106),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3351,Z6532,Z3351,Z3351⟩⟩,⟨⟨(R u108 Z591 108),(R Z4850 u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R u84 Z1434 84),(R Z5379 u106 106),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2463,(R Z5777 u106 106),Z2463,Z2463⟩,⟨Z3575,(R Z6907 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R u1 Z817 1),(R Z4966 u93 93),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u65 Z1698 65),Z5478,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,Z6044,Z2826,Z2826⟩,⟨Z3806,(R (R Z7375 u52 52) u116 116),Z3806,Z3806⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4431 u106 106),(R (R Z7840 u52 52) u116 116),(R u84 Z183 84)⟩,⟨(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),Z5220,(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1073 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R u46 Z1935 46),(R Z5601 u102 102),(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R Z3069 u127 127),(R (R Z6344 u52 52) u116 116),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z472,Z4784,Z472,Z472⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5313 u93 93),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u108 Z2287 108),(R Z5717 u102 102),(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3412,(R (R Z6594 u52 52) u116 116),Z3412,Z3412⟩⟩,⟨⟨(R u46 Z656 46),Z4870,(R u46 Z656 46),(R u46 Z656 46)⟩,⟨(R u126 Z1542 126),(R Z5419 u93 93),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u57 Z2524 57),(R Z5824 u117 117),(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3619,(R (R Z7034 u52 52) u116 116),Z3619,Z3619⟩⟩,⟨⟨Z873,(R Z4987 u117 117),Z873,Z873⟩,⟨Z1754,Z5501,Z1754,Z1754⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6108,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩,⟨Z3858,(R Z7522 u28 28),Z3858,Z3858⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4011 u106 106),Z7659,(R u1 Z14 1)⟩,⟨Z909,(R Z5013 u106 106),Z909,Z909⟩,⟨(R (R Z1813 u67 67) u103 103),(R (R (R Z5532 u93 93) u102 102) u106 106),(R (R Z1813 u67 67) u103 103),(R (R Z1813 u67 67) u103 103)⟩,⟨(R Z2930 u116 116),Z6182,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨(R u7 Z313 7),(R Z4553 u106 106),(R u7 Z313 7),(R u7 Z313 7)⟩,⟨Z1128,(R Z5248 u106 106),Z1128,Z1128⟩,⟨Z2055,(R Z5628 u117 117),Z2055,Z2055⟩,⟨(R u63 Z3231 63),Z6418,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨(R Z519 u15 15),(R Z4809 u117 117),(R Z519 u15 15),(R Z519 u15 15)⟩,⟨(R Z1364 u28 28),(R Z5341 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u62 (R u46 Z2351 46) 62),(R Z5740 u102 102),(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3489,(R (R Z6702 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨(R u79 (R u71 Z742 71) 79),Z4934,(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,⟨Z1614,Z5440,Z1614,Z1614⟩,⟨Z2613,(R Z5863 u117 117),Z2613,Z2613⟩,⟨Z3696,(R (R Z7156 u52 52) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4217,(R (R (R Z7746 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u84 Z997 84),(R Z5043 u117 117),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1848,(R (R Z5549 u93 93) u106 106),Z1848,Z1848⟩,⟨(R u121 Z2957 121),Z6244,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4711 u117 117),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1198,(R Z5270 u106 106),Z1198,Z1198⟩,⟨(R u121 Z2123 121),(R Z5654 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3321,Z6484,Z3321,Z3321⟩⟩,⟨⟨Z575,Z4831,Z575,Z575⟩,⟨Z1421,(R Z5366 u102 102),Z1421,Z1421⟩,⟨(R u63 Z2413 63),(R Z5763 u106 106),(R u63 Z2413 63),(R u63 Z2413 63)⟩,⟨Z3546,(R Z6841 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u79 Z787 79),(R Z4952 u93 93),(R u79 Z787 79),(R u79 Z787 79)⟩,⟨Z1657,(R Z5464 u106 106),Z1657,Z1657⟩,⟨Z2665,Z5998,Z2665,Z2665⟩,⟨Z3775,(R Z7256 u28 28),Z3775,Z3775⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4369 u93 93),(R (R Z7796 u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1023,Z5205,Z1023,Z1023⟩,⟨Z1895,(R Z5579 u93 93),Z1895,Z1895⟩,⟨(R u63 (R u57 Z3029 57) 63),Z6304,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z450,Z4768,Z450,Z450⟩,⟨(R u57 Z1250 57),Z5292,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2220 108),Z5696,(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3359,(R Z6544 u28 28),Z3359,Z3359⟩⟩,⟨⟨Z609,(R Z4854 u102 102),Z609,Z609⟩,⟨(R u84 Z1438 84),Z5388,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u108 Z2487 108),(R (R Z5783 u106 106) u117 117),(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3591,(R (R Z6957 u52 52) u116 116),Z3591,Z3591⟩⟩,⟨⟨(R u1 Z825 1),(R Z4971 u93 93),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1704 65),Z5483,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2831,Z6056,Z2831,Z2831⟩,⟨Z3826,(R Z7446 u28 28),Z3826,Z3826⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4471 u102 102),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1077,(R (R Z5225 u93 93) u106 106),Z1077,Z1077⟩,⟨(R u7 Z1984 7),(R Z5605 u102 102),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6360,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z483,(R Z4788 u102 102),Z483,Z483⟩,⟨Z1317,(R Z5317 u106 106),Z1317,Z1317⟩,⟨(R u108 (R Z2292 u106 106) 108),(R (R Z5721 u102 102) u117 117),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3425,(R (R Z6622 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u46 Z665 46),Z4878,(R u46 Z665 46),(R u46 Z665 46)⟩,⟨(R Z1547 u93 93),(R Z5423 u93 93),(R Z1547 u93 93),(R Z1547 u93 93)⟩,⟨(R u121 Z2542 121),Z5829,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3642,(R (R Z7051 u52 52) u116 116),Z3642,Z3642⟩⟩,⟨⟨Z884,(R Z4992 u106 106),Z884,Z884⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5509 u93 93),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),Z6118,(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2877 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3862,(R (R Z7564 u52 52) u116 116),Z3862,Z3862⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4043,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u1 Z18 1)⟩,⟨Z930,(R (R Z5017 u106 106) u117 117),Z930,Z930⟩,⟨(R (R Z1817 u67 67) u103 103),(R (R Z5536 u93 93) u102 102),(R (R Z1817 u67 67) u103 103),(R (R Z1817 u67 67) u103 103)⟩,⟨(R u57 Z2945 57),(R Z6196 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4567 u106 106),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),Z5256,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R (R (R Z2079 u72 72) u102 102) u103 103),Z5635,(R (R (R Z2079 u72 72) u102 102) u103 103),(R (R (R Z2079 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z6432,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z531 79),(R (R Z4815 u93 93) u102 102),(R u79 Z531 79),(R u79 Z531 79)⟩,⟨Z1372,Z5345,Z1372,Z1372⟩,⟨(R u62 (R u46 Z2360 46) 62),(R Z5745 u102 102),(R u62 (R u46 Z2360 46) 62),(R u62 (R u46 Z2360 46) 62)⟩,⟨Z3498,(R (R Z6712 u52 52) u116 116),Z3498,Z3498⟩⟩,⟨⟨(R u79 (R u71 Z749 71) 79),Z4939,(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5446,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2634 u52 52),Z5956,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3712,(R (R Z7170 u52 52) u116 116),Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4265,(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z45 1)⟩,⟨(R u84 Z1002 84),(R Z5052 u117 117),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u108 Z1855 108),(R Z5559 u93 93),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2961 121),Z6260,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4737 u93 93),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1206,(R Z5274 u106 106),Z1206,Z1206⟩,⟨(R u46 Z2143 46),(R Z5658 u102 102),(R u46 Z2143 46),(R u46 Z2143 46)⟩,⟨Z3325,(R Z6496 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u108 Z582 108),Z4835,(R u108 Z582 108),(R u108 Z582 108)⟩,⟨Z1426,(R Z5370 u102 102),Z1426,Z1426⟩,⟨Z2428,(R Z5768 u106 106),Z2428,Z2428⟩,⟨Z3563,(R (R Z6854 u52 52) u116 116),Z3563,Z3563⟩⟩,⟨⟨(R u79 Z794 79),(R Z4956 u106 106),(R u79 Z794 79),(R u79 Z794 79)⟩,⟨(R u1 Z1666 1),(R Z5468 u106 106),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6020,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3782,(R (R Z7276 u52 52) u116 116),Z3782,Z3782⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4379 u93 93) u102 102),Z7811,Z141⟩,⟨Z1038,Z5210,Z1038,Z1038⟩,⟨(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R Z5587 u102 102),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1921 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3033 57),Z6318,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z456,Z4772,Z456,Z456⟩,⟨(R u121 Z1265 121),Z5300,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2241,(R (R Z5708 u102 102) u106 106),Z2241,Z2241⟩,⟨Z3376,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R Z625 u15 15),(R Z4859 u106 106),(R Z625 u15 15),(R Z625 u15 15)⟩,⟨Z1461,Z5394,Z1461,Z1461⟩,⟨(R Z2504 u110 110),(R Z5792 u117 117),(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3609,(R (R Z6990 u52 52) u116 116),Z3609,Z3609⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4975 u93 93) u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1720,(R Z5490 u117 117),Z1720,Z1720⟩,⟨Z2837,Z6066,Z2837,Z2837⟩,⟨Z3830,(R (R Z7472 u52 52) u116 116),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z268,(R (R Z4515 u102 102) u106 106),Z268,Z268⟩,⟨Z1103,(R Z5232 u93 93),Z1103,Z1103⟩,⟨(R u7 Z1992 7),(R Z5610 u106 106),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z3119 u116 116),Z6372,(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨(R Z490 u106 106),Z4793,(R Z490 u106 106),(R Z490 u106 106)⟩,⟨Z1337,(R Z5323 u117 117),Z1337,Z1337⟩,⟨(R u46 Z2297 46),(R Z5726 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3434,Z6644,Z3434,Z3434⟩⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨(R u63 Z1557 63),(R (R Z5427 u93 93) u117 117),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨Z2560,(R Z5839 u117 117),Z2560,Z2560⟩,⟨Z3649,Z7084,Z3649,Z3649⟩⟩,⟨⟨(R u84 Z891 84),Z4997,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1771,(R Z5513 u93 93),Z1771,Z1771⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6130 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z3868,(R (R Z7603 u52 52) u116 116),Z3868,Z3868⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3883,(R Z7643 u28 28),(R u1 Z4 1)⟩,⟨(R u84 Z901 84),(R Z5005 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1789,(R Z5518 u93 93),Z1789,Z1789⟩,⟨Z2920,Z6160,Z2920,Z2920⟩⟩,⟨⟨(R (R (R Z295 u69 69) u72 72) u102 102),(R Z4531 u102 102),(R (R (R Z295 u69 69) u72 72) u102 102),(R (R (R Z295 u69 69) u72 72) u102 102)⟩,⟨Z1118,Z5238,Z1118,Z1118⟩,⟨Z2030,(R Z5615 u106 106),Z2030,Z2030⟩,⟨(R u126 Z3200 126),(R (R Z6396 u52 52) u116 116),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z497,(R Z4799 u93 93),Z497,Z497⟩,⟨Z1353,(R (R Z5330 u93 93) u106 106),Z1353,Z1353⟩,⟨Z2308,(R Z5732 u102 102),Z2308,Z2308⟩,⟨Z3446,Z6664,Z3446,Z3446⟩⟩,⟨⟨(R Z702 u110 110),Z4901,(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u63 Z1566 63),(R Z5433 u106 106),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨Z2592,Z5850,Z2592,Z2592⟩,⟨Z3663,(R Z7129 u28 28),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4081 u106 106),(R Z7735 u28 28),(R u65 Z32 65)⟩,⟨(R Z941 u20 20),Z5029,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1831,(R (R Z5542 u93 93) u106 106),Z1831,Z1831⟩,⟨(R u121 Z2950 121),Z6216,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4579 u106 106),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R Z5262 u102 102),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u57 Z2093 57),(R Z5643 u117 117),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u126 Z3305 126),Z6448,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z548,(R Z4823 u93 93),Z548,Z548⟩,⟨Z1384,(R Z5352 u102 102),Z1384,Z1384⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5755 u106 106),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3506,(R (R Z6762 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z775,Z4944,Z775,Z775⟩,⟨Z1641,(R Z5456 u102 102),Z1641,Z1641⟩,⟨Z2658,Z5974,Z2658,Z2658⟩,⟨Z3719,(R Z7228 u28 28),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4317,(R (R (R Z7766 u28 28) u52 52) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z1013 84),Z5196,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1871,(R Z5569 u93 93),Z1871,Z1871⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6284,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4742,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1226 84),(R Z5281 u117 117),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2200,(R Z5664 u106 106),Z2200,Z2200⟩,⟨Z3337,Z6524,Z3337,Z3337⟩⟩,⟨⟨(R u108 Z588 108),Z4843,(R u108 Z588 108),(R u108 Z588 108)⟩,⟨(R u84 Z1431 84),(R Z5376 u106 106),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2454,(R Z5774 u106 106),Z2454,Z2454⟩,⟨Z3570,(R (R Z6881 u52 52) u116 116),Z3570,Z3570⟩⟩,⟨⟨(R Z810 u72 72),(R Z4962 u117 117),(R Z810 u72 72),(R Z810 u72 72)⟩,⟨(R u65 Z1692 65),Z5475,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u126 Z2816 126),Z6034,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z3801,(R Z7359 u28 28),Z3801,Z3801⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z4407 u93 93) u117 117),Z7831,(R Z164 u20 20)⟩,⟨Z1049,Z5217,Z1049,Z1049⟩,⟨Z1928,(R (R Z5598 u102 102) u106 106),Z1928,Z1928⟩,⟨(R u121 Z3058 121),Z6332,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z465,Z4779,Z465,Z465⟩,⟨(R Z1282 u93 93),(R Z5307 u117 117),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 Z2277 108),(R (R (R Z5713 u102 102) u106 106) u117 117),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3386,Z6580,Z3386,Z3386⟩⟩,⟨⟨Z652,(R Z4865 u106 106),Z652,Z652⟩,⟨(R (R Z1472 u30 30) u61 61),Z5409,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u57 Z2516 57),Z5814,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3615,(R (R Z7007 u52 52) u116 116),Z3615,Z3615⟩⟩,⟨⟨Z859,Z4983,Z859,Z859⟩,⟨Z1732,Z5497,Z1732,Z1732⟩,⟨(R u63 Z2843 63),Z6100,(R u63 Z2843 63),(R u63 Z2843 63)⟩,⟨Z3840,(R (R Z7510 u52 52) u116 116),Z3840,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R Z4005 u102 102),(R Z7651 u28 28),(R u1 Z10 1)⟩,⟨(R u84 Z905 84),(R Z5009 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1794,(R Z5524 u93 93),Z1794,Z1794⟩,⟨(R Z2927 u116 116),Z6172,(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R u7 Z303 7),(R Z4543 u102 102),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1125,Z5244,Z1125,Z1125⟩,⟨Z2047,Z5622,Z2047,Z2047⟩,⟨(R u126 Z3206 126),(R Z6412 u28 28),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R Z515 u15 15),(R Z4803 u106 106),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨Z1361,(R (R Z5336 u93 93) u117 117),Z1361,Z1361⟩,⟨(R Z2344 u110 110),(R Z5736 u102 102),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3471,Z6680,Z3471,Z3471⟩⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R Z4926 u102 102),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,⟨(R u79 Z1585 79),Z5437,(R u79 Z1585 79),(R u79 Z1585 79)⟩,⟨(R Z2610 u116 116),(R Z5857 u117 117),(R Z2610 u116 116),(R Z2610 u116 116)⟩,⟨Z3672,Z7139,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4211 u102 102),(R Z7741 u28 28),(R u1 Z36 1)⟩,⟨(R u84 Z947 84),Z5036,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5546 u93 93) u106 106),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u121 Z2954 121),Z6232,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4683,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5266 u102 102),Z1191,Z1191⟩,⟨(R u57 Z2100 57),(R Z5648 u117 117),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3318,Z6468,Z3318,Z3318⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4828 u106 106),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1391,(R (R Z5363 u102 102) u106 106),Z1391,Z1391⟩,⟨(R u63 Z2404 63),(R Z5759 u106 106),(R u63 Z2404 63),(R u63 Z2404 63)⟩,⟨Z3522,(R (R Z6791 u52 52) u116 116),Z3522,Z3522⟩⟩,⟨⟨(R Z782 u15 15),(R Z4948 u117 117),(R Z782 u15 15),(R Z782 u15 15)⟩,⟨Z1654,(R (R Z5460 u102 102) u117 117),Z1654,Z1654⟩,⟨(R Z2662 u116 116),Z5988,(R Z2662 u116 116),(R Z2662 u116 116)⟩,⟨Z3754,(R Z7250 u28 28),Z3754,Z3754⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4345,(R (R Z7780 u52 52) u116 116),(R u65 Z70 65)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5200,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1885,(R Z5575 u93 93),Z1885,Z1885⟩,⟨(R u57 Z3020 57),Z6296,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R Z4747 u117 117),Z440,Z440⟩,⟨(R u57 Z1242 57),Z5286,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2212 u44 44),(R (R Z5668 u106 106) u117 117),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3352,(R Z6534 u28 28),Z3352,Z3352⟩⟩,⟨⟨(R u108 Z592 108),(R Z4851 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R u84 Z1435 84),(R Z5380 u106 106),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u46 Z2469 46),(R (R Z5779 u106 106) u117 117),(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3577,(R (R Z6915 u52 52) u116 116),Z3577,Z3577⟩⟩,⟨⟨(R u1 Z819 1),(R Z4967 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u65 Z1700 65),Z5479,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u63 Z2827 63),Z6048,(R u63 Z2827 63),(R u63 Z2827 63)⟩,⟨Z3823,(R (R Z7390 u52 52) u116 116),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4453 u117 117),(R (R Z7842 u52 52) u116 116),(R u84 Z187 84)⟩,⟨(R (R (R Z1074 u69 69) u93 93) u117 117),(R Z5222 u93 93),(R (R (R Z1074 u69 69) u93 93) u117 117),(R (R (R Z1074 u69 69) u93 93) u117 117)⟩,⟨Z1937,(R Z5602 u102 102),Z1937,Z1937⟩,⟨Z3071,Z6348,Z3071,Z3071⟩⟩,⟨⟨Z477,(R Z4785 u93 93),Z477,Z477⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5314,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5718 u102 102),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3413,(R (R Z6596 u52 52) u116 116),Z3413,Z3413⟩⟩,⟨⟨Z657,Z4871,Z657,Z657⟩,⟨(R u126 Z1544 126),(R (R Z5420 u93 93) u102 102),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u57 Z2525 57),Z5825,(R u57 Z2525 57),(R u57 Z2525 57)⟩,⟨Z3620,(R Z7043 u28 28),Z3620,Z3620⟩⟩,⟨⟨Z881,Z4988,Z881,Z881⟩,⟨(R (R Z1759 u102 102) u106 106),(R Z5503 u117 117),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R (R Z2874 u87 87) u103 103) u117 117),Z6110,(R (R (R Z2874 u87 87) u103 103) u117 117),(R (R (R Z2874 u87 87) u103 103) u117 117)⟩,⟨Z3859,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3859,Z3859⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4015,(R (R Z7665 u52 52) u116 116),(R u1 Z15 1)⟩,⟨Z910,(R Z5014 u106 106),Z910,Z910⟩,⟨(R (R Z1814 u67 67) u103 103),(R (R Z5533 u93 93) u102 102),(R (R Z1814 u67 67) u103 103),(R (R Z1814 u67 67) u103 103)⟩,⟨(R u57 Z2939 57),Z6184,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R Z4555 u106 106),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨(R u7 Z1132 7),Z5250,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2073,Z5629,Z2073,Z2073⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z6424,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z525 79),Z4810,(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R Z1365 u28 28),(R Z5342 u106 106),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u62 (R u46 Z2354 46) 62),(R Z5741 u102 102),(R u62 (R u46 Z2354 46) 62),(R u62 (R u46 Z2354 46) 62)⟩,⟨Z3491,(R (R Z6704 u52 52) u116 116),Z3491,Z3491⟩⟩,⟨⟨(R u79 (R u71 Z745 71) 79),Z4935,(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5441,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2626,(R Z5864 u117 117),Z2626,Z2626⟩,⟨Z3703,Z7160,Z3703,Z3703⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4221,(R Z7747 u28 28),(R u1 Z40 1)⟩,⟨(R u84 Z998 84),Z5048,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u108 Z1849 108),(R Z5551 u93 93),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2958 121),Z6248,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z401 1),Z4734,(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1202,(R Z5271 u106 106),Z1202,Z1202⟩,⟨(R u121 Z2126 121),(R Z5655 u102 102),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3322,(R (R Z6486 u52 52) u116 116),Z3322,Z3322⟩⟩,⟨⟨(R u108 Z576 108),Z4832,(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R u84 Z1422 84),(R Z5367 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u63 Z2415 63),(R (R Z5764 u106 106) u117 117),(R u63 Z2415 63),(R u63 Z2415 63)⟩,⟨Z3547,(R Z6843 u28 28),Z3547,Z3547⟩⟩,⟨⟨(R u79 Z788 79),Z4953,(R u79 Z788 79),(R u79 Z788 79)⟩,⟨Z1658,(R Z5465 u106 106),Z1658,Z1658⟩,⟨Z2732,Z6004,Z2732,Z2732⟩,⟨Z3776,Z7257,Z3776,Z3776⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4371 u93 93),(R (R Z7801 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1025,Z5206,Z1025,Z1025⟩,⟨Z1897,(R (R Z5581 u93 93) u117 117),Z1897,Z1897⟩,⟨(R u63 (R u57 Z3030 57) 63),Z6308,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z452,Z4769,Z452,Z452⟩,⟨(R u57 Z1251 57),(R Z5294 u117 117),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2221 108),(R Z5698 u117 117),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3372,(R Z6548 u28 28),Z3372,Z3372⟩⟩,⟨⟨Z618,(R (R Z4855 u102 102) u117 117),Z618,Z618⟩,⟨(R u84 Z1440 84),Z5390,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u108 Z2497 108),(R (R Z5784 u106 106) u117 117),(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3593,(R Z6972 u28 28),Z3593,Z3593⟩⟩,⟨⟨(R u1 Z827 1),(R Z4972 u93 93),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1706,(R Z5484 u117 117),Z1706,Z1706⟩,⟨(R u63 Z2833 63),Z6060,(R u63 Z2833 63),(R u63 Z2833 63)⟩,⟨Z3827,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4473 u106 106),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1079,(R Z5227 u93 93),Z1079,Z1079⟩,⟨(R u7 Z1986 7),(R Z5606 u102 102),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z6364 u28 28),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z487,(R Z4789 u106 106),Z487,Z487⟩,⟨Z1325,Z5318,Z1325,Z1325⟩,⟨(R u108 (R Z2294 u106 106) 108),(R Z5722 u102 102),(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3427,Z6628,Z3427,Z3427⟩⟩,⟨⟨Z679,(R Z4879 u117 117),Z679,Z679⟩,⟨Z1553,(R Z5424 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2547 121),(R Z5832 u117 117),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3644,(R Z7072 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R Z885 u20 20),Z4993,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1764 u102 102) u106 106),(R (R Z5510 u93 93) u102 102),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨Z2878,Z6120,Z2878,Z2878⟩,⟨Z3863,(R Z7594 u28 28),Z3863,Z3863⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4057,(R (R Z7703 u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z932,(R Z5018 u106 106),Z932,Z932⟩,⟨Z1818,(R (R Z5537 u93 93) u102 102),Z1818,Z1818⟩,⟨(R u57 Z2946 57),Z6200,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4569 u106 106),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5258 u102 102) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R (R Z2081 u72 72) u103 103),Z5638,(R (R Z2081 u72 72) u103 103),(R (R Z2081 u72 72) u103 103)⟩,⟨(R u126 Z3301 126),Z6438,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u79 Z538 79),(R (R Z4816 u93 93) u106 106),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨Z1373,Z5346,Z1373,Z1373⟩,⟨(R u62 (R u46 Z2362 46) 62),(R (R Z5747 u102 102) u117 117),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3500,Z6725,Z3500,Z3500⟩⟩,⟨⟨(R u79 (R u71 Z751 71) 79),Z4940,(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,⟨Z1634,(R Z5450 u117 117),Z1634,Z1634⟩,⟨(R Z2635 u52 52),Z5960,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3713,(R (R Z7172 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4269 u102 102),(R Z7753 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z1004 84),Z5054,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1857,(R Z5560 u93 93),Z1857,Z1857⟩,⟨(R u121 Z2962 121),Z6264,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),Z4738,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1207 u20 20),(R Z5275 u106 106),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2145,(R (R Z5659 u102 102) u117 117),Z2145,Z2145⟩,⟨Z3326,Z6500,Z3326,Z3326⟩⟩,⟨⟨Z583,Z4836,Z583,Z583⟩,⟨Z1427,(R Z5371 u102 102),Z1427,Z1427⟩,⟨(R u79 Z2431 79),(R Z5769 u106 106),(R u79 Z2431 79),(R u79 Z2431 79)⟩,⟨Z3564,(R (R Z6861 u52 52) u116 116),Z3564,Z3564⟩⟩,⟨⟨Z796,Z4958,Z796,Z796⟩,⟨(R u1 Z1668 1),(R (R Z5469 u106 106) u117 117),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6022 u52 52) u116 116),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3783,(R (R Z7281 u52 52) u116 116),Z3783,Z3783⟩⟩⟩,⟨⟨⟨Z152,(R (R Z4381 u93 93) u106 106),(R (R Z7815 u52 52) u116 116),Z152⟩,⟨Z1041,(R Z5211 u102 102),Z1041,Z1041⟩,⟨(R (R (R Z1922 u69 69) u102 102) u117 117),(R Z5588 u106 106),(R (R (R Z1922 u69 69) u102 102) u117 117),(R (R (R Z1922 u69 69) u102 102) u117 117)⟩,⟨(R u57 Z3034 57),Z6320,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z459,(R Z4773 u102 102),Z459,Z459⟩,⟨(R u121 Z1270 121),Z5301,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 Z2273 108),(R (R Z5709 u102 102) u106 106),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3378,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3378,Z3378⟩⟩,⟨⟨(R u79 Z626 79),(R Z4860 u106 106),(R u79 Z626 79),(R u79 Z626 79)⟩,⟨Z1464,Z5395,Z1464,Z1464⟩,⟨Z2507,Z5793,Z2507,Z2507⟩,⟨Z3610,(R Z6992 u28 28),Z3610,Z3610⟩⟩,⟨⟨(R u65 Z849 65),(R Z4976 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1723,Z5491,Z1723,Z1723⟩,⟨Z2838,Z6068,Z2838,Z2838⟩,⟨Z3833,(R (R Z7477 u52 52) u116 116),Z3833,Z3833⟩⟩⟩,⟨⟨⟨Z269,(R Z4521 u102 102),Z269,Z269⟩,⟨Z1105,(R Z5233 u93 93),Z1105,Z1105⟩,⟨(R u7 Z1993 7),(R Z5611 u106 106),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u126 (R u121 Z3156 121) 126),Z6376,(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z491 u106 106),Z4794,(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1338,Z5324,Z1338,Z1338⟩,⟨(R u46 Z2299 46),(R Z5727 u102 102),(R u46 Z2299 46),(R u46 Z2299 46)⟩,⟨Z3437,(R (R Z6646 u52 52) u116 116),Z3437,Z3437⟩⟩,⟨⟨Z684,Z4892,Z684,Z684⟩,⟨Z1558,(R Z5428 u93 93),Z1558,Z1558⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z5840,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3651,Z7107,Z3651,Z3651⟩⟩,⟨⟨(R u84 Z892 84),Z4999,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1773,(R Z5514 u93 93),Z1773,Z1773⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6132 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z3875,(R (R Z7621 u52 52) u116 116),Z3875,Z3875⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3884,(R Z7645 u28 28),(R u1 Z5 1)⟩,⟨(R u84 Z902 84),(R Z5006 u102 102),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1790,(R Z5519 u93 93),Z1790,Z1790⟩,⟨Z2924,(R (R Z6162 u52 52) u116 116),Z2924,Z2924⟩⟩,⟨⟨(R (R (R Z296 u69 69) u72 72) u102 102),(R Z4535 u102 102),(R (R (R Z296 u69 69) u72 72) u102 102),(R (R (R Z296 u69 69) u72 72) u102 102)⟩,⟨Z1121,Z5239,Z1121,Z1121⟩,⟨Z2036,Z5619,Z2036,Z2036⟩,⟨(R u126 Z3201 126),Z6400,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z503,Z4800,Z503,Z503⟩,⟨Z1355,(R Z5332 u93 93),Z1355,Z1355⟩,⟨Z2310,(R Z5733 u102 102),Z2310,Z2310⟩,⟨Z3447,(R (R Z6666 u52 52) u116 116),Z3447,Z3447⟩⟩,⟨⟨(R Z703 u110 110),Z4921,(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u63 Z1568 63),Z5434,(R u63 Z1568 63),(R u63 Z1568 63)⟩,⟨Z2596,(R Z5853 u117 117),Z2596,Z2596⟩,⟨Z3665,(R Z7130 u28 28),Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4083 u106 106),(R Z7738 u28 28),(R u65 Z33 65)⟩,⟨(R Z942 u20 20),Z5031,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5543 u93 93) u106 106),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2951 121),Z6224,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u7 Z343 7),(R Z4583 u106 106),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5263 u102 102),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2095 57),Z5644,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3306 126),Z6452,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨Z551,(R Z4824 u93 93),Z551,Z551⟩,⟨Z1388,(R Z5353 u106 106),Z1388,Z1388⟩,⟨(R u46 Z2370 46),(R Z5756 u106 106),(R u46 Z2370 46),(R u46 Z2370 46)⟩,⟨Z3517,(R (R Z6777 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨Z777,Z4945,Z777,Z777⟩,⟨Z1649,(R Z5457 u102 102),Z1649,Z1649⟩,⟨Z2659,Z5976,Z2659,Z2659⟩,⟨Z3722,(R Z7238 u28 28),Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4319,(R Z7767 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z1017 84),(R Z5197 u102 102),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1876,(R Z5572 u93 93),Z1876,Z1876⟩,⟨(R u126 (R u121 Z2998 121) 126),(R (R Z6288 u52 52) u116 116),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4743,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R Z1232 u72 72) u87 87),Z5282,(R (R Z1232 u72 72) u87 87),(R (R Z1232 u72 72) u87 87)⟩,⟨Z2202,(R Z5665 u106 106),Z2202,Z2202⟩,⟨Z3339,(R (R Z6526 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z589,(R Z4845 u117 117),Z589,Z589⟩,⟨Z1432,(R Z5377 u106 106),Z1432,Z1432⟩,⟨(R u46 Z2456 46),(R (R Z5775 u106 106) u117 117),(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3572,(R (R Z6883 u52 52) u116 116),Z3572,Z3572⟩⟩,⟨⟨Z811,Z4963,Z811,Z811⟩,⟨(R u65 Z1694 65),Z5476,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2821 u102 102) u117 117),Z6036,(R (R Z2821 u102 102) u117 117),(R (R Z2821 u102 102) u117 117)⟩,⟨Z3803,(R (R (R Z7360 u28 28) u52 52) u116 116),Z3803,Z3803⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R Z4409 u93 93),(R (R Z7832 u52 52) u116 116),(R Z166 u20 20)⟩,⟨(R (R (R Z1070 u69 69) u87 87) u93 93),(R Z5218 u117 117),(R (R (R Z1070 u69 69) u87 87) u93 93),(R (R (R Z1070 u69 69) u87 87) u93 93)⟩,⟨(R u46 Z1929 46),(R Z5599 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R u121 Z3059 121),Z6340,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z467,(R Z4780 u117 117),Z467,Z467⟩,⟨Z1288,(R Z5308 u117 117),Z1288,Z1288⟩,⟨(R u108 Z2285 108),(R (R Z5714 u102 102) u106 106),(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3388,Z6584,Z3388,Z3388⟩⟩,⟨⟨Z653,(R Z4866 u106 106),Z653,Z653⟩,⟨(R u126 Z1539 126),Z5415,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u57 Z2518 57),Z5817,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R (R Z7020 u52 52) u116 116),Z3616,Z3616⟩⟩,⟨⟨Z864,Z4984,Z864,Z864⟩,⟨Z1734,(R Z5499 u117 117),Z1734,Z1734⟩,⟨Z2848,Z6102,Z2848,Z2848⟩,⟨Z3841,(R Z7512 u28 28),Z3841,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4007 u102 102),Z7652,(R u1 Z11 1)⟩,⟨(R u84 Z906 84),(R Z5010 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1799,(R Z5525 u93 93),Z1799,Z1799⟩,⟨Z2928,Z6176,Z2928,Z2928⟩⟩,⟨⟨(R u7 Z305 7),(R Z4545 u102 102),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1126,Z5245,Z1126,Z1126⟩,⟨Z2049,Z5623,Z2049,Z2049⟩,⟨(R u126 Z3208 126),Z6414,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R Z516 u15 15),Z4804,(R Z516 u15 15),(R Z516 u15 15)⟩,⟨(R Z1362 u28 28),(R Z5337 u93 93),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R Z2345 u110 110),(R Z5738 u102 102),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3472,(R (R Z6682 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z4927 u106 106),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,⟨(R (R (R Z1601 u87 87) u93 93) u127 127),Z5438,(R (R (R Z1601 u87 87) u93 93) u127 127),(R (R (R Z1601 u87 87) u93 93) u127 127)⟩,⟨Z2611,(R Z5858 u117 117),Z2611,Z2611⟩,⟨Z3689,(R (R Z7143 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4213 u106 106),(R Z7743 u28 28),(R u1 Z37 1)⟩,⟨(R u84 Z952 84),Z5039,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1845,(R (R (R Z5547 u93 93) u106 106) u117 117),Z1845,Z1845⟩,⟨(R u121 Z2955 121),Z6236,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4697,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,(R Z5268 u106 106),Z1196,Z1196⟩,⟨Z2105,Z5650,Z2105,Z2105⟩,⟨Z3319,Z6472,Z3319,Z3319⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4829,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1392,(R Z5364 u102 102),Z1392,Z1392⟩,⟨(R u63 Z2407 63),(R Z5761 u106 106),(R u63 Z2407 63),(R u63 Z2407 63)⟩,⟨Z3524,(R Z6839 u28 28),Z3524,Z3524⟩⟩,⟨⟨(R Z783 u15 15),Z4949,(R Z783 u15 15),(R Z783 u15 15)⟩,⟨Z1655,(R Z5461 u102 102),Z1655,Z1655⟩,⟨(R Z2663 u116 116),(R Z5992 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩,⟨Z3756,(R Z7254 u28 28),Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4347,(R (R Z7785 u52 52) u116 116),(R u65 Z71 65)⟩,⟨(R (R u84 Z1021 84) u116 116),Z5202,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1888,(R (R Z5577 u93 93) u117 117),Z1888,Z1888⟩,⟨(R u57 Z3021 57),Z6298,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z443,Z4748,Z443,Z443⟩,⟨(R u57 Z1245 57),(R Z5288 u117 117),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2213 u44 44),(R Z5669 u106 106),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3353,(R Z6536 u28 28),Z3353,Z3353⟩⟩,⟨⟨Z593,(R Z4852 u102 102),Z593,Z593⟩,⟨Z1436,Z5384,Z1436,Z1436⟩,⟨(R u108 Z2485 108),(R Z5780 u106 106),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3579,Z6940,Z3579,Z3579⟩⟩,⟨⟨(R u1 Z821 1),(R (R Z4968 u93 93) u102 102),(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1701 65),Z5481,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2828,Z6050,Z2828,Z2828⟩,⟨Z3824,(R Z7444 u28 28),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),(R Z4455 u117 117),(R (R Z7846 u52 52) u116 116),(R (R Z189 u67 67) u72 72)⟩,⟨(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R Z5223 u93 93),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117),(R (R (R (R Z1075 u69 69) u87 87) u93 93) u117 117)⟩,⟨(R Z1947 u54 54),(R Z5603 u102 102),(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6352,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z478,Z4786,Z478,Z478⟩,⟨(R (R Z1312 u28 28) u58 58),Z5315,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u108 (R Z2290 u106 106) 108),(R Z5719 u102 102),(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3417,Z6600,Z3417,Z3417⟩⟩,⟨⟨(R u46 Z659 46),(R Z4872 u117 117),(R u46 Z659 46),(R u46 Z659 46)⟩,⟨(R u126 Z1545 126),(R (R Z5421 u93 93) u106 106),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2535 121),Z5826,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3632,Z7044,Z3632,Z3632⟩⟩,⟨⟨Z882,Z4989,Z882,Z882⟩,⟨(R (R Z1760 u102 102) u106 106),(R Z5504 u117 117),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),Z6112,(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127),(R (R (R (R Z2875 u87 87) u103 103) u117 117) u127 127)⟩,⟨Z3860,(R (R Z7537 u52 52) u116 116),Z3860,Z3860⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4025,(R Z7688 u28 28),(R u1 Z16 1)⟩,⟨Z915,(R Z5015 u106 106),Z915,Z915⟩,⟨(R Z1815 u67 67),(R (R Z5534 u93 93) u102 102),(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨(R u57 Z2940 57),Z6188,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4563 u106 106),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),Z5251,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R (R Z2077 u102 102) u103 103),Z5630,(R (R Z2077 u102 102) u103 103),(R (R Z2077 u102 102) u103 103)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z6428,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨(R u79 Z526 79),Z4811,(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R Z1366 u28 28),Z5343,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u46 Z2356 46) 62),(R (R Z5743 u102 102) u117 117),(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3493,Z6708,Z3493,Z3493⟩⟩,⟨⟨(R u79 (R u71 Z746 71) 79),Z4937,(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5443 u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2629,Z5866,Z2629,Z2629⟩,⟨Z3706,(R (R Z7161 u52 52) u116 116),Z3706,Z3706⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4229,(R Z7748 u28 28),(R u1 Z41 1)⟩,⟨(R u84 Z999 84),Z5049,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1851,(R Z5552 u93 93),Z1851,Z1851⟩,⟨(R u121 Z2959 121),Z6252,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z402 1),Z4735,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R Z5272 u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2128 121),(R Z5656 u102 102),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3323,(R (R Z6488 u52 52) u116 116),Z3323,Z3323⟩⟩,⟨⟨Z577,Z4833,Z577,Z577⟩,⟨Z1423,(R Z5368 u102 102),Z1423,Z1423⟩,⟨(R u63 Z2418 63),(R Z5765 u106 106),(R u63 Z2418 63),(R u63 Z2418 63)⟩,⟨Z3548,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3548,Z3548⟩⟩,⟨⟨(R u79 Z790 79),Z4954,(R u79 Z790 79),(R u79 Z790 79)⟩,⟨Z1659,(R Z5466 u106 106),Z1659,Z1659⟩,⟨Z2735,Z6008,Z2735,Z2735⟩,⟨Z3778,(R (R Z7263 u52 52) u116 116),Z3778,Z3778⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4373 u93 93),(R (R Z7806 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1027,(R Z5208 u93 93),Z1027,Z1027⟩,⟨(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R Z5582 u93 93) u117 117),(R (R (R Z1919 u69 69) u102 102) u103 103),(R (R (R Z1919 u69 69) u102 102) u103 103)⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z6312 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨Z453,(R Z4770 u93 93),Z453,Z453⟩,⟨(R u57 Z1253 57),Z5295,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u108 Z2224 108),Z5699,(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3373,(R Z6552 u28 28),Z3373,Z3373⟩⟩,⟨⟨(R Z620 u15 15),(R Z4856 u102 102),(R Z620 u15 15),(R Z620 u15 15)⟩,⟨Z1443,Z5391,Z1443,Z1443⟩,⟨(R u108 Z2498 108),(R Z5786 u106 106),(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3594,(R (R Z6980 u52 52) u116 116),Z3594,Z3594⟩⟩,⟨⟨(R u1 Z828 1),(R Z4973 u93 93),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1712,Z5485,Z1712,Z1712⟩,⟨(R u63 Z2834 63),(R Z6062 u28 28),(R u63 Z2834 63),(R u63 Z2834 63)⟩,⟨Z3828,(R Z7452 u28 28),Z3828,Z3828⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4475 u106 106),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1082,(R Z5229 u93 93),Z1082,Z1082⟩,⟨(R u7 Z1987 7),(R Z5608 u106 106),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u108 Z3103 108),Z6368,(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R Z488 u106 106),Z4790,(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1328,Z5321,Z1328,Z1328⟩,⟨Z2295,(R Z5723 u102 102),Z2295,Z2295⟩,⟨Z3428,Z6632,Z3428,Z3428⟩⟩,⟨⟨Z680,Z4883,Z680,Z680⟩,⟨Z1554,(R Z5425 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z5833 u117 117),(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3645,(R (R Z7080 u52 52) u116 116),Z3645,Z3645⟩⟩,⟨⟨(R Z886 u20 20),Z4994,(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1765,(R (R Z5511 u93 93) u106 106),Z1765,Z1765⟩,⟨Z2888,Z6124,Z2888,Z2888⟩,⟨Z3864,(R (R (R Z7595 u28 28) u52 52) u116 116),Z3864,Z3864⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4059,(R (R Z7710 u52 52) u116 116),(R u65 Z22 65)⟩,⟨Z935,(R Z5019 u106 106),Z935,Z935⟩,⟨Z1819,(R (R (R Z5538 u93 93) u102 102) u117 117),Z1819,Z1819⟩,⟨(R u57 Z2947 57),Z6208,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4571 u106 106),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5259 u102 102),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2083,(R Z5639 u117 117),Z2083,Z2083⟩,⟨(R u126 Z3302 126),Z6440,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨(R Z543 u67 67),(R Z4820 u93 93),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1375,Z5347,Z1375,Z1375⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5748 u102 102) u117 117),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3501,(R Z6738 u28 28),Z3501,Z3501⟩⟩,⟨⟨(R u79 Z754 79),(R Z4941 u102 102),(R u79 Z754 79),(R u79 Z754 79)⟩,⟨Z1637,Z5452,Z1637,Z1637⟩,⟨(R Z2637 u52 52),Z5964,(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3715,(R Z7192 u28 28),Z3715,Z3715⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4271 u102 102),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z63 65)⟩,⟨(R u84 Z1007 84),Z5193,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u108 Z1859 108),(R (R Z5562 u93 93) u117 117),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u121 Z2963 121),Z6268,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),Z4739,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1219 84),Z5277,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u46 Z2154 46),(R Z5660 u102 102),(R u46 Z2154 46),(R u46 Z2154 46)⟩,⟨Z3327,Z6508,Z3327,Z3327⟩⟩,⟨⟨(R u108 Z585 108),(R Z4838 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨(R u84 Z1428 84),(R Z5373 u106 106),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u79 Z2434 79),(R (R Z5770 u106 106) u117 117),(R u79 Z2434 79),(R u79 Z2434 79)⟩,⟨Z3566,(R (R Z6867 u52 52) u116 116),Z3566,Z3566⟩⟩,⟨⟨Z797,Z4959,Z797,Z797⟩,⟨(R u1 Z1672 1),(R Z5470 u106 106),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2744 u54 54) u61 61),(R (R Z6024 u52 52) u116 116),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3784,(R (R Z7285 u52 52) u116 116),Z3784,Z3784⟩⟩⟩,⟨⟨⟨Z159,(R (R Z4383 u93 93) u106 106),(R (R Z7817 u52 52) u116 116),Z159⟩,⟨Z1044,(R Z5212 u106 106),Z1044,Z1044⟩,⟨(R (R (R Z1923 u69 69) u103 103) u117 117),Z5589,(R (R (R Z1923 u69 69) u103 103) u117 117),(R (R (R Z1923 u69 69) u103 103) u117 117)⟩,⟨(R u121 Z3046 121),Z6324,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z460,(R Z4774 u106 106),Z460,Z460⟩,⟨(R u121 Z1271 121),(R Z5303 u117 117),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 Z2274 108),(R (R Z5710 u102 102) u106 106),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3382,(R Z6568 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u79 Z629 79),(R Z4862 u106 106),(R u79 Z629 79),(R u79 Z629 79)⟩,⟨(R (R Z1469 u30 30) u61 61),Z5397,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2509 57),Z5802,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3611,(R Z6994 u28 28),Z3611,Z3611⟩⟩,⟨⟨(R u65 Z851 65),(R Z4977 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1724,Z5494,Z1724,Z1724⟩,⟨(R u63 Z2839 63),Z6080,(R u63 Z2839 63),(R u63 Z2839 63)⟩,⟨Z3835,(R (R Z7486 u52 52) u116 116),Z3835,Z3835⟩⟩⟩,⟨⟨⟨Z270,(R Z4525 u102 102),Z270,Z270⟩,⟨Z1107,Z5235,Z1107,Z1107⟩,⟨(R u7 Z1995 7),(R Z5612 u106 106),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z3195 126),Z6380,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R Z492 u106 106),(R Z4795 u117 117),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1339,(R Z5327 u93 93),Z1339,Z1339⟩,⟨(R u46 Z2300 46),(R (R Z5728 u102 102) u117 117),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3441,(R (R Z6648 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z689,Z4895,Z689,Z689⟩,⟨(R u63 Z1560 63),(R Z5429 u93 93),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5843 u117 117),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3654,(R Z7118 u28 28),Z3654,Z3654⟩⟩,⟨⟨(R u84 Z894 84),(R (R Z5002 u102 102) u106 106),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1782,(R Z5515 u93 93),Z1782,Z1782⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z6134,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨Z3880,(R (R Z7632 u52 52) u116 116),Z3880,Z3880⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3885,(R Z7649 u28 28),(R u1 Z6 1)⟩,⟨(R u84 Z903 84),(R Z5007 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1791,(R (R Z5521 u93 93) u102 102),Z1791,Z1791⟩,⟨(R Z2925 u116 116),(R (R Z6164 u52 52) u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R (R (R Z297 u69 69) u72 72) u102 102),(R (R Z4539 u102 102) u117 117),(R (R (R Z297 u69 69) u72 72) u102 102),(R (R (R Z297 u69 69) u72 72) u102 102)⟩,⟨Z1123,Z5241,Z1123,Z1123⟩,⟨Z2038,Z5620,Z2038,Z2038⟩,⟨(R u126 Z3203 126),Z6404,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨Z509,Z4801,Z509,Z509⟩,⟨Z1358,(R Z5333 u93 93),Z1358,Z1358⟩,⟨Z2336,(R (R Z5734 u102 102) u117 117),Z2336,Z2336⟩,⟨Z3469,(R (R Z6668 u52 52) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R Z704 u110 110),Z4922,(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u63 Z1571 63),Z5435,(R u63 Z1571 63),(R u63 Z1571 63)⟩,⟨(R Z2607 u116 116),Z5854,(R Z2607 u116 116),(R Z2607 u116 116)⟩,⟨Z3666,(R Z7131 u28 28),Z3666,Z3666⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R Z4197 u93 93),(R (R (R Z7739 u28 28) u52 52) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z943,(R Z5032 u117 117),Z943,Z943⟩,⟨(R (R Z1842 u44 44) u52 52),(R (R Z5544 u93 93) u106 106),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u121 Z2952 121),(R (R Z6226 u52 52) u116 116),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u7 Z344 7),Z4625,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1182,(R (R Z5264 u102 102) u117 117),Z1182,Z1182⟩,⟨(R u57 Z2097 57),Z5645,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3315 u127 127),(R Z6456 u28 28),(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨Z557,Z4826,Z557,Z557⟩,⟨Z1389,Z5356,Z1389,Z1389⟩,⟨Z2401,(R (R Z5757 u106 106) u117 117),Z2401,Z2401⟩,⟨Z3519,(R Z6783 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R Z779 u15 15),Z4946,(R Z779 u15 15),(R Z779 u15 15)⟩,⟨Z1652,(R Z5458 u102 102),Z1652,Z1652⟩,⟨(R Z2660 u116 116),Z5980,(R Z2660 u116 116),(R Z2660 u116 116)⟩,⟨Z3742,(R Z7248 u28 28),Z3742,Z3742⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4327 u102 102),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z68 65)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5198 u106 106),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1877,(R (R Z5573 u93 93) u117 117),Z1877,Z1877⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),Z4745,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1235,Z5283,Z1235,Z1235⟩,⟨Z2207,(R Z5666 u106 106),Z2207,Z2207⟩,⟨Z3341,(R (R Z6528 u52 52) u116 116),Z3341,Z3341⟩⟩,⟨⟨(R u108 Z590 108),(R (R Z4849 u102 102) u106 106),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1433,(R (R Z5378 u106 106) u117 117),Z1433,Z1433⟩,⟨(R u46 Z2458 46),(R Z5776 u106 106),(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3574,(R (R Z6899 u52 52) u116 116),Z3574,Z3574⟩⟩,⟨⟨(R u1 Z814 1),Z4964,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u65 Z1695 65),(R Z5477 u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2825,Z6040,Z2825,Z2825⟩,⟨Z3805,(R Z7361 u28 28),Z3805,Z3805⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(R Z4429 u106 106),(R (R Z7835 u52 52) u116 116),(R u84 Z181 84)⟩,⟨(R (R (R Z1072 u69 69) u87 87) u117 117),Z5219,(R (R (R Z1072 u69 69) u87 87) u117 117),(R (R (R Z1072 u69 69) u87 87) u117 117)⟩,⟨Z1931,(R Z5600 u102 102),Z1931,Z1931⟩,⟨(R u121 Z3060 121),(R (R Z6342 u52 52) u116 116),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z469,Z4782,Z469,Z469⟩,⟨Z1296,Z5310,Z1296,Z1296⟩,⟨(R u108 Z2286 108),(R (R Z5715 u102 102) u106 106),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3390,Z6592,Z3390,Z3390⟩⟩,⟨⟨Z654,Z4868,Z654,Z654⟩,⟨(R u126 Z1541 126),(R Z5418 u93 93),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2521 57),(R Z5819 u117 117),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3617,(R (R Z7025 u52 52) u116 116),Z3617,Z3617⟩⟩,⟨⟨Z871,Z4985,Z871,Z871⟩,⟨Z1741,Z5500,Z1741,Z1741⟩,⟨(R (R (R Z2872 u103 103) u117 117) u127 127),Z6104,(R (R (R Z2872 u103 103) u117 117) u127 127),(R (R (R Z2872 u103 103) u117 117) u127 127)⟩,⟨Z3854,(R (R Z7520 u52 52) u116 116),Z3854,Z3854⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R Z4009 u106 106),(R (R Z7658 u52 52) u116 116),(R u1 Z13 1)⟩,⟨Z908,(R Z5012 u106 106),Z908,Z908⟩,⟨Z1805,(R Z5527 u93 93),Z1805,Z1805⟩,⟨(R Z2929 u116 116),Z6180,(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4547 u102 102),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1127,(R Z5247 u102 102),Z1127,Z1127⟩,⟨Z2052,Z5626,Z2052,Z2052⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6416,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R Z518 u15 15),Z4807,(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R Z1363 u28 28),Z5340,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2346 u110 110),(R (R Z5739 u102 102) u117 117),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3488,Z6688,Z3488,Z3488⟩⟩,⟨⟨(R u79 (R u71 Z740 71) 79),Z4929,(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,⟨Z1606,(R Z5439 u117 117),Z1606,Z1606⟩,⟨(R Z2612 u116 116),Z5860,(R Z2612 u116 116),(R Z2612 u116 116)⟩,⟨Z3691,(R (R Z7150 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4215 u106 106),(R Z7745 u28 28),(R u1 Z38 1)⟩,⟨(R (R Z969 u67 67) u87 87),Z5040,(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,⟨(R u108 Z1846 108),(R (R Z5548 u93 93) u106 106),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2956 121),Z6240,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4709 u117 117),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1197,(R Z5269 u106 106),Z1197,Z1197⟩,⟨(R u121 Z2121 121),(R (R Z5653 u102 102) u106 106),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3320,Z6476,Z3320,Z3320⟩⟩,⟨⟨Z574,Z4830,Z574,Z574⟩,⟨Z1393,(R Z5365 u102 102),Z1393,Z1393⟩,⟨(R u63 Z2409 63),(R Z5762 u106 106),(R u63 Z2409 63),(R u63 Z2409 63)⟩,⟨Z3545,(R Z6840 u28 28),Z3545,Z3545⟩⟩,⟨⟨(R u79 Z785 79),Z4950,(R u79 Z785 79),(R u79 Z785 79)⟩,⟨Z1656,(R Z5462 u102 102),Z1656,Z1656⟩,⟨(R Z2664 u116 116),Z5996,(R Z2664 u116 116),(R Z2664 u116 116)⟩,⟨Z3763,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z87,Z4357,(R (R Z7789 u52 52) u116 116),Z87⟩,⟨(R (R u84 Z1022 84) u116 116),Z5203,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1893,(R Z5578 u93 93),Z1893,Z1893⟩,⟨(R u57 Z3022 57),Z6300,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z446,Z4749,Z446,Z446⟩,⟨(R u57 Z1248 57),Z5289,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2219 108),(R Z5670 u106 106),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3357,(R Z6538 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z599,(R Z4853 u102 102),Z599,Z599⟩,⟨(R u84 Z1437 84),Z5387,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u108 Z2486 108),(R Z5781 u106 106),(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3589,(R Z6949 u28 28),Z3589,Z3589⟩⟩,⟨⟨(R u1 Z823 1),(R (R Z4969 u93 93) u106 106),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1703 65),Z5482,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u63 Z2830 63),Z6052,(R u63 Z2830 63),(R u63 Z2830 63)⟩,⟨Z3825,(R Z7445 u28 28),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4469 u102 102),(R (R Z7848 u52 52) u116 116),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1076,(R (R Z5224 u93 93) u102 102),Z1076,Z1076⟩,⟨(R u7 Z1981 7),(R (R Z5604 u102 102) u117 117),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6356,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z480,Z4787,Z480,Z480⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5316 u102 102),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5720 u102 102),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3422,Z6620,Z3422,Z3422⟩⟩,⟨⟨Z663,Z4873,Z663,Z663⟩,⟨(R u126 Z1546 126),(R Z5422 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u121 Z2541 121),(R Z5828 u117 117),(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3635,Z7045,Z3635,Z3635⟩⟩,⟨⟨Z883,(R Z4991 u102 102),Z883,Z883⟩,⟨(R Z1762 u106 106),Z5506,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2876 u87 87) u103 103) u127 127),Z6116,(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R (R Z2876 u87 87) u103 103) u127 127)⟩,⟨Z3861,(R (R Z7550 u52 52) u116 116),Z3861,Z3861⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4041,(R Z7690 u28 28),(R u1 Z17 1)⟩,⟨Z917,(R Z5016 u106 106),Z917,Z917⟩,⟨(R (R Z1816 u67 67) u103 103),(R (R Z5535 u93 93) u102 102),(R (R Z1816 u67 67) u103 103),(R (R Z1816 u67 67) u103 103)⟩,⟨(R u57 Z2941 57),Z6192,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4565 u106 106),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),Z5253,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R (R (R Z2078 u72 72) u102 102) u103 103),Z5633,(R (R (R Z2078 u72 72) u102 102) u103 103),(R (R (R Z2078 u72 72) u102 102) u103 103)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z6430,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z529,(R Z4813 u93 93),Z529,Z529⟩,⟨Z1370,Z5344,Z1370,Z1370⟩,⟨(R u62 (R u46 Z2358 46) 62),(R Z5744 u102 102),(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3495,(R (R Z6710 u52 52) u116 116),Z3495,Z3495⟩⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R Z4938 u93 93),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5444 u106 106),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2632,(R Z5869 u117 117),Z2632,Z2632⟩,⟨Z3708,Z7162,Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4239 u117 117),(R Z7749 u28 28),(R u1 Z43 1)⟩,⟨(R u84 Z1001 84),(R Z5051 u117 117),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u108 Z1853 108),(R Z5556 u93 93),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2960 121),(R Z6256 u28 28),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z405 1),Z4736,(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R Z1205 u20 20),(R (R Z5273 u106 106) u117 117),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u46 Z2141 46),(R Z5657 u102 102),(R u46 Z2141 46),(R u46 Z2141 46)⟩,⟨Z3324,Z6492,Z3324,Z3324⟩⟩,⟨⟨(R u108 Z581 108),(R Z4834 u117 117),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R u84 Z1425 84),(R (R Z5369 u102 102) u117 117),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2423 u15 15),(R Z5766 u106 106),(R Z2423 u15 15),(R Z2423 u15 15)⟩,⟨Z3550,(R Z6847 u28 28),Z3550,Z3550⟩⟩,⟨⟨(R u79 Z791 79),(R Z4955 u102 102),(R u79 Z791 79),(R u79 Z791 79)⟩,⟨(R u1 Z1663 1),(R Z5467 u106 106),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6012,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3780,(R (R Z7270 u52 52) u116 116),Z3780,Z3780⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4377 u93 93) u102 102),(R (R Z7810 u52 52) u116 116),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1032,Z5209,Z1032,Z1032⟩,⟨(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R Z5584 u93 93),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117),(R (R (R (R Z1920 u69 69) u102 102) u103 103) u117 117)⟩,⟨(R u57 Z3032 57),Z6316,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z454,Z4771,Z454,Z454⟩,⟨(R u57 Z1254 57),(R Z5299 u117 117),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u108 Z2225 108),(R Z5702 u117 117),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3375,(R Z6560 u28 28),Z3375,Z3375⟩⟩,⟨⟨(R Z621 u15 15),(R Z4857 u102 102),(R Z621 u15 15),(R Z621 u15 15)⟩,⟨Z1458,(R Z5393 u117 117),Z1458,Z1458⟩,⟨(R u108 Z2499 108),Z5790,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3596,(R Z6982 u28 28),Z3596,Z3596⟩⟩,⟨⟨(R u65 Z840 65),(R Z4974 u93 93),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1715,Z5488,Z1715,Z1715⟩,⟨(R u63 Z2836 63),(R Z6064 u28 28),(R u63 Z2836 63),(R u63 Z2836 63)⟩,⟨Z3829,(R (R Z7459 u52 52) u116 116),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z247,(R (R Z4513 u102 102) u106 106),Z247,Z247⟩,⟨Z1088,(R (R Z5231 u93 93) u117 117),Z1088,Z1088⟩,⟨(R u7 Z1990 7),(R Z5609 u106 106),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u108 Z3107 108),Z6370,(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R Z489 u106 106),Z4791,(R Z489 u106 106),(R Z489 u106 106)⟩,⟨Z1336,Z5322,Z1336,Z1336⟩,⟨(R u46 Z2296 46),(R Z5725 u102 102),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3433,Z6636,Z3433,Z3433⟩⟩,⟨⟨Z681,Z4889,Z681,Z681⟩,⟨Z1555,(R Z5426 u93 93),Z1555,Z1555⟩,⟨(R Z2556 u117 117),Z5835,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3647,Z7083,Z3647,Z3647⟩⟩,⟨⟨(R Z887 u20 20),Z4995,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1770,(R Z5512 u93 93),Z1770,Z1770⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z6128,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨Z3866,(R Z7596 u28 28),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4065 u93 93),(R Z7733 u28 28),(R u65 Z23 65)⟩,⟨(R Z938 u20 20),Z5021,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1822,(R (R Z5539 u93 93) u102 102),Z1822,Z1822⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6212,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z340 7),(R (R Z4575 u106 106) u117 117),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5260 u102 102),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u57 Z2086 57),Z5640,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3303 126),(R (R Z6442 u52 52) u116 116),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z546,(R Z4821 u93 93),Z546,Z546⟩,⟨Z1377,(R Z5348 u117 117),Z1377,Z1377⟩,⟨(R u62 (R u46 Z2365 46) 62),(R Z5750 u102 102),(R u62 (R u46 Z2365 46) 62),(R u62 (R u46 Z2365 46) 62)⟩,⟨Z3503,(R (R Z6746 u52 52) u116 116),Z3503,Z3503⟩⟩,⟨⟨Z758,(R Z4942 u106 106),Z758,Z758⟩,⟨Z1638,(R (R Z5454 u102 102) u106 106),Z1638,Z1638⟩,⟨Z2655,Z5968,Z2655,Z2655⟩,⟨Z3716,(R (R Z7200 u52 52) u116 116),Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4273 u106 106),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u65 Z64 65)⟩,⟨(R u84 Z1008 84),(R Z5194 u93 93),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u108 Z1862 108),(R Z5563 u93 93),(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u121 Z2964 121),Z6272,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4740 u102 102),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1221 84),Z5279,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2160 u44 44) u58 58),(R Z5661 u102 102),(R (R Z2160 u44 44) u58 58),(R (R Z2160 u44 44) u58 58)⟩,⟨Z3333,Z6512,Z3333,Z3333⟩⟩,⟨⟨Z586,(R Z4839 u106 106),Z586,Z586⟩,⟨(R u84 Z1429 84),(R Z5374 u106 106),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u79 Z2440 79),(R Z5771 u106 106),(R u79 Z2440 79),(R u79 Z2440 79)⟩,⟨Z3568,(R (R Z6872 u52 52) u116 116),Z3568,Z3568⟩⟩,⟨⟨Z800,Z4960,Z800,Z800⟩,⟨(R u1 Z1677 1),(R Z5471 u106 106),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u126 Z2809 126),Z6028,(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3787,(R (R Z7290 u52 52) u116 116),Z3787,Z3787⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(R Z4389 u93 93),(R (R Z7821 u52 52) u116 116),(R Z162 u20 20)⟩,⟨Z1046,Z5213,Z1046,Z1046⟩,⟨Z1925,Z5590,Z1925,Z1925⟩,⟨(R u121 Z3047 121),Z6328,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z461,Z4775,Z461,Z461⟩,⟨(R u121 Z1276 121),Z5304,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 Z2275 108),(R (R Z5711 u102 102) u106 106),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3384,Z6572,Z3384,Z3384⟩⟩,⟨⟨Z632,(R Z4863 u106 106),Z632,Z632⟩,⟨(R (R Z1470 u30 30) u61 61),Z5403,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u57 Z2512 57),(R Z5811 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3613,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3613,Z3613⟩⟩,⟨⟨(R u65 Z854 65),(R Z4980 u102 102),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1726,(R Z5495 u117 117),Z1726,Z1726⟩,⟨(R u63 Z2840 63),Z6092,(R u63 Z2840 63),(R u63 Z2840 63)⟩,⟨Z3837,(R (R Z7488 u52 52) u116 116),Z3837,Z3837⟩⟩⟩,⟨⟨⟨Z290,(R Z4527 u102 102),Z290,Z290⟩,⟨Z1108,(R Z5236 u102 102),Z1108,Z1108⟩,⟨(R u7 Z1996 7),(R (R Z5613 u106 106) u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u126 Z3197 126),Z6392,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z493,Z4796,Z493,Z493⟩,⟨Z1340,(R Z5328 u93 93),Z1340,Z1340⟩,⟨(R u46 Z2302 46),(R Z5729 u102 102),(R u46 Z2302 46),(R u46 Z2302 46)⟩,⟨Z3443,Z6652,Z3443,Z3443⟩⟩,⟨⟨(R Z700 u110 110),(R Z4898 u117 117),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u63 Z1562 63),Z5431,(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R (R Z2585 u54 54) u58 58),Z5844,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3658,(R (R Z7126 u52 52) u116 116),Z3658,Z3658⟩⟩,⟨⟨Z895,(R Z5003 u102 102),Z895,Z895⟩,⟨Z1787,(R Z5516 u93 93),Z1787,Z1787⟩,⟨Z2913,Z6136,Z2913,Z2913⟩,⟨Z3881,(R Z7633 u28 28),Z3881,Z3881⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34536 ok34536)
