import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s25460 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 105562445103168) (lf 155653) (lf 155653)) (node (lf 103915728511147) (lf 1117002666804314164) (lf 103915728511147) (lf 103915728511147)) (node (lf 1777753) (lf 8486529217773582450784) (lf 1777753) (lf 1777753)) (lf 1040507)) (node (node (lf 385035) (lf 125351036878872) (lf 385035) (lf 385035)) (node (lf 105015642841255) (lf 8043735279319965663286) (lf 105015642841255) (lf 105015642841255)) (node (lf 123160269275294) (lf 16443179088) (lf 123160269275294) (lf 123160269275294)) (lf 3391789)) (node (node (lf 48930482233367) (lf 1053965465221333016) (lf 48930482233367) (lf 48930482233367)) (node (lf 1613893) (lf 1053967664244621370) (lf 1613893) (lf 1613893)) (node (lf 9076870068535266394310) (lf 7010528444612839030810) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 3277151)) (node (node (lf 11476983971) (lf 954857687458938924) (lf 11476983971) (lf 11476983971)) (node (lf 13557596300) (lf 8486529204579442917448) (lf 13557596300) (lf 13557596300)) (lf 1949872) (lf 126450682494987))) (node (node (node (lf 873787397950750852) (lf 128649974693899) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 7449468967) (lf 8456421428) (lf 7449468967) (lf 7449468967)) (node (lf 66526426865689) (lf 1117019159881777254) (lf 66526426865689) (lf 66526426865689)) (lf 14093884496544902398014)) (node (node (lf 3288473613) (lf 105557411708952) (lf 3288473613) (lf 3288473613)) (node (lf 11585104751532957909034) (lf 1008906380545622070) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 1859683) (lf 1130534363252768862) (lf 1859683) (lf 1859683)) (lf 3440955)) (node (node (lf 12684796045) (lf 1026915279751774252) (lf 12684796045) (lf 12684796045)) (node (lf 125908377215173) (lf 8265096213702441074752) (lf 125908377215173) (lf 125908377215173)) (node (lf 8121032777) (lf 828755801064947750) (lf 8121032777) (lf 8121032777)) (lf 3457383)) (node (node (lf 94569074278532) (lf 1008900882987483180) (lf 94569074278532) (lf 94569074278532)) (node (lf 13893198023) (lf 8412697198885266473044) (lf 13893198023) (lf 13893198023)) (lf 2056437) (lf 1026915282369413164))) (node (node (node (lf 13221798021) (lf 1035953265466703883) (lf 13221798021) (lf 13221798021)) (node (lf 4362477585) (lf 1053968763756265524) (lf 4362477585) (lf 4362477585)) (node (lf 52233044189211) (lf 1130494776270176282) (lf 52233044189211) (lf 52233044189211)) (lf 3195149)) (node (node (lf 10403094675) (lf 1053947873035026456) (lf 10403094675) (lf 10403094675)) (node (lf 106115691372703) (lf 109956934729786) (lf 106115691372703) (lf 106115691372703)) (node (lf 59930162520133) (lf 828755799320117260) (lf 59930162520133) (lf 59930162520133)) (lf 3162439)) (node (node (lf 6375858207) (lf 864785690750566444) (lf 6375858207) (lf 6375858207)) (node (lf 126457260597442) (lf 9150566950839874437184) (lf 126457260597442) (lf 126457260597442)) (node (lf 109412288176133265261609034) (lf 972878685991010346) (lf 109412288176133265261609034) (lf 109412288176133265261609034)) (lf 3375481)) (node (node (lf 7046750245) (lf 981884780365135924) (lf 7046750245) (lf 7046750245)) (node (lf 14295916739) (lf 9150639019429028773972) (lf 14295916739) (lf 14295916739)) (lf 958565) (lf 123154631229492))) (node (node (node (lf 1269899) (lf 954857684640038936) (lf 1269899) (lf 1269899)) (node (lf 3959840787) (lf 7822284278442500816950) (lf 3959840787) (lf 3959840787)) (node (lf 6241869909) (lf 1103509463061299236) (lf 6241869909) (lf 6241869909)) (lf 3277083)) (node (node (lf 116558232961156) (lf 1053958868151468056) (lf 116558232961156) (lf 116558232961156)) (node (lf 869299194305052832) (lf 125351037157434) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 61029942616103) (lf 6272586621870053474326) (lf 61029942616103) (lf 61029942616103)) (lf 3424597)) (node (node (lf 10625756950164884619280) (lf 8486367059599694495788) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 128107668906181) (lf 8265096218100487585864) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438324327) (lf 118759604551760) (lf 69826438324327) (lf 69826438324327)) (lf 3359103)) (node (node (lf 8633859947400709554314) (lf 8456192052) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 102762974726248130400518164) (lf 1117019159478976598) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 16712130791) (lf 100064014286859)))) (node (node (node (node (lf 286739) (lf 1053947875249963072) (lf 286739) (lf 286739)) (node (lf 103915728511141) (lf 1008922871206674484) (lf 103915728511141) (lf 103915728511141)) (node (lf 48934106603545) (lf 8634112177562782056544) (lf 48934106603545) (lf 48934106603545)) (lf 2056427)) (node (node (lf 1302673) (lf 8456142872) (lf 1302673) (lf 1302673)) (node (lf 9076653869361651925158) (lf 9150539923744552026166) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332690051105) (lf 134705745166440) (lf 53332690051105) (lf 53332690051105)) (lf 3375413)) (node (node (lf 10404368998033136959498) (lf 1117018059967332376) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 11953868501719538221060) (lf 126452293746746) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9076870068535266164902) (lf 7969885237237047148570) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3440993)) (node (node (lf 15235113123) (lf 1035922479141011500) (lf 15235113123) (lf 15235113123)) (node (lf 1605772) (lf 1035937873914544200) (lf 1605772) (lf 1605772)) (lf 1007735) (lf 94561490010123))) (node (node (node (lf 2483200005) (lf 1035947767908483083) (lf 2483200005) (lf 2483200005)) (node (lf 12819243183) (lf 1053962166686400564) (lf 12819243183) (lf 12819243183)) (node (lf 66526426767385) (lf 1130496974353940492) (lf 66526426767385) (lf 66526426767385)) (lf 3195139)) (node (node (lf 5436219409) (lf 119852807700504) (lf 5436219409) (lf 5436219409)) (node (lf 12953559213) (lf 9150620988537844842550) (lf 12953559213) (lf 12953559213)) (node (lf 7181492323) (lf 8781325796003048243212) (lf 7181492323) (lf 7181492323)) (lf 3309887)) (node (node (lf 103364428988556) (lf 94566456131628) (lf 103364428988556) (lf 103364428988556)) (node (lf 14295801989) (lf 9150539929242110165056) (lf 14295801989) (lf 14295801989)) (node (lf 16712016103) (lf 891813892429758502) (lf 16712016103) (lf 16712016103)) (lf 3457387)) (node (node (lf 125355869642884) (lf 1026915281496997932) (lf 125355869642884) (lf 125355869642884)) (node (lf 16040714439) (lf 8412724220483030745172) (lf 16040714439) (lf 16040714439)) (lf 2056439) (lf 100059182432267))) (node (node (node (lf 1179780) (lf 1117019159478976523) (lf 1179780) (lf 1179780)) (node (lf 106114751766673) (lf 128651317035060) (lf 106114751766673) (lf 106114751766673)) (node (lf 104576584825608357357961242) (lf 1130534358689366042) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3211535)) (node (node (lf 12013723795) (lf 109956934729752) (lf 12013723795) (lf 12013723795)) (node (lf 105015575691422) (lf 1117002666804314170) (lf 105015575691422) (lf 105015575691422)) (node (lf 59930162274341) (lf 972878683977744396) (lf 59930162274341) (lf 59930162274341)) (lf 3490121)) (node (node (lf 14966595743) (lf 981879282807029804) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 8634085138372831739968) (lf 44535120453701) (lf 44535120453701)) (node (lf 109412288176132714901618730) (lf 8560199070791429079082) (lf 109412288176132714901618730) (lf 109412288176132714901618730)) (lf 3473785)) (node (node (lf 162734700544036) (lf 1116992771199516724) (lf 162734700544036) (lf 162734700544036)) (node (lf 981901281160872082) (lf 1026940568519524438) (lf 981901281160872082) (lf 981901281160872082)) (lf 2007269) (lf 136347495333899))) (node (node (node (lf 9887652990688889487364) (lf 1026915279751708696) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 1387172460461703204) (lf 8412580088802280210486) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 69825498701915) (lf 1130534359494672422) (lf 69825498701915) (lf 69825498701915)) (lf 3227943)) (node (node (lf 47832447000599) (lf 123151745466392) (lf 47832447000599) (lf 47832447000599)) (node (lf 5033730115) (lf 1008926169741606970) (lf 5033730115) (lf 5033730115)) (node (lf 108203214782563847118798886) (lf 8560036930209727168534) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3359063)) (node (node (lf 12953329809) (lf 900814489246040108) (lf 12953329809) (lf 12953329809)) (node (lf 1044953874296258756) (lf 981894675970048072) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 69826438291503) (lf 1071978769453793374) (lf 69826438291503) (lf 69826438291503)) (lf 3473791)) (node (node (lf 1417261) (lf 981890277923356724) (lf 1417261) (lf 1417261)) (node (lf 1098997070630109332) (lf 8412724223781565628506) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13872496543863466164312) (lf 5771837451)))) (node (node (node (node (lf 1204357) (lf 1117002666804314119) (lf 1204357) (lf 1204357)) (node (lf 846771849111306380) (lf 1117009263874179124) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 66526426882121) (lf 1053965466563592288) (lf 66526426882121) (lf 66526426882121)) (lf 893021)) (node (node (lf 1433739) (lf 954863182198259736) (lf 1433739) (lf 1433739)) (node (lf 9076653868811560468630) (lf 1035927976699150390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 12986944728738600517712) (lf 1130534361105285182) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3506485)) (node (node (lf 981871590588432522) (lf 136347898544152) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 117111478853827) (lf 7822320312737077985344) (lf 117111478853827) (lf 117111478853827)) (node (lf 57731273498697) (lf 8560036937906308562980) (lf 57731273498697) (lf 57731273498697)) (lf 3391845)) (node (node (lf 6778298403) (lf 8412697176895033917484) (lf 6778298403) (lf 6778298403)) (node (lf 6376005711) (lf 981901273039814740) (lf 6376005711) (lf 6376005711)) (lf 1007715) (lf 864785690750451723))) (node (node (node (lf 1220741) (lf 119855223881735) (lf 1220741) (lf 1220741)) (node (lf 16040452267) (lf 1035951066443415604) (lf 16040452267) (lf 16040452267)) (node (lf 136904298930377) (lf 1130534357749841932) (lf 136904298930377) (lf 136904298930377)) (lf 3260675)) (node (node (lf 1450129) (lf 128649974464536) (lf 1450129) (lf 1450129)) (node (lf 35738356244535) (lf 954868679756480570) (lf 35738356244535) (lf 35738356244535)) (node (lf 15369789603) (lf 693631313797922828) (lf 15369789603) (lf 15369789603)) (lf 3440961)) (node (node (lf 2214846487) (lf 7822239236948668891180) (lf 2214846487) (lf 2214846487)) (node (lf 47833655337027) (lf 1026926274868330560) (lf 47833655337027) (lf 47833655337027)) (node (lf 15638241481) (lf 999900283486847014) (lf 15638241481) (lf 15638241481)) (lf 3309935)) (node (node (lf 127005875298467) (lf 9150638997438796218412) (lf 127005875298467) (lf 127005875298467)) (node (lf 1513262256791076880) (lf 1008922873220038740) (lf 1513262256791076880) (lf 1513262256791076880)) (lf 2056419) (lf 105562444922932))) (node (node (node (lf 1638544) (lf 1117021359777448042) (lf 1638544) (lf 1638544)) (node (lf 864788446912544912) (lf 954863182198292534) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 122610245066955) (lf 1130534359092019232) (lf 122610245066955) (lf 122610245066955)) (lf 3326223)) (node (node (lf 1220629) (lf 1053952271081603096) (lf 1220629) (lf 1220629)) (node (lf 175926222913568) (lf 1008922871206674490) (lf 175926222913568) (lf 175926222913568)) (node (lf 107598678076771388835266596) (lf 7969885229540465754124) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3293515)) (node (node (lf 12819095703) (lf 1053936877918699564) (lf 12819095703) (lf 12819095703)) (node (lf 48933703852101) (lf 8634103152771341254720) (lf 48933703852101) (lf 48933703852101)) (node (lf 1126030764498763978) (lf 104465953325118) (lf 1126030764498763978) (lf 1126030764498763978)) (lf 3219847)) (node (node (lf 32438747504683) (lf 116553870164020) (lf 32438747504683) (lf 32438747504683)) (node (lf 51133264076869) (lf 1035951066443415638) (lf 51133264076869) (lf 51133264076869)) (lf 8121147479) (lf 100059450884107))) (node (node (node (lf 11611021453) (lf 100059182432280) (lf 11611021453) (lf 11611021453)) (node (lf 1499191) (lf 900819986804178998) (lf 1499191) (lf 1499191)) (node (lf 69825364451407) (lf 138000118448170) (lf 69825364451407) (lf 69825364451407)) (lf 3408169)) (node (node (lf 100615985488019) (lf 136347495612440) (lf 100615985488019) (lf 100615985488019)) (node (lf 13624713411) (lf 1117012562409111610) (lf 13624713411) (lf 13624713411)) (node (lf 135805726957799) (lf 7969885235038023893014) (lf 135805726957799) (lf 135805726957799)) (lf 3490135)) (node (node (lf 1008911880453079184) (lf 900814491930394668) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 12175328519692063694858) (lf 1117002666804428872) (lf 12175328519692063694858) (lf 12175328519692063694858)) (lf 16040943823) (lf 3489857543)) (node (node (lf 59926403964965) (lf 1053947873035026484) (lf 59926403964965) (lf 59926403964965)) (node (lf 52232775720983) (lf 8486529214475047567450) (lf 52232775720983) (lf 52232775720983)) (lf 136905775456473) (lf 125351036928011)))) (node (node (node (node (lf 1335435) (lf 1035944469373550603) (lf 1335435) (lf 1335435)) (node (lf 7449485359) (lf 125351037157428) (lf 7449485359) (lf 7449485359)) (node (lf 66526963769429) (lf 9150639028225121796196) (lf 66526963769429) (lf 66526963769429)) (lf 16779215036)) (node (node (lf 1695919) (lf 1026920777309929496) (lf 1695919) (lf 1695919)) (node (lf 136352328261814) (lf 8265123229802647207990) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101313240) (lf 138004682096720) (lf 15101313240) (lf 15101313240)) (lf 3424567)) (node (node (lf 10403094669) (lf 954857684640104492) (lf 10403094669) (lf 10403094669)) (node (lf 125908377182403) (lf 9150485886046581620800) (lf 125908377182403) (lf 125908377182403)) (node (lf 7047274569) (lf 972878685588357156) (lf 7047274569) (lf 7047274569)) (lf 3539301)) (node (node (lf 6778429477) (lf 8412724198492798189612) (lf 6778429477) (lf 6778429477)) (node (lf 7449731147) (lf 1053958868151484500) (lf 7449731147) (lf 7449731147)) (lf 811059) (lf 981879282806915083))) (node (node (node (lf 11074117765) (lf 1035951066443415563) (lf 11074117765) (lf 11074117765)) (node (lf 1450033) (lf 1035953265466703924) (lf 1450033) (lf 1450033)) (node (lf 136354006204616) (lf 1103469879702585366) (lf 136354006204616) (lf 136354006204616)) (lf 3514795)) (node (node (lf 5570207763) (lf 954868679756480536) (lf 5570207763) (lf 5570207763)) (node (lf 69823216705591) (lf 1026926274868150330) (lf 69823216705591) (lf 69823216705591)) (node (lf 15772442819) (lf 6272640659568023879692) (lf 15772442819) (lf 15772442819)) (lf 3178821)) (node (node (lf 4228112411) (lf 8412535047308448284716) (lf 4228112411) (lf 4228112411)) (node (lf 127007083520195) (lf 105561572687936) (lf 127007083520195) (lf 127007083520195)) (node (lf 1925227) (lf 8560181054193896308774) (lf 1925227) (lf 1925227)) (lf 3424627)) (node (node (lf 126456052375714) (lf 864791188308672564) (lf 126456052375714) (lf 126456052375714)) (node (lf 5839167571) (lf 1026937271729553492) (lf 5839167571) (lf 5839167571)) (lf 1859763) (lf 9328836660))) (node (node (node (lf 221195) (lf 819749693805658136) (lf 221195) (lf 221195)) (node (lf 3557187603) (lf 1026920777309962294) (lf 3557187603) (lf 3557187603)) (node (lf 1126021967331868826) (lf 1103489671851704356) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 3227927)) (node (node (lf 10182981044251920580612) (lf 981901273039798296) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 106115557105825) (lf 1117009263874179130) (lf 106115557105825) (lf 106115557105825)) (node (lf 1099004218327990436) (lf 828752501322055700) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3244369)) (node (node (lf 1318945) (lf 864785692227010604) (lf 1318945) (lf 1318945)) (node (lf 119310502125765) (lf 1035933475868033088) (lf 119310502125765) (lf 119310502125765)) (node (lf 7315742821) (lf 972886383511928902) (lf 7315742821) (lf 7315742821)) (lf 3441021)) (node (node (lf 90068884478223274941366282) (lf 125351036928052) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974726248130400632900) (lf 1035953265466703958) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8523800631) (lf 981884783653765174))) (node (node (node (lf 1155205) (lf 116553870114840) (lf 1155205) (lf 1155205)) (node (lf 11437512780695877238806) (lf 8633977046484216512566) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 123710025195679) (lf 134702926594110) (lf 123710025195679) (lf 123710025195679)) (lf 3162411)) (node (node (lf 12215107735) (lf 1117012562409111576) (lf 12215107735) (lf 12215107735)) (node (lf 14161600707) (lf 1053965465221333050) (lf 14161600707) (lf 14161600707)) (node (lf 131407143526567) (lf 6272640667264605274138) (lf 131407143526567) (lf 131407143526567)) (lf 3473755)) (node (node (lf 11208532131) (lf 8412670155297269645356) (lf 11208532131) (lf 11208532131)) (node (lf 15772246211) (lf 981894678385999944) (lf 15772246211) (lf 15772246211)) (lf 1076488969238724782) (lf 5771558923)) (node (node (lf 11068532859376786292748) (lf 109956934729780) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 103367511432038939215151174) (lf 9150621008329054142554) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 1121531563521933496) (lf 136347495383051))))) (node (node (node (node (node (lf 548869) (lf 1008911876090232843) (lf 548869) (lf 548869)) (node (lf 97318390292621) (lf 109959619084340) (lf 97318390292621) (lf 97318390292621)) (node (lf 53332287348821) (lf 8634103170363527299168) (lf 53332287348821) (lf 53332287348821)) (lf 1007723)) (node (node (lf 253959) (lf 126450682724376) (lf 253959) (lf 253959)) (node (lf 100617327796375) (lf 8265096208204882935862) (lf 100617327796375) (lf 100617327796375)) (node (lf 122610177917086) (lf 134704671424600) (lf 122610177917086) (lf 122610177917086)) (lf 3440941)) (node (node (lf 48930482233365) (lf 1117015860944044056) (lf 48930482233365) (lf 48930482233365)) (node (lf 55531042021443) (lf 1117018059967332410) (lf 55531042021443) (lf 55531042021443)) (node (lf 9076870068535266394278) (lf 765696604417376282) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 3318163)) (node (node (lf 12013854883) (lf 981879282807259180) (lf 12013854883) (lf 12013854883)) (node (lf 13557596300) (lf 9150611991234194735176) (lf 13557596300) (lf 13557596300)) (lf 15973810352) (lf 136347495104519))) (node (node (node (lf 1409392645) (lf 8456421387) (lf 1409392645) (lf 1409392645)) (node (lf 7449600047) (lf 1008926169741606964) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769417) (lf 1117021358905032810) (lf 66526963769417) (lf 66526963769417)) (lf 14093884496544365527102)) (node (node (lf 5435957261) (lf 109955995090968) (lf 5435957261) (lf 5435957261)) (node (lf 11585104751532957909018) (lf 8486529194683838267446) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6913040483) (lf 1130534363923857512) (lf 6913040483) (lf 6913040483)) (lf 3473723)) (node (node (lf 87971266199692) (lf 1035922479140732972) (lf 87971266199692) (lf 87971266199692)) (node (lf 117111478853765) (lf 8412670166292385923136) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257893) (lf 828759099599880230) (lf 15638257893) (lf 15638257893)) (lf 3359083)) (node (node (lf 125355869642914) (lf 8486529189186280128556) (lf 125355869642914) (lf 125355869642914)) (node (lf 14966972619) (lf 8634058127770183745620) (lf 14966972619) (lf 14966972619)) (lf 2007267) (lf 1035922479140667403))) (node (node (node (lf 188423) (lf 1117018059967332363) (lf 188423) (lf 188423)) (node (lf 106114751783085) (lf 1117019159478976564) (lf 106114751783085) (lf 106114751783085)) (node (lf 52232909905947) (lf 1130496975293464602) (lf 52232909905947) (lf 52232909905947)) (lf 3244301)) (node (node (lf 12013707411) (lf 1116998268757737496) (lf 12013707411) (lf 12013707411)) (node (lf 105565935550638) (lf 1008916274136809530) (lf 105565935550638) (lf 105565935550638)) (node (lf 59930430971973) (lf 7010528436916257636364) (lf 59930430971973) (lf 59930430971973)) (lf 3211591)) (node (node (lf 10805829787) (lf 900814488306401324) (lf 10805829787) (lf 10805829787)) (node (lf 126457663258823) (lf 981890280339488832) (lf 126457663258823) (lf 126457663258823)) (node (lf 109412288176133265261609002) (lf 999900283755282474) (lf 109412288176133265261609002) (lf 109412288176133265261609002)) (lf 3408249)) (node (node (lf 7046832167) (lf 1008906378532012084) (lf 7046832167) (lf 7046832167)) (node (lf 14295916691) (lf 1053958869493825620) (lf 14295916691) (lf 14295916691)) (lf 958549) (lf 125351036878859))) (node (node (node (lf 1400971) (lf 94563771711512) (lf 1400971) (lf 1400971)) (node (lf 12282388643) (lf 864791189785149494) (lf 12282388643) (lf 12282388643)) (node (lf 6510321749) (lf 1130534359360454692) (lf 6510321749) (lf 6510321749)) (lf 3293467)) (node (node (lf 1237015) (lf 1117009263874179096) (lf 1237015) (lf 1237015)) (node (lf 869298094524989600) (lf 126450683002938) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 57731273252903) (lf 6125039690877872898070) (lf 57731273252903) (lf 57731273252903)) (lf 3473749)) (node (node (lf 12953329823) (lf 8633941012189639344172) (lf 12953329823) (lf 12953329823)) (node (lf 14564270277) (lf 8412670170690432434248) (lf 14564270277) (lf 14564270277)) (node (lf 61030076833871) (lf 999917876880851032) (lf 61030076833871) (lf 61030076833871)) (lf 3383707)) (node (node (lf 1053937981860438154) (lf 900825483422728244) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 119311307530437) (lf 126452293746774) (lf 119311307530437) (lf 119311307530437)) (lf 16712130743) (lf 105557411708939)))) (node (node (node (node (lf 548883) (lf 1116998268757737483) (lf 548883) (lf 548883)) (node (lf 103915728511117) (lf 1026937269984591924) (lf 103915728511117) (lf 103915728511117)) (node (lf 53332287348809) (lf 9150621011627589025888) (lf 53332287348809) (lf 53332287348809)) (lf 2056411)) (node (node (lf 1433745) (lf 100059450884120) (lf 1433745) (lf 1433745)) (node (lf 9076653869361651925142) (lf 954863185017077814) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 53332689952801) (lf 138004280049768) (lf 53332689952801) (lf 53332689952801)) (lf 3391797)) (node (node (lf 14698143899) (lf 125352782102552) (lf 14698143899) (lf 14698143899)) (node (lf 11953940559313576148996) (lf 1117021358502264890) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9076870067985174806694) (lf 828753601639006240) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3490145)) (node (node (lf 8338730055520019054755) (lf 1116987273641639980) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1695823) (lf 9150639012831959007304) (lf 1695823) (lf 1695823)) (lf 974947) (lf 819749693805658123))) (node (node (node (lf 4630683653) (lf 1053962166686400523) (lf 4630683653) (lf 4630683653)) (node (lf 16040468655) (lf 1117012562409111604) (lf 16040468655) (lf 16040468655)) (node (lf 123709622493385) (lf 134702523580428) (lf 123709622493385) (lf 123709622493385)) (lf 3219847)) (node (node (lf 1187981) (lf 123151745237016) (lf 1187981) (lf 1187981)) (node (lf 1581245) (lf 1035927978309894198) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 5903651734897633214476) (lf 15504023779) (lf 15504023779)) (lf 3350935)) (node (node (lf 103364831641740) (lf 819749694074175532) (lf 103364831641740) (lf 103364831641740)) (node (lf 15369543813) (lf 954868682575216704) (lf 15369543813) (lf 15369543813)) (node (lf 15638257865) (lf 909828290939273254) (lf 15638257865) (lf 15638257865)) (lf 3539307)) (node (node (lf 1368103) (lf 8634112148975479734316) (lf 1368103) (lf 1368103)) (node (lf 16040845519) (lf 8486511196778003169364) (lf 16040845519) (lf 16040845519)) (lf 2023651) (lf 3892740107))) (node (node (node (lf 13422952580) (lf 1117019160754192486) (lf 13422952580) (lf 13422952580)) (node (lf 12953460909) (lf 136347898544180) (lf 12953460909) (lf 12953460909)) (node (lf 104576584825608357357895706) (lf 1103472079396962336) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3244303)) (node (node (lf 14161207443) (lf 981894675969933336) (lf 14161207443) (lf 14161207443)) (node (lf 1581121) (lf 109959619084346) (lf 1581121) (lf 1581121)) (node (lf 107598678076773038304280644) (lf 7305766414088694906892) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3162443)) (node (node (lf 10671579287) (lf 1008900880973905964) (lf 10671579287) (lf 10671579287)) (node (lf 48933166964805) (lf 9150593972437638709312) (lf 48933166964805) (lf 48933166964805)) (node (lf 131407411962027) (lf 891813893100847152) (lf 131407411962027) (lf 131407411962027)) (lf 3506553)) (node (node (lf 162734700625958) (lf 100064014286900) (lf 162734700625958) (lf 162734700625958)) (node (lf 1744981) (lf 1117012562409111638) (lf 1744981) (lf 1744981)) (lf 2007253) (lf 8456142855))) (node (node (node (lf 1206973497100812292) (lf 1035922479140667416) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 1387172460461703188) (lf 8486367065097252634678) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 69825498701911) (lf 134702523826218) (lf 69825498701911) (lf 69825498701911)) (lf 3260711)) (node (node (lf 84022336846697872777953286) (lf 125351037157400) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 5570601027) (lf 1026940568519524410) (lf 5570601027) (lf 5570601027)) (node (lf 108203214755541699262988326) (lf 972878684648833046) (lf 108203214755541699262988326) (lf 108203214755541699262988326)) (lf 3408215)) (node (node (lf 15100813457) (lf 8043681230626878980140) (lf 15100813457) (lf 15100813457)) (node (lf 1663051) (lf 1008916274136924232) (lf 1663051) (lf 1663051)) (node (lf 13503516619794991923246) (lf 1071984267011932264) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3506559)) (node (node (lf 26941055131685) (lf 1008911876090232884) (lf 26941055131685) (lf 26941055131685)) (node (lf 1098995421161226388) (lf 8634085152666482901082) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1693419988264583272) (lf 119852807700491)))) (node (node (node (node (lf 1335429) (lf 1117002666804314123) (lf 1335429) (lf 1335429)) (node (lf 846773498580074636) (lf 116556688949300) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 48934106505241) (lf 1117015861346893920) (lf 48934106505241) (lf 48934106505241)) (lf 1711434936395595868)) (node (node (lf 1695883) (lf 100061329932312) (lf 1695883) (lf 1695883)) (node (lf 136902151184567) (lf 1053942375477067830) (lf 136902151184567) (lf 136902151184567)) (node (lf 12986944728738600517664) (lf 1130534361507938372) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3522869)) (node (node (lf 10805797013) (lf 819749693805723692) (lf 10805797013) (lf 10805797013)) (node (lf 125907571876035) (lf 900825484362317888) (lf 125907571876035) (lf 125907571876035)) (node (lf 7047274597) (lf 828755800930730020) (lf 7047274597) (lf 7047274597)) (lf 3424613)) (node (node (lf 55528894275619) (lf 8634058105779951190060) (lf 55528894275619) (lf 55528894275619)) (node (lf 7449747535) (lf 1008922871206690900) (lf 7449747535) (lf 7449747535)) (lf 1007699) (lf 954857684640038923))) (node (node (node (lf 1351813) (lf 119855223881739) (lf 1351813) (lf 1351813)) (node (lf 12819226791) (lf 1053965465221333044) (lf 12819226791) (lf 12819226791)) (node (lf 1117015867454554312) (lf 1130493676355878932) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3350935)) (node (node (lf 11879587985) (lf 136347495383064) (lf 11879587985) (lf 11879587985)) (node (lf 35738356244511) (lf 105558888153146) (lf 35738356244511) (lf 35738356244511)) (node (lf 15772475619) (lf 8191048000041778364428) (lf 15772475619) (lf 15772475619)) (lf 3506497)) (node (node (lf 4228128799) (lf 819749695953223724) (lf 4228128799) (lf 4228128799)) (node (lf 56630687899719) (lf 1035933474257289280) (lf 56630687899719) (lf 56630687899719)) (node (lf 136904835899593) (lf 1044936279760633894) (lf 136904835899593) (lf 136904835899593)) (lf 3482023)) (node (node (lf 127005875364007) (lf 1053936879261270060) (lf 127005875364007) (lf 127005875364007)) (node (lf 12396644407632502259728) (lf 8486529211176512684116) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2056403) (lf 109955995041803))) (node (node (node (lf 13422952580) (lf 128651317035019) (lf 13422952580) (lf 13422952580)) (node (lf 1466419) (lf 100061329965110) (lf 1466419) (lf 1466419)) (node (lf 122610245001371) (lf 1103475378200330276) (lf 122610245001371) (lf 122610245001371)) (lf 3227925)) (node (node (lf 46732801155093) (lf 1117002666804314136) (lf 46732801155093) (lf 46732801155093)) (node (lf 106115691389105) (lf 1026937269984591930) (lf 106115691389105) (lf 106115691389105)) (node (lf 107598678076773038304034852) (lf 8191246158425383026700) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3342667)) (node (node (lf 14966579351) (lf 1116987273641410604) (lf 14966579351) (lf 14966579351)) (node (lf 57729796874309) (lf 9150611986836148224064) (lf 57729796874309) (lf 57729796874309)) (node (lf 1126030764498763946) (lf 972881985465417790) (lf 1126030764498763946) (lf 1126030764498763946)) (lf 3375485)) (node (node (lf 58827831877675) (lf 5771837492) (lf 58827831877675) (lf 58827831877675)) (node (lf 51133264076821) (lf 1053965465221333078) (lf 51133264076821) (lf 51133264076821)) (lf 8121147447) (lf 864791188308672523))) (node (node (node (lf 1187981) (lf 3892740120) (lf 1187981) (lf 1187981)) (node (lf 34638307581975) (lf 8043681236124437119030) (lf 34638307581975) (lf 34638307581975)) (node (lf 105784551419033653416149022) (lf 1130525563669954602) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3424553)) (node (node (lf 100066162565266) (lf 8456421400) (lf 100066162565266) (lf 100066162565266)) (node (lf 14161584323) (lf 119855223881786) (lf 14161584323) (lf 14161584323)) (node (lf 131407277777095) (lf 8560181045397803286550) (lf 131407277777095) (lf 131407277777095)) (lf 3359067)) (node (node (lf 2885984291) (lf 954857684774584364) (lf 2885984291) (lf 2885984291)) (node (lf 14698537163) (lf 109959619199048) (lf 14698537163) (lf 14698537163)) (lf 16040943791) (lf 3489857547)) (node (node (lf 26941055082509) (lf 1116998268757737524) (lf 26941055082509) (lf 26941055082509)) (node (lf 48934106488855) (lf 8634103167064992415834) (lf 48934106488855) (lf 48934106488855)) (lf 136905775325369) (lf 125353654517818)))) (node (node (node (node (lf 1335443) (lf 119852807929867) (lf 1335443) (lf 1335443)) (node (lf 3154468903) (lf 126450683002932) (lf 3154468903) (lf 3154468903)) (node (lf 53332287332377) (lf 1053967665586847844) (lf 53332287332377) (lf 53332287332377)) (lf 69826438225983)) (node (node (lf 927837191354318986) (lf 1053942375476805656) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 16644513974) (lf 8412697182392592056374) (lf 16644513974) (lf 16644513974)) (node (lf 123709958062240) (lf 1130525566756962392) (lf 123709958062240) (lf 123709958062240)) (lf 3522871)) (node (node (lf 12684845197) (lf 94563771777068) (lf 12684845197) (lf 12684845197)) (node (lf 14295834821) (lf 900825487046672448) (lf 14295834821) (lf 14295834821)) (node (lf 66527500738633) (lf 1044936279626416164) (lf 66527500738633) (lf 66527500738633)) (lf 3359079)) (node (node (lf 55528894341157) (lf 8486511174787770613804) (lf 55528894341157) (lf 55528894341157)) (node (lf 6375989319) (lf 1117009263874195540) (lf 6375989319) (lf 6375989319)) (lf 679987) (lf 1008900880973791239))) (node (node (node (lf 13221601413) (lf 1053965465221333003) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622125) (lf 1053967664244621364) (lf 35737416622125) (lf 35737416622125)) (node (lf 136354476007624) (lf 1130496975025029142) (lf 136354476007624) (lf 136354476007624)) (lf 3547567)) (node (node (lf 1812127763) (lf 105558888153112) (lf 1812127763) (lf 1812127763)) (node (lf 69823216705567) (lf 1035933474257109050) (lf 69823216705567) (lf 69823216705567)) (node (lf 15772442787) (lf 828753600296828940) (lf 15772442787) (lf 15772442787)) (lf 3195205)) (node (node (lf 6375596059) (lf 8486322023603420708908) (lf 6375596059) (lf 6375596059)) (node (lf 127007486189767) (lf 8265123235300205346880) (lf 127007486189767) (lf 127007486189767)) (node (lf 61030211084331) (lf 8560262118987189125158) (lf 61030211084331) (lf 61030211084331)) (lf 3506547)) (node (node (lf 126456052433063) (lf 900819985864507444) (lf 126456052433063) (lf 126456052433063)) (node (lf 6107603027) (lf 8634112170965712289876) (lf 6107603027) (lf 6107603027)) (lf 1728691) (lf 119852807651339))) (node (node (node (lf 352267) (lf 94561892663320) (lf 352267) (lf 352267)) (node (lf 3959873587) (lf 1035927976698921014) (lf 3959873587) (lf 3959873587)) (node (lf 1126021967331803290) (lf 1103490771363348516) (lf 1126021967331803290) (lf 1126021967331803290)) (lf 3277079)) (node (node (lf 10182981059645083369476) (lf 1008922871206674456) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 106115288670369) (lf 116556688949306) (lf 106115288670369) (lf 106115288670369)) (node (lf 1099005867796758692) (lf 828753600833699860) (lf 1099005867796758692) (lf 1099005867796758692)) (lf 3342673)) (node (node (lf 53328528744465) (lf 8043645201829859950636) (lf 53328528744465) (lf 53328528744465)) (node (lf 13490512069) (lf 9150639008433912496192) (lf 13490512069) (lf 13490512069)) (node (lf 7315742765) (lf 1044943977549987910) (lf 7315742765) (lf 7315742765)) (lf 3473789)) (node (node (lf 129204361732267) (lf 126450682773556) (lf 129204361732267) (lf 129204361732267)) (node (lf 102762974726248130400632852) (lf 1117018059967332438) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 7986798679) (lf 1026920777309929483))) (node (node (node (lf 1417357) (lf 5771788312) (lf 1417357) (lf 1417357)) (node (lf 101717107957927) (lf 9150485880549023481910) (lf 101717107957927) (lf 101717107957927)) (node (lf 123160269373646) (lf 138001461477438) (lf 123160269373646) (lf 123160269373646)) (lf 3195179)) (node (node (lf 100066162565266) (lf 119855223881752) (lf 100066162565266) (lf 100066162565266)) (node (lf 15235342531) (lf 1117015860944044090) (lf 15235342531) (lf 15235342531)) (node (lf 127008828350631) (lf 828753601236353050) (lf 127008828350631) (lf 127008828350631)) (lf 3490139)) (node (node (lf 11476967587) (lf 8486457131592242069548) (lf 11476967587) (lf 11476967587)) (node (lf 15772377291) (lf 8412724213885960978504) (lf 15772377291) (lf 15772377291)) (lf 16040927409) (lf 119852807421963)) (node (node (lf 11068532857727317475340) (lf 981894675969933364) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 103367511432038939215151126) (lf 1035947769519194202) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1121531563521802424) (lf 8456192011))))) (node (node (node (node (node (lf 155659) (lf 1026926274868150283) (lf 155659) (lf 155659)) (node (lf 103915460059301) (lf 116554004594740) (lf 103915460059301) (lf 103915460059301)) (node (lf 48934106603593) (lf 9150612004428334268512) (lf 48934106603593) (lf 48934106603593)) (lf 1007707)) (node (node (lf 81605370723245044590002182) (lf 128649974415384) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 105015642742935) (lf 8412670160794827784246) (lf 105015642742935) (lf 105015642742935)) (node (lf 1843297) (lf 138003206307928) (lf 1843297) (lf 1843297)) (lf 3457325)) (node (node (lf 10330573015638421454868) (lf 123153758814232) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 55531042054213) (lf 125352782102586) (lf 55531042054213) (lf 55531042054213)) (node (lf 8781695141208057757862) (lf 8191120065332397817882) (lf 8781695141208057757862) (lf 8781695141208057757862)) (lf 3375457)) (node (node (lf 15235080355) (lf 1008900880974135340) (lf 15235080355) (lf 15235080355)) (node (lf 1654924) (lf 1026930674659786824) (lf 1654924) (lf 1654924)) (lf 1900720) (lf 136348770959384))) (node (node (node (lf 2483134469) (lf 1008926169741606923) (lf 2483134469) (lf 2483134469)) (node (lf 11879702699) (lf 1026940568519524404) (lf 11879702699) (lf 11879702699)) (node (lf 53332287234073) (lf 138004682154094) (lf 53332287234073) (lf 53332287234073)) (lf 3162371)) (node (node (lf 3288604689) (lf 116553870163992) (lf 3288604689) (lf 3288604689)) (node (lf 11585104751532957843482) (lf 8634103147273783115830) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 7181475939) (lf 6272568601973985820684) (lf 7181475939) (lf 7181475939)) (lf 3506491)) (node (node (lf 103364831690900) (lf 1053936877918650412) (lf 103364831690900) (lf 103364831690900)) (node (lf 125907571875973) (lf 8486457142587358347328) (lf 125907571875973) (lf 125907571875973)) (node (lf 136904835916005) (lf 855785095410728998) (lf 136904835916005) (lf 136904835916005)) (lf 3391851)) (node (node (lf 1026915284114751620) (lf 8634103141776224976940) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 16040714443) (lf 9150566961834990714964) (lf 16040714443) (lf 16040714443)) (lf 2007251) (lf 1116987273641295883))) (node (node (node (lf 319495) (lf 125352782102539) (lf 319495) (lf 319495)) (node (lf 11879702701) (lf 126452293746740) (lf 11879702701) (lf 11879702701)) (node (lf 52232909840411) (lf 1130512368456482842) (lf 52232909840411) (lf 52232909840411)) (lf 3326221)) (node (node (lf 14161191059) (lf 105561572507672) (lf 14161191059) (lf 14161191059)) (node (lf 105565935550622) (lf 1026930672914726970) (lf 105565935550622) (lf 105565935550622)) (node (lf 59930430971941) (lf 7305676342096147333132) (lf 59930430971941) (lf 59930430971941)) (lf 3227975)) (node (node (lf 10805829783) (lf 954857684640153644) (lf 10805829783) (lf 10805829783)) (node (lf 126457663250626) (lf 8412724209487914467392) (lf 126457663250626) (lf 126457663250626)) (node (lf 109412288176133265261412394) (lf 1044936280029069354) (lf 109412288176133265261412394) (lf 109412288176133265261412394)) (lf 3424633)) (node (node (lf 7046832165) (lf 1026920777309929524) (lf 7046832165) (lf 7046832165)) (node (lf 14698569923) (lf 1117009264277127252) (lf 14698569923) (lf 14698569923)) (lf 958517) (lf 126450682724363))) (node (node (node (lf 1663115) (lf 981879282806915096) (lf 1663115) (lf 1663115)) (node (lf 12282388627) (lf 8043645207327418089526) (lf 12282388627) (lf 12282388627)) (node (lf 1826911) (lf 134702523793446) (lf 1826911) (lf 1826911)) (lf 3178785)) (node (node (lf 30238247673875) (lf 116556688949272) (lf 30238247673875) (lf 30238247673875)) (node (lf 1597507) (lf 136347495612474) (lf 1597507) (lf 1597507)) (node (lf 61029808136231) (lf 8560027923010472411158) (lf 61029808136231) (lf 61029808136231)) (lf 3490133)) (node (node (lf 15100813471) (lf 9150449846254446313516) (lf 15100813471) (lf 15100813471)) (node (lf 15638012101) (lf 9150539933640156676168) (lf 15638012101) (lf 15638012101)) (node (lf 69826438324271) (lf 1044953873154637912) (lf 69826438324271) (lf 69826438324271)) (lf 3408255)) (node (node (lf 1053936882281627786) (lf 954868679756480564) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 119311307530389) (lf 128651317035094) (lf 119311307530389) (lf 119311307530389)) (lf 16577781943) (lf 109955995090955)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561572507659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 846773498580123812) (lf 1035944469373550644) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 66526963769431) (lf 1035951068054077536) (lf 66526963769431) (lf 66526963769431)) (lf 1007725)) (node (node (lf 1695889) (lf 864791188308672536) (lf 1695889) (lf 1695889)) (node (lf 9076626847213796245654) (lf 981884780365398070) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332555800609) (lf 138004682702958) (lf 53332555800609) (lf 53332555800609)) (lf 3424565)) (node (node (lf 14698111123) (lf 1117019159478976536) (lf 14698111123) (lf 14698111123)) (node (lf 11953940565910847266820) (lf 128651317035066) (lf 11953940565910847266820) (lf 11953940565910847266820)) (node (lf 1908841) (lf 972878685319921696) (lf 1908841) (lf 1908841)) (lf 3514795)) (node (node (lf 1351717) (lf 94566456410156) (lf 1351717) (lf 1351717)) (node (lf 5436465227) (lf 1053952272424058952) (lf 5436465227) (lf 5436465227)) (lf 974931) (lf 94561892663303))) (node (node (node (lf 4630814725) (lf 1117012562409111559) (lf 4630814725) (lf 4630814725)) (node (lf 11745452199) (lf 119855223881780) (lf 11745452199) (lf 11745452199)) (node (lf 136904298930389) (lf 1130514566540247052) (lf 136904298930389) (lf 136904298930389)) (lf 3227907)) (node (node (lf 11879456909) (lf 125351036928024) (lf 11879456909) (lf 11879456909)) (node (lf 1548461) (lf 1053942376819408950) (lf 1548461) (lf 1548461)) (node (lf 15772459235) (lf 6272586616372495335436) (lf 15772459235) (lf 15772459235)) (lf 3375425)) (node (node (lf 1302559) (lf 7084369473998944649260) (lf 1302559) (lf 1302559)) (node (lf 8412670170696942895236) (lf 981890277923536960) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 136904835915977) (lf 101166210482214) (lf 136904835915977) (lf 136904835915977)) (lf 3244399)) (node (node (lf 6912663591) (lf 9150620983040286703660) (lf 6912663591) (lf 6912663591)) (node (lf 12396644407632502259728) (lf 8634085149367948017748) (lf 12396644407632502259728) (lf 12396644407632502259728)) (lf 2023635) (lf 9328607284))) (node (node (node (lf 13422952580) (lf 126452293746699) (lf 13422952580) (lf 13422952580)) (node (lf 11879686289) (lf 864791188308705334) (lf 11879686289) (lf 11879686289)) (node (lf 104576584816600607743361050) (lf 1130496975696117792) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (lf 3260687)) (node (node (lf 12013756563) (lf 1008916274136809496) (lf 12013756563) (lf 12013756563)) (node (lf 175926223028272) (lf 116554004594746) (lf 175926223028272) (lf 175926223028272)) (node (lf 107598678076773038304280612) (lf 8191210129628363997196) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3195211)) (node (node (lf 12819095707) (lf 1026915279751823404) (lf 12819095707) (lf 12819095707)) (node (lf 48933703852103) (lf 1008911878103760960) (lf 48933703852103) (lf 48933703852103)) (node (lf 131407411765419) (lf 972878686393663536) (lf 131407411765419) (lf 131407411765419)) (lf 3539321)) (node (node (lf 162734700625956) (lf 105557411708980) (lf 162734700625956) (lf 162734700625956)) (node (lf 48933972369429) (lf 119855223881814) (lf 48933972369429) (lf 48933972369429)) (lf 8523817079) (lf 8456142859))) (node (node (node (lf 1206988890464952330) (lf 1053936877918584856) (lf 1206988890464952330) (lf 1206988890464952330)) (node (lf 11363716796102272647188) (lf 8633941017687197483062) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 69825498701903) (lf 1130512369530224682) (lf 69825498701903) (lf 69825498701903)) (lf 3326247)) (node (node (lf 84023517438318590189256710) (lf 126450683002904) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 5033746499) (lf 1035947767908483130) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777123) (lf 1044936278686892054) (lf 131407277777123) (lf 131407277777123)) (lf 3424599)) (node (node (lf 15101075617) (lf 8412616112101741101100) (lf 15101075617) (lf 15101075617)) (node (lf 12175256455500754599946) (lf 1026930672914841672) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503584176538181550126) (lf 7969903275824812474438) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 3539327)) (node (node (lf 26941055131661) (lf 1026926274868150324) (lf 26941055131661) (lf 26941055131661)) (node (lf 1098997070629994644) (lf 9150593986731289870426) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1693419988264583256) (lf 123154631229498)))) (node (node (node (node (lf 1597573) (lf 116554004594699) (lf 1597573) (lf 1597573)) (node (lf 3288719403) (lf 119852807929908) (lf 3288719403) (lf 3288719403)) (node (lf 66526426882073) (lf 9150621013826612281444) (lf 66526426882073) (lf 66526426882073)) (lf 2056381)) (node (node (lf 1433759) (lf 981884780365135896) (lf 1433759) (lf 1433759)) (node (lf 12886417590) (lf 1116992771199778870) (lf 12886417590) (lf 12886417590)) (node (lf 12986944727638820388896) (lf 1130534361642156102) (lf 12986944727638820388896) (lf 12986944727638820388896)) (lf 3359031)) (node (node (lf 10805797005) (lf 94561892728876) (lf 10805797005) (lf 10805797005)) (node (lf 14295802051) (lf 8265042170506912530496) (lf 14295802051) (lf 14295802051)) (node (lf 66527500755017) (lf 828759099465662500) (lf 66527500755017) (lf 66527500755017)) (lf 3457381)) (node (node (lf 3557138469) (lf 9150566939844758159404) (lf 3557138469) (lf 3557138469)) (node (lf 5302214727) (lf 1026937269984608340) (lf 5302214727) (lf 5302214727)) (lf 1007667) (lf 94563771711499))) (node (node (node (lf 1613957) (lf 119856096591962) (lf 1613957) (lf 1613957)) (node (lf 16040452263) (lf 1117015860944044084) (lf 16040452263) (lf 16040452263)) (node (lf 123159866671304) (lf 134702523645972) (lf 123159866671304) (lf 123159866671304)) (lf 3416479)) (node (node (lf 1204243) (lf 8456192024) (lf 1204243) (lf 1204243)) (node (lf 69823350956091) (lf 981890277923356730) (lf 69823350956091) (lf 69823350956091)) (node (lf 15504007363) (lf 8781343810401557757964) (lf 15504007363) (lf 15504007363)) (lf 3522881)) (node (node (lf 6375612447) (lf 8043600165833586163756) (lf 6375612447) (lf 6375612447)) (node (lf 98530627489893313900199942) (lf 1053947873035206720) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16712016073) (lf 1071957877524906022) (lf 16712016073) (lf 16712016073)) (lf 3359091)) (node (node (lf 100067236438178) (lf 1116987274044571692) (lf 100067236438178) (lf 100067236438178)) (node (lf 1513262256791027728) (lf 8634103163766457532500) (lf 1513262256791027728) (lf 1513262256791027728)) (lf 2056371) (lf 116553870114827))) (node (node (node (lf 1138699) (lf 136347898544139) (lf 1138699) (lf 1138699)) (node (lf 3691421747) (lf 981884780365168694) (lf 3691421747) (lf 3691421747)) (node (lf 120410684874907) (lf 1130496975964553252) (lf 120410684874907) (lf 120410684874907)) (lf 3277077)) (node (node (lf 46732801122309) (lf 109959619084312) (lf 46732801122309) (lf 46732801122309)) (node (lf 106115691389089) (lf 1035944469373550650) (lf 106115691389089) (lf 106115691389089)) (node (lf 1099005867797004484) (lf 8781541968785162420236) (lf 1099005867797004484) (lf 1099005867797004484)) (lf 3178833)) (node (node (lf 14966841503) (lf 94566456180780) (lf 14966841503) (lf 14966841503)) (node (lf 57730333810761) (lf 1026926276613275712) (lf 57730333810761) (lf 57730333810761)) (node (lf 1126030764498567338) (lf 999903583229689918) (lf 1126030764498567338) (lf 1126030764498567338)) (lf 3391869)) (node (node (lf 58827831894059) (lf 119852807700532) (lf 58827831894059) (lf 58827831894059)) (node (lf 48933972254741) (lf 1117015860944044118) (lf 48933972254741) (lf 48933972254741)) (lf 8523800679) (lf 954863182198259723))) (node (node (node (lf 11611021453) (lf 105557411659800) (lf 11611021453) (lf 11611021453)) (node (lf 11437512784544503578662) (lf 8265042165009354391606) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 105785658223678075989245982) (lf 1130534359763107882) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3457321)) (node (node (lf 10604437650) (lf 1008926169741606936) (lf 10604437650) (lf 10604437650)) (node (lf 15235326147) (lf 1026943867054456890) (lf 15235326147) (lf 15235326147)) (node (lf 131407277777063) (lf 6125039693076896153626) (lf 131407277777063) (lf 131407277777063)) (lf 3391835)) (node (node (lf 2886000675) (lf 8043735273822407524396) (lf 2886000675) (lf 2886000675)) (node (lf 15772278987) (lf 8265123239698251857992) (lf 15772278987) (lf 15772278987)) (lf 16040911055) (lf 9328558104)) (node (node (lf 11068262641749675245580) (lf 105561572507700) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 52232641470487) (lf 9150612001129799385178) (lf 52232641470487) (lf 52232641470487)) (lf 136904835801273) (lf 126450682773515)))) (node (node (node (node (lf 1597587) (lf 123151745466379) (lf 1597587) (lf 1597587)) (node (lf 4228243499) (lf 128649974693940) (lf 4228243499) (lf 4228243499)) (node (lf 66526426865737) (lf 1117018060370149476) (lf 66526426865737) (lf 66526426865737)) (lf 14093884496544902529118)) (node (node (lf 1187857) (lf 1116992771199516696) (lf 1187857) (lf 1187857)) (node (lf 136352328261814) (lf 8412724203990356328502) (lf 136352328261814) (lf 136352328261814)) (node (lf 15101313184) (lf 1130534362850115672) (lf 15101313184) (lf 15101313184)) (lf 3359035)) (node (node (lf 10805747853) (lf 981879282806980652) (lf 10805747853) (lf 10805747853)) (node (lf 15369576645) (lf 954868679890862144) (lf 15369576645) (lf 15369576645)) (node (lf 8121032805) (lf 1071957877390688292) (lf 8121032805) (lf 8121032805)) (lf 3408231)) (node (node (lf 125905692565667) (lf 8634085127377715462188) (lf 125905692565667) (lf 125905692565667)) (node (lf 7449731143) (lf 116556688965716) (lf 7449731143) (lf 7449731143)) (lf 111830139851395718072385586) (lf 1008900880973791243))) (node (node (node (lf 11074183301) (lf 1117015860944044043) (lf 11074183301) (lf 11074183301)) (node (lf 4362477613) (lf 1117018059967332404) (lf 4362477613) (lf 4362477613)) (node (lf 1117015867454554312) (lf 134702523662358) (lf 1117015867454554312) (lf 1117015867454554312)) (lf 3383707)) (node (node (lf 5570224147) (lf 981890277923356696) (lf 5570224147) (lf 5570224147)) (node (lf 96111964126363120197550110) (lf 1116998268757737530) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1876069) (lf 7010510422517748121612) (lf 1876069) (lf 1876069)) (lf 3227973)) (node (node (lf 4228112407) (lf 8633895976193365557292) (lf 4228112407) (lf 4228112407)) (node (lf 113263121064130) (lf 8412697187890150195264) (lf 113263121064130) (lf 113263121064130)) (node (lf 59930565173291) (lf 8560289140584953397286) (lf 59930565173291) (lf 59930565173291)) (lf 3539315)) (node (node (lf 1035927981531652258) (lf 954863182198259764) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 6107619411) (lf 9150621005030519259220) (lf 6107619411) (lf 6107619411)) (lf 9224480056518695862450) (lf 123151745187847))) (node (node (node (lf 614411) (lf 864785690750451736) (lf 614411) (lf 614411)) (node (lf 3691405347) (lf 1053942375476838454) (lf 3691405347) (lf 3691405347)) (node (lf 1126020317460381850) (lf 134701180911652) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3408153)) (node (node (lf 14295408787) (lf 1026937269984591896) (lf 14295408787) (lf 14295408787)) (node (lf 869299194305118384) (lf 119852807929914) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1892455) (lf 972878684514615316) (lf 1892455) (lf 1892455)) (lf 3375445)) (node (node (lf 53330676293657) (lf 8265006130714777223212) (lf 53330676293657) (lf 53330676293657)) (node (lf 14564270279) (lf 1116998269160849472) (lf 14564270279) (lf 14564270279)) (node (lf 7315693613) (lf 1071965575314260038) (lf 7315693613) (lf 7315693613)) (lf 3506557)) (node (node (lf 129204227498147) (lf 128649974464564) (lf 129204227498147) (lf 129204227498147)) (node (lf 102762974708232082422267924) (lf 125352782102614) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 7986798647) (lf 1035927976698888203))) (node (node (node (lf 253969) (lf 119852807651352) (lf 253969) (lf 253969)) (node (lf 105015777091751) (lf 900819989488533558) (lf 105015777091751) (lf 105015777091751)) (node (lf 123160269373598) (lf 134703329247300) (lf 123160269373598) (lf 123160269373598)) (lf 3244331)) (node (node (lf 18143619768341) (lf 1026943867054456856) (lf 18143619768341) (lf 18143619768341)) (node (lf 14161633475) (lf 123153758814266) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 6494019610548032061466) (lf 135805726941351) (lf 135805726941351)) (lf 3539291)) (node (node (lf 12013838499) (lf 8634031084182186917932) (lf 12013838499) (lf 12013838499)) (node (lf 8634058124478159274122) (lf 9150593976835685220424) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1949928) (lf 123154631229464)) (node (node (lf 11068532859376786243596) (lf 1008916274136809524) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 103367511405016791359471638) (lf 9150639022727563657306) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 1121530463204868280) (lf 954868679756480519))))) (node (node (node (node (node (lf 286731) (lf 1035933474257109003) (lf 286731) (lf 286731)) (node (lf 103915460059277) (lf 981901273039798324) (lf 103915460059277) (lf 103915460059277)) (node (lf 66526426882133) (lf 1026943868799320160) (lf 66526426882133) (lf 66526426882133)) (lf 1007675)) (node (node (lf 1187979) (lf 136347495333912) (lf 1187979) (lf 1187979)) (node (lf 7010591510958326464662) (lf 8634031089679745056822) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332690051161) (lf 134705074077790) (lf 53332690051161) (lf 53332690051161)) (lf 3522861)) (node (node (lf 1269787) (lf 1035953265466703896) (lf 1269787) (lf 1269787)) (node (lf 55531042021381) (lf 1117019159478976570) (lf 55531042021381) (lf 55531042021381)) (node (lf 9076843046387410583718) (lf 972878684917268506) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 3408225)) (node (node (lf 12013887651) (lf 1026915279752052780) (lf 12013887651) (lf 12013887651)) (node (lf 13557596300) (lf 9150620998433449492552) (lf 13557596300) (lf 13557596300)) (lf 958563) (lf 8455913483))) (node (node (node (lf 4630618117) (lf 1026940568519524363) (lf 4630618117) (lf 4630618117)) (node (lf 11879702695) (lf 1035947767908483124) (lf 11879702695) (lf 11879702695)) (node (lf 66526963769369) (lf 1103472078054785036) (lf 66526963769369) (lf 66526963769369)) (lf 3187075)) (node (node (lf 5436088337) (lf 5771837464) (lf 5436088337) (lf 5436088337)) (node (lf 11585104749883086422042) (lf 1026920779055136822) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6778806307) (lf 7010438364923710062604) (lf 6778806307) (lf 6778806307)) (lf 3522875)) (node (node (lf 103364831690892) (lf 1116987273641361452) (lf 103364831690892) (lf 103364831690892)) (node (lf 15369674949) (lf 8634031095177303195712) (lf 15369674949) (lf 15369674949)) (node (lf 128108608659657) (lf 882806693175001126) (lf 128108608659657) (lf 128108608659657)) (lf 3441003)) (node (node (lf 125355399856260) (lf 9150611975841031946284) (lf 125355399856260) (lf 125355399856260)) (node (lf 14966972615) (lf 981901275455766612) (lf 14966972615) (lf 14966972615)) (lf 2007219) (lf 94566456066059))) (node (node (node (lf 581639) (lf 1053968763756265483) (lf 581639) (lf 581639)) (node (lf 12953460911) (lf 1117021358502264884) (lf 12953460911) (lf 12953460911)) (node (lf 104576584825608357357961290) (lf 1130514567479771162) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3162383)) (node (node (lf 10403111059) (lf 954873077803057176) (lf 10403111059) (lf 10403111059)) (node (lf 105565935485086) (lf 1053952271081603130) (lf 105565935485086) (lf 105565935485086)) (node (lf 57731139018789) (lf 8191120057635816423436) (lf 57731139018789) (lf 57731139018789)) (lf 3457353)) (node (node (lf 12819112095) (lf 94563771826220) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 8486511185782886891584) (lf 1646665) (lf 1646665)) (node (lf 109412288167125515646877738) (lf 8560181056392919564330) (lf 109412288167125515646877738) (lf 109412288167125515646877738)) (lf 3449251)) (node (node (lf 1333122667527847972) (lf 1053942375476805684) (lf 1333122667527847972) (lf 1333122667527847972)) (node (lf 14698569875) (lf 1008926169741606998) (lf 14698569875) (lf 14698569875)) (lf 2040053) (lf 128652189450292))) (node (node (node (lf 1155085) (lf 1008900880973791256) (lf 1155085) (lf 1155085)) (node (lf 29140480991253) (lf 8265006136212335362102) (lf 29140480991253) (lf 29140480991253)) (node (lf 53332690034775) (lf 138001058676774) (lf 53332690034775) (lf 53332690034775)) (lf 3211553)) (node (node (lf 47830836387863) (lf 119852807929880) (lf 47830836387863) (lf 47830836387863)) (node (lf 4765294659) (lf 8456421434) (lf 4765294659) (lf 4765294659)) (node (lf 108203214782563847118798918) (lf 828753600967917590) (lf 108203214782563847118798918) (lf 108203214782563847118798918)) (lf 3539285)) (node (node (lf 123708011454623) (lf 864785694911365164) (lf 123708011454623) (lf 123708011454623)) (node (lf 15638143177) (lf 954873080621727816) (lf 15638143177) (lf 15638143177)) (node (lf 69826438291535) (lf 1071975470918910040) (lf 69826438291535) (lf 69826438291535)) (lf 3441023)) (node (node (lf 1053937981793255562) (lf 105558888153140) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1098997070630109380) (lf 136347898544214) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 2039929) (lf 116553870163979)))) (node (node (node (node (lf 1138821) (lf 1035937872303685643) (lf 1138821) (lf 1138821)) (node (lf 846773498580123788) (lf 1053958868151468084) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 53332287348761) (lf 9150639026026098540640) (lf 53332287348761) (lf 53332287348761)) (lf 1007709)) (node (node (lf 1302667) (lf 900819985864507416) (lf 1302667) (lf 1302667)) (node (lf 9076653869361651826838) (lf 1008906378532274230) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 53332287299617) (lf 1130525565012131902) (lf 53332287299617) (lf 53332287299617)) (lf 3473717)) (node (node (lf 120407194820755) (lf 1117021358502264856) (lf 120407194820755) (lf 120407194820755)) (node (lf 13490495683) (lf 136347898544186) (lf 13490495683) (lf 13490495683)) (node (lf 66527500755045) (lf 828753601907441700) (lf 66527500755045) (lf 66527500755045)) (lf 3375461)) (node (node (lf 3557072931) (lf 8265123224305089069100) (lf 3557072931) (lf 3557072931)) (node (lf 5436465223) (lf 1117002667207360584) (lf 5436465223) (lf 5436465223)) (lf 974899) (lf 94561892663307))) (node (node (node (lf 1155205) (lf 1117012562409111563) (lf 1155205) (lf 1155205)) (node (lf 12819226795) (lf 1026943867054456884) (lf 12819226795) (lf 12819226795)) (node (lf 136903762026697) (lf 1130522263121756172) (lf 136903762026697) (lf 136903762026697)) (lf 3252619)) (node (node (lf 1319057) (lf 126450682773528) (lf 1319057) (lf 1319057)) (node (lf 1564735) (lf 900825483422728250) (lf 1564735) (lf 1564735)) (node (lf 15369789635) (lf 7010456379322219577356) (lf 15369789635) (lf 15369789635)) (lf 3408193)) (node (node (lf 2214846491) (lf 7379517379178834346028) (lf 2214846491) (lf 2214846491)) (node (lf 1630279) (lf 1008911876090413120) (lf 1630279) (lf 1630279)) (node (lf 16712016101) (lf 972878685722574886) (lf 16712016101) (lf 16712016101)) (lf 3285391)) (node (node (lf 88859811120685952352403462) (lf 1035922480751755308) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1513254010252492816) (lf 9150593983432754987092) (lf 1513254010252492816) (lf 1513254010252492816)) (lf 2023603) (lf 105557411659787))) (node (node (node (lf 1638532) (lf 1117021358502264843) (lf 1638532) (lf 1638532)) (node (lf 12953460881) (lf 900819985864540214) (lf 12953460881) (lf 12953460881)) (node (lf 104576584825607806998102042) (lf 134702523744288) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (lf 3293455)) (node (node (lf 14161240211) (lf 1026930672914726936) (lf 14161240211) (lf 14161240211)) (node (lf 175926223028256) (lf 981901273039798330) (lf 175926223028256) (lf 175926223028256)) (node (lf 107598678058756990325784612) (lf 8781505939988143390732) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3244363)) (node (node (lf 14966579355) (lf 1035922479140782124) (lf 14966579355) (lf 14966579355)) (node (lf 57729796874311) (lf 8486529200181396406336) (lf 57729796874311) (lf 57729796874311)) (node (lf 129207851638955) (lf 1044936280431722544) (lf 129207851638955) (lf 129207851638955)) (lf 3187075)) (node (node (lf 1400875) (lf 109955995090996) (lf 1400875) (lf 1400875)) (node (lf 51132995625029) (lf 1026943867054456918) (lf 51132995625029) (lf 51132995625029)) (lf 8121147495) (lf 9329164340))) (node (node (node (lf 9731940485) (lf 1116987273641295896) (lf 9731940485) (lf 9731940485)) (node (lf 1387172460461588500) (lf 7822320307239519846454) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 69825364451415) (lf 1130514568553513002) (lf 69825364451415) (lf 69825364451415)) (lf 3375401)) (node (node (lf 84023517546408279781031942) (lf 128649974693912) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 13356277955) (lf 1053962166686400570) (lf 13356277955) (lf 13356277955)) (node (lf 128108608643239) (lf 8560145016600784257046) (lf 128108608643239) (lf 128108608643239)) (lf 3473751)) (node (node (lf 123708011454609) (lf 9150485875051465343020) (lf 123708011454609) (lf 123708011454609)) (node (lf 12175328513094792527882) (lf 1053952271081717832) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 16040943847) (lf 94560952975371)) (node (node (lf 59926672416811) (lf 1035933474257109044) (lf 59926672416811) (lf 59926672416811)) (node (lf 52232775721031) (lf 1008926171754922074) (lf 52232775721031) (lf 52232775721031)) (lf 1693419988130267224) (lf 125351036928007)))) (node (node (node (node (lf 1204363) (lf 981901273039798283) (lf 1204363) (lf 1204363)) (node (lf 4228259887) (lf 123151745466420) (lf 4228259887) (lf 4228259887)) (node (lf 53332287332425) (lf 1035953267077333092) (lf 53332287332425) (lf 53332287332425)) (lf 2007229)) (node (node (lf 1695903) (lf 1008906378532012056) (lf 1695903) (lf 1695903)) (node (lf 136352328261814) (lf 100064014549046) (lf 136352328261814) (lf 136352328261814)) (node (lf 123710025179297) (lf 1130534361910591562) (lf 123710025179297) (lf 123710025179297)) (lf 3408183)) (node (node (lf 12684894363) (lf 864785690750517292) (lf 12684894363) (lf 12684894363)) (node (lf 15369543875) (lf 8412616123096857378880) (lf 15369543875) (lf 15369543875)) (node (lf 8121032807) (lf 891813892295540772) (lf 8121032807) (lf 8121032807)) (lf 3506533)) (node (node (lf 6778363941) (lf 981879285223211052) (lf 6778363941) (lf 6778363941)) (node (lf 6375989323) (lf 1035944469373567060) (lf 6375989323) (lf 6375989323)) (lf 811091) (lf 981879282806915079))) (node (node (node (lf 10000375941) (lf 1026943867054456843) (lf 10000375941) (lf 10000375941)) (node (lf 16040583343) (lf 123153758814260) (lf 16040583343) (lf 16040583343)) (node (lf 136354476007636) (lf 1130534358286712852) (lf 136354476007636) (lf 136354476007636)) (lf 3449251)) (node (node (lf 1543675923) (lf 900825483422728216) (lf 1543675923) (lf 1543675923)) (node (lf 69823350956087) (lf 1008911876090232890) (lf 69823350956087) (lf 69823350956087)) (node (lf 15504007331) (lf 828752500785184780) (lf 15504007331) (lf 15504007331)) (lf 3547567)) (node (node (lf 2080595991) (lf 8264961094718503436332) (lf 2080595991) (lf 2080595991)) (node (lf 98531217785703672605851654) (lf 1116998268757917760) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1117020816129425608) (lf 8560145025396877279270) (lf 1117020816129425608) (lf 1117020816129425608)) (lf 3391859)) (node (node (lf 126455515504802) (lf 100059450884148) (lf 126455515504802) (lf 126455515504802)) (node (lf 1728595) (lf 9150611997831264501844) (lf 1728595) (lf 1728595)) (lf 1859795) (lf 5771788299))) (node (node (node (lf 106507) (lf 94561490010136) (lf 106507) (lf 106507)) (node (lf 3959857203) (lf 1008906378532044854) (lf 3959857203) (lf 3959857203)) (node (lf 1126021967331868874) (lf 134702523777060) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3162391)) (node (node (lf 10182836929063844724740) (lf 116554004594712) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 106115691323553) (lf 1053958868151468090) (lf 106115691323553) (lf 106115691323553)) (node (lf 1099005867797004452) (lf 8781650055176219508748) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 3211601)) (node (node (lf 8191210140627843104918) (lf 7822284272944942678060) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12101532535098123534404) (lf 9150620994035402981440) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 1126029114627145898) (lf 1044939579503476798) (lf 1126029114627145898) (lf 1126029114627145898)) (lf 3416479)) (node (node (lf 90067113590792198824411146) (lf 123151745237044) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 51132995510293) (lf 123153758814294) (lf 51132995510293) (lf 51132995510293)) (lf 8523800663) (lf 100061329932299))) (node (node (node (lf 11610988677) (lf 109955995041816) (lf 11610988677) (lf 11610988677)) (node (lf 11437512784544503578646) (lf 8412616117599299239990) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 123710025195727) (lf 1130534360165761072) (lf 123710025195727) (lf 123710025195727)) (lf 3522857)) (node (node (lf 12215050386) (lf 1026940568519524376) (lf 12215050386) (lf 12215050386)) (node (lf 13624729795) (lf 1035951066443415610) (lf 13624729795) (lf 13624729795)) (node (lf 128108608413863) (lf 6272613645666841002010) (lf 128108608413863) (lf 128108608413863)) (lf 3440987)) (node (node (lf 3422904355) (lf 8265096202707324796972) (lf 3422904355) (lf 3422904355)) (node (lf 14698504387) (lf 9150566955237920948296) (lf 14698504387) (lf 14698504387)) (lf 16040911023) (lf 3892510731)) (node (node (lf 11068532859376786292772) (lf 954873077803057204) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 52232641372183) (lf 1026940570264436826) (lf 52232641372183) (lf 52232641372183)) (lf 1121531563521933528) (lf 128649974464523)))) (node (node (node (node (lf 1597603) (lf 126450683002891) (lf 1597603) (lf 1597603)) (node (lf 7449468971) (lf 136347495612468) (lf 7449468971) (lf 7449468971)) (node (lf 48933972287513) (lf 9150639029324633423974) (lf 48933972287513) (lf 48933972287513)) (lf 14093884496544902529086)) (node (node (lf 2214731789) (lf 100064014286872) (lf 2214731789) (lf 2214731789)) (node (lf 16644571321) (lf 9150593966940080570422) (lf 16644571321) (lf 16644571321)) (node (lf 15101264032) (lf 1130531064717836382) (lf 15101264032) (lf 15101264032)) (lf 3391803)) (node (node (lf 12684894349) (lf 1008900880973856812) (lf 12684894349) (lf 12684894349)) (node (lf 13490495621) (lf 8043735284817523802176) (lf 13490495621) (lf 13490495621)) (node (lf 7047258185) (lf 8560181053094384680996) (lf 7047258185) (lf 7047258185)) (lf 3424615)) (node (node (lf 125905692565637) (lf 9150593961442522431532) (lf 125905692565637) (lf 125905692565637)) (node (lf 7449862223) (lf 8265123246295321624660) (lf 7449862223) (lf 7449862223)) (lf 2023669) (lf 1026915279751708679))) (node (node (node (lf 13221666949) (lf 123153758814219) (lf 13221666949) (lf 13221666949)) (node (lf 35737416605713) (lf 125352782102580) (lf 35737416605713) (lf 35737416605713)) (node (lf 1794139) (lf 1130534358420930582) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 10134659219) (lf 1026926274868150296) (lf 10134659219) (lf 10134659219)) (node (lf 96114251522628260181950494) (lf 954873077803057210) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 57731139264549) (lf 8191102043237306908684) (lf 57731139264549) (lf 57731139264549)) (lf 3342661)) (node (node (lf 6375596055) (lf 819749698637578284) (lf 6375596055) (lf 6375596055)) (node (lf 1035941177416278210) (lf 8634058116775067467840) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 61030076604459) (lf 828759099868315690) (lf 61030076604459) (lf 61030076604459)) (lf 3252619)) (node (node (lf 3288653861) (lf 100061329932340) (lf 3288653861) (lf 3288653861)) (node (lf 14698586323) (lf 1035944470984310868) (lf 14698586323) (lf 14698586323)) (lf 991349) (lf 123151745187851))) (node (node (node (lf 1155211) (lf 900814488306286616) (lf 1155211) (lf 1155211)) (node (lf 3959840803) (lf 7379562420672666271798) (lf 3959840803) (lf 3959840803)) (node (lf 6510321755) (lf 1103500666968145956) (lf 6510321755) (lf 6510321755)) (lf 3195163)) (node (node (lf 14295408773) (lf 1035944469373550616) (lf 14295408773) (lf 14295408773)) (node (lf 869299194305118368) (lf 123151745466426) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 61029942616135) (lf 6125012669280108625942) (lf 61029942616135) (lf 61029942616135)) (lf 3391829)) (node (node (lf 53330676293649) (lf 8412580083304722071596) (lf 53330676293649) (lf 53330676293649)) (node (lf 15638012103) (lf 954873077937373256) (lf 15638012103) (lf 15638012103)) (node (lf 1957999) (lf 999910180299456586) (lf 1957999) (lf 1957999)) (lf 3539325)) (node (node (lf 783720904639398026) (lf 136347495383092) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 102762974726246480931749908) (lf 1053968763756265558) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 7986667575) (lf 1053942377691824182))) (node (node (node (lf 253963) (lf 123151745187864) (lf 253963) (lf 253963)) (node (lf 105015777091735) (lf 954863182332723254) (lf 105015777091735) (lf 105015777091735)) (node (lf 1008928926708908190) (lf 134703463465030) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3375405)) (node (node (lf 48929945346069) (lf 1035951066443415576) (lf 48929945346069) (lf 48929945346069)) (node (lf 15235375299) (lf 1035953265466703930) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 828755800259641370) (lf 131407143297191) (lf 131407143297191)) (lf 3211615)) (node (node (lf 15235063971) (lf 9150539918246993887276) (lf 15235063971) (lf 15235063971)) (node (lf 1654980) (lf 1008916276150272072) (lf 1654980) (lf 1654980)) (lf 15973810352) (lf 125351036649483)) (node (node (lf 97318390292645) (lf 1053952271081603124) (lf 97318390292645) (lf 97318390292645)) (node (lf 103367511432038939215052822) (lf 1117012562812010586) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (lf 2056315) (lf 105558888153099))))))
set_option maxRecDepth 524288 in
private def p25460 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x51c6508c3f189202ec0ea8c971b6632541fb89828347182c304815502a205346508c3f1892111464b8db3034632520d2c2d31919068e1fb898c810718240318082825b01946d4411382aa051c650846f08d212744c24111805e012206dc7570e49035e30585a0810708bc0f1407d9932314403e8c49026e30fc0418c8c816b068c00981a8810709fc16a82c280fb3264628812d010601fc03e8355058a182c030811102260454008801b016a031c61b8c31187e008c034863f0c86189c31786250ca6069463181990322035c06d800d01fe0c0c64e8c931be30d8c0274c99825a182c0978131189230fc356c0610b43031c08841d5989231442d080590c161824222899312920754084865f0c56192404280a719311686305860907360e5c64a8db3192d0d561aa85a10d5a01222d0c08901160b2226ac17903690d562d885a106aa1ab4027836706c61352651c46509391ab62d885a1006600d426c46358b9a187c2ffcd7f0bd10d562d485a1193a18d435685ff0bee328c4b78355193117fe31a86090a5e17fc4d84d9585de0d0231bc015003e06822ffc50d0c6a1ab464e896f136a148c4d685d5095217fc3b386370e3e139c1a68c988bff26d42ff82af0c3d1ab629886ac9b03187c31ec7610c7a1d4e3a986128d5b16c42d0831d09a918d631a86ac984b182c4d7c06102211ab63568c9d0b6216a41578c3f135e328c281860b184a0fc41f98ca1192a05541d38482984b145c4c449af987e327461286090bfe14343d089b31b0225c429389af0952173c2f587410c7a1c6c27383f31319360664e841113191e862e68d808bf70e9c24c42c58bfe0abc4d482c5134e173430f87610c7a1d042fd46ad84fa323231ac27f191917ee4d485cd184a17ac1ffc50d0af90b161ff860b132226a461285ff055e18d465086230ec21d9c31e86370dba1bb41628401085a125c4c3886912f231442eb83bd07f603f423083da858b26a415785ff058a18d431187610c7a1ab42d485a11c0e17ec64e895f04fe0b3c4348101187d18d630589910f4226a2162c635058a269a1ffc60b132226a44cc8469194205541ff809908fd0b16305899113520b14164815519421e862378986858b24e4045823318d237c42d885a90a0614b402842c3858a025416146358f4218244d2860b1322253449c89a9055e17fc2ec861f0ec218f43a987650c6a1cdc6ca82330e8230942d885a91bea268c281850d0bd5365612d86090bfe078c1648c7502aa05346508c490882110c6ca4df593520abc2ff89390bb2187c3b286350e6e253412d860b132218244d28c25095216741de89868d37172c18d83e68c7718ec34d41859bea1a720c1c183030a16f21ffc15507fe0b226e4c2ab1b91383e2e3842f0a5a17da2f6c3db0dca17b431cc6390e9538361558ded8b9618621ffc2af133211941ff89a70b7e26a42e68e050ec218f43a08dec9c1301cc1c445158b9e14542f44e058b9a37e26efcddf0d3937963a1868b8eae1a2a4b6c7450c6e1ac416646b38c4e1b541d743ff8d6610044c3894d0c0e0554157899908ca38244d4848108f6175c1d183ab0c1618843b087670c7a18dc36e86ed0e3e0ffc4b6842f10d225e470285c30772118c1ed43ff8bc6171c14985f90a1a26a41ff8de513450ffe2eb83331c160ffc2cb80e309ce13ac2b081ab134a0a342dc85509c17176c19983f88d67261c2e3894d055e26642328e0712be21a4490840f02ba171412b82cf0d5e1acc31a86390d161c2c135849301a2381422f897913220efc1f44e0982aa0b1c04c84809c0f178c2e382930bf537762e38ddc9c0b034c490417d82fa0082701c63d0d5938062ec86209bff05741674dfd859e09dc35686958ec61a526fdc5350af937e630086208d1b1a3416786370d6137de3b08df58ec61a226f9c26b02ff184c0bf868c9be306b44d14def8b7e17b26f6c987081a17b26f5c5c70c3137a607482769bcf09540d682748e731ce42ce46e18e8e1b826f2c5c70a5217842fc82d30b05378e37d870d0d49378636e86f38ec61bca6efc7630e81377629485f69bb702cc1284dd98b8e14d42fb4dd782da127a6eac6370d3209da6e9c3f91ba31b74374c7630dd1373e3a3868c9b9b093c123809a9b97062411881e09b9305a403981269b8f177c20780e907f537162d885a31b1d370e11781de9b8308b40f04dbf86f60dfa6dec4910e131d143a387089b77172426a4db98b8610141dc83d8840b05ec10281de9b6f02c40244db586ce013a6d9c06507420bdc1be4db185521862025c0af009536be397865a9b5b184c389817f8e8e1d620bec17d02fe16f26d5c3a1067936a61d1837c9b4f15f42c2822b1b4b0eac04d4da3871a0ec26d0c0af0091367e0578363009517f621885fc9b3b171c2fe4d9b816201326ccc365009911f63a786d488f711f404b847a9b2f184c16687550eae1aba6cac5bf0ba6184c29e859c9b270ab430c4d918b6616946c7c2ab0c3136363b187529b1708c40f14d898302077a6c3c5bf0bd613346c2c7430e231d5c3884d8388be11226c0c5eb0c3e35fe3a08d7d8ec61d826bdc5bf0ba210542f64d798b7e174c2f64d7787820f0c0104d758c0e096c15882a0837b060411681bc9ae7117c3028467077a111a6b8cd7114e2108c5474d71881a104453a4d6f835a071a2f4c5bf0bd1) (q (ReplayFast.packedGroup 6 0x9ae2e2826a84df171413743dd8b860f721f0c5c307c10f7e2e183de87b7170c1ed42698b8a09a22f5c5bf0bd51876300861c8543181c150444d8c0a1132224c60508911cbe3028d82854f181c15342a58c0e0a92151c607054517be2df85ee87b3170c1ec461f8c02187a311c6010c45134e2e084d28997170426544cd8b821332394c7470e711c7e3a3871e8ddb1d1c37646998e8e1a62339c7470ce51c4e3a387128e1b1d5c3aa46818eae1a02316c73f0c59194e39f86528d971d3c63846b78e9e1b2a35ac6b70d691a9e35b86a68d271adc34946878d6e1a1a33bc6b70ced1c2e386870a8df71c3437d46f18e1a1bc2372c70d0dc91b2638686c88e471ccc39447218e661c82363c7330d8d1c5639987148c631d8c318471b8ec61c8a36dc7630e351aae35586da8d7f1aac35f47038e061cc2380c72f0e0118a63a886288d771d4435d46138ebe184a3acc75d0c251d563aa86128e7b1d6c309473b8eb2184a2cec73d0b391cd639d859c8c631cd42ce400d8c620032316c62d001918a6314800c992b171464a4e398c0a38e2310c6010c41383e2f08e0e9b97018c6e54dc180c637026e1c0631b850816031820489af172426b45538c12154a0f3c06303cd077e03181de83c3018c0f041e380c6078a6c4c0631b11079603181e48bef171c2fb43e98b960fa222cc60b08b1155e304855688b7182c22d445d8c16117222bc60b08ad136e2e484da89b3172426c43ed8b960fb21f3c5cb07cd0fae2e583ea8aab18242aa45518c1215422fcc5c70bf137762f08ddc9b570bdc6d54d9b8066366a6cfc0351b3d39ee25c80209cf31a3c342c7330d0939de154820c81e705140794e758292120a354c7030d5139ce23589828da71aac369406980ae02840f9802500d103ae05b80fd01d539c604480489cdf123c1d64e6d8332361a735c1450135362e044808d090513de27b81b68c970d3c3254111824e02c4088464d80c6362a009c0af00c618247338049002600bc71681e4810b19340424e6983520e12733c0331b4139960198db68ccb027c33240f381e6398e0088da080a700d402941a9805e06a2730c48b0761397e00880489cbb0d1c02846558e5e1952359cdb30a15192604286b30c91396e02f806507091b363a886cc9cb3018c112809a9923093404d46b38ea21b341b6464f8c1618241bec06506f901f603e8c908adb021432787030e6215b2323c0850d66191a72bc0630c1208c40f3801f0c160e941be46518ca2021223ec48b08f931c632380848e6f1d5c39b859c98c7092c1704c4d80b601746268c6307ee1274638848b1039395624583b2858b003404282c50c51394e05f8e4e9ca308ac2bc4e4f82a603d235ec73f0d79393605a81a71c9705ec1074e49828a03d232fc65f0109391e0bd81a09c8b1924042447d810a0ecc23e86469c8708ac2be4e1d80c63872720ce1f05a138fe05682509c7b092c1074e3b8bce0a6a71cc45f077a119c2244e3780f608420ebc05b03ad37d62df8df49c6b08f41684e338aea15f2718c9dd13e238be15a82cc9c5b18543048213042208940f34e1d8c123872715c7650d3f1d5c34f4e29829a08cc1634e2780623682712c0311b6d388e36d86ab0c893886177833c9c3f1d1435846338c661b6a70ec181045a079a70dc039025138662f58e178c261d0c3ab87549c2b1a3c33ac7330ce9384e04486569c2302fc07b4e0382a603e22f6c5bf0776108423085ec8c7318e437247098e12124a6fac5cd0bd51bd63ab86f49b6b08dc2c04daf847214342af857e9b5311bc64747458e8e1d126c6c64f0109328613e8624993b1bc4386876a8dbf1d5c36f4c998b8a095c1354c97859a1a76701869c8c43175c2358620992b095c1344c8d80c218246464c93829a0b22646c1e503c6006c04a8c2498ef143c6c340d78296035a63ac25b05720a8a3b0c7630ec23812628c5c504ae3142636c2390b0119ae022864d0cd602142b381ae8cf7076404282c50cf519e63a7867898d300cc6da4c638c1618246378db318d919a639f866898a309a40c282a2987f1d8c34e4c3785e20e22618c09705911c962e282691bca17aa320c7510c811b162ce86131b1a1cd231ec63d0c411b060b682e28ccb04bc330c08500d6197e323874f0c7d18ce04286330ca1192e04283370c96196e39f86c48cb3182c24140d780c2035a32bc031009118ae31580848c5f1cfc32c462b8c9a36bc07541a58e9e195a076c04301d9021e397866080fb01f4043811080fb01f4312827d0c2a06940a68126834b01f43128229034a0b1a313c7510cbd189630a86090b43083c1098063045e1892043c07d0c2a1824043808901160b1c12485a1041e084c312c17b03cd168603a807c86ab0e8c24142d58e9e1b02162c7510c9109f60a3822905ae0b1a03ec07d1919068e332816080fb068c03e8c7705a60b1c0eac08904a101f60418c7500fa07ac63181ed03aa30c2076c0bb010a191c324864b0c4e18ac31786650cbe19640b0810908ce03b20eac039035302ac02441a38116020c63a807d045231dc0f58c6303da30c401c80488227196c397866a80fb044c64682d318ee01f41aa80b518c606fc63481a904fa0b22089c07d03520b1a03ec07d0226068a0d4c355046608a46348c77037e02d4631407d8c161e5c03e808318ea18240aa8151029a) (ReplayFast.packedGroup 6 0x3b5439d4f279e1a0f62792c7110e1a16442664f238e9a17aa790c22d030206da78fc55b03a61d4c61f82a0830f061c0c485bc9e3b175430f4f1b81663c660a3809a9e2f02cc78ac14901353c2e1d483429ddb08940ff817b03bd1d863b087409daf36142f54ed1894a1342756c5bf1c2e35e2753c44506d9378e01e80e0909b1c2c3ac465580561952066c0cd135d076610a817303d60762424c3a11d4d211e6e786b090830ae46bc8d7f1bf120e603d812a905308a4164481f9afa187240cc4a30999201e1dc840307b51e061dc87808fbb1c2c3b54781880618841ed86e10ecd113e2f1852f0bf1081618d83ec83f31e040fc8ed1109214d476888490f02081441485c7109a016402e85f7103e16a42f183bd08de18643ee844f1bc63ab23e2c5b71b751e0610288291da22124426805900ba100440c880705561f1441c845f08d2112c37b86fb0dea1bb43b587070926056440f8781077a18846e382af0fba0a4c16f47c59da22124102882908021f1240cc4011da2212442088390f8b10b43c0881908c23b5c06987c490832134200805900ba117c234844b0dea1c1c249815d0f011fd61df869a8f470efc1f34205840a182c78542059da2212402c805d00ae016c15687a30f8a1fd412b82a70d461a14391820503f606340cd88410a5e3c3c26b88470942151a102ced11092156c2ae884710820dec7878e011dda08c41024f13885a3ba2785ced11bd62122753c2f7067d3a76305861883f33a9c0fc4c2f84da203e2cc84d08ce7171c6c941f9901e19cc40c81f91072105c74e82ad1da221242e3805700f630ba74ec80f0ce620640fc88391d3a1e8a617cc2f0c313a76231884d0b863b44424860100ae016c785873d0d0a07ec0c68e9d108214bc788c5f70b56135a74ec05b00ae170c426860108c61cf43428e9c9e1f14bc7584f0b9da221242ae855b1082211c29784ad0bee36ec26b85e30602063440f87dd1b721f143738ef184aa1a4c13441f9901e19cc40c8ed11092171c02c805d1e163a54414860b0c3207e415687a30ab6211c1bd849f023e0e120fcc80f0ce6206402e80591e163a54414860b03f2170c42686011de2184a786c6e50eb13aa60ac849a83f3184476888490b8e015c02d8619055a3aa415587a30d46201c342823d03f13c2e37e8ef18d4e3aa2339cee9105221341f483b71de2207c37b86fb0bae11bc33986ed0ed63c2c1fd8df90b5a3b4442485f70a1a038c2dd85ad1da22124157878101d21f7414887c5035607240cc852f10813c2e20987809e1311a4783c45f09253ba61df83e89da33ba43a1884d1bea3b4428e88409d3f156474f4ef1909a016402e83b7077e3bc44144f0588de113a768ced11dd21d0a781c3bf07d53c0615a82a49dff182430c4efd8a6236ea77dc32107d93be605984990292369a77ac255056e09da768cea71da2100477a880f083a206419383ec9deb3b442008ea7063a0fb477a467f8e3619fa77bc37b08b93bd640c8407103d3bce19384d89de3113c237881e9d4f03443e287f51d4e3bbe3508dcf19313bb62ae855b1082211c775c4ad0aa13ba634f8ea89d4f016402d8ea69dcf05b416f4ee586f6115a771c30107cd3b861908dba9dbf12c40104edd8c3a3b6e2af857c889711a42254ed98dca1d2c6f74ed780b2017474a83bb0dee3b5637083da9da7156c2a34ed1909a3b3e2e68dee9d9b08bc1634ecb8d761b5a764c7431bdd3b1e06f83ea9d8b12c425780209d870efc22b4ea980b2016c7544c91848a324274ac4611d293b0675e849c9d7f387c1674ebd82d6059404d4ebb82b21272756c2ab1d5a201c15887f49d7307e434286a29d6f0ef42274eb58e461cf2759c6130b1237ba758c4ad09ad3abe70b85e89d5b016402d82a50fe93aae12585809d531fd4753c7c51d4b095c1534ea3885e3762750c17b03c13a7e02e805b1d2d3a760cb81fa9d37385c6f74e998e8a37ba74bc4a50a8d3a561dd844c992708bc6494e9380220682748c2ef06b20cf261bcc3706f906960d2863e9d1f17240d34e7b896615426ccc0351b310bee25d8e7a824706a409142f985f60be42de4e8d85b21862745c3bb088d3a261c886ca9d0f054404d4e85895a36ea741c45f0e753a0611582509cff0e4c3234e7d894613426d2c1551b49395617383348ccf15c404d416182c201ac32086669b4b08dc6d24e01895a155a6c1c25705410ed635583b498eb32540c282a0989b0b2c6264c7184d21a2c35782cc83471b2c0d1465587aa0362006c655001931463188688989b09c414a433785ce0cda3d0c2ab02491d8e6d684d08ebf0c746e28dba8ebb054407c42f58c261ad416742f385ea0bcc2de475b82761b2a3abc6950d111d563ac870b092102fe05f8e1301e91d4605f80f4851f047c30c4287850e16bc14740ed827603b231ec6010c7919ae110866a8e9f0e4472a474788ca313239fc6010f4103ae09880ea8e73181c62847338c0e31d231ac6010c691cc63008e008bfb171c2fe45498c0615222a2c6030a89151e30185468a87180c2a145418c061502227c605089d112e302844a888f181422344cf8b82133a268c5c109a1076602d81d8821301640844337808e0cda1b7c05d06dd0cd60238334835f01140d740ef808603ba1b6c05d06d90dc602e837080d7015c035406d80ae01b2136c5c504d9))) (q (q (ReplayFast.packedGroup 6 0x41ee0688107025141e60c28d82a0ef0ad46fa8ddf1b05379664c8de51be941d61d2823120e141ce0c4817b09ad41c60f3801f06f940d681a8766a0df37dc30f506d863a149a80ccdef0e861a2c36f9018a0d73ee42f7502d8c0240b2834c5250956419a7f0c5251fc13c3678683dea0cf178428050659b9e09ba831c68904d14186234846b1721417e28487429eeb0eec7ba505d87b20fe41a48490a047408c2028a169bc30eec74a8de107b1416e2348fcea0b302a43234e6d8a3a39b282bc59f0c3141561d2858087c310641f050539d4a061464a50518ec237ba827c33309cd413629784d6a09712a42b08548a0930ad45815047860a36e2822c5350b09410e2188498a0830c7426c503f80820e2281ec31f071140ee349826aa0731c8c3b4861ea06f3afc6bc50358e8a37d2819c5bf0b862842818c143013540be1958388a05b1c343a18df4a0570ad439c50298c021c343a18f78a04f105c20c8b82a04b17346c34f419e8209ba811c417080627e2810c181045a079a80fc4170832100c5b8501d881a235a0d3c17b034d406e715861ea0330f6c80bc59b04d5404e30085cd1d35385e70b85ee9fdf17342e989ca9f2b0a5c6414f91882e10645004f8b8c02180c5244f7f881a3a6a7bec4190836221a1b7c39906dd3dbe2138f8a908317644204f4b8a1e3dfa78dc0af00a13c1628b8f6e9da3118c7ca4e5788c23d2a70ec5591ef9372e051806a989308a478d4c47877a3c12225c45f08951d3e053874e8e7f16fc39f4c45829e3fba621c5591da1031e0638f9098830adc398480788c6201a075c04301d513be02c86090c1601746238db3188a016c6218e1d1882395c62485b10b52404a0c1c4ef0305152e2a58dca9b1308b46c4501580b2016c752501389ca142c0fc5011874e3a42807c19b03f540362158498a01705b424e500981a63d1a803c5d10bd1401628981970aba2062113c2270375400e28981970aba072440c87110ce13f0600d8011034d02b611380ad1f8140060bc81b89fff17941468ffd8b72141a7fdc3ab02aa11fa7c7c1751f1d3fe62ed85d10bae30827fbc5e5095614027fac3bf08b13fce2de82f31fe312dc01045ff8b9a17fc30e4dc183023702067c0cf08aa26ba7f7c3a308a611fa765c4b906f215420c1c5ab0b4616c42db8183044e06da1a5c351004e028c1c782e71d960d2c361865b0d761b64184841b07593b2e1a880270146102420783091d960eb27f6c409081e10545d74f9381623e4a7bfc5cf09463dfc2f54feb8946143c2f587430e221cdc30684ca9fd311841dd83d89ad311641be4d5f8c3a35fc6f74d43822e186229fcd691abe14fc6a14fe78046027c0354fe58b6e0faa364c5e90d920d5a7f1cd9107d53aee2328eba9fc312ac6dd4fdf8e9217ba7eec6df07b93f6e35a82cc9fb3074c6ba4fd78d2609ba7eac5d11bdd3f4e2f58de504d53f467ab84d29f9f1d846fa4f4988c23d227adcf5b19313f3631c85e89f9712942ac84cc9f9312ac26b46c98d921d2a332c0590cc93f1e25184ca8a131a2c13745058a1216ac2824cf5826233d27e2c5cd0c393f0e1bd85509f83082c1284fbf80f60e227dec2b51c093eee176836c9f731d0c7dbc68b04d13ed60cc8c949ebf3d7c2f74fb3833615742694fb18dbe1c1c7d7c46309253db60ca855b1ed93da62ae8f689f5b117c31e4fab8b8e363a162c30305893ea62f182930bf13e9e1dc83d898e309546384c5198a209a27d2cf5704d1044e1558e9c81df06bc08980ee9ba3118c6e84fa3856e1cc47d0c2cd1f3f1ad43b64f9d855a01ec1094839855a20e27cdc68b04d53e667a08c989f2f12ac2834dd187723e546e88dc69f2b034c4034f9386ce01426fec137027237f27c8c14b01e90d2e173834b06693e360178f8c9be300d46f846cf86da0c2435e86ce867f0ea419f46d1811a022c2bc436f86de15ac38186d085ff0bfc2de4f8f843606ba7c6c0ab00993e2e0ae8f899d7e17ba7c3c2ad024e04ac06089ae9f0b1cf439185409f071c6c3444f8181ea0a427bfc7430e22132a617c031009d1b9e217869a8b2f0c1437383dd0b2e166c2688f5704d51b9e37186e70e2a1a4c6174f7d860a3dee25284ca9e8b16342c78f449ef317342f4478188c61e027bbc37b070d149e25585269eeb117c2348446841f0ab403d820e86270c4c19280209ee715740cb823d03f93dc615b82ce9ea717147a94f6f835a34ca7b6c73b1b9e09a27b5c6dd19831ba41fd45278a4e36ea0f9c1f319813da60cb84d29ecf17842fc4f658a6a17e2426c84d09251cd639a8f638dca0f6200bc05f002e003c03080e102513d862af861e9ebf1d0c3458c989ebb09ac7adc6930e9a37ba00cc05f001e018c00c81a704213d6621583e69eaf1c543474e3d855238f27aac25504d53d4e0bf8c949ea3172430c4f4f8e861a2c64a4f4d894a13327a5c41b1e930eec1ed4f3f80ca018479f4de98bbe37a27a3c3b908120f6a7a2c3db1e8709ac7a0c6930dcd3cfe1df845c89db13b42de4f3d8e461a8a79dc73d0e2a132a79cc7230a853cde108800f0032069a75aceb50a853cd631d85ea9c7b017c0318e3c9e67181c3864f1f8c0e3c7a797c5d31e5d37566ea87669e6318ec13b4f238d263c8a797c2771bde18ee31d874c9e5b11a42244f2b8ba6096c135875704ed3ca639487669dab) (ReplayFast.packedGroup 6 0x147487751b586d60dfa8d9c23903ed46c634086aea35f15742ac89b0a35b11a447c51ab9c460eb28d4c19b1d653f7e38a8fde9e9b3d342f751a78a3a468a764c5d31d91457e083915ea34b15742ac897ca34717a47a6cd851e994686210840711d1467e2f085290bf14676042870108e5314612a8c50a1d343a45d8508584aa42128cdc46308be2e9a8ccc1070249465e0cc8928a32b08f40fb5193885e17da8c8c46301a63f5a8c7c30109a1463623190fc9ce711a4739518b988237de6fb90b8a31311a423588e6a07340e48c3c4a50a8541960cd906503f546060cc91809b5b180c6d651858d0e1c628c1c46308be2e82503c46308be281a8c0d0b91eae3d328bfc19b22fb3e947a6517b815e04aa79cc73d094a3ce26ffcdff108e09aa8bcc1ad09d10bfe1d282ff06f945de28684cca2eb0c1479341d781a6075a434c86901d2261a8b9ce650b09427e2e0909e9e87034c7a14f6b87723daa8b8cdef1afe187a8b7c42516c945b60ae8864a25344a46b9516b81fa124a809c5bf20253b763b28edca1a305748688612a2d30dac180837e9dbb175c2358edc9b8f0ef42338dc6a2cf034c7a18e56a283450422e50c981a643227d1c23d1f4545960468480a2c71c343b2861ca2c318043018c22a2bf03440924fcd8ba23f346dc467d81a6395a0ebc2551be505ce0b9862d0cfa075a0f0c17b03c145762108f44a2b7057416851598602441a6decdbd1bdd1cbe1dd872e9d673acc34982690b2a163c74d4f2d87763cb28abd157229540be03c902ea2af106c20f8b7ca2ab2ec42118b66a2a72ec421388e4a2a309542e9827497db118c2308beca29f173c5224f91847a0b324fbc9f7140228d420b8a1093ef453c7c8842313ed453e4fe841d1411453623184611675452e48188d3082e238a866c37306fd0f8623183e09bc311846f0501fa19a407c89b88e31fda2e6a866d14d219a452a5d2c45f174937462358dd0a29b2e4c5d7841116c1452e5be840517a945262e685d30b9e2aaa8a3c0f5050d451620689f8a28710ec1f351418746120289fd13f145a119c510513f88d611a450a513da27a21fc20a8a16a27b109c206887aa277051c0924e178b7e385a89cc86f081e262a5e5c8f9081e2f2a89bc427081a108c46448cd919a10542148b6a919b233420888e8a26b018402f81289be717146f94eb38e9a3aca0f0c22503c142261db859b21113e867d0861ea2670654134513188de3f12897c5070a060ea419e512d88d610342ff5089a1120faa832d0650d0544ae0ca90b8a14b174c8524f278c0a3c9a7d8c4031f612e8e231845f174544a637686f6955b17342e98aaca24f37d47dbcd870e8616647db51258b1e3e925e9cbd3082a2402891cf5710314486206842316dd447e2ae8f4a9de31574778510d8336443288ec2b70c413946728857c9de3066c778511b8bca12dc2de511997ea117c60251179462117c513511580f20ca41c451138b7e3a6a888c5cd0ba22f32757c5bf1d5d443e3848deea21b1cec881cdcf0e2609b488184d0a21736142f4510981a23d52883c4ab0a4636ea882cdab0a09435686a8c42a1c715648715103860203441f5448d856e440c2468487059e3e7c3985103856e35e48478741091235f43984ff38bca3fca778c5c51de1365e15b8d96a2032ea48028976a1ff2a0422f8a82a1fb25d422f897692db25b42f550c7a18e2eaa636c55f18d943ee0cc8c56a1f3066c87bc2b718e13b5e2ac8ed71ef5431e2068b969ec708e48634e1d8aba1c3238bc3051c3a3d8c38b5099a13217a26d6cdad1ef543d606983da97d711842318beaa1e71c4c35850f18ac2175430e4f2787763c9a764c2550e6e3b22877c1971b0d43b62af90bca1d711842318a22a1d311842318beea1cf101c5eb4f4581a63d126cec5351b39439620c8a9ca1c7156c4af45799c8615e2870c46b0c39437e2f18293051131de25185cf18ed437612a85dd0c61436e2ac855b124143662548561209d3b7e26d84d706563b7a841d0831751435e2af90bea1ab3d5c13750d38c0217348524e439c861612728ce510b09417638586f10dca175c1dc846b20b9434635a8e34a19f14bc2f184350bed4336203841d16d53c9e2e18f26a197066c7dccfb91af143267a19008a18f056416850c58a363872861c4311bb1164e2e78592a183157c2c050bf8472160a85ec52b0af942ee0cd90b984aa09a217fc2fd05fd3f5e7eb8612a16f14bc2be50b5831a42a2859c40708322f3a858c19b04dd42be25485610a813bc67788612a15b08e42c2501988323d167a29018a157101c50b50a98956148c26b50a7833220622c9c50f0bd50f7e34886930dca184c2c983dea02f405c1ef50678a52419a852c5c51d353ec62358fb1100d428e235884ca14300d41b44579874a15e284fc603094a156484ecdad09993ee612a8fb89f0b180c25285591f09426e20888cea1331d0c37a8d72a0bf417c6f7509781ba00823eec7dd092142561948ec69d33173474c5093855237aa771c4011dc542462df85c1147940de1589036a11f0adc81b4f7f8ba23dfa846c01b003a079c04c837ca0e3025404b9070a11708bc0a682c69d4b041c752508981a209aa843c31d1f7d4216069826a9c8339046f75083881a2e5274bc5591d2d42060ac80d1107141fe2ec82b70c3d41f600e801501c1)) (q (ReplayFast.packedGroup 6 0x4b262568552a56f4adc35752c78ba23d6a962c3bf25654b0e2eb8dd50c414b0608392b4a033118c80c52bf9f3e48ba95ec0a905a14aee18d843aa5730abc77152b78d3e4ad21edc29b05bd02f605e80b707b54ad612b82a2a5670c6c1f552b184b609d2957c3b907f14ab61908efca21f118c20c910ea557181c12b8630a1131a2c3038257211218c2954c25b056209d2953c24b0b094a96125857ea5471d0c950c6df1f4d3f967f284d88a4f0c84293529f82aa0b2294ec18703cd06de27f81b6a53701ec1c351d38ab2474a8c3c559230d41d62a690749ef715647bd525d8c024972930c60124c142462e290909fd717047f5462b808618aa6fec12f1bf903b602c80ec82fb00cc0be4e1d8b823872792c5c11e493d0e124824301353c5e80482571e853afe64186189b6b3afc2f54229845236d2115c22b1e2d1d863b08f78a53311a439852978aa63624285529580be01941c3529380c2019422e529184ae0ad4346528f8aee160a18cc4af063236ea793c4611e4d4a36210841d11913fe62e68ff889fb13f42de528b855605b40955289856a222a943c155058d4a161df83c3135d4a0e258819d09ad4a06810850324ff15bc2bb81e6a4fb084c1268050a4f7050c4d74de38256049c0608de2a4f328247f48a22a4ef0844109824503cd1d562358754a0df0ad48378c94a4eb30dc24c52739f1a491c1c452718ae649342c0526f83a607da936c4651d533aa41675139a272267a935d2410b093e0e7c18542a4d3095c929526583aa4992933c2b52421499675e8483093948460ca9210a4c707ac16652618c0e180c586525f8c0e278292ec6050c0e2bca92dc327220d49662b78552a4af07ac6c14d3f8abe11943114d13856a3e420f9cd3f03e6344a91cc0652471495615b82b51255494e15a82a292bb255c231895c892b118c24a4ed393c2291452489290952074c7695251816605c28f8c10d23e1089611281e2a49f120422d523f813248fa926c2250456154a925c4ad215215bc7768552a49308940ef5247806a013a8fec4ad09ae47f4922c0411b75490e11e81cc83ab02540ea52418da23a0291fc08d04a1372e0138dcaa47b05ec0f2523b829a26ba749c01b1d2548e61788020a43b4874561841d15a1487620c921ca05316fc8145237835a2eaa91ac24b042548ce8a48eaea463193c73451db88760fb2346c68d04d1110e34f873708860a8a819c5c520653fe67fc91da9deb176477a522f856a0b3a908cf91108e3252775c4ad1dd6155c0bd9210a45b0ddc1bf522b9aa6358c30d8d66a45342e43ab8ef4a44f042c22c522594de29d420c8a7a9e6317347988ecea44716b489752218bca45bc2de521f856a293a89bc19520a51a7615a8f910d3a0a92466d137119907d611e81f4a43b108c55f521b832a325290ccb29056a2b628cdcc9515a143a68cd90e8a42f0a3490ac0cb0b79484e0458089058d48462ab857303bd47f625685571c8e135a8b8c11b0c313a6e2df91491d3545be131916e931b26844cb8467131945be1328020836f08d40db51578b9a45c26afc5cd1abd418683091fca297455c8a5916f175d483e086845ca41b0ad46fc8e2b0549479e0a882c6917322e48f3520b877a11bc70552059aee008406e83e8a407119481a5155a40a480c8aa520980f60e12903c5bb0511406e15a901b0549294e15a82b714a548165c78bc5082e304a901c41d08322dfa900c2b5054147fe15888b4a3fb2e4c2378b9ea313462447a846f11d147ee01f80e0818b2ac415c8a608187030c06285bc9f63034c7d851f9828e0b1a83ccc95056a41e28fbc25704aa295a8facf4f1be937de6fb907ea3e701c40934f879d7a026c0388f86a3e30f1c22c5147853e451a8a7c5eb1bea453a8f7c2b118e1385670a8268a3db0ab477f5035a06a3f126d8c6091b6147ae47d841f16f1479e8f38b28917322e420388b9084222ea8f0d1e1080e108447351e98b9a170476b83d1205923864708407084223ba45ccb1d082a22e28f0c8d9082a2e428efd1e123be107c2048b70a3cf2cdc20488c2986f30dc1c251e5883a10a446b44d18ba61342431d1e5080e108443151e592e6105443048e19732105447043818fea0e028f1c405083e21ea8f0cb9b11c6104c5b251df91a6101447851dd92fe262c204886e9fa33f44134469ba14201221c0c31b0d360fb41e0849f093204740968380a24f066c89351d9839e47628edc5d517c147661b58546a3af0a7c14351d5935a066c52151d3894a15028e8c0e919d53f6e11e8fdaa39f179428151cd856e0b328bac46122e9472e14a85f88b2f034c2cb51c98bc6430a64ec5d7193a18728c2d18503f930de1d18c36a38f3e7c30f51c58bc210c429685f6a38710c424f51c1979e105447e5125881a109c47550a584aa44948524f7f8b7e3dfa8dfc46115314496200912507d144362e0910ca24b03446f94ff1a24a133225ac4b51fe146f618d837e920b105448251bb8ba6414264ecc9d07f546a6213840d10c5469e2e091a8a333466471c50ef8ab2065c8d35051894a15648774ee38b9a414274ccfdf099931463108e990ecd13460cd855d0b8231441db819b0ba60954134868f0d261c543a684d11dc637ba7d2cfa51885463e3898dcf04de09a40688599231e0faa8dcc30107d9468e2ac91a2a36f103421388e6a1df) (ReplayFast.packedGroup 6 0x32c6bb83c8800b001400380ee8193032490a447d872211f2824c133042e1b2a737c3a305f930f61ad805289e33bbc95a44ed89e213b2038c2ad00e204aa61acf91108e44ca584c421084e2ea2555d04916a529ae59182b515a523165358b0905622aaa44fcaa716aa0ac4582488d911a29a415c8ab8911b0adc15a8a5890c329ac15b82b514b513fe27f892d12820ae44b344ffa4aa24fc158895487530d148ff88c4868b223444f417194ce0ae455b40f390c2477202fc3450b8e092c27f8297189e017c7378f9480bf092c2e384ff052e0d1462780f3187a0ea461a817107e60fc463f8c870292017a27fc5c704960a7c1a28c4f09fe320c737cd9f187306a41c444ff875230d41a28c4f266605c47248345189e167c2d38c3d05160fcc1f8814718fe321c02fc3a700bd0ea69998e6e868b4cec0ac93330496172c9708c38836f0ea40db84ff003e0d1261cc5c7053e399499b8c83093e30e462b533b83523cde6f883889cdf172c9704e59871e39ba05bc0b70c55017e2e48617049a324472c805f1e6d4ce603d81269f2b171c7ca53378b8e0a7c61a4c39987205c2999c011049a012261cc5c70b9630e49998403081a2842999cc390b8e4ccc62c4c398b92171c61c8c59080e06646024c398b92171c2e58403081a30e299ac40716d94cce2038a349c47388c1d753318bc24b5e2b792d6a513089c0c09258911b4a24446532f856a0adc52b447f88fe023c04d521f856e487a996ca8b15b60ac4595532b95ce2a5c1588b38a65349342b9857ea64f18043038acaa63b27f464c8ac2a6231614980c0b100a1024e04992729bbf35e46ef8d74a5ff10ac24f47c586421f147ac528d864e4a52927c42b1df53dc67b88c408127019402f831d0705023e049808f00ca01849274f858b823e128e3c5af0b7214027fec5af1ff9460615c863c80c7019403185568c97011c051864a9fcb0c9c7f2514b8ab2460281dcf7b1dae1c642c7903a8423084472c8212a217442c7bd51358c2243ee28e92fe9e430ab4009c07b0496083c6c9862500260b82644c60b15dd31f6258819d1de5317615a91c7245d060e79081830aa5316e11b855298970dd42a84c3983322eda615c5d31e4642e2613ca2f032e247a46bc199032a2662133c59904d105c698884010c2e171c13380ff020605c4210842711ae313c61c829f053609fc1708e651896127c62c48d784ce4c440b88421084e040c0688c2718b202bc02881a90b8e05b446b829f191230ac1af8c81069631fa62cc5c90b962ea40cc8a08984f02bc0288c2718b105c608180ff01a217242e385cb18fa4c748a58a11176e06640b88c5d02d2316c62cc0491cce00d462c4c5d8c2e06a40954c5b8b96171c50885c9176e0664613c1a91cce309c630835f18ba0d2c62d41718b8e0a7c61e8171189d31f606885c90b8e172c1e688d7053e0f546278a11176e399c87d48d78b8e0f3414f8c8918fa313c0b58d98879b06a494542678b8e23c443d85cb11ae4c0489a931108020f541e6841911d24a34992826711d94c962958ef8a60317244754feb8aba4c0224dc16d0935099e25185cf0bd63fac3a182670e22133a6d6c5591b5936d62e98db4a6472edc8138c04a63f107498f532196f6409c5b1531f88462ea298ec5c70836034c51a531b910e066c48453198832108447f513581a2185c89a5317845615f277cc5851df2127a988d3170b8e172c9888b9aa62f17242e39317143e034c47853178a3a4c5621088eaa62724340698a42a62317242e5851d17294c3e12b81d3054d4c360cc91f4a2f317748bc530ba5be089c2bf53099a6633b41398d56a60f172c6c94c7584ae31d2982c1971f950bf617e845106f9030e0618020a6070a241468151242e03d2980c19b1f6d4bfe0cc8fb6a5fb0c9c1f3422b875608aa31dc2b90ba6145c958863b1be94ac60d692b0a5f7248c4ed81d31481449e2e6855d224d4be62e58e9ca5ef11a47e252f5a4620bc473450c5a18a107488552f3807e0f9a6e9cfa70772374a978c2b904b60a82977c5c30b8a21e292cc4b324b1481e2b78e7a96b32f84486840917792aee2d6920694d72d6455d82b914d5194609980a70ca1079e11881e69a9f17740d692a8992f35d41588c969a2b345468d8d4f037e34ca68acd15038a07046914d159a2a070c6874f719f3e3dc2976c195032e28f2975d2eb138a065449c52eb8332065c48952e98556049a973c18703bd4b961b584568547096c1514cad80b6016465646bf8d7e1912116c87f10f611ac4444171815e05140b841b58956149426b4181830208b40da52e38bc206ec04a80f8a5c300c407043a181f203dc044801100990bde1d082f7068939be1a68e6e89230e7c1c98490808b010c0228278a5bf08d40dd4ff181a63e6a7dbcfb70b163fc27dbcfb70bd53c1e2338f069d9317147644c51881a314296ec5cf0ac21872794cf291bf1218e3058dea90c3218c433841910c147764bf899f083621ba431c427084225da37fc86323b911ce23981090c4e1bfa96dc6091bd54b6657a82b915394b5e2598502a5ab35dc1f352d3a0aa15c42a847698e421da2631c2a918c54b4621885f69e73170479c52cf880e4a8c76752298bb248a26eac5d91baa1cc2100c2010c314b36057849ea5970e5417683348313078c0ef81890aa106967f381a501d5)))) (q (q (ReplayFast.packedGroup 6 0x2922169c5c71e420b4a227c0e90e590b4e059870513ba0bf415786dd146629242eb86210ece113c34c8fa9138e161495882d31ece290217ec2ab016628cc17e82df13ba249414989c7110a03a451449258e0a0bf46318f8b124a1b7452385d12226157451d8d43a71249ca17ec7050dba02cc51981591a864d444928f8b13ba0bf43848a4685fb02cc5198a4905fa124a6a1c88502b21c1436e80b314661c245238293138e03a44ee8a298e5a2922384c7091fa9079e0bd81e6941f092c726923493ff17848348f971f9208d426a4705816628cc2078884889f14344928a491f161d943b38e1d0e8a28ec7bc852f148d0bf638387051c3a35f451d8621089e0bf240fc9f1016628cc4ee92bf26d51f1e15592f88e5b0ae412d92c28ddf118c82e46dd855602cc519846308be283c97c8a288cd340148798e3488ef06c40c5439d84b637a21c5c5d7056a38bc7cf8df885fb0ae44e342739bc6084a0f9c5bf205906be20a91d08323056411c8e40816749cc0f98a4714920bf40c887c704e616142be8e430802157c0d78a1d016628a42378d5e8167182c24e80b301360e9422d84570b4a350a17eca490a1a14d452382fd0e2a1d247bc840104e50bf62958a410a6228ec802892504e60b661b08fbe84e7064424c41f38322410a0e5ce1f245d06be0c88165093906460c882d91439064617e86dd148e07cc2be850d200e1d043748d7d0e9219d42c0823908ca06bc37784791452292450e83bd0b9a38141fc83fb073a06420d7c2fd0dba291c0f9857d0a1a401c3a086e91afa1d2433a8581047211941c58477143a28a452485d1077a38141fc83fb032314340c88a4109ca072a0c8c2230a1a1374291856b14761cb433481cd0396064413981ae8ddf1b7452381f30afa1434803874d0d6a160411c87c71b9a27c45248e2f13b90eae298927285fb1b7452381f30afa143423282fc83e71b7452384650abe07cc2008d5f149107ce50e87c7093e4c5c286855f0dba291c23281f3141e101c17ec5ff149107ce1d581f285b31b745238415110907ce36e8a4708ca1f1c0f9857d262e157c24f8401085627fc5248e510bfe146c92d8a3a83e7143416c842b05fa0c9c200842b05fa28ec0f986eb9f1a0e120f9c3010dba291c28690070e861c4423287c703e611e452485ff0abe16046488f6912490bf67c6838885b3127c16c837f05fa0f9a16cc1590dba291c50e85d108ca0c6c4ff84111cea4be452485ff0abe160411c82d91c8227c236ec465143a3c6c2168431141e27fc37585290afa29242af86ef103e1b748238db922b228ea40fc5d7103d1bbe50e86eb1492175c78d85290b0a08e42be855f085a283c23284610c3a28a43b6860b1bd60aac35a8e308dd7287478d842d141e0ee421889ff0802119452085db0666382c37586ef0e221b7c390938b216e15f451d850d09460c14823861109954e2e520843113fe157c9c6938b14754e36251851109cd3c6e6ee938d1e3627fa69cc519035a34e29c5c52f271642da9c6c5350afa4e2e1d58e509e37127c1a38f1aa00f401c50e53898a624e1e77e9361063a12c40d0803907114d461549350865b0cb401d8384a70b3d2c18085930e8642243a05383899a3d5c13653818ab215744b144e989521584274537f8b82170c5b1537d895a49cc77ec31d1df947965ce842111e5231e463841123c9231e463841508422d7a463c8c7080e232298bd3170b0919ee02d867aa6f706b4074827884db095c136505987264162090c121071100de01b83889dab170c76a53798ba638662df8e18a6eb06649ba4f898c0e096c39b46bf9f9e121c2448f888613009c18486bf00d54dd62e2873d0c261c543499374a6ef15740cd87110d164dd613384cc9ec312842c58f610aa52fb65f685b71ded4dc615a90131d9e3b8c3a6848926e14dce2138ecea6e31ad491751918b8a46429b7cf4f1d9d4db62068fd4a6d728744f889dd26d30ad43105367971e2dfc2068b72a6cb373490a536385f6155a7e8c2571fa113d627a92dea6c30c7426d47258a1e173c39241f387463fb20f6c06703da07ca17cc2f9067941ce2979072a6bf14c47584ea785620ae458d4397872e3a9a70dc03d1c35164639d859109954d762a18f3d05414d6e15492f886830be41a04ecb8a3a2e12118ca5314c5007e00f81df03ca08c476550c78332431c137535989762fb29abc033009d46168c284cc8ccf15cc33353558b22361a98cc56f2179431e7ab84ce9fdb0bc41be4b9b9fda2e6c210842717253c5698c90c680cb01941d18f1497373fb45ea8fed08362e6a80ed01d1206238c20188f0a03b40748d088daa03b106480e53538b5a16ec1454ee785563b9a9a8c24b05b94d3e2db8efca69b0d1c93946538abe4b2206cc65301b14d2e8958a0882ff05fc89553498abe4a929a3c27707e21cc29a2c52b25493cc615c825b01d21054798534383a64bc29a0c55f217e0b3299fc2b71f214cf61808fbea66f41b493953338a3a301a92ac15509012fb61bd8556974b2fb45d28bae9e3316e41d4c5ab051108de11b8f18868b0d141d482b70572228290ac2ab05c13a260538e88a3ff103420c8b1ca3bb00d40244337871e0d2419b4e6b895a136235dc08d067913f627c84fc88fb04d423e43c986923952077c6c30d760c2a065c0b31cd5001e14185bd05e6) (q (ReplayFast.packedGroup 6 0x1b9c79880e50d3e17b42399252962f2d8c58b8b7b204e1b9c90f49e39cf626ec5b385d3211e2c444f18d7b116d4a0691481010d19487e12d8d79108235fc0e58f2f0e861d341cf869f0d6a4bc49298e2f042a487a847c8c72103210475d81caa033328c4204e7b94be26ec5b38ac5157e2abc73d930d158635e423187432502273c847908120314a0699393729cf72abc9408e7a9eb741444a14e7ba11e3aec7714b6795962d9c50185d311aa35ee2108f5a937729dc1618a5f14fa293c4dd85cb053231ec6c98d7a937717344dd8a6f1cf63d6c44752c394ea314453842a3857235f461f873108ca4b0c1514fad88d23eb2961c1071fe9487e05280eca20b0604882521582da48528c6cb8f0572096c2ec8b8316ca4dfc99383bb08c21b143868753094a1d9461f8b8b25e2073c7b04ea79e5a26ea73dd2c314dd126e200921d1596126c7e74a5f9cf6297c73d8ea7155d39ee8c682b1243e29f2285c50b1cf5061e0c381e4a74f065c63b4e6d9cda273a17cc3a705f14e1625185cf0b7e4e125c0c51717014e9653a845f14e53d3e20a8ac09af726ec4978a4f1af6066c7a753a394f61054538471b8e1e1c6c8c34d7b94f6223c6bd8a70a743074c74b539f8b9616f417f83e306fd4e7612b8b74a4ef49dc094539b95924e3439c5399831a3d8a9cbca0110ee10544fc53959706233c20a8b6ca72742e47aa818d272303447b1538f949e250c86589ce9ec720e47b18f9c9e9b3d34059538da71a280271bc2ad1c6d488e2db85bb24454e360cd896ea277053489d538b9da218e49b64c27832e401411e87190cee309a7a0cf412011142e6d5850aa7130b340e78239041d4b0634f92c102494dce70e8942a0c70664251825521ba418a9b5c71320094cc67ab9004a61b48745645027a04e2dea94bc4b3252d4bf615592daa5c70ac4908435b86b63f2a961c40714e10d6e1ad8718a56f06346565281880e2b02196c32d1b7d438687092808ca7073c3295277a4f604aa126c31507cd018603d8f9d048a093441c812900c248241ba837324ee006c93d51cf8362473a064c0c901e93b561dc8ed48d830aac3604f5b81a63d6a24dc4650935097612e8736a4c710c470351f38562498c6ba420d855a08328cbc18d26c11c262068708a327128c8634cc1877203a46604d1d9a2e139468e513f9f8616dc772503182d247ca5c3d031182a147c5c350318a32144c5c1500f845e403a786c25b04ae270a1efc3df04d616542cd8f0c9dc314cc8c94d6f81d248a21abc51f06ad309e2898d6e8eaf16ac77044b18eae09e20bcc4b102f2135a46bc8d7184d018603090308d7744fc8cb8a2286b71a1c7b3433785de0d6c35d40ef804e0d2417380ef066d1bbe2e886eea03b35dc1f54b9b97364072958c60b0b7a0f161e383c5004146861c983b299eb14cc8d04ce3893e052424c46c79c4e127a1abc6c706ad337e3008607161d04de66f812f026e338a66fccf519bd4a7625d81dd0aa51d6e02c875aa42f128c0cc9216a32f28dc2378a169e0f3d3c2f44d7f9af235fc83f415788ce0ef471c8f0707f6041c0ac80e302ad030e01880c298b7065c8cb4a95845e316a44eca21080e284a448c891152a22742038892952b10242108a949123224453f8415151143864668b7d081e234a662c05b00ae3312189c53121c24a0c18951858aba08f40cb9184a50323344788b71084a2f52937c14f0746309400e864e8b5f16bc2dc8502a35f46bc4d3855b1831448e0cc8fb50a26448a92dd0a90a4608242c2523586f639ea911c2f90a15485e28984cea3d34bf42db8ef2a2b3041c8ac51df8c0a181c4ea51d1839e0a926d6c5c11b5946de0698f98a3430c747424f9b8b1e3e6a8c6d21f159546062e785170bd545fe15a911a838b0714717517d88d2227a8acd2b7059d3fb61d28fec845308a4163511b859e387e70f8df4a1c343846dd510d8a3a148458b50e19d8a067c26d4f999f323d2284bc2b1054541960cc8b22a0bb2ea42ac8baca0732c942b08b268397072c767502d8a9e16f2811c18d2055227e15a8ee2911b223444f500f8b5e169c2da85bb2539401e2dc85af0b6a16ec0c3928087f30ef423783f89f770ae43104f9785721cc2377c5d30b9a2a5a274c5d509d1101620286ee8dcf05743734e59814e39627c5c5d721c13da62f192e29ecf156c9374f2d8a3a4c325e5c5b717950e062158380872b0e547dd43418b460d021e4c38f07913c6e29493309cef18243394cad849639da644c60919111ab602b8cac8297052c3564eb38aba4432221c607088539062ac91e88e6b170c39a4e3584ca485a718c559207138162ac917c9b73171475943df8b860f7a5e5c3c524452dd62ad917e96d315748074a498aba4192523d1b7179529061a3902294770aa491a48c7918e477a519c419234128a6242918c943b118479649f184c6446a442c06f2079207e5b48b7908d62dd22b6c043027a36320a0c1410c3615b21a0c5ab0b7216c41a044b581be037425a41bb846606ea373d22f1c3e4dca223d1b5088d0e76158839c85a71b9c2d68ea2816702cc51982d313e222140ae881f1491277619389c7863236ec2db84b107d6425484b49259bf610d2396c5dd25611c162978fa88dbb14c42c242fd88d64602169c0b314660b4c50e846b14910b4e50e870505fa0abc1698a471dc6) (ReplayFast.packedGroup 6 0x16be1ff85770bce0a7c29f8265093a47e472482868a7f179c14f83ff0aee179414491e7051910ee28e8b30874f14745aa42f98ba2094e28e8bdc832310542148ac08197094c2dd80cb0322179c21d8a0084a70be4527855f0196094c23288cd1abd0be606581910b96443428682f90b7616bc8e3828104f636ac90390070a7e0e9c23d8481029e117229fca4f1d860a8c6aa853f056a148456342f9819606442f285e704a610ec2e585e71cb6143414f88cd190a146c17c85008a3716dc25a83e884a7032c0c885cb0bce396c14f843b119a094c64282a323e20efc3d189fb1fe5094e2f3829f087623346b140cb832244342f389e308020a7c1ff855f149e17348ab82b5019616ec129896f1eba03446f883ea8197293c200855f22ae0abc6af84650aee15d42f28e5b0a1a0a2c2c280cb093912fe14f828b02a61964064406f88b6042c037809a854717b4527406f870a115c03783c48323064415183ff0abe293c8ab910d056a12fa0c8c3ff0abe0a8c5278d5f08ca1734886850d0b0a064424e42a38a42147415144bf8a3625bc45184bf103e2bd22f6c5210bd9293e2908eca946711842318ae89407436c0594a01985e0fa24fdd2f307d127e62f385210a3a4c824f1ce5b0a1a3be24b8c5cd08be11a46de451b94d6146c55f48a39146146c456496f939e146c4ec496988522dca482c90510f210545024905880e108443d48e5a3ca234e203841511c9141680692ff108e39d2262c57506761412261c4c317ae109c47944c3881a241225fca33097e118c40f84c311e6229c86984c526dd12fe51984bf11d22f5c2e68968897f174446988ab0c0e0ee420385bf1faa12fc3a1496b88de3ef24b4c0d31bde417c7ae8743098e166c7ee44bf8d16095c64a84bf0e6d234e1dc80d30ba23f543a186df07ba131c82f44c39faa1d0c36f84c2919f181c70e44c39f4e130c2638db8919716ec8b783231d8d23262af85ae90bf105420388dc908f10ac3fa4841992a211c71741c5838a4dba40fc4631e89204e06e901c902318046c046c18c02180c60d44d188d610346af449b84720abc90a43f187e203945c185c114f62b245c782b90bb20aac24d8b7d09a2172c77f8b8b0ab23eb497c8b7689a32e0c500932716ca118c268896f271a15747a944d184962e3c15c820f1f3a073c0c68c7489370fc4239c29b03950fc60728b8f170629ec56482b9058611cc5008b1907e2234c14c8c7b260e4e346b78b7088e715642ae8b8b12de0a6430483f598f2364a1f8c0e514022e3c58c8ac9058629ec12d82b917062044409918d16ee182c14c8c791aa2364c4b7938d273631c46fb868d025e08ec82c42a3a66a2d8a0e5c16d0d823b9c4148155093903960e580e507e20a8c9b38d7107ea10345608b6d0556172c77f9121094a156415c84270b9a16fc993887709a23eb442f935b11950fd6561884116f50a8e15583f51d9e1d046be8473103e0ae424d884125320a8c15c8ecf0e861a7c4fd936f2196360c0c689bb12d5207e15583f50b963bfc5628ac7094a15642e68e6c88e729dc97c8a751d9e1d046be8743264e29cc9d292f71c3a157c755892e87eb0aac2e58eff0b7e4c9c5658b8514fa2dfc5c685d30ab212946f787431f120edc50190cb214a25c422f935b16f10fc607283f107ea11cc90e93211e5a27da239c0e507e20fd4239849b1d9e1d046be88411f763cb44fc449b9d9e1d046be8b7b1f762db2239c1cb01ca0fc41fa85d3158a2b0c239849b055e2c5a24dcc63271d11ce5618abf02b2443c2358ac087eb2e148aa8a0303323ee21f8c0e503964c9c53e8a7714de489453a8ecf08c61d0c1f882af1c3a24bc63181590b9a29d4537910f08d629c21f8d2c314f903960e582ab07e2172c77f849b103e0fd407284438802375a1fac5d302da0abc15c8c63158a3d6c56340e59d9e1d0434a87430ba60aac2e58eff090a4c9c7719157073e25a412d8277119e039446888c910ee12941fa8ec881cb04fc12d869f0ba616fc79880e516de27e425292b5088611ca4b4c8a3158237a412a89ce903f0aac2e58eff15962e145c68969055e207a4b4c16d242a318c11c8971032e14741ad481f855623540b68a0316e6096c0748de91e561a5c06892c08937072c15583f10b963bfc53e8a77111e29e42e6881f055e4e8c24d481f82da318c828892e89370aac7718a7108de4be453943f1839605b41f8881f093622dc4b449bb839e32b24b4c16d2031126e0b68ac509360abc63189430a3a449c4e7449b92d2147424d496982da328c771481f8ba62b2c5c2816d103e22de200849e903f147450181991e0d0fc653e8a771d4e293a0e5ca5f1376278c55783f1162a43840e545ed903e11a42378b6a8397096c6bc81cb243e3cbc3a180fd0dce1a2c98e43f193762abc52f85ed13c60b0c1f888b71e622c4a1f8c8cf21020a6463d9307272e25a442f88c9033648a41f8918a92d3096c798896903364a02467c8cf1e622db2557ca5f13762abc4f14b1798a22b02557caaf11463d3c4518d790e821a5456080e91dea273a4f1cb1b159623544f1841516e5278e12d85d31e5e40dc07e8f5d140517b64dd8a5f16ce39ec4f18b170bda2c5658a8c51162517b62f68b6118a22d7a2f6c5ed0832210679689fc8bdb096c2e98d79108235fc0e58f2f243e1d0c1cf813501fa))) (q (q (ReplayFast.packedGroup 6 0x147496c92f715d513e6003851d14b113465538a9d0832404a262c0070a3a2a9c54d8a9d1f8a3dd42228a1c897f46944bc855b17691206003851d12710ffe28e8aa687fb001c28e8a8487c7001c28e8aa4876f05e40d043b394d22a7455388990dce29621d2c5cd0c3d0da6083806725d10c8e3a686b506450cee28692a681cb179c072433996aa306c4d48b0503a6377a191cd7f0abe42fc8e643118d1644aa17cca2921fa11844c742f3862e36ea01ec075070900e601c803d02550a8e18092ce84a342bc104c46525c9001e003850d0412001c28692730afa390c2c282a304a241b436882e5895a3bf2151c50d000e0a363af9272841317242be8585051a39a41d28e511d62082477f428d8afa1724883857524b60c5c91886188517275c15a89ea85133b146dd4287959a103456841b38bca15dc0d98502850b4d5c92384da850715e42be428189b60c5c76f427ba19a120210ececf0e9a1ad43a1869f056a4dbc92b8e2e838b217c98a8b94836f06dc5cb841511bd06de210840711d9062e47e841911b9048e20089e2800f001c06181230a3a055c28b8aff13c610ac5ec8bb30ba235ec51c41898b9a147428b8b4f15fe0ad40a6cc5d22ae056445b41418a3a0502091c00707fe157c28e8141029a134409141578a2e241a0a3c51d0a2e051a0a6c51717b1051e5ec8c011472241c9c58bb28283145c60b41238a2e3002078c16305bd030e28e8521170101be0c48554800f001c286806f0afa15d42c2824f1c26396c2868dcd251e026a037c0071cb6143472185850afa093c2ba809b00de059c24e814f0f4101be003850d1c8616141278e5b0afa15d404d855f00de030c52789f91abe11941518d91244d030e003850d1c8616141278e5b0afa15d404d82c1254e02d40d2806f0bce179472d850d086e1a6c19c81b718720c7c8b780c3052203c401040cb81124592037c5e50a1a01bc78183ed07d615f42d985b70b7606949cf40c3896e030a064c2a9141d01be0379246818706c48e7864d031501be102806f0b9617940618f03237a0fac85e85b30b7615bc17f40c38b96179472d850d06220c8c1f1916f0b7a38cc97a40bf8a3a242a037c5b72565001e00383ff019601bc2ba80bf02924bfc23d8e13258902fe2418847090101be065800707fe15dc2e58e5b0a1a01bc05f80c903620a041638147029a048c6bb80c32141048e72d850d0b0a13f40ea81a91cca38b2064c0bf0bce0ffc2bb806f053e14348f38ffe817f396c2f280cb000e179c1ff85750aee01bc14f8339036e484c74388cb051901be00380bf077e489c06583ff043a02fc72d85750aee06c403740bf9cb6179406580070bce0ffc14f821d036e13e40d885cb0a1a02fc2d983c11aee4d4c06481c52142031c061c3e5024502fe2f280cb000e179c1ff85750aee141410e829f036e13e417c855f017e0a2c2da827b080237bc06187430e821d2c3a686f50dd21c2c35a814126660a0c0ab851d17ed0a0e72d809b0636382213dc5cb1cb614341b490a10622488205fc5cb050613f497a80bf07d508762f380cb000e0ffc2b78575053e17942868289050e2aec7fe80c7067235a48de42038b9635dc91041c5828a232c14541c19c5e2d12037d1f1013601bc4428377004105060a08d5e834b15bc2be41418d7611bc2358ae9038a2cea071c51d177102b6056851d210502ee8308fc4815b14748594007819617942f3850d015a001c2ba833b098a140421b83b2800f001c05680cb0bce396c28680e3173610dc0a0828304f633ac24080890292053c68380590176358434d827b1a1a029c1408d53050633ac09e8271067206dc8b78d670726088c31580fd006233720a0c0ad0bce10dc5cd80e3000e032c28683b3053e320c92a85e5097d038e00380ad0bce4954240815323ad001e05680cb0bca179c2868437000e15d419d84c507661402061c2530876455c15a851d15c1001e17c80ad0bce10dc5cd80cb0bca1374286829f190637bc64287410e9a1ba435a80e324b215bc96b85831ace06cc00385bb05060a049738ceb1aa6080c02182231992015c06140e385f202b42f38b9b1bde1d3435a87410dd210dc14f8d631ac20e4464180cb09ba396c28681c1000e401c14182811a8233ac6a9805b043a010c09e80c3036e42846ac81a922de3324172864a8187354c6b18d61072214342c18d67245608e40a083a7014e0b42003c50d076606c46428c830bca09c472d80e3036e0da485081a900920bcc9588007199202bc0618ceb1a1a069466e40e38bca3214641850d076616f41db81b11ac2358c1a382711cb614042c1832f0672038c1428c4919d634343a786d90c5e03ac0618cdc876713ec27c90a11b6e160a0e0c0ad0bce10dc14f8b9b1ac232146418d6301960d1c2f284dd04e2143469781c10a0638d42bb9303200e35047c7866d0d561d3c68691f9050e05148a341c19a5e17942dc8f19051a054407a8fc103823462071c2f90bca0a2c91580e307fa094a132c51d135102b606583ff0aee15d424283470bca179c14f8265036206dc27c85af13c6125c93f9287076612fc2da853f0c3202b479b43b3989e31e463f8c8118d604cc02380a7071e0ecc02d821d0c6516be1ff85770aea396c76042f98b9a0be229fc50d0b0909962f3829f07fe15dc29f82650b5e4a1c1438153228d) (ReplayFast.packedGroup 6 0x23764dc892d015a17bc3a1868b24362932469c8d30bde1d0c3a487110cea4bac7e592431271234e4dc843914d10ece1d98869a10e49ca1d9c0dd015a0ecc43489c5150a246c52c48698bde1d0c06d871110d10ece05685e7053a03742f7874301b60ab446988dd08720eca46ec0ad138a272c2e6890690d315642528e991027237c7bd4439894a15640cc8e98844f174c85c896d037e45420e5c0511f1a30bc8bd41af8a624d8206ec8690ba6179c14e80ad0bd21d0c345869f13ba03740c690b9044e204c37788dd015a174c2f487430d3e179c14e8439035e072a46ec53122e5204e05685d30bd21d0c34f89cd122e4d0c4fa42278bce0a74409927281bb21a42f380ad053a27742e985e90e821a543a487212152237406e89470872250c68c89bf047a34bc1138d4c928f179c43480ad053a277485489609287250c435894f073a26224a1c4a9035a353c27589430666251a4b0c0ad0ba617a43a086950e861a7c345896110ea27340e589ef04b64dea4b0c2552256256442e937b12c127762e489dd1b2627ec9394813a47a02b429885271a8a400478292fa81bb21a47f28ef301be03749468ec4862749cc29883e306260c84941819f102526fe0df93011a9923762988d651be2136a469cded137e37c4642488d9f7e48e4904486991ba223405685d30bd21d0434a886911a62862434c8dd111a02b42e985e90e821a543a1868b04aa274c89988691dea26a24e9c5d30bd226663a1868b0e9a1ad49c948dd911a02b42e985e90e821a543a1869f13f223744cc89d293f70d9c64548dd8ab223724fcc5d30bd21d0c38881991f95274e377839d21de2452446c0ad0ba617a43a187110d1622344e949dd9f2a32146c949d393a6257c89589ec93a73f2c0cc8197122d223605685d30bd21d0434a89d3166227b445f80e904aa223413b49d3815a26624dfcded0b660fac7ac8c2e933317a43a180db120d25be0e98561230d246e0698f5e85170a2c51b49078ab2468c252910b11bf063418086e691bb036c34f80ad23461294885818d06021b9c0e541af874206ba469c881073a2762465c5c525550186156806087f30aa481840c381862e1a054c0a9234107b62eb83f8810316240f64005810200121f1c53107c51d5e25b91ce895f14cc3ab42f3895e0bca017c0110c2a182c017803124ed111e22f8446918b171484448b78bae4d1a451c6031d6916462e08590910b1804794460d8a4a27fa0f6c60d26a901fe11c81ec800b01fc0024861814a412242fc1351d1106de0db8b58908f171486e481f8c0e3d4a3d0c64f1bd51d3e94689dc8e2f0c6c7df46ef90ae3f6443946e79c6e476494d469b85622542336d1b91ef51636862858d0e2d19667d389468c9710a420888ee8c673af409246319aae17b6446855d09fd0f3e2df84a51dae0f3c31845b59822118c5e145779772118c603453f950a118c54e45219332118c4bc448197d61202282c2f90a0a2fac0e98a328a0b12040e98501959e117c56844fba1fe118c8df44d183d6461a262d183175112065d18bac887705b494580c125d10ffe89291c087fb28c42318a0c878703dc70883c307d1051e0a38419081a29fa1fac41921550f8e19084da874f0c6c1c440ad815a49cc843850d000e4a9c16185210bce0a5c63d83f48673454c20c90e68507234c573426580be1862129c8611189072e05989e713a6246c7ec89be83132d142318b22828f225c2108a82815b02b4939850d270d02b60a380ad24e614340e54147815a05040a38253015a143476d818884a7051c003900b1bae119420085e705364ae47734147815a051a0e5c2832379062e584818a815b02b4071d273017f0c6c7049115009102b6939906d015902ee2e48d8e815b02ec20080ad0932127c6eb846502b2001c2f3889111723dc41d340ad815a02ee05d80071cb614342be8e430abe15d476086ef08ca37bc6af874101c6094c19c8cc1017d048e5a68463165502ee09181cb0176148428691571d9e1d0c3a6869f0d6a4d04003853f087631442808a6726862d220e5d33308c6038a05dce5b024649cc28690bd0b0a36442af85751b9a058c15580070bce02ec913925507b502ee00386ef1bde1d046be87430dea43a405d915714660ae42624123a4e641b4132812303950e9e46982528673001c1ff41cb84ca001c2f3829b1cb614342be8e430abe15d476084650396357c2da83a68647022c044808d02d20b249b24265800e1434132927320da141419183a706724cca191c0070a1a0994939906d0aee13e425f8323083214042ad855d18050ce6071841906710996939906d217a157c1f185d324c20ff4132933301c610646f78ead0e860c4450143fd8a1a396c939906d217a157c2ba85851b9a364405683e31abe119491384fa87c7498400383e307fa12042d78f3909a116d6003850d24c20ce42d786ef22250c8e19185af20250c8e1918d788673174c93091131af21d0c3a08d7d0b6a08e42c1855f20fe0ce470e8559136516d66bc874d0d6a1d0c93091cd059a0ce470e84fe8b5f16bc49c8559127916be2ad855d154915de056901289f34e048718b50890313e41f181d30901148600385208a7f147455c45218a3a2232282c00707c612041fe855b0a3a1342280c51d133113f656f8415115513ee2e980071bde455c3a082b91afa)) (q (ReplayFast.packedGroup 6 0x29c23e49618b8a418a4a7c12b018248ea189c3131c2d23be0cc8c2a87d30fa4510442797a6103421388ee9127430497b40818102224c70c4947800e37d43a186011c3913866d584e092873bfc0594939927218ec4a6493385560a6c16e441d883a3f3246ac60b1e7e0efc91044119266105420888d4926725a447948d18c02180c5f241b98bce234489e84c3126606e249dc423127511de00880df24ed098e1318476927b17946e081e30c9a061c04c9222927710445eb415382a63fd2499c19523e924c630580ba86c30d8424c492f8b02127c671816f82de199a495c92b08464512495ca17082227f2489d04124e5237e9268e3e91bb10747f448d38a1a3ac405648d191a244e238dc1a90a6e0d941c4450b8966142a0fbc1f723623e4227ec71b1f9506e60dc84fc8ebb065c36341458eba03e40a28c628373109c20688a6830306e40c0817891a346a44338415130923063028607129122e62868e8501591d8e2e0876291372aac60e47b98f72306244bc6670aa513162f384c527290f9e1b283e69127162c3634891a12e211c6ba488f839e2fb2143c287080e106456f485d86c236fa42cc46315e91bbe55b8463156105c6377932f02e1211e0e7810717d900fe232855f227d00de01f803690133c2c2be47df844a15fa3e2cd9b0b0917ee924857e868717ec1a147b99606074c4d34557861e0de41bf4313a6f20c4a25cc4b9003e155a377cafd169a0ac45504231a65608c415c8a5315651b3e990931f26451b263009162818b4cb406282b5056e2942363c5c12139155e1bc85568d37450422c44818326141474b848089eb4bd41c444e38ade481c882925889c315bc94b4181830213d4964440ba1c2233420544df89be13842718d5c89bf34a426f8d3483c307fc0f0442597b62fd42378c1c88171a6c212840b11e11a6e481841317a919b60cb835a8cab0264618464b82aa495404c82c886ab12641bf8ce306a90fbe254856121e20fbc27345918d8e0fb2262c429082223aa21cc71101b63dec8b491d287eb3a5c8c382e907321b3a104c611215e082487843f19dd24aec78143e98ba2103475743c39262118c49b4345832e08f41ad4313a1ca2a12175c5eb0e861d143888590833f3f941938c7d033e407214cc4a51dae237c7e54277895215848bc419d87a62ea20c9c4c5230611845f441739d3e474c74b821f02e5064648c8463123d03fe1de884681bb0fd4502840d141100a64e8846313ad003606e800d0052226c20a8a928053003401480dd11de2384325840d11a20e04480402981ba10842148415001a174c20080ad0bce2e645b783c30bd61d0c3458401053202cc7aa80d101fe0fb41b28cec801b03742f3800d112200a400680dd1126103444b84110702223a014c0dd001a179c44880dd001a10542148427151e0e04538400d801a037405680290bce1bfc48281018ba617ac1888742801b0374080800d015a01142008193185606348f4400d8322040401480dd015a09dc1c0800d213623aa006c5d3015a17ac3a1869f001a1bba0c8c101005221748dd88be8203037421c80ad0202064406e83f1008b1004190934f07cd00362e985eb0e861a2c7aa8c2b0e821a5412a80450019064e43b841110f502e629887c4805303740ce8313120a02b41f48344801b00a42f5874301b6180c2df84a51d3e3b5c0c9873701720bac006865487d3174c4cc85ea8627174c05685eb0e861a2c20083e90eea19b418988808cdb02b42f5874301b615642528ed711be361a1f4c5cb1eaa03441f485b31b2509de89e85d30bd61d0c345871108023d5406883ed119a19b419083fe833b02b406e8345033a1a6a080c5d30bd61d0434a825b056209dc0808db48d3724142e985eb0e9a1ad43a086950e861a2c12a90b91eaa03fc0818279037e0b420cec0dd085210542e980ad068a17ac3a086950e861a2c20083f10d36067452f8db5020604047aa827704b6273a0ced24f033a03447aa87b8833b0c849278f5901be16dc96a819d09b11a6e2138429082a2dac2008efb221244f21f8c0dd085202b42f3869b07020fc234dc427082a174c2f587430d161c44200913d179e3d54068866c868b179c06e869b1172179c14c85cb1b260b0c1a28c7a8d3703742f388b9087303742138415165e089e1c0927281bb02b406e822714da10e449e88d3016510e606e80b301ba089c52e80ad113617bc3a1868b0fbe3ed448d8aa506262a1a113c0dd015a174c2f487430d16089c21c86c910d910e606e822711822024059422790b210e405685d30bd21d0434a87430d16037405980ad044e44ac34d485981ba02cc21c8809815a274a21cc0ad0ba617a43a1868b01ba10e44b186c9a25602ca21cc0dd101202b42e985e90e861a2c21c8b51062602cc8428b268873037405685d30bd21d0c34580b30767066485c40dd81ba0ecc056843910b217bc3a1868b10e2486c445443981ba0ecc056843910d2226221cc43910e10ece1d980dd0d91234e2f788c58e9219d448346c991ba02b42f7874d0d6a1b2446285ef0e9219d44698907847a06540e648d39262246c49546c9815a234c46e85ef0e9a1ad436488c5922626dc11e8e2f13951b262f787490cea1d0c34586c9192a490c49546c98bde1d043a1818d032a0f8c854893b125624bc2e784a9118a24cc18083330d91) (ReplayFast.packedGroup 6 0x128c28986c694bb02b42e68e18867f0cfc2be4a53881a4262527c1d31ece19fc8c34a4d9512118c54f4a298a46138a50ec40308d6118c1dc8f8b193a1d943b586df0e1645ac7a344578b0a160428684569433066c73e4a0f8b8a3f5a506c19b04ae3e92502c19b04ae12940839285261e440c3504a0190de074c45945538a26128c27544f38966154c0ff80b481f313cc78540f781ee03e40088e7083ef08f40fb41438256050c09449ff835249f24fdd2cd00a127e693590b693bb3c8c13743e786ce0f9a4e9d31b10dd0e6e694839b1a61086e003873e82eb05d410d867a84e70ab413949c78642271a136c42f1c0d06160c2826c8287050c9284237846e3efa4e7c37b23f9120e91f8482937f0bdc6ca837e934318246c742f38a6205f62e481af1dfa0bcc74985b70b6216ac0be498d8ac228da49fc5610165111e1808446927717442e78bd086830d046ca8dba862f0c5c195916e925b199c2be492386023dda460cbc108c6303a414c5e524b2362496b475d833646423aac2ad10c51bae1df89f101bd19560cc909e8c63066449145ed8666411c1ab86e28b1306640594573832e06640c845718332065c48e44ff832e066442b43698d1e1a243428c3f03fa0da495a406f8136199c82a806e885311845fc43299826118c5e2431f863e01e47bb40f185560b04078424d8c0e180c4584153818e054c21440df849a481419480df07d9138651a8463142111fe5948463169511762ae845c88ef18043aa445d83361b1a20bc4170baa0ccc2358dd2886f28d47be8a1088530efc34d44239f863bdc77285710ae6042c065847e87eb074c1fa435b95b60d6c5e143db9342118c4c04375a29a0f6a196ca3708c6284a16fcb2708c62d2216bc4b906590a1e270920684a718242c441b9831a0344030407780ee11da072c11d01ca003430484bd01fe01ec1568f9d0caa393207fc05f1b25039628e85e7023a00340728e5b01fe10a40dc84b30ade481c938858106ea49920dcc4bd0a6e4c4207fc11d001a039422e8e5b263203fc200849f19c617ac0ac816b0e861d3433386b50b0208e4168893f125a245a07fc0e5023a003498c84bd0bce117414b8e5b0bd21d0c388825301fe15f42c28e430ae2499207fd3190e3503962f3811d053a0034143874301fe10a40729115009d039625e80e50846047416185e7087a0b5c2f68d5281ff179c08e829d001a0a1c3a1871105be06e412980fe85bf179c08e829d001a12cc2b7852b05be160c46f83a681ff03fc143442986f61baa16fc11d050e1d0c00684b30ade14ac7e1863084a70b0c25e8dbf06020d946ab82530bda3f1a07fc11d05861d0423d80ff05be3552211c429084624ec43f912710cd03fe35d8feb01fe263216fd25d023a12f42f684ff086e385c7f582de8c63047425e82c30c620b5a32ac079207d08de03d82ad107208dc093416180f240f204fc09f02c112060ed820e865b0dec19644379c2e31dc7db911687b72c7c22f8b2085bf1d3435a87430d3e0b7c22f89c113aa47cc4f442df8e9a1ad43a1869f13d6270c8f989d685af230417c8feb02d343ac5038a08829f0c6c7f1411d939e047405686090a1e0aac2f38ded1dfe0a6c21b8c83203e4c6478a411d829e179c16f816d02d2364484a811d0636013208ec3eb023a0e9c8a14237818247ea0a7c2ab029e01ec11b83db05ae32841078f9d1b26324c0bd8e1b1d1d0f6e0a785e7137d0a1e6fa85ef0bd6174c3ae4237829e01ec974824b18c6324c107414f85be273c0a78829050e05a472d83db0caa0b5c11b8580850f179c14380f3028e037412d8b7487b7058c4e78e5b0556179c14d8933048e37341ed8575217a10f46428ebe87b7058c4e7814f1cb620a42ac816924c212f48a485e90e861c4406d8f7b06020dfc1ed836b090248ca414c0b3155a3fac436897d1af625421edd0cd01350c8e2d4905685bf179c155829b05be0b8c4148e1322750b261bd8073070903fe3008e7301fd053e6e280630bce0c8c16489d31266091c0a78065045615420a7c9cf1b8a0b244e98063064636444ee814f1dee11ea164cdc500c60c8c25e89cf016a0aac77f83db045e0b240b18e3b190e313c62b88d7091632024eecdc500c6199c625936487b7371403183230bce24cc1ed81630cce312c6e643db8556179c1ed49d382aa2a5416449cf8bce11ca4e6cc9922be4ad24cccfeb12891d76550840d152d18d62ae875c84f70aa401e420b8c6a00fc3b042078fea10ac13d420191223f0c353855f1331043e83f803f188101d6304856f24b2160402f82008077396c1bd803d1b7e0e1401d80750416081c2c08bed26c6043c333492d91de24b249fc71126ee40144f7445d8b9a174c49f8fee88af157c21c403d86f63a742d285a308ae11747e1814f007a199a49bce3d1d56059c2b98c63253e127207fc99b126e261407f898e927f3fac49f48c18b821c3479291df033623024e5c2af137f0a6c9a8427b86f60efc18d8ec31dee053c13d49b9877e26de7e18ee50abe480a46ec56f268905be18288dc82cf059c0b74591885616424ccc76d20fd25b62af86c882e70dac0b9458989664882175c5bf05d6162c2c48f3a81ff128c07f422f812a08bc44b496981a63d0225bce5b2649098e25b82628783172c77f424d87820932257c4af1dc10bf62eb82fc88fb))))) (q (q (q (ReplayFast.packedGroup 6 0x64417c895d07b615cc29e9079205608e40e781070afe2fb429485bc8a7b14f40c845bd8322095c308850d0ae6448c70289aa8b3b0ab42bcc94508c6252a29ec57310810cae2ec82b90c3e1d9434f92f1108e1cca128c61104a24b720bcc5e30b8e182c7f0906d09560cac18b85bd256205e45e544fb8e3208f433b81cc8853387c68943f193ca118c4f543df85f2064c1ba816909f643e487443dda0e23092160c07b147507c6125820e83df043434d4097812e2c1a0dbc18d0d6a4e42092c12501a23264344868b187e1abc9c48d82824b01ec1568839025205648ac4097984200de521803716ae0ad40f78239012e325483c868f0d121a2c0e787151afa1abc092820f135a074c60f8f6126fa16148bb8c14812f07bc11c809723aa305436e9272812f00dc5ab82b503e2360c35381b7012e302a0f8c18d03de08e40e781eb041a26b20f7c03716ae0ad416686b50b8a00dc5ab82b50c0e0b3442086af031a1a2c34f8c991b064ad406881cf020e07bc30981f11c6e26b20f7c1cf031a38dc4d691d503a6305460f8fe517da10a45de41b7806e2d5c3b6936917c1049601b8b571c5e07bc4d682ad024904ae15a807b024a1abc345869f193241ec95a4125a45e38bc0ac823926723e7408390228223170c1ef4097812e049493985310221049604b871b02230ab42c2805f1dfe15e473440978b022c1c01b8b5700be308415a8111012e08a46c9829f18f50446583803716ae308415a82391c5e1abc345869f109632441568165139a290a01bc037160d02e60b0888c806f290c6108037109602e45de80e1a4e6030e29889c6817300dc2e481b701722aa415c85d90b8a00dc12d83bb01c2302c061929908d21d94442869f0dea4bc47ba81cf0a7a0dac7008c1e81c3243422191b6806f290c0708c0b02222fe401b824b182a02e4554893307660abc3448d7d25323082070c03701c202e449b4111806e29d4070ca43182a307c070836b033200dc05c8aa904b63e94180929a81c3305460f803701c21c9c8e9855f1d5503866e78a4301720ecc55440c38bb20ae47d640379486030c0b682ab135a212c0888c1505821a3c3448685187e038401b928b024a37140338073020e2da409581cf2276225a070c0c3135a307c0708b068583044460a80b921762aa20ebc5c9134106de0898bf88187030c0db8609055626b405c8aa91bda02ec5218bbd182a1574610860103ae24320dbc0c3135a307c5838a430b8a02e4554825b1e3e0ae461040c39816117c2318bf90f8e2ef205cca4318420b045838c990d221b94349825701722ef42e182ab0c0e030c5fc860b17c23fe40db83b90b3a0f741808f51182a12946df8c1e81870b0458380b9177a06dc7cc40b985820fc405c8c0b160e290c12b86071be6117c3e38bf881732c1c521825702da02e460a8449183e066470292ff018511262e589a0817302e493943f18b96363c3048c1f0ab615644d6886918290b0648682ab160e181c0688a43262617145de82c118160fc45fc8be1081e11bc224814f23b511be233845f0eb2213437d8159233111262e582ab064e30542ac8eff183d0fc60689313177a0fc4160c0d126262ef42e582ab0d060b0474e8bf885830aac0b68125020e2f849458a43160e0ef423784490c2201ec09583c1135a0b0460f8111140a3052341c2ab02da2c1c52182570dee1bf46e786a7139a0abc899868288df11bc6104a75909609ea341cc63135910ee15a81f68223290c15585c91dfe307c583825701c21a846e7913281c3095c0e9930f0542041c1578110807305b41558a3b0072032201bc2ab078200dc07081a9087504ae5219215047205b4155812b1072019c4d68a750c120f047a88bbd182a15748ea81fd0d06373c989826e94eb26b460f855b160e074c75c930e822348540b682ab022129ce3008d9694e317147994a6f8826382a3eec46b0fba3e2a536c6df1db90e861a389bf074233cc2fa8cf088131024201887e94d703740c58feb01e529a627a92ed0332249a4bcd1ad122113d697689a6809b00547c6804d011a13d20d1c39f043204d411f81a28d6303a46f48dd50d3211943588ea88c6f095415b8dfe8a4b05747d844b184aa06b4258912a89ab18dc11ac4ab0a4a178489784d5013208d419e906884d71a2c36f826a927b4afc9b4472d85721cb2135c26b0b3643d2375c55b03a63e0c64c46b3847a146a2ddc007224d16b605690248a370654285cf671cf2486a25ac2950bc60a7a1f5c46b0715049e776857e818304ac09380c125c10de629484e2862b25e40ca8a0a806b01e401a838885ff17848e5406394be018c10185e50361094e7db8f4c8407047400641b180c6172c0d8860b077e1f1c79f9095001a080c91083152459080e0d88f3f0c16172c03187c7001a1bac1df84a1040506c60d885b70942396c28d8203896a0fac180806308023f7c7bd8589099d06c60d89095040614ac02742039b6e16120d8c0630b9612f42d985bb222a396c0728d770362094c8de820284a70bfc3594203a22a396c6bb85b30b96482449e80b504c5018e07284b300c615bc90392591f860de42d682031b12094c295850a84a7172c84a8252840712cc304929d040516b69038379096615bc7e180630c1220a43ab8203855a01dc101450b8b5a142a52fc00701c9020600380808d8f) (q (ReplayFast.packedGroup 6 0x7c1448099030a0924091857708c608f40cb835a8133007c02685b5013223041398df508c61d341218b26851303c41d5837b240e14dc1b28dbe84e7007c02685b5013223042148b488493007c026818502462bf41a28576830b007c026818503ee17346fa90510e9a06241e182438d6a344a0fbc01f058a0ad423f4185809a061416281d30215061600f804d0b9a37d4828874d1fb60622085c01f009a184423f83db032e07da078c50d0b8e14a429a852f0486013400f810b0dde03c41e184fb2009042e00f804d0c2209241f881892436095c7e8868f16ea0c0438a8685200a061408542498c2209242bb832d22463f445df830517110926026823d1082344c1fe8281040343cc8024191a1d2007c1ba804d02d2499c28041859d3a3ddc033811b111e2da20b1c3f1003f058c2f3801f055601340f481850322001c1008e9d016a090c630852b14d610f462f4243809a07a42b988d708c60c520c8c163023a061400f804d0bce182c1558f51078614fc2bb82430abe48d40568191268630fc85e87410d9e3de2121c01f009a0f0c15c8163074a0cac3b281910d3e4d0a0c2c201003e058c0c282430aee44d419641859b22061405642439b22007c6e2820102c626dc6fa87430e821a2c06d8d7d048602cc12883fc8487013430890fb24360f0a100c931003d058e0b1820109c108464e184631379058e00f860b0176058c1ed8201803e07c63058faa8323300c2318bb482c70aac00f860b1bd60134162819b1b8a36440b1850d273a108c46041859b8a108a0b1c01f1b22371421182ab003e182c6f58e9d009a07a416288c103a606142bf822502c5061602681e9058a23040e9864d02c702d4629410b9812118c5dd40f195aa118c57b409995ae118c57c406594a2118c52b401f82d201340f48195003e02d48748065174a03c45d2937d0159019602681e9003e02d40329356803f05a40268195055607a40858ba525fa37ac2828c55003e078c04c9230821705a402681950b6e064c46990e901e347d428040658a661d7a026c04d00ca2e940c888690b6e064a032c18500ca08040c8807b10d20aac04781f10b4e167c078810b041e3e742d0827320423f040b18f80821701ec155824905b64ce46f1810b24120dcc10840f180f60aac07882431e860dcc90442438b420b720f8c1130401061610081f1032101960c88201030a01940f8c08f04f50616100819110d201345d2811d03250196100819110d201340328577023a0ca2032c191009a0804144811d149a176446082c5057206142868065020e1ccc353876d2692187a0c2c611032206140268201023a293497881cf03e1061625286a10d461c4c39188131f9501960268a4d032201ec10082ab26720fe409480d105f20194121820f1f3a073c0c682c509c20614978406580ca4822144c201032221a402683db0a7e02b42e6818b0bd21d0c34f82890787216456942f98402364422c42898c160aac15c876108ca4bc439981cf020e083c99c84590b4a3a32140ca2f08c6282a0c8c2f90c16013438d8201032244d405d8520809b013410085c7055614f2026c201212639a4125904520aa013432742658252073c7524201850209941e1820084cb15e41408201091a01ec14482ad04ca134c0c68f9d00be3a742dbc6110b6d134e3088fb709a6281a132c6110b6e0ab430582650c223edc06e44d38bde36142694579850208041e182810402123403d82890c2215e41ba81230b9a37d43a1871101b60a645a4837b1eee481c1808f4b168d16de87d816884cb06341328f9c8af30a04100848d0c2215e487d80288af30a042bc820089a71844269892304a515e61448565067206dc51b4565855a37d48bf82b50e861d340ac869f0d6a4ce42bc82cc891b21a4144818907b6123457a8565145d15e611c810723a2083a2b2c869031606de12b85ef1ebe41ac0db874c891b118c36e43db976e118c602428985120f0e23f82ad09c20b140958328858b2b642318afa80430f149078020851302b4144803b06e90a26003828910d203940c94289815a001c43480e50a7e15dc246810f15ea1d9434f889084030a0438d82f90af2257430783db056a1734425846504020f0c10d80070abe0e7c6fa911b227e1d0c3a0874d091204d42de87110d6a1e743cd89770aca1584166828904824cdc29083cf1dae3f2c130825f005a0b12100c271001a3b942db820090970a0438d85cd05f215e44ae82b51bf21d9434f8847078622440064847800e3f3a38dc97f08c6267a1e3c10d078e3bda36ec869055a06242bb8ad30256282a34dca6108c6299a348ca8b08c62a82341c2b9056e1bba0a4c14924a1167625286111c62163c9ae41e79f3a079c10742818b8e0a0429e86730c161674280ca330a011676339860b02d219cc30590e906ea150615a81248a7b3a7417c42818c220ab40c8859d050214a4297828922461482140c2ad0502148429e855f0b3a06444ae85731f6a1a243458d7d0d5e0f6c15a906f245e188c2eb848913090a264cd846312f50a0629e82ad12ba0a040c681af086a3c42140c2ad05f2273c2de855f0b3a06443088c950d1e1c8c144904d0b6e1284949854105020dac90742898b3a0ab40c88e931cb640bc2c2828904720c748f790cf078516f64ce846312f914f6156853d216e148229ec59d055a) (ReplayFast.packedGroup 6 0x2ebc040811c805300540128b2103d228240148a831f5214a45688bab24363d5c8804029802a2ea40148b610a3e28240cb855d04e244ac8a5868f175a1c541bc8819175500a65048015175215745d88601004a2c8400f85351f5200a45414015941200c40128b2103d200cc0128b2100621c145418015175500ce382801d8bc242a400e84d480632ec45d78031000e37d43a1868b1412486c5684031975e07a45418031220e42a4020818d1412391c6159259015900c65d78a83175646043a1868b269500a62e2817e804b2b4411e8a09032a21045d84023856e3e8200ecdd90a6642a488384ab064a0d641db8506802b2e4c2ef84b101d2236a008c5351f522c845048199208a2b4411c884080174a8c9b640038a9a1932000c0251a5a028c00a8cdb0046000c0088d2f0002349c1a883d51b960c24321800b01b1000600e8001187900760088d2f1a5a005466d80231a520d3400e40119a5a028c00a8cdb0046019c0088d2906ba36ac695838d00d6191435583b10052367c8088d0b091634c2014c35d1b560e0a008cd2d002a336c011838f0052349c1a48010805300041b18052804f037421b400f9666144c59840039a5a003c0018d0b023e31946338618801f003c693800123b900761c780118146388c035400f8002397465d8029001e004401980311a1e336c01a8d33098e007468a8027006e010c69486bd06ba0c341ea8d2e8087190c6e54037804e000c685832f05ce03bc18584df0d7208ac16a8d3107920fdc7248ce6806b0004028836706be34bc1a58d28800700040018ce701fa195c66d402980020122001c001002a336c0818d2f1cbe37c46938e4f1a6200741a3835d1a5a0e6c053848b000600960d48cba803b000402840158002195a001d1ab1b9500060558cbb1a5a000c69380011a5e02bc685848f002a02746e583b50c89000e00183371a51000e696838f015e342c0558cbb000234bc00a80891cb21b6436b865b0c823f9c66d801d00060cd41f9804c803b02ac01b8cba800302ac65d80251a5200740578d0b1a5a0e3c00a809d0196362c242843f075a1b5c31386cd0c8200dc1ca8fe7000234ac66d84531ca633ec09b8108804b009400e901100ce0e2200ecd2d1a6200a4245801c805334c40218d29015632ec00e8057008e34b400a847d005234b41c880150162348c10a8d21006a1b6436b865b0d9a19040258d2b05da4b2c1cb836d07ee33ec21f814b19cd012e04e808b0a9a01a46878ea103d201b2014cd350096015c0238d2d0722005404e821901521b54365875b027e00a2021cd311a5a0e4401a86d70c82010a025c0b11a45010e69680ab1976372c19b8d26806b0054696809d075900960558cba803b02bc68540159a5a02341a380151a5e0d441a68d271c4234a200acd2d011a009400a8d3306a6007200ac025068e03e400a8d34803b3a4469340159a5a0e4c0128347013a02340448dab1a560cf402e801d002a012c05880ab01ea342c6918cbb19ce01cc10c80430262197a012cd2d013a34a405880ab015e011c1c78349069e348c65d8d0b1a4e34cc02b80730c82009469a8219006a3912012c0b11a46011c696838f015e342c0558cbb00ae01cc31f88611a4a191435586b7013a026469880251a560e5421f8ffb090a368a012c0b11a4602bc68580ab1976015c4308d2518ca319c178808f1a42009403240998162348c0558cbb1a5a02bc68580730c8a1aac1c7809d1cc1023e2a6900f1cde13b43684025804a19e402b8d2d011a08540ec866510be14e467d8d3108a60df2039c06900cb31a4687404d8ea2339a01bc09d00d500d60978131005333ec0638ce6803f00d4014801f009a00dc0e9823d192d007e00f8162806f007c03280b2803f00a40268065006a007c01b812300e64d0c3508dcf243500de014804d25c600d2014c035003e013401482550dde00dc3418c3480cb00d404780ed00ca02649be857680cb0194076c08f006a007c026837521d214040c982b10bb208f464b86531f41023e00f803504e201340f484bd011e0dd487485010562176412d80f125e2425c02d81d11bfa05a41ef90bb03361a3411f8689231648a46fb84890d2a0e7c220804301da0e748ce40f1803e0dd401a804d0d3e1abc99f408f806a007c026837b240e019404c8123011e22449b586a081330dec15c832b0abe44fc2aa8465039e1cc471592f080cb00d400f804d0dde00dc99f8f9f021d00d601a804d00ca1a4404c82b52422084204cc035003e1a6a047cc0d08c62efa039c01f05bd00d601a8190806f2bf42318ada806b023c04c80370bc603c402681e9003e00d40bc89f8806b026401b85e30bee0614492801f006e01340f481d5013202d404785e301e2042c9208e8104c601cc01a8e09070a0f140f79238830b411421a410b8c9a1f7a078c5f7009a07a400f837b01e2042c9948435208a38fc1c2410b8976152c2fd40f1878e0dec9b1831f262100de02681e901e2001c19481f7058a02646a183db0216144c0e9803710522302078c04d03d2350c0788099030a013400f8189058a11fc0fb84e104ae066c39c8b7520f2041c44788c0831301346fa8feb0e821d3401481631afa1ad415a83a521ae38ba0c2c01f009a06241e183db05020ad46f286bf033a0872078c04d065215dc7f5832c813303c41d5850d009a))) (q (q (ReplayFast.packedGroup 6 0x22cc2a088c3260e16cc1f392a6809300fc21787850186008c215890313a6012447c845f103e22ca024c42b085e00fc48188f10f0a030c48480491186008c4e983bf231e1d9c45993691221012643780231206172c1558eff1166243c12680490f8e23e2024c4a504ae117c2e2840108de0f94759403f809202b4304803f000e1004039925900c6073c44c88ad1bbe383445f4073809200fc0ab8a5f00930264024807311d6100401188ad258e03440a7404980e623ac02484010bde1d046be88bf12164da445640998a6245cc1f14073863601cc20085ef0e86018c7df802326ee21b4435885b0ab24e12039c049080217bc3a186f500e646f41b5837b11e635cc47d40738892012420085ef237a081c1b58073114e22ec8be88e680e71d046be87430dea35cc454936911790126215804900d223f452f8401085623a47ea8743009201a447e83a700f6219c9bb802280d312b495640498856012447e877d0185012621588e90ba2100405685e90e86240402488ff21da10e2024c42b120202b447485d1080217a43a187111f963dec2648023270a22aa01fc3211171008e44480a300d221e401f8887017a21dc18284bd10f601248f185d7013a008c2948883066602641ab86090dc63fa443e867305ad008e01f8887004615f42c288710abe08e47d4887500e63e8205ec7750a6a01248e193172085028e05182d3269a21da051c887007e01a2047c52f0e9d01a609788808093007c43c92ef10fe21ec1168409077201240348535009622040478a6d07b1023e29a83470772175c30087730ee20c0c1838dfb1dba157c36f8f8b0fba327440387670ed602f4376870b255e124c1c780a7075e1b64317862d01d6129c12e406990f6221c01f88810a6201a444192cf060222e4742893f0bfd01a6443803f110221ec1519106809321e443d8409003e21fc43b8435080a1d2c02488870a2a3de4441850d00d10126202876b1f16157c6ee8883082e0c14024406ba18614d4020c4b50bf900fe2f3803f008201ac4444041807e179c05980ad1112023c6fa824b08ae1d0a01fc5e7007e023c444403f9112028c43a807300823f3c88d803f08ca056443e8469093a21fa01fc0a30bce21d4039813f007e3f3a051c8891d5604740038df50e8235f43ba855f0e7e0abc631816710fe4bdc13d887c80db3ddc1df8f0302323bda035c88700d6220c2e680cb00da14ac43b8305014501ae05988870406036443a88890ac201aa06cc889110e164c3a180db016612942ac80ad0b9e361c0c6808f0ac226ec2a1408f910e173442b808f110e042c43a811d000e37d43a1871110ae0364802888281b3215c08e80071bea1d0c43988cf09661824706887908c2036443e410b90ae221c2e682cb011e042c020c50d0a1e0104441410b8596221c6fa874d0d6a1d046be85cd10ae157443a86011c3221cc7de922f0216122443f413f910e21d4039873e826f158413b876920fd04c692284d6825f0eac0259272824f074c21d4123a62e1262085c2b5021615f4286917f1d763f3a087c2b5000e211c75d917e82170ad42e6855f0299040e09392c881fb43c43b484e881f3316c4d48195147d03d67b59008816f175c23583b9080618042e190a31daa11dc3ac86c90c7a04cc05386f10726088c05b83fa81e33e3406040ef82be4af424a40ed91a6107206ec2b5041503666c889b6819702cc055c0ad1dad02a61df83c71372425417d40a380c621e204ec51f10ee10c44f140998166220444485610baa10e438e90d910f501460d68000804722242c280230b524b44980402390f6177c2c282390afa157c2e3802310ea3a3412791c300a1023e82880b2810311c472a4073856a21ca036c041001a02b443a88891bea1d3435a806b0abe21cc85f8e2e80d700a443940418ade4964035817b00da441c02081a103fe160a036c06b0ade13cc2bf406b8bce0a7c44485cd24b2073c2b788750ee642a4440851d0bd635ac68d87430e821d3427f869f1afa1ad40ed8873056a3c047de8e2f245e48041308d751aae04bc1cf824104320b1c315815119d901a600380ad00cb4c64271404ba2e606ba024d0b7110100de34f8025855a01ec1328e36802b28240128ad100222c8400a812512ed0096568801116420ad45d8401180222ea401a8705004900465d88037004a004401a4037804a2d8428f801512ee06642e3801f213e47b45d64035802a25dc0128a83006e0aa40248bab246e012c5d485131412066412580350426013429a8f8c809b4c2c688404b9412012c5d688db009a2e4a029d35713fd01360248bab0952180c54182550b8a177491b801512ee00dc154802501d209e434b8737077a218c5cf404b804a33d492393571cd5012601b8025002a25dc12580438a52161201bc025006e178429491ca806f00dc5d48a8300861a5c34583b31411010e5908a831756353c5684037808600dc012852f05fd010e012852f209a16ac8e540379506400491b8295000100d65d580251cce0b841718a09055e0a4c54185dd246e095413a86970d16466a019c2930bc63d92012c01512ee00944348ba8804b2ebc01280e4806314ec014c2b5043500965688baf000e007c5d88df503e61d0c012801512ee21a482e40258c122824345801512ee325462c8d92802b0094590801f002a2ea42ae81970052) (ReplayFast.packedGroup 6 0x1342978a2f01ee28c448f90050e3219dc05a88d70a6a143400e85b90976042c07681c9035606b44e1829321be370c7c6807e821701a451a804d0a5e28bc07b8a31123e401438c867711ae1434085410180d228d4026852f145e03dc518891f200a1c6433b88d70a1a0404085d24313d5040607b8069146a01342978a2f1462247c80180ed01ee01a451a804d0a6a212448f852f016a235c518801d035a270c1498d1d0352153403fc07f196d03b60348a35009a14bc51780f71462247c80287190cee235c28681cc809b4c440348a35146e180407b8a31123e013409f801f01da28bc46b855d0d8d013600e82e501ee28c44e181ad145e235c05a8513009903de00e8069146a030e29481a4803b02cc0348a35018628c401a810101ee170400e8a2e8203247c0e98069146a14a42f085f90ab60a4c4f58101145e42a40c6843b146d040648f8069146a14a42f085f9052627ac11e81970cda293c28f855f1bf627f207bc0c3146201a451a85291386040400a8e0f142e00744fe8023145e235c05a851f01d203dc6724101806a3c344e180b3018628c448f81d300d228d43018a170772177c00e8a2f094a1ca435092f1146d030e26e8069146a02cc48f810113fa1464061852f006a074c0858319067e285c1998d4720e60792085c0b30952247c2ad801f002a170c4c688a2818702cc51780c3006904060598069146a03b451788d70a26427c169801e81db1f0417940eb8bb6146482740c3923e074c25e88d70a26263427e406980d2027451780a387560a3204ec09d01020472034c91f018628dc04e8a310f8201a400381f3003e03840518a2e818715742ad8a2f26fa02ca034c9eb001a01a42ae937d145d01a651b89c31462173c3de87bf018601a40728a2e80d301a493940c3856e18042df801f002a03ac74d409d8b7e247c3de87bf013a28bc2ae80c3138604742e989eb146e180415b8063003e005480980eb8c7a29cc6c082f50842068a061c09d11ae001c48f8a2f0aba179c51b85cd1bea41443a180b30d02496405081cf232a27aa04ed107123e28dc2f3809d016602b42ad831d064e007c4fb9028813b0c0451b85cd0bce0c7419389fd003e00544fb809d1db249e204ec37b142e3bac07640818bce28c404e84a3006a181c2e780070b7e1f043de87bf146e453c3a187490e821b7c3908d7d018615742ac891f01660aa413d83c1144600541dd816f06060c1c39b825f04c218a475586c30abe40d4898808109cd030e63b818d058212f446b40a391ae31da050ca35000e28dc51780a10bca07cc0d8801e8143001c3e0855d0ab2247c05988dd055209ec51b89fd0782288c6fa80150c7205ba04eca35000e1f042e7809d0aba17ac065891f0e860aa413d86df0782009c93c409d9e9628d2015c19b094a156c12b81d3192a414c7d2868f0d1200ac3428723187e2da47b385430a8e360c0508223073204e4330407180e20fe4068810709e100d69398035013a2bec0518af50186149c00a40c3806a027457d80a315ea441c1808afd0796007c0a240a38146295c4eb851d11dd027601a80c30146042c0a78af4806b2bdc05189d7013a00d445540c38146275c93985350a56027457b40a393ae49cc0518ab700662bec00380eb0a5614c457b8af5094606640618afd1bea1d0c3888100818749cc075853101862bd2075d2730fda03ac57a82f301464a9c55b40eb81462adc95392730187028c55b803315f6001c4eb8feb1295028e4eb80a301862bec56f80eb115603640cc8af48187275c003811915ea3fac0a8894b0e861c4434580c3031a09a42cc810082330464051801f002a441c57e8301028b4b3c56f4119800e028c00f89d7028a252c7f58af5023207cc57e4145800e2bdc2e785eb0e861a2c38889d7018606341348599020221a457a40c393ae028c00f80150dbe1a2c0308fbf01a20c0480b40a393ae49cc09f8afb0186051457a80a302a3001c6fa8afc828b49cc09f8afb000e275c29383e315ee06342e789dc818749cc3f6814501862bd20a2d273027e2bec4eb80071fd6252c0688145080217bc3a1874d0e221ad40318af709464e640804145840a49ca09fc5e31d450466939855b05ca2be2080d33d099d028e3a181990a11027604e8afb0a2e295c0d684dd052e003461580010332060457a409d95f6145c52b809d0202252a04ecafb14ae06b42e985171e6a272c8a8403594ae06b42ee84dd23ee2b7c07482790d2e3fc401a88ab14ae2bdc0a88af501462b7c07481ad0a26046409f809d254a051496f8ce882332b7c57b8a5715860ccc08c40a38a6a028a0a8caf714ae14bc2578ac306822b7c199930b1a71053e4eb80e515f647dc0a88ac30a3e053a0a8c2d315be005400f90c91155053e52b914b15f2295c4eb819901ca2bec0a68af701460274822823904962bf487b8ab6829b14a42b78f1b251215fa09fc4af15ea10bc52b8ddd1d4614d457b81ad0a2605c41618d371ed233ba085cddd220e18341ac82ef0215046620980e9074226fc6ad410b846a3f22075c9d70a5e22ac56f8285095e465c06cc015003e25a205ec52f22e5028e561851914ae06b44eb91f7033238540e4409d93ae252c99883b2813329a440f4073a252371a024c199121100fe217803f0f0a030c48480490aba1c5c4374049807e10bc01180491222)) (q (ReplayFast.packedGroup 6 0x297c7f54185816613440a9417f83e605fc516860507d105fe3d184011c2e180c6df80b282f7392c10941638c2637cc349825704de06544a941018946144c31a40ab8352389c060404b9f5649cc2d48dd8808b04bc05a402d805a012c05583ff008a2332055c02d015605fa016c02d24e6109c055c381009500b62ac8603005a02ac52e84c281571564025802d015a07cc6d683010b221042025c04b005a02b48f088e10c0a04bc0e2855926ea2412025c401032606442f388c711ca02ac02581c48157180c0b1802d815606440c2840102f602b4055819d032223946fa874301b61c442f388c71bae00342e68347031210fc3088ed71f960a64080802d12e60fd45664191880206420cec0ab0802064e47081918fea49ca0c4d273009606241e581c483130f2c05688e107a60f441e58e4120762272055c17b044e02ac0c2c5e7038a012c46340ab91c202b405583d108c2444476b40ab82f61004055807b24e902ae0558973173a173482840ab82f610042e880ab03030c041aa417f825e1312080c0bd0e8235f43a487210e8605ec2e88407080202b405581010602396c24c84b708ae338c866843908ca2b5411c8dcd071640e20bdc5e70816007c0bd8401015a05fc20a831b040a3efc068801d130a00d47f5825707fe3f4c836893a82ff007c05688e90ba217ac3a182050d1603440118c99006905ee20085e708be49cc3fa8a4682eb184c3b1869304cd0446069811082e3325401a4153816602b47e5408f811e22d40b8817b01fe00fc2f085f10bc617cc457888b006a229c23581ad261634f43258e03261100fe01f88b102a605d44568171006a023c07f80230caa117c3aa88a8807f00fc06180fe82a7216c0a988a1004605d4456855d02e200d445a8601011e4dd400f845f0f8e22a20a9c85b004608f40ba88ad032e157401f8171006a22d4300808f01fe4dd49bb90f7003e117c33886af0eca222c45481c7059a229c0a981ab055e3e2c1488529119100fe457817f030203fc45a85d502e200d4300808f0b8e00fc45484690c3a1d940ba88ad087222c48f68e1d10b500fe4578181116a05ec0b88601011e03fc30586730046216c01f8185115a01fc21a41858946117201fc03f02f506060bd8171003e00fe01f927282ff157c2be85811f2605ea050c52f014105ee07f817b0bee178c44588a71bba22bc0b88035011e06b40bf88ad261634ec2019273095e22920bfc0ff02f617dc2f1888b114e37744578023116a180404784a312c20ee41de88a511521e8c774830101a2431a0bdc0ff0a6a49ca0b8c0ff24e605c4931888b238a22bc0d6812f0a6a22b4953900310b505c607f806b24e5023e07f817102f6023c456417ba4e603fc0b88e0f0a2622ba0bac0ff00fe49ca0b8c171025e22b20b8c0ff02e222942899273115e229c8e2801f116a03fc8e2803502ea22c42ac85c30bae25b46fd80fe82eb11ac45a41718a1a04bc4568513034a22ba07fc12f115a03fc45888b30ab205c207fc8ad02fe03fc98c85e500ea0a1a07fc609115a05ec0ba87411afa1d0c38888a7116a22cc457900510b600ec45491310abe03fc2c0417f81ca22ca0bdc8b3015a04bc456850f115e05e698c927282eb22d46fa88b282e343ec011416f800e17aa025c531009505a61008f9082cf066401141278ab6049a0b1c55914b900de01b8df482bf3c5c01a415780fe433a0a8c60b07b9053e2e88a52829b157450c4077855a01da0a2ce3d04f50246048822e80ff14cc03f413988c23a2a08cd28d033d042e3058e6324f5040e30183ce820317541f740f78b962352076c8850eca130495040cb8ab20a6205ec0071be900e603d8038806f47d46f28743031a034401b40a182063ac2000c01d009a01a451a80811386047414d8a2f254e148c51881ad000102060348a35009a028405e8081145d02f6434801c81434cdc03480a1009901a6034801d009a0aa40294001a6a206ec0004069803a0134027c24b208901360268a31009e01a40618a35000e0134518804f018628d400e803513d6159451b4069809a28c40278069145e03940a68a3480d341b4514404f809e28d405680690166013451889fd003a21a44958a2f00c6007c2c68014809f01a44fe80b3003a01345188ddd08020ab44348863145e288c2ac804f22ea0052027c2ad10c601dc0274069803a01345188069055a37ec2ba92091f7e0c3c3d04069803a28dc50b85d7016601a45178559094a28d40568df5019616b43a18301031a036c3734069809a41b4518404d809a14340348007146a146428989fd145e01fe05e936080d3013428b8a350a1a146428989fd145e472c2d58efc809b13744f5801d03d21ef451b85d5009a28d48a787430e821d3434f8d7d0d2a1ad403489c3001a41fc62085390ace00d49178e2f1aea4aa409a80a502e901a626e804d146a453c3a686b5146e27ac145821b18da0b32026ca370baa01344fe8069016615841458f1d0ece1c7c86c8a1680d301a42978a2f009a27f403f8015060a007c50b8a410bd901fe3049307003901a64f5828b00d2007451b85d5016615847d0823903ce15fa034c6090ce60072026c535003a171c156886308f61aec64f8d92803b03dc518801d00d228d448f804d0a5e14d451789fd0946401438786db020201fc2a8855f01d6285a03fc069146a) (ReplayFast.packedGroup 6 0x406c3ff40fb830a052a063c01b003a137417b80c701af045406b80ce818f015c02d8cc509ca32e40638e291985031e02b805b028e02561fb80c71949006e00e80cd0b8e015c6468d890006422c00d81e3023602540868455030e178c2f080fb05ee07e40a7814502a2064465e84e51995064630d880d0ff60ac43f04151999e335465483f70461053e0668c8d019d006e2a7801d019a000c938858103be006c0ea913f135d0076066814f000603340a7801d044a160200ec14f019a016402b854f003a0544659401d829e153c066805900ae0074658815191be160200ec14f0a9e03340a880a10039054602c8057091616049388e3f1bb632aa0a7c05900b634140a88d0303224b2406685c7003a1ab4277805900b6053a00ec05900ae016c401883f006a1e7441b8f010d461a145b4801c8323016c02c80cd00ae0644401883f006a1e7441d8f010ab61a8c34290b711ae07ea0c8c05900b61ab468184ef0b8e053a0a8c05900b634142af86ad09de03342e3805900b605441478cf7030a122c681418580b2016c401883f006a406c2ea80c303f105462af86ad09de016402d8d030296053e245828f19ed052e02c805d00b6200c41f80350f3a20ec780855b1e7a1512067c5c722e1033603d80cd00ae01746168672819b01ec066805700b630a433940cd829e1d5403d805720ea03342f185e1058607e417b81bd02a205140a58184819b1d5483a85c703223b340a880cd019e046c304902c82a3053c3aa807b00b2015c6598cb502a232ba0c8c7551cee41c20c2c185028e015c0a88cd507ee32a20c2c057199a332c65383f7103a208c234881a82a3186c0a3883f08ce20ca0a7c75508f5051e3ff8823056a1fa2048d0150f9901ce0398e77012219ca0a2ccbf19ae1394669411ba0e242344d7409180ba015c02d860b09de01ec61480911859035e27780d700ba016c61d8c6f0e8e49bc639407380ba015c02d807309de32346148c6f022a49bc24e407380e201ca06fc43101bd01ce039843100aa037e24f904319c605ac29a8da680e7037c03987af0f661e2402b812f0f8637740fc84a30a224612039c0df00e637aa078c78b01531764906409d8fc61f447d187fa80e702a404e80d301ee1f9420f8072813b02a404e814501e2046c3f484130fc9051602c805d0f2a1e3c80a80f70d4a034437d8f130f323adc2328498823703c46ee87e50fd2016402b81f906860ccc668811b1a1103c602c805b226d037e200842d00e602743da407380b2017402d80730f5e1ecc3db87ab025e1f0c1828de10f761f342eb8f01241a406c35184650abe1c8c89f8e9f016501ce05480d301ee1e3c09780728153015c02d876f0eee4054351868516d204bc3bf409d80b2016c3c991370fcd01ce02b805b01a6292407b87f080e301cc038809b809610c421682ab02da03c2048d08d02a101c6054807301be213c6d885a30f920274157816d0556015412592d30ff203dc03880d1012244ec04d40df8f9204bc4218e9f01be1caa054c7a50152213c3e48145025e210a0a2c05700b63a7c33f8b6881531e940eb8843032e016402d87c920a61fe204ec7c90ff240543508dcf013a486c3d2409d80e605b4631407381520274039882f00b201743e4885508961bf406fc6a7202a1fe2039c05901be051c0a780730ef238e437e86a7028901ce0a3814f00ba01640398d730896208a039c6f70dfa1bb4353901500e607e40c287e9077a119c53787e4830b012c21787e680e7012c02e9273085e14b440a8fa900e61f520bfc2ab0395053e025805900ba008c3da842f0f6e1ecc1de84671c7201cc37b87a90dda0a4c537919f03f1051e025840100b2017402d8e951bc21be41808723028e4bf40598e9f0f9a1f0c8258fe103f1051e02e80591d2a1bf435386f70dc219f40a2d0150eed037e06f881a81ef3bbc80a40df8ef61eec02c805b01be205c3f5901520a61a84351818d1b9e1c8c64c80d105564b6c7f2882b1d3e209a06fc4631e2e1faa054c09d107a209440e805900ba01a401a90150d4a1bec623883e813b07c430587c9013a213c3fc90150d461c8c74f80bb1085027649888430f92015c02d87f9202a1a8c3428b69028a1e92031c40d1ef211ac3a086e9225a1d8411181ed029e482c198836e809b051c026855d03d2039400380631fd60274054830102fe117c51687a300da100462d8252815303940038feb0f9e07a42e5855d223e0bac522845f145a182c1df909513e2037c20085ef0e861c442658f7b094202cc25c80f680c703940038feb009a051c2ae81e90002008c4fa87cb0f9a44f47b785ef0e861d3438880db0d6a456c11f823b00c6291488f830102fe117c516806d13c202cc76981850566158c1748648809b013408e80070b9a18042ae8e190152013408e85bb03d2051c04e82ab017a1d0c06d85cb08be27544a1845f12de018c51340a9809a1f1c0a3404d828e064407280070b7602f43a1874101b635f40c9804d0f62117c4f480a9077e02cc128806313dd064e4a380e48323297c2e685eb0e8235f43a180db0aba180470c9127028e000422f806303221eb44ea89db01520efc10480b283234dc42438fbc828f007c2ae81470672469c0a3801f0aba0004510925f1efd051e00f855d0bce051c0139012828f180400f855d0b763bc40a390128313)))) (q (q (q (ReplayFast.packedGroup 6 0x21bc02c89090092015a02cc03d121e006c4618045058221bc2ad82ab0b923d4474e85b111f23bcc26c88e30602110c79340578046006c461803d008a0b04437890f13a609bc0478a010d1e1a2412b8685187e3d9c24d82a0808b006c461804500ae034403d928a80af03fc022803d121e04bc48484a50ab2063400d88c300460cec9c1402b800600aa024c02b011d00f6011803d025e012201ec0ff007a21bc00d88c30c12008c64a868f0d261c5402b837b240e025c80280bb1211015e43788f900ae240c22f860700461714309855d26fa242201ec0571206006c461860900461e14154824b007a37b447c897911c6023c64a86890de61cbc0838869041e3e7470d81a680af006c46180230f0a04bc4848057011e325434787150d0a0164437824b00ea4a9c49782d90a6d01662ae9005012e49642b781cf2366160202bc12f02ce242202acfbf24123fb42be403f8256023a01dc513214d006e00d8910804b1714303825711961cd436286890992325200ec0d10049006e07f8023056a095c61a812510dd001623685672069000e001801b0e8600140b785d1017a208a002c01d0ff6006c3a186970006001402d803b0ba64aa464b81c30bd500ee00d8743000600ec05085ea80771ea402d805920a6063400188d30075007600d874300ca000a00dc055003a1a7c340801b00ae016c80a803f0f1e2da403984ad01223bca01fc01d0d3e006c01f818d00ba01cc1938e6a80bb00740cc803f8d3e405400183cb0dea1a2c388801b00b201741378269217203442cc859b0b1e1f44038800700e6133c6c383010c2201b422687ea8077000c07287da803b007401f803b0035015634f800500b2016c3d58f010f99007600e8055012a0634340800500ae016c0fa401d803a1a0400280571ee602563c4869f202a1e3a02ac01b095a244a00ec69f00e5006e00e8003015a015400d8e9e803b007402ac05900b6214c00280030596003405e87430d3e3c043fb401d800602b400e801b8e4e1d1400d401d80060014165800d012a07e402c805b003a162c2cc816f0e861a2c34f80552152063415382690f550156002805b108a48043f8401d80060014165800d012a07e402e805b0a92157c00e884500aa1d0c05e4055800a016402d869f1e021fc200ec003000a0b2c00685e500aa172425590a90a46441c0d981310a061d5c7fb8317256200740f08582812b017402d84a92096151c422855b10d21e9a00ec003015a017402d8db309ee3522002c0a9000a0074001805900b6031c08e80bd0129031e09780a900b2016c3e190530fe102a60978003000a02a408e88450152000c00e80659bea143405680650a2e07e2054c01d000602f405481990f9902a6001801d017a04bc42240a18ba21f5a04ac7cd20a61fea00ec0050e8604bc04a869f00e6000c08e869f01b63a7c00e8007022616942d180a1202a26dc3fd40a1800626dc3e64095812a1d0a04ec44b0069025606d869f007e01cc74f8449003901ce3e190150fe100fe37a869f00b2017401f8095202a01ca04ac6f50d3e1f9c80a803e81231e3c37a868b0d02016402e805700b606340fd82690c22156c2cd87f7089a3bac1bd87ea80e73a543f5403f80b2017401f407182321f9a01fc7b51d2a1eea00ec0b3202a1fda002c005003a20140cc87ae803b1ebc43481950f21006e01685ee800b1ebc02c805b20a61f8a001c0030ff201c4001880b0f9200143d2805900b6405407b90530d3e03440c686af1ec50016001805900b61f2489b87f8800701c40398e6900b2006c232801d000600143f187d30e6638ac7cb40058006007400d846500b2016c00287ab01521ea2002c0cd0036119400e8003000a027402c805b241a414c2ea85d9031a066c0fc81b50fb5001602c805b01e21e3a001c01b08ca0334002800301ad001606687910fc6016402d80fa8007007402c805b00061a7401a4003803a0334002801b188a13bc00186af1a2608f48ad87768007178c00185c700b2017402b805b0d021a7c37a8f0108961fac22881871ee602843f8401d819a20343d387fb003a1abc34f8090803b20fc11e915b0f0d001606680c7019a016402d80050f2203ec3f1400580363114066805900b60074002878f007e0b0c3e882b71a0100fe02c805b0bc600fc0ae823d19ee052467e400588ca016402d920d056a17542ec85d71a020b0c0aa82c7046633fc67c827f000a338200ec05b00b2006c622846500aa00d490682b50baa34040fc921302aa14a46d3401b80b6006c04a801d00ae331c63980ce81f744dc3d740d780b2016c3c8878f0f4e48342eb8794812b006c066809503f2035c07d810d0f3a11ac3ca410d819a006c04a81f901ae03ec086803508d61fa2086c0d7012a07e400d805900ae016c15286a30d0a1c8c08692591076156c74f81fb216a20da086c0cd003602540fc80d701f611ac02c805b054a1a8c39186a70c02178402e805b24b220842ad8547021a1514250801f0abe419c7518daa821b017402d855b0a8e161c30940fb80b2017402d883f101a1e9c3fd8607054a1a8c353869f0e461abc92c88530ab6151c16785870912184a06bc0cd028e031c235861b01f5031e3d387fb00b2016c89b87cc812b137400d801d019a015c02d82f7018e03ec086882301ae0254662410d80b2016c23585d50fd2) (ReplayFast.packedGroup 6 0xdc02685bb13aa27a48bf8ebb1f79021e039801301521d3435a8037167e2bbc6898992810b1d0c345899115d6486c512407380be01cc6448d9280e704340824047856a4804152859904c2097c0848663010e1c0c03980850ad6011c275410d802602a43a1868b019d04160098007006e15944f440f79bea1d3435a87411afa1d0c34f926920ee45fc7de8e2f005204ec10f80a5073e19ea01bc05f05563bfc0828013006e0474054874301b61c4400380450b9a032c07b410580be004c01b811d008a0aac77f80a281ef02cc7968aee814702a43a18711000e12f42b88fcb01ee054a01bc0a315d6289402f8013008a0aac01b8991032a47d477f80ac806f011401b80fd80be268201bc013015a00da009c013025e2fd2015c05f1e41004e02f80fd055600ac00989948057017c07e82ab1dfe2ff4578882d145612940cd802b273a142c6d786ea81fb2bc40228b41056a03f44ca8125145503f65158af1008a499c5a040fb856e1a243458d7d0d5e49b462040f7932616ec5f940f1825e2baa062c12f144902be15c825b0d421a9c3a286990eda3b3c45b8bc880bf017c05781a923ba0e2202fc5cb0c2e06a406040198c1221a415680191bda3bfc06285a300be08dc9698ebc81df01ec305860900aa0b6493a40ed856a0bd2075c07b06ee0c3c1c340e18aba1d7206bc2570205033e64c81b9192903361dd8469088e3fa2062c245090101fe072807e817b1b04386409b92a2162464a408d82a627b2045c2ab129e4ba2020c8d7008101fe00f831280c7007c0af801080b7007c507404182e2000201dca1b17c62b8c01d8b330a8201044c4803b166608f493988ed00b61abc168815922b6470c5e8405b943601040978bd913121a2c1d99133152216548e4813f003e3872020ca1b025e2f644c48189012d00ee01d804b00822e5c02cc42f24e501061e58059003e00ec0258435009e4bf40204059813600ea021c43124e501065f18bdf0082286c2e286011eda2622020ca1b04ae2b8a01dc03b025e2f6201dc0971436039405487430d16066464a8ae2802b181474140058082005459580bd00762ca45958043164a145c7e7903520722ac415d80410ac215a400a80050baa007c3fe8b1d23fe1c246de80a7011a1b4c02c83470115016601d8b29008200548ff8b1d1656010c5928b110866018c1998b1f06e20dec4df8d6c8077016c59180590075016e5958041002a02f40218b2500b62c9c2548b2b207243c43b3871f00fe2c440758b1c817b11ac58e405b80b62984020815680b73c3c0c68043164a016c28c807f1621016e01d8b230a5e0104595801500862c940d68b1d08d603f45938cf5262100ee4f28043164a00ec53090b90d121a542ee80c51bcd00ee02d8b270ab2010c59289e500761c643498c951561016e0218b2500b6255c80287190d2603344f2405b80b639dc594405b81521d0c3458ab1192a279202cc19913c9010605e80410a6a2c440978b2300862c9458e85db066627940cc80cf137e016c02c40cf8a2607242a986db0cdd01060978b2313ca066406780412185033e58e812f1646010c59285131622202419987c51a3d033690d8ab0818f2c8c4ab855d00864e9c5924043808602f64f28b29025e2c8c5958f2d1561010e05e85e113ca430c58880c3164e04bc591851f03323f2c38c8677039a08e402140bd817a2c9c0618ab1017a2c9c2b78b2b13ca2ca47968b230a46492c2c140bd965618044f2801f0a722ac405e8b29015a29748fa8559031a031a05ecb2b13ca00542948ab1019a02f464a40cd93ca06348549064818f42a459140bd8d163b7458e40bb855a014a05bc659128901260548743000e16fc38681f30c0a0122054c0070bde05bc2e785d11bea00b45f19319082102864cc89d0813f184416882cd03fa04cc04f4003800639fa04ac003016d0246001856c811b000c328408b8006191a042c003010901d60018e4480e7000c3354071893a36942c0406d8572096c2e085d9077211ac310840301da0bf2032d19f144d01764ad916d131d016e2fa89fa80b34d5c9808d17037e352a02bc08b011a3e1a022c05717fe4d345bc82d3174e011402c4049945a015c5ff934d16f201245a1926304da2bcc5d3801f179a3c5c47d404980ae2ffc9a68b790092016c5fb4049800628b402b8bff0bc609c49a68b79106214cc25788fb25a22e9c00f8bef01a6106c0ae80490cba1abc383810522b60b3c07784951f5e04f410b83911b1a02143548701057e3c5c23a405b808a04fc5d34057945a015c02cc12f17ed015e02b89971fd64d345bc80ad0a1e4c645fd405780ae21a45fb4057a69a2de40228717174d0126069826a808b28b40cc83cb106a01240228611003e037c47d91eb0b2e2de2024ca2d17fe44d48ae88fa808b06645e6896911f500f68e48033159e2e4458f801511b2057449e8ba6803701243c2801b01c2242200dc0230092006c461808f04ae0114481803d121e180c2e28559094a1f1c6c888f908be1cec759910310de0634160404980920dac734404980ae073c024803d121e008c43489091d2e06643938713267a310a02bc01b1186012495b804910d200f448789090ab2011400f8023103e03fa024c86f00460654011808f007a243c437855b008a007c40f40458006011400d88c3007a243c01187830582)) (q (ReplayFast.packedGroup 6 0x2402d8fe922d204e202dc0e5000e018c25e80c70142227c509805b130101ae1648d8a80d3396c333892d0b02217424140659cb61824022816502d6047c24b892d06c20e2202fce5b0aae05848b79319093e1264671816b00be4c5c1148667053e49c42c081830751018e3a180a901c9017e0b2816b1d7a48fc037405b8d164ddc0cd90bb000e143c64a8a5a80b310fc2308048807b001c48c89811e5a028201cc2c11cca182c1558e6705c206a4045402390d200e2008c011007a008a008c03d16a6016451e801b180a2c0c12b80330012459c5db80770021016651e8b03007a2d4c01982ab2232026402191ae807b28f401e82cb183a2c0c44d825717b610942eb838b1bf208e43b2868b0d3e3254900818d039e07ac10689a6807b3074019803d16a5008e5a9803916a6269c0118b030c1230643dc8a3d09ea02d428d8c550472020c90a403d947a2c0c1658aab2422016c4d3403b843208840e3400f825e017c01e8b3913ce003c01d8b310c02040432a895900a62cd201ec12f166200f44f380c3166a234445d8063165e016493940638ab20664242804724e602fc002405f807a200493980df017e007a02ec00900b7182c0274059807a471402c401d992a32640c6801c807b2cdc45d80e3007a279c05487430d1600140698c99156500f60728b3124e600342f3935f053a298c836803d0075016659881990076016459b872504ae2aca02cc03b1662066402c800900ba142434b8b3900b61cb4559405d81a23c4c00280d31175016601d8b3103320164002842d00ba03441f68301242e1c643498c9515650176598800f00b20014216843f007606048c94059807601641dd896100b701ac53140598c022ce2029c05f23d9014602f8e9c809f017c6c9404b80be3a32022c05f0c31010e02f8efe807f0054020403da002014201bce2f03d64802019c60b0047017c6c74013954e03e4615401180f60322004d273025e002400884311b3a004400484310096472414a4011808a00240198011142a01a401189c1089e2752008c0090026012c2178033006e0114300801115322a3444a8a81143a03842af8eab126900460048013009610bc01b80450c0200444738bc7172203840278982802300448c4846b00c500462ec801f0012012c200803d002223d407480f4807b00f46e8806d011d00f646c844f159d004e019804500262cb459d8a65117a113c55a40338026002401e8033117900f60228013007e010c01e846b1675010e0098043001100fe0098009007e010e0198b2c807f01140098009007a2cec4f4803f027e001201fc40f0bae09c42318a1d1da203d40698f170dbe039c3c087070446124c24882bd02b61aa4048403d8066002201bc01300122cf45e4804b086210bc47b8ba1003e289478b8aea802700dc00980c4806f00dc0048013138201ac0098045007a02cc01f891d0ae2049c4ea403f802600dc4e080810012011415689d5056a37ac03d847b142a1aec1f58c8f0472189201ec05f0026002430480c3144e00f46c9891c807b004c0228169056a275201bc045007e00f401b8013016500de02f91ed006d00fe01f8013144d00fe0048c4d233d00de0098037123900f62898136806f09c461380130596002414a80648027004c0298037008600f402285c50012157401f84850c02007c8684053807a00dc009804302ba01140cd92910cd22bb2021c01300a600240218045007a002402c9273239214d48e187d90245016607d90ba80a700f402292670069011e1e580d300b500f60098199006e01640ae8045007a4a4456e403d806e011c02c8053008a14949398009085e00f2023c03700b205740228047031a0174546893d14a9017612a82b70d19011e023805900ba0ab40228037059601cc546863701a201d2039c059006e0574022846b127a3dc452a405980a6011c5e3812f008e2fa40cc8047006e036402c800880a7011c09780370012014c5f48bc700e6178c0cc80d900123a8c9394073808e014c5e3812f17d2011401b8a9901d206649144053808a011c23d82cb00ba0ab401b815d00a601cc5468255056e18dc34680d1031a01d603d81431f3901ce1568009081e11ac64d8dea80a7017415680090bc63764029405d808e0114165898f00ba260c49e8948808f011c4c18045008e01cc49a82b704aa002401b86b11bd210b434b8ff112e901ce004806b8bc6430c939404781760b2c0358008806f00dc022403f9c1e49ca01bc03710ca499c0474037855a00fc0224013825e004c4c88045055a04ac5754013832a08f4022884101e10026022803700260024006804726fa2a6c57580730c762fc2039c013008e00dc004800d26fa2a6c575825b167a0adc92c81cf015e0a82023c01301ca0026009804700e616ec4ea8013008e01cc00480a90e861c440038f7b0602036c8da93a080e704bc023800901e2074c0098007006e2cf483b8a24808f011c039807510d22baa03ac047002602a43a1868b019e01cc0238869144901ce0238009002602a43a180db0e22001c2e680ca808f004c0048539025e028c4c84009802602a43a686b50e8235f43a487210e861a7c00382710b9a00dc039808512b61e5c4a4917f1c5e00a47de8135043202941cf804700ea19ec313800902ee04249294085802602a4039808726fa02143a08d7d000e) (ReplayFast.packedGroup 6 0x1114929405180a6001a020c60b003307a400c4039808200e400340418ab615640068869000500e6304937d0006157400cc04f0019004602880088017066c2ac90d521620c0434783890e2a1a140338fcb03fa143485640078016001c0208019056a004401c80070082002c00c82b5000e010490880b28023049405940038006004200dc003003501ae001816280d3000c04b4065800629a2031c00319bd017e00192ec80bb000c90c405b80062b9202cc003143d015e0018abc809b000c4f9404b8006277a024c0031391011e0018a108083000c5ad403f800625fa01dc00312c900e600189b08067000c4da403180062d72014c003161d008e0018be68043000c609401d80062f1200cc0031615005e0018952802b000c56c40138006292a007c0031315003600189268017000c61140078056000c05989b11a8600440cd91af1616001c60780330012117c40f40078006001c05989b11a8600440cd91af161621440b68c950e720da40838239242a05b46e48070800f000c05989b11a8600440cd91af16160abc64a868f0d0a001c90a823903fa019c712928a800f000c05989b11a8600440cd8b0b192a373c00d91af0b8a45846078047002a2f043e380088007001c0298002800f04bc003800d0016003c51f81410025003e007812f001a000c005801700322bfc51c8257057230d407e8b4e8033005c007812f0016460431d87430622276200bc12f000e003400589c514b24bac551851723e9003e0978007001a002c4d489391345001e001937d000603f405487430d16002c0038017001e00a2003c00b000603f405487490cea001c4ec894d120e2ae2007c0a90e9a1ad43a1868b000e000c29c800b1a2624843cf8c95031e03da006c1790007000c1d59273012605f44348003801600643f9800300420034011801d001e01546cc8fbe803b00740544023801600640108009001a000c011803900b22b4c016c0bf02fd006600c8003004605b4010800d015a12742328c3700f200b47e782af1b6e4852016c0a90e861a2c00580299352486c51f4019804200340018019009e03bc939401980160024054874d0d6a1d046be87430d16006400b896b1a26261a010c00d01521d0c345800b0c16013c02882ab003200740148016803b02b400e4019983626a4582802116a9005e005895f243627b2006c0030bce11cc0064003a4e600c400580ad0006005c05f807b00c228ec1c480d1001a0c0405487430dbe0f84591803b1771005e0018031015a002c60380351bea1d3435a800b00f63e7451d82390381000e018818d007e02a43a1868b003200c40c6803f002e0174054874b0e161d046be87490cea1d0c0c683470d161c440168002807715945694003815a002c02092f71e12416c4b8803b0266029c02487ef0005012664a917d0119010600580ad160a28fc0db8b54802f02a43a08d7d0e861a2c00580ad002e092c01980190012062c4498b05147e2ee448d890a807f00ac0064031801616fc071801f007e00340548743006202f201fc0e3003e002c0198009007e02a40248743140612fc01c868b0dbe1bd464a804101f21064066403f80161b04056807f140600e42d7801318560ae482d88d68063280c27c803100732c042ad894c806302a43a1869f0d16002c90d8257135226940189200803b002c4a6801d13b100863598a3e803b1d0c345800b118a486c55c401982e2020200bc039260d003e0448056801749cc00580bf001e039405487430d3e1a2c00e82ad00f61d3435a80db0dea1c4400385e701fe005c2e680cb0042142406880d3107204a456b8107021600fc0bd80b924120f1c1b58019013a002201fc1590472012c1688004804306640074017801e039405487430d3e1a2c005801d0bce03fc05f82ad002e036c36f8711000e2b6c14180d31f363d240658009161a0c7c075837b007e0082014c0a90e9a1ad47178c6d005100fe0ee9358801f002c02980e5000e02a43a1871101663dec1808153031a036c2ac800b094a1b9a005c00f001604740548743000e00fc9bb80fd016500fe007800b023a02a43a1868b007e026c059403f81fa002a01ec0330011003e005811d01521d0c3888007097a3f2c07c800b023a001c05487430e224c1400780090016047405487430ab21a2c3a284bd0b7e00fc005811d000e02a43a187111f963dec180929505560c8c022800f0a72115c805837f0872091c09683a324de15843198631036241f2007c033001712f4031868b001600f400785590136280a007c03d01c6002c93080e501521d04003806301b61c442df870d001e25544a8878d122a25142e68f7b1f96040c1808303060e09640b9837e801f038c031803d0b7e002c930870d003e039400380a90e8201343458711001e043c64c89b313020f5c7bd404da4c216fc9c089671282245c4b180050e1a173406b403d80c60394003937700161c4498280b2801f245403289288017016c026800b12aa016c0058063009a017a005c4bd00b6039403186f50dbe1a2c93980bf008201a400f804d000e002c20c803c8017002c004917d019a0012005cdbf01ba003c180800b000901a600f804d006a251420c80cd001236fc18080b680cb0394087891680bf1a2c7da892880b749cc98c80e500c61bd436f85e7017e017c2008065093a1194035806908f2))) (q (q (ReplayFast.packedGroup 5 0x82007c023006e003a004c0050006007c0059033004a018c00a803500521c3408887650081001e012800b0006007c00381110035001e0048004800700140018047000e00fc004c0510029001e001801d008e001400a805d2421000e002800b2066009400b80130032003402582b50062118401c800308ca01642eb8df904861db2001c12f000612740ac811f022e48bc1c280090d5e0dac00380db274100c6009804b00de04bc39e87150092010c00d4017825e000c002800b20660094018868f0d121a4c34587151afa1abc01980290076005c0cd8fb3029a310c02940338c0e184c2308055009e00cc15a922f1c5e056411c849d1a7e1602019c12f000600cc5068fb3029a014e003850d034a01a2018c03119320136069801a80630014097800300160094014803b002e066c01882690e32203a01dc12f0c02000c029804f000e0154252846103321d8a018c6870d6a04bc3008003090a066c858807101a6035411e809e800b013402b8257000a002c012812f000600c42308055009e00ec0cd8fd1192a3e94286868f000e1c540d2814d00d100c6018860120660094309869300ae013464c8c95243603440c680610075002e005805b267a00ea02dc00b006218040268005060240cc012805724361a3c34987230c2611841bf812f00da0dac00193a1000d002e0058015003a011c12b82b500a230d401f40518a820072005c30100160144097800280a30e240338019001a004c02582b51f2246c47b94043856a03b402f863d02b2328c000400ba67a0c040128051025e000c05a801b053e034c66c804304de001c34784a500161c542668033002e143485688408087048402140418082016a028c18d00ca0eac26d4041a23a010201cc46100210096939812f00061574028800f0066175c00b8559000e4c6403484a30aba00fc00783b90c2200e437f802480a304bc001855900a101d603a881e80db01b41bf405f82ba03b2024c0030032003400980390b1617542ec84cb00be01a4024850d1052001a03ac047032a00fa039c0d10799017e00184a50ab2017c3b140718b8205d2037c60100250026036845b001101b61bd800880ab182c004404188c6025200cc05300560134009804b056a21a48488601007200643868765008201642eb80ed1d7637e2020c8692122004c300802b00721c343b2804d056a00043108058803300ac026801300960ad4020855f0032182c004845f000201ec2c08059186e127413e8da8808300ac02688692122000c00980390082002402582b5009e014c03e800700da16740e7820f0af60152036c2b50c021c343a988111f0a1d9461f858f0c46) (ReplayFast.packedGroup 3 0x368406040038a6a00060718003004a00ac002801f0002001c03a8014800f0004026800680030014031801f20660094009804700021d6437d802700120eec23484471e4d002601e8002800f40cc0128005003e018c00387590dca000402380030556006c72b8010800f0014031801f2066000c015802500d500160978003005602d40328073055601140558c32800700140018007003200340099033004a007c300870d0d5e344c0254007800a000c0048007001640cc012801f0c0e1d4c61f8a710d5e095c40f800f003a00dc01f400f803e009440f90330c0e1d643728753187e29c43578257001e3e9c20180f3006e)) (q (ReplayFast.packedGroup 1 0x16142be80b11f7e0012003c0092676001c9394005800a3a02000cdd90001002e2f180008013001414a40079b3a0002002c0011f56185401681a9005e) (ReplayFast.packedGroup 0 0x724e6002c001800106c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25460 : (runProg 6 (evenMask 217) (s25460,get4 s25460 0) p25460).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2566 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2573 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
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
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4225 := (m.poolC true [21, 47] [2] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4285 := (m.poolC true [25, 47] [2] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4309 := (m.poolC true [25, 62] [2] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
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
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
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
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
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
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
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
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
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
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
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
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  intro h20 h28 h30 h64 h68 h76 h78 h84 h90 h93 h102 h104 h107 h120 h127 h128
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u38 := (R u102 Z1924 102)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u110 := (R u126 (R u102 (R u78 Z2394 78) 102) 126)
  have u118 := (R u126 (R u120 (R u102 Z2812 102) 120) 126)
  have good : Claims4 f s25460 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z4436 u107 107),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1104,(R Z5361 u90 90),Z1104,Z1104⟩,⟨Z2242,Z5838,Z2242,Z2242⟩,(R u62 (R u57 Z3125 57) 62)⟩,⟨⟨(R u7 Z309 7),(R (R Z4793 u76 76) u90 90),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1378,Z5465,Z1378,Z1378⟩,⟨(R (R Z2452 u107 107) u127 127),(R (R Z6550 u28 28) u104 104),(R (R Z2452 u107 107) u127 127),(R (R Z2452 u107 107) u127 127)⟩,Z3528⟩,⟨⟨Z553,(R Z4885 u76 76),Z553,Z553⟩,⟨Z1712,(R Z5573 u93 93),Z1712,Z1712⟩,⟨Z2660,Z7334,Z2660,Z2660⟩,Z3754⟩,⟨⟨(R u65 Z849 65),(R Z5276 u127 127),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R u102 Z1972 102) u104 104) u110 110),Z5693,(R (R (R u102 Z1972 102) u104 104) u110 110),(R (R (R u102 Z1972 102) u104 104) u110 110)⟩,(R (R u120 (R (R Z2928 u104 104) u118 118) 120) u128 128),(R Z4031 u76 76)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R Z4607 u107 107),(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R u7 Z1148 7),(R (R (R Z5389 u90 90) u107 107) u127 127),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2258,(R Z5868 u127 127),Z2258,Z2258⟩,(R Z3234 u64 64)⟩,⟨⟨(R u7 Z337 7),(R (R Z4813 u76 76) u93 93),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1469 u30 30),(R Z5493 u127 127),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2507,Z6708,Z2507,Z2507⟩,Z3593⟩,⟨⟨(R u78 Z695 78),(R Z5202 u90 90),(R u78 Z695 78),(R u78 Z695 78)⟩,⟨Z1752,Z5610,Z1752,Z1752⟩,⟨(R u20 Z2686 20),(R Z7568 u28 28),(R u20 Z2686 20),(R u20 Z2686 20)⟩,Z3789⟩,⟨⟨(R (R Z911 u84 84) u90 90),(R Z5297 u127 127),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u71 Z2016 71),Z5762,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2950 121),Z4232⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4675,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u20 Z1199 20),(R Z5408 u90 90),(R u20 Z1199 20),(R u20 Z1199 20)⟩,⟨Z2299,Z6244,Z2299,Z2299⟩,Z3373⟩,⟨⟨(R u65 Z418 65),(R Z4834 u76 76),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1585,(R (R Z5523 u93 93) u107 107),Z1585,Z1585⟩,⟨Z2566,(R Z6972 u28 28),Z2566,Z2566⟩,Z3642⟩,⟨⟨(R u7 Z725 7),(R Z5222 u93 93),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1815 u67 67) u107 107),Z5630,(R (R Z1815 u67 67) u107 107),(R (R Z1815 u67 67) u107 107)⟩,⟨Z2740,(R Z7648 u28 28),Z2740,Z2740⟩,Z3858⟩,⟨⟨(R u20 Z974 20),(R Z5319 u90 90),(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u121 Z2117 121),Z5784,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u62 (R u57 Z2970 57) 62),(R Z4288 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4774 u76 76),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1254 57),Z5433,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u62 Z2354 62),Z6394,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3446⟩,⟨⟨(R (R Z490 u76 76) u90 90),(R Z4864 u76 76),(R (R Z490 u76 76) u90 90),(R (R Z490 u76 76) u90 90)⟩,⟨(R Z1656 u128 128),(R (R Z5553 u93 93) u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2620,Z7176,Z2620,Z2620⟩,Z3710⟩,⟨⟨(R Z780 u14 14),Z5242,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨Z1858,Z5665,Z1858,Z1858⟩,⟨Z2836,(R (R Z7759 u28 28) u104 104),Z2836,Z2836⟩,Z3880⟩,⟨⟨Z1072,(R (R (R Z5339 u90 90) u93 93) u127 127),Z1072,Z1072⟩,⟨Z2162,(R Z5809 u107 107),Z2162,Z2162⟩,(R u121 Z3046 121),(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4456,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1113,(R Z5375 u90 90),Z1113,Z1113⟩,⟨Z2246,Z5843,Z2246,Z2246⟩,(R u126 (R u121 Z3155 121) 126)⟩,⟨⟨(R u71 Z320 71),(R (R (R Z4798 u76 76) u90 90) u127 127),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1389,Z5471,Z1389,Z1389⟩,⟨Z2458,(R Z6562 u28 28),Z2458,Z2458⟩,Z3563⟩,⟨⟨(R Z621 u14 14),(R Z4892 u76 76),(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R Z1734 u38 38),(R (R Z5580 u93 93) u127 127),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2664,Z7379,Z2664,Z2664⟩,Z3760⟩,⟨⟨(R u65 Z856 65),(R Z5280 u107 107),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R Z5701 u127 127),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1976 102) u104 104) u110 110) u118 118)⟩,(R u57 Z2938 57),(R Z4191 u90 90)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4631,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u71 Z1163 71),(R Z5393 u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2262,Z6056,Z2262,Z2262⟩,Z3319⟩,⟨⟨(R u7 Z344 7),(R (R Z4818 u76 76) u93 93),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u126 Z1541 126),Z5501,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u57 Z2518 57),Z6916,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3611⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z5207 u90 90) u127 127),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨(R u102 Z1756 102),Z5615,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R u120 Z2697 120),(R Z7590 u28 28),(R u120 Z2697 120),(R u120 Z2697 120)⟩,Z3806⟩,⟨⟨(R (R Z916 u84 84) u90 90),(R Z5302 u127 127),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u71 Z2022 71),Z5768,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2954 121),(R Z4255 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),Z4703,(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z188 u67 67) 68) u76 76) u84 84)⟩,⟨Z1222,(R (R Z5414 u90 90) u127 127),Z1222,Z1222⟩,⟨Z2318,Z6292,Z2318,Z2318⟩,Z3384⟩,⟨⟨(R u65 Z427 65),(R (R Z4840 u76 76) u107 107),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5530 u93 93),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨Z2579,(R Z6997 u28 28),Z2579,Z2579⟩,Z3658⟩,⟨⟨(R u71 Z740 71),(R Z5227 u93 93),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1819,Z5634,Z1819,Z1819⟩,⟨Z2745,Z7676,Z2745,Z2745⟩,Z3862⟩,⟨⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R Z5325 u90 90),(R (R u20 (R Z994 u4 4) 20) u28 28),(R (R u20 (R Z994 u4 4) 20) u28 28)⟩,⟨(R Z2131 u107 107),(R Z5790 u107 107),(R Z2131 u107 107),(R Z2131 u107 107)⟩,(R u126 (R u121 Z2996 121) 126),(R Z4307 u90 90)⟩⟩,⟨⟨⟨(R Z268 u14 14),(R Z4778 u76 76),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R (R Z1310 u28 28) u30 30),Z5437,(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2404,Z6448,Z2404,Z2404⟩,Z3501⟩,⟨⟨Z503,(R (R Z4869 u76 76) u107 107),Z503,Z503⟩,⟨(R u1 Z1666 1),(R Z5559 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2635,Z7225,Z2635,Z2635⟩,Z3716⟩,⟨⟨(R u78 Z798 78),(R Z5249 u107 107),(R u78 Z798 78),(R u78 Z798 78)⟩,⟨(R Z1865 u104 104),(R Z5672 u107 107),(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨Z2843,(R Z7767 u28 28),Z2843,Z2843⟩,Z3884⟩,⟨⟨Z1076,(R Z5344 u90 90),Z1076,Z1076⟩,⟨(R Z2185 u110 110),Z5817,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R Z3092 u64 64),(R (R Z4387 u93 93) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4505,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1127 u118 118),(R Z5380 u90 90),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z2250,(R Z5849 u127 127),Z2250,Z2250⟩,(R u62 Z3191 62)⟩,⟨⟨(R u71 Z325 71),(R Z4803 u76 76),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1393,(R Z5476 u107 107),Z1393,Z1393⟩,⟨(R Z2475 u64 64),Z6600,(R Z2475 u64 64),(R Z2475 u64 64)⟩,Z3569⟩,⟨⟨(R Z651 u93 93),(R (R Z4903 u76 76) u127 127),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1740,Z5588,Z1740,Z1740⟩,⟨Z2669,Z7499,Z2669,Z2669⟩,Z3776⟩,⟨⟨(R u20 Z868 20),Z5286,(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R u7 Z1986 7),(R Z5753 u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R u57 Z2942 57),Z4203⟩⟩,⟨⟨⟨(R u68 (R u65 Z63 65) 68),(R Z4645 u127 127),(R u68 (R u65 Z63 65) 68),(R u68 (R u65 Z63 65) 68)⟩,⟨(R u71 Z1171 71),(R Z5398 u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2285,Z6100,Z2285,Z2285⟩,Z3323⟩,⟨⟨(R u71 (R u68 Z366 68) 71),(R (R Z4822 u76 76) u93 93),(R u71 (R u68 Z366 68) 71),(R u71 (R u68 Z366 68) 71)⟩,⟨Z1554,(R Z5511 u93 93),Z1554,Z1554⟩,⟨(R u121 Z2542 121),(R Z6927 u104 104),(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3616⟩,⟨⟨(R u7 Z710 7),Z5212,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1767,(R Z5619 u107 107),Z1767,Z1767⟩,⟨(R u120 Z2704 120),(R Z7594 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩,Z3824⟩,⟨⟨Z958,Z5308,Z958,Z958⟩,⟨(R (R Z2054 u38 38) u56 56),(R Z5773 u127 127),(R (R Z2054 u38 38) u56 56),(R (R Z2054 u38 38) u56 56)⟩,(R u121 Z2958 121),(R Z4264 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),Z4716,(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z192 u67 67) 68) u76 76) u84 84)⟩,⟨(R Z1229 u84 84),(R Z5421 u93 93),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨Z2332,Z6348,Z2332,Z2332⟩,Z3390⟩,⟨⟨Z440,(R Z4845 u76 76),Z440,Z440⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5544 u93 93),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2585,Z7018,Z2585,Z2585⟩,Z3668⟩,⟨⟨(R u71 Z748 71),(R Z5231 u93 93),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1829,Z5639,Z1829,Z1829⟩,⟨(R Z2766 u118 118),(R (R Z7736 u28 28) u104 104),(R Z2766 u118 118),(R Z2766 u118 118)⟩,Z3868⟩,⟨⟨Z1025,(R (R Z5330 u90 90) u93 93),Z1025,Z1025⟩,⟨Z2147,(R Z5797 u107 107),Z2147,Z2147⟩,(R u57 Z3021 57),(R Z4315 u93 93)⟩⟩,⟨⟨⟨(R u78 Z287 78),(R (R Z4784 u76 76) u90 90),(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1341,(R Z5445 u107 107),Z1341,Z1341⟩,⟨Z2415,(R Z6476 u104 104),Z2415,Z2415⟩,Z3509⟩,⟨⟨Z531,(R (R Z4874 u76 76) u107 107),Z531,Z531⟩,⟨(R u65 Z1692 65),(R Z5564 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2644,Z7274,Z2644,Z2644⟩,Z3722⟩,⟨⟨(R Z809 u76 76),(R Z5257 u127 127),(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1895 u38 38),(R Z5678 u107 107),(R Z1895 u38 38),(R Z1895 u38 38)⟩,(R u120 Z2854 120),(R (R Z3985 u76 76) u90 90)⟩,⟨⟨Z1083,(R Z5348 u90 90),Z1083,Z1083⟩,⟨Z2196,Z5823,Z2196,Z2196⟩,Z3105,(R Z4399 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4571,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u7 Z1139 7),(R (R Z5384 u90 90) u107 107),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2254,Z5858,Z2254,Z2254⟩,(R (R u126 (R (R Z3210 u110 110) u118 118) 126) u128 128)⟩,⟨⟨(R u71 Z332 71),(R Z4807 u76 76),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1443 u76 76) u90 90),Z5481,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨(R (R (R Z2501 u104 104) u110 110) u128 128),(R Z6688 u104 104),(R (R (R Z2501 u104 104) u110 110) u128 128),(R (R (R Z2501 u104 104) u110 110) u128 128)⟩,Z3575⟩,⟨⟨(R u78 Z683 78),(R Z5198 u90 90),(R u78 Z683 78),(R u78 Z683 78)⟩,⟨Z1746,Z5596,Z1746,Z1746⟩,⟨(R u20 Z2676 20),(R Z7527 u28 28),(R u20 Z2676 20),(R u20 Z2676 20)⟩,Z3783⟩,⟨⟨(R u20 Z879 20),Z5292,(R u20 Z879 20),(R u20 Z879 20)⟩,⟨(R u7 Z1993 7),(R Z5757 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2946 57),Z4223⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4655,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1182,(R Z5403 u90 90),Z1182,Z1182⟩,⟨(R (R Z2292 u76 76) u107 107),Z6174,(R (R Z2292 u76 76) u107 107),(R (R Z2292 u76 76) u107 107)⟩,Z3337⟩,⟨⟨(R u1 Z396 1),(R Z4828 u76 76),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1566,(R Z5515 u93 93),Z1566,Z1566⟩,⟨(R u121 Z2550 121),Z6959,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3632⟩,⟨⟨(R u7 Z719 7),Z5216,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1794,(R (R Z5624 u107 107) u127 127),Z1794,Z1794⟩,⟨Z2719,Z7616,Z2719,Z2719⟩,Z3837⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z5314 u90 90),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,⟨(R u57 Z2086 57),(R Z5778 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u121 Z2962 121),(R (R Z4280 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4769 u76 76),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u57 Z1245 57),(R Z5425 u93 93),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R Z2344 u110 110),Z6370,(R Z2344 u110 110),(R Z2344 u110 110)⟩,Z3425⟩,⟨⟨(R Z462 u14 14),(R Z4860 u76 76),(R Z462 u14 14),(R Z462 u14 14)⟩,⟨Z1646,(R Z5549 u93 93),Z1646,Z1646⟩,⟨(R Z2611 u118 118),(R Z7085 u28 28),(R Z2611 u118 118),(R Z2611 u118 118)⟩,Z3691⟩,⟨⟨Z758,(R Z5238 u107 107),Z758,Z758⟩,⟨Z1846,(R Z5646 u127 127),Z1846,Z1846⟩,⟨(R u62 Z2777 62),(R Z7750 u28 28),(R u62 Z2777 62),(R u62 Z2777 62)⟩,Z3876⟩,⟨⟨Z1046,(R (R Z5334 u90 90) u93 93),Z1046,Z1046⟩,⟨Z2157,(R Z5802 u107 107),Z2157,Z2157⟩,(R u57 Z3031 57),Z4340⟩⟩,⟨⟨⟨(R u102 (R u78 Z291 78) 102),(R (R Z4789 u76 76) u90 90),(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨(R Z1365 u28 28),Z5450,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2431,(R Z6534 u28 28),Z2431,Z2431⟩,Z3517⟩,⟨⟨(R (R (R Z544 u67 67) u76 76) u107 107),(R Z4881 u76 76),(R (R (R Z544 u67 67) u76 76) u107 107),(R (R (R Z544 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1700 65),(R Z5568 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2652,Z7320,Z2652,Z2652⟩,Z3738⟩,⟨⟨(R u65 Z840 65),Z5271,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1903 102),(R Z5686 u127 127),(R u102 Z1903 102),(R u102 Z1903 102)⟩,(R Z2877 u127 127),(R (R Z4015 u76 76) u107 107)⟩,⟨⟨(R Z1100 u30 30),(R (R Z5354 u90 90) u107 107),(R Z1100 u30 30),(R Z1100 u30 30)⟩,⟨Z2210,Z5830,Z2210,Z2210⟩,(R Z3119 u128 128),(R Z4415 u93 93)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4443,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1105,(R (R Z5362 u90 90) u127 127),Z1105,Z1105⟩,⟨Z2243,Z5839,Z2243,Z2243⟩,(R u62 (R u57 Z3129 57) 62)⟩,⟨⟨(R u7 Z311 7),(R (R Z4794 u76 76) u90 90),(R u7 Z311 7),(R u7 Z311 7)⟩,⟨Z1381,Z5466,Z1381,Z1381⟩,⟨(R (R Z2453 u107 107) u127 127),(R Z6554 u28 28),(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3530⟩,⟨⟨Z559,(R Z4887 u76 76),Z559,Z559⟩,⟨Z1720,(R Z5575 u93 93),Z1720,Z1720⟩,⟨Z2661,(R Z7338 u104 104),Z2661,Z2661⟩,Z3756⟩,⟨⟨(R u65 Z851 65),(R Z5277 u107 107),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R (R (R u102 Z1973 102) u104 104) u118 118),Z5696,(R (R (R u102 Z1973 102) u104 104) u118 118),(R (R (R u102 Z1973 102) u104 104) u118 118)⟩,(R (R u120 (R Z2929 u104 104) 120) u128 128),(R Z4041 u76 76)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4619 u107 107) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1149 7),(R Z5390 u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2259,(R Z5871 u127 127),Z2259,Z2259⟩,(R Z3235 u64 64)⟩,⟨⟨(R u7 Z338 7),(R (R Z4814 u76 76) u93 93),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1470 u30 30),Z5494,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R u57 Z2509 57),Z6712,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3594⟩,⟨⟨(R (R u78 Z700 78) u110 110),(R Z5203 u90 90),(R (R u78 Z700 78) u110 110),(R (R u78 Z700 78) u110 110)⟩,⟨Z1753,Z5611,Z1753,Z1753⟩,⟨(R u120 Z2693 120),(R Z7578 u28 28),(R u120 Z2693 120),(R u120 Z2693 120)⟩,Z3801⟩,⟨⟨(R (R Z912 u84 84) u90 90),Z5298,(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u71 Z2018 71),Z5764,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2951 121),Z4235⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4687,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1210,(R Z5410 u90 90),Z1210,Z1210⟩,⟨Z2308,Z6248,Z2308,Z2308⟩,Z3375⟩,⟨⟨(R u65 Z421 65),(R Z4836 u76 76),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5525 u93 93),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨Z2572,Z6973,Z2572,Z2572⟩,Z3644⟩,⟨⟨(R u71 Z733 71),(R Z5223 u93 93),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1816 u67 67) u107 107),(R Z5631 u127 127),(R (R Z1816 u67 67) u107 107),(R (R Z1816 u67 67) u107 107)⟩,⟨Z2741,(R Z7649 u28 28),Z2741,Z2741⟩,Z3859⟩,⟨⟨(R u20 Z977 20),(R Z5320 u90 90),(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u121 Z2119 121),(R Z5785 u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u62 (R u57 Z2971 57) 62),(R Z4291 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4775 u76 76) u107 107),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u121 Z1276 121),(R Z5434 u107 107),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u62 Z2360 62),Z6400,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3447⟩,⟨⟨Z493,(R Z4866 u76 76),Z493,Z493⟩,⟨(R Z1658 u128 128),(R (R Z5554 u93 93) u107 107),(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨Z2623,Z7189,Z2623,Z2623⟩,Z3712⟩,⟨⟨(R u78 Z787 78),Z5243,(R u78 Z787 78),(R u78 Z787 78)⟩,⟨(R u68 Z1859 68),Z5666,(R u68 Z1859 68),(R u68 Z1859 68)⟩,⟨Z2837,(R Z7763 u28 28),Z2837,Z2837⟩,Z3881⟩,⟨⟨(R Z1073 u93 93),(R Z5340 u90 90),(R Z1073 u93 93),(R Z1073 u93 93)⟩,⟨Z2164,(R (R Z5810 u107 107) u127 127),Z2164,Z2164⟩,(R u121 Z3048 121),(R Z4371 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4463,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1116,(R Z5376 u90 90),Z1116,Z1116⟩,⟨Z2247,Z5845,Z2247,Z2247⟩,(R u126 (R u121 Z3156 121) 126)⟩,⟨⟨(R u71 Z321 71),(R (R Z4799 u76 76) u93 93),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1390,(R Z5472 u127 127),Z1390,Z1390⟩,⟨Z2463,(R Z6564 u28 28),Z2463,Z2463⟩,Z3564⟩,⟨⟨(R u78 Z629 78),(R (R Z4893 u76 76) u127 127),(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R Z1735 u38 38),(R Z5582 u93 93),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2665,(R Z7413 u28 28),Z2665,Z2665⟩,Z3762⟩,⟨⟨Z859,(R Z5283 u107 107),Z859,Z859⟩,⟨Z1977,Z5703,Z1977,Z1977⟩,(R u57 Z2939 57),Z4195⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4635,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1165 71),(R Z5395 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2279,(R Z6062 u28 28),Z2279,Z2279⟩,Z3320⟩,⟨⟨(R u71 (R u68 Z361 68) 71),(R (R Z4819 u76 76) u93 93),(R u71 (R u68 Z361 68) 71),(R u71 (R u68 Z361 68) 71)⟩,⟨(R u126 (R u78 Z1542 78) 126),(R Z5502 u127 127),(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨(R u121 Z2535 121),Z6917,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3613⟩,⟨⟨(R (R u78 Z704 78) u110 110),(R Z5208 u93 93),(R (R u78 Z704 78) u110 110),(R (R u78 Z704 78) u110 110)⟩,⟨(R u102 Z1757 102),(R Z5616 u127 127),(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R u120 Z2698 120),(R Z7591 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩,Z3809⟩,⟨⟨Z917,Z5303,Z917,Z917⟩,⟨(R u71 Z2023 71),Z5769,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2955 121),(R (R Z4259 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R u68 (R Z189 u67 67) 68) u76 76),Z4704,(R (R u68 (R Z189 u67 67) 68) u76 76),(R (R u68 (R Z189 u67 67) 68) u76 76)⟩,⟨(R u120 Z1223 120),(R (R Z5417 u90 90) u127 127),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨Z2319,Z6294,Z2319,Z2319⟩,Z3385⟩,⟨⟨(R u65 Z428 65),(R Z4841 u76 76),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1606,(R (R Z5531 u93 93) u127 127),Z1606,Z1606⟩,⟨Z2581,Z7002,Z2581,Z2581⟩,Z3661⟩,⟨⟨(R u71 Z742 71),(R Z5228 u93 93),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1820,Z5636,Z1820,Z1820⟩,⟨Z2758,(R Z7690 u28 28),Z2758,Z2758⟩,Z3863⟩,⟨⟨(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R Z5326 u90 90) u127 127),(R (R u20 (R Z995 u4 4) 20) u28 28),(R (R u20 (R Z995 u4 4) 20) u28 28)⟩,⟨Z2136,(R Z5794 u107 107),Z2136,Z2136⟩,(R u126 (R u121 Z2997 121) 126),(R (R Z4309 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z269 u14 14) u38 38),(R Z4779 u76 76),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R (R Z1311 u28 28) u30 30),Z5438,(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2407,(R Z6454 u28 28),Z2407,Z2407⟩,Z3503⟩,⟨⟨Z514,(R (R Z4870 u76 76) u107 107),Z514,Z514⟩,⟨(R u1 Z1668 1),(R Z5560 u93 93),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2637,(R Z7253 u28 28),Z2637,Z2637⟩,Z3718⟩,⟨⟨(R u78 Z799 78),Z5250,(R u78 Z799 78),(R u78 Z799 78)⟩,⟨Z1871,(R Z5673 u107 107),Z1871,Z1871⟩,⟨(R Z2848 u56 56),(R Z7768 u28 28),(R Z2848 u56 56),(R Z2848 u56 56)⟩,Z3885⟩,⟨⟨Z1077,(R Z5345 u90 90),Z1077,Z1077⟩,⟨(R Z2187 u110 110),Z5819,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3093 u28 28) u64 64),(R Z4391 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4507,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1128 u118 118),(R (R Z5381 u90 90) u127 127),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z2251,(R Z5852 u127 127),Z2251,Z2251⟩,(R (R u62 (R Z3194 u30 30) 62) u64 64)⟩,⟨⟨(R u71 Z326 71),(R (R Z4804 u76 76) u107 107),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1427,(R Z5477 u107 107),Z1427,Z1427⟩,⟨(R Z2477 u64 64),Z6628,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3570⟩,⟨⟨(R u78 Z679 78),(R Z5193 u90 90),(R u78 Z679 78),(R u78 Z679 78)⟩,⟨Z1741,(R Z5589 u107 107),Z1741,Z1741⟩,⟨(R u20 Z2670 20),(R Z7502 u28 28),(R u20 Z2670 20),(R u20 Z2670 20)⟩,Z3778⟩,⟨⟨Z873,Z5288,Z873,Z873⟩,⟨(R u7 Z1987 7),(R Z5754 u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R u57 Z2943 57),Z4215⟩⟩,⟨⟨⟨(R u68 (R u65 Z64 65) 68),(R Z4647 u127 127),(R u68 (R u65 Z64 65) 68),(R u68 (R u65 Z64 65) 68)⟩,⟨(R u71 Z1172 71),(R Z5399 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R Z2289 u107 107),Z6116,(R Z2289 u107 107),(R Z2289 u107 107)⟩,Z3328⟩,⟨⟨(R u71 Z368 71),(R (R Z4824 u76 76) u93 93),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1556,(R (R Z5512 u93 93) u107 107),Z1556,Z1556⟩,⟨(R u121 Z2544 121),Z6929,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3618⟩,⟨⟨(R u7 Z713 7),(R Z5213 u107 107),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1773,(R Z5620 u107 107),Z1773,Z1773⟩,⟨Z2706,(R Z7595 u28 28),Z2706,Z2706⟩,Z3830⟩,⟨⟨Z961,(R Z5309 u127 127),Z961,Z961⟩,⟨(R Z2055 u56 56),Z5774,(R Z2055 u56 56),(R Z2055 u56 56)⟩,(R u121 Z2959 121),(R Z4267 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 Z193 68) u76 76) u84 84),(R Z4719 u127 127),(R (R (R u68 Z193 68) u76 76) u84 84),(R (R (R u68 Z193 68) u76 76) u84 84)⟩,⟨Z1235,(R (R Z5422 u93 93) u107 107),Z1235,Z1235⟩,⟨Z2336,Z6354,Z2336,Z2336⟩,Z3415⟩,⟨⟨Z456,(R Z4847 u76 76),Z456,Z456⟩,⟨Z1637,(R Z5545 u93 93),Z1637,Z1637⟩,⟨Z2586,Z7019,Z2586,Z2586⟩,Z3670⟩,⟨⟨(R u71 Z749 71),(R Z5233 u93 93),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1830,Z5641,Z1830,Z1830⟩,⟨(R Z2767 u118 118),(R Z7737 u28 28),(R Z2767 u118 118),(R Z2767 u118 118)⟩,Z3873⟩,⟨⟨Z1032,(R (R (R Z5331 u90 90) u93 93) u107 107),Z1032,Z1032⟩,⟨Z2149,(R Z5798 u107 107),Z2149,Z2149⟩,(R u57 Z3022 57),Z4319⟩⟩,⟨⟨⟨(R u102 (R u78 Z288 78) 102),(R (R (R Z4785 u76 76) u90 90) u93 93),(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1358,Z5446,Z1358,Z1358⟩,⟨Z2423,Z6484,Z2423,Z2423⟩,Z3510⟩,⟨⟨(R (R Z540 u67 67) u76 76),(R (R (R Z4875 u76 76) u107 107) u127 127),(R (R Z540 u67 67) u76 76),(R (R Z540 u67 67) u76 76)⟩,⟨(R u65 Z1694 65),(R (R Z5565 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2645,Z7276,Z2645,Z2645⟩,Z3733⟩,⟨⟨(R u1 Z817 1),(R Z5268 u107 107),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u102 Z1899 102),(R (R Z5679 u107 107) u127 127),(R u102 Z1899 102),(R u102 Z1899 102)⟩,(R u120 Z2855 120),(R (R Z3987 u76 76) u90 90)⟩,⟨⟨Z1088,(R Z5350 u90 90),Z1088,Z1088⟩,⟨Z2198,Z5824,Z2198,Z2198⟩,Z3107,(R Z4400 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z4591 u107 107),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u7 Z1141 7),(R (R Z5385 u90 90) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2255,(R Z5859 u127 127),Z2255,Z2255⟩,Z3231⟩,⟨⟨(R u71 (R Z333 u67 67) 71),(R Z4809 u76 76),(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5482,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨(R (R Z2503 u110 110) u128 128),Z6692,(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3579⟩,⟨⟨(R u78 Z686 78),(R (R Z5199 u90 90) u107 107),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨(R u102 Z1749 102),(R Z5597 u127 127),(R u102 Z1749 102),(R u102 Z1749 102)⟩,⟨Z2680,(R Z7529 u28 28),Z2680,Z2680⟩,Z3784⟩,⟨⟨Z882,Z5293,Z882,Z882⟩,⟨(R u7 Z1995 7),(R Z5759 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2947 57),Z4225⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4659,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1184,(R Z5404 u90 90),Z1184,Z1184⟩,⟨(R (R Z2293 u76 76) u107 107),Z6188,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,Z3339⟩,⟨⟨(R u1 Z398 1),(R (R Z4829 u76 76) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1569,(R Z5516 u93 93),Z1569,Z1569⟩,⟨(R u121 Z2551 121),(R Z6961 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3633⟩,⟨⟨(R u7 Z720 7),Z5217,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1797,Z5625,Z1797,Z1797⟩,⟨Z2723,Z7628,Z2723,Z2723⟩,Z3840⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z5315 u90 90),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,⟨(R u57 Z2089 57),Z5779,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u121 Z2963 121),(R Z4283 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4770 u76 76) u93 93),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u57 Z1248 57),(R Z5426 u93 93),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R Z2345 u110 110),Z6374,(R Z2345 u110 110),(R Z2345 u110 110)⟩,Z3427⟩,⟨⟨(R Z465 u14 14),(R Z4861 u76 76),(R Z465 u14 14),(R Z465 u14 14)⟩,⟨Z1649,(R (R Z5550 u93 93) u127 127),Z1649,Z1649⟩,⟨(R Z2612 u118 118),(R Z7097 u28 28),(R Z2612 u118 118),(R Z2612 u118 118)⟩,Z3696⟩,⟨⟨Z776,Z5239,Z776,Z776⟩,⟨(R u68 Z1848 68),Z5648,(R u68 Z1848 68),(R u68 Z1848 68)⟩,⟨(R u62 Z2781 62),(R Z7752 u28 28),(R u62 Z2781 62),(R u62 Z2781 62)⟩,Z3877⟩,⟨⟨Z1053,(R (R Z5335 u90 90) u93 93),Z1053,Z1053⟩,⟨Z2159,(R Z5805 u107 107),Z2159,Z2159⟩,(R u57 Z3032 57),Z4347⟩⟩,⟨⟨⟨(R u102 (R u78 Z293 78) 102),(R (R (R Z4790 u76 76) u90 90) u107 107),(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1369,Z5452,Z1369,Z1369⟩,⟨(R (R Z2448 u107 107) u127 127),(R Z6536 u28 28),(R (R Z2448 u107 107) u127 127),(R (R Z2448 u107 107) u127 127)⟩,Z3519⟩,⟨⟨(R (R Z545 u67 67) u107 107),(R (R Z4882 u76 76) u127 127),(R (R Z545 u67 67) u107 107),(R (R Z545 u67 67) u107 107)⟩,⟨(R u65 Z1701 65),(R Z5570 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2655,(R Z7322 u28 28),Z2655,Z2655⟩,Z3739⟩,⟨⟨(R u65 Z843 65),Z5272,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u102 Z1905 102),Z5687,(R u102 Z1905 102),(R u102 Z1905 102)⟩,(R u120 Z2911 120),(R Z4019 u76 76)⟩,⟨⟨(R Z1101 u30 30),(R Z5355 u90 90),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z2212,(R Z5831 u127 127),Z2212,Z2212⟩,(R Z3120 u128 128),(R (R Z4419 u93 93) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4447,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1107,(R (R Z5373 u90 90) u107 107),Z1107,Z1107⟩,⟨Z2244,Z5841,Z2244,Z2244⟩,(R u62 (R u57 Z3130 57) 62)⟩,⟨⟨(R u7 Z317 7),(R (R Z4795 u76 76) u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1384,Z5467,Z1384,Z1384⟩,⟨Z2454,(R Z6556 u28 28),Z2454,Z2454⟩,Z3531⟩,⟨⟨(R Z569 u28 28),(R (R Z4888 u76 76) u127 127),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1726,(R (R Z5576 u93 93) u127 127),Z1726,Z1726⟩,⟨Z2662,Z7340,Z2662,Z2662⟩,Z3758⟩,⟨⟨(R u65 Z853 65),(R Z5278 u107 107),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R Z5697 u127 127),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1974 102) u104 104) u110 110) u118 118)⟩,(R (R u120 (R (R Z2930 u104 104) u118 118) 120) u128 128),(R Z4044 u76 76)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4623,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u71 Z1158 71),(R Z5391 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2260,Z5950,Z2260,Z2260⟩,Z3317⟩,⟨⟨(R u7 Z342 7),(R (R Z4816 u76 76) u93 93),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1471 u30 30),Z5495,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R u57 Z2512 57),Z6905,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3595⟩,⟨⟨(R (R u78 Z701 78) u110 110),(R Z5204 u90 90),(R (R u78 Z701 78) u110 110),(R (R u78 Z701 78) u110 110)⟩,⟨Z1754,Z5612,Z1754,Z1754⟩,⟨Z2694,(R Z7588 u28 28),Z2694,Z2694⟩,Z3803⟩,⟨⟨(R Z913 u84 84),Z5299,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u71 Z2019 71),Z5766,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2952 121),Z4247⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4691 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u120 Z1212 120),(R (R Z5411 u90 90) u127 127),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨Z2310,Z6268,Z2310,Z2310⟩,Z3380⟩,⟨⟨(R u65 Z422 65),(R (R Z4837 u76 76) u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1602 u93 93) u127 127),(R Z5526 u93 93),(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2573,Z6975,Z2573,Z2573⟩,Z3645⟩,⟨⟨(R u71 Z736 71),(R Z5225 u93 93),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1817 u67 67) u107 107),Z5632,(R (R Z1817 u67 67) u107 107),(R (R Z1817 u67 67) u107 107)⟩,⟨Z2743,(R Z7650 u28 28),Z2743,Z2743⟩,Z3860⟩,⟨⟨(R u20 Z983 20),(R Z5321 u90 90),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u121 Z2126 121),(R Z5788 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u62 (R u57 Z2972 57) 62),(R Z4295 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4776 u76 76),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u121 Z1277 121),Z5435,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2401,(R Z6410 u28 28),Z2401,Z2401⟩,Z3469⟩,⟨⟨Z496,(R (R Z4867 u76 76) u127 127),Z496,Z496⟩,⟨Z1659,(R (R Z5557 u93 93) u107 107),Z1659,Z1659⟩,⟨Z2632,Z7213,Z2632,Z2632⟩,Z3713⟩,⟨⟨(R u78 Z788 78),Z5245,(R u78 Z788 78),(R u78 Z788 78)⟩,⟨(R u68 Z1860 68),Z5670,(R u68 Z1860 68),(R u68 Z1860 68)⟩,⟨Z2840,(R Z7764 u28 28),Z2840,Z2840⟩,Z3882⟩,⟨⟨(R Z1074 u93 93),(R Z5342 u90 90),(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2166,(R (R Z5813 u107 107) u127 127),Z2166,Z2166⟩,(R u121 Z3059 121),(R Z4375 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4467 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1124 u118 118),(R Z5377 u90 90),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z2248,(R Z5846 u127 127),Z2248,Z2248⟩,(R u62 Z3181 62)⟩,⟨⟨(R u71 Z322 71),(R Z4800 u76 76),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1391,(R Z5473 u107 107),Z1391,Z1391⟩,⟨Z2467,(R Z6568 u28 28),Z2467,Z2467⟩,Z3566⟩,⟨⟨(R u78 Z632 78),(R Z4896 u76 76),(R u78 Z632 78),(R u78 Z632 78)⟩,⟨(R Z1738 u38 38),(R (R Z5583 u93 93) u127 127),(R Z1738 u38 38),(R Z1738 u38 38)⟩,⟨Z2666,(R Z7449 u28 28),Z2666,Z2666⟩,Z3763⟩,⟨⟨Z864,(R (R Z5284 u107 107) u127 127),Z864,Z864⟩,⟨(R u7 Z1981 7),(R Z5704 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,(R u57 Z2940 57),(R Z4197 u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4641,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u71 Z1167 71),(R (R Z5396 u90 90) u127 127),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2280,Z6080,Z2280,Z2280⟩,Z3321⟩,⟨⟨(R u71 Z363 71),(R (R Z4820 u76 76) u93 93),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u126 (R u78 Z1546 78) 126),(R Z5505 u127 127),(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u121 Z2538 121),Z6920,(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3614⟩,⟨⟨Z705,Z5209,Z705,Z705⟩,⟨Z1762,(R Z5617 u107 107),Z1762,Z1762⟩,⟨Z2700,(R (R Z7592 u28 28) u104 104),Z2700,Z2700⟩,Z3821⟩,⟨⟨(R u20 Z926 20),Z5305,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R Z2052 u38 38),Z5770,(R Z2052 u38 38),(R Z2052 u38 38)⟩,(R u121 Z2956 121),(R (R Z4260 u90 90) u93 93)⟩⟩,⟨⟨⟨(R (R u68 (R Z190 u67 67) 68) u84 84),(R Z4707 u127 127),(R (R u68 (R Z190 u67 67) 68) u84 84),(R (R u68 (R Z190 u67 67) 68) u84 84)⟩,⟨(R u120 Z1224 120),(R Z5418 u93 93),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨Z2320,Z6304,Z2320,Z2320⟩,Z3386⟩,⟨⟨(R u65 Z430 65),(R Z4842 u76 76),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z5542 u93 93) u107 107),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2582,Z7006,Z2582,Z2582⟩,Z3663⟩,⟨⟨(R u71 Z745 71),(R Z5229 u93 93),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1823,(R Z5637 u127 127),Z1823,Z1823⟩,⟨Z2761,(R Z7693 u28 28),Z2761,Z2761⟩,Z3864⟩,⟨⟨(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R Z5327 u90 90) u93 93),(R (R u20 (R Z996 u4 4) 20) u28 28),(R (R u20 (R Z996 u4 4) 20) u28 28)⟩,⟨Z2140,(R (R Z5795 u107 107) u127 127),Z2140,Z2140⟩,(R u57 Z3019 57),(R (R Z4311 u90 90) u127 127)⟩⟩,⟨⟨⟨(R (R Z271 u14 14) u38 38),(R Z4780 u76 76),(R (R Z271 u14 14) u38 38),(R (R Z271 u14 14) u38 38)⟩,⟨(R Z1312 u28 28),Z5439,(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2409,Z6468,Z2409,Z2409⟩,Z3506⟩,⟨⟨Z515,(R (R Z4871 u76 76) u107 107),Z515,Z515⟩,⟨(R u1 Z1672 1),(R Z5561 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2640,(R Z7255 u28 28),Z2640,Z2640⟩,Z3719⟩,⟨⟨(R u78 Z800 78),Z5252,(R u78 Z800 78),(R u78 Z800 78)⟩,⟨(R Z1893 u38 38),(R Z5674 u107 107),(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2850 u56 56),Z7819,(R Z2850 u56 56),(R Z2850 u56 56)⟩,Z3886⟩,⟨⟨Z1079,(R Z5346 u90 90),Z1079,Z1079⟩,⟨(R Z2188 u110 110),Z5821,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3094 u28 28) u64 64),(R Z4396 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4555 u107 107),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z1132 7),(R (R Z5382 u90 90) u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2252,Z5855,Z2252,Z2252⟩,(R u126 Z3199 126)⟩,⟨⟨(R u71 Z330 71),(R Z4805 u76 76),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),(R Z5479 u107 107),(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨(R Z2480 u64 64),Z6652,(R Z2480 u64 64),(R Z2480 u64 64)⟩,Z3572⟩,⟨⟨(R u78 Z680 78),(R (R Z5194 u90 90) u93 93),(R u78 Z680 78),(R u78 Z680 78)⟩,⟨(R u102 Z1743 102),Z5591,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2674,(R Z7512 u28 28),Z2674,Z2674⟩,Z3780⟩,⟨⟨(R u20 Z875 20),Z5290,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R u7 Z1990 7),(R Z5755 u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R u57 Z2944 57),(R Z4219 u107 107)⟩⟩,⟨⟨⟨(R u68 (R u65 Z65 65) 68),(R Z4648 u127 127),(R u68 (R u65 Z65 65) 68),(R u68 (R u65 Z65 65) 68)⟩,⟨(R u71 Z1174 71),(R Z5401 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2290 u76 76) u107 107),(R Z6130 u28 28),(R (R Z2290 u76 76) u107 107),(R (R Z2290 u76 76) u107 107)⟩,Z3331⟩,⟨⟨Z387,(R (R (R Z4825 u76 76) u93 93) u127 127),Z387,Z387⟩,⟨Z1557,(R Z5513 u93 93),Z1557,Z1557⟩,⟨(R u121 Z2547 121),Z6931,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3619⟩,⟨⟨(R u7 Z714 7),Z5214,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1787,(R Z5621 u107 107),Z1787,Z1787⟩,⟨(R u120 Z2709 120),(R Z7596 u28 28),(R u120 Z2709 120),(R u120 Z2709 120)⟩,Z3833⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z5312 u127 127),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,⟨(R (R Z2056 u38 38) u56 56),Z5775,(R (R Z2056 u38 38) u56 56),(R (R Z2056 u38 38) u56 56)⟩,(R u121 Z2960 121),(R Z4275 u90 90)⟩⟩,⟨⟨⟨Z194,(R Z4731 u127 127),Z194,Z194⟩,⟨(R u57 Z1239 57),(R Z5423 u93 93),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2339,Z6356,Z2339,Z2339⟩,Z3417⟩,⟨⟨Z460,(R (R Z4848 u76 76) u127 127),Z460,Z460⟩,⟨Z1638,(R Z5546 u93 93),Z1638,Z1638⟩,⟨(R Z2607 u118 118),Z7021,(R Z2607 u118 118),(R Z2607 u118 118)⟩,Z3689⟩,⟨⟨(R u71 Z751 71),(R (R Z5234 u93 93) u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1835,(R Z5642 u127 127),Z1835,Z1835⟩,⟨(R Z2769 u118 118),(R Z7738 u28 28),(R Z2769 u118 118),(R Z2769 u118 118)⟩,Z3874⟩,⟨⟨Z1038,(R (R Z5332 u90 90) u93 93),Z1038,Z1038⟩,⟨Z2151,(R Z5800 u107 107),Z2151,Z2151⟩,(R u57 Z3029 57),Z4331⟩⟩,⟨⟨⟨(R u102 Z289 102),(R (R Z4786 u76 76) u90 90),(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R Z1363 u28 28),Z5447,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2427,Z6492,Z2427,Z2427⟩,Z3512⟩,⟨⟨(R (R (R Z541 u67 67) u76 76) u107 107),(R Z4876 u76 76),(R (R (R Z541 u67 67) u76 76) u107 107),(R (R (R Z541 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1695 65),(R Z5566 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2646,Z7294,Z2646,Z2646⟩,Z3735⟩,⟨⟨(R u1 Z823 1),Z5269,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1900 102),Z5680,(R u102 Z1900 102),(R u102 Z1900 102)⟩,(R u120 Z2857 120),(R (R Z3988 u76 76) u90 90)⟩,⟨⟨(R Z1097 u30 30),(R (R Z5351 u90 90) u127 127),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2202,Z5826,Z2202,Z2202⟩,Z3117,(R Z4403 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4595 u107 107),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u7 Z1143 7),(R (R Z5386 u90 90) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2256,(R Z5862 u127 127),Z2256,Z2256⟩,(R Z3232 u64 64)⟩,⟨⟨Z334,(R Z4811 u76 76),Z334,Z334⟩,⟨(R (R Z1445 u76 76) u84 84),Z5488,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R (R (R Z2504 u104 104) u110 110) u128 128),Z6700,(R (R (R Z2504 u104 104) u110 110) u128 128),(R (R (R Z2504 u104 104) u110 110) u128 128)⟩,Z3589⟩,⟨⟨(R u78 Z689 78),(R Z5200 u90 90),(R u78 Z689 78),(R u78 Z689 78)⟩,⟨(R u102 Z1750 102),(R Z5608 u107 107),(R u102 Z1750 102),(R u102 Z1750 102)⟩,⟨(R u20 Z2681 20),(R Z7530 u28 28),(R u20 Z2681 20),(R u20 Z2681 20)⟩,Z3786⟩,⟨⟨Z897,Z5294,Z897,Z897⟩,⟨(R u7 Z1996 7),(R (R Z5760 u107 107) u127 127),(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2948 57),Z4227⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4667,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u20 Z1193 20),(R Z5406 u90 90),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R Z2294 u76 76),(R Z6194 u28 28),(R Z2294 u76 76),(R Z2294 u76 76)⟩,Z3341⟩,⟨⟨(R u1 Z402 1),(R Z4830 u76 76),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨Z1574,(R Z5519 u93 93),Z1574,Z1574⟩,⟨Z2560,Z6962,Z2560,Z2560⟩,Z3635⟩,⟨⟨(R u7 Z722 7),Z5218,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R (R Z1813 u67 67) u107 107),Z5626,(R (R Z1813 u67 67) u107 107),(R (R Z1813 u67 67) u107 107)⟩,⟨Z2726,Z7630,Z2726,Z2726⟩,Z3841⟩,⟨⟨(R Z969 u67 67),(R Z5317 u90 90),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u57 Z2095 57),Z5781,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z2964 121),(R Z4285 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4771 u76 76),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u57 Z1250 57),(R Z5427 u93 93),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2346 u110 110),(R Z6382 u104 104),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3433⟩,⟨⟨(R u78 Z473 78),(R Z4862 u76 76),(R u78 Z473 78),(R u78 Z473 78)⟩,⟨(R Z1654 u128 128),(R (R Z5551 u93 93) u107 107),(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨Z2613,(R Z7133 u28 28),Z2613,Z2613⟩,Z3707⟩,⟨⟨Z777,Z5240,Z777,Z777⟩,⟨(R u68 Z1853 68),(R Z5652 u127 127),(R u68 Z1853 68),(R u68 Z1853 68)⟩,⟨(R u62 Z2790 62),(R Z7753 u28 28),(R u62 Z2790 62),(R u62 Z2790 62)⟩,Z3878⟩,⟨⟨Z1056,(R (R Z5336 u90 90) u93 93),Z1056,Z1056⟩,⟨Z2160,(R (R Z5806 u107 107) u127 127),Z2160,Z2160⟩,(R u57 Z3033 57),Z4351⟩⟩,⟨⟨⟨(R u7 Z304 7),(R (R Z4791 u76 76) u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1372,(R Z5453 u127 127),Z1372,Z1372⟩,⟨(R (R Z2450 u107 107) u127 127),(R Z6538 u28 28),(R (R Z2450 u107 107) u127 127),(R (R Z2450 u107 107) u127 127)⟩,Z3521⟩,⟨⟨Z547,(R Z4883 u76 76),Z547,Z547⟩,⟨(R u65 Z1703 65),(R (R Z5571 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7332,Z2657,Z2657⟩,Z3741⟩,⟨⟨(R u65 Z845 65),Z5273,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1923,Z5691,Z1923,Z1923⟩,(R (R u120 (R (R Z2925 u104 104) u118 118) 120) u128 128),(R Z4024 u76 76)⟩,⟨⟨(R Z1102 u30 30),(R Z5356 u90 90),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z2213,Z5833,Z2213,Z2213⟩,(R Z3123 u128 128),Z4429⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z4451,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1110,(R Z5374 u90 90),Z1110,Z1110⟩,⟨Z2245,(R Z5842 u127 127),Z2245,Z2245⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨(R u71 Z318 71),(R (R Z4797 u76 76) u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1388,Z5469,Z1388,Z1388⟩,⟨Z2455,(R Z6558 u28 28),Z2455,Z2455⟩,Z3534⟩,⟨⟨Z599,(R Z4889 u76 76),Z599,Z599⟩,⟨Z1732,(R Z5579 u93 93),Z1732,Z1732⟩,⟨Z2663,(R Z7358 u28 28),Z2663,Z2663⟩,Z3759⟩,⟨⟨(R u65 Z854 65),(R Z5279 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R u102 Z1975 102) u110 110) u118 118),Z5700,(R (R (R u102 Z1975 102) u110 110) u118 118),(R (R (R u102 Z1975 102) u110 110) u118 118)⟩,(R u57 Z2935 57),(R (R Z4047 u76 76) u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4627,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u71 Z1161 71),(R Z5392 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2261,Z6046,Z2261,Z2261⟩,Z3318⟩,⟨⟨(R u7 Z343 7),(R (R (R Z4817 u76 76) u93 93) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R Z1472 u30 30),(R Z5498 u127 127),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R u57 Z2516 57),Z6908,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3596⟩,⟨⟨(R (R u78 Z702 78) u110 110),(R Z5206 u90 90),(R (R u78 Z702 78) u110 110),(R (R u78 Z702 78) u110 110)⟩,⟨(R u102 Z1755 102),Z5613,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2695,(R Z7589 u28 28),Z2695,Z2695⟩,Z3805⟩,⟨⟨(R (R Z914 u84 84) u90 90),Z5301,(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R u71 Z2021 71),(R Z5767 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2953 121),(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4695,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u120 Z1217 120),(R Z5413 u90 90),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨Z2316,Z6272,Z2316,Z2316⟩,Z3382⟩,⟨⟨(R u65 Z424 65),(R Z4839 u76 76),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R (R Z1603 u93 93) u127 127),(R Z5528 u93 93),(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨Z2576,Z6979,Z2576,Z2576⟩,Z3656⟩,⟨⟨(R u71 Z739 71),(R (R Z5226 u93 93) u107 107),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1818,Z5633,Z1818,Z1818⟩,⟨Z2744,Z7671,Z2744,Z2744⟩,Z3861⟩,⟨⟨(R (R u20 Z992 20) u28 28),(R Z5323 u90 90),(R (R u20 Z992 20) u28 28),(R (R u20 Z992 20) u28 28)⟩,⟨(R u121 Z2128 121),(R Z5789 u107 107),(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 (R u121 Z2992 121) 126),(R Z4300 u90 90)⟩⟩,⟨⟨⟨Z247,(R Z4777 u76 76),Z247,Z247⟩,⟨Z1296,Z5436,Z1296,Z1296⟩,⟨Z2402,(R Z6412 u28 28),Z2402,Z2402⟩,Z3470⟩,⟨⟨Z500,(R (R Z4868 u76 76) u107 107),Z500,Z500⟩,⟨(R u1 Z1663 1),(R (R (R Z5558 u93 93) u107 107) u127 127),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2634,(R Z7217 u28 28),Z2634,Z2634⟩,Z3715⟩,⟨⟨Z794,(R Z5246 u127 127),Z794,Z794⟩,⟨(R u68 Z1864 68),(R Z5671 u127 127),(R u68 Z1864 68),(R u68 Z1864 68)⟩,⟨Z2842,(R Z7765 u28 28),Z2842,Z2842⟩,Z3883⟩,⟨⟨(R Z1075 u93 93),(R (R Z5343 u90 90) u107 107),(R Z1075 u93 93),(R Z1075 u93 93)⟩,⟨(R Z2183 u110 110),(R (R Z5816 u107 107) u127 127),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3071,(R Z4383 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4495,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1126 u118 118),(R Z5378 u90 90),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z2249,Z5848,Z2249,Z2249⟩,(R u62 Z3182 62)⟩,⟨⟨(R u71 Z324 71),(R Z4801 u76 76),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1392,(R Z5474 u107 107),Z1392,Z1392⟩,⟨Z2472,Z6592,Z2472,Z2472⟩,Z3568⟩,⟨⟨Z638,(R Z4899 u76 76),Z638,Z638⟩,⟨(R u102 Z1739 102),(R (R Z5586 u93 93) u127 127),(R u102 Z1739 102),(R u102 Z1739 102)⟩,⟨Z2668,(R Z7491 u28 28),Z2668,Z2668⟩,Z3775⟩,⟨⟨(R u20 Z866 20),Z5285,(R u20 Z866 20),(R u20 Z866 20)⟩,⟨(R u7 Z1984 7),(R Z5707 u127 127),(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R u57 Z2941 57),(R Z4199 u93 93)⟩⟩,⟨⟨⟨(R u68 (R u65 Z62 65) 68),Z4643,(R u68 (R u65 Z62 65) 68),(R u68 (R u65 Z62 65) 68)⟩,⟨(R u71 Z1169 71),(R Z5397 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2282,Z6088,Z2282,Z2282⟩,Z3322⟩,⟨⟨(R u71 (R u68 Z365 68) 71),(R (R Z4821 u76 76) u93 93),(R u71 (R u68 Z365 68) 71),(R u71 (R u68 Z365 68) 71)⟩,⟨Z1553,(R Z5509 u93 93),Z1553,Z1553⟩,⟨(R u121 Z2541 121),Z6923,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3615⟩,⟨⟨(R u7 Z707 7),Z5210,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1765,(R Z5618 u107 107),Z1765,Z1765⟩,⟨(R u120 Z2703 120),(R Z7593 u28 28),(R u120 Z2703 120),(R u120 Z2703 120)⟩,Z3823⟩,⟨⟨Z943,(R Z5306 u127 127),Z943,Z943⟩,⟨(R (R Z2053 u38 38) u56 56),Z5772,(R (R Z2053 u38 38) u56 56),(R (R Z2053 u38 38) u56 56)⟩,(R u121 Z2957 121),(R Z4263 u90 90)⟩⟩,⟨⟨⟨(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),Z4715,(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84),(R (R (R u68 (R Z191 u67 67) 68) u76 76) u84 84)⟩,⟨(R u120 Z1228 120),(R Z5419 u93 93),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨Z2321,(R Z6310 u28 28),Z2321,Z2321⟩,Z3388⟩,⟨⟨(R u65 Z431 65),(R Z4843 u76 76),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5543 u93 93),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2584,Z7008,Z2584,Z2584⟩,Z3665⟩,⟨⟨(R u71 Z746 71),(R Z5230 u93 93),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1824,Z5638,Z1824,Z1824⟩,⟨Z2764,(R Z7695 u28 28),Z2764,Z2764⟩,Z3866⟩,⟨⟨Z1023,(R (R Z5328 u90 90) u93 93),Z1023,Z1023⟩,⟨Z2141,(R Z5796 u107 107),Z2141,Z2141⟩,(R u57 Z3020 57),(R (R Z4312 u90 90) u127 127)⟩⟩,⟨⟨⟨(R u102 Z286 102),(R Z4782 u76 76),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨(R (R Z1314 u28 28) u30 30),Z5444,(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2413,Z6472,Z2413,Z2413⟩,Z3508⟩,⟨⟨Z519,(R (R Z4872 u76 76) u107 107),Z519,Z519⟩,⟨(R u65 Z1689 65),(R Z5562 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2643,Z7263,Z2643,Z2643⟩,Z3721⟩,⟨⟨Z804,Z5256,Z804,Z804⟩,⟨(R Z1894 u38 38),(R Z5676 u107 107),(R Z1894 u38 38),(R Z1894 u38 38)⟩,(R u120 Z2852 120),(R Z3983 u76 76)⟩,⟨⟨Z1080,(R Z5347 u90 90),Z1080,Z1080⟩,⟨Z2194,(R Z5822 u127 127),Z2194,Z2194⟩,(R (R Z3097 u28 28) u64 64),(R Z4397 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4559,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z1137 7),(R (R Z5383 u90 90) u107 107),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2253,(R Z5856 u127 127),Z2253,Z2253⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z331 71),(R Z4806 u76 76),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1442 u84 84) u90 90),(R (R Z5480 u107 107) u127 127),(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2487,Z6672,Z2487,Z2487⟩,Z3574⟩,⟨⟨(R u78 Z681 78),(R Z5195 u90 90),(R u78 Z681 78),(R u78 Z681 78)⟩,⟨(R u102 Z1744 102),Z5592,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R u20 Z2675 20),(R Z7524 u28 28),(R u20 Z2675 20),(R u20 Z2675 20)⟩,Z3782⟩,⟨⟨(R u20 Z877 20),(R Z5291 u127 127),(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R u7 Z1992 7),(R Z5756 u107 107),(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R u57 Z2945 57),Z4221⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u71 Z1175 71),(R (R Z5402 u90 90) u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R Z2291 u76 76) u107 107),Z6168,(R (R Z2291 u76 76) u107 107),(R (R Z2291 u76 76) u107 107)⟩,Z3333⟩,⟨⟨(R u1 Z389 1),(R Z4826 u76 76),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1560,(R Z5514 u93 93),Z1560,Z1560⟩,⟨(R u121 Z2548 121),(R Z6949 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3620⟩,⟨⟨(R u7 Z716 7),Z5215,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1788,(R Z5623 u107 107),Z1788,Z1788⟩,⟨(R Z2716 u84 84),Z7603,(R Z2716 u84 84),(R Z2716 u84 84)⟩,Z3835⟩,⟨⟨(R (R Z966 u67 67) u84 84),(R (R Z5313 u90 90) u93 93),(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,⟨Z2083,Z5777,Z2083,Z2083⟩,(R u121 Z2961 121),(R (R Z4279 u90 90) u107 107)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4768 u76 76) u90 90),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u57 Z1242 57),(R Z5424 u93 93),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R Z2342 u110 110),(R Z6362 u28 28),(R Z2342 u110 110),(R Z2342 u110 110)⟩,Z3422⟩,⟨⟨(R Z461 u14 14),(R (R Z4859 u76 76) u107 107),(R Z461 u14 14),(R Z461 u14 14)⟩,⟨Z1640,(R Z5547 u93 93),Z1640,Z1640⟩,⟨(R Z2608 u118 118),Z7035,(R Z2608 u118 118),(R Z2608 u118 118)⟩,Z3690⟩,⟨⟨Z754,Z5237,Z754,Z754⟩,⟨(R Z1842 u4 4),Z5645,(R Z1842 u4 4),(R Z1842 u4 4)⟩,⟨(R Z2770 u118 118),(R Z7739 u28 28),(R Z2770 u118 118),(R Z2770 u118 118)⟩,Z3875⟩,⟨⟨Z1044,(R (R Z5333 u90 90) u93 93),Z1044,Z1044⟩,⟨Z2154,(R (R Z5801 u107 107) u127 127),Z2154,Z2154⟩,(R u57 Z3030 57),(R Z4335 u107 107)⟩⟩,⟨⟨⟨(R u78 Z290 78),(R (R Z4787 u76 76) u90 90),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨(R Z1364 u28 28),Z5448,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2429,Z6532,Z2429,Z2429⟩,Z3515⟩,⟨⟨(R (R (R Z543 u67 67) u76 76) u107 107),(R Z4877 u76 76),(R (R (R Z543 u67 67) u76 76) u107 107),(R (R (R Z543 u67 67) u76 76) u107 107)⟩,⟨(R u65 Z1698 65),(R Z5567 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2649,Z7295,Z2649,Z2649⟩,Z3737⟩,⟨⟨(R u1 Z828 1),Z5270,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1902 102),Z5685,(R u102 Z1902 102),(R u102 Z1902 102)⟩,(R u120 Z2858 120),(R (R Z3995 u76 76) u93 93)⟩,⟨⟨(R Z1098 u30 30),(R Z5353 u90 90),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2207,(R Z5827 u127 127),Z2207,Z2207⟩,(R Z3118 u128 128),(R Z4407 u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z4603 u107 107),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1145 7),(R (R Z5388 u90 90) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2257,Z5864,Z2257,Z2257⟩,(R Z3233 u64 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z4812 u76 76) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5492,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨(R (R (R Z2506 u104 104) u110 110) u128 128),Z6704,(R (R (R Z2506 u104 104) u110 110) u128 128),(R (R (R Z2506 u104 104) u110 110) u128 128)⟩,Z3591⟩,⟨⟨(R u78 Z692 78),(R Z5201 u90 90),(R u78 Z692 78),(R u78 Z692 78)⟩,⟨(R u102 Z1751 102),Z5609,(R u102 Z1751 102),(R u102 Z1751 102)⟩,⟨(R u20 Z2682 20),Z7550,(R u20 Z2682 20),(R u20 Z2682 20)⟩,Z3787⟩,⟨⟨Z909,Z5296,Z909,Z909⟩,⟨(R u7 Z1997 7),Z5761,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u121 Z2949 121),Z4229⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4671 u127 127),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1196,(R (R Z5407 u90 90) u127 127),Z1196,Z1196⟩,⟨Z2295,Z6232,Z2295,Z2295⟩,Z3372⟩,⟨⟨(R u65 Z415 65),(R Z4832 u76 76),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1579,(R Z5522 u93 93),Z1579,Z1579⟩,⟨Z2564,Z6968,Z2564,Z2564⟩,Z3641⟩,⟨⟨(R u7 Z723 7),(R Z5221 u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1814 u67 67),Z5628,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2735,(R Z7633 u28 28),Z2735,Z2735⟩,Z3854⟩,⟨⟨(R u20 Z971 20),(R (R Z5318 u90 90) u107 107),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u121 Z2115 121),(R Z5782 u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u62 (R u57 Z2966 57) 62),(R Z4287 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4772 u76 76),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1253 57),Z5431,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨(R u62 Z2351 62),Z6386,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3443⟩,⟨⟨(R u78 Z484 78),(R Z4863 u76 76),(R u78 Z484 78),(R u78 Z484 78)⟩,⟨(R Z1655 u128 128),(R (R Z5552 u93 93) u107 107),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2619,Z7175,Z2619,Z2619⟩,Z3708⟩,⟨⟨Z778,Z5241,Z778,Z778⟩,⟨(R u68 Z1854 68),(R Z5663 u107 107),(R u68 Z1854 68),(R u68 Z1854 68)⟩,⟨Z2825,(R Z7756 u28 28),Z2825,Z2825⟩,Z3879⟩,⟨⟨(R Z1070 u93 93),(R (R Z5338 u90 90) u93 93),(R Z1070 u93 93),(R Z1070 u93 93)⟩,⟨Z2161,(R Z5807 u107 107),Z2161,Z2161⟩,(R u57 Z3034 57),Z4356⟩⟩,⟨⟨⟨(R u7 Z308 7),(R (R Z4792 u76 76) u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1373,(R Z5464 u107 107),Z1373,Z1373⟩,⟨(R Z2451 u127 127),(R Z6542 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3527⟩,⟨⟨Z550,(R Z4884 u76 76),Z550,Z550⟩,⟨(R u65 Z1704 65),(R Z5572 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,(R Z7333 u28 28),Z2658,Z2658⟩,Z3752⟩,⟨⟨(R u65 Z847 65),Z5275,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R Z5692 u127 127),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118),(R (R (R (R u102 Z1971 102) u104 104) u110 110) u118 118)⟩,(R (R u120 (R Z2926 u118 118) 120) u128 128),(R Z4027 u76 76)⟩,⟨⟨Z1103,(R Z5359 u90 90),Z1103,Z1103⟩,⟨Z2214,(R Z5837 u127 127),Z2214,Z2214⟩,Z3124,(R Z4435 u107 107)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25460 ok25460)
