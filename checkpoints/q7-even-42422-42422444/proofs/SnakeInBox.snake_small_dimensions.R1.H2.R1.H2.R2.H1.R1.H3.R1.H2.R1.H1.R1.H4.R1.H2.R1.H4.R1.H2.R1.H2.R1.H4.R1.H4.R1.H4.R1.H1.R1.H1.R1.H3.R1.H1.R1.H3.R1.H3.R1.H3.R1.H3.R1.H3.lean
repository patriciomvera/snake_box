import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s23872 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1144042956669141003) (lf 57349) (lf 57349)) (node (lf 10671579287) (lf 123159932862554) (lf 10671579287) (lf 10671579287)) (lf 13356277955) (lf 7584202832)) (node (node (lf 1138699) (lf 819754096281436212) (lf 1138699) (lf 1138699)) (node (lf 12416589989) (lf 7969930263337716285448) (lf 12416589989) (lf 12416589989)) (lf 8634058124478226456714) (lf 3227927)) (node (node (lf 9731940489) (lf 123157517041718) (lf 9731940489) (lf 9731940489)) (node (lf 12819226791) (lf 7305793441184017317910) (lf 12819226791) (lf 12819226791)) (lf 48933972254741) (lf 3309935)) (node (node (lf 12416376969) (lf 123158993141832) (lf 12416376969) (lf 12416376969)) (node (lf 1581241) (lf 7231979452087373643814) (lf 1581241) (lf 1581241)) (lf 17114603743) (lf 102263910498362))) (node (node (node (lf 1335429) (lf 85768618442780) (lf 1335429) (lf 1335429)) (node (lf 10805813393) (lf 15033368688) (lf 10805813393) (lf 10805813393)) (lf 55530505183301) (lf 8523800631)) (node (node (lf 95118293082253) (lf 954862083760619572) (lf 95118293082253) (lf 95118293082253)) (node (lf 90067113590792198824411146) (lf 828750301761896460) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 13758980237) (lf 3162407)) (node (node (lf 10134659219) (lf 918836583665827898) (lf 10134659219) (lf 10134659219)) (node (lf 864788446912544912) (lf 7305658335394219212826) (lf 864788446912544912) (lf 864788446912544912)) (lf 14161600663) (lf 85771236081692)) (node (node (lf 32437673631771) (lf 1144034160575987784) (lf 32437673631771) (lf 32437673631771)) (node (lf 1564735) (lf 7969885249331675054128) (lf 1564735) (lf 1564735)) (lf 1013431976446263456) (lf 116557292929096))) (node (node (node (lf 1409392645) (lf 1053928082228723740) (lf 1409392645) (lf 1409392645)) (node (lf 11476983971) (lf 7674512142180183867400) (lf 11476983971) (lf 11476983971)) (lf 1468213065706651654) (lf 3162371)) (node (node (lf 385035) (lf 1008908583326662710) (lf 385035) (lf 385035)) (node (lf 1417261) (lf 7231979437793722482700) (lf 1417261) (lf 1417261)) (lf 7449862223) (lf 3350935)) (node (node (lf 10182981046450943836164) (lf 981886981401952314) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 6863008549520194945170) (lf 7674593220167616217120) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 1794139) (lf 864790088797028363)) (node (node (lf 8043618171440365453450) (lf 1008922878454431820) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 140200686117039) (lf 7969930293024530235454) (lf 140200686117039) (lf 140200686117039)) (lf 16040878247) (lf 112158239719431))) (node (node (node (lf 73735) (lf 1053936877918814252) (lf 73735) (lf 73735)) (node (lf 810742502000967812) (lf 7305703361494888349704) (lf 810742502000967812) (lf 810742502000967812)) (lf 48933703852041) (lf 3244301)) (node (node (lf 1695879) (lf 918834386253217846) (lf 1695879) (lf 1695879)) (node (lf 1433647) (lf 855785094202769428) (lf 1433647) (lf 1433647)) (lf 101553901283135817486237712) (lf 3244369)) (node (node (lf 1252017190627065862) (lf 105560633049152) (lf 1252017190627065862) (lf 1252017190627065862)) (node (lf 105015777091735) (lf 7231979450987862016036) (lf 105015777091735) (lf 105015777091735)) (lf 1794253) (lf 954863185889493046)) (node (node (lf 10537312397) (lf 981901274516242516) (lf 10537312397) (lf 10537312397)) (lf 35738356162593) (lf 1071985919098699946) (lf 119856096542810)))) (node (node (node (node (lf 548869) (lf 139647305891960) (lf 548869) (lf 548869)) (node (lf 14966579351) (lf 1144037465285181530) (lf 14966579351) (lf 14966579351)) (lf 13624729795) (lf 974947)) (node (node (lf 614411) (lf 918833285130944564) (lf 614411) (lf 614411)) (node (lf 1515685) (lf 828743704692031500) (lf 1515685) (lf 1515685)) (lf 44535388921925) (lf 3162395)) (node (node (lf 10805715081) (lf 1144014369366769718) (lf 10805715081) (lf 10805715081)) (node (lf 62126769446959) (lf 7969885235038023893014) (lf 62126769446959) (lf 62126769446959)) (lf 48384216432660) (lf 85771235328007)) (node (node (lf 14563942549) (lf 112158239719496) (lf 14563942549) (lf 14563942549)) (node (lf 34088820293658) (lf 7674737338654227218470) (lf 34088820293658) (lf 34088820293658)) (lf 17114587355) (lf 105562176553024))) (node (node (node (lf 1597575) (lf 8633995046589074866204) (lf 1597575) (lf 1597575)) (node (lf 12953329809) (lf 128650914431082) (lf 12953329809) (lf 12953329809)) (lf 55530505150469) (lf 991320)) (node (node (lf 112711552966797) (lf 1053965470187470900) (lf 112711552966797) (lf 112711552966797)) (node (lf 102816082665643) (lf 828752500785184780) (lf 102816082665643) (lf 102816082665643)) (lf 13758931085) (lf 3309863)) (node (node (lf 10403111059) (lf 1053944574500208698) (lf 10403111059) (lf 10403111059)) (node (lf 3557187619) (lf 7305676349792728727578) (lf 3557187619) (lf 3557187619)) (lf 118761350283414) (lf 981879286095626284)) (node (node (lf 50031738740763) (lf 15033368648) (lf 50031738740763) (lf 50031738740763)) (node (lf 35738356211759) (lf 972885284000301124) (lf 35738356211759) (lf 35738356211759)) (lf 1859779) (lf 119856096297032))) (node (node (node (lf 4630814725) (lf 810742495758942252) (lf 4630814725) (lf 4630814725)) (node (lf 55528894275619) (lf 7305586267904576503816) (lf 55528894275619) (lf 55528894275619)) (lf 13893165251) (lf 3260675)) (node (node (lf 647199) (lf 1008911881861595190) (lf 647199) (lf 647199)) (node (lf 26941055082509) (lf 828747003763834900) (lf 26941055082509) (lf 26941055082509)) (lf 16040730831) (lf 3342661)) (node (node (lf 99516339626131) (lf 102262635266106) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140413874196) (lf 882806692772347936) (lf 29140413874196) (lf 29140413874196)) (lf 51683154018330) (lf 1053941278180196404)) (node (node (lf 18143888236557) (lf 9371900864724097204300) (lf 18143888236557) (lf 18143888236557)) (node (lf 140200551866551) (lf 7969930296323065118788) (lf 140200551866551) (lf 140200551866551)) (lf 61030076604459) (lf 1053958870366240852))) (node (node (node (lf 1122439) (lf 954857685714108460) (lf 1122439) (lf 1122439)) (node (lf 10846928735012479320070) (lf 936849886690279432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 58829040083011) (lf 3162383)) (node (node (lf 7600842271574581133446) (lf 8043735279319965663286) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449485359) (lf 7674737328758622568468) (lf 7449485359) (lf 7449485359)) (lf 1008921229322190992) (lf 3178841)) (node (node (lf 1237139) (lf 954868682172563520) (lf 1237139) (lf 1237139)) (node (lf 828762948696850582) (lf 7674737337554715590692) (lf 828762948696850582) (lf 828762948696850582)) (lf 1843357) (lf 100062269456395)) (node (node (lf 4228128799) (lf 1053965472334954580) (lf 4228128799) (lf 4228128799)) (lf 106115691389089) (lf 69826572574767) (lf 128657893703691)))) (node (node (node (node (lf 548875) (lf 810733702887145500) (lf 548875) (lf 548875)) (node (lf 35736342732817) (lf 119854821408858) (lf 35736342732817) (lf 35736342732817)) (lf 15235375299) (lf 811059)) (node (node (lf 1663115) (lf 98964100153396) (lf 1663115) (lf 1663115)) (node (lf 1450121) (lf 7305586270103599759372) (lf 1450121) (lf 1450121)) (lf 43985633099844) (lf 3326235)) (node (node (lf 14027071633) (lf 100063612108854) (lf 14027071633) (lf 14027071633)) (node (lf 11216124826914795126800) (lf 828750302701420570) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14295802005) (lf 15033491467)) (node (node (lf 14564139169) (lf 1053958868151468104) (lf 14564139169) (lf 14564139169)) (node (lf 105015911276699) (lf 909828291207708714) (lf 105015911276699) (lf 105015911276699)) (lf 15101321433) (lf 123158188351552))) (node (node (node (lf 1335443) (lf 954848890963263516) (lf 1335443) (lf 1335443)) (node (lf 8265006124671624773776) (lf 5682227753418909384712) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 116561924366530) (lf 69826908110910)) (node (node (lf 7527046286980976582794) (lf 1144013269855141940) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129205167038635) (lf 7453250294686092181516) (lf 129205167038635) (lf 129205167038635)) (lf 5436465223) (lf 3244331)) (node (node (lf 7748434236364146507923) (lf 918836586081779770) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12550840499) (lf 855785094605422618) (lf 12550840499) (lf 12550840499)) (lf 66526426865737) (lf 94567329103916)) (node (node (lf 85232590957989897410068490) (lf 8053882952) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 69823216705591) (lf 936859785516154954) (lf 69823216705591) (lf 69823216705591)) (lf 6778798148) (lf 8053653511))) (node (node (node (lf 13221568645) (lf 819749698234925100) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 7305604282303086018568) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 48933166964805) (lf 3178761)) (node (node (lf 1302673) (lf 918834384642572342) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 828750302298767380) (lf 97318390292621) (lf 97318390292621)) (lf 14966972615) (lf 3260743)) (node (node (lf 12147925125) (lf 102262635364410) (lf 12147925125) (lf 12147925125)) (node (lf 101167217918100) (lf 7674728328156437577760) (lf 101167217918100) (lf 101167217918100)) (lf 14698504347) (lf 837769590141796363)) (node (node (lf 17594132414476) (lf 9371927886321861476428) (lf 17594132414476) (lf 17594132414476)) (node (lf 140200551833759) (lf 8191327255104513048646) (lf 140200551833759) (lf 140200551833759)) (lf 58830449360938) (lf 1144030862041055243))) (node (node (node (lf 1122313) (lf 1008926174841880620) (lf 1122313) (lf 1122313)) (node (lf 1499303) (lf 7305766411889671651336) (lf 1499303) (lf 1499303)) (lf 99740291179273090748661770) (lf 3293455)) (node (node (lf 3288473613) (lf 954863184614424630) (lf 3288473613) (lf 3288473613)) (node (lf 4228243495) (lf 7453178242589612261398) (lf 4228243495) (lf 4228243495)) (lf 6107603027) (lf 3342681)) (node (node (lf 12282224791) (lf 123158188195904) (lf 12282224791) (lf 12282224791)) (node (lf 12416639157) (lf 855785095410728998) (lf 12416639157) (lf 12416639157)) (lf 1008926177527169180) (lf 1144014369366392843)) (node (node (lf 6375596059) (lf 116556286427220) (lf 6375596059) (lf 6375596059)) (lf 106115624272048) (lf 16040943823) (lf 15033368587)))) (node (node (node (node (lf 77978150488493595035746308) (lf 837755300651417628) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1297071879269629968) (lf 15033303140) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 46734412128323) (lf 1728691)) (node (node (lf 81000833945388945089052676) (lf 918833286741590068) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 32438613270563) (lf 7010456379322219577356) (lf 32438613270563) (lf 32438613270563)) (lf 114912724082885) (lf 3277089)) (node (node (lf 1543675923) (lf 7822284280641524072506) (lf 1543675923) (lf 1543675923)) (node (lf 12953460909) (lf 7305649328194964455450) (lf 12953460909) (lf 12953460909)) (lf 14967054487) (lf 837755301926486044)) (node (node (lf 972878684649324680) (lf 123159932780616) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 104466155454618) (lf 7305766433879904206896) (lf 104466155454618) (lf 104466155454618)) (lf 123710025113761) (lf 1144019867797536832))) (node (node (node (lf 872488965) (lf 123155772276764) (lf 872488965) (lf 872488965)) (node (lf 2886000675) (lf 5682263782215928414216) (lf 2886000675) (lf 2886000675)) (lf 954875284410613892) (lf 17114710238)) (node (node (lf 253969) (lf 98964100481076) (lf 253969) (lf 253969)) (node (lf 8633859947400709554314) (lf 891813890684928012) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 6375989323) (lf 3211569)) (node (node (lf 46731190509573) (lf 954865383100809274) (lf 46731190509573) (lf 46731190509573)) (node (lf 12282388643) (lf 7674737332057157451802) (lf 12282388643) (lf 12282388643)) (lf 1549304248486494280) (lf 819754091852234763)) (node (node (lf 120409073868947) (lf 8053981256) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200686117051) (lf 7674728344649111994430) (lf 140200686117051) (lf 140200686117051)) (lf 1958115) (lf 139647037456456))) (node (node (node (lf 11074183301) (lf 918828887084433452) (lf 11074183301) (lf 11074183301)) (node (lf 99517413499043) (lf 828753600028393480) (lf 99517413499043) (lf 99517413499043)) (lf 48933166964745) (lf 3293449)) (node (node (lf 1433739) (lf 100062269603894) (lf 1433739) (lf 1433739)) (node (lf 96768634470564) (lf 7674584206371291693076) (lf 96768634470564) (lf 96768634470564)) (lf 62127843434569) (lf 3195211)) (node (node (lf 117110136283269) (lf 981890277923422272) (lf 117110136283269) (lf 117110136283269)) (node (lf 1499191) (lf 7305658340891777351716) (lf 1499191) (lf 1499191)) (lf 120410684874907) (lf 100064618414134)) (node (node (lf 10805813403) (lf 1053954471044661324) (lf 10805813403) (lf 10805813403)) (lf 9371810785588751483038) (lf 130857656139978) (lf 119855828041818))) (node (node (node (lf 1188989884648439812) (lf 1053936878858616876) (lf 1188989884648439812) (lf 1188989884648439812)) (node (lf 11879637129) (lf 7674728314962298044424) (lf 11879637129) (lf 11879637129)) (lf 129207314784459) (lf 3227925)) (node (node (lf 5435957257) (lf 981884782378696758) (lf 5435957257) (lf 5435957257)) (node (lf 16040468655) (lf 7305658333195195957270) (lf 16040468655) (lf 16040468655)) (lf 1794259) (lf 3277151)) (node (node (lf 14563860629) (lf 1053947873974894656) (lf 14563860629) (lf 14563860629)) (node (lf 1515703) (lf 936849888703545382) (lf 1515703) (lf 1515703)) (lf 12913288357382577569822) (lf 123157785698362)) (node (node (lf 10805829787) (lf 9371999948313946046548) (lf 10805829787) (lf 10805829787)) (lf 1597507) (lf 17114718415) (lf 139646433263627))))) (node (node (node (node (node (lf 90117) (lf 1144042957541720170) (lf 90117) (lf 90117)) (node (lf 12819095707) (lf 1053965472737607770) (lf 12819095707) (lf 12819095707)) (lf 13624713411) (lf 7584202800)) (node (node (lf 106507) (lf 9371765743541136310324) (lf 106507) (lf 106507)) (node (lf 11879620745) (lf 6051198665889813790732) (lf 11879620745) (lf 11879620745)) (lf 8634058123378647646346) (lf 3277079)) (node (node (lf 10805715085) (lf 123157517107254) (lf 10805715085) (lf 10805715085)) (node (lf 16040583343) (lf 7674728322658879438870) (lf 16040583343) (lf 16040583343)) (lf 48384216547396) (lf 3252619)) (node (node (lf 14563860617) (lf 112156897542216) (lf 14563860617) (lf 14563860617)) (node (lf 1531963) (lf 7305766428382346068006) (lf 1531963) (lf 1531963)) (lf 15101321375) (lf 1144016568389681163))) (node (node (node (lf 1597573) (lf 85769960620060) (lf 1597573) (lf 1597573)) (node (lf 12953329821) (lf 139653010145400) (lf 12953329821) (lf 12953329821)) (lf 55531042054213) (lf 8121139288)) (node (node (lf 112711552868493) (lf 954862085102796852) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884478223274941366282) (lf 7010483400919983849484) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 14027432133) (lf 3211559)) (node (node (lf 10403094675) (lf 954865381221662778) (lf 10403094675) (lf 10403094675)) (node (lf 1466419) (lf 7453232287984164061210) (lf 1466419) (lf 1466419)) (lf 14966907031) (lf 819749693805658123)) (node (node (lf 50029859676187) (lf 15033204808) (lf 50029859676187) (lf 50029859676187)) (node (lf 35738356244535) (lf 891820490707484740) (lf 35738356244535) (lf 35738356244535)) (lf 1859683) (lf 116553870278667))) (node (node (node (lf 2483134469) (lf 1053928082765594652) (lf 2483134469) (lf 2483134469)) (node (lf 12013887651) (lf 7969660047360073564168) (lf 12013887651) (lf 12013887651)) (lf 1468216364308684806) (lf 3195139)) (node (node (lf 647179) (lf 837769592960401462) (lf 647179) (lf 647179)) (node (lf 26941055131685) (lf 7674701295563557027852) (lf 26941055131685) (lf 26941055131685)) (lf 14027448523) (lf 3178821)) (node (node (lf 10182981059645083369476) (lf 123157785378874) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 1482805) (lf 7305676353091263610912) (lf 1482805) (lf 1482805)) (lf 52232909840411) (lf 981883680853491723)) (node (node (lf 8043618172539877081226) (lf 954875277900152908) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 140200686117023) (lf 7674737355146901635140) (lf 140200686117023) (lf 140200686117023)) (lf 15235342503) (lf 112159515148364))) (node (node (node (lf 188423) (lf 94566053642284) (lf 188423) (lf 188423)) (node (lf 10846928735012479320070) (lf 7969786148149640167432) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1663051) (lf 3260685)) (node (node (lf 1433759) (lf 918834387058524214) (lf 1433759) (lf 1433759)) (node (lf 3288719403) (lf 936849887495585812) (lf 3288719403) (lf 3288719403)) (lf 12396716465226540220432) (lf 3260753)) (node (node (lf 1252030384766599174) (lf 105561169920064) (lf 1252030384766599174) (lf 1252030384766599174)) (node (lf 105015642841239) (lf 7305766427282834440228) (lf 105015642841239) (lf 105015642841239)) (lf 1794205) (lf 981884780365135883)) (node (node (lf 720662262378037388) (lf 981901275053113428) (lf 720662262378037388) (lf 720662262378037388)) (lf 4362584112) (lf 1957999) (lf 1144034161180262490)))) (node (node (node (node (lf 155655) (lf 774704902646890524) (lf 155655) (lf 155655)) (node (lf 14966841503) (lf 119854821310554) (lf 14966841503) (lf 14966841503)) (lf 14161600707) (lf 974931)) (node (node (lf 1155211) (lf 954862082686779444) (lf 1155211) (lf 1155211)) (node (lf 1351817) (lf 7010429357724455305228) (lf 1351817) (lf 1351817)) (lf 44535388921869) (lf 3195163)) (node (node (lf 11879456905) (lf 1053942375879884854) (lf 11879456905) (lf 11879456905)) (node (lf 62126769446957) (lf 8191246163922941165590) (lf 62126769446957) (lf 62126769446957)) (lf 119311307530437) (lf 100064886702087)) (node (node (lf 14563844233) (lf 981901273039798344) (lf 14563844233) (lf 14563844233)) (node (lf 34088820228122) (lf 7969885243834116915238) (lf 34088820228122) (lf 34088820228122)) (lf 17114587343) (lf 105562444988480))) (node (node (node (lf 1204363) (lf 918820093407363100) (lf 1204363) (lf 1204363)) (node (lf 15100813457) (lf 1144042956669255786) (lf 15100813457) (lf 15100813457)) (lf 55531042021381) (lf 2089087)) (node (node (lf 6346382602072256233604) (lf 123157382823988) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 129204361732267) (lf 828753600296828940) (lf 129204361732267) (lf 129204361732267)) (lf 936861435992506508) (lf 3326247)) (node (node (lf 12013723795) (lf 102262098165818) (lf 12013723795) (lf 12013723795)) (node (lf 3557187603) (lf 7453250302382673575962) (lf 3557187603) (lf 3557187603)) (lf 122060287819926) (lf 123156845395979)) (node (node (lf 50031738707987) (lf 139653010145352) (lf 50031738707987) (lf 50031738707987)) (node (lf 69823350956087) (lf 936857586492899398) (lf 69823350956087) (lf 69823350956087)) (lf 1859747) (lf 15032975367))) (node (node (node (lf 9463472261) (lf 810742498980167724) (lf 9463472261) (lf 9463472261)) (node (lf 29140078338053) (lf 7674521149379438624776) (lf 29140078338053) (lf 29140078338053)) (lf 1630403) (lf 3293443)) (node (node (lf 81605370723245044590002182) (lf 864791190724673590) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 26391299309580) (lf 7010456383720266088468) (lf 26391299309580) (lf 26391299309580)) (lf 13893198023) (lf 3162439)) (node (node (lf 117110136283283) (lf 1144016568390025274) (lf 117110136283283) (lf 117110136283283)) (node (lf 3557064724) (lf 891813892027105312) (lf 3557064724) (lf 3557064724)) (lf 50033282596890) (lf 98964099989515)) (node (node (lf 15944730714125) (lf 1008926176989364300) (lf 15944730714125) (lf 15944730714125)) (node (lf 140200551866543) (lf 8191327254005001420868) (lf 140200551866543) (lf 140200551866543)) (lf 60480320979018) (lf 116557561593940))) (node (node (node (lf 1237127) (lf 954857686519414828) (lf 1237127) (lf 1237127)) (node (lf 12282290339) (lf 972878683709308936) (lf 12282290339) (lf 12282290339)) (lf 58829979623499) (lf 3211535)) (node (node (lf 1187857) (lf 1008922876978036790) (lf 1187857) (lf 1187857)) (node (lf 3154468903) (lf 8191246162823429537812) (lf 3154468903) (lf 3154468903)) (lf 114912791199888) (lf 3211609)) (node (node (lf 12282224791) (lf 9371900858127027437632) (lf 12282224791) (lf 12282224791)) (node (lf 855785096552431766) (lf 828755801064947750) (lf 855785096552431766) (lf 855785096552431766)) (lf 1745101) (lf 1053942377691824182)) (node (node (lf 6375612447) (lf 123159530373204) (lf 6375612447) (lf 6375612447)) (lf 106115691323553) (lf 13503521126143666798638) (lf 15033303047)))) (node (node (node (node (lf 286739) (lf 7822239228152575868956) (lf 286739) (lf 286739)) (node (lf 10625612834976808796176) (lf 1144034160576168026) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 8338874188302428700867) (lf 679987)) (node (node (lf 1155085) (lf 1144013269854912564) (lf 1155085) (lf 1155085)) (node (lf 1515657) (lf 6051225687487578062860) (lf 1515657) (lf 1515657)) (lf 43985633099788) (lf 3178785)) (node (node (lf 14027202705) (lf 1144014369366868022) (lf 14027202705) (lf 14027202705)) (node (lf 11879702701) (lf 7010483408616565243930) (lf 11879702701) (lf 11879702701)) (lf 972894631594852500) (lf 774704907143184412)) (node (node (lf 828750302433935496) (lf 116555749425224) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 105015911211163) (lf 7231979454286396899370) (lf 105015911211163) (lf 105015911211163)) (lf 15101321425) (lf 105559827677195))) (node (node (node (lf 1597587) (lf 981870488190664732) (lf 1597587) (lf 1597587)) (node (lf 1335331) (lf 5903588682303826657288) (lf 1335331) (lf 1335331)) (lf 954875284410613892) (lf 69826907979838)) (node (node (lf 7527046286980775231620) (lf 1053941276368257076) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167055019) (lf 7305703363693911605260) (lf 129205167055019) (lf 129205167055019)) (lf 6376005711) (lf 3309867)) (node (node (lf 1220629) (lf 918836586618650682) (lf 1220629) (lf 1220629)) (node (lf 12148170915) (lf 891813891624452122) (lf 12148170915) (lf 12148170915)) (lf 189121973354568) (lf 1144008871808172043)) (node (node (lf 102815008792731) (lf 139646433263688) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115691405495) (lf 972891881070067792) (lf 106115691405495) (lf 106115691405495)) (lf 6778798116) (lf 9060679752))) (node (node (node (lf 10000375941) (lf 837764093523214380) (lf 10000375941) (lf 10000375941)) (node (lf 10773348923200854310916) (lf 7969687068957837836296) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 40136939708425) (lf 3211529)) (node (node (lf 1433745) (lf 954863182198407222) (lf 1433745) (lf 1433745)) (node (lf 95119232770189) (lf 7010483405318030360596) (lf 95119232770189) (lf 95119232770189)) (lf 16040714439) (lf 3293511)) (node (node (lf 14295408773) (lf 1144016568390189114) (lf 14295408773) (lf 14295408773)) (node (lf 828761849185206420) (lf 7453376406470775062560) (lf 828761849185206420) (lf 828761849185206420)) (lf 122610245066955) (lf 837769595577647158)) (node (node (lf 15944663597068) (lf 123158993338444) (lf 15944663597068) (lf 15944663597068)) (lf 7084410014100092207262) (lf 131407411962059) (lf 1144030862913814612))) (node (node (node (lf 1188959098322862084) (lf 981879284820557868) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11879637157) (lf 7674701293364533772296) (lf 11879637157) (lf 11879637157)) (lf 113813212455107) (lf 3326223)) (node (node (lf 5435957261) (lf 9371900852629469298742) (lf 5435957261) (lf 5435957261)) (node (lf 7449600047) (lf 7305631311597431685142) (lf 7449600047) (lf 7449600047)) (lf 6107586627) (lf 3162463)) (node (node (lf 10805764245) (lf 1144037463540351040) (lf 10805764245) (lf 10805764245)) (node (lf 12416639157) (lf 882806693175001126) (lf 12416639157) (lf 12416639157)) (lf 1826911) (lf 1144014370239397942)) (node (node (lf 4228112407) (lf 1144030862041186388) (lf 4228112407) (lf 4228112407)) (lf 106115624272032) (lf 16040943791) (lf 15033524344)))) (node (node (node (node (lf 1106053) (lf 864776898415689756) (lf 1106053) (lf 1106053)) (node (lf 10805829789) (lf 15033368676) (lf 10805829789) (lf 10805829789)) (lf 55530505150531) (lf 15168323762)) (node (node (lf 81000834017446539126980612) (lf 918833288083767348) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 58827831877675) (lf 7305604284502109274124) (lf 58827831877675) (lf 58827831877675)) (lf 114912724082829) (lf 3326241)) (node (node (lf 1812111379) (lf 1008911882130030650) (lf 1812111379) (lf 1812111379)) (node (lf 11879686289) (lf 7453223280784909303834) (lf 11879686289) (lf 11879686289)) (lf 14564253847) (lf 864776894657298443)) (node (node (lf 972878685320429704) (lf 119853479051336) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 104466155389082) (lf 7305793455477668479024) (lf 104466155389082) (lf 104466155389082)) (lf 15101272273) (lf 112155286896647))) (node (node (node (lf 1409359877) (lf 1053928081826021404) (lf 1409359877) (lf 1409359877)) (node (lf 11476967587) (lf 5903624711100845686792) (lf 11476967587) (lf 11476967587)) (lf 116561924366468) (lf 17114710206)) (node (node (lf 385041) (lf 1144013269855240244) (lf 385041) (lf 385041)) (node (lf 8633913991695816810634) (lf 909828289194442764) (lf 8633913991695816810634) (lf 8633913991695816810634)) (lf 7449731147) (lf 3260721)) (node (node (lf 46732801187861) (lf 954865383637680186) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282388627) (lf 7305649331493499338784) (lf 12282388627) (lf 12282388627)) (lf 1777877) (lf 819754097556504628)) (node (node (lf 6862900449933387776138) (lf 139646433361992) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115691372719) (lf 7969876249829001691198) (lf 106115691372719) (lf 106115691372719)) (lf 1859783) (lf 139646433034251))) (node (node (node (lf 13221666949) (lf 954857684640268332) (lf 13221666949) (lf 13221666949)) (node (lf 12148121765) (lf 7305658325498614562824) (lf 12148121765) (lf 12148121765)) (lf 48933703852101) (lf 3326217)) (node (node (lf 1695883) (lf 100063611781174) (lf 1695883) (lf 1695883)) (node (lf 96768634470540) (lf 828753600833699860) (lf 96768634470540) (lf 96768634470540)) (lf 62127843418185) (lf 3342667)) (node (node (lf 7822230220957683957892) (lf 123158187802688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 34638307581975) (lf 828755800930730020) (lf 34638307581975) (lf 34638307581975)) (lf 999919527894007962) (lf 100064886849590)) (node (node (lf 86322065875085) (lf 112158240014412) (lf 86322065875085) (lf 86322065875085)) (lf 9371810785588483047582) (lf 130857656139946) (lf 119854284357643))) (node (node (node (lf 1188989885118226438) (lf 94566053969964) (lf 1188989885118226438) (lf 1188989885118226438)) (node (lf 1450151) (lf 7969876220142187741192) (lf 1450151) (lf 1450151)) (lf 129207314768067) (lf 3326229)) (node (node (lf 3288604689) (lf 9371927874227233570870) (lf 3288604689) (lf 3288604689)) (node (lf 11745452199) (lf 7305703369191469744150) (lf 11745452199) (lf 11745452199)) (lf 1728707) (lf 3318163)) (node (node (lf 10805764233) (lf 1144019866925072448) (lf 10805764233) (lf 10805764233)) (node (lf 12953526453) (lf 972878685722574886) (lf 12953526453) (lf 12953526453)) (lf 1576329145188204574) (lf 1053944576715079738)) (node (node (lf 10805829783) (lf 116556286525524) (lf 10805829783) (lf 10805829783)) (lf 4765294659) (lf 17114718383) (lf 139647305891940))))) (node (node (node (node (node (lf 155653) (lf 9329115248) (lf 155653) (lf 155653)) (node (lf 14966579355) (lf 123159932960858) (lf 14966579355) (lf 14966579355)) (lf 14161584323) (lf 62129789599792)) (node (node (lf 221195) (lf 837768494790950964) (lf 221195) (lf 221195)) (node (lf 1450149) (lf 6124985642184786214924) (lf 1450149) (lf 1450149)) (lf 8634058124478159274122) (lf 3293463)) (node (node (lf 11879456909) (lf 1144037462869262390) (lf 11879456909) (lf 11879456909)) (node (lf 1450033) (lf 7453376400973216923670) (lf 1450033) (lf 1450033)) (lf 48384216547348) (lf 3187075)) (node (node (lf 10805747849) (lf 1053954470104891464) (lf 10805747849) (lf 10805747849)) (node (lf 34638576050203) (lf 7305793449980110340134) (lf 34638576050203) (lf 34638576050203)) (lf 140202833862863) (lf 1144016569262653498))) (node (node (node (lf 1204359) (lf 7822338307344378200092) (lf 1204359) (lf 1204359)) (node (lf 15100813469) (lf 128650914381924) (lf 15100813469) (lf 15100813469)) (lf 55531042086981) (lf 991350)) (node (node (lf 95118293049477) (lf 981883682867068980) (lf 95118293049477) (lf 95118293049477)) (node (lf 90068884532267570048622602) (lf 7305631306099873546252) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (lf 114912724033677) (lf 3227943)) (node (node (lf 12013707411) (lf 123157785149498) (lf 12013707411) (lf 12013707411)) (node (lf 3691421747) (lf 828755800259641370) (lf 3691421747) (lf 3691421747)) (lf 122060287918278) (lf 819749699509993516)) (node (node (lf 32437539397651) (lf 128657893703752) (lf 32437539397651) (lf 32437539397651)) (node (lf 35738356244527) (lf 909834889216999492) (lf 35738356244527) (lf 35738356244527)) (lf 7181475939) (lf 116557561364552))) (node (node (node (lf 4630618117) (lf 85769960947740) (lf 4630618117) (lf 4630618117)) (node (lf 15235113123) (lf 8191020976244990836744) (lf 15235113123) (lf 15235113123)) (lf 1468216364241534982) (lf 3227907)) (node (node (lf 385031) (lf 837769594302578742) (lf 385031) (lf 385031)) (node (lf 26941055131661) (lf 7674737324360576057356) (lf 26941055131661) (lf 26941055131661)) (lf 14027448519) (lf 3195205)) (node (node (lf 12147925139) (lf 123157785542714) (lf 12147925139) (lf 12147925139)) (node (lf 3557179428) (lf 7305703374689027883040) (lf 3557179428) (lf 3557179428)) (lf 51683154083914) (lf 123157383045172)) (node (node (lf 1286173) (lf 954875278705459276) (lf 1286173) (lf 1286173)) (node (lf 105015911309487) (lf 7969885260326791331908) (lf 105015911309487) (lf 105015911309487)) (lf 130857051930790) (lf 123159530496084))) (node (node (node (lf 319495) (lf 918828890037256236) (lf 319495) (lf 319495)) (node (lf 1324083581831888902) (lf 882806691161735176) (lf 1324083581831888902) (lf 1324083581831888902)) (lf 58829174317131) (lf 3293453)) (node (node (lf 1695903) (lf 918834387595395126) (lf 1695903) (lf 1695903)) (node (lf 3288719399) (lf 7305793440084505690132) (lf 3288719399) (lf 3288719399)) (lf 12396716465226540187664) (lf 3293521)) (node (node (lf 1252030385236402182) (lf 918839885153534016) (lf 1252030385236402182) (lf 1252030385236402182)) (node (lf 855785096552530086) (lf 7674701308757696561188) (lf 855785096552530086) (lf 855785096552530086)) (lf 1843413) (lf 981884783653765174)) (node (node (lf 2214846491) (lf 9371927890719907987540) (lf 2214846491) (lf 2214846491)) (lf 4362584096) (lf 69826572574827) (lf 1144034161448697946)))) (node (node (node (node (lf 155659) (lf 774704905868115996) (lf 155659) (lf 155659)) (node (lf 1318945) (lf 1053962167089184858) (lf 1318945) (lf 1318945)) (lf 15235342531) (lf 974899)) (node (node (lf 1269899) (lf 123157382496308) (lf 1269899) (lf 1269899)) (node (lf 12416589961) (lf 7305577262904345001996) (lf 12416589961) (lf 12416589961)) (lf 42336231399437) (lf 3244315)) (node (node (lf 14026940553) (lf 1053942376416755766) (lf 14026940553) (lf 14026940553)) (node (lf 62126769446929) (lf 7969930271034297679894) (lf 62126769446929) (lf 62126769446929)) (lf 14564368581) (lf 100064618266635)) (node (node (lf 14564139157) (lf 123159530078280) (lf 14564139157) (lf 14564139157)) (node (lf 32438948806682) (lf 828759099868315690) (lf 32438948806682) (lf 32438948806682)) (lf 17114587295) (lf 954868679756480523))) (node (node (node (lf 1335435) (lf 918820093944234012) (lf 1335435) (lf 1335435)) (node (lf 15101075617) (lf 139646433427568) (lf 15101075617) (lf 15101075617)) (lf 97926090784102505085681668) (lf 69826438225983)) (node (node (lf 7526974222789667537028) (lf 123157382889524) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 102815948431523) (lf 7305658327697637818380) (lf 102815948431523) (lf 102815948431523)) (lf 1695823) (lf 3162411)) (node (node (lf 12013756563) (lf 102262635036730) (lf 12013756563) (lf 12013756563)) (node (lf 3959873587) (lf 7674611231267590848538) (lf 3959873587) (lf 3959873587)) (lf 122059885166742) (lf 123156846174252)) (node (node (lf 85231410240267290920763402) (lf 128649974808648) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 69823350956079) (lf 972886383511928902) (lf 69823350956079) (lf 69823350956079)) (lf 15772442819) (lf 15033491528))) (node (node (node (lf 10000343173) (lf 819749695013699628) (lf 10000343173) (lf 10000343173)) (node (lf 55528894341157) (lf 7969669054559328321544) (lf 55528894341157) (lf 55528894341157)) (lf 1695943) (lf 3318163)) (node (node (lf 1187979) (lf 8633941017687197483062) (lf 1187979) (lf 1187979)) (node (lf 24741830492172) (lf 7305604288900155785236) (lf 24741830492172) (lf 24741830492172)) (lf 14966972619) (lf 3211591)) (node (node (lf 12147990677) (lf 1053944574903140410) (lf 12147990677) (lf 12147990677)) (node (lf 99517816152213) (lf 7305766425083811184672) (lf 99517816152213) (lf 99517816152213)) (lf 423388398255423514) (lf 98965375615028)) (node (node (lf 18143888187405) (lf 981896876469731404) (lf 18143888187405) (lf 18143888187405)) (node (lf 140200551866527) (lf 7969930297422576746566) (lf 140200551866527) (lf 140200551866527)) (lf 60480320978986) (lf 116556286296071))) (node (node (node (lf 1368199) (lf 954857687056285740) (lf 1368199) (lf 1368199)) (node (lf 12282355879) (lf 999900281473581064) (lf 12282355879) (lf 12282355879)) (lf 58829979639883) (lf 3244303)) (node (node (lf 1140957193) (lf 954863183272247350) (lf 1140957193) (lf 1140957193)) (node (lf 4228243499) (lf 8191327227616722354196) (lf 4228243499) (lf 4228243499)) (lf 123159329751184) (lf 3227993)) (node (node (lf 1302679) (lf 1008926176184057920) (lf 1302679) (lf 1302679)) (node (lf 855784546461073558) (lf 828759099599880230) (lf 855784546461073558) (lf 855784546461073558)) (lf 1745053) (lf 100064887177270)) (node (node (lf 2080595991) (lf 1144037464882528340) (lf 2080595991) (lf 2080595991)) (lf 106115288670369) (lf 13503584177088541343790) (lf 15033524336)))) (node (node (node (node (lf 548883) (lf 819740902141902876) (lf 548883) (lf 548883)) (node (lf 1297054836638056464) (lf 1144034160576233562) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 1613893) (lf 1859795)) (node (node (lf 42334217805837) (lf 7822338320538517733428) (lf 42334217805837) (lf 42334217805837)) (node (lf 828759099600830600) (lf 6272586616372495335436) (lf 828759099600830600) (lf 828759099600830600)) (lf 42336164282380) (lf 3211553)) (node (node (lf 7674638256168252833928) (lf 1144014369366933558) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 106114751783085) (lf 7305631313796454940698) (lf 106114751783085) (lf 106114751783085)) (lf 14564352199) (lf 819740903148535836)) (node (node (lf 972865490509791368) (lf 116556286296136) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 102816351084699) (lf 7674701312056231444522) (lf 102816351084699) (lf 102816351084699)) (lf 123710025179345) (lf 105562445381696))) (node (node (node (lf 1597603) (lf 981870488727535644) (lf 1597603) (lf 1597603)) (node (lf 2617548835) (lf 7305541231908302716936) (lf 2617548835) (lf 2617548835)) (lf 112163408068740) (lf 69826371108926)) (node (node (lf 139275) (lf 1053941276905127988) (lf 139275) (lf 139275)) (node (lf 129205167022243) (lf 855785093665898508) (lf 129205167022243) (lf 129205167022243)) (lf 7449747535) (lf 3326251)) (node (node (lf 29139004465171) (lf 1008922877246472250) (lf 29139004465171) (lf 29139004465171)) (node (lf 12148170899) (lf 7305793443383040573466) (lf 12148170899) (lf 12148170899)) (lf 1549304248486494280) (lf 1144008872681259052)) (node (node (lf 102814874558611) (lf 128650377510984) (lf 102814874558611) (lf 102814874558611)) (node (lf 106115691405487) (lf 999913478834339920) (lf 106115691405487) (lf 106115691405487)) (lf 55531914428452) (lf 8053653515))) (node (node (node (lf 11074117765) (lf 837764096744439852) (lf 11074117765) (lf 11074117765)) (node (lf 11611185315) (lf 7305631303900850290696) (lf 11611185315) (lf 11611185315)) (lf 48933703852103) (lf 3227913)) (node (node (lf 1695889) (lf 981884780365283382) (lf 1695889) (lf 1695889)) (node (lf 97318390243469) (lf 7305631310497920057364) (lf 97318390243469) (lf 97318390243469)) (lf 16040845519) (lf 3342663)) (node (node (lf 14295670933) (lf 918839882200711232) (lf 14295670933) (lf 14295670933)) (node (lf 99517749035156) (lf 7674737335355692335136) (lf 99517749035156) (lf 99517749035156)) (lf 122610245066907) (lf 864791188308672523)) (node (node (lf 88521223397525) (lf 123158993502284) (lf 88521223397525) (lf 88521223397525)) (lf 9371810785588751548590) (lf 131407411962027) (lf 123159933182042))) (node (node (node (lf 9740205138888510980100) (lf 123156846018604) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1368229) (lf 7969849198544423469064) (lf 1368229) (lf 1368229)) (lf 129206509478091) (lf 3178773)) (node (node (lf 2214731785) (lf 1008926175512969270) (lf 2214731785) (lf 2214731785)) (node (lf 11879702699) (lf 7305649325995941199894) (lf 11879702699) (lf 11879702699)) (lf 6107586579) (lf 3211615)) (node (node (lf 10134659209) (lf 105561170149440) (lf 10134659209) (lf 10134659209)) (node (lf 12953526455) (lf 891813892429758502) (lf 12953526455) (lf 12953526455)) (lf 69825364451407) (lf 864793392365174842)) (node (node (lf 6375596055) (lf 1053958868554301524) (lf 6375596055) (lf 6375596055)) (lf 106115624206496) (lf 140203773485263) (lf 139653010251902)))) (node (node (node (node (lf 1138821) (lf 918820090991411228) (lf 1138821) (lf 1138821)) (node (lf 12953329823) (lf 139653010145380) (lf 12953329823) (lf 12953329823)) (lf 55531042021443) (lf 8523817079)) (node (node (lf 81000834017453136398098442) (lf 9371864822732938641460) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 58827831894059) (lf 7453178237092054122508) (lf 58827831894059) (lf 58827831894059)) (lf 13758980293) (lf 3178789)) (node (node (lf 3422724115) (lf 864793389747929146) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 6272640667264605274138) (lf 106114751766673) (lf 106114751766673)) (lf 14967005383) (lf 1053928084040663068)) (node (node (lf 972878685320413320) (lf 119854284357704) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 102816283967642) (lf 7969876242132420296752) (lf 102816283967642) (lf 102816283967642)) (lf 15101206689) (lf 112155286896651))) (node (node (node (lf 2483101701) (lf 85769960849436) (lf 2483101701) (lf 2483101701)) (node (lf 12013838499) (lf 7231790284410349322248) (lf 12013838499) (lf 12013838499)) (lf 1630279) (lf 17114579134)) (node (node (lf 647185) (lf 1144013269855305780) (lf 647185) (lf 647185)) (node (lf 8633913990596238000266) (lf 936849886958714892) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 6375989319) (lf 3309873)) (node (node (lf 46732801122309) (lf 9371900854828492554298) (lf 46732801122309) (lf 46732801122309)) (node (lf 12550824099) (lf 828753601639006240) (lf 12550824099) (lf 12550824099)) (lf 1843417) (lf 837768490630152203)) (node (node (lf 8043492070650799079562) (lf 139646433427528) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115691372703) (lf 7674737351848366751806) (lf 106115691372703) (lf 106115691372703)) (lf 1958087) (lf 954875280517398604))) (node (node (node (lf 13221798021) (lf 123156845625388) (lf 13221798021) (lf 13221798021)) (node (lf 11611185285) (lf 7969741112153366380552) (lf 11611185285) (lf 11611185285)) (lf 44535120437257) (lf 3178765)) (node (node (lf 1302663) (lf 1144014369366540342) (lf 1302663) (lf 1302663)) (node (lf 95119165653132) (lf 7674593213570546450452) (lf 95119165653132) (lf 95119165653132)) (lf 62127843418129) (lf 3178833)) (node (node (lf 1237015) (lf 105559827742784) (lf 1237015) (lf 1237015)) (node (lf 531458844581576742) (lf 7305676355290286866468) (lf 531458844581576742) (lf 531458844581576742)) (lf 1843419) (lf 918834388870463542)) (node (node (lf 88521223348365) (lf 1008926177526235220) (lf 88521223348365) (lf 88521223348365)) (lf 9371806279240076607646) (lf 130857655943338) (lf 119856096477274))) (node (node (node (lf 1122437) (lf 1144008871808794668) (lf 1122437) (lf 1122437)) (node (lf 1515687) (lf 7674737322161552801800) (lf 1515687) (lf 1515687)) (lf 8043708269824413548682) (lf 3162391)) (node (node (lf 5436088337) (lf 123157516943414) (lf 5436088337) (lf 5436088337)) (node (lf 12819226795) (lf 882806692101259286) (lf 12819226795) (lf 12819226795)) (lf 1728659) (lf 3342687)) (node (node (lf 12416458903) (lf 954875276826345544) (lf 12416458903) (lf 12416458903)) (node (lf 12953526453) (lf 999900283486847014) (lf 12953526453) (lf 12953526453)) (lf 15101321435) (lf 102263910432826)) (node (node (lf 12819112095) (lf 1144030862041284692) (lf 12819112095) (lf 12819112095)) (lf 5033730115) (lf 1144045712696787118) (lf 128650914381831))))) (node (node (node (node (node (lf 286725) (lf 139646433361931) (lf 286725) (lf 286725)) (node (lf 12819095703) (lf 123159933026394) (lf 12819095703) (lf 12819095703)) (lf 15235326147) (lf 7583957040)) (node (node (lf 352267) (lf 864790092555223092) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 6493920523659648335884) (lf 12416491657) (lf 12416491657)) (lf 1679437) (lf 3326231)) (node (node (lf 14026940557) (lf 100063612010550) (lf 14026940557) (lf 14026940557)) (node (lf 35737416622125) (lf 7674737329858134196246) (lf 35737416622125) (lf 35737416622125)) (lf 46734747664404) (lf 3219847)) (node (node (lf 12416458901) (lf 112157702848584) (lf 12416458901) (lf 12416458901)) (node (lf 34088820293674) (lf 7453376409769309945894) (lf 34088820293674) (lf 34088820293674)) (lf 140202833862815) (lf 105557948628999))) (node (node (node (lf 1335431) (lf 918820092602056732) (lf 1335431) (lf 1335431)) (node (lf 106113677893777) (lf 139646433427556) (lf 106113677893777) (lf 106113677893777)) (lf 46734412128261) (lf 8121139288)) (node (node (lf 112711552835717) (lf 123157382725684) (lf 112711552835717) (lf 112711552835717)) (node (lf 90068884532267569981440010) (lf 7674566187574735667212) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 14027432077) (lf 3260711)) (node (node (lf 14161191059) (lf 102261292859450) (lf 14161191059) (lf 14161191059)) (node (lf 3959857203) (lf 7231889373497756303386) (lf 3959857203) (lf 3959857203)) (lf 122060287918230) (lf 864785690750451723)) (node (node (lf 50031738724379) (lf 15033303112) (lf 50031738724379) (lf 50031738724379)) (node (lf 69823350956091) (lf 936856486981271620) (lf 69823350956091) (lf 69823350956091)) (lf 1925347) (lf 119855827861576))) (node (node (node (lf 4630683653) (lf 1144000075715772444) (lf 4630683653) (lf 4630683653)) (node (lf 1351717) (lf 7231799291609604079624) (lf 1351717) (lf 1351717)) (lf 13893165251) (lf 3252619)) (node (node (lf 385055) (lf 7822284278442500816950) (lf 385055) (lf 385055)) (node (lf 24741897609229) (lf 7969885229540465754124) (lf 24741897609229) (lf 24741897609229)) (lf 14966989007) (lf 3227973)) (node (node (lf 14295408787) (lf 1144037463137697850) (lf 14295408787) (lf 14295408787)) (node (lf 3557179412) (lf 855785095008075808) (lf 3557179412) (lf 3557179412)) (lf 51683154083866) (lf 1053941277911760948)) (node (node (lf 18143888236565) (lf 954875279242330188) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911309471) (lf 8191246189211708604484) (lf 105015911309471) (lf 105015911309471)) (lf 1925227) (lf 123159530528852))) (node (node (node (lf 581639) (lf 1008922876306948140) (lf 581639) (lf 581639)) (node (lf 1324087980348203014) (lf 891813890416492552) (lf 1324087980348203014) (lf 1324087980348203014)) (lf 50032947060803) (lf 3326221)) (node (node (lf 1695919) (lf 9371864823832450269238) (lf 1695919) (lf 1695919)) (node (lf 4228259887) (lf 7674728321559367811092) (lf 4228259887) (lf 4228259887)) (lf 123159329751244) (lf 3342673)) (node (node (lf 12282159251) (lf 1008922877649125440) (lf 12282159251) (lf 12282159251)) (node (lf 855785096552530070) (lf 7674728330355460833316) (lf 855785096552530070) (lf 855785096552530070)) (lf 1843405) (lf 123157517262902)) (node (node (lf 2214846487) (lf 123159530209364) (lf 2214846487) (lf 2214846487)) (lf 4362469408) (lf 62129856929871) (lf 15033204747)))) (node (node (node (node (lf 286731) (lf 7527082315773431414812) (lf 286731) (lf 286731)) (node (lf 35736342749213) (lf 1053962167626055770) (lf 35736342749213) (lf 35736342749213)) (lf 14161633475) (lf 811091)) (node (node (lf 1400971) (lf 98962757976116) (lf 1400971) (lf 1400971)) (node (lf 1515697) (lf 5682272791614206427148) (lf 1515697) (lf 1515697)) (lf 44535388872717) (lf 3277083)) (node (node (lf 11879587985) (lf 9371999931821271629878) (lf 11879587985) (lf 11879587985)) (node (lf 11215908654132681342992) (lf 8191327228716233981974) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 119311307415701) (lf 112159246352395)) (node (node (lf 14563942537) (lf 116554944118856) (lf 14563942537) (lf 14563942537)) (node (lf 105015911276715) (lf 7305703380186586021930) (lf 105015911276715) (lf 105015911276715)) (lf 9371954918371161129118) (lf 123158187737099))) (node (node (node (lf 1597579) (lf 954848889621086236) (lf 1597579) (lf 1597579)) (node (lf 123708011454609) (lf 5460866824533992112136) (lf 123708011454609) (lf 123708011454609)) (lf 97926681115943859833552900) (lf 69826908110942)) (node (node (lf 7527046280383705464964) (lf 98964100382772) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204227498147) (lf 828755799320117260) (lf 129204227498147) (lf 129204227498147)) (lf 5436465227) (lf 3195179)) (node (node (lf 14161240211) (lf 1008918479199895610) (lf 14161240211) (lf 14161240211)) (node (lf 12282405043) (lf 7305703371390492999706) (lf 12282405043) (lf 12282405043)) (lf 1777753) (lf 94566053412871)) (node (node (lf 85232590831888008332066826) (lf 7517012040) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 69823350956063) (lf 999907981276201030) (lf 69823350956063) (lf 69823350956063)) (lf 15772442787) (lf 15032975371))) (node (node (node (lf 11074084997) (lf 7527091331768779194412) (lf 11074084997) (lf 11074084997)) (node (lf 55528894275589) (lf 5903651732698609958920) (lf 55528894275589) (lf 55528894275589)) (lf 44535120453701) (lf 3350935)) (node (node (lf 1187975) (lf 864791192066850870) (lf 1187975) (lf 1187975)) (node (lf 26391299260428) (lf 7674539170375017906196) (lf 26391299260428) (lf 26391299260428)) (lf 16040714443) (lf 3227975)) (node (node (lf 14295474325) (lf 1053944575440011322) (lf 14295474325) (lf 14295474325)) (node (lf 101167217918116) (lf 7305793446681575456800) (lf 101167217918116) (lf 101167217918116)) (lf 14967070923) (lf 1144013269854748683)) (node (node (lf 17594132414484) (lf 981896877006602316) (lf 17594132414484) (lf 17594132414484)) (node (lf 140200551833775) (lf 8191291226307494019142) (lf 140200551833775) (lf 140200551833775)) (lf 60480320782378) (lf 116556286296075))) (node (node (node (lf 1630343) (lf 9371900847131911159852) (lf 1630343) (lf 1630343)) (node (lf 1433767) (lf 7231979435594699227144) (lf 1433767) (lf 1433767)) (lf 99739700883462732043010058) (lf 3260687)) (node (node (lf 2214731789) (lf 954863184077553718) (lf 2214731789) (lf 2214731789)) (node (lf 7449468971) (lf 7305604289999667413014) (lf 7449468971) (lf 7449468971)) (lf 123159329734800) (lf 3277145)) (node (node (lf 1499287) (lf 981890279936835648) (lf 1499287) (lf 1499287)) (node (lf 106115288719541) (lf 7305703377987562766374) (lf 106115288719541) (lf 106115288719541)) (lf 1679517) (lf 100064887242806)) (node (node (lf 4228112411) (lf 1053958868151599188) (lf 4228112411) (lf 4228112411)) (lf 869299194036617376) (lf 17114718443) (lf 15033491576)))) (node (node (node (node (lf 548899) (lf 9371765730346996776988) (lf 548899) (lf 548899)) (node (lf 10625612834976808796176) (lf 128657893703780) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 46734143692867) (lf 1859763)) (node (node (lf 80999653353768227677749252) (lf 1008918478797242420) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1400875) (lf 828747003226963980) (lf 1400875) (lf 1400875)) (lf 43985633050636) (lf 3244321)) (node (node (lf 1204243) (lf 864793387868880954) (lf 1204243) (lf 1204243)) (node (lf 12953460911) (lf 7674566195271317061658) (lf 12953460911) (lf 12953460911)) (lf 14967054535) (lf 819740903416971292)) (node (node (lf 972878685320429716) (lf 1144030862041055304) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 104466155454634) (lf 7674737340853250474026) (lf 104466155454634) (lf 104466155454634)) (lf 123710025179297) (lf 1144019866924613643))) (node (node (node (lf 7158066364012550996100) (lf 123155772112924) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2885984291) (lf 7969624018563054534664) (lf 2885984291) (lf 2885984291)) (lf 116561454579844) (lf 140203773386943)) (node (node (lf 139271) (lf 9371999930721760002100) (lf 139271) (lf 139271)) (node (lf 6862972516324592599178) (lf 882806691430170636) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5302214727) (lf 3178801)) (node (node (lf 46731190509587) (lf 954865382295502906) (lf 46731190509587) (lf 46731190509587)) (node (lf 12550856883) (lf 7453376403172240179226) (lf 12550856883) (lf 12550856883)) (lf 189124053770312) (lf 819754097288069172)) (node (node (lf 120409073901723) (lf 128650914381896) (lf 120409073901723) (lf 120409073901723)) (node (lf 106115691405471) (lf 7305793463174249873470) (lf 106115691405471) (lf 106115691405471)) (lf 6778552356) (lf 9329115208))) (node (node (node (lf 13221601413) (lf 864785694508711980) (lf 13221601413) (lf 13221601413)) (node (lf 12148056227) (lf 7305649318299359805448) (lf 12148056227) (lf 12148056227)) (lf 44535120453641) (lf 3260681)) (node (node (lf 1302667) (lf 123157516714038) (lf 1302667) (lf 1302667)) (node (lf 792728653582860428) (lf 7674566191972782178324) (lf 792728653582860428) (lf 792728653582860428)) (lf 1712209) (lf 3162443)) (node (node (lf 99516339626117) (lf 954868679756546112) (lf 99516339626117) (lf 99516339626117)) (node (lf 101167217803412) (lf 828753601907441700) (lf 101167217803412) (lf 101167217803412)) (lf 122610245001371) (lf 864791193341919286)) (node (node (lf 88521223397517) (lf 112158239916108) (lf 88521223397517) (lf 88521223397517)) (lf 9371810785588751548574) (lf 131407411765419) (lf 119854284357639))) (node (node (node (lf 9740205138888510980100) (lf 94566053871660) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 12416589991) (lf 7305793433487435923464) (lf 12416589991) (lf 12416589991)) (lf 129206375243971) (lf 3195157)) (node (node (lf 3288473609) (lf 981884781841825846) (lf 3288473609) (lf 3288473609)) (node (lf 12819243183) (lf 828753600967917590) (lf 12819243183) (lf 12819243183)) (lf 1745107) (lf 3244383)) (node (node (lf 12416376981) (lf 1144019866924908608) (lf 12416376981) (lf 12416376981)) (node (lf 12953526455) (lf 909828290939273254) (lf 12953526455) (lf 12953526455)) (lf 1576312102422429726) (lf 981886979388424203)) (node (node (lf 6375858207) (lf 1053958869091172436) (lf 6375858207) (lf 6375858207)) (lf 106115221553312) (lf 140203773485231) (lf 9329115236)))) (node (node (node (node (lf 1204357) (lf 954848888547246108) (lf 1204357) (lf 1204357)) (node (lf 15100813471) (lf 128657893818474) (lf 15100813471) (lf 15100813471)) (lf 46734412161093) (lf 8121147447)) (node (node (lf 95117487743109) (lf 1008922876843819060) (lf 95117487743109) (lf 95117487743109)) (node (lf 58827831861283) (lf 7674539165976971395084) (lf 58827831861283) (lf 58827831861283)) (lf 112713566560397) (lf 3195173)) (node (node (lf 1812127763) (lf 864793391090106426) (lf 1812127763) (lf 1812127763)) (node (lf 12953460881) (lf 828753601236353050) (lf 12953460881) (lf 12953460881)) (lf 14967005335) (lf 85769960259595)) (node (node (lf 1269787) (lf 119854821228616) (lf 1269787) (lf 1269787)) (node (lf 855786745484361882) (lf 7674737344151785357360) (lf 855786745484361882) (lf 855786745484361882)) (lf 123709622460577) (lf 116553870278663))) (node (node (node (lf 4630585349) (lf 1144000075715608604) (lf 4630585349) (lf 4630585349)) (node (lf 15235063971) (lf 7305577260705321746440) (lf 15235063971) (lf 15235063971)) (lf 12027628456416746422278) (lf 140203706269886)) (node (node (lf 253963) (lf 7822257256844736544822) (lf 253963) (lf 253963)) (node (lf 8633913991695749628042) (lf 972878683977744396) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 7449731143) (lf 3326257)) (node (node (lf 10182836931262867980292) (lf 981886980865081402) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 12550824083) (lf 7305658338692754096160) (lf 12550824083) (lf 12550824083)) (lf 15101272277) (lf 837768496066019380)) (node (node (lf 8043618172539944263818) (lf 8043735291414593568844) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 140200686117047) (lf 7969885257028256448574) (lf 140200686117047) (lf 140200686117047)) (lf 1630375) (lf 112159246647372))) (node (node (node (lf 1105927) (lf 94564711465004) (lf 1105927) (lf 1105927)) (node (lf 12148056197) (lf 7305676339897124077576) (lf 12148056197) (lf 12148056197)) (lf 48933166948361) (lf 3195149)) (node (node (lf 1433735) (lf 1008918478931460150) (lf 1433735) (lf 1433735)) (node (lf 96768634421388) (lf 7674638249566820237332) (lf 96768634421388) (lf 96768634421388)) (lf 12396576851988690042896) (lf 3211601)) (node (node (lf 10256632915856606773254) (lf 1053947873035092032) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 531458844581576726) (lf 7305703376888051138596) (lf 531458844581576726) (lf 531458844581576726)) (lf 1794261) (lf 954863185621057590)) (node (node (lf 10805813389) (lf 981901273710936148) (lf 10805813389) (lf 10805813389)) (lf 1581121) (lf 129207784521898) (lf 119854821228555))) (node (node (node (lf 1187977) (lf 1008906384169156660) (lf 1187977) (lf 1187977)) (node (lf 1368201) (lf 7969885227341442498568) (lf 1368201) (lf 1368201)) (lf 8634004080183119200394) (lf 3211543)) (node (node (lf 5436219409) (lf 1053965470321688630) (lf 5436219409) (lf 5436219409)) (node (lf 16040452267) (lf 891813891356016662) (lf 16040452267) (lf 16040452267)) (lf 1744981) (lf 3285391)) (node (node (lf 14563942551) (lf 981896874993221704) (lf 14563942551) (lf 14563942551)) (node (lf 1515701) (lf 1071957877524906022) (lf 1515701) (lf 1515701)) (lf 15101321423) (lf 102262634921991)) (node (node (lf 14966595743) (lf 1144030862041350228) (lf 14966595743) (lf 14966595743)) (lf 5033746499) (lf 62129856716849) (lf 128652189565034))))))
set_option maxRecDepth 524288 in
private def p23872 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x317c09f4ccb860618e2664c3fb087d047e0f6811f02c11abe17186af0545331e36e84de998b18dc18183da99870e841f24cc1812e32fe3308cbd8caa01ca65dc107094a02ba65cc401086d32de328867d0dfd32d601d8cb380e6195c34c821498e3025c63882a2986730cc0394cb18ace08c2657c407080a186a656c1f10df532762ff84b509c1325e1e983d50606321e2c08638990b1944640c67d02c1313607880430592313263dc11109d1315e26d84908d4f1a9c341815e80f7018403d4c4d81063132627c083192d309e0328c2684cf019413344f381de315a277c4f309dd31160f38c4484b3054412c470781f2321a382c4b309c91c0e0418c7a8e03079c64e46ff83ce320237ec083190901e6030807880eb018403a41ad810a06b204dc08301350a8e04382a2835f02140d741b1810a06c2220c0670881025e041809688e30224238443f80ce10fa222c0670889110e033844284d30194134416180c605820b1c06302c50596031816482bf018c0af446f811211ba04cc08301310276041809c854f021c15342a5810e0a92322c7030c891bb638186ec8cf31c0c33c46fb8e0a313a320c7050c811b5e38286d68d831b0437e46f18d821bc2373c6c10dcd1b2636086c88df31bec38046ef8dfe1be2362c6ff0ddd1a6637f86988c871c1c321469f8e0e1b12325c7070d3d006632580188c93192400c46458c8a0062321c643003119063208018995707946554c0b811e302a27ac08f09e92fd60888bf488fb024423e40b3811602ca057c08b015d11fe048847e8907024424142bf811e0afa15bc08f056d0ae604782b88577023c15d4be3811e2f8a15ec08f057902b604580ac8157022c05540b1811602c25ecc08d17b106f604681bc837702340dd41c1811a0702631c30318c532ae042811b038e06b203dc46100f532a62d68036994f12942754ca587c2086262dc0f718b5328e17380fb07c20c3a039c06100e532862cf84ec993f13e42ad46db8d821b6a344c7050d1131be04180f10592010c04b46a9803231bc3544c9d8232057a0fdc1fb01d1326e0b3813097cb05b4294466f811e2f92132c06504c9032e33780ca9933044c26380e8992f315404d4c95862e03a2649c5ff09c132461f08212991f165c2944c8d8d961942133c2670195322e36686d98e0e1b62644c08f05ea03a2240c091090112160488484990f117426f407b80f6317662e8218800f0d6c0034c858072026a641c6550d6119ce36e84e08cd319cc0654077819619a4382865100ed3206030816098ff19543704c4f8cd2032a613cc2704c91a9603086a4988703d461ac06100f51a9601e807284c70184621400780c21a9437d86a904c6004c0038c348d4b018432c8685189d099e352826698fb01840b24c39819630e410c4c3d8032032c61e86428d671bec3594c3f811e30fa363c7030d8d1b5636086d498ab3154065466b8cd6032a5f7c0cb09ca2fbc3344c7b80c203b404b807518f3195433042a1810e0a8263bc3a707c531d6340869698e71b9c360866698e31acc37d866498b3022c08282d518b1193e32786e698df1bec32546718ce2032a636c327068d31ae1ba83f084e709cc1b24c6984060f72633c28507e1319619683b1071119de33b87070ca5318e26480e898c313542c74c538202314a62fc32706891ab638286ac98bb1a5c32ac7030ca9316e0328c5a8d730a2416c46af8d5e1ae41884c5b807601ca32fc7070cbd1ade35b831098b301540554c478e0e1aba352cc470d4931460328c5098af07940e480cb0132315633487050cb9314e045804b0155193e065864f0ce519b633680ca8d9f1c0c3674c5184720992627c073000a057a626c097061e197c35cc7070d71312e0488c49898603a235ec6bd01951a063818680988f1c0c33646bd8cde1a0c0af464d8c9a1af233ec7050cf930de0318c36988b018c01e80f5188701cc610c0cb18421942347c6ff0d1d30c636586928d4330c43504c418e0a1a82345c7070d1530fe11d82be8d971c143654c3d8e0e19aa61dc693042930e66108692837f02340df4c37823e191e065866d0c8e1a040b04c3582be01cc619c67d18631c143284c2f8d2a30b63838676984b023c6124bfb81222fea615c64d0d5130a62d285ca984f1aa4065864d0ce1309617e82ba8387023409481c298470c3c35bc0cb0d6e30863828668983f034406983dc983b02340e143d78c3a18921eac3d701c60f5260dc16f06d1306618283e2982f04441184c15865e0d42609c23f006d30462788546981f18843194c0d866205541a84c0b848a0bfc15c44f585fa0ada277c4f109ea10b400c86c30e0a1902273c4e701aa13ba1aec62107560d72604c01f006610ca5f6c40917d9301e04884cb08121212602c37b069d300e0048005000212c422a843f02c2300636886838dfe1a0a5ffc5bb0c352ff6198834e847f08f411f861a97f713342424bf989aa03a25fbc4af09c51bce38286f297eb166426384ec97e7038c1184bf189be1b2c5f7c7050db909660a28259006d2fb604884cb08f92fae26384ed01a2163a5f4c09108061264261847c97cf11ac2a24be585fe0aea5f1c241056d2f8623585ce97bf18641bc827106d12f762ba854d097618ba5edc46b0a952f6609781bc8c4f187c3134bd78616181a5eac32d07460e1a5e9c4db13a9) (q (ReplayFast.packedGroup 6 0x1c66045808f05b505de39d81770e7e1c643b5876e8b7316e430d476b8e420cb41c481a70fc2024404684f9168e156c4048573181d1cee0bb87190e761dbc1d187948eaf135c300473b82ee1c643b783b110120e8431d8799060a178c301880482ef1cfc38c817707421db455a873b034e1fd45a38d0b0fa91cee1d0873b1a161df439d83a10c76342c3cc83050bc6180c3f6473b8742036c06c8091011e33e43ab85dd16261dac39d838d05361c941d887348feb069c3fa479987e205f41fa47578f321dcc1d387568f330e8c1d887988ed71dac1d888028feb1fd43f283b10ec91fd62ae876707621fd255ac08f01162a8e16e828505b52a7e047808b16611db638b871d8c3e18920bbc73f0e322a8c0bb808b011e1c7459887128e3b1c5c1968091011e36e467b871c82ef2a8c38c80d701b22ad41ee8a9f02ee05cc0bc83f7060a2d1c3b687d50f221d9a3b6cb47190e16042f185a109ae18143b687910fb92a7e06b80d90e322a8c55a83dd0e762d1c0ae8389034e0d7c3b2473b865a0c9c54f837d0e752d1e048808d09f216242ad47298e5215743964b3186320b6a55acab5162705dc0b983f2956b2a640be808b011a2ad2565c5a50b652a8e39f80d901ae0f4c551871715961d5a569c25b05b92b2e045808d07ca083454c8177168e2cc2551c71902ba0cb41af4a9981160234545ca8b15312a7e191832d064e0d4439d435f8c3e0d7a545ca8b15a6072c5514a9995322c4a3c8c32d0f0b069c1c44779807201d463c86fc8e7f1c640ae87790e7e1e1406b871901b2022c04683d3044615a40f18133029a1d9c3a2832d068d1e163c2822307e51e162b487910ece187c19683a306bd1df63c883a30ecd1de6045808d02fa05dc0f1473f8e321cfc10682230ede1e541d183e48e7f022c04681e302660534636874c8e331cfc38c85690ef11cfe3a987810c3e1cfc29786228eeb07340e38a9e8e7f035c39f878501b22b2c1ee87750efa1de464385810bc6168426b83f7060a18126dec4f10a092b86278850295971cfc3c283f30eeb1cfc3c2822d0ef11cfe3c0837f0e7e1d4c192815d0c3e0e043ba835e95332b2c0e68a989517071c0e48a8a8eeb1dd406b80d907a636f43a947858eea1d4c06b80d907a636fc0e287750ea6035c06c83d3019a022c04681730462342c3c283ab156b2cc455a81cb15c136fe0458dc11b7e2d1e55a81c9168d37060468b311b7f0e8c6dec3ab0ef2342c3c24dbb80ae02ba6dcc29b070d36de12182450c3536d604382e30ce1101620284f70871190603282350c8136ce04484b90df536c61be8daf82a20d5a6d6c10505a202ba6d5c203072606ea6d4c10f1b4f07f40744da5821e368e0ff80e89b4308ec15b4d9980d636626cfcd8b01d202341ce4d9d86160f8a6cdc3ff096e11646954d9980de14aa6cbc4d30c71365616182a08d5f17243574d938072122c04c4d918a8611ba6c7c5c908e136362788be69997011c6654d8b811e0bf40744d898bb6301a6c3c45f1b0b1404299467788be140433b80749b0704b41c88c1d0b120f5233bc677028136060968c1c8c8f018c3234c8399060a826bfc2c51afb08e41504d7b80ba00da6bcc237058e0a826bbc5a90c3535d6171823705860a8a6b9c39309e935c61d08297072d35be08280ae9adb0cdc1cb4d6b85ee0f726b4c14d06a1359e12d834e9acb05541be83509ac7048c0dd4d618bca18c221dc2fd07b510c621880230875357e02b849f080610ca6aec3250689356e198839c87170e9c1c5435586620d526acc37d06ad355e0b7852c9aab13dc2894d5382de0d9a6a8c2b10739353e2f285ce9a9b05bc29d85269a9718743114d498a0a351e30586229a8b18242d84d4386160b2a6a0c13b03a534fe15885da9a7b0ac41cb4d3b864e0e3269cc23b057134de044808718d134d618c83f098d316942e84c2b89e2152a369c2fd072631a2132c0650da61b3c615866d001e0992699c08909761bea698c08b020603a2697c057015934b632f86cc9a572e7421f4d298cfa1972693c1cd012d34962d385d8973b323403a4b9b973a2e8422f8b9a973b114c22c8b9c9a4715742b381bd003e02b2690c04b0159347e1008129037534762aa8bd899e7025c67982149a3704b419881ba82bf07cc1ad815e9a3314640ce4ca981e60114247809a8d5f0b0c11b86ae881b16bc654440b881a102c30d46a18d42099268bc4a703be02b268ac4f10a89344e11a86a50d4209a2688c32f069d343e25986fa9a1b01ac10380e89a17160431e4d09807211742478d0780ea341663c80989a0717d431c41fb80d607ea672c0ed19c9340607384e899ff082c1e94cfd866e0e721dbc3b701d1326617b820b193133ee1058bf899f317f467bc5a70bbd318e103806b18c533d610a809919e7197c34a4cf1995e10da5fcc30317f133be33c866099db072410a4ceb98fe137a674c689035d31c607d81cd008231c2673c48f013131c61628c7099cb00e40394ce38ace10ca670c67d023d337e0b08cdd8d06192266dc4c509d13366193838683c3041c0f084a70159335e200843299ab00d421a4cd3865a0e22668c009087d31d610a8c7502c130ee37d8c3a8ce71bec3394ccb8a020502640cc810ce9321666583d2986b321461a41ad870606b2667c23f04c1333632a8074993b03dc2308c9c827f) (ReplayFast.packedGroup 6 0x1bc03484a7032229fa253c06900de00a400d84a709fe14042988a770866159c3f744a780d201bc58a8a57146a033c00d8bb3015a01bc03484a7095229f422d8a76976701a4037806b14ae28d4297813303be065252bc06900de01ac524811914ae29440f68c8115d1295e020806900de01ac524811900da296c06e8025037a30740e281410cea19e433e866102be058453880b90726025c52b8a5e962b14bc037806b0abe14ac2be87c495d301040e5814095cf19e43464ae58052006c2b28ce2947b073467a4591808203bc58a418d81c2063406784ed15ca2ecc03780690b22299c532844f14d116465d98ae517a228f20c6cae5176616440378069031a299c532844f0b3629a20c6cae5176606342c84a57858a0b1c530828114ad06362cd818d147929060358069148e113c5254a3d80d228f45204ae58b222b942cd883315cb2b9422e8ae70b2201bc5d5818d15d12e8e164809a95cb2b9c5d9859100de2e8c0c68ae495cf115c5d9859101c2033c0378ae7186e371629e84ec95cf16445d9845308ae063457346878aee1b043434dc38b3e2d22573cae70b3620ca6e0c59b09d1143628684329b7f193c2714c518cd21b042bb4bd1831a16425e7c29b17a92f2e34386c10af52ece2c88b518a1a28ca576c45908a229922c8c59115c715cc6cc4a4580de2bb4522845914db115c5d94a45975a165e2308baa8b23165c522859115c629b422b845308b22d445e5859317912f1e126834a94db165c522859115c601bc5368bc708be11845a88bc2978f01bc5e6845d16a22f125dac2eb18a129b65718a450b2e16442c9806f17a2117c2308bc714da2f3a5d7c1f3000d2b8e2c88a450b2e01bc0348ae3175e29fc53e845b16a229da5d7c069175e2a042278b5114f52ebe034845508a229e45a8c029003614446714aed80de01a45338a6b08aa29a2575c0cf01c213aa571ca450b222b762c98d9894db00a400d84a30a2210ca2c8cadd0b2e01a42c8818d14d916462c88a4495bb29142cb859115b92b7e5a7845716a12b760378add031a2eba56ec4570b3606345da4a45948a2b6629786290fdd29164a687ef0f8a290e2988628939b18341a3493f80de01b45c589cd1711165e2cb806f14862ba449f8a331479290e037859715d6164c41945978b2e290c419845715c62b641478add15bd290e2cb845308b2115c521853d15d9290e2b28a4314662b9a521c06900d616542cc81948b2f01a452285970052006c4198a41147a24fc21b459780d601a42cb853d0329165e2cb8599148611545204d2d8da21b3c341866d001a0582677c6150a5113ce04284f295b30a2456c4add80da2b7417280f70d4308d435086a499bb128c2744c3797562cc62298ba6946700a400d84369263038406784e9126228ca58ac1cd16612a6e54d8b1503962a9254dc1cd038e2a6a49fc06f00d614ec49f4a4f8c3a18ba3eec2350fb928ee1ff846e947307b461b4a3381ba00942b781bc946328c451d8a2f039228e2518ca311466072c5274a31839a071c5184ccd849a16da598c09919de050251fcb1314cd28f60378a3d08ae11745724a3d80de01a451f844f14792c4e22b845d1745283632886cb087d27866968098939b01bc036806908aa118452d494d80de01ac49fc4f70a511a9e353826892630384067856109d123de1d58c0e91c70464323484187720fd2419c0e1019e13b2415c6570da2115c21f800900e91f761728c268fb70fec228843e8fb3137c3ebcccd0dc117862d385e08f7f127c3c2c40308f91dae06880d30b120f722aac11b039606ba234c2e901e219b2232c555183906c62a181b0884f018c0fa8670870f13ec208861a8343155c5f641398c3e342c643813903410696589861a8343178c2b3855d03420f2459888e30ed623da0d0c5e3126224fc2f7876b129904e66858c87027215741d0860d0bde28342b48785108104e62ae8c870bc6187c09c88f70ed6159c47141398aba342c64383030bc60e84306860b0c120f442b285670ad220cc3df882b0bf21f643eb87dd0fb6273407480eb070e0e242e5829f053a06840d2846908ca19b432284270272141a3ecc5670ad220ac30687848f7f1efc3b587d8906727843b589c4905720cc3b5882a966317bc4854b13899e174c208847e8ed718243b54ad189ee186a564c423156b16942d84aaf8c161412547c373182920261df863c900b10842d848038b661fd630486248fdb07f46c5479987560f923cac05701651d9e048808f19ed1d9652c8b7308a62dd23b0cb6b16ee17245bf475d81021d4e045808f06321ca612d82d68533096c1ab408181021e0438e875281030a642b4808107021cc43908567011602343e180950aba1f840d38a968e2f0e8431d4713865a0ec46dc470b85922aba14cc0810fe504de26d8600810305dc38987290e3a1c5c3b385650eca1d84385808b0102023c04681a71856159c3ae809508ce2a5454781d303a20a6409c813719ba1c023a2c22d07ed1cd621285b08e5315a43b3832d0116023411181e3026605341a387448e4b08340cb47138e4a1e5439487128e5b2b4456481c915111ca63968735034e1ca23cac5690e591cd61968c6507121cd41d08d0a8efb0c941a3476f8bda1be433847658aba1d923b6c24d18bd1dae23585ca8e7f04ec1a3473b8b4a0a6c2e8c46b0ba1))) (q (ReplayFast.packedGroup 6 0x6e014801b02be2534219411d800e0094228845500d203845728a7881c30634012811d094e038406784e902bf15ac3e285310fdd0476099806b00d20652012c18d026601ac03480250329017e07d8646804b01a4003811d1502113c53d8ae5004a001c08e835b031a04640348a810962017c06e80cf0462057c1f4864701ba01a40c680250232001c08e8a810962017c067823103da0764529435b80da01a452e82e506b50fa603480ff06b70a3c531415f8106021451b81d714a5017e036806914ba017c1f683e914c629d417280ff06b607cc35e83770e190476034806d14ba00940c680e1019e129c274811d07d229d41ad837706fa088c2b5875f0e2a04ec39b411d81c2033c253811c804b01a4012815f148a29a4003844f16a229920afc06900d600940c6813302be064c003806915da29ac2cf8832804b009407a80ed000e114c22c80e1019e136427584ed0a1a12946e18ba88a1b2a842cf8abe89b30094076800708ae01bc5228c37157a00a400d84a90a1900960c6803b00e6009426c8b511489136601284d901c2033c342859f19b91a16034818d02661906035819889b3063409982eb80d601a40c9423983ce064608c8160804f07d40b040258ca219f4003845708a611640c6806b17522e9c57e8119004a167c37f8b48804b001c229845710662e9a003c0e1019e01bc11c8007004a009c0c88b1319422eaa0c8cb51004f0634035802500d204cc0cc4025800e08e40c680e1019e01bc1478191004e2e842308b9f09d601bc3208ab301da00ec24380250ca601ca012c0ed00de01ac57d806d16de00ec012865f0132026c14481c503962d7c59782c70e222e3c6898dab06b62e62013c19105d6001c0c6823900761a1408c80270c8224fc62d8653185a12a40678029003602b421981c509b11a962af8432804f03dc01d806f02be24fc62d86510ca619f432f8289004e2b142308ac6804f00a400d8027090e10d20afc0e1019e128c275402780de009c04c809b03962e8c16082c502be2c646b98b5c8d0b03dc01d806f00d62c242308b0700e6194c32f864115222bac243809b05920a2457a4641819e006c68b41918322001a1afc2c9012d057e037806b15ea2d8c08c815e85d708e4037800706be0644175453f86160f9a253c5991b310d7e147835f07d201bc036806b03222e6c07b853f08be2c045c284a7176d14fe07b806f00da01ac5848b8b177e129e1728bae86bf0384067859d023b047427442eb85d6118422f8bc285d72f1422e8bcc823b0374067856f1961001e0378007169604741478b44823b0634037806b000e2bcc08c806d167e2d2c11c80dd004a316c17286510d5a19f40af8b4d023a07141758aa5153636ac0dd8b43070635fa175c18d0472001c0378b4b023a07140358af3023201b459f8c5b0ca219f40af86590c9a0b9407b80cf003602ac16083e5061d0476037806b15e604640368b3f18b619443298c2d0cbe03dc01d814109fe04745aa82eb169e107c20b8099154a0a2459d864101121c3c24d8b5285d701bc014801b0866121c25280991549047603780f70052006c26b845d15be10cc243809909522a92003c18d047200ec037806d00d6129c00382eb0d0a031c0f381e915f22c1c57d845d08c2316c5808b090ca2194c6208c2d146613fc0a08013023a09a41af853f0fdd1a1611c818d01ea32d226cc4ff02810bae003823901ea063401d806f00d60a3c26c8afe800f129c11c818d01ea0374067806f00da01ac012801b038a07340e3868517122c1c5628b3903ce02ac0dd82c10706001c62c82d116d22e5c352823505d6320a003c02501ba06ec1c1806b00de2c1c0368b89173e1c4462d80070ca22ef43568dab1afa2e5a342c18d039a071411c80f500de033c036806b00be006c22e86850d722bfc57c8a91160202b4055849f05820a3c5828afb0e2202242578c5b0ca2196437d864d1263083c18746b9804a071406e818d0472117434281bb039a01bc067806d003624c45ba8aad170a02b4055828f093e2dbc5c38089095e1ae45d9839316b22e0c1738c448d730a3c35c4931831a04640e2823908ba1a140e6806f12622ae41478ab3196e316a498c0dd004a06f4067801b0ac202b2388c06f004a0b9417882eb173236ac5c74685838e071407a806f019e01b4035805f00362a6c5908b3315de2cd405681e7093e2cdc1478089095e2cbc62d82e5184113660f38cb2894f129c0f3806b00de07ac58581e515de164c49844a781c2033c2768239031a03d401d84a7197a1a5a253c23901ea085406e81c5004a01bc0c684a7153615740de44a7838a033c00d8567015908e60378069031a299c2538a7f14ae295411c84d90b3629f226cc06900de01ac52481e702320584340869701ba033c07e8215038a07340e38a351a46294211cc06900de01ac524818d14ce295c52a81e7023205843408697106629f407e8215038a073451a80fd00d201bc0358a4903ce04640b086850c9a1a0c0368a5b019e017c00d80ab058208e452f8bd105a21364530871105ca032a11cc0fd00d201bc0358a4903ce04640b086810d2e19fc623806d14b6037401282eb04720a841c182150376071c5284bd1819e006c05582c100da01bc0348a5b05a2298417280fb06212c560e68b149767033c00d82d301552c56077809894af) (q (ReplayFast.packedGroup 6 0xde46f948d791ae240a714c1f91839389e19d8c1c9c17382c4bd4e25806e06d460c4e2389f6104a5c6c33718351eb600387ac96b70234047839c8e172e343858b5a9c2f024470b4e2184160e6270fc3a707110bd617a82b699c703446714a55808a295270ec23b0579386e19883509c33080c60e4e17880600da70ac9250a6224d2709c2fd057d37f66fe884a9c2317241514e0f881e11f2706c3a106cd382e4a983a3122938261d383e49c0f05a40ca4df79bd2186a6f8cdf11bed381608c81e70c8d380e2008dfa9c030c9c6dc4dff81a603441ec4dfd910a0a6c45a4149829200da6fdc333066a00da6f4c3391bf5037e03680df1bd132ee02b8cba9bf70cec01b4df9898e13a26fbc91f0762233a4d5ca23135627b26fac16b032937ce0b7836a92cf05341ab495b92e2259c298895a935714c44d5491992320ec44634df187560e9c4624def824a049c30d421b8442086a6f6c12b0a5137ae26d86069bd301ac06e83d906d50ede3568692876b0ed41db4de781420c7416d4de5850a0d3a6f1c3d7116d200e12688029227187430f89129bc30b2426c4ddf8bfe36fa6eec1730a510f6e06980d107b5376e2448a909bb30bdc1ed4dd79b6a0d3a6eac3c91a15374e2f18c86931310944c44dd18772342a6e7cb15190d373663984e29b9721ec12688b89b931b6436f4989884626225f1c3cb17c60e5a6e3c71d11f9370e30d859b8b52166a6dac25704be00da6d4c2711965125604984949b0713ec6bb4d7f8e3a21fa6becc7309bd35ce31186090b65358e2c586389a8f2b2c30182c31a11038617180e09a4f109421189869a47109421189809a4315cc3194d1d848e0d3a4e6c9cd0c65345e1268d13868a18442d94d098b4a1732679c46b1851339e293852909a2163a671c0e509d133761d08a40998b13342404cc189f6186a65ecc2d0d9932de2f28afc88770e7421d8398996b133423f4b518ae62d42659c379183532c611b86450d620a82641c41f1a8e140a640c71d11a531d62788bda98e318843184c5b87ae27b2622c8ad111a14c444f48d791d614c446b4c3797f20e5a60cc3990736023c5fc4c0b811a023c1cd4bf9867a0cfc01b4be385fe18ea2eac3970baa186a5e8c141185e08525d9c3b90c792ebe3088344975317942e586090c612e8e18586028907100c241490f8c3a187c4874ba180a604140554b9f8c4e24225cdc617072d2e661bc894c972f0cdc1e28396971f0eac1f14b8b8e3a23aa5c4c71d118d2e1e1ed8396970b0cdc1cf494d84e225325c1c4250a0d2dbe3be890696c70f9c5b182ce96d30e8460c4b63839a0d2a5afc5590c352d7612687a096b313e45aac16f0a4d2d4e09d8ae896a318e42f185ca969f01540594b4d849a2b2a5a5c24d1ab90b3604a82cc969301540564b21864a2c8259acb3506912d1618282d89687169439a4b3f8efa240a59dc425167304ec5524b358c26141a599c19f1a812cbe08380ac9643091c1a24b19879218f2552caa50a0d2c562f18c28961f0cdc1e38396961b0e5c10181bc961702140418d408f2f0f843168796961303941ed4b07848e16da582c37506d52c0e00387b28f13001c3c44b0184060f6257fc4fb006d2bf631083ab0c61086e10d80e8882310442424afb834e34ea57cc13b18d92bd626782ff057e00d42424af38a7a1492577c53113492bb629889a695d7080409481bc95d32734312428d89e2141a143c287051a0b7a572c4fd0c3519ce07f867295c70c7416f4a4f8bca293a56fc13b0a092b7609d877c95b318441a34ac7908a04ec4fd4ac583f203a255fc05d05bd1e8609d834a85f7001c3d0424184820bec15f4ab98246056a559c31b05bd2ab62828aa58c260d1a441c61d0c3e220a548c0f90fb1298e0778cf280f703e403d435f81f60d7a0afc0ef02bd20ae07c882a88d3020c2344a6181ea085252fc20b1b0529761718c708d7b022c35e4a5b82362ba252bc043174506c60f881b0888712fc2214a5581e6339a529c2f71b5129460208d26949b03cc684470581fa1c12381c0390e051436257850c9497081408e4025820a0092524c0411629291e1058cc4948b040c68b470180c61c0237ec0ed0df92906198839688cb08142324a3d840a34720f0c05303c117562ea8c0a946f0bec5f14a35810a021c69d4a3389aa0bfc074494d866e0d9249fc3bf0c7520ce00f8033086e1fbe2b584348f8b004421f475f8c320da2220c3fb08811cde1618ca28e2b1b84388c5ff09c91c3e27c85890a491c3602c815a89b300e426c4465825e119235ec06902022fe235cc23505e209a2351c1011a411a161028d628b3716ac01b450d87fa122423744d981da3302253c5ad08ee17621f6c20707b50fa615882d886b7192c351402585a2015c055401b8d9e10fa003c06b000e00941ad801b08b2115c586883300d60d6c01280070036116422b8b0d15c6164c587401b80d601a4526845508a2292c5238add00350d6e1ad8ad886bf07341af435b8b36001c0128ae500d629042298457160507660eb80ac831b075c0de415f808228f2012c0250a7a2b64012411d8aae06f202fc1e700bd038615086b31b6900a608c81cd18e900960148007004a115c22c845301c22b945e440e1831a04cc0358069032a129c014c7ef004a001c22c8628804b001c034802508aa11440708a79023a) (ReplayFast.packedGroup 6 0x1ea43ea861f11ea1eb41e883bf10e203a246ac25b1a211ea62fd85ef140a1e9c3ea87ad0bf23a9407489991406178c3d4887192da180430184db060a0c2c4e588710146396450047a99d4a1ea2139c32f1cba0dbc13983f08f531f543d680e90c060c1411483f48f4f187c4df88d50bc617ec2fc89bf0b02342c1e887a70f5203a429e875784561d5c2d049bf8ace15942f1860109b6290c4df4e599cb22b2a502c13914093a76261849b0901368e04884cd1b45389e19b8e269b4f176c2424c4d85d2313253fc91b08ba29fa35bc08305c60b1435b4d8f8562177a23cc4790bbd35ee1818da68907127c24146a181f61a82687c1cd1d392a2617c8320950f03f46874a8587fa363a541c49f1b752a0624c84ea945f115c54046a185d219b2172c4b11df503de5448a851af62a1c54480f705ca0a4c1448a2f0d422a0a784c4eb0ace13b26d9c1eb1b65309e2eb8ad484cb099461384449e0f0f7c52340798d06195c03c4f058d9e39422e1c5c30c3517062e0861a97df07ac5f74f0389be121c77f8bec9e0312bc26f4eff8a8215da77ec0f500e938461778e109a5b34b421f4efb889e33224a5cdb7057d03de07b894b145d2a1613e8a849df303e403b4ef7821e07ea705c4af07fa11c26f8c27907dd35ee1478a888d4f003400786a68ce717fc3394bef89662fba647c1e905ce1bea5e4c08705da19b254bccaf1af52a0607c8074881f13342074a7b8aae301a4bbc6f90dc9252e1498a88923b323c296491b923629ec22b8bc89237113c2298a808e5b2a5c39648cb921225dc1d1894a9187230c46583b11239230e1d583a71185145628a861a919337c470548c1918223241d8891a9deb25a440d813b110d3bce0b6819882e305c429344e589621154272477981da1de2778c05302b53bbe02d815a9ddb123462747d781f211843eb84e49dd7191c6968ee9802a10fa773c39d04060e5a10fc21f0b4123061d383ab11813b9609681ba9dc723cc49e83a312d52b4e24e854f1d0d293e138832f18351f2e04a829b1a851f263e587c9149e1f4a3bdc29b0ef52ac6045808f15a51dee048808b011e023404a8ab1152a11ac0d3877a9dc30efc685475d9ab61d722f0c091011e178267eccf90bb92a6e047808d19f92a3654d8a8c9dbf036406b808107a53b7628784369ab7023c0468d5a9db700d401983409db3096c4b34c1998320ab461b4c19806e06e460c4ed785620fa476ac2dd1da70414056432b865604d41a341638232058a768c6cb0dd1323603c8c8d1ca13b3e24d8107098613aa766c27b0b893b2e0f5815e9d93129469749e181e6394424589e09d8f07cc0c84e3981f238e2762c48b15213b0e09d88229d83065414981969d7f20e409d89ea9d7b14c44f34e9786f23a5a724c0471c913aee31083b10c613ae62d385da8bab0e5451e85d49d6f169c75ac5ef0bb53abe7578cd89d67048c5254eb187462f54757c3e3052e2d12756c4631a493aae1828e3a881f103c2a984849d530efc69a47178bc61c5a66ac02119a93a9e02980b2878713541e14ea58b1a18f2710c2051c413a8e27c8e0e9d430ca41a34e9f80c203dc17180ca9d3b0f841738c4c9d3713dc0b7852897a304640f38bd09d3315742b481bc9c5f012c7174d4d89ee353274bc16f03313a562f285cc96bf2d7c1ce4e8f85620e6c1cb8617025a292c2ef4b1189aa3a3a54bce9516222a5a688c3711a213a560e68a969d2703b403a466983d203f43344ad585fe0afa550c3c10c792a365508a8c959b0a441fb4aa195aa07245664a979542071c54b4b1183962c42748c7f70e6209343a64e8f860617f235dc6990d7500be01784349d1b00e404b4e8b9b6e0ada744c4cd0aae1e12743c4cd0f093a162a081bc89eb36dc27a4e838c6e1712740c2e7187139fe32b86c50a6539ee00f8e7a9cfb1a2c34a4e7b806610d273cc03500660d046574e778d92199a73ac0fd0429309e0088017184d39ce22a84de9ce3100c65a4e6f870234d2736c16f033539ae0aa83569cd337ec01b814506a1399e31c85891ccb133423e4e638c32149a730c577035e1a2c37a4e5f89fa14a2125c24b18bd39761b78d109c77169471d85b29cb7017470b4e59848e0b7a624c1f9011a044462446bf87fa0124324407780c201da270c0ff0622138437386be9caf00ec08d81c701ea06bc71680749cab07d40c847db897a1f6a729c4b10fb5394625b83ff087d393e08d81e5035d341e22f848d1a0d091615d82b7048a1762726c1eb14c1392e0948a4a8cef00ec33b4e4987f61144280842c9c8f169c69f4e4588c61762721c5d708fd390619383889c7f0e040cd4e3d8c2e0da271dcd09048e1ae614b82d88d5334fc1588b9a846b08d435486b886bf01041af482b896220aa57ac5d715e91af610586bc94af03c452b4a5181de2942696c0631a5938e622e803f00e934ae41584570d061bfc00a80051a5528e60428a389ba7013c6094315863a0c54074490b8bf618ea466c90b119a135c6e986009c6f178c30048cd919a321a661c05b0865233668588cd0c6e14f42d04be38c760bfc5f1839b025a06f2117c22f07812336116820d119a330c68543c385f236921e0c3c3078203a271ac22f07e92bbe57789e895c702845714e3381a603542fe4e3181c603942fe416782ce0da2717c101015d38b634586529c57)))) (q (q (ReplayFast.packedGroup 6 0x362c17e84f50b8a09f413a827104f60f4c1808ae30ae10f0e64389808603001c31c8cff0c760f0c1804ec38a5e2b8272cc617066e291c2ed4b9b85622e6c6c74df1932a26244d84dd787922e626ccc61b081b001c2064d499d862652581c1450f651ee62f78e468f67001c6eb45858b0a340a3d6c3cb0bee18ea3c4c0a11c851d7e2f7863887e70e041f7437d852e0b2a111c8d31732248a0a4c00702ae0522036c37d00d308b41f94007800e1eb429e806880d7088c1fb406980da01ac034822d03351d66258843e85f7150423e42eb8a8206ba036c06d000f0de400387b3000e1c743ac40df81520b7a06ec0b900e9033e0f5821480db01b41758133160601ac03480cf05f6066c2978d48819f01b403580690a76066a037c61906a101b606e80cf00da037c118406d80da2c0c00387890eb21eb4313852f00dd037e11287ac80df36642b985810f7101b6035806d0ebe01bc5c68d570b02037a6b2c2b50739356630d83951d15319e1dc8c0b1cb1190629d8640981b0f0473b4ad7870237c2320c15506fa3054320875d15ad1906034864095af05546ac8d650c32144c02e8c8506fa303419a8ad71cb60a6430b86191e6e319c30b86191e7209d613a85c49e732c442924f378bb2177c17f8e8a9e6b0bf44a54f33882a2c1a56bc3331ac91bf624586fc843f14f410f4aa7954e072c0e48ad6954f03dc0e38aa69dd7159c3514ac5811a2b12696cf2b10e92a7631c83dc80233bac0088d2c92ef020c0448a9c8aa7154c2668e0e8bdb1c444bb84b505d217fc2f64715896a1c5230ac1530a2504c630a81308e2312d43884f31895234ba797cd8f099e34fa716c8711c5a3c9a157c5af055e176a721c2b105b536ce2678e429467023c5194cad810a32b2663c4af01fa36cc6634ee584060e447724f2d8912172a795c53110b910e602884389e5313e42934673896a19ca793c03b01ea01ca792c08705c619b2791c11309d9322e51d8c8b1ca10f0e11783f686df20241df836f0785326e19d8c9a9e4308140df436786f20d9a5e6c6290a5e2f3278fce030c793c766f480370b5e2b42017c01d005d31960d38c649e370e8c3c847b9800e1d6447b87b882e3160c0b84a9995321c8278cc60b17cd3c5e2bf86249e2b3c5434b4817902e04ec479425584aa097401b46bb81f60c3c35d82189e2b1a0408f4e0998123bba1ecc0d907b104c6098859a99a70e8c66942f184f6090416b42ed85e20bb45b548cb838e3822461c8c311953b661d38e40929718644a54d978b16365a754c12d0381303e1d88c0e82a7051c0a9803697f707945fd474982221d2272bc1e51cad31f60f38c7c89cb03f42724e9f810e3a7a51dc4b71475382e2448e0a9513044c5444e9b86fe3b62588c63716213a4e1ba8ea89c9f00e4749496d8a763a6a438c1c71c9d07760ee887083ab07544b641c38402070a764c1071d911c5607d871497c70f2c5f14dd380d2374a789c4c51e151a1e34381909d1b040c69745558aaa2b9c52d4ced8ada157c0de41d982060762609c05918252fee0778cec978b127c6af856d0d452f0e36a865b00e52eae1628e8c9503015c201849f086929fe2618a8094fb080c6c54a798aae2fea53bcbed0aba336a3b7c1f70c5a1dba48dca771236116422a845114f129de53f8a7708be116c53e4a779786118453b4a7f94fe2f1251fca3f17553c462008434979b1894304860d0b620d1c20a81330a2522a631186091009140e281860f0b611d1e3a388a8916b1b5417247478e8e22d2582c1a70a8d1d1e5e68746916f13542fe48b384e22c123a3c747116e0f5c45a47478a7a1d1a3a4c4c91af51d1e3a385a11166135c71b86388e8f08ac3a3874919fe342c6bd8c869bc714f42954bcd8b02378a53fca7f1799073e09d81ce9e1f02541674f0d8bde34922d5c5a70b560afa0f0c25b06ae078416f4f0b8b3e31ea76ec05b1db93bee76d840a86930c9c1a4438596d60e145b84e77878618f272cc3b907862eca701c3a119a537fe1d0863e96b316245ac4df18452354a6c8c045085a39dc04c4d27884614224e2cd27132610844e24d53863e0fda695c4b11a5534460f3821499ff16142fcc5f90c710f0e1f983f1078618ea642c06f1c052a1625d8a848e17024c162870a86030c0467f4c2f80b633c205ec5330dd21bb43658697087e032405e8214973b12f421f8ed10a652d56642863c965f1b34329843f017a01d257fc4b90aed290e73a8c2f199519de08d8676942712e46c84a05973a3942501c1fd0462034c1e940d7819a035c118426b84d6306a4eec12715fd27466f88b049397048c0de49bf80a62cba4b6c12303f206f2438c1030fcb014c056404f84e2306c6f9816f171a186430b85270a5237fc268820b089603a46fb82f700fa013c14a47e3806a0adc15e82ff094d11961c984648fab0ac416e47a7865e0dcc6a9457f8afe1ea430f88f504e238aa2bfc7a90afe1e9c30f88f5127e25b41d083e5041a18a43d4861f11ea266413887d50f5a14bc29889dd02de0de474d819b1836112c03e8de88f5315fc3d38c868aff187c30e87e3141223ec3f2816f0a7a09c45ef837916aa14a460d836b0afe112c6f4807d009e066c5298294809f016402781988f4f18743d38a090c3a284c30e85e3134204dc2b389d08f4f178c2f785fb0bf228143d38a031332) (q (ReplayFast.packedGroup 6 0x5bc6f1436b81a634020b5c16b078e0daa4cec16b06d5266e6718c1693332d2416d40e581aa0394118492187a224824c9c5e30c75091612285dc878b034406a858e86cb0f141e380e882b30d941b483c51a19052e0ac814a93231fbc289415f82be0b3a4a6c20b01d1013e1bc804e8677202426a893e8297052c01b41678676059a1b9c3b306ea253212cc32f151e0dcc12c834e931f0dec70d8331180a262e12b825f10a7214c0a2884c89f713ec426498788f6363a4c2c3810e89260e2d38ad08447237446d8983135224b405489bd10463194111498391ba1ed62b489a88423237410889a88f331cfc4ca421191ba02a44de8963125a236c3d887b50ad2208c1d8862118ca1e641f18ebb0c66083c10882e9098231424bfc57d1e5123761eb80a90e3a23724bec5e50af525862f885f301d1257e575836c92bb0ee473749598aca26a24abcd970a49255656b88d283a313dc5e640a983a226a44ab895503a202a427b8bcd0c4a18242d884151aaa0554446495783a2268a4aac53b015124ae189831b01d124a60698bf2924f162c07449239246249c2458489156d249e5d2848f1575248e55e8bb1091a2e9a490c5870c7917e62c585f8922f38647528c1c92170f3c48548d1840e14b20e8c565015302a40e8838111a11e9618f87a4800f001c51948d9800e2b12469c007181904c6003813091a3001c6334615800e1852445c0071e3921860038c1284ab001c12a4153800e054a3a4c0070e91217e0038a7c90b7001c73b4859800e368a429c00713b9166e003859a909b001c6e1404f800e013a424c007189520760038a968feb001c72d47ed800e35ea3dbc00718311e9e0038df68f4b001c64a47a3800e2a823cfc007186d0c5600383148783001c1e0422f800e08ba3cec00718911e6e0038e688f17001c712421b800e086a3adc0071c2d0ed600383b48eaf001c6fd4735800e37a2377c0071b6919260038bf88bcf001c3f644f5800e322220ec0071b490e260038d8a86df001c6cf4355800e294a1a4c0071a610c060038cfa85fb001c64c4259800e0962074c00701d100de0038036844715744cf41d1815207444ca83830e3a234c1e4822283c316b466041d183a2268c05481e113510a76198837f1acd078631484f50e3a311446b83c90f4d07462b38007190e178c0548d0b079a0f2c2c0853d0aba07444ae89610f1625544ac8cf312be17d43ab80e883a314f414e8c8703c226c42f781d083c3157464385e31a160e8405485811632078417e8987133a1d7c67989b485fb001c64385e30b022c64685871d0c022e8c468875b109a135c39a857b0b42168c466822b1e5e35ea0f0c9af104223641f283e31b3a0834182885f15ba1684447837f03c10a762b489a90ade15a44d180a90c52348c180814d160e0d52149c40d1a7d07466f88ab5136d02a60e880a913521c74314852f16b2235a0e8c55d015106a62c4880881bf0afc56a82fd0c7502a605480df131e26540d4888b19023a4c401885a835326543d2836f1901037e05481a901be0744149899f053a22441c48863049a15bc6a483488713267c749838911b50a7627887b706de236c2b78823034e0a7458243898ade208c0d38c11053b15cc78f4293835202a4149841d077e24fc2f18603060a31aa149c567134d07462b3892481bf07440d440a9835202a42b3898c815306a40548567133102a60d4829d052607441c489b9136e2b2c12389630152037c46d442b8a020d1a054c32d07462f546698db9052e069c431882301520b721c4c1a908560e222bdceab0c0510ae21586250c5204e4576442b83520a740e8841d09ea10ac2bd8629190e31122bdc32f190e269456583731a3910ae27a85e31746180c182842b0e8e38ec42444f5885213766a286248857178c30183050c5210ac5658d09048e0a5c16c85671a5910ae46a8860883b1c7420e442995d21404314441d8ace0f0e46b862885270a74493892b125a24a448b83c30bc60a4a1e1cacb048e34245d18603052e2d14429429d853a17bc57143898ace256c3144301988a2ba431285011a89037e06f8c871351037e2f18ba30c06218c18280df05be208c04988d5034e3504448429d89e20a7214fc2971d6d0a7678685ef08c615142b986388527340c31441d18ace268a0d4c301052625fc4908987130a25f44c181a90bc60f0a0d4c1a918220e243cd8acb048e351c68486010c06216414b829d198e0c1416b809303a220742b4898083530e242368ab5085610743ce879b035206ac14f85e3190e348a14fcd090c02180c14f829d01fe30f21c4c4f1156a10ac20e879d0f3618ac6148c69185615142f3829f035206ac32486ef0af50dbe003836e85270c0427a898b12461e8c4c889930f3e263c235838912ae31a4614829b0bc6216c31c85730a92069c40f80070f4a18e431d8c870b1a162c27383150782089c05083f7052604521c4c46b156a31a4614841b08520a7c14e85e30bce13743fa8bdb0a92184c2b98dff07111fd60d481ab1879137626e830d0c0d13d61808f3b09ea109455a87f5136d13d64d6899b09e213d45ed4f3b92522d0c4934ae3990e26623fac7f50e690c061808ae31e193ce60d380951525340e6438e1495c7383c2a98d0289eb069c410856913450c0600385a70bde1784786875f0c76176c5f684cd0416) (ReplayFast.packedGroup 6 0x5da239c83d14162524632890684df23a4486417784de16fc0bb837b089611cc1ab8351066a1bba2dfc08f0116356c16d808088e705dc137837b07e30f7402c834d04ae16ec27d43dd8b7e0a52137c177156e19041bd88e707ba09bc1ab835118b20cd454384ab08121bba137c641156e05dc473826f07bb00740458091197212aa137c177089a3c8c1bd831706322e846f2898f0c8205dc1bd86190c2e2a1c74584ab0b7a15846c441778eba19041bd826f04ae097c1ee83510c2e1d5c2fc898f04b61f8c123828504ea05dc2ef88d307e105de4c7856108ee11cc0bb895514362b2c429ca6712190f761a6885284df263c111837b06ae0d3c30c8617066a0ccc5598151154215844358beb04de0c6417a88b71466231a137c29507de09bc10583dc916f0c5c13d88b7152d2ade2b58641865e1902550caa10a59190655b837b0c821d74142827b0b7a0d5c1a78abb82a21f4a320c641131e139c1bd843114c92ade3ae864109ce0dec4c78ab706ae0d4412f843104461d5c22588c6956f1d7455b8059069a095c4294ab786f60d3c14a86190b7e0fdc559c1891bb92a860bc8524952f166c2e24a87956e32124e8c5bb0a29114e54389d108a611745de4a87977229bc22b8bb694fb169c27dcae509f600da536c033086d29ae72e8bfd07b929a626284ec93a329c42278a7282972adc04884030295165e2cb89d094cf28ac421894f18ca283a4bfc97f14b12996463822294a7246c054414b8eae052a037c06f0a25293e04884770f6528fe77c807701da2af2519c75b0bbd27d65e98a2093a32eb45368a6a92ff2dd422b8b7885ff0bfc15b49138bb61774048840c9213016c21b48ff81de30e247ecb5715560b1c5b548f393ee107c4ec48e99086253c3c88a0e91cf131479148e190da2b2443b48d38606234a07bc03b007203da466c0f50431231e51f88c7166229a22cbc59714d21154533459788b2165a0a5c14b06a121a649b829b10d1232e14d886c918f2c4c2278a649127108c281487f8a7a05bc4bf484f8152224a409ced9119631b21e1c81307861c7446689f490271c741e188fe8f53231c40988bf11d223cc0d38e1e878721fc1e1871d1212189430488e7190e157448985e30f52238464385e311fa30a46a3846b109d239e1eb88e711e524262b383c291cf0f5c4e88909084a239a470c5cb08d6238247ecc870bc615ea43fc565078705dc38e83c30e3a18a429788fd082a35540998ae910fd23f655a88fc943316c43078506855b34dc6148c6905de32c20a7c14f16b60ab40a94321819a036419042ad867a0ab44fcc39d1dce272a4e8c3d7156a2422493c58d124d265e0548996936b03f45e8490f81da243a4d9c33114a5263e6ad898e8e2303fc388497781da2eaa353c0c10d4d1d4e07e87528e5303f4394458381ea34aa10fc583043d25ae05489b292b702144bb45d5871e3cd211ac3930ba9019603282348d6f03c435b467385d219ca49ec0e317c5243e0228d0691f707c4730470b860a1c2a475c1eb15fd1f261ba89d08d4f02fc35347b781f6323a3cfc1eb150d1d4e2588e728e5307ac10b46bf81121afa14ec29d10e90dc660587b686b7302c3cf425386b6094a14ecf2b10cd05de1b8825b11aa0dfc73581770ace1f220bbc37106fe359c14c829d02ee23ac3a9831910b60fdc79a81dd0e5123ae1b8817706fe359c14e825b1cd623543b987c991ba21bc47547738a7a342c2c08c97040e398a0bbc37106fe096c7358d670c2e10c446a829d11ba186414c8151026623ec29e890f0f6605dc73185730ee614c43e447738c46352c30f8772921f112c49e8e2291f72374437890f11f524f6579857d198924e60518ab292033b9c5c347d38c2e1f4c3ab48ef85be0b7418982be90df1c7446b437186fe293c1b8875d120229f4437486b8b1625521b8c371131623bc48089131542188c435853111b924061b8871d120123be1b8837f0a7605546aa856506ae105412385b7143121ae43588ee91f7188c305861f0a0a23ba1b8c32f06e11f4e22585c486e323741b88939127a352c5cf87d30c4e108c57088fa927b14c41eb87d290df14f44c5875d12b51f4e2b2853d131624f44fc886f0fa623cc14d8bd512d6256e519898500da1ecc6b5844b136923ee2ae88fa927323741b8837f13162a5c487c9391a96188c30f890f11e62b2448449399356385446b8aef0c3a24e21b8c95b065f0cbc1b8827118352ade12f805b06ad256e1bf898b12b61d742fcc5f912a9262e6ad898a92b7256c550ccff0b022d540688f09043d256e55080a912b623ae311861f11fa23fc56488ea92b7256c577853110ce279c55a845b17ad2a861bf8565152f14ec27b815506ae144c12384150b6e371a4fec30b18ed0dbe1e683cb06dd27d648786248f670dfc3ab87b2878318ec2c583c092730ec46b047b38f3600c43d9486b93ea27f4435871312712a3e16a8d6e94fb0dec117ccff045d294e1bf8b031c3528ce12f8db093bb0c644c245fd899217f20abc5431c5905260ab825f04ae05220abc34f06ae055c3ab414982921d5c1a849b58416081c29545ed81fe17b23b7c4c10edd26be2988c829333266416c49ad82060b6a489c1391225234e71883dc845f216c469822f1aa5262e1bf833117fa262c70d49a788961d5a4d2ce2706d9267e18a8e34878f))) (q (q (ReplayFast.packedGroup 6 0xf0c01585ef15620c8413d8aba86430af412d88d507862ac401588dd04fa0d3c14c85ef1e1a169c16f8ecf1502014c3ab84090b8a09fc463427d86420af446a83c3005617bc1578ab104b60a3c13e82df014e1f4c2df4321857a23541e1802b1e1a169c2f7827d0b8a112c7334313807a28ba15ec32f00560af416c83c2857b0af417fc86f0c510bc651b8eb6857b0f0c15e837f0297055429d835704ae052a16cc5ef190d0af61988d5b03c226ca128c8c104a109e604a82ca84df15942184211814e00da015c37f005501be5648a1e805701bc2b4802b066235a4037414981ce2c22015c06f04de0524047801d0056084448983c30fe509d64fb88cb127509be225821100de16a413a8966842316f4108856f00dd09464a3897307462412108c06f12ce08442b68430842301b427382110516231a059c9a31d7a286a037c98b0166159c037421f93f617944ff406f80de0a64099825b1cd601b41ea843104220af410f83c3058e359c199829904b609bc1a182d916c20b041898ed3057e2b045c98043046e094434e864b1882194c5da8ce5170209e4537421f80da01bc12d8e6b053202cc6b3826f15621ecc0998211057a10c41ea821f05b30b7c35189bf07ba114a10fc617043e34942048ecc843f0c6c2f8896109d6087a139ced505b102ce0378d6704e609bc55887b30666096c05982f1095223ba178c3330c2e186412d82ff1562185c30c825b08961f4c20984a105e10bfe56a82d905ba0c4c2508cf90892104a059c06d00de096c735829904de09cc6b38ab10f66158449c86170c32293c25380b3197212a416f8305082a178c0998211057a0c8c30c896106420bfc301875c864314bc5f242ff8a120dea15ec8c3057a0d44693427380de096c735806d07aa09cc1e188c90862145410842c7858e0c844f8427384de01bc55887b304b639ac6b386170ae211ec2ec8619086202ce2de841280df02cc2b3806e816701b413988c305fe0f0c05942ff80da0844137827300de159417f82570aba01b446185b307e2169c29887f7120e289c27d861909550fc61f88b9f144d0fc66a5847285ff169c037856504de09cc1ab834f0266186417f83f10b6724dc41789f313be319447643f180da230c1f88531120e12ac51343f18c4636f45054351919214c415e427380de159403682730786232410882c7160e0d5c1a781330646286445b42bd9dc624641d383ab117d09ce037856500da0844139855d05790bfe30c88e0857b091c036826f00de0af42d9861105fe0d4430c86270a6226242db42ff848e16cc30782bd02660bfc29889890a0d0bfe2d986110f5216dc38e82c684e701b4139821100de15942d3826f06ae0d3c09986190646238417f83f10c4e14c44c4850709e2285425588f88c4f01b41f887a90956189a3cdccd313c6069c41846278e3a27fa255c6210c6618c42b985e315e6178446843f1919214c438e87a885ff10c410883d50c4623241638bba857b22a416385b684e714f4037426f84be36ba059c949120e289419688d280df01b4059821100de095c12383d50956232417f8273057a189c2b083f104dd189e21884e717a62ee45ca88f3058e0c8443442ff80da12ac46480b3042201bc1ea82ff0862145627389f517720b1c50d44ab80da02cc108824700de0f541e1862705fe1454218886f177622a418b42ff84be095c52782ff0c2e16b41a88c2f09561e6a17fc5df05fe176228ac06f00da02cc12383c30c4e084421884e70b4e01b41ea88e706a214540c5845291cf02cc5a7852f00de01b41e1825f07aa18641a688e11d5222a4473818f151620da473c25f00da114c28d819301ae234622587b28c4f230c6b988c113550dee31387a88643107c21189d6858f108421189c681670c841a783330c2e0c8c30c835702a204cc03788e700da23241ea821111a209cc15e88b7016615841378ac906f502ce27380b317a62d945e08ac3172a0b1c14e48d180da084446483d511a2238421884e701660dec4fa8b6517822b0c5dc829d0592181c4e248e780da0f0c468821110de188a470cf37012211ec3d948d3929236e443b48b7916e21b2429cbd313510c860378357026605441a786190c2e234c03688c906460f5410883210ac22344429837b11c22b2445b432186ae062c1a7833302a201b421884e708a6112c1ee83210f35234e1e188d100da14bc311821091a3293c79b46239152188c6a58aaf13e522a645488931a962722037c8d102aa0d4430b86191cd6097c03683d51192234c2af853b00de3214294852502da318413a48d381ae2a62468c1551cd6095c1e1853b02970d4430b861900de052c79b48b793ee36e449d486b978229d422b8bbe8fc709fc3e947918bea358a3aec911108a28443c889508e27186410588d08c8311dc2ef45f9899a17721f8cacb06f711cc513427390f628a44a889110e2628b2036c37b00da0a2c0368357030a2b32036c27300da0dec0354273850a09ca18bc9e7083e274a139c37b12ce01b20bbc42108462702036c37b02ee1d14036831707d609ca18bc06d02ee0dec29e8e6c80db05dc1bd8745050a05dc1bd806d0eba0d3c30c835707ee05cc1f8891c80db1d740bb837b062e01b41f5853d045e38fc0b68a6a80db01b40bb44ab811612aa2dfc76714f912ae04880cd01b63c242554177865e) (ReplayFast.packedGroup 6 0x21ac197866e830f061c491450b902a04ec47843f780561d1a1e3c5571cc90ef6263894c8777142c21b432f88c211645de431f8236150c47d42458f920eec1df837313ba0c7c048824501b602440478cf8863f08b41ba83f70f920ef418f832f13ba0eec1b9896104890cbe19787c9077a1e9426584cd078d1f261ba816f045a14f43e4819a8f7b180c42547b39c8e26da3d4c7a9015226ea3d4c3d7137103de07b80748f4f186c11f812d0fe91e6e0338089096e19b2090c121195e21823c5c51d17fd1e2611d802b04c11dee6a886171b1d1dd62f28ba90c6a150c76c4773849a00ac440476f8dde3724286475d891e1d165f882e48e3303c479246ef895e122438346bb8ada15ac697469d8722360225ec67d0d9612f477480268d0f00fc03a8e3901ea2d02337ca7108aa29ca320c01f14d9115e518864108ae2a32325cb75097a2df2320caa7162e2a9c3ba8ace8c4f26b44cc43d1847e0f421e9c5ad130e0f4a311c843027627da301c86d027620321bdc3371aa209541bd831b0f1109562d681b5081a095405287d48be3069c45245bf834e39022d9c3371a790f664298a2087a336dc1394369866e0f2469e426d80b20982135c33904d505c64b085da809f09c429e816f1be62e345ef852702e216041ec804e82cf09c40b78369067238f40b38df317be0f441e785b3127209b422680e88b67097412a833b08963a0a1e8c3d1133911de23b80368b53390c14287d485ff14242b682fe8b4700ac2d143b59bce0ed22d1c5a30b52142431488030ada15a414e45a98a1215a46bf45a38a1201ae18c838100d5145628a878a866b0c6438c833486df0ac43ea80a70146114c045864906b63b9c1b7813108ea1772275c323048e13aa2bfc2b11201145615a835a8a1313e427082fe89f70ee41ea44f98ad60742270c56703a110a61588e470be624021bbc0330379074612b81d113a600ac0e882571132209c574813b0aca270a12bc02b04ae0ddc2b281d107ae28741e18a170a7635345ac86250ae63c64500437784ae07441bb842909c22ba41eb84f90abe25b45f68f0c89f304cc27b87fb0a7605bc4b68d4d0abe052c673840103fe08146fa8c9b00a2222a270c1d11b8d10a61bb81d1114d0dde2b2825784ae0744059862884af0ddc0e8842907ae189430484f916a6095c27089ee89f318240e8883b09c220fa214c8a1135e223a1bbc1d106ee10a44538ae90276279a214c1d1106d0dde0e88377105e26bc410437785b2095e1eb89f316a622c2117c25711dd07460158377085208bc0e8889688531594117c02b045e0ddc26e8429112e2ba409d89c0845f08bc1bb84f907ae13ec2848ae9026604ec4e487bd124218a42978e9719fe242c03f80e88a1320a42148ab489f722543a38ac9111113e61bb83d709ba10a427c8ae902760b644e444f985b22272214c80f08522092275cd3d16d20fa21bbc02b06ed1386305855d0afe11ac5a88be6894f14bc5ac437786ee129a255c5a70f4d0dde26e8ae9082a04cc1bb84ab0c510dde26e83d706ed12ae2978d54894f0f5c26e8421109d0c862a08bec84eb1ee4190422f894e08bc13a44a789ba108446e422f8aca129c1e186250c3e0b6411744a780560f0c31282d91105112627b807c866b1e44224421d843a0cd209bc5a3026d11ce2ff84e088a716b4320444987022552212c02b199d104e179876e87e303f45f743dd871e39621eace8f0c790dfe1588ed7003e008c2af837f0c2e2c346a8437f9b1e3cbc23e437b856234fc773896086ef10942108996862f0ba46ef417782ee0c5a136c26d1aad0d5e2c5892a84db249c1e7826d1be504de09b8c570bc6391212bc05304ad0d4e27b853b0c290d460e189a4869f05bc0c9433b89f600dc30c844b0a590cd627b853b02de339a197c3770e890bd61df893f067624844cf813085e30efc42d42998b122eca13ece07006d08be1eb881715d102066e88081045d09d638e88de84bf0b9c1f086ba84b713f46f6861a84af09cc3f280d3057d05464af8398829b07d4343414b8a7635520a2cbd915d6149a098c5f70bea03a206fc055151d01f66db80de8057262c015406f93d610944ea402b865e00ac03784f9168e16240988151028a2a844d3884c80df0dfc015825b00da01bc6b4814d0ada3a6c3b9807c80df096c036813102aa052c12b827d04be01bc1bd425f86fe359c01581510bde1d9c78687b3149e100c22587e309ce299212bc25b00da052c098825f02aa095c13e425f82a200ac2d385ef05e2178446885c4829704c40a8837f0056096c0368c870ee6159c2f78d671b060d3c3d9413180da096c1bf82990262052c03ec07d06a2095e13a806f80de088a03ec37f053200ac2d385ef05e217842e2844b1d6a095c19983350fa60bd4377807d07b9095e1a98ae50ddd052e12d837f053201b40a584f70a760d442898f3306ad04c614c802b00da321c6858c971dbe081c10183d506a6095c12f813109f50f562de871286f70dec49d43218bde3ae43af863b05560c821e9c2b113f109d649d88f112d209d45ea437b91e21e6c4b442c7858e37c21a8c975144a25244838bcf10ed0d3e3ff87210f021cc43e1877b0fc109f613e89748643161c1e942bd8cde309431d427d941620f44a48f1b120d09ee2ed85dd0b5a11f212dc2bd04fa0a6412d834f11aa)) (q (ReplayFast.packedGroup 6 0x2cf40868b79022603ac21344858a362dea213c0610dc21b7432a879f000601d2187c113021a104c5bc4251821a2de45be84b3022603ac041825115ee018c0fa830e84a304345bc811301d6035406980cd04a22cf40848ef714b22db401c80750cb61b9c209c711097d0d7e52c8039021a2de425981131d8909465be81eb010604345bc84b3022603ac128830f8df6314436e854109be121c245830e84a30834089810d0f56146c2d04113821a2de40898b7b08c2115452c8b750216040408485bd16da2aac59e8b7f0bfe0ba42098b7d04a207ac5ff835f0a42018c57b4413821a2de40898b7b08c229640858b6d08aa2dd42de8b7f05d212d40848b3d02022aac04185ff01d603442918af700c6079c6df80291876122c207cadb023b04745bb4251821a2de40898b7b08b62dcc2308a5900a211545ba8401019a1cd432481090b7a042c2d0842707de2dc431f825086bf04345bc84b3010603ac6df8c51090e122c2a0830f97da2dda089c1130b7a044c0868b7901d603345bf84b5081e2df41878b73080216ec4e8851b15ee018c0fa835f14b2104c5b68105021e2aac59e808300522b6c287805b1bde1f4c2138eef16e20714179866e884f034406980cd0c921cd454e441380c62df45bf810d16f203ac06880d3019a0c142ff84271556015c08186490e6a2cf454e83ef16e218fc3cb8412884f04345bc8b7f0bfe0ba45be81f500c612d40758083084e104c37c8b710bd6171c2ea86b716d50d7e0868b79096a03ac085810102122db45558b3d05d2020c62a835e861f04345bc84b501d6117452c810b02022db455585ff091e3734187440f8a2e044e0868b7901d625fc5ba810b0202042403384b1089e2db45558b3d16e6020c1af865d0cbe04445bf82e90cd61e7c412411182162db4033810d16f212c40848b3d02022aac041835f0cba1edc5b886d700a21c040888b7d02262ddc1ff84710b8e2c42089c10b16da042459e81011556020c3db8b710806103c5b58485022504460848b3d03d60442207c5d70baa103c2dc448580861ab4041810d16f203541718d7509e61e7c2e38b1f16fa155c2424701821a2de4243848b16ee0eee201843486bf0144187848b16ee100c40b430f94ae044e1458b56822301440808aab0106042459e810b16da04345bc84b100ce03ac0888b770806062c0c18adb15ee073408c88170cc2197433186810f6e1a64380802716e2084c1ac8f0716f9044602881011556020c0848b3d02162db40868b790962019c075848b07fe0a2c5ab804314ae0b2432e8c4f0dae1edc171847116e22dac2e385d50b7232bc1dd410d820e04345558a5919ca0c3c5bf810d14b2044459e81071556044c5b680eb0ca2194c32a865f0fc61fec4138b7b06be2b6c41785bd14b2018401c80830eca192c287805b0f6e1c645b88b6b10762d5c52b8c6f090e07140e48c091b562c7a41dc431090e1e24160809a905f29644138b7b00721654417876500b6139c2438a5701362d5c41bc2c1058a1e245b5482f904e145c5bd482788b2203e2de8b748ff707ac0f3882716fa2bdc5bd84590a462dd208ec1c503922c7c091811c8fc70c3c26b87e2897f16f45bf435f8cae1a640e68214861f043452c8107155600e407587fb061e1d9403a830f16ea12fc4078b7d02262db4174810d14b201840838aab0106044459e80eb0ca20d7c37d81e5163d0c3e1878b7b101e20a628b8b7c901f044c5b682e9021a29640838aab0072020c0888b3d01d6203a32cce4f14b10c3e3fd8b7302262db4174810d14b201840838aab0072020c0888b3d01d6117c77e8651061e2df426081eb0df50c3e0758113021a041c5558111167a1fec5b98a590072117c77e830f0cae1a64329865f0caa01845b680d306be2c7c0e481e5121e25dc04c8097042611a45bb8b6b090e0b041f084bf0aa636845b88b75071e2ffa1afc6530cbe19443fd8b7302262db4174810d14b201840838aab0072020c0888b3d01d60d7c3db86fb16e2079c57b81290cb212345bb85571c96070c0e289770fff0e4c5b546598136026416281c51b562daa1afc0eb022604340838aab02222cf43fd8b73061e194c32f80cd097e12ec5ba8b77081206842438a4915b614742dd8def10c10c3e32c864d0ca6197c32a8b6d05d229640308b5706be295c63782c915b612340e281c9061e2ddc58f820f024611a452584c116f91fee0898b6d05d2043452c8061020e2aac01c808302222cf407587fb16ea12fc3ff8b7b08b23bf432886530cb21b2c37d865f0c9a07ac0f281e716fa2c7c57b882916ae31bc1648930905304340888d190252033428f843f07f221823ffc111167a1ffc413c1eb104b079c5be88218a322bda3ffc7fb16ea12fc0898b6d05d2043452c8107155600e404187fe902f10d476e848714922b6a3fdc11316da0ba40868a59020e2aac01c808302222cf407587fb0a2e2df4407c4c103d6098a3fdc11316da0ba40868a59020e2aac01c808302222cf43fd852315ee203c25d8b7709322fa42be84e6901f079c3ffc0eb04c51fee0868a5902222cf40898b6d05d201840838aab010603ac0688b7d098207ac61d8c51038a07242a08145163d1dd61d387748fc718043d447e1958e22e23e4c46b17511e9662f82471d5d173656c85cc87670ecc1ba8d348cdf03d461d432f9192) (ReplayFast.packedGroup 6 0xb9c0f4807b1556044c041878711fd04760f4807b1556020c004811301d6018401c803d1dfa194432b867d0df61a6417683a917f629840b28b1f038a2bdc1ca8d1e80f704345bc8101020a040c52c8b6d167a0f840f480cb00f62dea065c5170a422dd201ecc5d1df900260868b7900120474555821716e600f425a84b1095e2dfc5ba8b770a3a127c0d2403d823a2aac10b8b7300ae0eec5bd80cb14b2040c59e810d16f204145b6811301d600f477e87d70cb617fc3738b7f09be121c20285b8807b085c5b9811d1556040c59e80cb14b200240868b79019a001401d803d15b62d5c1878b750b062bdc28f8120861f04745558103167a032c52c8009022603ac2918af703ce30d210bc0cb14b204745558103021a04145b68113084e1a1c32d86e7061d04761c38b73042e033406a800901a6047459e841d16da032c52c83bb16f6044c0868b791c9e1de4328865b05820b2416286d70dce2d5c5b58c9d1a722dfc2e385d71c162dda1c3c217019a035400480d3023a2cf420e8b6d0196296408983870ef1103e2578b76842f00240868b7909162ddc2478ad316e504760658a5900720024089810d16f23bf432986570cb6197c34c86e717f62c7c10b8b73023a121c2458658823b044c0868b7901d60344524809909be2b6c257811c842f032c52c803902263bf432d86e70ca6197c0868b79001203442478a550dde292420741178a462bda065c0cb16ea1e2c00440cb82022aac0418109167a042c5b683bb16f600240868b7901d603342dd8b7300a21d14243848b16ee100c2a98e711d0e0f1c2a08b1f0392079406581af022e3662065c4b100ce1a4434786890dce032c34984e50612085a3a2c10d16f212c40848b3d07762dec00481130ea61b8436f86cf0db2197c66885e982022aac0848b3d14922b6c07580d1013217a40e281c90a82174e4e58b1e8b77042459e8101155604345bc848f0ea611a637086cf1ca50eee1dd8b750b762aac23485d316e51c6636782e48ba704345bc84b1091e044c0758744822304445bf446988d2014465787ef19e111a62dd8aab07762dd452c8469021a2de4258811301d633ac727431396da2d5c1898c7914ad11a62dd8a591556044c35b8487001216ec555810d16f2122c5bb848f16e6100c1e38b1f1ce2154c06680d501a60eec5ba8719167a10745b684b100ce146430d8af70ba607b42348b7e8e332964086852116f11c0658f86599d122dda2f4c0eb01a2292404c8a3b081d16ee0868b7900120eec5ba810114b2040c59e85218a32160c57b4427820229645ba811301d600fc03a8651021a2de4209c6cb05c90eee28b8008870f0b0416482c516ae2dac02e878880132df42098b7500122aac1c38b3d0212006c1af8b768037042452c8039003604345bc84b302262a440878b6d021229640868b790966044c06a8487091e143c5b98b6b080611fc2e383bb0d6e1ac21ddc2c505c6019c1518d7504662d5c3fa86b70e3207c40fa8b1f02522bda1c3c08300ce04345bc84b3022603ac0f583870f3e19b436e83f109be2964243848b091e2ddc5b9805107750e1e00d810d16f212cc089842714b2042c5b682e705c62dc45b583870dc21b7c367865f0a4239445bb4521821a2de407580d30bae143c52b8b57047634e461382c1072616ec04e450f890e123c6d9840316e50e1e089810d16f203ac26f848709160e1c5bb442783d604345bc84b3022603ac06a83f10dc21bdc26f84870916123c5bb8b731dfe1e121f8c1130d6d006e0868b790966044c0758b7f00362ddc245842709bd006e5bf801b16da042c0878b3d00ce044c0868b7907e2143c3828427884e1b82287c01b16da043c59e81eb021a2de4259811301d603542f4875d16e6109c37086f709be15e424385410f09109e08986cf08850fc652c8b3d010604345bc81130f3e1944727401b8106019c0868b7902260ba42ff871107e21b8459e865502121962004c41316ea2df40048b77020229640868b7916fa044c213801b16e5109e259803f1bb5006e5bb83ff02062cf40f5810516da019c0868b790966044c075842716d6006c792442780ae2ddc080810d16f2109c18982d30f110c4e52c831316ad109e1ff810d16f212cc0898a0c8013040c59e81eb020a2db4033810d16f212cc08980eb0012194432d86550d961b9c792850f09be1c445b583f9090e36cc5bf400982062cf40f5810516da019c0868b790966044c075842709be1c442438b7f070e2dac79280090d9e143a1c3c3871b6500260818b3d0202296408980091df9143e089810d16f212cc21f442782062cf4033810d16f212cc08986e10dba1b3c21387c50f3d109e0828b6d01aa0ba41718b7f16d6175c213838708fd109e0808a59021a14845bc4413821a2de45be8413084e2ddc204850f155604040828a5916da0ba4171830f16fe2dac3708db30caa148624f85208a1f2df4209842716ee10242878a5902162db417482e316fe2dac6d985d70ac2301a35bc6551c9d143e2138b77018e04345bc84b3022603ac28786510cb61bcc3738f028b77072458f450f8226393a213c10d16f212cc089850f0dc219542138b6d020a042c32c8aaa8a4338e45b9450f822604345bc80eb09be122c555810516da109e17484be882704345bc8b7d022609445558101020a040c5b6841314b2))))) (q (q (q (ReplayFast.packedGroup 6 0x2de429d8b7b019a13fc5b98e7f1c7100f603d8b790a762dec0658b75007a2bdc0668185167a1ebc0f380fd00c60a442de8b6d16fe1c4425a82e90c9d033622d851116e500f60ba8a590a762dec03d8b7908c213fc29981730d8a00f459e40cb81960332075c1731679033627b853b087a14a2065c53b16f601ec5bc845509fe14cc0ba86c51056296204ec45d0316296203dc0010ad614445b9807b16ee0ff466d8df90a762df45ba84ff16f6026e2288b9c80f715ac00084c309d101667688534808b2964021c45907fe12dc5068e4e8037077c59e400988261b0a002c48f1b2100060008aab02022964030810516da00145be8045167a07ac0868b79003612cc004811301d6034402c8b6b00860b04621825f0ca2195c32d8b710d321b9c34e82190e0a2c7c1848cac80b301840f584b31e4a1954621404380022aac0808a5900c204145b6800516fa011459e81eb021a2de425980090c2e186407580d304860adc6ac838f163e2dc404283e11d0100060028b7d008a2cf40868b790966044c075808300b2137c36f86dd0dc6197c34c807b0e520264000804300721e7c5ab8a5905062db4183809c80f701ec56d8045167a006c06881c50392174a02cc10d16f2123c02c8b7280f704345bc800516fa011459e84b3022603ac02081cd023a2dcc02c8d7d0131016600d810d16f20354243848b0f0a2dda022c00516fa002406a80d101a60d240878aab16da016456d807b0d1a026c16082c5008a2dac58f81f104860adc0e5811b0359026e03d866101a2034c06a83491556042452c8039003604345bc80eb19521bf404d8b7316ee121c3c2407b81a2034c06a8349155604241f88a5880b3006c0028b7d03aa2c7c0f8800900b208f406880d301aa0d2455580830212296401c810f16da04345bc800516fa12cc0898e4f147e194c17382e905c6197c5b88b7f16d617541c782b70bae0b0437e8b7680b3034406980d506922aac041810914b200e40878b6d021a2de40028b7d0966044c0758b571c9e28fc164865305d20b8c32f8b7f16d61bf404d850f16ed006e2a0801b00f62c7c0658aab0392072c59e8adb0212043c0668059052903360048541003601ec58f80cb1556072c56d81250abe0592065c005001218642a0807b0ac2157c2ad8b1f003607140668103167a071c56d812500a63a9c778834d06621d5c199847b045d01ee00d81c5021a2de40028b7d09660024068812d1dca06ec5b8839503ee2dac03d8aab020204140818a5916da2cf474f83e10d32233203dc009003607147728b71025a03440dd839516d600145be81f7021a2de425980eb00f62db40858a5900c20fc45e4407b8012006c0e2812d01a206ec1ca8b6b010e3b945b882ed000a2df40fb80eb00f629640848b3d0222329203dc10d16f200145be84b3022600e477c401b80f62cf408480cb155600145be812b018e09441af8b7500362dda095c10d16f2044c0028b7d0966032c555807b167a042452c85770d6e1bda03dc10d16f200145be84b301d601ea08ec48f1afa2952088c00516fa07ac0868b79010612cc08980eb0d261a6c37986e70af2137c315862d09162dfc7198b770bae0bb412886fb00ce2dd2065c10d16f200145be84b301d6040c59e807b83d615dc360869b042901de5bb80890f6d011600486170c32034c16082c500f50016004810d16f201dc5b9804514b238e432886570cb61b2c33e86d70d321b9c1728b750a2e148c5bd8af7000a047c5b88b1f1d8e07cc0968adb01962cf40ea85410aae14345bb40cb94c21bbc0e28a4b16ed011603b8b730012044c0868b7901d603440858101021201145b68aab167a2dd4041848f0a2e148c5bd8af700c6079c014867315b62dfc02680cb0cc2198c34086ed0d32047c2998d11163e13fc0e28d1b1571032e0868b7914aa32a40e281c905820b1458f8b6b046a1a12022c07716e604045558045021a2de424782e50d9a1b6432f85e880ef04345bc8077096a12c44078b7e80f735645b54077801204345bc807700f62dec28b851916ea2bdc0888a59019620ac59e8683023e2c7c1108ee482232dd408980eb021604245b68b3d03ce0044174811080f701dc03d852f00121864089810d16f20334085805116da047429484010c921cd460f862b0c6e17b45bf411d82122cf40808aab02162db402880090c32044c0868b79019a04ac2918b7502ea2b6c0e6804113c22ddc201875b1ba6090c38582d710ba15a4405407b8a5e01dc0048113021a2de40688a5900f62cf408e8af706c604ac2918d1916ea016c41586990d8a14cc27f81a503ca2c7c1c8876b0d39069673a8165838a0486015815a823b14bc03d8b3d02260014341803d8cae310a002c52f00f62cf40f38009022603ac63e86ff023e0d640028b1f14be0f7c01e407b8012044c06a80d101a60d245558e4f0ca21b2c33e807b15ee047c58f8ee507221a741138589160101ee0048617022604345bc80d506c6148c5ba822b045208843ac8e5114060f6c52383f916ee0e3c3878da680ef002430b8619022604345bc80d501a603345b8807b1556047459e8109083a29645b682e700ee07bc0f98b1f15ee148c5ba8e4f0ca21b2c3ac8e5107f22ddc1e387a7090e0c4a03bca590072020c08980eb00ed04765b8820d023a296408583ef023a29640858b6d07c2) (q (ReplayFast.packedGroup 6 0x296411a8b77197e364a11ac039000908be0028b79007a2b6c0c78b3d03062bdc11780f3008208f2002cb7916e6293452c8005089e116c5ba823516f500165bc8b73149a296401e8adb000a2dec128823516e9094652a87190cc1001652a86610cf203cc2808ccb002a0012121c523032d08f624582391a52026211ac0f3007a2b6c02085170a362df457b8227023219fc32f8c2d14aa02640a08b73090e13fc0288cd6845f00e45bb422b8cc21a04113c03d15b6146c04e42218002076c53f897e842f29645ab8de116d907de00082168073076c01c8b790932059201cc03914b214ec008403983ee00e41108b3c807300f456d81cd007108862018b7503ee03cc01e8adb008201d432d86e709621944365843f002a08840bf8af6844320ac34184b1012200f456d80010b06047c7638027167a2c7c5b88b7d10b20f1c18082f7090e2dfc6498b6c842f127c697856d1abd00466af8aab01e607dc2018b75096200f456d80510866121c10b8b7b002205ec59e8a4918e61d4a008cb75012200f40008af70a5633bc0cb84cd10b20b840088a3903e62c7c5b88a790bce1fb42ed4217807a2b6c0c78183167a2bdc52481e7019619720fbc40309ae2dd401e8adb08aa25fc5bd8051178a063c29d843315562cf40c1848714922bdc33081ef8d0208e20edc49d03b50776041803d15b6000408c81f50c8e0644170867f11b2197c5248b3c83b72fb40eac55f0861044601e8adb0396046c32886530d12197c0d7803d15b6072c00081f103de2df45b884cd0bce0d5408841bb8ade2baa0d2c1e7007a2b6c077802882f300f456d849b02f22aac330865f010603bc34081bb163e069428d81ac8377047c0c18af6834b00f456d81a50a3206b611c8af6834b2dd4033803d15b600045be864b03d619ac0c882e115ee0804424419b9556062e2b486a28313165410a81eb16f9061601e8f2715b5059626180011b81047601e8adb038e046c5bd81651996047452c4179807a2b6c243849b14922aaa0b9c0011092130c01e8adb0d1a32ac0b98b6d09ea0bdc1c2417383ca03ec10a416b85f20c0c5b6812716e1059601e8adb03ca39d45bc815d01ea393433b8b7d16e6148c5f48b750a82116472b41618a822fa20aec20d007a14bc0cb415b99c219d2093c0fb1921048608c8bcb004d04765b9811388062fa424c855f087104163ed8cbd199503ae000808f06022df401e8adb0e92132459e885f01f607ac58f81c70a86085473e8870813b395457b4077807a2b6c0008d0f07c2097c555821905822a0c03b869280e3121c245843300ae2aaa026c03d15b608240ff820515ee2cf458f81c71a21011671c8c7f0ddd00f601e804515ee056c5b9811d16f605d452c845f01d500f60228af702b62dcc08e8b7b0cae1b140ba8a5908be14dc08284e1007901160268127024a01145ff8b74809b056c5b9811d16f6041401e807108be0132038c15d020a00f404e8071009b013452c4071823a01c204ec09d163e047c341865701d6061452c40eb820a00f40008e4f1556159c3f2409d82b62dcc04e8b7d01d6061452c812116f212cc08941218b3a00f2075c11d02ba041401e819b009b01342b28120813b057408e8105007a081452589cb16ee15942a0809d03360134090409d82b62dcc01e8599030a2de43b78a58807f00fc77e4045808a159c01e4045823a2dec08280010fca2aac04e8b7701d62bdc0ba804481d702745bb84b7000204143f28aab02b62dcc246811d16f611446648c8b0da2150434186c5023e14dc58f85090246272c0b581c0813b000408287e5155602745bc843d007a03ac57b81610c96166459e81651d662c7a0b2cf1517f503ae08e8b7b02b62dcc228810502ea296472786510d961f6c5be8e4b01d50586082811d16f6056c5b9845119921b4436281d10a6d027608e8b7b02b62dcc228810509620274079846909bd056e01e85670a2204140158e088257010c5bd411d8a7a00f2089c105013a38e463f8706819f121c24f840f09bd00e60768e4f0072195c5be8699019d04465b5897716d904365bc8a5908c212144bf40eb963e117c72786570d322fec075410b97da1492082c5690079040672780ed1a09033617080e881971b2c33e843f002a058201cc0fd0072393c32986570cbe1a6404c8d9317f6121c380407180e2066a04ec001090e123c3f28aaa80f70004243848d19c60dac4248b7680b70d34386403d80b62dcc01e818b14b200fc0c48b3d01ea05e457b8133013a01d4328867d18fa00ac03d409d807a016c5b98001013a1d945348b7880f70d6446e877d112100f6099803d16f600ac62283470efa0c8c60d88d680b700f402d818b086201ec5ba8a5901962de42528aab09322ddc25b83ff088a296407680391785032e02d807b16ea032c59e858302f22bda065c18900b701ec5ba8b7b00b6296422c80cb090e03345bc84b101f22fc403d8b75007a10fc1fc8908819b129424c8aab00862dda065c07b16ea116401e80011986100c5bb80431ca22aac36881dd1a5e076c34c8b3d038a2c7c72681e516fa39d46fc8b7880b72dec065807b16ea016c01e8001030a05d459e802b15ee14ac0f3815b038a03346618df908062de45bb84551cea30c472840cd80b600f4065802b0ade056a065c03d0c8101ee02d8cb9007b144401e8a5900f6) (ReplayFast.packedGroup 6 0x2aac5bd80010582005c011804b00aa11f465a8a5916ae15042e3806108be395c59e885905c20aac5b5823705461ac432a86451c720fec5bc81d516e9005e0068b7300822aac00080ad038a006c01e8adb16f6002c58f811b199619e40f28a4316f20444104815c801b01040fb8aaa80130024724400b80822aac5bd80910002026c5bc800b16fa13342ab820501d21efc1708b7308b600340e28a4b037e007c019812d015a02ac53c8d3d090e0b0418082f716fe2db425a8472801b026c5bc8b7b00822aac0058b7d099a155c3df8b7308b600f456d8501008e0814000809101d2003457b8119199619d433d86ad0d961b247298b7517da29ec243842d002e02dc79081d7136a2cf205bc5c705c20e0c15982a716d500360058b7d00822aac01e8e4b03ae34640208aab00162df472581d7167a155c0e18129099a1efc5b9820500020244074809b16f22dec025800d090e02dc53c82b30a2a0c0448940b788b600f456d8501008e0fe4204842d16ea1b1c3708752801b01045558b7b01362de40058b7d1c96075c59e8557099a1efc5b9845b007a2b6c2808e6503420fe405e8b748017026c5bc804115562dec231803d15b6047405b812103ae2cf40f580f301fa085434b86930d02395457b82010252002c5b9849f03b6031c048800101d2044c23f400b81fa07ac10a86970cf21a4c0488463007a2b6c000845b1996002c00680c7019a1e7a090c0b700822aac231809b16f204745bd803d15b61a8c24f8b730ad6140422d881e816f0104555846301362de408e804b16f612cc048803d15b600040e286a3090e127c5b980470a02116c05b84df0dc21b3c34086c70dda1f6c72a842d0a722dd457b83f90a12132c68f873502b102de04d8b7916f6010455581c508c60474351849f16e6116c01e8adb008e121c62984b3033e02dc05a80fd01fe2cf45b6817b05a2316457b8b6b16ae08dc0a684ef0a95047652c80f90029026e2a8809a8227171c170804b1c5e00dc16082ab04660abc5b582a3076e05aa079c03d15b60fe4201840916e62dd428084510179026e0008041155603cc5be849b09862dec01e8adb0f7e2fb423e8b7316ea0fe4280809a81e7126c0488557040a0f1c74e8033004616b460e80af1a7e164c0988c6080832dec01e8adb000201040798b3d01de073411a800516fa044c58f8557040a2fa44248b730a0204745e88af6823b155c72581bb0ad20daa089c0f3167a08d45be803d15b607340028b7b023607940ae8209022219e4665811d16e61a545f4868b05d5044634b817281e72dec048803d15b603cc52c80ed02262dd422c8e4f02422c7c0e58677022200140b08b72824303cc52c8b7b02262dd422c8e4f0ca21b2c231822f16fa155c0908be908822dca090c46301e608bc5be8557022607fc00281c517b2392c294411388c603cc1178b7d007a148c0cc40f396f600f456d8001022604845b9850101e6085c0bd8af702e22c7c0ad8a5a82e3301c2d3809103f21e7412f8171056638a2079c11302422dcc265803d15b600045bc8005091e07140e58b1f03f205ec46c8af701e62df40d08a7b0aae159c2c787ad1e4103ce07984b303b9097e0488031003e04bc096852714fa29ea090c05104bd044e5bd8b75052a2dcc0898b7908aa048214acb7516f605ec57b803d15b6114414a8121056f2fd45be42959caa30043ed412196ea2dec01e8adb16f200140e281cb163e05ec57b829502422df214aca3d0a51048625881f5097a048437483d70a6d09460948e98846b118c117803d15b601045bd800101de07ac0e68cf5000a085424381130d2e2dcc36787db14ee2dd210bc03d15b62dec0008a7709322dcc28084870996085c5be84ed0b3a3b2c59e422f94b203b400a422182f62cf210bc541007a2b6c291855715ee2c7c0f6855483ab000424d8a76828303d407d810d94b201ce1488b6c802b2dec5bb803d15b6296401d801516f2118403a86510cae1b1406380731b0a2dca063c6cb16ee132c2678b7508862dfa039cb7b002a2de452c8461096600f456d803b00ea196c37384df090e07543c2401596f600f456d8a59007601cc32b86c5002a361c5b94015800229fa008c03d15b600ec26184c516ee366c5ba400582822db40638a59000a005402e803d15b6004408c8af7021a20dc3814141850a0052063c28b002b00545ab803d15b6004408d8b1f011a046457b8b7901e60104000829116da05ec1648c6f167a19945318d0f0c9a031c0f58b7106222df41808250802b005426c8a58802b085c52c803d15b6004408c8af702362c7c1008015000a2de407980410126000447e84f500e6194432986cb0cbe364c5bb822109961d645ba4011807a2b6c0208b79000a08bc5bd823503b6004452c8e4f0ca630b40a084ff0202121c2184011800a08d4028801104bf08f42b58cb8847b100c3528bec80232de4002822f16f608d40ed803d15b6010400881410cf61bc42994011846a00142018011090e014427f843280232de4002823501e600f456d80410132198433c814109fe00420edc45503b62dd211ac22f16f62de4079803d15b601045bb848b0132199c373823514b208f422a8b7517ee0a442de8b6d04a317fc5bf423d807a2b6c0208b7916ee122c07980990cce1b9c780423588c20402117cb7901e600f456d8041045e))) (q (ReplayFast.packedGroup 6 0x2ddc25c81eb01120004033828b05222d5c5b680fb00ee30ec5b882e918c62dfa009c1830359002e01e8adb038a07347648aaa800f2df4005800916ee001c25b803916e9003601e8724800f00345bf800b16f6004c4138a590052005c5b881e916fa08340048b77011200f400081970412148c0038b7516d60bb403386710c9a0a2c1488b570e6e2db2009c00d16fe005c5b881e916fa00245bb8089007a2b6c000803f14b200ec07a8efd0026195c1768699009a001a01fc01716e200a4020803f05ce01ca020cb7d00ce2dd40318116807f2df40068b7f09aa005c5b881e900122ddc044803d15b6000433586710df6197c3268693007e2aac045804b008207140e380ab163e0b0410280e905f2328c5b6404183d200245bb80890df61a4c0938072807f07a401e8adb039a0054528812704260b045b683df1511004e0308054801b0034555803d15b60734077801716e20bcc0f4800b16fa08340048b770112065c2918b7500ce30ea006c01316e6002c5be820d000200fc006804080ab308477e403f80262dcc00b8b7105e6002c5be820d007a00041218b7500ce00fc020cb79098e12942c984e8807f07a40048b770112000407e866918761b9c0e280cf1a5d004e0098067007d004e0058b7b0026114401fcb7500162df401cc20d007a148c760401380122ddc044800b16f6005c5b881e905e6006c52c8013005303ec039401380122ddc04481e905e6006c52c83fd007a2b6c28080470cda19ac69986790d8e311c349842d090e1234555804b0d4638bc0e282c1024e332c5b680131b5a38445b5401b80c2117c07a8c21007d005e005820d007a067401e8adb00162dec00d8b730a022df40048b770002005c5bf86bd06022aac046848d0b22046c58f4017807a2b6c00d8b73008e2df41058001002e131c1c48b6b041a00245bb82ef00520bf4046808b163e078c3968aab0e121234279402980122ddc5b585c916e600f456d800116da0a2c5ab82371aea297435a8aab0db62a14243818b09d1006e5be8017003629641058001098e0e245b5800905160a445ab8b6d00522dfc181863719ee17f2014c23700122ddc01e8adb0002172452e8ca71555006e5be820b0002005c263838916d6002c5bd800916ee022401e8adb01ea006c22c882716ea2dfc29182ef1c0a2bda00dc0f5007a2b6c01d8b7d0416000400b84c707122dac77e86530cbe006c55581cd012e25dc47e828516d9006e3298c2d0ca21ab401e8adb0076082c00084c707122dac0048b77011632ec7648301077a0bf416081c516fe1d841708b6d1c220a946ba8013027d005e0058b7b16fa00245bb803d15b600045bc801501fa2aac045830116fe005c52c803b008a118477e87d716e6194432d85ff00ae1ab43738b6d019e02bc6d680df05822dac5ab82371c21005e148820d001600545558b7d16f2003400b8b750002022c1808b7f00122ddc5b68f050e29005e000808b06022dfc10584d1003603a417082f716da1c442ff86e50df217aa006cb7b007a11541218b7480172df40048b77011200f456d851716ea019c25b800b002e2de400a897f089e2aac0068b7305220a2c0c18b6d16ae2bdc08c802916e21af45bf82e900bd00a607e80768037002400086bd04160e243b0401796fa0004263859509d9002e0058b7c802b00f456d81cd000900360f388208017145c5ba800916ee00f456d85191ca2006c57b40098012002c00b882880170054555800d167a00f456d81cd000a002c5b9804700120594243817914b21d940804017801a2cf40f58015155600f456d80ef0012146c0148af6802b128400b8b79001a2cf40058b73001200f456d80150a2e14645ba8af70962113c664801b980208e200ac00d167a005c5bc80fd00162dcc5be81eb003608540e286a314b238e400a865080370054349401782ca0022006c009001a2aac00b84c309363c2a00bcb7900162dcc00480150ca238e40c78a58802b002c5b980090d9619f41728b750a2e089c5be400d8012063c0498083001200f456d800114b203b400681cb163e005426585170a3623645be8af705c204640fa8647098212fa00aca5900162dcc004803d15b62dd43b280f70ca21b2c33e8cc90192192c0c88820801b2964076803d15b6002c5b98047001200142cf800d0eca01ec080400d800a00f456d800b16e6011c0048f130a2e121c5be822b0131002e00481f700722aaa004c04115560054025800900162dcc24f823c8017005c0e280090812132c0058b1f001a2df40f8803d15b6046c0208aab16f6140466586750cf61a2437881af0a8211f424d8b7908b614ca00bc04115560054025800d16fa002c58f8b7b007a2b6c00080ad0936127c5bc8b7308b61404299803d15b6046c37586e9185a19f46658e55038e088457b400980822aac00a804b16f600f456d800116ea005c05684870936127c5bc800916e5005e0068b7d16f62dd401e8adb00162c7c08d80411556071408281f716e500560068b7d00822aac5bd846314b2005408e80f516f22cf424d81d516ea11640ef803d15b63b240e88b730a0201643ed400d80822aac25084cd007a2b6c0058b1f023601045558b7b000200345b98017016202bc71781c500462964665867708fa19d405c854119d1005e01e8adb001a2dcc02384cd00162c7c08d80850082) (q (ReplayFast.packedGroup 6 0x13140038b3d0b3a13b2005c005000e2cf4000817b15ee00f456d811900122ddc0058b79095e02242de828b05222dfc5ab8b6d05d203fc2ff86470d5e07d40f98b6b16fa2dc426885e68017001c59e818f000a13140038b3d0016014465c856b0aca31ea005c007167a002c0bd8af680172dec5b98007167a0a2c5ab800b1556012c522400b807a2b6c08c806300122ddc1fe8047000e2cf404480110c8619fc005401180122ddc1fe848d007a2b6c2808047002a10bc08c8007167a09240a180110ce9005601e8adb000e2cf436180118cfa002e72a82b6800b001c59e800b02f6001452c80150eca128c0038b3d000a296400a8b7508b200445bd4015807a2b6c01d800916ee32345ba4005802a001c59e81c5000a077c555401580162dd40038b3d00122ddc01e8adb002a2de40bd8a5912fe00ec07c8a04802b001c59e800b00122ddc5ba83ff007a2b6c0bd8a5902fe00ec5bd804308b22aac7288b2f1d921b4434f8b730d8a3924280848704ae14d2006c007167a00245bb803d15b600ec07c804500ea2dcc32d86e709be121c2458e8d1555002e5ba800916ee0ffc25b8af70016111401e8adb023200245bb83ff096e000436686d10db21a0c2388163004e047c76385c706b22df458f8b71011a0c043b084650da60e4c03e400b807a2b6c57b800916ee2dd425b848700162dcc2468aab001a29643b2804719921b4436a86830cb603740c8400d807a2b6c08c800916ee12dc0038b3d00961a8c0ec818f038a2c7c5bd81ed08a2332c065867480172bdc0058b79090e2dd40038b3d00020034555801514b2063c29585991bf100560048b770256001c59e80118b3e139a006caf700162de40038b3d03be3b22005c487007a2b6c08c800916ee2dd41ff8067000e2cf40448001091612245558b7300ae3a346dd81d9038a2c7c0f6800b01f203fc52c8b6d031e0b4416a8b7b16d62d5c601823719bd002e0f6803d15b604645ba8007167a00245bb800b0cfe1a04345879b035e0b842a18b7d03fe0d2426a8b7f05d20bbc5b682d116d5002e0f6803d03222b6a003c03d15b6000400381eb00162de400a80fd155600345b98011090e34bc0e282150d2e1a0400b801b0139005e0058b79002a2aac0068b73000200442438d2f00122ddc20080138ada01c2008c00b000e2de42b9820d0022018c030806715ee29645ba81830b420a442de8b6d16fe17fc3f54011800e002c5bc80fd00122ddc25c81eb011200f456d80110cda19ac61d8c47038a071c58f80130036005a009c00b001a2dcc5bc80fd00122ddc00384b903d6022401e8adb0802004c00bc8e315ed004e000800b002a2aac0068b7300ae02ac160808b02522bac68f803706e20e0c1c9823305422daa008c01115ee005c00d85bd16fe0ba40098b6c8037002c5bc8b75003625fc22a8028803700245bb83ff0d9e002c3ac8b78802f002c00a8aab001a2dcc0038b7901fa07ac0008697042a0714798401180160054555800d16e6001c5bc80fd03d600445b680170d021a5c10a8219038a009417683e2802f00f411c8ada8027002c00a8aab001a2dcc02b82ef16d612a46d64011807a2b6c003800b16f203f40048b770972004427181ef0dc1004601e8adb0232001c0058b7901fa07ac18482190d2e1a04013400d80160054555800716f203f40048b77097207ac044803d15b60ff4244804514b2003422d844f16f62dd40c1829115ee2db40318317097d0036015804701fa137c37086e30d8e1a64216821502760714775888c80170034008800b000e07ac0048b77007a2b6c00d8b7502821e6c00b868100261d9200dc00d000213146e240178022001c0f5800916ee0504782879a801b00245bb800b16e6001c01e8adb00022dec2808017163e023400d8541001a0804575856d007211445ba84c501d200fc0dd836a807f2dec0058b7300122ddc01e8adb000e005c58f800d0402094201cc5691319006e5bd803f0dd200f456d800916ee001c0058b73011212e40f580110036296428083fd000223ac29986f508a21b645ba846f090e123401c403f80122ddc00386f311d500e60cd8cda802f046c0e3854319962b9c4384011817600f456d800b16e6011c0048b7700222bdc00b8a590072146c5ba8765140900e6106803d033900a60c18b7a802f004457b807300020b9c17182e916e22dac5bf808f18c5004606282e100122ddc0058b7307fa00f456d8047000e12e40f58089023208e466f867f0db2004452c81a5155600a400b8b6c8053012c119800916ee0a0c5ab823716d60b446d682b9090e171c238401780122ddc17382e305d22dc45b580eb16fd004634186570309002e0088af7007a2b6c11c86810d2e002c00b80bb1a21005e003801115ee00f456d811900122ddc25c81eb0112191c02f80f502190046005800916ee001c25c81eb011200f456d801714b200ec07a8029163e0234100801116f600e42a081c304c6023400082e101d213245bf82f305de1ffc5b8401181ea01840048b77000e12e40f5808900020044066866e8073146c5ba801714b203d401e8adb001600245bb8f270ca2195c36b86991476062424384e68053296401e8adb00122ddc0ab8006802f002c0048b77000e12e401e8adb002e0c7c58f401780a202341008129002e2dd42008ced086d005e003800b0012) (ReplayFast.packedGroup 6 0x28d43c140ab8352023a04ec62500ad023e047809d0e4e015c4018792813b02ac38d809d010a020c01587411a8201e43c640ab8ad21e3a04ec0570e3a1d5204cc02b0e9d01c604480871a9d015e02b87df0fe202140448c2b00e1025e6a882b1067e0e6c1e6803a811f00ac3a040818b4e363a03fc3b90c7501d679782b1076901c62b287ce80af015c2b1871e80af015c015874a80af2c2c2af87ce80a300ac401803e808301d401f402f811e024406c80db19f90086010813300f205542b2802f006b2cfc01f402f8ada0742010c53b09ee00d4010844d0a4900866aa84f7004200d40208cd5005e14942008435125602ba020c16d0a4d00d60108035041207fc0cb8287032900d62b280130abe13dc673855f002615942c784d100f2052463083c50ada08c46aa8e7b037a37e4569857319aa00bc0108035086a014405781d1033a09dc2e2861708760cbc1114035882a101c2ec83c3006a060402088db12c623dc4de40418786115c50d8ab5108500d63968838804315b4010853b028e004c3f28053011613dc2b2855f078a14941e8844b006d0086045801309ee159429d855f0296025c4198cd500ae0f1401b84010a49004e038802100f200d400980410bde178469285a7055e00dc29d856b047a096a038c079002600d402085ef0bc20abc1a9402180f2004c01a84f70056008400f834100e1019e03c803500260104033855f0ad611f4786404180560102009c035002615b427d40138ad615b400940718b4e186a009c53b0abe00d403c82b10f220f5413d83cd148e0514009877a806b01e41e1856d0aca1fcc04c855f006a0c6c29d84f700e205b449e892712ae03a2038c53b09ee149c2c68356806b14ec04c80350abe01c427b80af00fe0274293858d0102249a04ec16d02d200dc040892701d2111c292408187960aa4040407f89ee14ec0388099006a02bc0558169006e02c42008525013a0b7c288807f05123462058c56b00e202ac04e8565029605d42738114815701c404c8035015e14ec2b584f70a523c4427b853b0a52026401a844b0c29027604c809d0a76159427b80e5125202c408780aa8163249c0fd8526815701c404c8035015e14ec2b5809d0aca266c08480a9013600dc16d82df0156175440e840b123502be0118abf06a502ae31d85e30212034429d8099006a15ac2af809d0aca0394240899b00e213dc04082970152026c01b80ab015e1004294817d0b2d02be0c3814a8157275c68489d8813b2ecc1dc85890b1a162c605893d062a249c114884080e302640458035013a026c038409d8116008c02b8352813700cc419835280e3022c04c8035006e112c29d8099011600d4038856b0aca02b40838037020602a427b8525123614a46578511143634641448273052e0e3c31d85e31a12287a01ac53b09ee008401a833d1322157c0a7409989ee0264010856b07a1026603c853b08922a8c045802b09ee01c42b58099029618544df8efb14a50266045853b0ad601c40158e7900ae3a340a9827c812f1aec0a5408186b60ddc1cd407d8be2221203cc07912da13dc2e18cb280f30de403e8339066e01e42b6853b1cda01c414588ee80fb1594040807d0ad60cdc03c856d125203946a6894b083a189a040c07d06ea0bc42af821c80fb159454f856d01ad01ee048847680f3157c4b689830c2e15ac5f685bd0bb1001603387a3000a17dc49340778056005203acc6d0079017602e842480e7317c01e40718ad61a8a033c0d501b617d4002406385c608dc6ca405587562e3c1f2830d00a9016e092805a80c30de41354015802a22e202fcee10101016619385650f31013602689b080ab0c9457e88f71aba0d7426081eb0fb901361eb896a809720142108136807f00fc02581d11159012e446856d001600fc44b89af1159011e1b285b2807f229c2b5888d188a00fa022c56d0015010e126830b059e0d2c0e6853e80833b6c0f0403d807a2514020856b1c2901063148944807f224c005403d928a249449789430842137201dc131052500960128850807300ac4484029866e0542013c50b110100963b989068037258472340178ab22f6200ac8ab07ae189409c88ba80273a8c0854011806a008c130400d814a0b6a005c9eb171600264f58c5b001627a400488670f8e279c55a898d02ee0de40b3400b93d60f5c4f6829f13d6002c49a802b113e336413883a11c55002e004886706d2316a004c9eb0056227c40189e6800f159c2b481d0800b0f0431c4001801629640028007167a00040068b730012117c22e8b7b16f21314650400980222df401e8adb0016296401d8005001201e41134009801a2dcc0028007167a00245bb803d15b600045bd8d550a02004c24380150912336c5bc4015890e089412b8994802700f40068adb16e62dec280800b033205a4779800916ee00445be84b907fa296401d8007167a10b436186c90dae196c2378a131c9e150458f818d155500460058005007a148c28b8198801b00f456d800b14b200ec002801116f203e400b801b002a00445bc800916ee00142de8b7f097610040058a5916f611844c080130019006e0058a5900222de407c800916ee00142de8b7f097600f456d803b090e006c5bd84610fb1006e0058a5916f203e401e8adb0076001400bc51716fa30cc11340158ace09ba008c001000a)))) (q (q (ReplayFast.packedGroup 6 0x1a206fc007143e038c6ea80de80530f2431d89210aba0cdc1cc802917b21702071c00700561d1c06e8843121a038456e89f681c3001c2b28a1e81bf001c4a78a1f0aca001c015874701ba210c57c89f681bb15a4043c007143d015e003802b01420c6406f80cd049a037404385690f42015a06fc00710f621e42f2887c81bb001c01583190142021c06680dd01be224c01c40df8a02333414e40dd800e033418c8aad00720a74211824d1669028600388bd0142005206dc61b1e5e363c7078d8f05622d7a06ccc9f00cd035e6bb84aa8123157c0334007800e0242067c41f0071033650d8569107a033406e89f10276033c01580d7107a286c457856513e204ec06d80d912e9036e06d80cc81bb159450d40db9436036c1ef8a270156013c48340db943615a441e8565005622bc06d894913e204ec3be8dd5120d036e01588af15f227c206cc37316dd035e2b48a1a819f31b44a440cd805622ba065c55d00cd011e54d85b30562011c18085f88187158c0334069870201a2059c56100cd02862f2874680cf3c5c033409181660bfa042cbaf0b69019e04280668107178c75c406781063c5c41a80cb00ce23e4192873f0185019e78b88350196019c4e780a113c62cec505407189b600e2033c56b00e23c5c50888350196019c4f188131282282c0218873001e0242038c0831e2e20d4065807112822be406140719bae01c2065c02b1e2e2292061c56513c5019e0338f1712dd02a66f58038814b108c01c40a18aca020a04bc56b0041020e04188f50e3a281a041c0b3140d019e04b80a100ce00ac4528835014a25041938079010502961b98066814321cc01588a500ce282c1268c5f06e62502033c039014a025c505806700e202a404880a5012e282c050804b0ad6273a054c097141600ac4528d1710e5019e04b8a0b11f200ac4528067169621ca033c0670143025c01580a1114902962848a10814320d447c8add13c5025e06183d700e102464be8a0e806316bc01882b5067a024423c8b0c810f087c4fb4059874e1e92026c3a1173100e601c88dd016600e601c804d0f6a208a026c9a900b202a449680cb10c61ea44de804d0bc617943d9404d925a26a406588630142258c02689b7001e025a026c0a112c624b402689bd0196029446d83370f521ec46848c29052e0e5c1d080870c6a18c41f2830d0972183410780e104920d12065c0a112c61ea4021804c814b0c9439f89591329028603688910f6a208c4ac899502760284636892c814301b444883730efa236a04bc5651329024619e8d6480770ac405082dd1c860c6c12e803b0ef6024404b403b8562028416e825d1c860c6c046803a8143022c05080a5012e00ee0da81b30075032601f8cd90079001611480c30056001419a874d0fee3a4468940c79292093444240c58c7a135431d40c38166030a05fc315063a02fa061c5a31b8e03064ee8054817f161c3d140bd82be0d2a05dc1fd1bb101ce039803e81572bf447b84c107560c941f183e51aba0d7407d81eb015502e605c80b312d102e65c48968816f09fc1a740b3816e18a405c86250c1a18240158c45016602ec00540b98172013e1bc804e817710ac2d840b982de02e41df88b28173001c31483d7135502de2b684f8816b08fc02e826d0a25017e0058d0b0742017c4b48d9d13f5017e160800b00ab0e0402f400380060152058c0030d4101960018064815f000c61e40ab80061f7200cc0030031027600186448133000c133408f8006308a044c4e708620f641638ba6810f0f8c4b140858ad2281a041c73f13c501c64d08a150c52285429889e50aca282202bc8451086179442340519d2a35c46b0400f8e7e13ac3d040099136204404a884a8007002402b83d700061fe440180988007002402b800305b201443f3400980ae0f5c00180090e660b643954009801e000c16c80090151003e02b800f0c520f5c03c87d10a621eea004c057001e18a429880790011003e02b871d0ed200ac39c800300ae023c1ef82ff07ae200c3b882750e45000e0018d37013a1fa2001c0570006003c1eb8800801f000c00780710ff1003e02b800307ae201a001c057078618a42538dd700ae0f0c00182710156015c1e18359001e030404280890106021c54a8b2b163a120c6038e9d04d22c9c5948b2d116a1aaa001c0570786090400180af01c60f3c1a840af8386090415f894b006238641b64003848202bc02b83c306b202c415d85ab0006301c57a85c480070b040078003018202140448b1b1646094c13440b180ae0f0c1ac80b5018602fc06080850112039c1e785fb0c7e02c459186a715e209942918b36815f015c1e180af0476090470e8c3f15aa384c16980e301ce0d444ad80b1980e10442e240af810a021c0558289164902ae02b86290a5e070c48b812d1cbe13f45ff409d800e015a047c0570c4a015c04e808f010a0224305861f0c3a02ac058802b0e8602bc3a740b180561ce2055c0570c3a187c305809d011e02140448a3501621d8c3b8875101562eca058ca35011e0dcc04780570c3a182c04e808501121e0c3bb80af901202ae2b9854c813b015c04e808f0156168c14c80ae813b02ac0158085010e027439c873d065a0e3204ec0ab00ae02c430f809c816302140438d3b0ea102be02b83d70ff102ae015808f00ae0f5c055874f06e6) (q (ReplayFast.packedGroup 6 0x1ee42318573029a01cc68a8106814b05a403280f9019a0294094824d053e0b32052c16900ca03e40668013167602e203ac0f70276041a039cd150a92069c07340658ad215b400580a5018615a402280c90056033c03a8c111a2a36340d58467009a05f40bb803f01de010403983a1074604cc09e863b018a047403285f704360de405b8000814b15a4022803c80eb15a4022803d018615a42b680cf014a030c2b480c9019e01d41d38176819f15a42b7816480eb18cc3058074819300ac2b481ad019e011401e8177074e00fc06483e30f4a317c161812a835b15cc31e83a1005603be2b4804502ee00f401f811f1b3a1e9409540cf8ad2045a052c1131356033c570407597ce151431a85e31d5a0132022c56d005601142b480cd00ea029401f40ab8056055a03ec2fb19f901d62b4800d025501162b4800a807713c402f8136801b15bc2b4800d0ada03340378ab4801b003401d804c801b15a4061811f0ade045c066800d009a17946798164801b00341588d51005e0e6c30b8331066e01d4055804a801b02340cf80ef063215bc0b28045009a0ac403e8e43001a01d40ec83f281df06b42b78165033e02ac02280ef0099011663a8044835b00ac02540ab822e05dc055811c818305c45e3816a80d3043404a810e804f03040d68569005627740548069035e054c06f8569005615941228027076218846908110835f15a401581ad015201a42b4813b01ee159401589dd033a066e3b680cc814b029466640a9820204ec07a4069805615942b48985060a01a41d0819b06e6009c0d686210c6615cc088813b0ace02a40b041ad8aca15a4015898503360c142b380a902e904462b38005022200240b584d7035a125a088c14102ae159c08840df8142037a088c56502d6053c067822d022106b62b2818382d6033c0a74141800a03cc00a8d9d000a03cc00a830b024e00241658297074218f408083a70756054c6b681508223168476180ca800b00e4002875f007202fe2c0803e800b03ac0028157024e05ac3a381110096054c0d38cd318ea0502002c1110072049c0b5804b02a603ac0d381ad0aca053c63a87470b0a060c01c82f502a2012c0a98005017e380c1fa41ad8072049c00981a98a8215c20d2c5410b1d06862a08480832315040df417b8a820702033c1b700cd056623d8066829b153c03341478afa019a0a2c1b900cd050e3dc842880371d9c00d40ef95360dea05dc3eb0175020e2cd833a80fb023412a404b824e00fc0b5804b009a1574033846b019a2c54643803880971ee401cc015019a00e402680a10af500e603e80cd0072012c2b0816a80fb040403e804d12fa033203ec03f0aca169c01f80670202053c278808302a603bc075807d1856118c2ef8297071627740ab4141829e01e40a840df809a066406f40838562020c04084630a96067c6a8839b066e0e846388150824f159c01f411180ce157401f40ef8ad200fa03fc5ef00fd00d601a8007007d03b6015810080b3016407b40e1884200e206fcd09019903760158171021e1db40b540b182d609340b840af96920dfa043c3a1066e0e741f1819f01f206240e9405789ee14ec292404d81c2051c02b8159009a02c40a1404d809a019c43f808680af030c026c08707ee037c0768057029a02bc055814301ba0e9c026811081bb015c0a681271b3a0512057c0df00ae053407680af028600ac055874681632b741fb40af80561d1c0d08111058215a40a38057029a037c19b84f101da05040ac80dd03221cfc59c860d009202bc1d083af075a0e640cf8c2b1a82073c5ee80ef1dd902be39f860d1d420cac59c84f115be0f8c1f289cd0c6203ec174820f0aea02c405786ed082e05ea0d0c1a10ad205620d0c0df01da015c0a683a7034e39041fb4007800e3afa066c0070199031e00380c680bf001c02f4009800e0022044c0070111009e0038026806b001c01a407d800e01f2012c0070049067600387bc8337001c3f04199800e37f20cbc0071b95065600386028323001c311418f800e2b1a037c00700dd063600383d88317001c1634189800e3bd20c3c0071d21061600387c28307001c3a64181800e1c820bfc0070e5d05f600387f282f7001c29b4179800e247a0bbc00712e105d600389c682e7001c4724171800e21920b5c007113505a6003896482cf001c4ed4165800e27520b1c0070f810586003882c82bf001c41c415d800e21120adc00710190566003884282af001c4434153800e22120a8c0071101053e00388a2829b001c4bc4147800e27da0a2c0071451050e003890c8283001c3fe413f800e233a09cc00711e104de003886c8263001c43d412b800e21d2094c00710ad049e0038878824b001c43e4121800e1cc208fc0071441047600389028237001c4bd4119800e254a08bc0071445045600389148227001c4ff4111800e253a087c0071265043600388548217001c4a84109800e2312083c0071275041600387808207001c3bf4101800e22f207fc00710a103f6003891081f3001c40d40f7800e206207ac007108d03ce003884a81db001c51540eb800e2042074c0071029039e003883081cb001c4fd40e3800e1f3206ec00713ee1e84421405781ba001c02b802b0e8e03843118c6d129d015e0038a1f06e6243400380df1456038c2b280571309038e31086310742) (ReplayFast.packedGroup 6 0x3cc2e787171b3900c600683830056008c02680cd005a032c0138cff03420af406e846b006231b4079403185360e045c8402d807e2d340954023805600b4011803e805b00b42b4802b000a008e01680310582008a018c335005b0034016803100aa066c095403180560b6401f402d805a003401580c9019900b6032800d005600b40668c5f016209342b280b6805b04ac0bb815f0037010c066400d801a007400d402580e2124a00dc03d0aca00342b4801b021e00ac0a9810700ea00ec00f401b819600f2006c01b001a043c026803d005a032a006c95d0012375c0068025019600ba012c025001a06a2017c02b006900a62358dce804b0034014804d004a00b62358c870bc630a4066402582ce01e40b9401b8f72006a011c00900e5006e004810f0056054c00d810709e200f42b48075003f2e0c066401b8056006c0a9801f1d26030c048810901ee2b74083401f8196007c00483790111007e00d8109003e0024083401f8056054c56e806501ed006e06580c300560da402580cd1a26091c1bf8010802f1df409f40018002007c3ea801b001a097400b401f8002006c15885b3001a024c00f8023182a0094053809f015e26641828086804b0034000801b002f0cdc6a882b1161e00bc040801701ad008e19b8d51005e048c1e98053006e103401880da803f000400d83371aa20ac45cb802f001a008c00f8033028a009405680d500f90096000802f0036008c19b8d51025e16cc1b082b101460d9402384750bba134c296402385620034011803108a60842011c00d066e0ac406d840d013e0a3c4cc401b80020ac4017800d005a008c0a483db0072050c2d38eb90be6006c198833f067a0f742ef83ed0e26020c20480a705f60094065800a8073008c0068001005a0ac43ea8e4301763764773820705060a0402d81928047003400085a905620e5c19e833f0d522e6c267839b005e00e400d80670046029c03d4023815a008c17d403985620e5c19f839b00a22e6a016c2b1005e00b430b833f0bbe013c1cd85a900720146068809f1d0a0564324404f87b616a401cc56b015d00b6158857f1a7a3b9c0698dd90ad62662000c00900020134015802c80030174026804f022e03340068a9b066e0d642d285e51d2a014461482970c1a0e5c1d08635001612e401c83e507c60c240f580fb04e202641bc8000807303e439f8d8304b200e202ec0cd001a00ac0258009031e0394552811f0ace2712022c02b007100b601280e50172044c65b8138804b0034002802d02761df41a380fd027e0094007804c805b017c0ae401d808a000a009c24d0255004608e80070ef9000e00181310006004400480e5010a0572001c013003a000c19b8011068601a4004818902de0de47068d9c80270dcc001c01100ba004c01680ff024a000c094402d802600441a1800900fe00b4036407f80220174009805f00fe002409c808596ba033203fc3430012000c0c4877c80bf03d4074800301f1004e02e807f023a0044004801300220c9402e807f02be002439f805e80ff002468583a100f203fc6ce813e80f3159c052406d8efa045202ec01d00ba0044034c34b049a0332030c1750276058202ec0110012015e0138006805b02a408940258c220c8c306832500a2045200ec01d01fe0cdc6d4401d80120044009c1950ef90046015803f001200440658027029e0a342b381828023055c0a080bf0012055c0a08573029e03ac079810111ee054400a830b1b3a14fc01f83a1028e30440cf81c906fa2e12004c0110026007403680390012091c010cd130199007604b8011801213dc015853b0169002600485650ad60632004c56b0012159427340098ad600240a5813302aa00442b6802106320b7c56b87e48023033406080e109222d9c55a8463032e013471b8d24801300ac0048565082a033455a804d0022007402b40118ada10540668ab5009a0f7c73d8cd50a76004427b8573012216dc2d8860f0a8e260c00e8529068205b403f837f032e069405886070c0212b424b80f105923134174817f0346023a004c4150ada14ec066801109ee008455a804d003a14942b98009012100762de809106423492004c0cd0b62183c2a385b7019a02c40128497001233340ad81cb0ef90046015806100f2007427b802d002201741a9402d8ada02440168069066e35340428e211d09021600e809a80d302442b6817b1a3e0644096820306cd00b62b580790ada00b43ca8ea7029500b62b5856d019a1594042802d01d605841268068805b159404280cd005a093401f408580f204aa016c56b00f215b406680910aca00b4079817100d30384042402d805a01a419b839d052e0b340b2406980d20de4554402d834e2a4c62f8008803b15ac048856d00f20234016801d01162a6c1308121020a06140c38f3903010326093816b01e600fc06582d90e760132062c56902210296015806501960294075816b02ae00140a080f3007615cc1858547160a2f9c13c819f02a6013414b839b07ba0e72052c0cd064a019405280c50e7e0582062c0a51aba09340398b430099029619280cb0056019407380b901c605d40218d5d068e01cc0ce8247049e04d40268eb10b4a11ac2e882ad052e106c24a82dc80e70294066806500e605840ba817115f2003c087407380ca01cc05bc15b167604da039cf0d0ebe))) (q (q (ReplayFast.packedGroup 5 0x64636817900020da400b400380ca0014007800700060004016400380ca001c0028c5f00161e8400180f6800f003c0058065000a001c00e834300362be400fc0c70219006e07a80f713fa056a003c00f000a0194000800700b203d2003c005001e0004005800702761cfc57c8613003e043a003c005001e159c00080650686001a007c00f00ca00c2007c019001a00140058065068604ec63680cd0086006c0078567000d006e00e810c801700640058025048e006c006836f0039006e005800500ca039c000801b026d0096012800b000a019407380190052044c000813707c63c3c1d780bd07cd00a66ae813906d22d8c09b40258016001400c8305061604dc000836907d22c8409c400b800a0d0c03280e7020e00dc62f8113048e002c182830b026e009435c8afa80170f8c1d08d0b00150016055802b00ca05042b9800501e6008c08088f702a236744fe83a11732054a011c0330019006600c800d006600a40058023003100a600c802909e20092014c0290032019409d80318046057a014c01900ca141401180288033019400c802b02ae062401c8c6d02f100660328035007600e400c803100560282018c0ed006201941d386350ae600ac0a04019809a00fc02085e50031010657c8118803304ec1a58041074e0eb4081873f16720cac75085cd0c2201242e583fd0d7e006434786b31af218346a081b10c5d0106318860d0e7d00fe02680f501ee05843ba80b2806b00d401dc1130072041c0158037817201940738813029d00d60268065006a179401b8039020603dc01581530e7e01d43d08b390656184c194803b0b9a012420c809d0c0a1ac4031403b8a0e0d1c3088f2c8073000400e403780ca00d401b80f915f202aa01bc04d0bca0e9c6b08ba90f9218d430684630ae6387c0cf80d8806b013408d80f5006a04643e5812515f2011201ac11b00020494185809504f20a5c01a811515ba367466e8100806b0cdc6ce83a114820e7c5998100806700ac09340318056054a017c0b901f22be400e8178805b317c03a834a805300ac622802f1bae001e0038040804b02cc00640238ace003200ac0cd0316140a006c023023e342c1d080cb0056005400685690b7e0572011c0250046277401640238046013401680cb019a00a4032802b02d60034636800900c100b6011804d019a2ad4004806e804b008c026802b0062009401680cc804b00340268033006a05c463680090266032c235803b032a2f6c112819f03c6024c01240358066032c026800d053634ec70083a113262f842e7816302d211b41d28d430a7e092c27940338056055c065804d02d611ac00683830332) (ReplayFast.packedGroup 2 0xecc00380030021002e01e8007800227741a18001004e00141a5801d003d001619383470006015c0004003800601ac0004003804215a400980cc8003000c03b800500ca000c0c78c6d021600040068567023d0016032800300ee063c636801d0215000e0018007000a01940174007800a0d0c03280030312)) (q (ReplayFast.packedGroup 1 0x49c005815106ea0914044400b8006001c00e8153029e049c0808c0f0ae603146228014800f000c022800300450016093800c800700140058001003a) (ReplayFast.packedGroup 0 0x9000600ac002802b0006001c000801d01be))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23872 : (runProg 6 (evenMask 217) (s23872,get4 s23872 0) p23872).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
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
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1163 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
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
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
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
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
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
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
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
  have Z3898 := (m.poolC true [13] [2, 4] 0 1 (by decide))
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4245 := (m.poolC true [21, 59] [2] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4413 := (m.poolC true [28, 59] [2] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4469 := (m.poolC true [35, 37] [2] 0 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4505 := (m.poolC true [35, 59] [2] 0 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4545 := (m.poolC true [37, 59] [2] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4588 := (m.poolC true [41, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4713 := (m.poolC true [52, 59] [2] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h46 h48 h54 h58 h61 h64 h76 h84 h94 h107 h110 h115 h116
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u51 := (R u115 Z2613 115)
  have u52 := (R u116 Z2666 116)
  have u114 := (R u116 (R u115 (R u84 Z2696 84) 115) 116)
  have u120 := (R u116 (R u115 (R u84 Z2699 84) 115) 116)
  have u124 := (R u116 (R u115 (R u84 Z2701 84) 115) 116)
  have u100 := (R u116 (R u115 (R u84 Z2702 84) 115) 116)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u121 (R u115 (R u107 Z3058 107) 115) 121)
  have u62 := Z3177
  have u126 := Z3178
  have u190 := (R (R u62 (R (R (R (R (R Z3194 u30 30) u46 46) u54 54) u58 58) u61 61) 62) u64 64)
  have u125 := (R u126 (R u110 Z3198 110) 126)
  have u128 := (R u126 (R u110 Z3202 110) 126)
  have u122 := (R u126 (R u110 Z3205 110) 126)
  have u118 := (R u126 (R u110 Z3207 110) 126)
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
  have u150 := (R Z3531 u211 211)
  have u154 := (R Z3566 u209 209)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3615 u208 208)
  have u166 := (R Z3675 u211 211)
  have u170 := (R Z3710 u209 209)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3778 u209 209)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3827 u208 208)
  have u188 := (R Z3859 u208 208)
  have good : Claims4 f s23872 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4719,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u71 Z742 71),(R (R Z5817 u48 48) u114 114),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u65 Z1689 65),(R (R (R (R Z2899 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨Z194,(R Z5325 u124 124),Z194,Z194⟩,⟨(R u84 Z1007 84),Z6874,(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z1921,Z3425⟩,⟨⟨(R u71 Z361 71),(R (R Z5491 u48 48) u120 120),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1172 71),Z7265,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2151,Z3824⟩,⟨⟨(R u76 Z580 76),(R (R Z5656 u48 48) u100 100),(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u84 (R u76 Z1437 76) 84),Z7597,(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,(R u107 Z2433 107),(R Z4416 u124 124)⟩⟩,⟨⟨⟨(R u65 Z22 65),(R (R Z4996 u100 100) u114 114),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u76 Z795 76),(R (R (R Z5850 u48 48) u120 120) u124 124),(R u76 Z795 76),(R u76 Z795 76)⟩,Z1724,(R u57 Z3031 57)⟩,⟨⟨Z287,(R Z5376 u114 114),Z287,Z287⟩,⟨Z1044,(R Z6936 u28 28),Z1044,Z1044⟩,(R u110 Z1959 110),Z3498⟩,⟨⟨(R u65 Z415 65),(R Z5521 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1232 u120 120),Z7325,(R Z1232 u120 120),(R Z1232 u120 120)⟩,(R u107 Z2230 107),(R Z4116 u124 124)⟩,⟨⟨Z602,(R Z5686 u100 100),Z602,Z602⟩,⟨Z1553,Z7714,Z1553,Z1553⟩,(R Z2505 u128 128),(R Z4474 u100 100)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5051 u120 120),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u65 Z849 65),Z6743,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1789 u43 43) u51 51),Z3317⟩,⟨⟨(R u7 Z309 7),(R Z5424 u48 48),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1076,Z7001,Z1076,Z1076⟩,(R u7 Z1997 7),Z3613⟩,⟨⟨(R Z462 u12 12),(R Z5564 u124 124),(R Z462 u12 12),(R Z462 u12 12)⟩,⟨Z1282,Z7418,Z1282,Z1282⟩,Z2295,Z4263⟩,⟨⟨Z650,(R Z5710 u48 48),Z650,Z650⟩,⟨Z1588,Z7787,Z1588,Z1588⟩,(R u115 Z2652 115),(R Z4545 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z5254 u100 100),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z915 u114 114),Z6832,(R Z915 u114 114),(R Z915 u114 114)⟩,Z1836,Z3375⟩,⟨⟨(R u71 Z329 71),(R Z5458 u114 114),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1129,(R Z7128 u28 28),Z1129,Z1129⟩,Z2053,Z3691⟩,⟨⟨(R (R Z515 u12 12) u43 43),(R (R Z5595 u100 100) u120 120),(R (R Z515 u12 12) u43 43),(R (R Z515 u12 12) u43 43)⟩,⟨Z1373,Z7531,Z1373,Z1373⟩,(R u126 (R u110 Z2382 110) 126),Z4332⟩,⟨⟨(R u110 Z696 110),(R Z5765 u120 120),(R u110 Z696 110),(R u110 Z696 110)⟩,Z1614,(R Z2771 u125 125),(R Z4644 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R Z4732 u124 124),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u71 Z749 71),(R Z5822 u48 48),(R u71 Z749 71),(R u71 Z749 71)⟩,(R u65 Z1698 65),(R u57 Z2939 57)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5352 u100 100),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u116 (R u84 Z1011 84) 116),(R Z6891 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z1925,Z3441⟩,⟨⟨(R u71 Z365 71),(R Z5498 u114 114),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1191,Z7274,Z1191,Z1191⟩,(R (R (R Z2162 u46 46) u58 58) u170 170),Z3898⟩,⟨⟨(R u76 Z585 76),(R (R Z5661 u100 100) u124 124),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨(R (R (R Z1470 u30 30) u61 61) u157 157),Z7613,(R (R (R Z1470 u30 30) u61 61) u157 157),(R (R (R Z1470 u30 30) u61 61) u157 157)⟩,(R u107 Z2439 107),(R Z4422 u100 100)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5008,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u76 Z801 76),(R (R Z5869 u120 120) u124 124),(R u76 Z801 76),(R u76 Z801 76)⟩,Z1731,(R (R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z293,(R Z5399 u48 48),Z293,Z293⟩,⟨Z1051,(R Z6949 u28 28),Z1051,Z1051⟩,(R u110 Z1968 110),Z3505⟩,⟨⟨(R u65 Z424 65),(R Z5528 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u57 Z1244 57),Z7336,(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R (R u107 Z2239 107) u123 123),Z4224⟩,⟨⟨Z615,(R (R (R Z5691 u48 48) u100 100) u124 124),Z615,Z615⟩,⟨Z1558,(R Z7744 u28 28),Z1558,Z1558⟩,(R u121 (R u115 Z2547 115) 121),(R Z4484 u100 100)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z5196 u100 100),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z873,Z6757,Z873,Z873⟩,(R u115 Z1803 115),Z3323⟩,⟨⟨(R u7 Z315 7),(R Z5436 u48 48),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1088,(R Z7058 u28 28),Z1088,Z1088⟩,(R u71 Z2013 71),Z3641⟩,⟨⟨Z472,(R (R Z5575 u114 114) u124 124),Z472,Z472⟩,⟨(R (R (R Z1312 u28 28) u58 58) u154 154),(R Z7445 u28 28),(R (R (R Z1312 u28 28) u58 58) u154 154),(R (R (R Z1312 u28 28) u58 58) u154 154)⟩,(R (R (R Z2319 u46 46) u61 61) u173 173),Z4300⟩,⟨⟨Z654,Z5716,Z654,Z654⟩,⟨Z1592,Z7808,Z1592,Z1592⟩,Z2735,Z4576⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z5271 u114 114),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z943 u51 51),(R Z6843 u28 28),(R Z943 u51 51),(R Z943 u51 51)⟩,Z1877,Z3382⟩,⟨⟨(R u71 Z333 71),Z5465,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1139 7),Z7153,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R Z2078 u100 100),Z3725⟩,⟨⟨(R u107 (R u76 Z523 76) 107),(R Z5615 u124 124),(R u107 (R u76 Z523 76) 107),(R u107 (R u76 Z523 76) 107)⟩,⟨(R Z1391 u123 123),Z7547,(R Z1391 u123 123),(R Z1391 u123 123)⟩,(R u126 (R u110 Z2390 110) 126),(R Z4347 u114 114)⟩,⟨⟨(R u7 Z713 7),(R Z5770 u48 48),(R u7 Z713 7),(R u7 Z713 7)⟩,Z1638,Z2834,(R Z4659 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R Z4950 u124 124),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z772,(R (R Z5835 u120 120) u124 124),Z772,Z772⟩,(R u65 Z1704 65),(R u57 Z2946 57)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5361 u100 100) u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z6910,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,(R (R (R Z1945 u46 46) u54 54) u166 166),Z3449⟩,⟨⟨(R u71 Z369 71),(R (R Z5506 u120 120) u124 124),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1205 u20 20),(R Z7297 u28 28),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R u110 Z2180 110),(R Z3947 u48 48)⟩,⟨⟨(R u76 Z591 76),(R Z5668 u100 100),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨Z1485,(R Z7646 u28 28),Z1485,Z1485⟩,(R u110 Z2481 110),(R Z4444 u48 48)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z5019 u124 124),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z808,Z6715,Z808,Z808⟩,(R (R Z1759 u100 100) u114 114),(R (R (R Z3233 u61 61) u64 64) u191 191)⟩,⟨⟨Z297,(R Z5407 u114 114),Z297,Z297⟩,⟨Z1058,Z6976,Z1058,Z1058⟩,(R u7 Z1984 7),Z3521⟩,⟨⟨Z436,(R Z5539 u120 120),Z436,Z436⟩,⟨(R u121 Z1268 121),(R Z7353 u28 28),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2256,(R Z4248 u124 124)⟩,⟨⟨Z625,(R (R (R Z5696 u100 100) u114 114) u124 124),Z625,Z625⟩,⟨Z1566,(R Z7754 u28 28),Z1566,Z1566⟩,(R (R (R (R Z2581 u52 52) u54 54) u58 58) u178 178),(R (R Z4505 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5220 u124 124),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z885 u20 20),Z6772,(R Z885 u20 20),(R Z885 u20 20)⟩,Z1820,Z3351⟩,⟨⟨(R u71 Z320 71),(R Z5443 u100 100),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R Z7072 u28 28),Z1105,Z1105⟩,(R u71 Z2021 71),Z3647⟩,⟨⟨(R u76 Z480 76),(R (R Z5584 u120 120) u124 124),(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R (R Z1337 u94 94) u122 122),Z7463,(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,(R u110 Z2330 110),Z4315⟩,⟨⟨(R (R (R Z676 u30 30) u46 46) u142 142),Z5731,(R (R (R Z676 u30 30) u46 46) u142 142),(R (R (R Z676 u30 30) u46 46) u142 142)⟩,⟨Z1598,Z7827,Z1598,Z1598⟩,(R (R (R Z2744 u54 54) u61 61) u181 181),Z4587⟩⟩,⟨⟨⟨Z141,(R Z5285 u48 48),Z141,Z141⟩,⟨(R u115 (R u84 Z952 84) 115),Z6849,(R u115 (R u84 Z952 84) 115),(R u115 (R u84 Z952 84) 115)⟩,Z1894,Z3388⟩,⟨⟨(R u7 Z337 7),(R Z5471 u124 124),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1146 7),Z7182,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u57 Z2089 57),Z3732⟩,⟨⟨(R u107 Z538 107),(R (R Z5636 u48 48) u124 124),(R u107 Z538 107),(R u107 Z538 107)⟩,⟨(R u84 Z1422 84),(R Z7588 u28 28),(R u84 Z1422 84),(R u84 Z1422 84)⟩,(R u110 Z2396 110),Z4367⟩,⟨⟨(R u7 Z720 7),(R (R Z5777 u114 114) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,(R (R Z1654 u94 94) u128 128),(R u115 Z2863 115),(R (R Z4667 u48 48) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4977 u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z783 u12 12) u48 48),(R (R (R Z5840 u48 48) u114 114) u120 120),(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,Z1717,(R u121 Z2963 121)⟩,⟨⟨Z269,(R Z5367 u114 114),Z269,Z269⟩,⟨Z1028,Z6923,Z1028,Z1028⟩,Z1951,Z3472⟩,⟨⟨(R u1 Z389 1),Z5511,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1219 84),Z7313,(R u84 Z1219 84),(R u84 Z1219 84)⟩,(R u107 Z2222 107),Z4068⟩,⟨⟨(R u76 Z596 76),(R (R Z5680 u48 48) u100 100),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R (R Z1496 u94 94) u125 125),Z7698,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2489,Z4468⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R Z5040 u48 48) u124 124),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u1 Z823 1),Z6732,(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1763 u114 114),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z304 7),(R (R Z5415 u120 120) u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1072,(R Z6994 u28 28),Z1072,Z1072⟩,(R u7 Z1992 7),Z3546⟩,⟨⟨Z458,(R Z5548 u120 120),Z458,Z458⟩,⟨(R u121 Z1276 121),Z7378,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R (R Z2268 u12 12) u48 48),Z4255⟩,⟨⟨Z644,(R (R (R Z5705 u100 100) u120 120) u124 124),Z644,Z644⟩,⟨Z1583,Z7771,Z1583,Z1583⟩,(R u116 (R u115 Z2640 115) 116),(R Z4510 u100 100)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5247 u100 100),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z895,(R Z6808 u28 28),Z895,Z895⟩,Z1827,Z3357⟩,⟨⟨(R u71 Z325 71),(R (R Z5448 u100 100) u114 114),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R (R Z1124 u94 94) u118 118),Z7090,(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,Z2036,Z3663⟩,⟨⟨Z486,(R Z5590 u100 100),Z486,Z486⟩,⟨Z1341,Z7494,Z1341,Z1341⟩,Z2339,(R Z4322 u100 100)⟩,⟨⟨(R u110 Z682 110),(R Z5748 u124 124),(R u110 Z682 110),(R u110 Z682 110)⟩,Z1603,(R (R Z2766 u118 118) u125 125),(R Z4638 u120 120)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R Z5308 u124 124),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,⟨(R u84 Z1002 84),Z6858,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1905,Z3415⟩,⟨⟨(R u7 Z341 7),(R Z5486 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1165 71),Z7220,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 (R u107 Z2121 107) 121),Z3754⟩,⟨⟨(R u76 Z576 76),(R Z5648 u124 124),(R u76 Z576 76),(R u76 Z576 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z7592 u28 28),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,(R Z2425 u48 48),(R Z4396 u48 48)⟩,⟨⟨(R u71 Z733 71),Z5785,(R u71 Z733 71),(R u71 Z733 71)⟩,Z1659,(R u115 Z2868 115),(R Z4691 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4720,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u71 Z745 71),(R Z5819 u48 48),(R u71 Z745 71),(R u71 Z745 71)⟩,(R u65 Z1692 65),(R (R (R (R Z2900 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z5326,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1008 84),Z6887,(R u84 Z1008 84),(R u84 Z1008 84)⟩,Z1922,Z3427⟩,⟨⟨(R u71 Z362 71),(R (R Z5492 u48 48) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1175 71),Z7267,(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2157 u46 46) u58 58) u170 170),Z3854⟩,⟨⟨(R u76 Z581 76),(R (R Z5657 u100 100) u114 114),(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1447,Z7598,Z1447,Z1447⟩,(R u107 Z2434 107),Z4419⟩⟩,⟨⟨⟨(R u65 Z23 65),(R (R Z5000 u100 100) u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u76 Z796 76),(R (R Z5852 u48 48) u124 124),(R u76 Z796 76),(R u76 Z796 76)⟩,Z1726,(R (R (R (R Z3092 u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z289,(R Z5380 u124 124),Z289,Z289⟩,⟨Z1046,Z6937,Z1046,Z1046⟩,(R u110 Z1961 110),Z3500⟩,⟨⟨(R u65 Z418 65),(R Z5522 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1235,Z7326,Z1235,Z1235⟩,(R u107 Z2233 107),Z4195⟩,⟨⟨Z603,(R (R (R Z5687 u48 48) u100 100) u114 114),Z603,Z603⟩,⟨Z1554,(R Z7741 u28 28),Z1554,Z1554⟩,Z2507,(R Z4475 u100 100)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5052 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u65 Z854 65),Z6744,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1790 u43 43) u51 51),Z3319⟩,⟨⟨(R u7 Z310 7),(R Z5425 u114 114),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1077,Z7004,Z1077,Z1077⟩,(R u71 Z2007 71),Z3632⟩,⟨⟨(R Z464 u12 12),(R (R Z5566 u48 48) u114 114),(R Z464 u12 12),(R Z464 u12 12)⟩,⟨Z1288,Z7427,Z1288,Z1288⟩,Z2310,Z4283⟩,⟨⟨Z651,(R Z5711 u114 114),Z651,Z651⟩,⟨Z1589,Z7798,Z1589,Z1589⟩,(R u115 Z2655 115),(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5256 u100 100) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z938 u20 20),Z6835,(R Z938 u20 20),(R Z938 u20 20)⟩,Z1871,Z3376⟩,⟨⟨(R u71 Z330 71),(R Z5461 u120 120),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1132 7),(R Z7132 u28 28),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R Z2054 u48 48),Z3692⟩,⟨⟨(R (R Z517 u12 12) u43 43),(R (R Z5596 u100 100) u124 124),(R (R Z517 u12 12) u43 43),(R (R Z517 u12 12) u43 43)⟩,⟨Z1379,Z7532,Z1379,Z1379⟩,(R u126 (R u110 Z2384 110) 126),Z4339⟩,⟨⟨(R Z699 u94 94),(R Z5766 u124 124),(R Z699 u94 94),(R Z699 u94 94)⟩,(R (R (R (R Z1628 u28 28) u30 30) u64 64) u160 160),Z2825,Z4646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R Z4925 u100 100),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u71 Z751 71),(R (R Z5826 u114 114) u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,(R u65 Z1700 65),(R u57 Z2940 57)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5353 u100 100),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z6892,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z1928,Z3443⟩,⟨⟨(R u71 Z366 71),(R Z5503 u120 120),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1197,Z7275,Z1197,Z1197⟩,Z2164,Z3914⟩,⟨⟨(R u76 Z587 76),(R Z5664 u100 100),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R (R (R Z1471 u30 30) u61 61) u157 157),Z7614,(R (R (R Z1471 u30 30) u61 61) u157 157),(R (R (R Z1471 u30 30) u61 61) u157 157)⟩,(R u107 Z2444 107),(R Z4424 u100 100)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R Z5009 u120 120),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u76 Z802 76),(R Z5871 u124 124),(R u76 Z802 76),(R u76 Z802 76)⟩,Z1732,Z3211⟩,⟨⟨Z294,(R (R Z5400 u48 48) u120 120),Z294,Z294⟩,⟨Z1053,(R Z6961 u28 28),Z1053,Z1053⟩,(R Z1973 u118 118),Z3506⟩,⟨⟨(R u65 Z427 65),(R (R Z5529 u100 100) u120 120),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u57 Z1245 57),Z7337,(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R (R u107 Z2240 107) u123 123),(R Z4227 u48 48)⟩,⟨⟨Z618,(R (R Z5692 u48 48) u100 100),Z618,Z618⟩,⟨Z1560,(R Z7749 u28 28),Z1560,Z1560⟩,(R u121 (R u115 Z2548 115) 121),(R (R Z4485 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5206 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z881,Z6759,Z881,Z881⟩,(R u115 (R u107 Z1805 107) 115),Z3325⟩,⟨⟨(R u7 Z317 7),(R Z5437 u114 114),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R (R Z1100 u30 30) u54 54) u150 150),Z7059,(R (R (R Z1100 u30 30) u54 54) u150 150),(R (R (R Z1100 u30 30) u54 54) u150 150)⟩,(R u71 Z2016 71),Z3642⟩,⟨⟨Z476,(R Z5576 u114 114),Z476,Z476⟩,⟨(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R Z7446 u28 28),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1314 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2320 u46 46) u61 61) u173 173),(R Z4307 u124 124)⟩,⟨⟨Z657,(R Z5725 u48 48),Z657,Z657⟩,⟨Z1594,Z7812,Z1594,Z1594⟩,(R (R (R Z2740 u54 54) u61 61) u181 181),(R Z4580 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z5274 u120 120),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z945 84),(R Z6844 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z1879,Z3384⟩,⟨⟨Z334,(R Z5466 u48 48),Z334,Z334⟩,⟨(R u7 Z1141 7),Z7155,(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2079 u100 100) u120 120),Z3726⟩,⟨⟨(R u76 Z525 76),Z5616,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨(R Z1392 u123 123),(R Z7568 u28 28),(R Z1392 u123 123),(R Z1392 u123 123)⟩,(R u126 (R u110 Z2391 110) 126),Z4356⟩,⟨⟨(R u7 Z714 7),(R (R Z5772 u48 48) u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,Z1640,(R Z2848 u51 51),(R (R Z4661 u48 48) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4956,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z779 u12 12),(R Z5836 u120 120),(R Z779 u12 12),(R Z779 u12 12)⟩,Z1706,(R u57 Z2947 57)⟩,⟨⟨Z247,(R Z5362 u100 100),Z247,Z247⟩,⟨(R u116 (R u84 Z1016 84) 116),Z6918,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,(R (R (R Z1948 u46 46) u54 54) u166 166),Z3469⟩,⟨⟨(R u71 Z370 71),(R Z5507 u120 120),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1209 84),Z7298,(R u84 Z1209 84),(R u84 Z1209 84)⟩,(R Z2186 u122 122),Z4056⟩,⟨⟨(R u76 Z593 76),(R (R Z5669 u100 100) u120 120),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1487,Z7652,Z1487,Z1487⟩,(R u110 Z2482 110),(R Z4447 u114 114)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5033 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z811,Z6716,Z811,Z811⟩,(R Z1760 u100 100),(R (R (R Z3234 u61 61) u64 64) u191 191)⟩,⟨⟨Z298,(R Z5412 u120 120),Z298,Z298⟩,⟨Z1064,Z6985,Z1064,Z1064⟩,(R u7 Z1986 7),Z3524⟩,⟨⟨Z440,(R Z5540 u124 124),Z440,Z440⟩,⟨(R u121 Z1270 121),(R Z7355 u28 28),(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R (R (R Z2264 u12 12) u43 43) u48 48),Z4251⟩,⟨⟨Z628,(R (R Z5697 u100 100) u114 114),Z628,Z628⟩,⟨Z1580,(R Z7759 u28 28),Z1580,Z1580⟩,(R (R (R (R Z2582 u52 52) u54 54) u58 58) u178 178),(R (R Z4506 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5223 u100 100),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z887 u20 20),Z6775,(R Z887 u20 20),(R Z887 u20 20)⟩,Z1822,Z3352⟩,⟨⟨(R u71 Z321 71),(R Z5444 u100 100),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1108,Z7073,Z1108,Z1108⟩,(R u71 Z2022 71),Z3649⟩,⟨⟨(R u76 Z481 76),(R Z5586 u124 124),(R u76 Z481 76),(R u76 Z481 76)⟩,⟨(R Z1338 u122 122),Z7468,(R Z1338 u122 122),(R Z1338 u122 122)⟩,Z2332,Z4316⟩,⟨⟨(R (R (R Z677 u30 30) u46 46) u142 142),(R (R Z5732 u48 48) u114 114),(R (R (R Z677 u30 30) u46 46) u142 142),(R (R (R Z677 u30 30) u46 46) u142 142)⟩,Z1600,Z2757,Z4588⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z5290 u124 124),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z997 84),Z6851,(R u84 Z997 84),(R u84 Z997 84)⟩,Z1898,Z3390⟩,⟨⟨(R u7 Z338 7),Z5472,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1149 7),Z7195,(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u57 Z2100 57),Z3750⟩,⟨⟨(R u76 Z573 76),(R Z5637 u48 48),(R u76 Z573 76),(R u76 Z573 76)⟩,⟨(R u76 Z1423 76),(R Z7589 u28 28),(R u76 Z1423 76),(R u76 Z1423 76)⟩,Z2401,Z4368⟩,⟨⟨(R u7 Z722 7),(R Z5778 u114 114),(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z1655 u94 94) u128 128),(R u115 Z2864 115),(R (R Z4668 u48 48) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4989 u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5841 u48 48) u114 114) u124 124),(R u76 Z785 76),(R u76 Z785 76)⟩,Z1718,(R (R (R (R u121 Z2964 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z270,(R Z5371 u124 124),Z270,Z270⟩,⟨Z1032,Z6925,Z1032,Z1032⟩,Z1954,Z3475⟩,⟨⟨(R u1 Z392 1),(R Z5514 u48 48),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1220 84),Z7314,(R u84 Z1220 84),(R u84 Z1220 84)⟩,(R u107 Z2224 107),Z4071⟩,⟨⟨(R u76 Z597 76),(R (R Z5681 u100 100) u114 114),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R (R Z1497 u94 94) u125 125),Z7705,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,(R u110 Z2491 110),(R Z4469 u100 100)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5043 u114 114),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u65 Z843 65),Z6733,(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z1764 u100 100) u114 114),(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z305 7),(R Z5416 u120 120),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1073,(R Z6995 u28 28),Z1073,Z1073⟩,(R u7 Z1993 7),Z3548⟩,⟨⟨Z459,(R Z5549 u124 124),Z459,Z459⟩,⟨(R u121 Z1277 121),Z7404,(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u107 (R u76 Z2272 76) 107),Z4256⟩,⟨⟨Z646,(R (R Z5706 u100 100) u120 120),Z646,Z646⟩,⟨Z1584,Z7772,Z1584,Z1584⟩,(R u116 (R u115 Z2642 115) 116),(R Z4511 u100 100)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5248 u100 100),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),Z6811,(R u84 Z901 84),(R u84 Z901 84)⟩,Z1829,Z3359⟩,⟨⟨(R u71 Z326 71),(R (R Z5452 u100 100) u124 124),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R (R Z1126 u94 94) u118 118),(R Z7097 u28 28),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2042,Z3670⟩,⟨⟨Z491,(R (R Z5591 u48 48) u100 100),Z491,Z491⟩,⟨Z1358,(R Z7502 u28 28),Z1358,Z1358⟩,(R Z2347 u125 125),(R Z4324 u100 100)⟩,⟨⟨Z683,(R (R Z5750 u120 120) u124 124),Z683,Z683⟩,Z1604,(R (R Z2767 u118 118) u125 125),(R Z4639 u120 120)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),(R (R Z5310 u120 120) u124 124),(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,⟨(R u116 (R u84 Z1003 84) 116),Z6859,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,Z1914,Z3420⟩,⟨⟨(R u7 Z342 7),Z5487,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1167 71),Z7241,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u121 (R u107 Z2123 107) 121),Z3756⟩,⟨⟨(R u76 Z577 76),(R Z5652 u124 124),(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u84 Z1431 84),(R Z7593 u28 28),(R u84 Z1431 84),(R u84 Z1431 84)⟩,(R (R Z2426 u43 43) u48 48),Z4408⟩,⟨⟨(R u71 Z736 71),(R (R Z5786 u120 120) u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u1 Z1663 1),(R u115 Z2869 115),(R Z4692 u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z4724 u120 120) u124 124),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u71 Z746 71),(R (R Z5820 u48 48) u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,(R u65 Z1694 65),(R (R (R Z2902 u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5338 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z6888,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,Z1923,Z3428⟩,⟨⟨(R u71 Z363 71),(R Z5493 u48 48),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1182,Z7272,Z1182,Z1182⟩,(R (R (R Z2159 u46 46) u58 58) u170 170),Z3866⟩,⟨⟨(R u76 Z583 76),(R Z5659 u100 100),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1461,Z7605,Z1461,Z1461⟩,Z2435,Z4420⟩⟩,⟨⟨⟨(R u65 Z25 65),Z5002,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u76 Z797 76),(R (R Z5858 u114 114) u124 124),(R u76 Z797 76),(R u76 Z797 76)⟩,Z1729,(R (R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64) u188 188)⟩,⟨⟨Z290,(R Z5395 u124 124),Z290,Z290⟩,⟨Z1047,Z6939,Z1047,Z1047⟩,Z1963,Z3501⟩,⟨⟨(R u65 Z421 65),(R (R Z5525 u48 48) u100 100),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u57 Z1239 57),(R Z7333 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R (R u107 Z2236 107) u123 123),Z4196⟩,⟨⟨Z605,(R (R Z5689 u48 48) u100 100),Z605,Z605⟩,⟨Z1555,(R Z7742 u28 28),Z1555,Z1555⟩,(R u57 Z2512 57),(R Z4476 u100 100)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5054 u120 120) u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u65 Z856 65),Z6745,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1791 u43 43) u51 51),Z3321⟩,⟨⟨(R u7 Z312 7),(R Z5429 u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1079,Z7017,Z1079,Z1079⟩,(R u71 Z2010 71),Z3633⟩,⟨⟨(R u76 Z469 76),(R (R Z5570 u48 48) u124 124),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),Z7437,(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1310 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2316 u46 46) u61 61) u173 173),(R Z4288 u48 48)⟩,⟨⟨Z652,(R Z5714 u120 120),Z652,Z652⟩,⟨Z1590,Z7799,Z1590,Z1590⟩,(R (R u115 Z2665 115) u123 123),(R Z4562 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z5266 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z940 u20 20) u51 51),(R Z6840 u28 28),(R (R Z940 u20 20) u51 51),(R (R Z940 u20 20) u51 51)⟩,Z1874,Z3378⟩,⟨⟨(R u71 Z331 71),(R Z5462 u124 124),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1135 7),Z7145,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R Z2055 u48 48),Z3694⟩,⟨⟨(R (R Z518 u12 12) u43 43),(R Z5606 u124 124),(R (R Z518 u12 12) u43 43),(R (R Z518 u12 12) u43 43)⟩,⟨(R Z1389 u123 123),Z7534,(R Z1389 u123 123),(R Z1389 u123 123)⟩,(R u126 (R u110 Z2386 110) 126),Z4340⟩,⟨⟨(R u7 Z707 7),Z5767,(R u7 Z707 7),(R u7 Z707 7)⟩,(R (R (R (R Z1629 u28 28) u30 30) u64 64) u160 160),Z2827,Z4648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R Z4935 u124 124),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z758,(R Z5832 u120 120),Z758,Z758⟩,(R u65 Z1701 65),(R u57 Z2941 57)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5356 u48 48) u100 100),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z1013 84),Z6894,(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z1931,Z3445⟩,⟨⟨(R u71 Z367 71),(R Z5504 u124 124),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1202,Z7283,Z1202,Z1202⟩,(R u110 Z2173 110),Z3915⟩,⟨⟨(R u76 Z588 76),(R (R Z5665 u48 48) u100 100),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R (R (R Z1472 u30 30) u61 61) u157 157),(R Z7633 u28 28),(R (R (R Z1472 u30 30) u61 61) u157 157),(R (R (R Z1472 u30 30) u61 61) u157 157)⟩,(R u107 Z2446 107),Z4431⟩⟩,⟨⟨⟨(R u65 Z29 65),(R Z5010 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u76 Z803 76),(R (R Z5872 u120 120) u124 124),(R u76 Z803 76),(R u76 Z803 76)⟩,Z1734,Z3231⟩,⟨⟨Z295,(R (R Z5401 u48 48) u124 124),Z295,Z295⟩,⟨Z1054,Z6964,Z1054,Z1054⟩,Z1977,Z3517⟩,⟨⟨(R u65 Z430 65),(R (R Z5530 u100 100) u124 124),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1248 57),Z7338,(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R (R u107 Z2241 107) u123 123),(R Z4228 u48 48)⟩,⟨⟨Z620,(R (R Z5694 u100 100) u114 114),Z620,Z620⟩,⟨Z1562,(R Z7750 u28 28),Z1562,Z1562⟩,(R u121 Z2550 121),(R (R Z4486 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5210 u100 100),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z882,Z6760,Z882,Z882⟩,(R u115 (R u107 Z1808 107) 115),Z3326⟩,⟨⟨(R u71 Z318 71),Z5439,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R (R Z1101 u30 30) u54 54) u150 150),Z7061,(R (R (R Z1101 u30 30) u54 54) u150 150),(R (R (R Z1101 u30 30) u54 54) u150 150)⟩,(R u71 Z2018 71),Z3644⟩,⟨⟨(R u76 Z478 76),(R Z5581 u120 120),(R u76 Z478 76),(R u76 Z478 76)⟩,⟨Z1322,Z7454,Z1322,Z1322⟩,(R (R Z2321 u61 61) u173 173),(R Z4308 u124 124)⟩,⟨⟨Z663,(R Z5729 u120 120),Z663,Z663⟩,⟨Z1595,Z7823,Z1595,Z1595⟩,(R (R (R Z2741 u54 54) u61 61) u181 181),(R Z4581 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5275 u124 124),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z948 84),(R Z6845 u28 28),(R u84 Z948 84),(R u84 Z948 84)⟩,Z1885,Z3385⟩,⟨⟨(R u7 Z335 7),(R Z5467 u114 114),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1143 7),Z7167,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2081 u100 100) u120 120),Z3727⟩,⟨⟨(R u107 (R u76 Z526 76) 107),(R Z5625 u48 48),(R u107 (R u76 Z526 76) 107),(R u107 (R u76 Z526 76) 107)⟩,⟨(R Z1393 u123 123),(R Z7578 u28 28),(R Z1393 u123 123),(R Z1393 u123 123)⟩,(R u126 (R u110 Z2393 110) 126),(R Z4360 u120 120)⟩,⟨⟨(R u7 Z716 7),(R Z5773 u48 48),(R u7 Z716 7),(R u7 Z716 7)⟩,Z1649,(R Z2850 u51 51),(R (R Z4664 u48 48) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4964 u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R (R Z780 u12 12) u48 48),(R Z5837 u124 124),(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,Z1712,(R u121 Z2961 121)⟩,⟨⟨Z267,Z5363,Z267,Z267⟩,⟨(R u84 Z1017 84),Z6920,(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R (R (R Z1949 u46 46) u54 54) u166 166),Z3470⟩,⟨⟨Z386,(R Z5508 u124 124),Z386,Z386⟩,⟨Z1210,Z7300,Z1210,Z1210⟩,(R u107 Z2217 107),Z4062⟩,⟨⟨(R u76 Z594 76),(R (R Z5670 u100 100) u124 124),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1490,Z7655,Z1490,Z1490⟩,Z2485,(R Z4464 u124 124)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z5034 u124 124),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z814 1),Z6724,(R u1 Z814 1),(R u1 Z814 1)⟩,(R (R Z1761 u100 100) u114 114),(R (R (R Z3235 u61 61) u64 64) u191 191)⟩,⟨⟨(R u7 Z302 7),(R Z5413 u124 124),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z1067,(R Z6992 u28 28),Z1067,Z1067⟩,(R u7 Z1987 7),Z3525⟩,⟨⟨Z446,(R Z5544 u48 48),Z446,Z446⟩,⟨(R u121 Z1271 121),Z7370,(R u121 Z1271 121),(R u121 Z1271 121)⟩,(R (R Z2266 u12 12) u43 43),Z4252⟩,⟨⟨Z631,(R (R Z5702 u100 100) u120 120),Z631,Z631⟩,⟨Z1581,(R Z7760 u28 28),Z1581,Z1581⟩,(R (R (R Z2585 u54 54) u58 58) u178 178),(R (R Z4507 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5233 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z891 84),Z6786,(R u84 Z891 84),(R u84 Z891 84)⟩,Z1823,Z3353⟩,⟨⟨(R u71 Z322 71),(R Z5446 u100 100),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1114,Z7075,Z1114,Z1114⟩,(R u71 Z2023 71),Z3651⟩,⟨⟨(R u76 Z482 76),(R Z5587 u100 100),(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R (R Z1339 u94 94) u122 122),Z7469,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,Z2334,Z4319⟩,⟨⟨Z679,(R (R Z5736 u48 48) u124 124),Z679,Z679⟩,Z1601,Z2758,(R Z4624 u48 48)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z5296 u48 48) u124 124),(R Z163 u12 12),(R Z163 u12 12)⟩,⟨(R u116 (R u84 Z1000 84) 116),Z6852,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,Z1900,Z3412⟩,⟨⟨(R u7 Z339 7),(R Z5481 u48 48),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1158 71),Z7208,(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u57 Z2102 57),Z3752⟩,⟨⟨(R u76 Z574 76),(R (R Z5641 u114 114) u124 124),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨(R u84 Z1425 84),(R Z7590 u28 28),(R u84 Z1425 84),(R u84 Z1425 84)⟩,Z2415,Z4372⟩,⟨⟨(R u7 Z723 7),(R Z5783 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z1656 u94 94) u128 128),Z2865,(R Z4672 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4991 u100 100),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u76 Z790 76),(R (R Z5842 u48 48) u114 114),(R u76 Z790 76),(R u76 Z790 76)⟩,Z1720,(R u57 Z3019 57)⟩,⟨⟨Z271,Z5372,Z271,Z271⟩,⟨Z1038,Z6926,Z1038,Z1038⟩,(R u110 Z1955 110),Z3488⟩,⟨⟨(R u1 Z395 1),(R Z5515 u114 114),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1222,Z7320,Z1222,Z1222⟩,(R u107 Z2226 107),Z4108⟩,⟨⟨(R u76 Z598 76),(R (R Z5684 u100 100) u120 120),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨(R (R Z1498 u94 94) u125 125),Z7708,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,(R u110 Z2495 110),(R Z4471 u100 100)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5045 u114 114) u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z6740,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1765,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u7 Z306 7),(R Z5417 u124 124),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1074,(R Z6996 u28 28),Z1074,Z1074⟩,(R u7 Z1995 7),Z3550⟩,⟨⟨Z460,Z5550,Z460,Z460⟩,⟨(R u121 Z1279 121),(R Z7413 u28 28),(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R u107 (R u76 Z2275 76) 107),Z4259⟩,⟨⟨Z647,(R (R Z5707 u100 100) u124 124),Z647,Z647⟩,⟨Z1585,Z7777,Z1585,Z1585⟩,(R u116 (R u115 Z2645 115) 116),Z4516⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5251 u48 48) u100 100),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),Z6814,(R u84 Z902 84),(R u84 Z902 84)⟩,Z1831,Z3372⟩,⟨⟨(R u71 Z327 71),(R Z5453 u100 100),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1127 u94 94) u118 118),Z7102,(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,Z2046,Z3689⟩,⟨⟨Z493,(R (R Z5592 u100 100) u114 114),Z493,Z493⟩,⟨(R (R Z1363 u28 28) u155 155),Z7505,(R (R Z1363 u28 28) u155 155),(R (R Z1363 u28 28) u155 155)⟩,(R u126 (R u110 Z2377 110) 126),Z4328⟩,⟨⟨Z689,(R Z5761 u48 48),Z689,Z689⟩,Z1605,(R (R Z2769 u118 118) u125 125),(R Z4640 u120 120)⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),(R Z5312 u124 124),(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u116 (R u84 Z1005 84) 116),Z6864,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,Z1919,Z3422⟩,⟨⟨(R u7 Z343 7),(R (R Z5488 u48 48) u114 114),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1169 71),(R Z7249 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R u121 (R u107 Z2125 107) 121),Z3757⟩,⟨⟨(R u76 Z578 76),(R Z5653 u100 100),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨(R u76 Z1432 76),(R Z7594 u28 28),(R u76 Z1432 76),(R u76 Z1432 76)⟩,(R u107 Z2428 107),(R Z4412 u120 120)⟩,⟨⟨(R u71 Z739 71),(R Z5787 u120 120),(R u71 Z739 71),(R u71 Z739 71)⟩,(R u1 Z1666 1),(R Z2875 u120 120),(R Z4713 u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4727 u120 120),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u71 Z748 71),(R (R Z5821 u48 48) u124 124),(R u71 Z748 71),(R u71 Z748 71)⟩,(R u65 Z1695 65),(R (R (R (R Z2904 u52 52) u54 54) u64 64) u184 184)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5350 u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),Z6890,(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z1924,Z3430⟩,⟨⟨(R u71 Z364 71),(R (R Z5497 u114 114) u124 124),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1184,Z7273,Z1184,Z1184⟩,(R (R (R Z2161 u46 46) u58 58) u170 170),Z3868⟩,⟨⟨(R u76 Z584 76),(R (R Z5660 u100 100) u120 120),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R (R (R Z1469 u30 30) u61 61) u157 157),Z7612,(R (R (R Z1469 u30 30) u61 61) u157 157),(R (R (R Z1469 u30 30) u61 61) u157 157)⟩,Z2437,(R Z4421 u100 100)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z5006 u114 114),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z798,(R (R Z5862 u114 114) u124 124),Z798,Z798⟩,Z1730,(R (R (R (R Z3094 u28 28) u58 58) u64 64) u188 188)⟩,⟨⟨Z292,(R (R Z5397 u48 48) u114 114),Z292,Z292⟩,⟨Z1049,Z6941,Z1049,Z1049⟩,(R u110 Z1965 110),Z3503⟩,⟨⟨(R u65 Z422 65),(R (R Z5526 u100 100) u114 114),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u57 Z1242 57),Z7335,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R (R u107 Z2238 107) u123 123),Z4203⟩,⟨⟨Z609,(R (R (R Z5690 u48 48) u100 100) u120 120),Z609,Z609⟩,⟨Z1557,(R Z7743 u28 28),Z1557,Z1557⟩,(R u121 (R u115 Z2544 115) 121),(R Z4482 u100 100)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5056 u124 124),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z864,Z6756,Z864,Z864⟩,(R u107 Z1802 107),Z3322⟩,⟨⟨(R u7 Z314 7),Z5433,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1082,Z7018,Z1082,Z1082⟩,(R u71 Z2012 71),Z3635⟩,⟨⟨(R u76 Z470 76),(R Z5571 u48 48),(R u76 Z470 76),(R u76 Z470 76)⟩,⟨(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R Z7444 u28 28),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154),(R (R (R (R Z1311 u28 28) u30 30) u58 58) u154 154)⟩,(R (R (R Z2318 u46 46) u61 61) u173 173),Z4298⟩,⟨⟨Z653,(R Z5715 u124 124),Z653,Z653⟩,⟨Z1591,Z7800,Z1591,Z1591⟩,Z2719,(R Z4564 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z5270 u48 48),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R (R Z942 u20 20) u51 51),(R Z6841 u28 28),(R (R Z942 u20 20) u51 51),(R (R Z942 u20 20) u51 51)⟩,Z1876,Z3380⟩,⟨⟨(R u71 Z332 71),Z5463,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1137 7),Z7147,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2077 u100 100) u120 120),Z3696⟩,⟨⟨(R u76 Z522 76),(R Z5610 u48 48),(R u76 Z522 76),(R u76 Z522 76)⟩,⟨(R Z1390 u123 123),Z7541,(R Z1390 u123 123),(R Z1390 u123 123)⟩,(R u126 (R u110 Z2388 110) 126),(R Z4344 u48 48)⟩,⟨⟨(R u7 Z710 7),(R (R Z5768 u48 48) u114 114),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R (R (R Z1632 u28 28) u30 30) u64 64) u160 160),Z2828,(R (R Z4651 u48 48) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z4941,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z761,(R Z5833 u124 124),Z761,Z761⟩,(R u65 Z1703 65),(R u57 Z2945 57)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5357 u100 100) u114 114),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z6901,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z1937,Z3446⟩,⟨⟨(R u71 Z368 71),Z5505,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1203 u20 20),Z7287,(R Z1203 u20 20),(R Z1203 u20 20)⟩,Z2177,Z3931⟩,⟨⟨(R u76 Z590 76),(R (R Z5666 u100 100) u114 114),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨Z1484,Z7636,Z1484,Z1484⟩,Z2451,(R Z4443 u48 48)⟩⟩,⟨⟨⟨(R u65 Z30 65),(R Z5015 u114 114),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z804,Z6713,Z804,Z804⟩,Z1737,(R (R (R Z3232 u61 61) u64 64) u191 191)⟩,⟨⟨Z296,(R (R Z5406 u114 114) u124 124),Z296,Z296⟩,⟨Z1056,(R Z6972 u28 28),Z1056,Z1056⟩,(R u7 Z1981 7),Z3519⟩,⟨⟨(R u65 Z431 65),(R Z5535 u48 48),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u121 Z1265 121),Z7346,(R u121 Z1265 121),(R u121 Z1265 121)⟩,Z2242,(R Z4245 u124 124)⟩,⟨⟨Z621,(R (R (R Z5695 u100 100) u114 114) u120 120),Z621,Z621⟩,⟨Z1563,(R Z7751 u28 28),Z1563,Z1563⟩,(R u121 Z2551 121),(R (R Z4487 u48 48) u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5211,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z884,Z6764,Z884,Z884⟩,Z1819,Z3328⟩,⟨⟨(R u71 Z319 71),(R Z5441 u124 124),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R (R (R Z1102 u30 30) u54 54) u150 150),Z7063,(R (R (R Z1102 u30 30) u54 54) u150 150),(R (R (R Z1102 u30 30) u54 54) u150 150)⟩,(R u71 Z2019 71),Z3645⟩,⟨⟨(R u76 Z479 76),(R Z5582 u124 124),(R u76 Z479 76),(R u76 Z479 76)⟩,⟨(R (R Z1336 u94 94) u122 122),Z7461,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,(R u110 Z2323 110),Z4311⟩,⟨⟨(R (R (R Z675 u30 30) u46 46) u142 142),(R Z5730 u124 124),(R (R (R Z675 u30 30) u46 46) u142 142),(R (R (R Z675 u30 30) u46 46) u142 142)⟩,⟨Z1597,Z7824,Z1597,Z1597⟩,(R (R (R Z2743 u54 54) u61 61) u181 181),(R Z4583 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z5276,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u115 (R u84 Z950 84) 115),Z6848,(R u115 (R u84 Z950 84) 115),(R u115 (R u84 Z950 84) 115)⟩,Z1893,Z3386⟩,⟨⟨(R u7 Z336 7),(R Z5470 u120 120),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1145 7),Z7181,(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R (R Z2082 u100 100) u120 120),Z3729⟩,⟨⟨(R u107 (R u76 Z529 76) 107),(R Z5630 u124 124),(R u107 (R u76 Z529 76) 107),(R u107 (R u76 Z529 76) 107)⟩,⟨Z1421,Z7581,Z1421,Z1421⟩,(R u126 (R u110 Z2394 110) 126),(R Z4364 u124 124)⟩,⟨⟨(R u7 Z719 7),(R Z5775 u114 114),(R u7 Z719 7),(R u7 Z719 7)⟩,(R Z1653 u94 94),(R u115 Z2862 115),(R (R Z4666 u48 48) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z4965,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z782 u48 48),(R (R Z5839 u48 48) u114 114),(R Z782 u48 48),(R Z782 u48 48)⟩,Z1714,(R u121 Z2962 121)⟩,⟨⟨Z268,(R Z5366 u48 48),Z268,Z268⟩,⟨Z1023,(R Z6922 u28 28),Z1023,Z1023⟩,(R (R (R Z1950 u46 46) u54 54) u166 166),Z3471⟩,⟨⟨Z387,(R Z5509 u100 100),Z387,Z387⟩,⟨(R u84 Z1213 84),Z7302,(R u84 Z1213 84),(R u84 Z1213 84)⟩,(R u107 Z2220 107),Z4064⟩,⟨⟨(R u76 Z595 76),(R Z5671 u100 100),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R (R Z1495 u94 94) u125 125),Z7668,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2487,Z4467⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z5036 u48 48) u114 114),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u1 Z817 1),Z6727,(R u1 Z817 1),(R u1 Z817 1)⟩,(R (R Z1762 u100 100) u114 114),Z3257⟩,⟨⟨(R u7 Z303 7),Z5414,(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1070,(R Z6993 u28 28),Z1070,Z1070⟩,(R u7 Z1990 7),Z3545⟩,⟨⟨Z447,(R Z5545 u114 114),Z447,Z447⟩,⟨(R u121 Z1274 121),Z7377,(R u121 Z1274 121),(R u121 Z1274 121)⟩,(R (R (R Z2267 u12 12) u43 43) u48 48),Z4254⟩,⟨⟨Z641,(R (R Z5703 u100 100) u124 124),Z641,Z641⟩,⟨Z1582,Z7769,Z1582,Z1582⟩,(R (R (R (R Z2586 u52 52) u54 54) u58 58) u178 178),(R (R Z4508 u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5245 u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u84 Z892 84),Z6799,(R u84 Z892 84),(R u84 Z892 84)⟩,Z1825,Z3355⟩,⟨⟨(R u71 Z324 71),(R (R Z5447 u48 48) u100 100),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R Z1123 u94 94),Z7077,(R Z1123 u94 94),(R Z1123 u94 94)⟩,Z2030,Z3661⟩,⟨⟨Z483,(R Z5588 u100 100),Z483,Z483⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z7491 u28 28),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,Z2336,Z4320⟩,⟨⟨Z680,(R (R Z5741 u114 114) u124 124),Z680,Z680⟩,Z1602,Z2761,(R Z4637 u120 120)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5301 u114 114) u124 124),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u84 Z1001 84),Z6856,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1903,Z3413⟩,⟨⟨(R u7 Z340 7),(R Z5485 u120 120),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1163 71),(R Z7217 u28 28),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 (R u107 Z2112 107) 121),Z3753⟩,⟨⟨(R u76 Z575 76),(R Z5642 u114 114),(R u76 Z575 76),(R u76 Z575 76)⟩,⟨(R u76 Z1426 76),(R Z7591 u28 28),(R u76 Z1426 76),(R u76 Z1426 76)⟩,(R (R Z2423 u43 43) u48 48),Z4391⟩,⟨⟨(R u7 Z725 7),(R Z5784 u124 124),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z1658 u94 94) u128 128),Z2866,(R (R Z4688 u114 114) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4992 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u76 Z791 76),(R (R Z5848 u48 48) u124 124),(R u76 Z791 76),(R u76 Z791 76)⟩,Z1723,(R u57 Z3022 57)⟩,⟨⟨Z285,(R Z5375 u48 48),Z285,Z285⟩,⟨Z1041,Z6927,Z1041,Z1041⟩,Z1957,Z3489⟩,⟨⟨(R u1 Z398 1),(R Z5519 u124 124),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u84 Z1225 84),(R Z7322 u28 28),(R u84 Z1225 84),(R u84 Z1225 84)⟩,(R u107 Z2228 107),(R Z4115 u124 124)⟩,⟨⟨Z599,(R (R Z5685 u100 100) u124 124),Z599,Z599⟩,⟨(R Z1499 u125 125),Z7713,(R Z1499 u125 125),(R Z1499 u125 125)⟩,Z2498,(R Z4473 u100 100)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5046 u114 114),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z6741,(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1787 u43 43),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u7 Z308 7),Z5421,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1075,(R Z6997 u28 28),Z1075,Z1075⟩,(R u7 Z1996 7),Z3551⟩,⟨⟨(R Z461 u12 12),(R Z5563 u120 120),(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 Z1280 121),Z7416,(R u121 Z1280 121),(R u121 Z1280 121)⟩,(R u76 Z2281 76),Z4260⟩,⟨⟨Z649,Z5709,Z649,Z649⟩,⟨Z1586,Z7778,Z1586,Z1586⟩,(R u116 (R u115 Z2649 115) 116),(R Z4542 u120 120)⟩⟩,⟨⟨⟨Z88,(R (R Z5252 u100 100) u114 114),Z88,Z88⟩,⟨(R u84 Z904 84),Z6822,(R u84 Z904 84),(R u84 Z904 84)⟩,Z1833,Z3373⟩,⟨⟨(R u71 Z328 71),(R Z5457 u48 48),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R (R Z1128 u94 94) u118 118),Z7123,(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,(R Z2052 u48 48),Z3690⟩,⟨⟨(R Z514 u12 12),(R Z5594 u100 100),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R (R Z1364 u28 28) u155 155),Z7515,(R (R Z1364 u28 28) u155 155),(R (R Z1364 u28 28) u155 155)⟩,(R u126 (R u110 Z2380 110) 126),Z4330⟩,⟨⟨(R u110 Z693 110),(R Z5762 u114 114),(R u110 Z693 110),(R u110 Z693 110)⟩,Z1606,(R (R Z2770 u118 118) u125 125),(R Z4643 u124 124)⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),(R Z5320 u48 48),(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u116 (R u84 Z1006 84) 116),Z6865,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,Z1920,Z3424⟩,⟨⟨(R u7 Z344 7),(R Z5490 u48 48),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1171 71),(R Z7250 u28 28),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2136,Z3823⟩,⟨⟨(R u76 Z579 76),(R Z5655 u100 100),(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z7596 u28 28),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,(R u107 Z2432 107),(R Z4413 u124 124)⟩,⟨⟨(R u71 Z740 71),(R Z5788 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,(R u1 Z1672 1),Z2888,(R Z4716 u124 124)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23872 ok23872)
