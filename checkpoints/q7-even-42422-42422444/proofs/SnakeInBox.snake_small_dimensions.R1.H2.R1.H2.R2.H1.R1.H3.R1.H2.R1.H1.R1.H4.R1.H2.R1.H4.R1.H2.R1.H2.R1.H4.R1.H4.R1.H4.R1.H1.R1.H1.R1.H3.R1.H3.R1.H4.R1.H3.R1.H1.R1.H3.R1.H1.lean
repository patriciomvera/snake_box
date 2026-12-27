import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1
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
private def s35684 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211591) (lf 7674737338654227218470) (lf 90117)) (node (lf 87046200935750735069642768) (lf 6346382606463792283672) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 12953559213) (lf 9371810780636921724982) (lf 12953559213) (lf 12953559213)) (node (lf 15504007363) (lf 6272613635771236352008) (lf 15504007363) (lf 15504007363))) (node (node (lf 13490069641) (lf 3187075) (lf 13490069641) (lf 13490069641)) (node (lf 15503515811) (lf 1116976278525444120) (lf 15503515811) (lf 15503515811)) (node (lf 15235375299) (lf 8412697187890150195264) (lf 15235375299) (lf 15235375299)) (node (lf 16175177963) (lf 6493929530858903093260) (lf 16175177963) (lf 16175177963))) (node (node (lf 5570207763) (lf 98965106819124) (lf 5570207763) (lf 5570207763)) (node (lf 7449485359) (lf 8486484144393913319452) (lf 7449485359) (lf 7449485359)) (node (lf 1053955576127045770) (lf 125351037157452) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16577781943) (lf 6494019607249497178132) (lf 16577781943) (lf 16577781943))) (node (node (lf 10805780631) (lf 9060483148) (lf 10805780631) (lf 10805780631)) (node (lf 828761849185206420) (lf 9150666019036560490540) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 52232641372183) (lf 9150666044325327929434) (lf 52232641372183) (lf 52232641372183)) (node (lf 3162391) (lf 7674728324857902694426) (lf 3162391) (lf 3162391)))) (node (node (node (lf 1204359) (lf 3408215) (lf 7305766433879904206896) (lf 1204359)) (node (lf 2886000675) (lf 810731500911099928) (lf 2886000675) (lf 2886000675)) (node (lf 12953575599) (lf 100062001283126) (lf 12953575599) (lf 12953575599)) (node (lf 1062975421309026468) (lf 7674593206973476683784) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 81000834017446539126980612) (lf 810731504870522904) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12416589961) (lf 774704902915325980) (lf 12416589961) (lf 12416589961)) (node (lf 56630687899719) (lf 9150620994035402981440) (lf 56630687899719) (lf 56630687899719)) (node (lf 110621361578709332567834670) (lf 7453205258689818394636) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 29139004497941) (lf 900819990092513334) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737416605713) (lf 9371981903129110954012) (lf 35737416605713) (lf 35737416605713)) (node (lf 5302214727) (lf 131948912312396) (lf 5302214727) (lf 5302214727)) (node (lf 1720444884563509310) (lf 6125039690877872898070) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 10537361555) (lf 125353386082390) (lf 10537361555) (lf 10537361555)) (node (lf 101717107859607) (lf 900818887963639860) (lf 101717107859607) (lf 101717107859607)) (node (lf 122610245066955) (lf 1144050653250650208) (lf 122610245066955) (lf 122610245066955)) (node (lf 3211553) (lf 792721502729797664) (lf 3211553) (lf 3211553)))) (node (node (node (lf 2483134469) (lf 3457381) (lf 107764488454212) (lf 2483134469)) (node (lf 55528894341157) (lf 9371810764144247308312) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421873) (lf 8634103147273783115830) (lf 106115691421873) (lf 106115691421873)) (node (lf 135255433986214) (lf 8191210127429340741640) (lf 135255433986214) (lf 135255433986214))) (node (node (lf 1695889) (lf 810733703893778460) (lf 1695889) (lf 1695889)) (node (lf 15772000427) (lf 7379562406379015110684) (lf 15772000427) (lf 15772000427)) (node (lf 1646665) (lf 109957605933128) (lf 1646665) (lf 1646665)) (node (lf 1153054011597390000) (lf 7453340366678639755276) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 12147990677) (lf 900825487650652224) (lf 12147990677) (lf 12147990677)) (node (lf 132503030833297) (lf 9150449846254446313516) (lf 132503030833297) (lf 132503030833297)) (node (lf 53331750395977) (lf 119853210615894) (lf 53331750395977) (lf 53331750395977)) (node (lf 17248952513) (lf 7674593214670058078230) (lf 17248952513) (lf 17248952513))) (node (node (lf 103914386186381) (lf 1080983766665396314) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953526455) (lf 98962489655348) (lf 12953526455) (lf 12953526455)) (node (lf 53332690034775) (lf 5682227753418909384712) (lf 53332690034775) (lf 53332690034775)) (node (lf 3391789) (lf 8191291205416773091360) (lf 3391789) (lf 3391789)))) (node (node (node (lf 188423) (lf 3408241) (lf 7674737355146901635140) (lf 188423)) (node (lf 99517413499013) (lf 1116976278525280280) (lf 99517413499013) (lf 99517413499013)) (node (lf 9445602264933327044768) (lf 8412616123096857378880) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 1621361844068057160) (lf 6051198665889813790732) (lf 1621361844068057160) (lf 1621361844068057160))) (node (node (lf 5436088337) (lf 864785690750451723) (lf 5436088337) (lf 5436088337)) (node (lf 130304007577771) (lf 9371846795140289593372) (lf 130304007577771) (lf 130304007577771)) (node (lf 13490512009) (lf 8486529204579442917448) (lf 13490512009) (lf 13490512009)) (node (lf 2023543) (lf 7231817312605183361044) (lf 2023543) (lf 2023543))) (node (node (lf 819738705199775878) (lf 109960491532360) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12282388627) (lf 1026915279752052780) (lf 12282388627) (lf 12282388627)) (node (lf 6107619411) (lf 1080992560946430038) (lf 6107619411) (lf 6107619411)) (node (lf 3211529) (lf 7674728322658879438870) (lf 3211529) (lf 3211529))) (node (node (lf 6375596055) (lf 139647037456480) (lf 6375596055) (lf 6375596055)) (node (lf 12819341483) (lf 1144013269855109172) (lf 12819341483) (lf 12819341483)) (node (lf 139652943790286) (lf 8191020976244990836744) (lf 139652943790286) (lf 139652943790286)) (node (lf 3424567) (lf 8191237164420267802660) (lf 3424567) (lf 3424567))))) (node (node (node (node (lf 155659) (lf 3342663) (lf 999890384124100646) (lf 155659)) (node (lf 106113677893777) (lf 702645111196188696) (lf 106113677893777) (lf 106113677893777)) (node (lf 12684992669) (lf 8486403093894271664182) (lf 12684992669) (lf 12684992669)) (node (lf 8634112179769926238370) (lf 7231844327605877866504) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 106507) (lf 3383707) (lf 106507) (lf 106507)) (node (lf 127005875298467) (lf 9150611964845915668504) (lf 127005875298467) (lf 127005875298467)) (node (lf 11953832472922519257092) (lf 1026926274868412480) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 16175177901) (lf 7674521151578461880332) (lf 16175177901) (lf 16175177901))) (node (node (lf 10134659219) (lf 981883683873701940) (lf 10134659219) (lf 10134659219)) (node (lf 4228243495) (lf 1035913683048071196) (lf 4228243495) (lf 4228243495)) (node (lf 44535388921925) (lf 136347495612492) (lf 44535388921925) (lf 44535388921925)) (node (lf 17249018103) (lf 891813891221798932) (lf 17249018103) (lf 17249018103))) (node (node (lf 10805780629) (lf 125351037075467) (lf 10805780629) (lf 10805780629)) (node (lf 34638307680279) (lf 8412535051706494795828) (lf 34638307680279) (lf 34638307680279)) (node (lf 12618104422856248573974) (lf 1053967664244621408) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 3293463) (lf 7305649331493499338784) (lf 3293463) (lf 3293463)))) (node (node (node (lf 1335435) (lf 3473755) (lf 8191246178216592326704) (lf 1335435)) (node (lf 11476967587) (lf 9150395792063801491480) (lf 11476967587) (lf 11476967587)) (node (lf 12819292335) (lf 981884780768084022) (lf 12819292335) (lf 12819292335)) (node (lf 7449927719) (lf 7674611221371986198536) (lf 7449927719) (lf 7449927719))) (node (node (lf 702640716170477700) (lf 83571944030232) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 101166211170440) (lf 8043591149838238384156) (lf 101166211170440) (lf 101166211170440)) (node (lf 98531217785703672605851654) (lf 9150666030031676768320) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 110621361574202983892762670) (lf 738667312084975628) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 10268876947) (lf 100061329932299) (lf 10268876947) (lf 10268876947)) (node (lf 11216124826914795126800) (lf 810742496027377708) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 7449731143) (lf 1053967664244621388) (lf 7449731143) (lf 7449731143)) (node (lf 141304358756543) (lf 7674566193072293806102) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 981870491076804746) (lf 131950455947350) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 105015642742935) (lf 9150485879449511854132) (lf 105015642742935) (lf 105015642742935)) (node (lf 122060489244874) (lf 9150639028225121796196) (lf 122060489244874) (lf 122060489244874)) (node (lf 3309861) (lf 936849888300892192) (lf 3309861) (lf 3309861)))) (node (node (node (lf 9463472261) (lf 3342697) (lf 108864000081990) (lf 9463472261)) (node (lf 11611185315) (lf 8412616101106624823320) (lf 11611185315) (lf 11611185315)) (node (lf 106115691323553) (lf 8855473083357955145782) (lf 106115691323553) (lf 106115691323553)) (node (lf 6913040457) (lf 7674728314962298044424) (lf 6913040457) (lf 6913040457))) (node (node (lf 1695879) (lf 85770967285788) (lf 1695879) (lf 1695879)) (node (lf 8633859947400709554314) (lf 864776896805077020) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 1144024264971305032) (lf 5436416071) (lf 5436416071)) (node (lf 974899) (lf 7453376395475658784780) (lf 974899) (lf 974899))) (node (node (lf 47830433718291) (lf 105562176667712) (lf 47830433718291) (lf 47830433718291)) (node (lf 132504104607889) (lf 9371846803936382615596) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750363153) (lf 1080983764853276758) (lf 53331750363153) (lf 53331750363153)) (node (lf 3195139) (lf 7674611229068567592982) (lf 3195139) (lf 3195139))) (node (node (lf 846764701413228692) (lf 125351037239303) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622839) (lf 1116991671688151092) (lf 16711622839) (lf 16711622839)) (node (lf 69825364451415) (lf 6493884492663606050824) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 7231889378995314442276) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1237127) (lf 3359091) (lf 8191291226307494019142) (lf 1237127)) (node (lf 8412526040113556504708) (lf 1026904284635775000) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5033730115) (lf 981890277923455040) (lf 5033730115) (lf 5033730115)) (node (lf 1630363545429098570) (lf 828743704692031500) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 11879456909) (lf 94563100622859) (lf 11879456909) (lf 11879456909)) (node (lf 130304007577741) (lf 1026906483658948636) (lf 130304007577741) (lf 130304007577741)) (node (lf 14027399305) (lf 8634112164368642523208) (lf 14027399305) (lf 14027399305)) (node (lf 8121147447) (lf 6272613642368306118676) (lf 8121147447) (lf 8121147447))) (node (node (lf 18143619768341) (lf 109957605818379) (lf 18143619768341) (lf 18143619768341)) (node (lf 1387137825643986964) (lf 8486484153190006341676) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1794259) (lf 1035947767908532314) (lf 1794259) (lf 1794259)) (node (lf 3326217) (lf 891795196973989910) (lf 3326217) (lf 3326217))) (node (node (lf 53328528793625) (lf 1035953267949748324) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819194011) (lf 9371972909123995729972) (lf 12819194011) (lf 12819194011)) (node (lf 6510223393) (lf 6272568599774962565128) (lf 6510223393) (lf 6510223393)) (node (lf 3244351) (lf 8191291207615796346916) (lf 3244351) (lf 3244351))))) (node (node (node (node (lf 548899) (lf 3244363) (lf 891813892698193962) (lf 548899)) (node (lf 105563922071704) (lf 9371648634557661675544) (lf 105563922071704) (lf 105563922071704)) (node (lf 69823350956087) (lf 100062001201206) (lf 69823350956087) (lf 69823350956087)) (node (lf 1603336999258325028) (lf 8191075019440519381000) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1155211) (lf 3506559) (lf 1155211) (lf 1155211)) (node (lf 12416508069) (lf 9371981900930087698456) (lf 12416508069) (lf 12416508069)) (node (lf 15369543875) (lf 1116998268757999680) (lf 15369543875) (lf 15369543875)) (node (lf 69826572574827) (lf 7453178237092054122508) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10403111059) (lf 1026919680147488820) (lf 10403111059) (lf 10403111059)) (node (lf 11879702695) (lf 1144000075715575836) (lf 11879702695) (lf 11879702695)) (node (lf 42336231399437) (lf 1035947767908483148) (lf 42336231399437) (lf 42336231399437)) (node (lf 2105581) (lf 7674728321559367811092) (lf 2105581) (lf 2105581))) (node (node (lf 10805780617) (lf 131948912148491) (lf 10805780617) (lf 10805780617)) (node (lf 11437512784544503578662) (lf 7379562419573154644020) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 16711753881) (lf 1053968763756265568) (lf 16711753881) (lf 16711753881)) (node (lf 3490073) (lf 7453232291282698944544) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1597603) (lf 3318163) (lf 891817192172601406) (lf 1597603)) (node (lf 12013854883) (lf 7379562404179991855128) (lf 12013854883) (lf 12013854883)) (node (lf 1144019871287656622) (lf 8855419040162426601526) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 56631493189671) (lf 882806691161735176) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 83571944194072) (lf 253969) (lf 253969)) (node (lf 58826892337187) (lf 9150395794262824747036) (lf 58826892337187) (lf 58826892337187)) (node (lf 127007083520195) (lf 109957605851208) (lf 127007083520195) (lf 127007083520195)) (node (lf 62129856716849) (lf 7305703363693911605260) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 86321931657349) (lf 100062001020939) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953460911) (lf 819749695282135084) (lf 12953460911) (lf 12953460911)) (node (lf 14966989007) (lf 1080990361923141708) (lf 14966989007) (lf 14966989007)) (node (lf 1153061708849987774) (lf 6493992586751244533782) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 15944730714125) (lf 119853210615815) (lf 15944730714125) (lf 15944730714125)) (node (lf 9076653869361651925142) (lf 98962489573428) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999919527894007962) (lf 9150639029324633423974) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3260711) (lf 7305793446681575456800) (lf 3260711) (lf 3260711)))) (node (node (node (lf 10000375941) (lf 3457387) (lf 122058139615326) (lf 10000375941)) (node (lf 125905692565667) (lf 9371846792941266337816) (lf 125905692565667) (lf 125905692565667)) (node (lf 106115288670369) (lf 9150639002936354357302) (lf 106115288670369) (lf 106115288670369)) (node (lf 8121098341) (lf 8191246156226359771144) (lf 8121098341) (lf 8121098341))) (node (node (lf 1140957193) (lf 85768349646859) (lf 1140957193) (lf 1140957193)) (node (lf 24741897609229) (lf 9150449837458353291292) (lf 24741897609229) (lf 24741897609229)) (node (lf 44535120437257) (lf 9150566955237920948296) (lf 44535120437257) (lf 44535120437257)) (node (lf 1666396739890462770) (lf 909804097925365772) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 47832446984211) (lf 105562176749632) (lf 47832446984211) (lf 47832446984211)) (node (lf 3557187619) (lf 1026915279751970860) (lf 3557187619) (lf 3557187619)) (node (lf 132505178546321) (lf 128649974775894) (lf 132505178546321) (lf 132505178546321)) (node (lf 3293443) (lf 855785094336987158) (lf 3293443) (lf 3293443))) (node (node (lf 2214846491) (lf 126452897726560) (lf 2214846491) (lf 2214846491)) (node (lf 136902151184565) (lf 8486484157588052852788) (lf 136902151184565) (lf 136902151184565)) (node (lf 69825364418591) (lf 5682263782215928414216) (lf 69825364418591) (lf 69825364418591)) (node (lf 3375413) (lf 7305703376888051138596) (lf 3375413) (lf 3375413)))) (node (node (node (lf 40133852209157) (lf 3539315) (lf 999913473868283984) (lf 40133852209157)) (node (lf 56628540203047) (lf 981868288093667352) (lf 56628540203047) (lf 56628540203047)) (node (lf 13356277955) (lf 1053947873035124800) (lf 13356277955) (lf 13356277955)) (node (lf 130307900334283) (lf 7453151215494289850380) (lf 130307900334283) (lf 130307900334283))) (node (node (lf 14026940553) (lf 1026915279751708679) (lf 14026940553) (lf 14026940553)) (node (lf 8707655931444491223180) (lf 1116978477548535836) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 99739700883462732043010058) (lf 8855491107652069310536) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 7986798679) (lf 7305631310497920057364) (lf 7986798679) (lf 7986798679))) (node (node (lf 1261025489527685140) (lf 1080973870792310856) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 169328347742228) (lf 9371927868729675431980) (lf 169328347742228) (lf 169328347742228)) (node (lf 14698569875) (lf 1144034160576036954) (lf 14698569875) (lf 14698569875)) (node (lf 3211535) (lf 7305631313796454940698) (lf 3211535) (lf 3211535))) (node (node (lf 53328528777241) (lf 1117018059967332363) (lf 53328528777241) (lf 53328528777241)) (node (lf 104466222497946) (lf 9150666023434607001652) (lf 104466222497946) (lf 104466222497946)) (node (lf 7181475939) (lf 7674521149379438624776) (lf 7181475939) (lf 7181475939)) (node (lf 3408193) (lf 855785095410728998) (lf 3408193) (lf 3408193))))) (node (node (node (node (lf 1204357) (lf 3178833) (lf 891813893100847152) (lf 1204357)) (node (lf 2617548835) (lf 774702705234247704) (lf 2617548835) (lf 2617548835)) (node (lf 11732417495893667069982) (lf 1080963973643862070) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 130307497435301) (lf 828752500516749320) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 1155085) (lf 9060401163) (lf 1155085) (lf 1155085)) (node (lf 12416508041) (lf 9372026936926361485336) (lf 12416508041) (lf 12416508041)) (node (lf 15369543813) (lf 8855464081656258527296) (lf 15369543813) (lf 15369543813)) (node (lf 69826438324327) (lf 6493974566855176880140) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 14161240211) (lf 1116991672695062580) (lf 14161240211) (lf 14161240211)) (node (lf 12819226791) (lf 9150611967044938924060) (lf 12819226791) (lf 12819226791)) (node (lf 5436465227) (lf 1144034160575987788) (lf 5436465227) (lf 5436465227)) (node (lf 2089087) (lf 8191291198819703324692) (lf 2089087) (lf 2089087))) (node (node (lf 1269787) (lf 139646433067019) (lf 1269787) (lf 1269787)) (node (lf 101717107957927) (lf 8486367063997741006900) (lf 101717107957927) (lf 101717107957927)) (node (lf 6376087627) (lf 1080992560946430048) (lf 6376087627) (lf 6376087627)) (node (lf 3277083) (lf 7305676353091263610912) (lf 3277083) (lf 3277083)))) (node (node (node (lf 1409359877) (lf 3490145) (lf 891820490707484740) (lf 1409359877)) (node (lf 8338730055520019054755) (lf 864774697781821464) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926223028256) (lf 1053942375477149750) (lf 175926223028256) (lf 175926223028256)) (node (lf 135255434215622) (lf 999900281473581064) (lf 135255434215622) (lf 135255434215622))) (node (node (lf 81605370723245044590002182) (lf 1035911486239457304) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11745468587) (lf 8412535038512355262492) (lf 11745468587) (lf 11745468587)) (node (lf 8486430125394151096454) (lf 1080973869248512072) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141303419117745) (lf 891813890684928012) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 10268876933) (lf 1080963975187660854) (lf 10268876933) (lf 10268876933)) (node (lf 11879686289) (lf 8043645201829859950636) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728646) (lf 1117021358502264908) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 17249067249) (lf 828753600967917590) (lf 17249067249) (lf 17249067249))) (node (node (lf 1946329101) (lf 1026940568519524359) (lf 1946329101) (lf 1946329101)) (node (lf 106115288719541) (lf 1080962874132234292) (lf 106115288719541) (lf 106115288719541)) (node (lf 794701) (lf 9150666053121420951658) (lf 794701) (lf 794701)) (node (lf 3195179) (lf 7674737335355692335136) (lf 3195179) (lf 3195179)))) (node (node (node (lf 13221666949) (lf 3285391) (lf 7674737351848366751806) (lf 13221666949)) (node (lf 15369347237) (lf 1026904284635693080) (lf 15369347237) (lf 15369347237)) (node (lf 7121298999747529801888) (lf 900825483691229248) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 1621361844068073572) (lf 999873891449683976) (lf 1621361844068073572) (lf 1621361844068073572))) (node (node (lf 2214731785) (lf 1035913685262712860) (lf 2214731785) (lf 2214731785)) (node (lf 1351104630041640972) (lf 900805693824106524) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 114912455614661) (lf 1053952271081799752) (lf 114912455614661) (lf 114912455614661)) (node (lf 1859795) (lf 828744804740546580) (lf 1859795) (lf 1859795))) (node (node (lf 84023517546408279781031942) (lf 1116998269764829248) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12148170915) (lf 1116987273641558060) (lf 12148170915) (lf 12148170915)) (node (lf 131955422773392) (lf 1035953265466703958) (lf 131955422773392) (lf 131955422773392)) (node (lf 3514795) (lf 999900282413105174) (lf 3514795) (lf 3514795))) (node (node (lf 2080595991) (lf 131950455947360) (lf 2080595991) (lf 2080595991)) (node (lf 12953526425) (lf 1035926877187604532) (lf 12953526425) (lf 12953526425)) (node (lf 14967062734) (lf 6493920521460625080328) (lf 14967062734) (lf 14967062734)) (node (lf 3506485) (lf 891813892295540772) (lf 3506485) (lf 3506485)))) (node (node (node (lf 9740205143286557491204) (lf 3424633) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10847144912193109417990) (lf 1026904284635856920) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 13624729795) (lf 105559559422016) (lf 13624729795) (lf 13624729795)) (node (lf 129758144512170) (lf 5682272791614206427148) (lf 129758144512170) (lf 129758144512170))) (node (node (lf 7674638256168252833928) (lf 864790093561856052) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1433647) (lf 1026906483659030556) (lf 1433647) (lf 1433647)) (node (lf 129206509461699) (lf 9372026963314640552008) (lf 129206509461699) (lf 129206509461699)) (node (lf 16712130791) (lf 6493992585651732906004) (lf 16712130791) (lf 16712130791))) (node (node (lf 88520954929301) (lf 5771984907) (lf 88520954929301) (lf 88520954929301)) (node (lf 103916265447573) (lf 1116987273641721900) (lf 103916265447573) (lf 103916265447573)) (node (lf 1613973) (lf 9371972930014716657754) (lf 1613973) (lf 1613973)) (node (lf 3326223) (lf 882806692369694746) (lf 3326223) (lf 3326223))) (node (node (lf 53328528744465) (lf 1080992560946429959) (lf 53328528744465) (lf 53328528744465)) (node (lf 1548469) (lf 864791189114060854) (lf 1548469) (lf 1548469)) (node (lf 15772459235) (lf 7231817306008113594376) (lf 15772459235) (lf 15772459235)) (node (lf 3547567) (lf 101166210727974) (lf 3547567) (lf 3547567)))))) (node (node (node (node (node (lf 155653) (lf 3227975) (lf 8191246172719034187814) (lf 155653)) (node (lf 87046201075363972919787536) (lf 6715317487938654404632) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12953559197) (lf 900819986133090358) (lf 12953559197) (lf 12953559197)) (node (lf 15504007331) (lf 6493974564656153624584) (lf 15504007331) (lf 15504007331))) (node (node (lf 13490135177) (lf 3219847) (lf 13490135177) (lf 13490135177)) (node (lf 12282355879) (lf 1143997876692320280) (lf 12282355879) (lf 12282355879)) (node (lf 8338874188302428700867) (lf 8486484164185122619456) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 15906726117) (lf 828744804203675660) (lf 15906726117) (lf 15906726117))) (node (node (lf 1812127763) (lf 98961147199499) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 8855419025868775440412) (lf 3154468903) (lf 3154468903)) (node (lf 1053962173398212746) (lf 126450683002956) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 1144050661371723958) (lf 7674638249566820237332) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 10268893321) (lf 6443073547) (lf 10268893321) (lf 10268893321)) (node (lf 846776247694688404) (lf 7379517383576880857140) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 12618104422856248672326) (lf 9372026973210245202010) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3211543) (lf 7674737332057157451802) (lf 3211543) (lf 3211543)))) (node (node (node (lf 1335431) (lf 3424599) (lf 7305793455477668479024) (lf 1335431)) (node (lf 3422871587) (lf 810731502253277208) (lf 3422871587) (lf 3422871587)) (node (lf 17114341567) (lf 1053942375477067830) (lf 17114341567) (lf 17114341567)) (node (lf 129757741613220) (lf 8191102041038283653128) (lf 129757741613220) (lf 129757741613220))) (node (node (lf 95118293082253) (lf 819738704125280280) (lf 95118293082253) (lf 95118293082253)) (node (lf 828759099600830600) (lf 774704904257503260) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630687883331) (lf 9371981922920320254016) (lf 56630687883331) (lf 56630687883331)) (node (lf 110620845065368920025317422) (lf 7674566187574735667212) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 29138736029701) (lf 100064618446902) (lf 29138736029701) (lf 29138736029701)) (node (lf 62126769446957) (lf 9150638988642703196188) (lf 62126769446957) (lf 62126769446957)) (node (lf 6375989323) (lf 136347495694412) (lf 6375989323) (lf 6375989323)) (node (lf 1720444884026638398) (lf 6493974572352735019030) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 120407060603027) (lf 125351037157387) (lf 120407060603027) (lf 120407060603027)) (node (lf 135802102669479) (lf 8412616116499787612212) (lf 135802102669479) (lf 135802102669479)) (node (lf 122610245066907) (lf 8855473108646722584676) (lf 122610245066907) (lf 122610245066907)) (node (lf 3244321) (lf 855785095008075808) (lf 3244321) (lf 3244321)))) (node (node (node (lf 4630618117) (lf 3539301) (lf 909835988728627270) (lf 4630618117)) (node (lf 55528894275589) (lf 900803493458673688) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691389105) (lf 8855464076158700388406) (lf 106115691389105) (lf 106115691389105)) (node (lf 1108012517094375590) (lf 855758703373565960) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433739) (lf 819740903148535836) (lf 1433739) (lf 1433739)) (node (lf 11745452195) (lf 864776895462899740) (lf 11745452195) (lf 11745452195)) (node (lf 44535120453701) (lf 1026930672914841672) (lf 44535120453701) (lf 44535120453701)) (node (lf 140753663295664) (lf 8191210129628363997196) (lf 140753663295664) (lf 140753663295664))) (node (node (lf 12147925125) (lf 105562176585792) (lf 12147925125) (lf 12147925125)) (node (lf 12953460881) (lf 900814488574951468) (lf 12953460881) (lf 12953460881)) (node (lf 62127843418185) (lf 1026940568519524438) (lf 62127843418185) (lf 62127843418185)) (node (lf 1157564758855909568) (lf 8191102048734865047574) (lf 1157564758855909568) (lf 1157564758855909568))) (node (node (lf 88521223348365) (lf 1117012563415990362) (lf 88521223348365) (lf 88521223348365)) (node (lf 106115288719513) (lf 1026919677798563892) (lf 106115288719513) (lf 106115288719513)) (node (lf 69825498701915) (lf 5903588682303826657288) (lf 69825498701915) (lf 69825498701915)) (node (lf 3440941) (lf 936836690805915680) (lf 3440941) (lf 3440941)))) (node (node (node (lf 319495) (lf 3457393) (lf 7674755369545411149892) (lf 319495)) (node (lf 125906229502117) (lf 1143997876692156440) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445602263833815416992) (lf 9150485886046581620800) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1925227) (lf 6124985642184786214924) (lf 1925227) (lf 1925227))) (node (node (lf 5436219409) (lf 900814492534374444) (lf 5436219409) (lf 5436219409)) (node (lf 95119232770189) (lf 85767678951452) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027399365) (lf 8855464086054305038408) (lf 14027399365) (lf 14027399365)) (node (lf 8523817079) (lf 7305604288900155785236) (lf 8523817079) (lf 8523817079))) (node (node (lf 100065759912070) (lf 109960223178824) (lf 100065759912070) (lf 100065759912070)) (node (lf 1466531) (lf 1080958476085805100) (lf 1466531) (lf 1466531)) (node (lf 5839151171) (lf 1144046255204073558) (lf 5839151171) (lf 5839151171)) (node (lf 3227913) (lf 8191237156723686408214) (lf 3227913) (lf 3227913))) (node (node (lf 6375858207) (lf 139646433230859) (lf 6375858207) (lf 6375858207)) (node (lf 12684976283) (lf 8486529193584326639668) (lf 12684976283) (lf 12684976283)) (node (lf 6510338129) (lf 5903633718300100444168) (lf 6510338129) (lf 6510338129)) (node (lf 3473719) (lf 7674737337554715590692) (lf 3473719) (lf 3473719))))) (node (node (node (node (lf 286731) (lf 3457353) (lf 7231916403891613597738) (lf 286731)) (node (lf 106113677861009) (lf 8412417942723020161048) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564735) (lf 9150485880549023481910) (lf 1564735) (lf 1564735)) (node (lf 1876069) (lf 7305631303900850290696) (lf 1876069) (lf 1876069))) (node (node (lf 221195) (lf 3408255) (lf 221195) (lf 221195)) (node (lf 127005875364007) (lf 9371972893730832941080) (lf 127005875364007) (lf 127005875364007)) (node (lf 11953940559313576148996) (lf 1035933474257371200) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676909) (lf 6272586616372495335436) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 98965106982964) (lf 10403094675) (lf 10403094675)) (node (lf 7449468967) (lf 1053928081825988636) (lf 7449468967) (lf 7449468967)) (node (lf 5436448843) (lf 139646433149004) (lf 5436448843) (lf 5436448843)) (node (lf 16712130745) (lf 936849887495585812) (lf 16712130745) (lf 16712130745))) (node (node (lf 10268876937) (lf 125353654517836) (lf 10268876937) (lf 10268876937)) (node (lf 30239992635415) (lf 8486322028001467220020) (lf 30239992635415) (lf 30239992635415)) (node (lf 2040009) (lf 1080989262411497568) (lf 2040009) (lf 2040009)) (node (lf 3326231) (lf 7674584212968361459744) (lf 3326231) (lf 3326231)))) (node (node (node (lf 1597579) (lf 3490139) (lf 891809490625151024) (lf 1597579)) (node (lf 12013838499) (lf 819738701508034584) (lf 12013838499) (lf 12013838499)) (node (lf 17114325175) (lf 8412697182392592056374) (lf 17114325175) (lf 17114325175)) (node (lf 6912794663) (lf 7674638242969750470664) (lf 6912794663) (lf 6912794663))) (node (node (lf 774698310208405636) (lf 83567984181259) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 101166882275464) (lf 810733701276532764) (lf 101166882275464) (lf 101166882275464)) (node (lf 98531217821735768226848774) (lf 9372026958916594040896) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1974385) (lf 7453232280287582666764) (lf 1974385) (lf 1974385))) (node (node (lf 99516339626131) (lf 981884783385329718) (lf 99516339626131) (lf 99516339626131)) (node (lf 11216124835161333678096) (lf 8043591158634331406380) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 7449862223) (lf 1080989262411497548) (lf 7449862223) (lf 7449862223)) (node (lf 140204310257855) (lf 8191075027137100775446) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 1286173) (lf 136348502523990) (lf 1286173) (lf 1286173)) (node (lf 135802505322647) (lf 9371846808334429126708) (lf 135802505322647) (lf 135802505322647)) (node (lf 122060489244826) (lf 9150666049822886068324) (lf 122060489244826) (lf 122060489244826)) (node (lf 3162407) (lf 999900283084193824) (lf 3162407) (lf 3162407)))) (node (node (node (lf 10000343173) (lf 3359083) (lf 936859785516154954) (lf 10000343173)) (node (lf 12148056227) (lf 8486403077401597247512) (lf 12148056227) (lf 12148056227)) (node (lf 141300197744817) (lf 9150620988537844842550) (lf 141300197744817) (lf 141300197744817)) (node (lf 8121098343) (lf 8191237149027105013768) (lf 8121098343) (lf 8121098343))) (node (node (lf 1695919) (lf 85767007469579) (lf 1695919) (lf 1695919)) (node (lf 1417261) (lf 8412580074508629049372) (lf 1417261) (lf 1417261)) (node (lf 44535120453641) (lf 981894676372734024) (lf 44535120453641) (lf 44535120453641)) (node (lf 811091) (lf 7674737324360576057356) (lf 811091) (lf 811091))) (node (node (lf 30238650343447) (lf 981890280943468608) (lf 30238650343447) (lf 30238650343447)) (node (lf 8855301943827497320592) (lf 94563771973676) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 101553901283135817486237712) (lf 1117012562409111638) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 3227907) (lf 828759098526138390) (lf 3227907) (lf 3227907))) (node (node (lf 846764701413228684) (lf 125353386082400) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 136901614297241) (lf 1144013269855027252) (lf 136901614297241) (lf 136901614297241)) (node (lf 69825364451407) (lf 7231754255613330292744) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 7305676355290286866468) (lf 3244337) (lf 3244337)))) (node (node (node (lf 1368199) (lf 3391859) (lf 936857581526843462) (lf 1368199)) (node (lf 1368103) (lf 1035911484024733720) (lf 1368103) (lf 1368103)) (node (lf 5570601027) (lf 105559559340096) (lf 5570601027) (lf 5570601027)) (node (lf 1630363545429098538) (lf 7010429357724455305228) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 14026940557) (lf 94567328743468) (lf 14026940557) (lf 14026940557)) (node (lf 130303739076749) (lf 1035913683047907356) (lf 130303739076749) (lf 130303739076749)) (node (lf 936859236700815496) (lf 8855473093253559795784) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 8523800679) (lf 6493974571253223391252) (lf 8523800679) (lf 8523800679))) (node (node (lf 13745439023113) (lf 109960491696200) (lf 13745439023113) (lf 13745439023113)) (node (lf 169328347856932) (lf 8634058105779951190060) (lf 169328347856932) (lf 169328347856932)) (node (lf 1728707) (lf 1053962166686449754) (lf 1728707) (lf 1728707)) (node (lf 3178765) (lf 7674755344256643710998) (lf 3178765) (lf 3178765))) (node (node (lf 53330676293663) (lf 1080989262411497479) (lf 53330676293663) (lf 53330676293663)) (node (lf 12013887643) (lf 8855473082258443518004) (lf 12013887643) (lf 12013887643)) (node (lf 1585320401457250336) (lf 6493929528659879837704) (lf 1585320401457250336) (lf 1585320401457250336)) (node (lf 3309887) (lf 7305703377987562766374) (lf 3309887) (lf 3309887))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3260747) (lf 999900283755282474) (lf 77978150488493595035746308)) (node (lf 105563922071696) (lf 7084324427007554584600) (lf 105563922071696) (lf 105563922071696)) (node (lf 69823350956079) (lf 1026920777310109750) (lf 69823350956079) (lf 69823350956079)) (node (lf 130307497681093) (lf 720650714552205320) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 1269899) (lf 3539327) (lf 1269899) (lf 1269899)) (node (lf 11208532105) (lf 8855491081263790243864) (lf 11208532105) (lf 11208532105)) (node (lf 15369576645) (lf 1144019866924875840) (lf 15369576645) (lf 15369576645)) (node (lf 62129856929871) (lf 7674539165976971395084) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 12013723795) (lf 1035926879402246196) (lf 12013723795) (lf 12013723795)) (node (lf 12819243183) (lf 8486529180390187106332) (lf 12819243183) (lf 12819243183)) (node (lf 5167996941) (lf 1053962166686400588) (lf 5167996941) (lf 5167996941)) (node (lf 2105533) (lf 7674737328758622568468) (lf 2105533) (lf 2105533))) (node (node (lf 12416458905) (lf 136348502523980) (lf 12416458905) (lf 12416458905)) (node (lf 11437512784544503578646) (lf 864790089602433076) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16644636824) (lf 1080990361923141728) (lf 16644636824) (lf 16644636824)) (node (lf 3162395) (lf 7674593220167616217120) (lf 3162395) (lf 3162395)))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 936853188446388286) (lf 7158066364012550996100)) (node (lf 15235080355) (lf 864774696439644184) (lf 15235080355) (lf 15235080355)) (node (lf 1581121) (lf 9150566945342316298294) (lf 1581121) (lf 1581121)) (node (lf 61029808136231) (lf 891813890416492552) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 647185) (lf 83569326358539) (lf 647185) (lf 647185)) (node (lf 10994466657705893576714) (lf 7379517370382741323804) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 127007486189767) (lf 1026930672914759752) (lf 127007486189767) (lf 127007486189767)) (node (lf 7583965233) (lf 792710507613519884) (lf 7583965233) (lf 7583965233))) (node (node (lf 99516339658901) (lf 100064887046198) (lf 99516339658901) (lf 99516339658901)) (node (lf 16174686383) (lf 8043600165833586163756) (lf 16174686383) (lf 16174686383)) (node (lf 13893198023) (lf 1117019159478976588) (lf 13893198023) (lf 13893198023)) (node (lf 140754602934462) (lf 828752501456273430) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 18143888187405) (lf 119855827910746) (lf 18143888187405) (lf 18143888187405)) (node (lf 9076626847213796245654) (lf 1026919677798481972) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 794715) (lf 9150666050922397696102) (lf 794715) (lf 794715)) (node (lf 3309863) (lf 7674728328156437577760) (lf 3309863) (lf 3309863)))) (node (node (node (lf 11074117765) (lf 3162479) (lf 7305793463174249873470) (lf 11074117765)) (node (lf 125906229436579) (lf 83568655695896) (lf 125906229436579) (lf 125906229436579)) (node (lf 141300197695665) (lf 9150666024534118629430) (lf 141300197695665) (lf 141300197695665)) (node (lf 7584129097) (lf 891787500392595464) (lf 7584129097) (lf 7584129097))) (node (node (lf 2214731789) (lf 85771235885084) (lf 2214731789) (lf 2214731789)) (node (lf 26941055082509) (lf 9371810766343270563868) (lf 26941055082509) (lf 26941055082509)) (node (lf 4899512329) (lf 9371927884122838220872) (lf 4899512329) (lf 4899512329)) (node (lf 2023651) (lf 5903633724897170210836) (lf 2023651) (lf 2023651))) (node (node (lf 47832447049751) (lf 105559559241739) (lf 47832447049751) (lf 47832447049751)) (node (lf 3557187603) (lf 1035922479140929580) (lf 3557187603) (lf 3557187603)) (node (lf 131955422773448) (lf 131948912312406) (lf 131955422773448) (lf 131955422773448)) (node (lf 3318163) (lf 882806692101259286) (lf 3318163) (lf 3318163))) (node (node (lf 2214846487) (lf 126450683084811) (lf 2214846487) (lf 2214846487)) (node (lf 12416622745) (lf 8855419039062914973748) (lf 12416622745) (lf 12416622745)) (node (lf 105784551419033653416149022) (lf 5903624711100845686792) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3391797) (lf 7674638258362913259556) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9739988966106397196292) (lf 3252619) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 10846928735012479320070) (lf 8486484142194890063896) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 13624713411) (lf 1080969471202000960) (lf 13624713411) (lf 13624713411)) (node (lf 130307900137643) (lf 7674512144379207122956) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 11879587985) (lf 1080958476085460999) (lf 11879587985) (lf 11879587985)) (node (lf 8707709976289488486540) (lf 1144000075715411996) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 99740291179273090748661770) (lf 9150639012831959007304) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7986798647) (lf 7674566191972782178324) (lf 7986798647) (lf 7986798647))) (node (node (lf 1261021641035644936) (lf 1117002667811340360) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 101716973740197) (lf 1035922479141093420) (lf 101716973740197) (lf 101716973740197)) (node (lf 1728709) (lf 8486529214475047567450) (lf 1728709) (lf 1728709)) (node (lf 3244303) (lf 7674566195271317061658) (lf 3244303) (lf 3244303))) (node (node (lf 53328528777233) (lf 1080990363466727526) (lf 53328528777233) (lf 53328528777233)) (node (lf 103366039781530) (lf 9372026952319524274228) (lf 103366039781530) (lf 103366039781530)) (node (lf 7181492323) (lf 8191029983444245594120) (lf 7181492323) (lf 7181492323)) (node (lf 3440961) (lf 891813892429758502) (lf 3440961) (lf 3440961))))) (node (node (node (node (lf 1335429) (lf 3244369) (lf 936849889374634032) (lf 1335429)) (node (lf 2885984291) (lf 8412490000317058220056) (lf 2885984291) (lf 2885984291)) (node (lf 11732696719620923834398) (lf 1116992771199696950) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 129757741859012) (lf 8191093033839028895752) (lf 129757741859012) (lf 129757741859012))) (node (node (lf 42334217805837) (lf 9060483083) (lf 42334217805837) (lf 42334217805837)) (node (lf 12416589989) (lf 9372062965723380514840) (lf 12416589989) (lf 12416589989)) (node (lf 1026930679425286276) (lf 9150611986836148224064) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 69826438324303) (lf 828750301761896460) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 7748434236364146507923) (lf 1144013270459334708) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855780697969082534) (lf 9371972895929856196636) (lf 855780697969082534) (lf 855780697969082534)) (node (lf 5436465223) (lf 125351037239372) (lf 5436465223) (lf 5436465223)) (node (lf 69826438225983) (lf 936830093736149012) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10404098780955983101962) (lf 119855827861590) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 105015777091751) (lf 8855301945472603127860) (lf 105015777091751) (lf 105015777091751)) (node (lf 6107586635) (lf 1117021358502264928) (lf 6107586635) (lf 6107586635)) (node (lf 3293467) (lf 828759099197227040) (lf 3293467) (lf 3293467)))) (node (node (node (lf 2483101701) (lf 3514795) (lf 909834889216999492) (lf 2483101701)) (node (lf 1351717) (lf 8412580072309605793816) (lf 1351717) (lf 1351717)) (node (lf 1441187619047604256) (lf 1080963973644025910) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 135255434215590) (lf 101164197462024) (lf 135255434215590) (lf 135255434215590))) (node (node (lf 1187979) (lf 1080947482513244184) (lf 1187979) (lf 1187979)) (node (lf 129204361732267) (lf 8486322014807327686684) (lf 129204361732267) (lf 129204361732267)) (node (lf 1035937878814244998) (lf 1117002666804346952) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 140753663525072) (lf 909828289194442764) (lf 140753663525072) (lf 140753663525072))) (node (node (lf 12147957909) (lf 1080963973643681803) (lf 12147957909) (lf 12147957909)) (node (lf 16174686381) (lf 864785692898099244) (lf 16174686381) (lf 16174686381)) (node (lf 1712209) (lf 1117024657037197388) (lf 1712209) (lf 1712209)) (node (lf 17249067201) (lf 7010510428015306260502) (lf 17249067201) (lf 17249067201))) (node (node (lf 88521223397525) (lf 1026940568519524363) (lf 88521223397525) (lf 88521223397525)) (node (lf 12416639157) (lf 1116991671688069172) (lf 12416639157) (lf 12416639157)) (node (lf 794653) (lf 9372063010803357253738) (lf 794653) (lf 794653)) (node (lf 3244331) (lf 8191246169420499304480) (lf 3244331) (lf 3244331)))) (node (node (node (lf 13221798021) (lf 3309935) (lf 8191246185913173721150) (lf 13221798021)) (node (lf 12148056197) (lf 1035911484024651800) (lf 12148056197) (lf 12148056197)) (node (lf 9445602264933595545776) (lf 900825484362317888) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 1621357445350457416) (lf 5534689831825006821388) (lf 1621357445350457416) (lf 1621357445350457416))) (node (node (lf 3288473609) (lf 1080949681536499740) (lf 3288473609) (lf 3288473609)) (node (lf 1351106279510409228) (lf 8486403079600620503068) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 13490512069) (lf 1080973869248675912) (lf 13490512069) (lf 13490512069)) (node (lf 1859763) (lf 7674521155976508391444) (lf 1859763) (lf 1859763))) (node (node (lf 100615582834835) (lf 1144019867529101376) (lf 100615582834835) (lf 100615582834835)) (node (lf 12148170899) (lf 1144008871808434220) (lf 12148170899) (lf 12148170899)) (node (lf 1080978823360086160) (lf 1080989262411497558) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3547567) (lf 101165136986134) (lf 3547567) (lf 3547567))) (node (node (lf 4228112411) (lf 131948912312331) (lf 4228112411) (lf 4228112411)) (node (lf 16711688377) (lf 1053941275965521972) (lf 16711688377) (lf 16711688377)) (node (lf 17047478490) (lf 828743704423596040) (lf 17047478490) (lf 17047478490)) (node (lf 3522869) (lf 999900283352629284) (lf 3522869) (lf 3522869)))) (node (node (node (lf 9740205143287027277830) (lf 3449251) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 88859811120685952352403462) (lf 1035911484024815640) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 14161600707) (lf 1026926274868330560) (lf 14161600707) (lf 14161600707)) (node (lf 129758144315562) (lf 5903633720499123699724) (lf 129758144315562) (lf 129758144315562))) (node (node (lf 1204243) (lf 864790088797028363) (lf 1204243) (lf 1204243)) (node (lf 3288719403) (lf 1080949679992782876) (lf 3288719403) (lf 3288719403)) (node (lf 129207314800843) (lf 9372062992111659581512) (lf 129207314800843) (lf 129207314800843)) (node (lf 16712130743) (lf 7674584206371291693076) (lf 16712130743) (lf 16712130743))) (node (node (lf 84122774184073) (lf 119855827861580) (lf 84122774184073) (lf 84122774184073)) (node (lf 101716973625493) (lf 1144008871808598060) (lf 101716973625493) (lf 101716973625493)) (node (lf 14094467220) (lf 8634112174264247173210) (lf 14094467220) (lf 14094467220)) (node (lf 3178773) (lf 891813891624452122) (lf 3178773) (lf 3178773))) (node (node (lf 53330676293657) (lf 1117024658043895920) (lf 53330676293657) (lf 53330676293657)) (node (lf 1548461) (lf 864791189785149494) (lf 1548461) (lf 1548461)) (node (lf 15369789635) (lf 7674539163777948139528) (lf 15369789635) (lf 15369789635)) (node (lf 3195205) (lf 7305766428382346068006) (lf 3195205) (lf 3195205)))))) (node (node (node (node (node (lf 286725) (lf 3260743) (lf 909818391576526886) (lf 286725)) (node (lf 88521223381137) (lf 702645109854011416) (lf 88521223381137) (lf 88521223381137)) (node (lf 12685058221) (lf 900819987475267638) (lf 12685058221) (lf 12685058221)) (node (lf 15772442819) (lf 828750301493461000) (lf 15772442819) (lf 15772442819))) (node (node (lf 7379382255801213173892) (lf 3416479) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 15503581351) (lf 8486529178191163850776) (lf 15503581351) (lf 15503581351)) (node (lf 1613893) (lf 8855419045659984740416) (lf 1613893) (lf 1613893)) (node (lf 15906726061) (lf 7231799293808627335180) (lf 15906726061) (lf 15906726061))) (node (node (lf 5570224147) (lf 98965375254580) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 9150566931048665137180) (lf 4228243499) (lf 4228243499)) (node (lf 1053962173196812426) (lf 128649974693964) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 2039929) (lf 855785094202769428) (lf 2039929) (lf 2039929))) (node (node (lf 12416393367) (lf 9328918604) (lf 12416393367) (lf 12416393367)) (node (lf 846777897163456660) (lf 819754093328646196) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 12618104422856248672278) (lf 9372063002007264231514) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3227927) (lf 6272631663363885400096) (lf 3227927) (lf 3227927)))) (node (node (node (lf 1597575) (lf 3490135) (lf 8191237171017337569328) (lf 1597575)) (node (lf 6644097059) (lf 8412526029114077249560) (lf 6644097059) (lf 6644097059)) (node (lf 140200686117047) (lf 1116992771199778870) (lf 140200686117047) (lf 140200686117047)) (node (lf 1892455) (lf 747672312316477448) (lf 1892455) (lf 1892455))) (node (node (lf 95118293049477) (lf 864774700399067160) (lf 95118293049477) (lf 95118293049477)) (node (lf 101166882275492) (lf 7379508363183486566428) (lf 101166882275492) (lf 101166882275492)) (node (lf 56630687948871) (lf 8855491103254022799424) (lf 56630687948871) (lf 56630687948871)) (node (lf 110621361578709332567638062) (lf 8191075021639542636556) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 10182728842672787832836) (lf 100060658843659) (lf 10182728842672787832836) (lf 10182728842672787832836)) (node (lf 62126769446929) (lf 9150666010240467468316) (lf 62126769446929) (lf 62126769446929)) (node (lf 7449731147) (lf 139646433230924) (lf 7449731147) (lf 7449731147)) (node (lf 14093884494345342271550) (lf 828750302432985110) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 14698127515) (lf 125353654517846) (lf 14698127515) (lf 14698127515)) (node (lf 105015642841239) (lf 8486403092794760036404) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610245001371) (lf 9150621013826612281444) (lf 122610245001371) (lf 122610245001371)) (node (lf 3277089) (lf 882806692772347936) (lf 3277089) (lf 3277089)))) (node (node (node (lf 2483200005) (lf 3178857) (lf 936857586492899398) (lf 2483200005)) (node (lf 10773132750418740527108) (lf 8043681219631762702360) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 106115691389089) (lf 9150611981338590085174) (lf 106115691389089) (lf 106115691389089)) (node (lf 7584145509) (lf 7305793433487435923464) (lf 7584145509) (lf 7584145509))) (node (node (lf 1695883) (lf 864776899422322716) (lf 1695883) (lf 1695883)) (node (lf 15772016811) (lf 864776896133988380) (lf 15772016811) (lf 15772016811)) (node (lf 4899528773) (lf 1035937872303800392) (lf 4899528773) (lf 4899528773)) (node (lf 1153054011597390000) (lf 7305793435686459179020) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 6641530511650192507012) (lf 105558217064459) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16174817457) (lf 900814489917128748) (lf 16174817457) (lf 16174817457)) (node (lf 62128917192781) (lf 1035947767908483158) (lf 62128917192781) (lf 62128917192781)) (node (lf 3162371) (lf 747680008897871894) (lf 3162371) (lf 3162371))) (node (node (lf 103914654638221) (lf 1117012563684425818) (lf 103914654638221) (lf 103914654638221)) (node (lf 136902151184567) (lf 1035926877187522612) (lf 136902151184567) (lf 136902151184567)) (node (lf 69825498701911) (lf 6051162634893771505672) (lf 69825498701911) (lf 69825498701911)) (node (lf 3457325) (lf 6272640672762163413028) (lf 3457325) (lf 3457325)))) (node (node (node (lf 581639) (lf 3482023) (lf 8191291225207982391364) (lf 581639)) (node (lf 125905692565637) (lf 981868287690981400) (lf 125905692565637) (lf 125905692565637)) (node (lf 1597507) (lf 9371846814931498893376) (lf 1597507) (lf 1597507)) (node (lf 61030076801099) (lf 6272559594774731063308) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 9731940489) (lf 94563100622855) (lf 9731940489) (lf 9731940489)) (node (lf 130303739125901) (lf 981870486714155036) (lf 130303739125901) (lf 130303739125901)) (node (lf 114912455598217) (lf 9150611991234194735176) (lf 114912455598217) (lf 114912455598217)) (node (lf 8121147495) (lf 6051252713483388846100) (lf 8121147495) (lf 8121147495))) (node (node (lf 100065692762246) (lf 981894678989979720) (lf 100065692762246) (lf 100065692762246)) (node (lf 1466515) (lf 981879283209945132) (lf 1466515) (lf 1466515)) (node (lf 5839151123) (lf 1144050653250650198) (lf 5839151123) (lf 5839151123)) (node (lf 3260681) (lf 7674737329858134196246) (lf 3260681) (lf 3260681))) (node (node (lf 86441664369572614550798358) (lf 139647305891936) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12819259563) (lf 8855464075059188760628) (lf 12819259563) (lf 12819259563)) (node (lf 6510338081) (lf 6051207670890045292552) (lf 6510338081) (lf 6510338081)) (node (lf 3522871) (lf 8191246171619522560036) (lf 3522871) (lf 3522871))))) (node (node (node (node (lf 548875) (lf 3162443) (lf 7305703380186586021930) (lf 548875)) (node (lf 864779649611399312) (lf 8486204919017992585240) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 35738356211759) (lf 9371846809433940754486) (lf 35738356211759) (lf 35738356211759)) (node (lf 6778806309) (lf 7453205256490795139080) (lf 6778806309) (lf 6778806309))) (node (node (lf 352267) (lf 3441023) (lf 352267) (lf 352267)) (node (lf 8486322024707295297670) (lf 8855473066865280729112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13490495683) (lf 1053947873035288640) (lf 13490495683) (lf 13490495683)) (node (lf 1080994218402152620) (lf 7231817308207136849932) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 12013707411) (lf 98962489376779) (lf 12013707411) (lf 12013707411)) (node (lf 7449600047) (lf 1080949679992864796) (lf 7449600047) (lf 7449600047)) (node (lf 44535388921869) (lf 119853210615884) (lf 44535388921869) (lf 44535388921869)) (node (lf 17249018041) (lf 999900282278887444) (lf 17249018041) (lf 17249018041))) (node (node (lf 12416393365) (lf 126450682920971) (lf 12416393365) (lf 12416393365)) (node (lf 34638307581975) (lf 8855256909476329340980) (lf 34638307581975) (lf 34638307581975)) (node (lf 1646745) (lf 1117018059967332448) (lf 1646745) (lf 1646745)) (node (lf 3408153) (lf 828753601639006240) (lf 3408153) (lf 3408153)))) (node (node (node (lf 1335443) (lf 3162463) (lf 8191291214212866113584) (lf 1335443)) (node (lf 15235063971) (lf 8412535036313332006936) (lf 15235063971) (lf 15235063971)) (node (lf 17114325167) (lf 8486484158687564480566) (lf 17114325167) (lf 17114325167)) (node (lf 61029808365639) (lf 8191147077034557440008) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 774704907479523466) (lf 83571944112152) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 101166882259080) (lf 8412526031313100505116) (lf 101166882259080) (lf 101166882259080)) (node (lf 98531217821735768159698950) (lf 109956934762568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 7584211025) (lf 7305676342096147333132) (lf 7584211025) (lf 7584211025))) (node (node (lf 10537312403) (lf 981884780365135883) (lf 10537312403) (lf 10537312403)) (node (lf 11879702701) (lf 810742497369554988) (lf 11879702701) (lf 11879702701)) (node (lf 14027448523) (lf 1117018059967332428) (lf 14027448523) (lf 14027448523)) (node (lf 140754603131102) (lf 720658411133599766) (lf 140754603131102) (lf 140754603131102))) (node (node (lf 18143888236565) (lf 139647037456470) (lf 18143888236565) (lf 18143888236565)) (node (lf 7010591510958326464662) (lf 98961818484788) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 122060489179290) (lf 9372026978707803340900) (lf 122060489179290) (lf 122060489179290)) (node (lf 3211559) (lf 101165808074784) (lf 3211559) (lf 3211559)))) (node (node (node (lf 11074084997) (lf 3391851) (lf 999913478834339920) (lf 11074084997)) (node (lf 15369281699) (lf 8855337958876459368472) (lf 15369281699) (lf 15369281699)) (node (lf 141300197744801) (lf 9371981917422762115126) (lf 141300197744801) (lf 141300197744801)) (node (lf 7584145481) (lf 7453376393276635529224) (lf 7584145481) (lf 7584145481))) (node (node (lf 927837190414745734) (lf 85770967367708) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 26941055131685) (lf 8486367050803601473564) (lf 26941055131685) (lf 26941055131685)) (node (lf 4899528713) (lf 8486484168583169130568) (lf 4899528713) (lf 4899528713)) (node (lf 811059) (lf 8191246158425383026700) (lf 811059) (lf 811059))) (node (node (lf 47830836387863) (lf 981890277923356683) (lf 47830836387863) (lf 47830836387863)) (node (lf 1466419) (lf 981879282807177260) (lf 1466419) (lf 1466419)) (node (lf 101553901350691461298454544) (lf 125351037239382) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3252619) (lf 7453277321781414592534) (lf 3252619) (lf 3252619))) (node (node (lf 846763051944411276) (lf 125351037239307) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 12953526453) (lf 981883681256456244) (lf 12953526453) (lf 12953526453)) (node (lf 69825364451359) (lf 7453115184498247565320) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 7674611236765148987428) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1630343) (lf 3424627) (lf 999907976310145094) (lf 1630343)) (node (lf 30239724199971) (lf 1080947480969527320) (lf 30239724199971) (lf 30239724199971)) (node (lf 5033746499) (lf 1026926274868248640) (lf 5033746499) (lf 5033746499)) (node (lf 1630363545428901930) (lf 7231790286609372577804) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 10805715081) (lf 981879286095626284) (lf 10805715081) (lf 10805715081)) (node (lf 6936768500368374268044) (lf 1053928081825824796) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1663051) (lf 9150620998433449492552) (lf 1663051) (lf 1663051)) (node (lf 8523800663) (lf 828750302298767380) (lf 8523800663) (lf 8523800663))) (node (node (lf 18143619768329) (lf 1026930675263766600) (lf 18143619768329) (lf 18143619768329)) (node (lf 169328347856916) (lf 8855419034664868462636) (lf 169328347856916) (lf 169328347856916)) (node (lf 1728659) (lf 1080983764853325914) (lf 1728659) (lf 1728659)) (node (lf 3195149) (lf 8191264178321450680342) (lf 3195149) (lf 3195149))) (node (node (lf 18143888220177) (lf 1080989263955099748) (lf 18143888220177) (lf 18143888220177)) (node (lf 104466222563498) (lf 9150620987438333214772) (lf 104466222563498) (lf 104466222563498)) (node (lf 1859683) (lf 828744803935240200) (lf 1859683) (lf 1859683)) (node (lf 3350935) (lf 7453277330577507614758) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 7674737340853250474026) (lf 1106053)) (node (lf 105563922038928) (lf 774702703892070424) (lf 105563922038928) (lf 105563922038928)) (node (lf 69823350956063) (lf 1035927976699068470) (lf 69823350956063) (lf 69823350956063)) (node (lf 130307497681061) (lf 6272631650169745866760) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 1400971) (lf 109960223064075) (lf 1400971) (lf 1400971)) (node (lf 12416589991) (lf 9150638986443679940632) (lf 12416589991) (lf 12416589991)) (node (lf 13490495621) (lf 8486529200181396406336) (lf 13490495621) (lf 13490495621)) (node (lf 69826572574823) (lf 6051252709085342334988) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 14161207443) (lf 1053941277911760948) (lf 14161207443) (lf 14161207443)) (node (lf 11745452199) (lf 8634103132980131954716) (lf 11745452199) (lf 11745452199)) (node (lf 44535388872717) (lf 1080983764853276748) (lf 44535388872717) (lf 44535388872717)) (node (lf 1941693) (lf 8191246162823429537812) (lf 1941693) (lf 1941693))) (node (node (lf 12416393353) (lf 136347495530507) (lf 12416393353) (lf 12416393353)) (node (lf 11437512780695877238806) (lf 864790090944610356) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1794139) (lf 1117019159478976608) (lf 1794139) (lf 1794139)) (node (lf 3195163) (lf 8191102054232423186464) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1089541) (lf 3375457) (lf 999903583229689918) (lf 1089541)) (node (lf 12013887651) (lf 864774697110732824) (lf 12013887651) (lf 12013887651)) (node (lf 35738356162593) (lf 1026920777310273590) (lf 35738356162593) (lf 35738356162593)) (node (lf 127008828350631) (lf 909828288926007304) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 647199) (lf 1026904286984699928) (lf 647199) (lf 647199)) (node (lf 90068884478223274941366282) (lf 819740899189112860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007486173379) (lf 1035937872303718472) (lf 127007486173379) (lf 127007486173379)) (node (lf 1657386792661942320) (lf 855785093665898508) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 10537345173) (lf 1026920777309929483) (lf 10537345173) (lf 10537345173)) (node (lf 132504104607919) (lf 819749696624312364) (lf 132504104607919) (lf 132504104607919)) (node (lf 14966972619) (lf 1144040757645852748) (lf 14966972619) (lf 14966972619)) (node (lf 140204243140798) (lf 7674584207470803320854) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 2214830101) (lf 119853210615819) (lf 2214830101) (lf 2214830101)) (node (lf 9076653869361651826838) (lf 1035926877187440692) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 745549) (lf 9372026979807314968678) (lf 745549) (lf 745549)) (node (lf 3326247) (lf 8191237162221244547104) (lf 3326247) (lf 3326247)))) (node (node (node (lf 13221601413) (lf 3244399) (lf 7674728344649111994430) (lf 13221601413)) (node (lf 12148121765) (lf 981868287690899480) (lf 12148121765) (lf 12148121765)) (node (lf 141300197695649) (lf 9372026953419035902006) (lf 141300197695649) (lf 141300197695649)) (node (lf 8121000009) (lf 7674755336560062316552) (lf 8121000009) (lf 8121000009))) (node (node (lf 3288473613) (lf 1026906486007955484) (lf 3288473613) (lf 3288473613)) (node (lf 1351106279510458404) (lf 900805692481929244) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 5436416009) (lf 1026930672914923592) (lf 5436416009) (lf 5436416009)) (node (lf 2023635) (lf 6124994653782087483412) (lf 2023635) (lf 2023635))) (node (node (lf 84022336846697872777953286) (lf 1026926274868150283) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12282405043) (lf 1053936877918847020) (lf 12282405043) (lf 12282405043)) (node (lf 114912791167120) (lf 136347495694422) (lf 114912791167120) (lf 114912791167120)) (node (lf 3449251) (lf 891813891356016662) (lf 3449251) (lf 3449251))) (node (node (lf 4228128799) (lf 128649974775819) (lf 4228128799) (lf 4228128799)) (node (lf 16711622837) (lf 9371927873127721943092) (lf 16711622837) (lf 16711622837)) (node (lf 105785658228184424664121374) (lf 6051198663690790535176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3424565) (lf 8191147092427720228900) (lf 3424565) (lf 3424565)))) (node (node (node (lf 79791760533807327459983364) (lf 3375481) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 10847144907794593103878) (lf 9150566928849641881624) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 14161584323) (lf 1116998268757835840) (lf 14161584323) (lf 14161584323)) (node (lf 129207851638955) (lf 8191020978444014092300) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 14027071633) (lf 1116987274648551468) (lf 14027071633) (lf 14027071633)) (node (lf 8707709974640019669132) (lf 981870486714236956) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 99740291233317385788735498) (lf 9371999941716876279880) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7986667575) (lf 8191075026037589147668) (lf 7986667575) (lf 7986667575))) (node (node (lf 1261025489527685128) (lf 1144024265575612488) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 101716973740181) (lf 1053936877919010860) (lf 101716973740181) (lf 101716973740181)) (node (lf 1728661) (lf 8855464095949909688410) (lf 1728661) (lf 1728661)) (node (lf 3260687) (lf 828752501724708890) (lf 3260687) (lf 3260687))) (node (node (lf 53330676293661) (lf 1117019160485757030) (lf 53330676293661) (lf 53330676293661)) (node (lf 104465551409306) (lf 9372062981116543303732) (lf 104465551409306) (lf 104465551409306)) (node (lf 7181459523) (lf 5903651732698609958920) (lf 7181459523) (lf 7181459523)) (node (lf 3473729) (lf 936849888703545382) (lf 3473729) (lf 3473729))))) (node (node (node (node (lf 1597573) (lf 3342673) (lf 999900284157935664) (lf 1597573)) (node (lf 3422855203) (lf 8855211858086892765208) (lf 3422855203) (lf 3422855203)) (node (lf 11732696719070564040734) (lf 1144014369366573110) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 129757741858980) (lf 828753600028393480) (lf 129757741858980) (lf 129757741858980))) (node (node (lf 80999653353768227677749252) (lf 136348502523915) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11879620745) (lf 7084324429206577840156) (lf 11879620745) (lf 11879620745)) (node (lf 1630279) (lf 9371972915721065496640) (lf 1630279) (lf 1630279)) (node (lf 69826438291535) (lf 7231844329804901122060) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1220629) (lf 864791193073483830) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 8855473069064303984668) (lf 1450033) (lf 1450033)) (node (lf 6376005711) (lf 126450683084876) (lf 6376005711) (lf 6376005711)) (node (lf 1720444884563640414) (lf 6272586621870053474326) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 85232590831888008332066826) (lf 9060483158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105015777091735) (lf 900818886621462580) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1117024657037197408) (lf 52232909840411) (lf 52232909840411)) (node (lf 3490079) (lf 7305703374689027883040) (lf 3490079) (lf 3490079)))) (node (node (node (lf 4630585349) (lf 3391845) (lf 936856486981271620) (lf 4630585349)) (node (lf 55528894275619) (lf 8486367048604578218008) (lf 55528894275619) (lf 55528894275619)) (node (lf 175926222913568) (lf 1116992771199860790) (lf 175926222913568) (lf 175926222913568)) (node (lf 127008761233574) (lf 7305766411889671651336) (lf 127008761233574) (lf 127008761233574))) (node (node (lf 1187975) (lf 1116976279532273688) (lf 1187975) (lf 1187975)) (node (lf 11611234467) (lf 8855256896282189807644) (lf 11611234467) (lf 11611234467)) (node (lf 1035941177416278150) (lf 1144024264971223112) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 140753663525040) (lf 936849886958714892) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 99516339626117) (lf 1116992772206690358) (lf 99516339626117) (lf 99516339626117)) (node (lf 106114751766673) (lf 8412580083304722071596) (lf 106114751766673) (lf 106114751766673)) (node (lf 53331750412361) (lf 1144046255204073548) (lf 53331750412361) (lf 53331750412361)) (node (lf 17249018097) (lf 7231871356900223533078) (lf 17249018097) (lf 17249018097))) (node (node (lf 88521223397517) (lf 1035947770123173978) (lf 88521223397517) (lf 88521223397517)) (node (lf 101717107974297) (lf 1144013269854945332) (lf 101717107974297) (lf 101717107974297)) (node (lf 630813) (lf 9372063014101892137072) (lf 630813) (lf 630813)) (node (lf 3260715) (lf 891800694532128800) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1105927) (lf 3342703) (lf 891817187206545470) (lf 1105927)) (node (lf 15369412773) (lf 1053925882802569240) (lf 15369412773) (lf 15369412773)) (node (lf 9445602264933595545760) (lf 8043681241621995257920) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 1621361843396968520) (lf 5682263784414951669772) (lf 1621361843396968520) (lf 1621361843396968520))) (node (node (lf 5435957257) (lf 1116978478555529244) (lf 5435957257) (lf 5435957257)) (node (lf 97318390292645) (lf 8855337961075482624028) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027399367) (lf 1117002666804510792) (lf 14027399367) (lf 14027399367)) (node (lf 1728691) (lf 8191029990041315360788) (lf 1728691) (lf 1728691))) (node (node (lf 819738705199775878) (lf 109960223096904) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1499315) (lf 981879282807259180) (lf 1499315) (lf 1499315)) (node (lf 131955422724240) (lf 1144039658134208598) (lf 131955422724240) (lf 131955422724240)) (node (lf 3383707) (lf 8191210135125922136086) (lf 3383707) (lf 3383707))) (node (node (lf 6375596059) (lf 136348502524000) (lf 6375596059) (lf 6375596059)) (node (lf 16711622809) (lf 1080962874132398132) (lf 16711622809) (lf 16711622809)) (node (lf 139652943790286) (lf 7305577260705321746440) (lf 139652943790286) (lf 139652943790286)) (node (lf 3359031) (lf 101166076510244) (lf 3359031) (lf 3359031)))) (node (node (node (lf 10268778629) (lf 3506553) (lf 10268778629) (lf 10268778629)) (node (lf 11745419427) (lf 1053925882802733080) (lf 11745419427) (lf 11745419427)) (node (lf 15235342531) (lf 1116998268757917760) (lf 15235342531) (lf 15235342531)) (node (lf 1062978719843958954) (lf 6051207673089068548108) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1543675923) (lf 900818890580885556) (lf 1543675923) (lf 1543675923)) (node (lf 3288719399) (lf 1144000075715493916) (lf 3288719399) (lf 3288719399)) (node (lf 129207314768067) (lf 119852807929932) (lf 129207314768067) (lf 129207314768067)) (node (lf 17114783975) (lf 7674593213570546450452) (lf 17114783975) (lf 17114783975))) (node (node (lf 10268893333) (lf 119852807847947) (lf 10268893333) (lf 10268893333)) (node (lf 846777897163571364) (lf 9150611975841031946284) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 52232641470487) (lf 8855473103149164445786) (lf 52232641470487) (lf 52232641470487)) (node (lf 3195157) (lf 936849887898239002) (lf 3195157) (lf 3195157))) (node (node (lf 53330676293649) (lf 1117024657037197323) (lf 53330676293649) (lf 53330676293649)) (node (lf 1548445) (lf 8412580088802280210486) (lf 1548445) (lf 1548445)) (node (lf 15369789603) (lf 6051252706886319079432) (lf 15369789603) (lf 15369789603)) (node (lf 3227973) (lf 8191210143922015158310) (lf 3227973) (lf 3227973)))))) (node (node (node (node (node (lf 548869) (lf 3293511) (lf 8191291208715307974694) (lf 548869)) (node (lf 106113677893785) (lf 702645110525100056) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685058205) (lf 8412616117599299239990) (lf 12685058205) (lf 12685058205)) (node (lf 15772442787) (lf 7010483398720960593928) (lf 15772442787) (lf 15772442787))) (node (node (lf 1138699) (lf 3359103) (lf 1138699) (lf 1138699)) (node (lf 15503646887) (lf 8855464059666025971736) (lf 15503646887) (lf 15503646887)) (node (lf 55530505183301) (lf 9150566950839874437184) (lf 55530505183301) (lf 55530505183301)) (node (lf 16175177957) (lf 7453160222693544607756) (lf 16175177957) (lf 16175177957))) (node (node (lf 5570256915) (lf 98965106901044) (lf 5570256915) (lf 5570256915)) (node (lf 7449468971) (lf 1026906483659112476) (lf 7449468971) (lf 7449468971)) (node (lf 8634058124478159274122) (lf 131948912230476) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 25233924214) (lf 882806691967041556) (lf 25233924214) (lf 25233924214))) (node (node (lf 88520954912905) (lf 125351037075463) (lf 88520954912905) (lf 88520954912905)) (node (lf 1499191) (lf 819754094670823476) (lf 1499191) (lf 1499191)) (node (lf 12618104419007622332438) (lf 1035953265466703968) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3277079) (lf 6493992592248802672672) (lf 3277079) (lf 3277079)))) (node (node (node (lf 1204363) (lf 3391835) (lf 7674737344151785357360) (lf 1204363)) (node (lf 11208532131) (lf 8486313005409049673752) (lf 11208532131) (lf 11208532131)) (node (lf 140200686117039) (lf 1144014369366655030) (lf 140200686117039) (lf 140200686117039)) (node (lf 7449927751) (lf 6494019600652427411464) (lf 7449927751) (lf 7449927751))) (node (node (lf 6346382602072256233604) (lf 900803497418096664) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 96768164659336) (lf 810733699934355484) (lf 96768164659336) (lf 96768164659336)) (node (lf 98530627489893313900199942) (lf 9150639008433912496192) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 110621361578709332299202606) (lf 7305649320498383061004) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 10182836931262867980292) (lf 100064618528822) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 11215908654132681342992) (lf 9372062967922403770396) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 6375989319) (lf 1035953265466703948) (lf 6375989319) (lf 6375989319)) (node (lf 141304358953183) (lf 7305631311597431685142) (lf 141304358953183) (lf 141304358953183))) (node (node (lf 14698111123) (lf 126452897726550) (lf 14698111123) (lf 14698111123)) (node (lf 100617327796375) (lf 8855337974269622157364) (lf 100617327796375) (lf 100617327796375)) (node (lf 120410684874907) (lf 9371981942711529554020) (lf 120410684874907) (lf 120410684874907)) (node (lf 3195173) (lf 891813892027105312) (lf 3195173) (lf 3195173)))) (node (node (node (lf 4630683653) (lf 3309929) (lf 999907981276201030) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 900803494800850968) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 141300197744825) (lf 9371972910223507357750) (lf 141300197744825) (lf 141300197744825)) (node (lf 8121016421) (lf 7453367386077380771848) (lf 8121016421) (lf 8121016421))) (node (node (lf 1433735) (lf 900805696441352220) (lf 1433735) (lf 1433735)) (node (lf 15771984035) (lf 8043645193033766928412) (lf 15771984035) (lf 15771984035)) (node (lf 40136939708425) (lf 1080973869248593992) (lf 40136939708425) (lf 40136939708425)) (node (lf 974947) (lf 8191237151226128269324) (lf 974947) (lf 974947))) (node (node (lf 1237015) (lf 105562445021248) (lf 1237015) (lf 1237015)) (node (lf 16174686353) (lf 9150485875051465343020) (lf 16174686353) (lf 16174686353)) (node (lf 62128917192777) (lf 1053962166686400598) (lf 62128917192777) (lf 62128917192777)) (node (lf 3187075) (lf 6494019608349008805910) (lf 3187075) (lf 3187075))) (node (node (lf 720662262378037388) (lf 1144034161180262490) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 12416639129) (lf 1080962874132316212) (lf 12416639129) (lf 12416639129)) (node (lf 69825498701855) (lf 6272523563778688778248) (lf 69825498701855) (lf 69825498701855)) (node (lf 3178801) (lf 7010528450110397169700) (lf 3178801) (lf 3178801)))) (node (node (node (lf 1122439) (lf 3539313) (lf 909835983762571334) (lf 1122439)) (node (lf 125906229436549) (lf 83569326866456) (lf 125906229436549) (lf 125906229436549)) (node (lf 4765294659) (lf 105558888251456) (lf 4765294659) (lf 4765294659)) (node (lf 61030076604459) (lf 6493920523659648335884) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 10805715085) (lf 94567060308012) (lf 10805715085) (lf 10805715085)) (node (lf 97318390243469) (lf 85768350040092) (lf 97318390243469) (lf 97318390243469)) (node (lf 13490495625) (lf 9371972920119112007752) (lf 13490495625) (lf 13490495625)) (node (lf 8121147479) (lf 6125039689778361270292) (lf 8121147479) (lf 8121147479))) (node (node (lf 1253401) (lf 109960223260744) (lf 1253401) (lf 1253401)) (node (lf 1482805) (lf 8412697176895033917484) (lf 1482805) (lf 1482805)) (node (lf 6107586627) (lf 1026940568519573594) (lf 6107586627) (lf 6107586627)) (node (lf 3293449) (lf 8191246163922941165590) (lf 3293449) (lf 3293449))) (node (node (lf 1318945) (lf 1035953267681312868) (lf 1318945) (lf 1318945)) (node (lf 12819259547) (lf 9150611980239078457396) (lf 12819259547) (lf 12819259547)) (node (lf 53332689952801) (lf 6124994647185017716744) (lf 53332689952801) (lf 53332689952801)) (node (lf 3162431) (lf 8191264186018032074788) (lf 3162431) (lf 3162431))))) (node (node (node (node (lf 286739) (lf 3195211) (lf 7674638261661448142890) (lf 286739)) (node (lf 88521156264080) (lf 8855139800492854706200) (lf 88521156264080) (lf 88521156264080)) (node (lf 35738356211743) (lf 981884780365316150) (lf 35738356211743) (lf 35738356211743)) (node (lf 6778560549) (lf 7674566185375712411656) (lf 6778560549) (lf 6778560549))) (node (node (lf 614411) (lf 3473791) (lf 614411) (lf 614411)) (node (lf 11879637157) (lf 9150620972045170425880) (lf 11879637157) (lf 11879637157)) (node (lf 125907571876035) (lf 1080969471202164800) (lf 125907571876035) (lf 125907571876035)) (node (lf 62129856929895) (lf 7305604284502109274124) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 14161191059) (lf 98965375418420) (lf 14161191059) (lf 14161191059)) (node (lf 11879702699) (lf 1116978477548699676) (lf 11879702699) (lf 11879702699)) (node (lf 5167996997) (lf 1026940568519524428) (lf 5167996997) (lf 5167996997)) (node (lf 140754200477880) (lf 101165002768404) (lf 140754200477880) (lf 140754200477880))) (node (node (lf 101715631349897) (lf 128649974611979) (lf 101715631349897) (lf 101715631349897)) (node (lf 11437260579116744491030) (lf 9150404814656219037748) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 2039961) (lf 1144039658134208608) (lf 2039961) (lf 2039961)) (node (lf 3424537) (lf 7305658338692754096160) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1597587) (lf 3277151) (lf 882809992917844030) (lf 1597587)) (node (lf 11476983971) (lf 8486322012608304431128) (lf 11476983971) (lf 11476983971)) (node (lf 140200551833775) (lf 8634058111277509328950) (lf 140200551833775) (lf 140200551833775)) (node (lf 61029808365607) (lf 855785093397463048) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 774704907278172292) (lf 981868290710913048) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1400875) (lf 8486313007608072929308) (lf 1400875) (lf 1400875)) (node (lf 113812943986883) (lf 981894675969966152) (lf 113812943986883) (lf 113812943986883)) (node (lf 7584210993) (lf 7453250294686092181516) (lf 7584210993) (lf 7584210993))) (node (node (lf 12147925139) (lf 100064618610742) (lf 12147925139) (lf 12147925139)) (node (lf 132503030849709) (lf 9150395803058917769260) (lf 132503030849709) (lf 132503030849709)) (node (lf 14027448519) (lf 1144039658134208588) (lf 14027448519) (lf 14027448519)) (node (lf 140754603131070) (lf 6272631657866327261206) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 18143888236557) (lf 139646433148939) (lf 18143888236557) (lf 18143888236557)) (node (lf 9076653869361651925158) (lf 981883680853688372) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 120410617757850) (lf 9372063007504822370404) (lf 120410617757850) (lf 120410617757850)) (node (lf 3227943) (lf 8191210140623480274976) (lf 3227943) (lf 3227943)))) (node (node (node (lf 13221568645) (lf 3441003) (lf 114361558220880) (lf 13221568645)) (node (lf 99517413499043) (lf 9150485864056349065240) (lf 99517413499043) (lf 99517413499043)) (node (lf 106115557171377) (lf 8855491097756464660534) (lf 106115557171377) (lf 106115557171377)) (node (lf 8121016393) (lf 7674737322161552801800) (lf 8121016393) (lf 8121016393))) (node (node (lf 1187857) (lf 85770967449628) (lf 1187857) (lf 1187857)) (node (lf 26941055131661) (lf 8855301932278463594524) (lf 26941055131661) (lf 26941055131661)) (node (lf 5436416069) (lf 8855419050058031251528) (lf 5436416069) (lf 5436416069)) (node (lf 679987) (lf 8191264172823892541452) (lf 679987) (lf 679987))) (node (node (lf 47832447000599) (lf 981890281211904064) (lf 47832447000599) (lf 47832447000599)) (node (lf 3691421747) (lf 94564443062316) (lf 3691421747) (lf 3691421747)) (node (lf 132505178595529) (lf 126450683084886) (lf 132505178595529) (lf 132505178595529)) (node (lf 3260675) (lf 8191147084731138834454) (lf 3260675) (lf 3260675))) (node (node (lf 846764701413179532) (lf 125353654517856) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 106115288703129) (lf 8412697181293080428596) (lf 106115288703129) (lf 106115288703129)) (node (lf 69825364418639) (lf 7674476113383164837896) (lf 69825364418639) (lf 69825364418639)) (node (lf 3326257) (lf 7231916400593078714404) (lf 3326257) (lf 3326257)))) (node (node (node (lf 1122313) (lf 3506547) (lf 999910175333400650) (lf 1122313)) (node (lf 56628540137507) (lf 1143997876692238360) (lf 56628540137507) (lf 56628540137507)) (node (lf 6644359235) (lf 1035933474257207360) (lf 6644359235) (lf 6644359235)) (node (lf 1630361895557480490) (lf 7305577262904345001996) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 11879456905) (lf 94564442800139) (lf 11879456905) (lf 11879456905)) (node (lf 8707709976289488486564) (lf 1080949679992700956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 58829979623499) (lf 9371981927318366765128) (lf 58829979623499) (lf 58829979623499)) (node (lf 8523800631) (lf 7231844334202947633172) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143619751945) (lf 1035937874518523976) (lf 18143619751945) (lf 18143619751945)) (node (lf 1387137825643986964) (lf 9150566939844758159404) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 14698569923) (lf 1117012562409160794) (lf 14698569923) (lf 14698569923)) (node (lf 3162383) (lf 7231844337501482516506) (lf 3162383) (lf 3162383))) (node (node (lf 35736342732825) (lf 1117018060974129252) (lf 35736342732825) (lf 35736342732825)) (node (lf 104466222563482) (lf 9371981916323250487348) (lf 104466222563482) (lf 104466222563482)) (node (lf 6913040483) (lf 7305586267904576503816) (lf 6913040483) (lf 6913040483)) (node (lf 3375425) (lf 792724801264680998) (lf 3375425) (lf 3375425))))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 8191291210914331230250) (lf 1138821)) (node (lf 1335331) (lf 8043555118842196099096) (lf 1335331) (lf 1335331)) (node (lf 69823216672815) (lf 1053942375476985910) (lf 69823216672815) (lf 69823216672815)) (node (lf 125909316706469) (lf 6493992579054663139336) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1663115) (lf 9060319243) (lf 1663115) (lf 1663115)) (node (lf 11879637129) (lf 9150666008041444212760) (lf 11879637129) (lf 11879637129)) (node (lf 125907571875973) (lf 8634103152771341254720) (lf 125907571875973) (lf 125907571875973)) (node (lf 69826572574767) (lf 6272613637970259607564) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 12013756563) (lf 1080962875676033076) (lf 12013756563) (lf 12013756563)) (node (lf 12819226795) (lf 8855464061865049227292) (lf 12819226795) (lf 12819226795)) (node (lf 1695823) (lf 1117012562409111628) (lf 1695823) (lf 1695823)) (node (lf 17181802684) (lf 7674755343157132083220) (lf 17181802684) (lf 17181802684))) (node (node (lf 6789122479188201341064) (lf 139647037456460) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 11437512784544503480342) (lf 8412580087702768582708) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 6376087635) (lf 1144040757645852768) (lf 6376087635) (lf 6376087635)) (node (lf 3244315) (lf 6494019613846566944800) (lf 3244315) (lf 3244315)))) (node (node (node (lf 872488965) (lf 3408225) (lf 104465953570878) (lf 872488965)) (node (lf 15235113123) (lf 8043645190834743672856) (lf 15235113123) (lf 15235113123)) (node (lf 175926223028272) (lf 1035927976699232310) (lf 175926223028272) (lf 175926223028272)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 647215) (lf 1026904287253135384) (lf 647215) (lf 647215)) (node (lf 10994736874783047434250) (lf 819740900531290140) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 927851487757353094) (lf 1053952271081635912) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 132507057660081) (lf 882806691430170636) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 99516071190661) (lf 1035927978913873974) (lf 99516071190661) (lf 99516071190661)) (node (lf 12953460909) (lf 864785691555921964) (lf 12953460909) (lf 12953460909)) (node (lf 14966972615) (lf 1080992560946430028) (lf 14966972615) (lf 14966972615)) (node (lf 17249067257) (lf 6494001593950499291158) (lf 17249067257) (lf 17249067257))) (node (node (lf 2214830093) (lf 119856096346202) (lf 2214830093) (lf 2214830093)) (node (lf 9076653868811560468630) (lf 1053941275965358132) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 745501) (lf 9372063008604333998182) (lf 745501) (lf 745501)) (node (lf 3162411) (lf 7453376406470775062560) (lf 3162411) (lf 3162411)))) (node (node (node (lf 11074183301) (lf 3260783) (lf 8191237178713918963774) (lf 11074183301)) (node (lf 11611185285) (lf 83569326784536) (lf 11611185285) (lf 11611185285)) (node (lf 141300197630113) (lf 9372062982216054931510) (lf 141300197630113) (lf 141300197630113)) (node (lf 8121098313) (lf 8191291192222633558024) (lf 8121098313) (lf 8121098313))) (node (node (lf 5435957261) (lf 1026906483658555403) (lf 5435957261) (lf 5435957261)) (node (lf 1351106279510458380) (lf 8043681221830785957916) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12101424440460528091144) (lf 1035937872303882312) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 2023603) (lf 6493929535256949604372) (lf 2023603) (lf 2023603))) (node (node (lf 84023517438318590189256710) (lf 1035933476472012864) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1482931) (lf 1080958476085723180) (lf 1482931) (lf 1482931)) (node (lf 1080978823360086160) (lf 139646433230934) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 3482023) (lf 936849887629803542) (lf 3482023) (lf 3482023))) (node (node (lf 6375612447) (lf 128652189450336) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 1026919677798645812) (lf 136901614280857) (lf 136901614280857)) (node (lf 140202699612367) (lf 6272559592575707807752) (lf 140202699612367) (lf 140202699612367)) (node (lf 3473717) (lf 855785095276511268) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9740205138888510980100) (lf 3408249) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 10847144912192639614982) (lf 9371927857734559154200) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 15235326147) (lf 1144019866924712000) (lf 15235326147) (lf 15235326147)) (node (lf 129758144512202) (lf 666609718046916620) (lf 129758144512202) (lf 129758144512202))) (node (node (lf 14027202705) (lf 819754097288069172) (lf 14027202705) (lf 14027202705)) (node (lf 8707709976289488437388) (lf 85768350122012) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 120410416439491) (lf 9150666034429723279432) (lf 120410416439491) (lf 120410416439491)) (node (lf 17114800375) (lf 6272631656766815633428) (lf 17114800375) (lf 17114800375))) (node (node (lf 1261025489527668744) (lf 9060401228) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 99517816152213) (lf 1080958476085887020) (lf 99517816152213) (lf 99517816152213)) (node (lf 14161584277) (lf 9150612001129799385178) (lf 14161584277) (lf 14161584277)) (node (lf 3293455) (lf 7453250302382673575962) (lf 3293455) (lf 3293455))) (node (node (lf 35736342700049) (lf 1144040758250029158) (lf 35736342700049) (lf 35736342700049)) (node (lf 1581245) (lf 7379562420672666271798) (lf 1581245) (lf 1581245)) (node (lf 15504023779) (lf 828747002958528520) (lf 15504023779) (lf 15504023779)) (node (lf 3522881) (lf 999900283486847014) (lf 3522881) (lf 3522881))))) (node (node (node (node (lf 1138823) (lf 3359063) (lf 101166881816624) (lf 1138823)) (node (lf 6644080675) (lf 7379508360984463310872) (lf 6644080675) (lf 6644080675)) (node (lf 12953575607) (lf 981884780365398070) (lf 12953575607) (lf 12953575607)) (node (lf 125909249589412) (lf 7305658325498614562824) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 81000833945388945089052676) (lf 702645113813434392) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12416491657) (lf 7379472334386467536924) (lf 12416491657) (lf 12416491657)) (node (lf 47833655337027) (lf 8855473088855513284672) (lf 47833655337027) (lf 47833655337027)) (node (lf 69826438291503) (lf 7305631306099873546252) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 29138736029715) (lf 864791188308672523) (lf 29138736029715) (lf 29138736029715)) (node (lf 35737416622125) (lf 9150620974244193681436) (lf 35737416622125) (lf 35737416622125)) (node (lf 7449747535) (lf 128649974775884) (lf 7449747535) (lf 7449747535)) (node (lf 1720444884563640382) (lf 6051252714582900473878) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 10404368998033136959498) (lf 6443155467) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 135802505339063) (lf 900818887292551220) (lf 135802505339063) (lf 135802505339063)) (node (lf 12765570287405265141786) (lf 1144046255204073568) (lf 12765570287405265141786) (lf 12765570287405265141786)) (node (lf 3178785) (lf 7674638256163890004000) (lf 3178785) (lf 3178785)))) (node (node (node (lf 1409392645) (lf 3424613) (lf 999906881764573252) (lf 1409392645)) (node (lf 29140078338053) (lf 8855301930079440338968) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691421881) (lf 1144014369366736950) (lf 106115691421881) (lf 106115691421881)) (node (lf 1108012517094375590) (lf 7674701293364533772296) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1433745) (lf 1143997877296545816) (lf 1433745) (lf 1433745)) (node (lf 129204227498147) (lf 9150404801462079504412) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 981894675970048072) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 132506990543024) (lf 999900281742016524) (lf 132506990543024) (lf 132506990543024))) (node (node (lf 10537312389) (lf 1144014369970962486) (lf 10537312389) (lf 10537312389)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 62128917192783) (lf 1144050653250650188) (lf 62128917192783) (lf 62128917192783)) (node (lf 17249018049) (lf 7305658333195195957270) (lf 17249018049) (lf 17249018049))) (node (node (lf 86322065875085) (lf 1053962168632688730) (lf 86322065875085) (lf 86322065875085)) (node (lf 136901614297269) (lf 981883680853770292) (lf 136901614297269) (lf 136901614297269)) (node (lf 1826911) (lf 5460866824533992112136) (lf 1826911) (lf 1826911)) (node (lf 3375405) (lf 7674755349754201849888) (lf 3375405) (lf 3375405)))) (node (node (node (lf 73735) (lf 3375473) (lf 8191291221909447508030) (lf 73735)) (node (lf 15369281669) (lf 1080947480969445400) (lf 15369281669) (lf 15369281669)) (node (lf 9445602264933595480224) (lf 900825485033406528) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1621361844068073544) (lf 5903624713299868942348) (lf 1621361844068073544) (lf 1621361844068073544))) (node (node (lf 3288604689) (lf 819749693805658123) (lf 3288604689) (lf 3288604689)) (node (lf 97318390292621) (lf 9150485866255372320796) (lf 97318390292621) (lf 97318390292621)) (node (lf 114912455614601) (lf 1144024264971386952) (lf 114912455614601) (lf 114912455614601)) (node (lf 135255098540210) (lf 675621315348185108) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83573018345606) (lf 109956263641099) (lf 83573018345606) (lf 83573018345606)) (node (lf 12282388643) (lf 94564443144236) (lf 12282388643) (lf 12282388643)) (node (lf 1728595) (lf 1144040757645852758) (lf 1728595) (lf 1728595)) (node (lf 3178761) (lf 7453367393773962166294) (lf 3178761) (lf 3178761))) (node (node (lf 4228112407) (lf 136347495694347) (lf 4228112407) (lf 4228112407)) (node (lf 9150449853405433594008) (lf 1116991671688233012) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 17047478478) (lf 7674512142180183867400) (lf 17047478478) (lf 17047478478)) (node (lf 3408183) (lf 7305793448880598712356) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13490004101) (lf 3539321) (lf 13490004101) (lf 13490004101)) (node (lf 12282290339) (lf 1080947480969609240) (lf 12282290339) (lf 12282290339)) (node (lf 14161633475) (lf 981890278326222912) (lf 14161633475) (lf 14161633475)) (node (lf 129207784521898) (lf 6272568601973985820684) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1812111379) (lf 900818890849321012) (lf 1812111379) (lf 1812111379)) (node (lf 4228259887) (lf 981870487116922908) (lf 4228259887) (lf 4228259887)) (node (lf 981897982089117834) (lf 6443155532) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 17114783927) (lf 8191102047635353419796) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349911) (lf 119856096297036) (lf 101715631349911) (lf 101715631349911)) (node (lf 846777897163571348) (lf 9150620983040286703660) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 47834326425623) (lf 9371981937213971415130) (lf 47834326425623) (lf 47834326425623)) (node (lf 3277077) (lf 999900282681540634) (lf 3277077) (lf 3277077))) (node (node (lf 87045020344130017658339344) (lf 1144050653854679160) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 12953559221) (lf 9150449851752004452406) (lf 12953559221) (lf 12953559221)) (node (lf 15772475619) (lf 6125039683181291503624) (lf 15772475619) (lf 15772475619)) (node (lf 3162439) (lf 7453376409769309945894) (lf 3162439) (lf 3162439)))))))
set_option maxRecDepth 524288 in
private def p35684 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x220c3be812482bb01a40bf815ca38b17ec241516fa2de01ca8e1c6050065470616c91bf8fae1f1643287c4a37b0144894515181b645428ddc40105dd44ee08983f48f7344ec3dc51b98092039489440a98122039c05451458122451225fc06d097d46de3c287e8a36b0fec1f851b38e721cca3f5c0f50aad118641887ea88b311843898458a2d317145ae48178fda205a3c9c8810f251ece00991690f6546c607e816902a946be04991a4a35b056c08d44e5809e13923bacc2d18621914615427580c609d205cc775017146ae02480e5225946a607b91a78a5e03328d2c0f7234714c406651a1866203328cfc33301991dfe42c877ea33b1ac42a5519b8ffe1d7a400c795100146661e383aea30b11b48c2512fa25e02e2888c3032221465e400880f9106203a8c9c095061e03323b7c05f01721dbc440875f00ee001488943418682033289ac0f3041d200e05c913502ad1dce05c876f0ee62204439875f1006464c2534507812e141a8cac06b062203328c9c00700ed447e1c6911e814300dc05047bb8ec61eea8c8c0db0a42460a8c6c51900be11b48c6518f80be463626584a8a31720642a547798ef202e220ec71b0839462605c876f11021d7c03b518780be05b40ab51858cce13d28c1c4cd0e9b017c3a651818ede02e2889d11304e945fe0a0857a90d7221443586d0a2fb015c1bd818d028945e602f9178a2f71d8c3e5407b80be01ea8bcc03b00e545de0b680d905fa447a8bac435065544fe2f3854ca23f017c89f88310f6609cc0078005223d44fe02f87670f1244fa897d12f04f1448e00980b922461d228b9c0cb0ab5057e034815e8f37076c045879a8ffb21cc3fe48098fda20223cdc41903361fac418879a8ee31dc405c5125817244940cd5171a2d610f28b7d15703fd0ace04682b2a2db15e4275514f812203a4173914ea2d721e43f9516990621d42413c885104d21e643d88788eef1ddc05c5167904a20ec448516582d20db287fd0ff06d5458e37685c50e4145863ed87f922bf21fc83d515d86d61f6c3fc887f0e0d221e44488872209456e034839d02b91ede44087b6a2b30884319827a8f5f21cc3d751578f461d8e4398762a2a3018c8a8515580c202e489a8158a2a71ee489d8328830f012c0c35151807201ca3b6c8830ed9443e887832881570244055514f80a6029a8a3c08d00c608848a382b50f5a44ce44187b8a25f44cc3d740ab81d602aa3d5c063228d140e04b85028ea7035416983288e8f1eac3d987470ea61d7c403912ea29b1dcc05c474d81721dbc3b987470e9a1d7c401912fa25e01da8a5c873100545263d98831100d451e1108274a28b0b2c055514388da1604256514181ea085289fc0730006055289ec76d2277220c3e45139812e44de29680cca26344c405c478590e61e1289ac785226721cc3b951318eea42940aa47cd8ea61f32897c007095144b604880aa8f0322043c0510d80e602e4886875e8f3321643cc512b89b2126a894c0910151446e88d87aaa24f22043d5479591061e523ffc8810ffd44963ca912391061dc2890c79f04011e1e3c388590f61447e0aa8073223b1e0488dc8810ebd1e863d0911991061df288bc7530f654456445884d910a2132889c7b301721d4c3bb5111844209ca887c0b90f8e4436440876e90c70f2438747578eae218a885c25d216d1f9639c872e8eb71d6c3f25109846208cc36f4369823a08ec1b4475d8eba221a883c083055544163718720a2071c1c880c36d21ff21dc3e9c8850fa543f62a880cc903f207c3aec75d10ea1c1a87dc31d086d43e607a8212a1ef1bc42508582a1eb0d541bf50f38196177a878c11d06d943be39e870ea1db1b8c38350eb845600ca874c6ef0e410f5e1fe813307ad439e3f790e583f610e2871c43921c30e4c86fc7ef0fbb22243ee43d786ae0f5c1bf47d5840a04d40e447558faa10e43aa87f2a1bb221c44487d0a1b70d3c1b650d986ae04ec1bf50d78d2a128483550d5829e0e4a436c86d0da1434e37b872e8f23045c36f47598eb21e42868c71508bd433e3aa87e107254336444881ea1970fbc1f8836305910d2643d87d4866b0d2419a80cc8c1300b40178608a1931bd4863c14f0b090c9619281f70879157618a82c88aa7154c060855ca18b1cdc38750c38dde10441c850c187de0fcc04a8229062e0b2285fc5370bb142f621183eea1770ddc0868144a12711e484950b9812e14cc23c8506a16f0f341ff837ca16b04240a250b3a16642d432286511a6542d669d86471a6142ce6968d2b0c96349a858c329215f1eac44087c6a15b0fec1f947e791021f9a855c73b08021c5a854c0c1041d12de03684b6830f019c07681870109429e40290a590b21e1a851c3f906ae0df2116c0c5019200ca115c22b045a1b7a850c06d0a6612da84fc6f70bb5427603380f5032213a4042509b8a62176284cc0ed00ce06442738084905b220441650978a62156a84ac0f30695424e04b853309fd424612e8622a11b025c239908ca11f14bc03684d908e212e2272c06701e21394042508d8a5a13fa845c52f09be12da844c26704a600ca843c4090e2d42162018716907b221441e50838e3e21d4840c889110d41fe3738706a0fb04640d4507b8dd21c1a83cc56b0ada00ca83bc7070d920daa83ac22f062a0a3216ac32305a941ce2a185471a45) (ReplayFast.packedGroup 6 0x21295fc6550ca233aa671c64b0c9e191c6714887910e21d295ec5f10c214aee95780cd01260fca95cc50d0a1239b292bd25720f54ade27f867e8d9303d40738e72872f3da43148f3e871f0e3c364839685670b3415952b58cce0ad20cdc1d903354ace06e851910054ac633386a4a55f025418b80cca55b03f40818e5ca5571d243b0480380c2200a3ddc7bb05654aa611082b2a54f016c01952a58c024a8e38086de8f730bec19387b905654a862948627095144f689e8328a53f04440b2529d8a6e12f2942c533250922461aa840706fd20ae335840b055e0fb2414c82b112220a442886910cd21b1c38e529b87ce47a2174c2e901d244b294cc3490fe54a5e20f929586ba0fb22e5c5cb0d361c72949c33708c54a461ea837e826704cc1bf528f84aa0df2946c73f0e2d4a2e348871ea5130c5c21852878d021c5a942c47909714a0e39e8716a5031a1c362527f8fb60daa93ec35707e549ee2e4859ea4f315a42bd5277879e0e1293ac1a5039949ce3a083450d7949c61a78411072549be1ff837e8f7f212c3df526d858242b2336c6910cd949ae2fc8676a4d31c5438986baa4cf1d041a28462a4cb21dc38352638e821c5a92ed25d06d9498609f857aa4bf17f42fd8032a4bb1b2438349d38ad216a24c6c98d13a50d06211845a865f0cbc1a0525b87f61c5a92cc70724af45ac21c525587fa1c5a929c141070549462b4924f834a16aa926c25d06f9492e2058438a4930b0433c52478bf21872922c2c107d9490e11482c8a483023c0469236931b16e44c6523f90f2213a91ec33708b548ee39583eea47321e438352378be219ba91ac063100e452c88b914d001609d2919c08f0a4a20ea918c47109b612da917c0eb245b0154894522b88da13348cdc4a9233601da914c5370b461762913c0f52345429e030858110de429c0ac522585fe10d420c5223807a036c910c4d300ed487e2ff8676a43b0bfc21a877708c21062764ced10c663b2290dc6ad0c4e1a8a888c43503aa444290cc15f078e059290bc1df071a055290ac47123b5477634191dc856b0b3410d82b4a4271d7c03b521180aa44b28e1c6072385483e2b485aea41b0c4c1a5520b88fa11ec36f5125811a0c14892511ba23609d2904c38d01fa43643c38154a40f137425b5205a23609ca8a4c6d30e1d09de8a48276a4070d541be520189c202128ffc537097d47f623891d6a3f70144896444f889e1c5a8fcc17f04191b46368875b072547de86f8436a3eb17e430d51f38d0219ea8f4c43107fa47a235cc06901991ade35c86b70e2d47c60658554a3df16540cf419b8206066a8f6c77b024947ae21891e986ba0fca8f3c4090d120bd28f2c3132349478e2ff867ca3c304240b243ab87560e9436f51df85fa18a435786a2a3bb17e433e5149a29212aa8abd1570401476e29b84b6a3b316e410051d78a5e12da8eac36b0fa61fc421b474f82ae42943a751d38a5e15528e8c5af0bc1473e018849aa39b001c25350b185fa18a435790b104e9472e2c08158a24320ec890518b9076462a8e4c02d04d1471e23884bea363119c89151a98c4a12fa115c22b04d146463b18076a31f06ac092518781ce08528c2c7510fa146062228214a2ef064c10a51538d0a0bba178c10902c10bb6178871505d90ad617d9153056945d620181c8a2df039c8964825805a044c1bf82688f3b20943ce477d80721df403951598d0a0bca8a3c0f5041d45163fb843888eb11dc23a86dea2870e4489fc7dd0fa10ed607a85548153014405443ad875a1b5c1da512fa28a0ca2889d149095122260319112910b018c8974883811e46423a3c0650e8d220628e913e90f70bfc8ba4873811e4612438c06522b121be291914290db074c8d8486980da46a2432c1d3230d21760e9917690b7146c8c740a18112028242cc303228d01de02f807680e7017c039407980be01e203ac05f00e9066e045819a84e7018c13942b5811a0ad20cec08b0339067e045819e89530194254409d81120272279c08f09e5129e03284a6895b019425644ab80ca12aa13bc06304ed09ee031827a84f3018c13c415980c205620abc06102ad0556030815489e3023c278409f8112027a15bc08d056d13d604784f490a721ec436482390f6208a3f0c87b0fc11e3e43d878e907f21ec41f47c1910a1f023a5c8730e9520ee44091808e8b22043a2480d9102214a3fcc88110191fde3fc87f68fb71fe43ed41e59076079241cc83b107120ae41d882a904b20ec412485190ca2142405c8651015210643288408ea322243a8484b9112212a3f6c7ed10b921263f6884890671fb4419481d8fda2072418c83110b5211e41888468f5320c43d4482f90b220ba3d2c8590f491d2644187488ff7220c3fd47a791061e9a368c8710da11e7643786d08ea321a436841e58f3a0792009c75100251d3e3a780128e971d2c00947498e92004a3a2c7450025444606c805f22dd43660319110a1770fe486c455d812a1572850c0572175422e036908a89ff025c27f40af812202ba280c0970a01141604b8504851b01ac14642c9812a0b2225cc06d0971058e034816282cb01a40b2408580ce0212053c091014d02b604880ac82c301a40b0507d812641f20d4c093035112ee03684ba897b01b425e509988f2428283ac04f2131070e03590748153070c054477d8ec2)) (q (ReplayFast.packedGroup 6 0x1b403384c91c6543160368067099237723a3d35b26a61d1c862814f0b1624841e49368a18b4d4c9ae4747a18a4d4c9b680bd26b6059c10a934d26aa0374036806b00d23c9c790851b0c561d1c8cd935f04e9466e008800523354d7e1858f2ca18b4d4c9b680bd26b6059c10a806900ce43149aa8de2a18b4d4c9ad90c5029e4d762c58962a18b4d4c9b680bd26b6059c10a80c900ce4d7c708935d0bbe43141e4858b12414d7e9a9936d26b6059c9aac58b26a94d4e9b680bd26b6059c10a934d01924e5c9ae85df218a13549b593532746053c1e4935ea74701b40348067099237ba9b5c06d00ce1324705535ba7460f749a6936b272e4d749b680bd116208542f484d526b54e8e9a6936b272e03249a285dea6d74db406480c7274a4d149b48431274e25d49d1936b12814e9e9b680c7086203242c888a50bbe22fc451841120694e961ee93918b16229a9b6c3db27221cfc2c7858b26da229a9d1c8a30b2224829d0c6870c351fee3fd876091531504454538780d2019c9c3539f8af23c229cec49b0af54e6e26584d120714e469cc858b272142ae34590aaa7331bec1e2927ea7231cfc9c883db26d94e5e036806709921354728536da69a1c3c9ae84c926d94e4e2659046a72324849c89392a72b1a2c38b539380d24c241ed935d1eb14e460a78962a71f45e43af8271107547561a791d4a71b46141b5517ba2f60ca29c5c40b076d4d7606486f70bbd4d36064934d0bbe4d729c3ceed270e376c0348067271305a46f6538780d23bb40338e049ddb3bb40b6816f1db13bb6776938582d63c929c1c27b0f0e05629c0cdf102d2377a9bcc6830a014d769ae8167017a4e049bb935d0b164e04033937926f6395a9bcc16727060f6c9bc538380da05b47dd84cd12c6053c1e48920a703162c9bd904ca6ff05b47d5537d817a0854201820ea6f7032405e8554a6f301b40348f671e5613349aa537580d2019c6f993751c214dde1ed8214a6eb05a46f053739c723d640b58f0ca0134dc4801862720114dc6315862920d94d762c7935ca6db01b4823535da69a0324458935d26d24db493f86d526df177c2d985bb115e493c44f536d91464d3445f80c9018e2294218936b8822177c81a536980d601a437d936786ba0eca9aed34d117e1c2c9ae5365882243a49b1c43726c31fdc449535d80d6019c1ea93090792228445288a3069e104437787211116224c3e987f706d64d5c21b534d8b1e4d34458934f8b7222a29a6d35d269e4d141e486f726124d7c9a681fb0dee01b403480670b1626744b3814f1bde12849a889d0a69b1bdc9a2930907924d749af934f26c2255c036806900ce162c4a48941029e4d329b0c6f726a14d7e49781fb12394d769a7858f017a1bdc9a29309042a0f24036806b00ce37fc705862b26ba4d4449b535d8dee163c05e9309042a4d3c033935b00da382c0358dff0c5601a46f1814f0c82269a9adc06700da382c0358dff0c56190445c53598fa60db29abc23b063a0a9a99ed2cf267a20ea9aac967114e07ec4a04edb82da05bc76d534f8b1e02f437b934526120f24064858b0aaa4d3a9a9c99d03f625229a8c06d00d619029a7c0bd042a01a49a78967114e2504490896303f6053c794534f817a08540368069099a134c7b28fb920c203640b685791162229445188ad1e2607d40a8877ca69b12846f7534b88460fdc22f534980d601a4215934786ba0eda9a2c6f721894d0e036806900ce3d54719816d1f4d4d06035806906aa0eca99fc06900ce3d5c71b816d1f514cf62068390a6771a2c311533980da01ac87bc5f70c7d1e76378879d21ed4cde0358069084a0eb299ac6750c7148960ea9224a6670bf444453318e8e09d2871c1d903b6438a997c3fb07dd4cb60c1815ea6570864994c30b04e920468c8881a8ffb012407280848913146428484f109121ff44085327845a12e2992c7390e594c8e2ff8638a64311cc27f531f81e61124109531d8dfe1cba40ac4f30d4620c440a531ba4aa029a98cc59d033d10760f1830d0839040e0ec810302b14c5e03081e10eed4c5624086de82f305e40af53138b4a424a361c30304f51afe35f87110d854c4608a81649097212c3e8529787ee4a5a987c06902be009c066530d87ee1c5a985c6fd0e594c261ed927ea3f71c540e591fb03914c1e2fb861aa60b0d6c0978382a6071a3c2f98668891f123c24b8032a603104421c52ff80aa02ba8f1c097012a478a97ec6f924ff1cfc3874843a4fe210a97dc091012a1a2c13182f4a237446c03b52f9812e0254369867ea5ef1bf43f252f5812e024c2d64e85a5ea3a242848e84a5eb14342888f60a5e74b9c2ec52f18df21c3a977c14f1eb14b9634092e4a5db0d3c090836ca5d7024404981cca2c345841b64fc78a4a1a9c41887769f8b3f1c797838d1f894ba637a90d4a5cf025c049920ea457148491552e5812e025433d52e18dd24b82971d0cf11194b7696e8392a5c30e4c96fc70725bb1d6c43f52db86da44fc1c952d98122024c0e552d790a62232949c40125254b5618e86b4a5a744740aa4235846a08dc36f51978dbe08dc1f944f58a4211b4256919709e94b4607b8558a59f018c10c8744a59b1494236863309594b2e18481e322994b2607482df22594b1e375871ea58b03cc06652c3887241de3f887f30fa621e483b52c1809a) (q (ReplayFast.packedGroup 6 0x1156113828c887f0b0417743038c664ca2050c06900ce028418184c1019202f4266843f0aaa37c221fd3a301430284862843f02d6226221fc303087e1304033937b274910fe22a80a1204e0c0c862875d1b9e05ac26085930e1a1c2c260806b00ce1d1c2c08e211342194c32489a9134e4d7c8c783c926a21c5c6ff8927087e0e347034e21819202f40358067267215544d3862b1c41373e05088998606226471e87469133028426085928ebb1d74862816901424d3a3aed0c502d2028445845498eba1c7222ac4c9060509b622a912e83830324012801526f2126a050c303218a409c8009225014207040c9936b218a0c0c8139001244a02840e080c927aa2674250858113a24e5c9a885de8383130401280150936064c0b380fd00d6019c02e81c1011200fc2a48e551c42383c290846d03a606cc069812523da1dec3c0874504da21b20e0c4c126f607023bec5950bb107060c9816701fa01ac0338e551c42383c6e7852108da074c3be8e2b0382055c3c588090c5612b20e0c19300ce383c0e9806b1c42059c00a85811cae070471f92c9241238a23bec1d300ce3954290808f00d638840b380fd00ba037c17e92a9226216041c68e571c7e070606480bd002a17642ef87290ae616bc89681c12729028680090270326059c86280fd0606047426080c9017a01ac0338025002a4dec27f80a11c42383c0e993af1c561df417e80df1b9e44b489484090392169472b85270b0222629d7c01509824894012849b019214042fc8683202a409a050c303275e26044bb858101414ebe036806b0a82267425087938c7a27423bec03f0b2a03f470781d3036604943bd87810f261df40ce8e570b4a37ea9a6c5a503514aa60e980df100548962a492a888c31e242309224a55340049e651ed81fa454641d91eca29f1ce438b5027a002019c2a4934d1c6d400626683028f531ea41234fe3889a4c3271ec58111591df60f0858102ad0c0e71e806d0606130406480bd09aa155482243038982431471e830326f63f8c3be816b2002111489750018efa01b403584d52002409c82c82fd01b64eba3bec06d00d21df288fc3230879408626993c2a02b0a6c30e4fe388a244ba0e2c1c50e2d0c0e71e830300da130406480bd09aa15547dc4f8383be498a3bec4d51ec90c0e9e883030a9238f4862806900da3d9407e816f01b21df2181c5491c7a43140b780d9017a01b40358069002a06ac0d981ad27a240047b28ecb1f06074c05382cb2042453c16f8fe3202a45e410c83030f754086034806d1eca01ac80090272042454488f875f20b21edc1f492a920294f4626a8e3ca04301b417e8309060640841f4900c903f1b9c40f8582838302f400a81c127a14f562f380a0a7a706cc069809ea7a30fec05353cf8c364dde36c857a9c7b1524033806d218a38cc9bb83dd00ce01b472790c51c664ddc0c98e0b279e179c4ee806b00da019c70f80691bde38cc063864f13a20f1c1ec9351086224bc1c68e3ca79f01b403380c91ca21d1c05085df13ba193c9e2d35113a14dde033806d00d237bc26080bd0b261d1c9bd8e4f278a4ddc70553c582d2179c45850c58982032405e8555218a4f149e6c06d00ce4f2e9d28e45099e393a9e4c6d707dd4e9626493a4a78f1d7c03953c589a61334862854900da4f0e26a90609067174c419878aa7830e1c44250c5a782133403384c10af24312229c3f90705113e229844ea78301b42a485791e2601b403384d51bb94efe10c8272a77b06f489453bb8d2a104496353b982da3bc29dbcddb1e12132c78553b581b60bf441d88030ebe000c03953b3844222229d8c62926551eae18187aaa75f077c88f47c98f4e1f229d6ce550a22373a9d5c1a506ba0fba9a4c6ff26914ea67d484cb1f4d455e8ab9178a74f21dc3e990da844708941118750a18b4dec8628ddea74b1314724539f8bee187298fc80f0f59498e184911ea42f16ec46e518fa25e4df493148d98b7623628bbc7d306e118f632086d30c7944be05e91769fe7064c9be4f71806e4432726cf5302da3e92454c4c720791526260937a89e3003425640a180da019c26484f11c664e6c9cf84f100da13240338e3300d23d540358ff30a8215242a3811d02d600e407e8e4d0ebe1d843b387810eda44643e692172062028475c8f711152065c8c7931e91531324033806d09e238cc0348f5502d622a27b8c06d00d63fcc05e801520320bf489740a180ce01b47198039013e02840d581b303623e9c7bd83e9263e404416790189c9b019c0368e33007201a47aa816b00e513c626a84f08f3b1e747b881b11d3d1e760d981ad1d1d1a960b58ef08a7b1b8c38e44f18a8e1504264806700da394444b806b1c3e01a46f7853d0a92032402e8025274a059c0c681931bba382c07e81d3275217642ef85950e324e9c89887710ef20e2c40787ed1ca61a9435386630be61e742b184f10a0239329d3c06b00da019c9d38e1ea753019c03680691bde074c07e806b1c3e200c9d3c30b1ca54e9626087470b254db610c9332a6bf009400a868709354d4637e9350a6bb108c3974df5819200949aa443f818e10fc2184dd391ea246412089ee9ba31f4c1b54dc19b82374c6df81af1ba137066e08dc3036237d26e0c1b3035a37029adc0bd02ce08549c353558d02140244cc89910054d4e9cd8e32a69b) (ReplayFast.packedGroup 6 0x21dc20586470fa62bac1b59471069a1c0414383b6a9b32ba42de85bb169e0904a6c8655196153662c68a5719fe04848bb907ea9af1214a69c11d0af54dae928936b296b52d457885b9161d52d62de85bb1a454daea64925126d65344a23868924b61ce492884ed15e62ba42f8864729a62344a5a8ab729ab10441a7907b28464b8443b887510fe074c3e9884d0fba1fdca368669218610dc34d80df26d952d637185bd182234741a78411284606d41b687d32969534e2dc85bb156a532e208907b284621d42f2908121d12ba6a6585b90b762ba2a68cac3299f31ac2de8ac8958716e42dd8ac2a6d7511ca26925126d6532c32394cf0b7a533458454cf9a3a5336143863ca997346c2de8b06a6d70d7434483fb0ad2025c2dc85bb11922ba4323936b15d52bce5798d250b7a2c42579c5b90b762bca697cd8f0b7234baa64d251154f2a9ca63cbb10b7a2aaa553c5b90b762a9a9b5c701254a1b7c2808603018200cc9b5941b298b15a4a61c05b2983015c2bd54bf8d0e5042a5ec3db068a0a92a5dc69928c6445496354b98d0e51aaa5bc35d0df61b7a9fad3f5059152d63ef839104d618f2360c6890d81529e34394a6a96710c41f654b188224752a57d463222a528aa56c73908461ccaa52d4a5181d52ae952843107da52a636b8638a7eb17f49fa54a7a8221412a52c40b2529528e34c86eb0e3952861a7886b24c95176143945ca74b032c01882c8a3d706a48f583f0a6f74e949bd549f8e221ccaa4ec847100d526e1a286bea9330d7494b841f0df60f142ae83aea1fb18f404b8345050a1afc29690fca92f171438e5495868e1b12a49cbe70c922fb2a48c2950e1d1b363e9884d0d9a0db287dc40b21f5523e1a2845aa91b21dc4269462a9174d8ca0c548986ba521e38083b2a90b090487fd0ff20f5520e120915d869e4572a2ac2af28a952061a386bea8ff1cf4431547d8aba24328cfc347233d218e37d8862a8f71bdc396547990861842a3bd41128b21402057c053015d51d618e86bea8e72bcca318aeaa8e32ba455a946f848251b61a7836aa6f30ff49bc531588fe4c52a35c73d0d7551a69cf863d28cf0a3c35f546587ee4a32a31c5f30d3219a2a30c70f052a1af2a2fc3f706ba107c1f7545d8e022432a2dc73d28b314b435d545780a644a2a2ad1ed246d514e1a7944ea8a30ceca22540d88225032425c84b0cdd513e11d836aa37346e417b544d8ae2069c2d5544b8a5a1402a24c42b0dfe1cc2952c35d2549511e23c85330a0145168a28892a88b096417751eb835247aaa21c0a112cd43fe1a790fea88348d4254543f83ea07bc53c53f388024fcaa1ed1770e0d1b36366866ea87704b40195439829e4b82a1bc33b0d7d4f8e9f18acaa86b17146a1543383de508aa18c01d08e650aaa17c6e3247150b61e083aca85715ec2c79429821605129efc73727bd509e0508972a84b02844a054238822495aa10c34f06dd507e18e843ca83b45c4383541b86760bdaa0cc6ef08221c7aa0bc42b0dfe1cd2a0ac6fd21ed504e37e8642a8231204239861a846f08dc114861ca81f04440d4540d8eaa436a9fbc42327ed502e2fb9404a8131bac34a871ca80f064410754058df218e2675c6910d3233aaa01c14f1eb5500634886991b2545de8bb8876a7ff1bdc99253fd8b92353a9fdc5b317a14fe6071918aa7ef1cec3994887910e1c1a9fac2290c414fce19b82f69c5338a467853a7a74e41ea9f8c66d0d224fbe428888f0e3d4fb613286209e1f3c14787871b1e194fae34a92c68d830cfc36053e98c9e361a9f3ca35094228f247ec0a111f94f9612c8622a7c707c451d53e189ba18f29efc6f70e6120562928814a24b076c892482582122092244c46909114b2e03192caa7bb14c42ef50a783c2429a90dc529243510fe342843ea70b05bc9c2531983ba4c6295fc647257d4f6e18992c4a4f7158493d488181c2220243dc0df10f521ce290887290e30c1c438486f80ca21ba099c40702654f4e01f93d2a7b3104487452478d0e491a436c06110d942f61fb90bca44b1cec912520986ae4822935c68324d54bee20292faa6171ce498550d38e6e434a9e6c5b30b7225f2468c8d10b7a260a9b5d12900aa4daa3dfd3cd0112023447789cd0f7e27529ebc67305ca4eba954c6870d564aa44c453afa6be4ebc89653d580a609a29e8c5030a0215a4239857aa79b23bc12089cca787060485453af8036007416480cb0a014e96388872d0e661b541f485aaa74718cc71f5397834a16b29bdc71526f306942d586dd07e54dae00e805124f214129afc0bf01820b240188500a69f14dc918533184820b62994c70f0c7618e429b92310522187a954d2a9011202344c888e90d0209044c787bf85b21efc92052a98d122642486c35d075d240e48185b9121948fe37c9308a44b109498e520987f20fb28f6d23f0e0d466e36d863ea31f17e4341861ca18b036c71f5027a23a01d280cc35707f20fba800c0eb015938fe8cd93308d87088436146f18de21b9c3768db69c7b194c32686571b4938ae7148cef0d1e33d2714c6950d2233a2676c5f70c7133961f982dd2181338e32286530ca233b2670cce519c63382710c219061209ca703c5690b55373e36f84751353180c01949a1a03247f480d46c18e821b0244cc43107ee0fca2aec22f0ab91d7629a85a50bb9)))) (q (q (ReplayFast.packedGroup 6 0x15ea414caed0d82494475993a5217213b4a8688290a064f24296923f0b16544c1a786ef1ba235046868d691996150c86b4dd18b6a545c68e4829a4a24f24414823b24a2141424084730c3d20a6360925115da3acc9d288291ade30a4371915c90532bb436092511d66543434893a507fa025c27685b51ba2102c2818cff019615842e490cb105206642cf5517a60617cca57884f0b2e214a6e8c5b5295a3044371834f0e3e374444553a5a52e140c9d285049d674944759951596ca543e2da8b4e9d674944276950f0d9a53ac191951527923acc20895129d6710dc3f887ef109a420475993c8aa2b0c8c92890b92a2a0f2e37d835d07fa0fb41f7855d03420f2aa8ac4ed081610dc3f887ef2816213484093031b2e353c34886ed0e3d0b5e1fe87c30fe610dc21e840b03ce0fb40e782af01320b5aa89cc292a2316d46084eb38d2219a4363871e8d9b13b4a5685030a0a4f24a7586e30196030400e847f08e61a44191912d069615ec3668eb3023a0b44a1e550fa4a254366b6950b8b6a3482a84c71307d9541e1ae842b07dd54161ae842b07d9540e240861aaa031bf46e754ff80660d8c6e754fda52e107ca3e54f19a72163c52e4aeda9e2494457654fb829e0f6c7ac54f988e61412a3dc73728f553de191824123a953d62ae9198a9e706ec0d454bd80a2029a360c6c1297a53c6a6e94ef8b7216cc68954dd9ad653562da8d1ea97b49443608aeca8631a2492d4aed95da50c2a2dc5b9196d2bb62dd85b915d950c668f85bd16151b06a1886c10a06141400e847f0b1600c429694b928b61a2413480cb090242e4a0294b7051a4ffca5e84ed29ba4f24a7594d50b7216cc65786491a215356a6a94ef082216d4a5d8d68a9bb5244a6e54358b8650d2a48c5b90b66343aa18d2510d8215a42d59431288e140429694f10e7a1be431e94910d7d53c62b485ab0d824944a1885010a5a52e42c5925115d24944a7885b90b762b543248aeaa9e353bc2de8b090c922b62a77cd1d0c9232c21e5c3b7121a0f2c0af54ed8822458aa71c5bb1689503609081ef281953766c78c891b0e30d420894baa9ab30dc3248c0495871714a5746c195861b04a56d4ad0b6a16cc69154ad9ade16e468b54ab837e0fc2a54c2970c79529e09a8592a9372dbc2d98b78a8ef1c0430186dea8ab17242e18d54a7f74fec6b785b7161d4fee2d98aa98b762c12360cac30d82515439c930b1552191c9fd546997622b8e2da8bcc95532aa41fe87170d0e2b8aa2acac30a0614b4a4d86c115861414240847f0a06032c85c84ed28d24f24371945528ed51a6a5386c11586140c29690b90d1213b49e48ae30dc651a4a6e93faa94f1b045618505090211fc0188503019642e4a5f82c915c651de55383fd0c8e52ac9fd54598aba0fb29fdd3fb17b1512608583f2a3d752a460ec3f307de0c5c1644ae3979e16cc5eb4aa995522aac2db8bcc955316cc2dd8aa88d832b0c57194ad0a0a00c428180cb0a5a1b04164929708e611fca53857b023a1b0460e93c90dc650f4383824110ee1f4c1b6834f23d54f269e485b326d716e468c4c1d9a5e1b8c60e9359869e440a60ecc350b6630aa571cac328ee140c282802f08fe11cc60e873928924c948d9840b0dc213b457183fd229e1a24a75857b023a1c1ca1e86cd10ee21fc3e987f706da10dc1a782cd23d72cd42d98b3295c72b1ca2c86890d0e2b8a60ecac30a0a11cc240847f0a0614b40659477217213b49b591eb29d615ec08e94d50d124d6437086e30dd21b7c9e4835d0b723072a6ad4d50b6616e468c8b4d0dc60904a1e54d58be2182c3df93c90dc6191ca1e94d504822cd49528b72a79334942da8d70a3d7182c01781a923d6191c56692a5086218e493493c8a3d7538c57182af07f647aa9b5cac326d553aea748c6b0b6a31faa74c5b30b7231a29b5c50508e611fc2bd811d26d54d662bd811d07fa1b34a1e82af04764d6417a536b88e64dac2d985b9297e343a9b5d36b29cf346ca72c5b51acd538e57986e30d99537e83c857b29af0474a1e4ac7958e16cc56446cd8af6047438386cd10ed4d661fe857b023a06fc38383f310ee0d349ac5477958651daa4fc40b07e151de2db85bd0b763432a39c5c91a9951c636d83ec95632ac42de8bba95872b0ca38483f869220fc1b794d70c2151c692894b49beb16f469f4ac3958649446fa8aa6a3db11cc87ec059093537d6a38927328e61a1c6fa868924a22ba457986e328ee43f42dc8aa3048247b287ed4470caa43f456a5477a8ee16e43238b08a8ef191c5755471a4e651cc343868924a216ec2de94711a4951ce211949ea8e32ba42dd85bd169e090437191eda8e24992561d251296a47b4561536ba99251cc43b87070dc64daaa39c6870fa60dc411d8622918316ec46051eda4a2511c34384ed282251dc28087390a5a2bcca3486e329be47b4a3954e18bfa093430e547395e651cca3185b91611537e37185bd0b763474a6ed1ed28c545de383823b22ed53263439306a6d71b946cb4ac3a4a22b0ca5a4b19963216f46964ac3a6d651349288ac3299151c62b49470a9b70f1ca2e4ac3a9b2536c5618ac8a9b715a4571cae915c6536c2dc865515b1536e32a8ad495c72ba42c6815f15c62a8c57b824120fe21dca38c83d0fa64af4a6b837095c716e45508a0515c609040fd907f2586) (ReplayFast.packedGroup 6 0x1f643e988510fba1d643f881730e6e3244397840b2a4a4ca4646930319163d2c5b94c8d96ea32347a5c323086d324661c8c3b2606502c61b41739b3a2de461e8a8107be32446aa85930646053c7a5817325a201bc275450fa2c20ff4111850f0af60474096813502be54648675521861e0b22867c3fd0446453ca9090d32959143e86783fd04464fd4211840b0ad61414a8d86dd0a1d433e8b083fd0446433ca9155259aa64ba453f55238af60474a0b914f2a424f7ca5655218816108ca89834f06da1f4c3f894eb086e54341919514a19f088c36a87350ad6141411186d52a1e505c36e840b0a1f15d41fe8223229e4584a569513069e163c28794eb0b6a34845a78a5719fe0c8c0a786f5219e0b5a8b0c22307fa45842b49251034a15ec2eb85af2a0e04742808031183a0d34a8e9102aa3f1cec9ae551d8dce1ba4610550b890600ca8b0c3fd0446542c2bd812d026a057c8b0951986ba10ac37f9459076d542ea8c83fd0446157ca8d93f52a1653729fac6dd0daa0fb42ec80cb27ea1c44397550b8816108c2ec95130a2e14dca6f92e10dd2542c0e9870729d621dc43a887f0fa621ac3ee87f706d617cc1c8843704d6037ca0a898d26d9546e2b686dd0daa0ff421583ed0aba48661db9219121954661119519282e45862bd811d29be4584a8955198446505c36c95192a252dc65b88d68aa331ba438388772a2f1f4c576c34f15d91e8606f81250f420802a87c73b08461cc2a85d25729d5537e1a79512a9ab16d46b5514f8d0e453a111c223295f15a4a52d251034a528e2d7949f8a6a177a69fc5b91a7d4e962dc8d3a9a7316e469c507188e614024bdd0dd06d91b3637191028447176c111451386c617f436f4223a7921b34249822312f64e9428985530b6616e4838548d8a8a150466750718926345465786910a8e33f42e29070a74b53bc111497b8d9a1264249822312f616cc2dc8d150cae32ba4bdc5b329de1a1c93986e307fa16e4a74897b29961c1c607887710ea0d749d2884d210234449e7c5f30d3220ac96346cda91a1b34111851321ae53bc34892d50b8a1bb438e888f0eae16e4a5693cf0e22527c35a85470b1632baa4fc5b9169a0ff418e832329d24c241ed86d50dae1b4c231857b0c3e06ec86053cf92fe25ec9e7813f1302186a289c3fd0a2652b2a46c5b304451b3611186cd0b661b8ca7790d70d2215242e292d58b7233f286bc5b91a293d8638082871ba317dc31d48298abe1b3c6e846cd8d0e49cca6483fd29de16cc37185b929d234442f986990e0e21dc43a884d210219ac38f9419055e5292111c2232791144e34392828447144ca6e82231ada1a4436684931a1a154c66585430cae35bc4148c7f07b6413a366c5131ada1a4436683fd1a1a435c6b7882918fe5264614850f069e350409a8a71029e047439f8d410dda1a441b687d70fa21f643ab90810eb21c7c205858b02e2332c0f3854325aa117a287cc291a8234346b6857b0b16163c2b68553199629c40b08543029e3dac2878f6090532d94191943b105230a2a1dcb650646350437683cb08164a969b1871ea1af144c86b8d6ca52b21fc83f51d5883e0d741db890d0786057a86bc6e3136626dc3258d690bee187c11d825f049a537a4c0c6d90bfa17eca1d857a8447537411185132a161a442da94ad19fe26042e486ed0ac253ac38e94991116544c1a7886b0be648fc68e498199fe17244c04aeda89e187a4c0ccff0dda1c7444987f7169e0c8c21b936508160f2c60842238a26088c249950b0b6a195c65842238a26088c37183fd0b6a34845768c11069e1c1c34886e310ee21d44c087d321020abc1b6871f023a102c2bd86dd07d92bb63719297055e1c1c4c0c69110ee21d442690810cda166429e42238446543a2e6c5c90a79088e37185b5130234844c2864b1a3a17dc30f823b04be093483c82230af64a94a1d451387fa1a1c93992830b9a35ac5b28c7f1ade34344d98aed21ae124c24c8ccb0c9e35a49cf93a5047630a4a3685130fae1f443e2908105b2199ca0c50d78d0e4a0c6b786e324e631fca6487071ad221dc43a85f30d322134840866b258e5064157840b252a30a2576c3fd0d0e4a0c6b78d6b13662bb424984991996193c6b4939f274a08ec87f8c2895db1b8ca648707291a35a22e6c3fd29aa543c343928324e62bb42778d2313021b8c86b8493093232c43278d1d273e4e942e650d78dc613bca648d1d0e0e21d4840859929452bb6343928324e652bca5686870dc62bb424990d7293e4e7c2e6c23b044716d4a8994eb13060d3c208946d23aa1f4419090810fba172c9ec90c30b9a165c1119332a95f1a1c94194ad15da124c24c9443274a527e86b8b70a74b0d74343939f0bee1c0486086df012641e4144863aa1af16d43278cb095db53245768b718b6a3472576d4af0b922b0e2da8cfe8d9b1b3429a85dc8d9b0d9c3664829a83210449b146cd8d9a20a49288ac30b662dc2561c6cd1052494457686c10b662db43488503169a14b42a2916920e11b36414925121722bb427686cd28164f242d985b919fa2b0c68846cd8d822bb441486cd24a2435c9e450f1855e527a86bc5b90b661414a568c0f08fe11cc371834f0af63ace08e91028d9b494436683cb08164f242d985b92172502c27694bb1a211b369d285b90b661b3468a4dd1a1e2)) (q (ReplayFast.packedGroup 6 0x2f640a785431ecb12847b252d98846434a867c1730402432c1fe914f0b1e162c11a91570446154c5e68bc117622f6c5ee8b8714462e84277814f0a863dac8678161256704b42bd51578a06440629a947aa19f15ac2b6850502c23daa865c3fd21960d5c0a0825d0705432e1fe8201120215a49739251034a175c2bd85af2a0e04d42c98501288e00c401285fb183a1b5ca8f83df15da10b4066861f0c72115404082ab23ca13aa84fcbad144250e45c2508997822f7c5c39439144541be2f9868f0cd53fb6a53857a840352bc1004f918cae19345f64bd58b722eda5e5c5b9177108061fe820112021e861ab814106fe15ec975838307a215ac2b68267211202f489787a0977f2efc5ea85c117952efe2e285c3177d08060b9820102822fea716c06700da02f40648e2c9e9b031c164490182e62fea100c2010b2615ec2b6856b0db20ff4975890102e6187c5fd825304ce4224116806700da02f4716c55909d52fee111946896e316d45d8482d87fa4582100c9010af61b642c6856d0ad60ff497581730c3e20b41004a5d8cae2e92100c20117be24565d089138cae2f72480c5db02e60ff434394c90c36188c36c86db0bfa17ec2bd90c10a0a04b409f8141012600cc484891b1202245448589130b861a64277906e905b088c13390bb2112064c05e87a1a25a073a111c5b90b662eba100d443211105ce1118173040215a492881a50bae41c42d7420182e6126424883fd0446080439b86f70e2e184c2b986df0a260d9411685d928f51e7e1f783f1012a2602100c20102e6124c2c94599812602541f842018402088c0b9813529d60ff439d8423040e073c22f80e9242108060b984990922088c1fe843304021bdc9a285730af2144c9758599225e166a100c173092608042c9466f8af2073a2cfc0bb042a4b622cdc3fd130200cc206c1a1183908d61fe950703420ff40af9518840352b40b9849109320ff409a92eb0402176406489810446103411a914f0f421ba4646440d87fa0d7441681cf0bb203049084235840216fc1fe813525d6088c8a781730932124c248944329ba260464881990bb2030429b9211039e20b43cf83ed055e1574a0a94ad2a3a544c206823520f6166c43b950d0cde209c34786cb0b3e35a22cdc665069e41ec43b950d10d61a3c2cd8d68905b10ac37f951907da05fca3e420187fa04d497581730922124c24c820114ba260464881a1105a00ca52ec0a10b722572416c1730ae6088c1fe914f040204d41b185130dc252b43d0c70710f216e42d98d15169a0c8c16b459987fa4bac0e781c92422068405e803284030ff4111914f02e6126424984910b321e7c1004235881a20b2100c3fd026a4baca21898107de068401983ed02ce06ac2b987a12a2608d4100834f219d26061b1836500650806a89944302ce14142a9871907fa0fbc1f6809303424a7c2ae80332a020b0c11484bb0402081429c80cc905b19ac2f98b70881b213c43c907b29590806206840f0aa606ac0e7921101d203940678201105a26047ca482d871a20b47948f271bc6132c66b49819f2637fc7c78f211f22160407e808f256520b61c6850f9e4e18cc7964201886a143c1008f4d071a3fb23d0d4ad2a3a1c1ca8994df10ee21fc970925722061f4c3fb80fd03a651b421b80450f411e7e0b98493288604d424c8491295a5474a89834f08160ff4383925710ee21d40f387d30fba073c0e4946d072202440d083e707d208ec13580330bfa08e22ccc3fd04460d7421586ff29ea0fb2287c43503aa3f548ab8e2c8403148c0eb82010f3e20b42cc85d482e70ff4111914f02e6143c2b492e724a206942eb857b0b5e047409a813f09da1404a238031004a30741a686d72a3e2bb42058981281629741b687d710a216e46378c71260631ca52ec36d0fae1f4c42887f1087207ec2dc8a5f14ba4c0c52d498187fa541c2c9898122022fec2dc8c7497f71c1c37486e717f52bb61fe90cb07e202fc9d78215039526061fe840b085a03341b687d30fe210e40f381cb01560394275450f95da16fc287909f0e8e4e1428985d90af604fc09680c50a6a14dc116898109054e161fe82230a1e163c57686d927ea108c2ec80c10aea08540e7912d00a6187a287c50f2a46088a8a8c3ef0dae547a287caed0446143c0b983fd0ada4fd420584230bb20594060851729d24f348a8811d026a505ca92515186ce0ff4a0b951b22a20f7c10a81cf225a461c02481fb27094546a0b951b0356059ca568c8d0dd241ec970925710ee21d443f806101fa07f40f587d30fba1fdca368391086e011417e915095db088ca3d8aecaa4b0db43e987f1087207ec8c34aed84462bb4a91c50f02e615ec08e94172a370db43ed887f295a41ec646551788461172867c6e1219d505e1a78c8ca19f440ca564aed8446143c0b986d50db2543c57690cf081653a4646918703f610e4a8b87f0a70b4e1470251878b7216cc52a51618392461c0e650cf8daa1cd2576c2230a1e05cc2c78aec992304d41fe81cd183a1f5400d912c95db52b464686e90e0e21dc3e986d915d932362dc85b3181d143e1fe835d08561bfc1f6850f0592546c11a450f81961764a0b417387fa088c8b0850f0ad249440d285d70af616bca8391e1023a04d427694470a0200c42408c1d069a1b5ca8f9507229e0d9c1b687d70fa2) (q (ReplayFast.packedGroup 6 0x53c96d482b88221a44a4543cb89120f2c4158d1f29aa219e1fe81a516a920ae24483cb29ba12241e58b7512c22f6c12089d7034a3544a57886118720d3ca3686f50fa21f742b485af0b1e2bb453e840b21a91b4605c882f0ba517a61ae945912190f2e41585f109120f2ca4c92d90da217a44338ac30be21bb42b085b517622d3c608824116f70d3c9c64867979a2d946148241069e0dac3eb8841257a162c64846d187fa0f2c39f817310cd17a66b886d116f50f2e41584890bd2258468983cb081653ac9e49469238216d45a78cff04821bb42b085c90e42222c44688930fa6208c3fb858f232e295a8e0c82b091217a468993c929d64704a3f8d6ca3831224348943a9a2712244159515091220ac4b08d12a32f10e41b881690b09461e1919362a30b162c5d0440d87fa00b420646d1987e355c3688be0a2d333fc2e48d249a8f172467f4905985210446b845e99056434c2058861091217a44828d138b1617c4a34951304820d3ca3687d70fa2210495e8c910b6a45a467f4c919a1a121c66549058be22cb45b28b3b166a2d7c1a785610dea351c3a8886b0fe61f443ef84390b1e0db41c9816914311b46120834f0ac21bd48c2946c8bd31b4486983e70bd11b464308737105617c4244817307fa1c5c1eb8c91069a0d8c482858f07e220b4205842d023a04fc13486d106da1f4c3f8868d29d610dc21c831d03ce072c8fd80e5018217649858d12a2d3158437a87508da32f345c38bc11446158437a814f0da1324664883fd0dee28cc2ba882c87af0f5c0a0882c9a270a34153482b834a0ff44158b55a2a252ba415c1a502e60ff42b4925125ce52942c785bf0bae20b439b86f70e8e04fc38b8a33120a0fc4346842d019a54dca404611a80220ac6cf4489891245a45aa86110bb616cc2dc8cfd07fa52642c78d130b8a3234a7d9186a2d318445aa93c89a8f0d3c37a885290cf0d5c1e8952f06fe06ec433930c9a274a7c0b0802d128f0d9460e4867aa521a32244c17316aa52442d98961091218445aa94e9279216e467e8b4d175e34542e282410e7a31c44318c0e8bd30ff44a344898b6618445aa85e929d24f242dc94ef044633f45a685f10d22090437685c506461c74445888f107a1f044268757257a0b6c33486b50ca612222f4cb5529d20f5c5aa861107fa4f242d985e90d8f16e45a645e98b7253bc4338cfd0dda17a2244c043091117a61ab83230d221b1c38e86b5112617a43fb911e90cf0c8c2d985c50bc6351c34886b510ce1fdc68950dd8b8617146a44d1386464fd45324d058b6635e265bc5c322d131c69ec90dd28d931a612091c094cb170c2e28a64982f4fbc5dbc5f10cd52d5630894ae9467465c60e498b8b6632024b0c3fd06ae251e0a09290920b0f94869478d8fa61e32308d2d90c2221840b985b929222414609898b034a15a4928834f1a0216bc2eb86f527a2163c08e8a5915da34141b646cb8b7232ca308d53f0b16218439b870507fa16e42d98717128e53bc65b8bb716aa31c40d2937b0ad2305c120954d0bae16bc36587d70fb24f44420875929e2047430881fb09a605da4a3c73707fa1c5c2d985b910c225844828947146606949bd85d725ce15a42d7944727a214042c7811d006212045768c1d08160d348f5836d0fa61fc4872864914b528ce2d985b9191a2d341a7824106d61f5c3ec88410eb24af42c784d314aa07ec67e814f02e9251e4308c69128e2fe40d28569069e319c2d786f50b1e55245768a331a0b1f44205814f0fba0e4a482c73707fa1c5c2d985b92a7e21845d78b93170a24140d2937b0ad22eb42eb85af27a2163c08e8aed1442102c0fd814f087205c43c787f292c316cc2dc953f0b16218462c8caf12c255142b481a50fa616bc3f8858f14862bb40fd924a982f344c60b954d24a21f4468285bf219a4324a78554d96aa51bc60b554b834a483aaa4cb3728de2fe2aa3c3dd268955165a18c0328de2e72aa1c1a51059550623a849aaa7f0f549a2553d8d8a0a74275553ba41612faa9cc68d0e2d54be1ab83d12a5d54de0559227039554d606085dea107420c38353298bee4ca250bc1fb142d54ce2e08a6c82670f4c09955318b6a348a926c3d5249954be860837caa5b42049e7459b87fa0d5c86780330b36031c2189208aa5704f41338382aa530f6c93355278b8a5022a92d16f2a4701540e6551b87ba1c3aa8cc69128314a261f9928907dd125e24b861e90c310ac1e5485f86420c7c05c482b8d1e365a391c30f07d91b1e430885f109a420438e87230d8e20aa8a8c42322a1543629a8500aa030abc33554f58a9e1aeaa6fc2810c7d51f61149520a87317dc30f54178d0e4e7aa0ac6870c454fd60fd843ca2df07248b781cca75f013c15352a38bee4a8a9c2c25f0c4547068e0836aa3c30d3c3748390803f024c00f879e9e9b26041f6459b9e9a166a8a7c4b70c79433e04980291839432e0af83ac920317f4126862082e705cc24c849309220ff4480835702824bac1c182530b363d96050895d0b72259a480c173120215a492881a50b5e1f5629a90708f4315142a38b9c840304d43ea9211039905ce1fe90cb0f42080486583fd229e162c2a9858f046a05cc8678569034a15ec2d791e1288e502c9c28bcb0b722eb45ce8a21170a2ed42a3814f1ec94e162a98bc117622f745c38a231742) (ReplayFast.packedGroup 6 0x30d4374834d06ae2f5c881811d0af60ff40d2819b040220b211ac04702e6019460f94e680cb011c0b98065046a1034a484235808e05cc60f949080cb05cc023949100ca011c0b983fd0ad2069460f924f2a0e16bc1a685d727a2047411a836d0fb621fc2dc907b182508d62b483d7008e05cc083c5b9176501960b98047079616e469640478796011c1ab835d00ca041c5ed85e91b35041e15881070be20194023835d05ae08d4023840d8dba5292158c065008e0d5ca348065008e0d5c083823506ba2e1c3748be10dba0ff40d2924f0b5e16fc27682b0846b11ac206810700ca011c1ae823488d7011c1ab806528d210360838065008e0d741a686dd034a493c2d785d72a3a4f4408e9103008e0d741ab83fd034a45441e586dd249e175c2d793d1026a4b9c032834d2112102c5764107879652b402386dd294a0f2ca5683cb00ca011c1ab8bdf16f20d7461e83fd034a45446aa86f5020d0196032804706ba1034235859b0b6630bca428b6a8b370d741a686dd034a493c2d7853527a2047488186e70dd2308a235c065079634e2206c065008e0d5c5ea40ff81fe1e6a158c70710ee21d44269081246e43c488242238b72303a032c065008e0d7436e82b10336088c2d986c68447011c1ab86dd0562066c11142b185620194023835d081a16cc4de440d8562011c1ab822285630194023835d06c61b6c1a686dd07fa0694a52924f0b5e175c9e8811d056216e41b687db10fe191ca2391eb20f630521a8c40b25c10ac6023835d06ae1b740d294a5249e175c2d793d1026a4b9c032834d0b722bb4205909e80cb0f2c02380650dba52b40cdc3fd034a4544a524107808e1b741a685f1048220fc427835d06ae0d941b183cb02e606942d784ed02ca48dc33482b1020d019603283cb0b722d62032c3cb00ca16e4a5680470dba0f2c1a685f1048220fc427835d06ae0d941b18173034a16bc2768165246e19a415881071a121bd460d41078be220fc427924103560dac3eb87d110821d4495e846b090a15ec09a813f0b260f7c13484c11eea3ccc083806103361e5c8a5874b254200f47ec84e11c3101960238357079616e45dd40479256011c0324235846a5452023c04716e2166c4958c1f06a24a5c2ae840d23aa1c042e585b50c8e34722e5c047252e157420691d50e02107c5b88c1f07fa47021a8c5f105af08d45af8b65166a15844334235a90a544a023c92b008e019660f94dc808f24ac60f951516e2166c11a8c1f1256433c8fd8ac30b3624ac0b987bf0b92158412086e30be21c1ca1e887710ea21e408e883d10d6420486682d7257a0d441a985cb220a160c18f8321008e105403291b0a3f716d463550cfa90a090461486471ad21c0414386e30e0e50f443b811d107a4af4242857b1a271b6431d42359256307ca8a8b71183e344c9e4859b16e224ac11a94852a21344e2cd892b1ae208d4a428c28935318044d44b7192560f2c60f95311add26fe30194de8b3724ac1fe859b17b605041c190c1034a53722cdcc1f1256166ca3449b3a19a42042b085c90b0a1c840a3938a8b370ff40a0837f079a26fc4d986e324ca26cc1fe814106fe0e0c11d8719081a20f495e84850af615ac2cd49b3936616544df892b16e224ac32393c907fa05041c1837f081a433c1e593c51a2526ce495840d07fa433c1e58c1f179a26cc0a0837f1a260e0a4dfc92b079626fc5ef51678dda053c9ec8b7ba2ce16124dfc92b07960ff40a0838306fe277420690cf1a2524ae2d9892a910f1b8c443492b96f626fc495840d183e088c1fe86c7083e4a5c2ae91d50e02470632386511afa465e1e0918a8d8f4354363518b8e82523a6a8d163285e22325bdcb7b137e10341fe91970dc6307c6a88cb716d61c1c43b8875109a42049e7910516d2102c3808287243135462dc8d510482465c60f89bf0dc653a4383943d10ee21d443e88790caa194408e87d3109a4204866883905ae0dac18f83210d9e53bc9208cfd0dc617148b185830a7a105421a80650d36462c2f55197983e2dec9e4823587fa08d286ad48519192dee6a889bf183e26f62dc8b4d137a090486a91970be22dec2af86cf0af61214421c8432579465e4de9483185d2dee5bd8c0ea1ab26f4a6b4d519256307c11149bf937e06941e594ac937f0f2c4df94ac98d30d3c6344c9183f6053c7924c1f834a26fe1fe83ef0ad24944a52872b146524ae1fe814106fe0f34495459b8496096c1dd859a925716cc099892a937b1b9c3748c1e925735441fe814106fe0eec1fe8141070643040d2837f081a433c1e5824b04b624ac37489bd137e32424dec3fd02821c1c43b883d070643040d2823b081a433c95e8647090a15ec2b590790b364d444de492b9256344a6a8c3cb07fa05041c190c1034a52b2689c3d31923096c1258b7520f215ec61cc48d0b252dd6125825b00652d5638082870c0212c431f4a7d88620c6431e49d78e724c2c35e91e50d75273e07186b10602443a433c6e9294117a65ba9485187108d621586ff046a0f1c2f44861868e12262a886be87af069480c835707fa28cc395924e879705cc24483cb07ae346c43394e487af0f2c24481731a360f5c43094af29c90f5e1e5848902e6346ca7283cb091205cc61a89cf034a52bc2b4925107ae35342d7858f0bae2f5c37a8aed27a229e41a7840b023a))))) (q (q (q (ReplayFast.packedGroup 6 0x266a4e8c0a112e5272e45f85c5115915660fb80a10ab21d1c37b899d8b1625ce4b185c512e9259e45e81f7017a01a4010801511ba051410781f102423b4a4a8c067068a01ac1538015004649ccaaf868704d115664d58559078224f41ec88bd029e01ac034890b0dfa27d44a886270c563d124a8c06d00d601a41cb492f8a8a264a485c06d00d618f43814559814225cc4d581f7019201a448589fb0ab2177c4ff88b11eb2163445e814f127a1c044fa869520a1156637e89f513f607dc06480bd00da01ac4c985590a8a41147fa8633209d242e0358067068a0aaa467c337054522c64ff85c513551e4e49385c5127d07de0fb899c86a701b4035863c83ef01ac0fb89d100da18f20fbc1f70f260d4c497479383ee55844ee86e700d601a403388cf078e0f041dd80a111622544485896720fe21fc3fb87930c8e272caad86db0da60edc205843708720c740b49177054d1e4eab0879313b9233eab089dd0f26233cab089dd13b2191c4e549d9aab6510a467c06b00d2226e36d86d307651e4e32589d886a7053c1a988b083ef01b4035879303ee01b403486290c563da21a9c0a10b1a259a136c03b259e484a10ec0dd01c205d20fbc06b00d23ce40fb956113ba1b9c1e383d3125e4b7c48541f780d2019c0358de72ac2277437380c9002a008c458859309823ce40fb821d023a05bc7a18f210bb209b48978ff30ad20f3422887170af63cdc2718493054e3d0413486b30d12276210ec06900da01ac79f85272ac2277445885930982019c6f386e7113601740fb803902de3c84897844508a23cec7f581e301b60bfc8c441f780d601a4458806d1e7e019c6f380bd1daa15e479e8467007a07dc48583cd0282254410a88cf03de3c820fbc8b100d2019c0358de72ac2277444d80bd00ba4b7c49783c112a20854790943d220607dc10e8353255601da96fc34f25be0e52ab0c0a10b16259aaafc6890e820cfc35e555da2520bdaaadc49327415566036806b00d21c04a2c86db076d49161fd9244aaaf1c049a04c238bee01b40358c22a6ef1a2c9bb8620aaab2dec1609470aaa71a1c710c493260d1ece10c87b31c4155360b4954ca9e31ceca7855518d0219e2032c73900c9166e1ff859aaa57101ca95554f8d164f9221fc3fb087d4e263459388a71b0fe49c64179821205e29c7c063271d3f1e0478fc6a263018489850e383a2438a90ec1d524394ca637c9328a22718cc8898302aa9b074c9b1554989a200f403a55458c0212daa9bc04b01094a3e202928eaa634c2c97b91e50d7954be30d94e1091d547612a90a2aa2f1a1c30e55118242440aa78c3f72a2d53be61281cea9d31c4c36254e587620a441db545582b60eca8f4c6d50dae046a00fc3fd0126025406191e9003d4a4634394e128aa102412c833b28a2188c30e82f7012a17ec02a80a329024a440109218a9bf1c04143863aa9bb17ec248861a9bd705bc0b48deaa9af1a1ca6ac499270952862fe824d04fe0d7c11c5499875a0a3c30e948f8db61b4c1d8548b84fe08e2a41c19320ea0aa2a40c7410d795166380863ea8ab1a1c1fe80470bf2186c30e825f049a1244939943b1eca48664c09218a13f126484f543ba5d604d42cf5219a0f2486401953898bfa094430e4d4ba8aa352c6b7516b806606843cf4bb98de22ee221dd16b08753bb67768e052712376aa17c4910ad615eaa00c093012a0fca9f7c713039d40be817903f0e3641029bdc09726f54f1638986bc97ef068c5fb53b5861e19e29d4c05b0c354e361ab837ea71704440b0537b88e600ca9b1c0fd02ad4ce623f84fea5bb057c1d947558eaa0daa3cbc6dd0db61e5a07fc30501fd4b6e3779270a57b4ea47025291845a155435f524b8ae2068c9259265aa1a16ba925c5a90b5614040d1822ca27f51b489f9270a4931b5c99c8980a48306942b485df0b55486609683fd0342046c0e48181105947ee37192dd21d947ae38090f10dbd47061d981150dbd46c67ba904ca2a3132426a8e328257187436d85fb0bfa0e0c095803286b30d641ad8032a13f101c248909ea1e30d7c1b08032a19f14c42aa4feb9fd6160479b50838dc6420a2a4c6e30a91431e03193b4a13f05047ec50899fee38e480e8f5910ba3eaa6a5c5c51a9531de63b85b919253f66982838306b200ca7bad04f0e3640ca4f0c9e1138e17044d64f338dba0eba532ca6514e217245334a7794ee38662e08a6e9aab1c0c36f4d0999f2150469e4c2f8fc22232087c6fb183d0436086810f0dbd08063718200984b030410a4c238df218fa60fc361075d081610280cc9837028c0e54bf78ae216aa5dcc6e51abd2dfe2fc8b7b8d0a49225b8cbb90a822e9a5b5c547291a32ba5afc42101990cf620480a3067a0bca576d24f272e15bc2804a3198b62fdc0a78a3094eb1b8c3738d62937b1b8c3748c549367191c3288bea925706942d7484181d6484241fca750b6a298241ec0bf08611efe5bf824117d91e6e11d82a28f2f120c4c046c788e212ea334c5f10cd117a63248db28b971bb44d942d78b920b5a2cdc3cd24cd11ae1898430881b2dd41be43d7882210da1e5c0d900ed0b5e2b090c685632e041208bf0846b1bb45bd871c84031bb43778c24833710448a2941882e703042f04065885a1cba023c04700ca05cc68d85b51ace08d436e8173008e0f2c0328d8d06ba) (ReplayFast.packedGroup 6 0x1d42112c3d91295087601281f7024617141c3907f10ea420405087050192177c036806900ce0f7c10e8353117250244a888ba843b41fc43a908122c6105c2e2854910fa20e43ac87dd0dce053c1ca8df31ece18ac2948e3f043a07e42f541fd9da607da0f2c1f720fe21d484080c90bbe07940a48ed283cb07dc06485df1da641fc43a908100da01ac03485c522c6411c7fb840b0c560eb431e8936829301ac2e2814922c507062ff8b7a824725dc0fb4025804a26ac3a3877f03ed00960fb80251232246c2e28746804b07dc0508025133a1d1a012c1e50382053c11281670192177c0fb806d00d601a403380251162259c11a83c51eb237cc7a18f671dba11440918f4f24a213fc06d8f6d0c5648aa0e0c22503ca03242ef805d03ee01a40e088b1127a08d40fe84a507823d62252c06702d60f0471c41fd878a01ac03481fd088a4d1a1e2c06926ea0f1477a816d1db90f160b5816f1e5508d60b381f7017a01a410a895926ea07ec77a816b1e55070606485df03ee1d1c4cd879303820f249ad41c182ce01ac03483c5270e0ecc9be86dd0b524a342c581c10af508960fb82250efe22c2112c021002a07940b38579028a03242ef805d03ee1d1c4ff85930982089449e806b00d2008492891d506ba270c4ac83b70b96102c87342258dda2464036806b00d20d3c0a78f431ece3d8c23392511386158416b8235104214a4889822510d5128e37692e322c507f603481fd25de24f20fec91913fe01ac03483ad0766102c1a6897b22c507960f285e303ee1d1c2c889d083cb07dc45e89cb0e8d05264ec8ff680bb15640f281fd094a1d1c42e805d0dfe509c2c68148873f1b5c36a81a5249e0ff491d4149927a07dc05e80690f35017602e855903ca129406485df0e8e07f40fb806d02923eec0fd85e311790526252806d0192177c02e8559225e411a02ec55903ca129406485df0e8e07f40fb80bd00d6509c02e858d117a08540fd8f9480bb07942528747284e16342ac81e5094a217406485df0e8e27fc0fe8919113a07dc05e806900ce017445e821503f638447958fab02d61c740a7814907be3bd44458701073e15e43e989f51f5e3ed41b884a3007a1eca42ec1e5094a1d1c4d544a583ca07dc25289ab0dee1dfe050899c894b15640f281fd03ee02f403484a511621bfc49e877f0f3722f410a83df19211dfe25281e50bc71634a1344a583ee15640f281fd0dee02844b985910df607dc2e286f7127e02f40348215139607ec0a7870b1e4907f60fb89590e8e1bdc4ad85c5129107962ac81fd129215640fe84a5114a23e40f281f70e0a1b842e2895b0dfe24741ef834f1d664d6a252c559129607f60fb85b3094a07940fb80a103fa259445785c1115907f60f284a50bc61b840fb81fd0e0e21fc3fb87050ab201ac033816703f610f418e83df26b604743cd943c8bc71bfc4cd44a583ee07942f281e50b7e07dc2dd85b90bc61dfc36a84a48eff07dc0f285c512461bfc4cb45e383ca07dc0fe85e30b761b8405085bf0daa0e1c1a79103023a15ec3bf924f118d1dfe3828559017a163410a83df09c63ea2252d24f119907f60f285bf03ee1b5448385c11212493c46041e5914607dc2ac80c903ca1bfc2ef81fd081f16e44a141fd870e1b84383887f0fee01ac034806703fa10e421b81e7063a42241cf8ffd1c8221747ae41fd80d601a420583c70759079605088a303ca163449041e592c6079437e86e10e0e21d484080a111464f642c6897483cb07dc370870710fa258c2dd890b10ea43343ee88770fa602844518167138e23f4490896f112a0d3ca3691030efe079425281eb90fe1fdc43e883903fa17ac071843c83cb07ac0a9840f21c607923bfc0fd0aca1612252c045014201b4035806700ba04943bd877f0eca01d425285831c3e158c96744a5894a128c99e49c78b1a228a4b1c8a30ab2252e2c694249217258c45148c59eb24dfc71c48a39146242c2ac80bd042a1b840fb85bb0142032438c85df00da01ac03389ad118a16cc920894a935b221c2a4830d03f63e547dd8e11283a14a431590c49217228c38c81f70daa03249b748a38e0a1564451890b07be26b49ad88ac935b228c48586e1023a241c9ac892692171bfc4d648a38ab202f410a81f7019201b403588a30e021bfc4fb895b0bbe22fc0fd8f950c563eea451c90b0ab202f410a870503ee03241ef88a312b6177c45f81fb1f55228e37081f70ab202f410a89c71142228c2dd834f113e440c08e9542938f1bf438283df0dae008400a9387028a27844e3872b034a379e1fe83ee93c301a447c8c9111ed242e2ac80bd042a07dc38280c900d2176448586fd0dfe0f7c4e388f71eb2053c45049c780da01ac03480671eb2411c7fb8e391f5615fc0b688b91bce228a485c5b3138d23263a092868ab323240fb8ed30ab21c14464890b13c215640358069285a102c4434ed5840e04d40cb48c9a7ee07dc06485d91daa16ec2dc88c89e7716e44914ed58dae1b5449585a52179396603680671ca218cc72c49e193c23b524b2c58d12c9258e050858d12c53cde32388b49dab07dc76a89778b7225da76ac1f70b8a3b4e2dc89969bcf18c443348c38b76230a4f0c5bf27ed27762c688fc93b301a41c68f58925f24bc4fd471d8dc21c8438e838d0c6624f438089f4933707dc4f085c50b86)) (q (ReplayFast.packedGroup 6 0x9742fb861f282e2d5c451c65709262d0a1dfc8a516b20efc37d870f0e26480c87a805711462d5c1aa88e711d649345a886530c8a2d0c5a98b55050e2dd441283b2914b2294450c8a116a522961dd835511ce23ac3808287076622945a8865516862d54851825b16ea0fe441248a584ba17dc1be87150c39228e1df90ee9143191c327864b16a22d0c5ab825d112f1a1c3abc4930c451c962d98b4e8d6b17dc5a8865116ae17fc3008b4f0db21c9498585a916b6511c28085c50a5a1ad2392c5f716a219545a1865116ae1b4c39288e711d6175c430806501991c962df85f716a219545a1865116ae2d6c2ef84b30a621ad635f863d063a0d1459b828726ca2cc2240c6d90b5616bc240950c8c2b4b5c39045ef8a6a13fa285cac9112e1c542f786150e4a2c3c35a850b16191ad61ed83452a520ab407694068a172b9c584850b16161a0c452450b8e221c5458488a1066e0c7434a86ab07b6198c346939924fe1b5c369861f0a164b1c205845d20ea0fb40e182a88a17222c447884d0eae4c0c28586b491430f6c2318645160e49fc15686d320ea187a392c6151612225c392864b16191c963438647160d185644b85ef0e2a2b2491f8b0f0c2a1a241a2868715462c1c4509267055a03b4107808311462b6230acac9112e17bc586923f161e185458387250cae2b62392c5f70926187a30ac651161d17be564823b0c2a2c1c2f78b09247e2c3c392865116191c962f78b09247e2c3c38a871111a607dc34483451546195456c88a10e4a116a450c3c1079a2adca428aaa8e4b0d1493388a10d7d17be38a87110dd617bc3228b0d068a1a045858699118e191c22d8b0f08162304a3f8aab156e0d3c57b872506d5231e1ed8647161d185638a87110d161a0c126825d0d0e18545858aab161a231c58488cd069e2adc1e0841f252e548422d48cd8be61bac12e8aab289e1f5c3e8885121021d4498194090abe165c27685bf0b522bfa463c25d155608ec91f8b0f29be43fc55b48c18e2a0d142cd927f0dae0dfc0c488bf841e03d435f48a18a9e03d4066820f0632441a44ec5ff0c7521761ff885c912f2b2444e88770fa6225c45f8b07247e2c243228b0d068a228245fc3db273249fc55b86d70da6442c30e94531555225e44b8ac89163150c57348af87fe097442e48ad89fa16a244bcb0f115a2c1c3288896915b2c3c44b864b0cae2c247108ad8913b22749398b0d115a2c3c325865116124e7c58348ada47e0f6c93f8b090da61874452c645160d228e3248655161248fc587489d913a22944568b0d11460d143a08b0904762a8c1ed947f24fe1b1455b86d30a762bdc4508b0704ba186c555848509c62104847834f15b20dac25087d713423ae440582cf09ae404403781c305551c963e890810fba1d44392857d072522b64528b090c96519458748a5a47e228a44ec337113a2c1c45088a3a1da2c3a450d23f0e7e2c2432286bd1619227619b840104b20bbc44a8b0f0c3a17dc584864b112f49cc5864895a47e0f6c9cc81c305490f0e1e1820708b10ee61dc90f490bb0ee4901482180b64dea3d9c0690f3e0444019479b8dde44fa3bfc2fd21891cc637792e321d11c7616282b9008d18b604980f5226d178e071919c8aff017c8c4455981e2019c8d14235812a0c54066422589b2485210ec1e1239507a60b7816d1dad07962fc867882930f0c99b412380d2019c76a405d8246052401281e900ba162c47e405d83ca053c39b805d0e8e16fc398840b03ee1bd4050834f07261f843f9858b2a1e43944a041e982920e1c0f488a1117a41fc43b87d3043a0f7ca36823b00d6019c154421d804a1cec02e935c83d3164c0a480250e3208740f48919046a124c112891084db036c03b42258ca2254448b41e9804a1c640a4821d0b2601741a781e9044a08d64a88e2c844b121424989ef046a0894a3c423580da01ac2f685ef0c7e27d2112c06b00ce08ec6e981f9866e0a9a0f4c149069e009438c821d0e76053c2c986f5014201740fb907f25c221dc43a887d08161f4c3ee90cd0eb220e439883950b7e0c2486485890aca158c41484e303d205d42f580dd0b7243fc44b826c83d30284034806703d207e4881816f1be2146c3159440843b053c1c380a103ee02f4035806900ce08541ef938713c23c946f68f390af20d3c0fd81e903f23d4c4ac803d25c20c2420d91910fd107960509390829300940fb93491e75009602e81f700d601a4012812320fe21d484081e51236458c2058149268e23da0fec403119105260f281f70192177c01281231236277445085c520fe21d486690810292087436790c883cb048c01280c90bbe07dc0f281fd0ab208d40b3818d03260f1c112893e846b0094091805d03ca07f42ac81f720fe21d484087050192177c76985c5281208d449c895107bd15660fb907f10fe1fdc06485df0ab20f041e3912f0afe22fc4fb895b03f610e420595588aff0284373806d00d6019c2e2835312ae26b445c455986a624da252c4930d164c1a11ad07f10ea4204373806d00d601a42e291630a92102c1db834d26e208d2112c0a100d601a403385c50a9212947a18f951c46089477f44a580da01a43198e591f763d9c78a822581b221b401c902683fb009409181e503ee41fc43a9081069e07f4a768225043908d6036806b00d2400c7a1862d0afe) (q (ReplayFast.packedGroup 6 0x32f2815d02b196216f41fe8ad8a05716ec2dc83fd15a9409e52185b9148d2ace60185bd15654086340946a9be34b946f8947b0b7e1d1a808c2870555261604b809501260fd436e85ae92ff4b9c80889850b6625fa808c5b50b7226da802c091012a479a7ffc40702824baa4bbc97727b13ff6389859e9df30b441678ef89fe70fdca004fef86761af27f5c68523c53ed636b86db0c71266e01b8661133621243b44faf9f4605b47a84f0582d63c127cac4cd2041385e06292f29b930d74a004dc78c56394a4b2c6db0c3d1e763ce89649b8b371c70b8dc5059a372270bc2cf05a2385a7b7c5730dbd3db638a879e9ed33fbc315902a9ec71b5c8cd4f5d9cc2183c7364f538056005c24d4f4f880248f27a2c095012646d27a1c3f707e1389e04a809307f249f270ac86f1003200498c4dc79b8e38541698e269e831bf49914f3f8d124a0a563cac70b7616dc63f4f3d8066069c3cf4f3b812a025c8ee4f338d1612649f64f2b85820fec21f82f501d244a278ac40504aa0bba77fc6ed029e104421b83930fe53bd607692c0936726cc5f1864b17c93b8e2d285d89dbb0694a2f4ed78e3a033276ac2c1252d142e2858b109da708a44104eb9805a0a32759c4110e613a7658f864516493966199828305551b162a886c494ef03a40e74a6594ca29dc5414e2d8e020eda6f8c6810e6e1aec4fb86bc9bd717fc33c4dd381460bda648c3b32382057a212c73b0802109491e4b5b857a42b25a9c01b239d2d4652b85bd14112d2e18c93e0966f1c142c94b3184b22ca6345861c961703b41074ac98e6e4ca4a3d4aab8e721a1ca9886ba95431a1c35d4a35854a0a9c04183de942b14d490f47c98dfa18ea193c0db01be038c707424581b60bec10d803b059a0c9c3e4824493ff1c540e549f7a8f6479486949e18d2219aa4eec057214205140d383ee93b317fcaa849d18776480a4e3d0310c563fc24e1c30904f126b636a8f3293430bf4485c62b1215267629493a29337034403b49978a5e12f24bdc3c1050e0a921c9c7e110460e4c367858692ef4d8498041b183623ffc3139004836318ac3149066835b25dc0d881ad1d3925de74681b31edd25964b28e6e92cf3b840d78eee92cb3bc40d78ee292c700b40a2495b8bf21a0c9da91a492b3100c0e5495787ee11724a8c5950351252e3158e3e89b313648fe49498a5a41c249fc019127d07a60f48deb1bb1250e02d8033092223e24a0c08d01163a2a3dcc21b059a1ee249fc02f093524e60b48e68926f2c2450681fb1599248e56d865316392476088815e9237012c85a491981da085248bc53308f212fa488c62926561ed4424865a921748d425488eb801a004444448e78b8a234e46981fb03ea281a469ca3503e22b12460c8c1192629040f88ad29183230458881ef150523060fd81f51421229624085af0b561f5430f41e58d060792451c52b0d511c9603080630729183634491ba8bdb1e143a5856326c50efe4698b59077e2d5c328864b16a22d4c2fb85ed0c3e08ec39245ed91a62d641df8b570ca2228c5a843bf91a62d645a586e7077e2ca42f68b430caa193c5a88b530bee505c11d915d114917b65a785ed0b1a183439288d316b22d2c50a8b3720fe21fc3fb887d0eb2130435581fb21ca10f417f88c10af604740bb803b11cb036c8bd8076918315a4460472591a62d645a583bf16521b9ca1e811d0af615a439248c18b662d32306c60d16a21ad634392728c1b0d144698b590b1a285447388eb0c8e2d4c3068b3107820a1c3808b5505560a9402690f1083e0eba306c8d316b2191c1df8b290d6a090c11e860d1696053c1df8b29069e234c5ac86e711d2239483f92e110ea1f741ca830904ea1eb443385630aca1d2235ac3bf1652234c87f8b588bdb234c5ac85ed16a6191c2498b508bdb234c5ac83bf1652242c59885ed0dfa2d6c876887710ea1f4c84088c1166e1d0435a8aa10806231e38b8681008d1ad686d81210b1a28522f6c5ed0db6136c31c45ed92162cc424a8b4b11a62d642f686b5169917b65a5856111a62d641df8b2911ce23ac46385ed10cd242e246849511ce23ac380828721e224445a6891716b64bdc430863d085e242a48bcb4b11a62d642e5887520fd2446246849511d6239c87887011696234c5ac86b58ad21ad436f490b89660332483c23b21fd152e28c854a8e4b1c945a648f980b609a2469cb4b169e234c47c83c9166123e62c78a1511a60efc594834f0dea053c1ed8b3711f22d6c48389098816434a483c34f21c2439247cc4110945234e1df8b29268a2d6c469870f0df61be45988b5316960d3c2c5858f168628545a7864d0c92053c5ab8b5109461a1c2089273166d234e9a28b5b0e221cf439f8b4f166e162c5a58b571686194c5a8864d16a617dc30e823b077e2ca42e28c71114b537c59843bf877e2d644508b5111a61cf45ab86531149234e1df8b5911422d441ea870f0df22d4c32488a58b162d0a450c3d504ba22841be87150e26452430e48a18dae1b6c38787110c390efe45083bf1662239c47588a516a2194432a8b571686234c59b88f916b64bdc4eb8681169e16ec0238aa091f3532c5a748f78822420a469c8e711d60ffc1a283cd2316218435f854f019a137e18c863d09be0aaa466c357216d231e36f863b050241e2460c6fd16962d6ca768b4e914b) (ReplayFast.packedGroup 6 0x4cbc1644637a36a18da3a6c52923c636fc26586270e9918de08a8113005a0a344008e6f0c6b18d431b86de900300b41468e770c4a044472e93ed093a510484e8dbf1002510c0ee8e750a6a14c47388e732436438a400c52901f64d74739852d0a6239c473a846d099a20042545443a13a36fc73b85290c4a022c8c154419cee008401380cd288236fc8f180f11ce551060138021019a033c016828d1cee14a431281111cba022c9f69183004e008406681d11cbe1b2496290e2a7db4fb473b54258bbe39d2a03ce730d9203c472f8dbf02da133403d521b9cde0a3414786252952398490d8dbea7db501c9f651a78042009c07891a6a80f0c0499953f99cea4c6473853f7a65e15741fa53ed9cc64f861858e76a76b1cb43698676a427078c0ae839d1cd5171e314830b04ea1ed440e87ed0b8d008e01692130c4a008c1408e6280474ed49ae82170052008c18593e1011a023c7328e71061e08a42998e61249a03346df80f31cbe09d40b691270ebe45e29f0c30b0a3e4d7410b8888a76b00a401181e103a6077c73a8e5f1cd614dc9ed4103861616043198102a747147c29485251ce639bc738809710d14e4628f830d22994e0e0c09140a6ff445c361537d89c242629bac01d01094d7606e80e126b942de18590b68a3b135428e537189ba265a9b7c0df01b64d7672f8f5d1b7d4bbe18092eea6b748c4737451d8a3a15fa9acc5290a3e14947378e731ce24d2626e9098a68f1604255533da13a36fa999ce6726530a5473452ef8d5e0caa89fc06d12fe033495782f906320c4c7328e631cce088495682750f6a1fb48ef8667227e39c22e3c30b0a2e14dc29785330d4e39d47398e7109aa037428c85c70a994bae0b3815503a6064c72f46b981e61ae28d1ce6d08ce468a8f1c2970bc6399a7aecf5d213b0a647344f5da0ea39dc9758e630c52064484e8e611eba244499584c10f6a212459b8658a13b0644076804d258242742708e7323c639ba975c6af23b924467308f5d12214b8e26084d3097211c473652ad8c5239da89bc3151cca02341888e671cee018417c80cb01c6147c35887790ee21fb43ca86a30d4e199c38c871b1ce239d42f085950b4a3974956819e84f7077c030838d226e45348aa87af001e09ea89bc00900164e0a857c6b101c60be418c83171cc6399489b8e610f5642bc8dd52df811a0884999410384f61e1c08152d78d624fe2101d2ab04054b3e72d83a91cd54ac673889171cdd4aae0b3816d254f058472d42b385f60aca93ec581242549ce73482911cc1201e8978e6082af201440390a5222e055c0078274a49b019c07780cca483075417f883a860b0234182914c82ff05fc734523d8a3e39da845c479211548ee23a92a6874339a41d08e5aa43700ec915521382ca396a901c4511cd1479e06e8076a3c741d473684671cee178c3568e67053a468a8eece67054239a28eac62b04e9473e26584c31b7e41d473651cb8e7250c28ddc2cd065146d61d08e68a347189c7368f5d098a4a84a4e865a8d430f9438c80c107c20c5c16e8ce50696198c35586a11ced467604693b2a26f462c89b519b8c6614a48a587af095246460088302832b0654734518b81c60c2c265899c90b30b3442c51898d5e18a44bf82fd00c6085c0058011000a0884732831705920b2c1f483291cba1f2c8a58763254201dc7378dbf231239d429581dd2291462603683170a6e15649578e7301da147c4e781d11cbd45ee3578629229245de046808b22bb39941f48e5ca2930bf403188890eee443c10b822110620b2c73286a307c20fa433183e5183942de3149113216d44fe299806d0d5e18a417e92af1cca1eac3da87ed0d46198ca2351379b7e44be14f8e68a2371abc31480b505fa39cc2f18e6f00da14cc23c9093225e39ac88d92af1cca1eac3da87ed0d46198c280512f83c6076c73a85a51cb9446e73985e31cde11e4036831d0d5e25fc17e826b223639740e881d903ba397c72d8e750b42245c897815f02c600648f585ff090144be076817f0555446e31480b50b4a39d41f48e650f561ed440e87ed0a9a171c35351138002002c88d4519811e14643b751078a324264738481b8a6e177a3e7c3fd039d1f1e38c85de8bc7189c26486b101c6146c3e384a92296178a3e3c6b101c6132428d87c70bc7206c2f147c78022001c358830101c61f1c19482cb0c4e132428d87630f5e01dc13a8dbf1cc60a4c73082cd1cca1574331921b101a20642f147c78c4e132418086b101c6146c3e587c70f9e452c406881d254212ac90d86a70a9a119423685c50cc639c4a868e74a1c7399c18080e30996267473190e321cf0a4473450e39cce132c358851b01c6398401d80770ed220742f1c5e30b721532870c16321930614734482d8a5239da0aed0c91cbe05740bf81111cba076c7358445105a0842864c1d11cba06149c550c592fe1ab43578e731cce0c4c43448418c66119c29484ac85cf0b9c4204f158d120cec78a4f3188aa0ab2740d07b188d39f673e82d1059a3a0273ece7d059e3cc2726ce4d1c6142f623d857a9e2f42f478b85111ce542f628a85091ce1204606e88110a9714242a550b786161dba85ac3072561227637c889c966b2e1c59a8241186942860789536a04340846f893dca11f07bc0cd50898d024ed435e502ba0561c5a833ccdf0b72)))) (q (q (ReplayFast.packedGroup 6 0x36fa0aec0b91cb601849f6802f02ba145c29b85330a5e39d47388e731cee0784047935d0ef220740ed84bb0982136c73686ad0a95076e0ae85371cea02e472d851703c214bc739935d01f64fb42998e71011e4554898816700c21de440e8777106239dc06080190c4a12cc0428dbf09aa1ab42a685c50d4d057601784b703b642943b284e11b7e0894731815d1cce136c354d2231cd905760ae83110bab4e8c73b422589c236fc0ed90a50eca1e2488b84c127da16c41128e6701660572112c4c127da089403b45b184da0896002827283b702e472d82251cd616c405a81e103a639d472f81db1cc617543648637a27e39da2eac15d1cce4fb401784bf0c4a09e473b87b50d621fb43e386a68b63089473584c10172396c9f680fb005e0084013815509c212fc6df862502da48c426e8e5f1cd239b473993db007a4d7491e8e6703e61acc731857f07361afc49d4225898202e472d93ed005e077c25f862509c236fc91884dd1cda39cc91e803d26ba05740f98e671cc61acc2bf86bf050e24ea0f9d1131109057605c8e5b00c24fb401781f306220c4c1878e631cd639940ef808d02ba45349ae92071ce507ce05c8e5b27da03ec0108027019a21a492680cf01e639cc6df8e5f02da074c0aa9131214a00043b284d500e9076e05c8e5b005e07840ec8e751cba48a408b8635097d06169948e6282bb1ebc8d486c2822714dc2998e750b3a39c2088c38d04e502e673b80b90226399c0888313061e44ea089c1131cde057473180b9019600bc14284be8227057473181851b7e017c0888e5d01720c6473583151cca4dbc08980bf01164fb407d85290eee44943e681ab03b610cc21a8e5f23f239a20edd36f25dd061605c815d1cc60c6418a8e651cd63d7472f843526de1ee41498e6082bb4dbc08981111cba022c0ae8e750a5606146df862926de076a0f6d36f0c66076e9b6880683a301ec26084b682bb4dbc9f6802f003200b40ae851f0a5214943de8e731cde39c431291d7044a422c2608e6d1b7e1abc91189110ebe1d9c89387cd108e09e4194865b070e0b2c30581631cd20f4c134415d80c64dbc08980b90222397404593ed0eee1f3488b815d1cd606146df8f5d1cbe1abc43d41858226044472e808b27da02e4065802f030a39bc31981ec830b12fc25b862509821dba0aec0cb017e0c5c7328221060644fc73741138172032c05f81111cba4fb40108027016202d40ee81d103b639d472f8e6b1eba4f6c18c8e771b7e399c731913f1cde26748c584c1219e39ca05cc02f0042009c31b8e6302ba03340678e77022639c40f98e6f0172397c07a86b91cce061425b84c122350616013802102ba033405c8e5f0d9239dc35c8e670d62147c06781851cd618dc73181111cba022c2d891488173044c7388e770c6e02e4295851f0f7a44cc73a8e730bfe1f249ee45b183e639bc08982b79ce2189448b40b9822239740e886371cc639dc31486371cc6018c0888e5d01164fb4013802102ba03340678777106202e43cc81f31cde044c7388e77030a39ac07d802f033e16542838663218a1a8a0f9ce77004e00840ae80cd019e18dc73181111cba4fb4319852903e5044e73b80270042057406680cf0c6e398c0888e5d27da14940898e6f0c6607ce15b8e5f03a207ca15bc0cf1eba1b240ced1cf133a36fa089c19d0e3239dc29280270042057406680cf030a39ac31b8e6300c6044472e811502264fb401784bf096e189437e84c10dbe17fc8628fc70d4e074442a8e5f0f5e1ae413a91891ccd067673b852509da009c010815d019a033c31b8e630222397408a93ed01f606748e88e7483e7022c0f6c885070e43820cec0630116077405c8799263105760ae81851cd618dc088811526ba39cc298852d0b6206746df80db01b2399c72f84492705067672e935d1ce614b473885311cea16742978e771eba071c31e8f5d1cbe398c9ae8e730a5e39bc3198b0103da0654539415d830a39ac0ce8e69073a05720cec5170c6e398c03181111cba022c9f680190eee453488b914b1cee0674299852d1cde39cc31991910a2e0304254885b098236fc0c18084833b044472e808b27da145c31b8e6300c602e43cc8e77229a452c06080fb003239c498c8e750a6e14c47378e730c6611b48c684a91b7e1304870815b010906160888e5d03b6102c31b8e6302264fb407d8021004e00b473b8185019e4d740668e730a5e14c42968e6f1cea39c4319871b0b3a067442b8813114621cc33188011cc906769ae8e730a6239d42968e710b3a02cc3cc882f033a17540d581f32786397a0c2ce770d52044472e808b27da076c31b8e6300c61ef43bb8831030a39d4314871b27da228c33182b6830b1ef401791ff1cde39a450a818502c5285631b8e630c66044472e808b27da076c9e047bd8a52149495846a99cee18dc7318063022218943de86fd056e1aa428b852b28491aa633186251cee39740ed840b01164fb4017801900421ddc05c88310f321aa438d8e75236a3db450a51b583b603ec8f785e0856f044472e81db081618dc731806302264fb401682b68f7b189473b81111cba076c20586371cc6018c08a811327da00b436f85ff056f200473282210f7a0adc3338e71233a44ce01785170a011ef604593ed01f61ef489987990ee2067c29485250b2a39bc85c8e709003) (ReplayFast.packedGroup 6 0x1e6418781591cee39943c1880f03a105ce0ab8e63001a39d40898e6f02e64d749b781171ce6399c0658799061e176473b8e650c661b0c98f81d082e7044c73780b91cb6055c731800d1cea040c72e80fb0042009c0b981d303be054c72f8e6b1eba36fc0cf8e771ce218cc23681ed244e39cc8c5885b1cce20149628449214a30949758e6883db02fc06585df0bb2109c0d1821282e7055c73181731cd6044c737862b02ae398c0818e5d27da46742a641738172396c0ab8e63071a39dc0f681571cc6044c73793ed0c6622140898e6f02ae398c319800d1cea040c72e802f0042009c046808f131a399473885350b4a141c06681730cea504a0f6c1571cc6003473a81031cba044c737802f019607b4046808f1cca39c42d285071cee178433a8633282626320f6c1571cc602e472d806127da45343d78e77022639bc9f6863304f1055e0068e7502ae0c547328e77011a4fb41888e6726de02e472d8061063239ac0ef8779102e074406585d883a3040c72e81131cde16542d288731ce1055e73b815703a236fc0898e6f2652438a0e8c11323c639ba0cfc5351dc505762d284fe82af003473a8117020639740898e6f0172396c03093ed0042009c73992270a62397c06681d30bb21694738808f10761d7ca0341178042009c067935d019a14c4739400d82ae398c006936f266500360818e5d001a045c1c3802d02ae398c18c828d07d239940468e770c4a02e472d81e1022639bc2c0806127da03ec01088030ef21d344048e73268e21bc0cf8e71127218b472f411782ae398c00683190172396c0f081131cde16040818e5d27da03ec08b9155011a153208bc113022e39ba006c1571cc6044c73781d1001a4dbc7338311022f39dc313815c801b39ac0f681131cde03ec05c8e5b03a208743c588090f0a055c73181e10b02040c72e811700c24fb40169155060a003473284ad062a18941468e7707621bfc38d89ae83db07440898e6f01f602e472d821d0f1620240ab8e6303c216049f68295033e399c253936f001a45520e8c1571cc602e472d81e1022639bc2c093ed070e4ca47338e6926de0a64148819f1b7e398401d80770ed208942bf88090c4a13c20cfc299099a36fa0abc1571cbe074473381131cde39dc31980b91cb64fb4734819f01b207b20cfc1e10b0204620abce7703a2399c0818e5d022639bc05c8e5b01f606840ab83131cd60e3420e91b70439055e0e88e6701e6044c7378e770c6602e472d81e10b02040c72e93ed0042067c9ae815d1ce60e343168e6b1cd239c4221886f041a059c0ab41ed854236fa0edc633023107469b7819f8172396c0f081131cde16049f6862b023348d447584ac820739dc08c8e630172396c0ec81131cde4fb4319852903b6040c733936f03a20e344008e6a8207076c06581131cde046473180b91cb6076407d830f062639947358221071a040c4388e750f5a1e543be819e83b7044c73781191cc618cc05c8e5b01f6008401381db019e4d740668e730a6214b473a8e151ce1076e0898e6f0a52046473186330172396c0ec808b00c24fb43bb8779222e20240e881db1cce07b41818dbf00220014256814f2219076e05c8e5b0232398c73481131cde14a40ec93ed011601843bb91170c660a6c9958e6083a3044c73785290172396c0ec93ed011604647318633110905760898e6f0172396c07d8021004e033c9ae80cd1ce614c42968e75214e39c208cc1131cde02e472d80fb0042009c016811902ba033c9ae936f1ce6399c1889195234a0a342968e771cea0e1c7388627214d05760ae80b91cb6076404581131cde4fb473b8e69053236fc313918282bb044c4168e6e8233066405c811323d23ed431c86d90235044e05c8e5b00c24fb40ae81db0c4a1ee40e88e631cee046472e808b03b21a843bb87cd1062044c73593291cce1abc97784110d4d044e05c8e5b00c21ee40ed81d11cc6046472e81d927da022c350877710621dc43ca8e770c4a03ec01780190042009c86289810c6a15c40cf86a70d46044c33190b90e3217849fc46a183b6074473182850042009c067935d019a14bc7394119822e046431a41d18fda36fc0ed862502ba02e472d802f071a1a8473580b103c207640a58e751cba14dc1f48e650f56449c3af81d08d4300bc01380b91cb605741c68e6b27da076c31287b90fda36fc40083871cd2215c733844310d239cc9ae843100c2467473283e91cba022c444876f0eee086426088311cc21a8425b4857a6de1ee405c8e5b02ba0e34409c8071cd5200618983171cce39949b7919c8fdb057405c8e5b0fda1f1c0ed87b90172396c7ae8e5f03a620048d38e7326ba39a41508e67100f45ec73b48018c4a0c4c14283171cce398c732936f25bd1fb6735838d0f8f427473147bda6b239da3dcc7b9247a39ca3dcc02f0a2e481a3ccc0b91cb6008401391e501ee39ac8ca838d1cc5076e01781db097d1ae601e8811262639c22a6c3e91cc908969f681c31cca02342bf41db82ba0e1c05c8e5b27da03ec00c802d0196030428b85370a6614bc1468e751ce239cc73b8e6303c2023c9ae838d1cd639a40ed880302ce089404291811b7e05b472f42258982138485b8dbe83b714bc739935d0172396c03085170a6e39d40f093ed0a6639c4047883b0ebe0574017814f0976136c2708e6d2a92)) (q (ReplayFast.packedGroup 6 0x8c05c8e6326de14cc73b8e710d62023c25d862503024524735419d82ba36fc0c28e730ec6065473680b509b639ba0cac03d09a2479a0c2c185016a474c73741818f7a008c05c8e6305fa05746df936f00be00344448885000a0e1c1c6910d0302396a0c2c0b509ba39ba0bfc00d032902d60068185016a05fc0cad0c902bd052e1c3800d02ce052c953418582ba36fc011936f0172398c17e862b033904660b3800d029a04620bfce7702fe18940ae8dbf004602e47318e5b03da39cc17e936f133a14a40ed84c1014246742c08e651cea14c484b85df255e4bda0bfce5b004602e473182fd02ba36fc9b7805f1cee18cc29481db131a2224442883b000a053c9e3415780be20ec8a6857f0ee61d7c3d7800500f6053c139411982be396a05cc023063a05746df8e77030a39cc05c90e31cdd02e608c81570046061473983151cca0be49b7815d1b7e13540ca82851cc24a1405c411982ae39dc01181851ce61ac428f83151cca023418c8e6b05f2030c035936f02ba36fc00684c1032a398411385e31cde05fc73a81190c4a0a2c0b28e5b03be44da0bfc15d1b7e017c00681e30a3a20ec01a881902fd065601d82cd04361eec03b418582ae0c547328e7700464dbc0ae8dbf0d5e439c73082b503a2198c33387cb1ce21d8c4a486a88173089c011815d1b7e055c18a8e651cee0be406580c300d6003473886670172488c736805b006611c423b8e6f0cfe1334313828519d1055e03581571ce644e47388195030a39ba0cac1571ce601ac2978194830b055c739806b030a39d4298819592fe03320c2c02302ba36fc73b86270602220c0acc1951cd1055e0358023063a25fc066815702b20774737415782ba36fc011936f001a07b473785370a6639dc73a8e71050e0a040b2818502ad07b601181dd8bc639da0e8c2fb23750656909818583c2396a011c0231ccd044e26591e681f714ec2688f17102211a48f3868f0ebe1fe427940b1a556397a011c185255a05746df802300d601b407d8e631cde1334734829b1cc200ec03b875f002239da011ce7712fe05746df81d10046398c31e830b032a464c0668e6501620c4c04687ab1cd61ebc893875f03ba01ec0b381131cb6077c1c6935903e507760ae8dbf09a639b49a79359259639d2011c1d11cee25fc0ae8dbf232a008c737828f1cc203ec0ee418182ce0582011c517062225fc00688690a6e14cc25a84b31ce639d47388181006a08b414480228303023c0ae8dbf062225fc4348e7309aa1ab49ae805f23ce20443b387690ec639b4423881d0cbe22043828e5f0ae6164c31a81811cb607842bf9391060e39ac1f28e6483a307440c241dd82ba36fc266803b0a2e003491580771ce21d7c29a87ff1cea12ac9a383a124f9074673b897f02ba36fc18581952326033473280b10f56449c3af81d11cde14a40ce41d182ba36fc971815d1b7e01dc01e91c71cd90656185897f02ba36fc0658517032a067473788690a6e14cc7398e751ce21ab426a85190b8e07740f182211cba1534735419d899a38fa0cac15d01f636fa0bfc03308e211e47368e71099e152a0b9c301229905768ee912f1cee25fc033815d1ce603c40b9852f019a39843e386af05f24dbc7ae8e5f0c52086413a90b10f5e0b343e58e6510f60c5c73541739cee39bc0ae8e730d5e44bc8d1819509c905763e3800d02ba4cb472d415d85fa4dbc7ae8e5f03a60574737851b0992242a0aecf5d1cbe074c17e80630d664dbc0ae84e1220e1ddc3e6887b10250576047937d1ce1056673386b326de14cc73b8e7102b2089c1178e61256a39920acc5331ce214dc73a8e7726de00341468159267a055e26a815682b307840f192ce82af017c04783010a2e4b5c2bf92b9006a11c41164119a69e13547368917007a39c49948e670d662042008d1270ffe0c0c00892a0822f17e431040fb81b2397c07d81931cd103ee9ae8e7301b2397c8a0936f1cce03649018e5e816336fc9b78e6726ba39cc06780cb06220c3c73b8e631cca18a43d587b5101202c473780fb08ce39b42718554816336fc06c8e5f016205fc089c00d02bd02c606c8e5f26de399c9ae8e731cb639a422880b102ce4502058d36f1cce0c4473183131cd60e3473b8629061e39943d591270ebe1ec4852935d1ce602c40aa800300f2130426991fd1cd9040e34282f681f7133495040b980d608d473287670f9a1d7c406805f12fe03348ca83191cce39dc735936f0d5e149491992ef082a42d2010d2631cc5003601781131cde040c72e800d0a2e149c29080211ce900360068e7680430574738400d81f6003473a8021020639740ac8e67235e39cc0898e6f02ae398c319811702e602e472d93ed0232074c72f8f5d033905660898e6f02ae398c319800d1cea03ec08b81730172396c9f68021004e04640e98e5f1eba489c6df918b1ce503ee0b981571cc6044c73780b91cb64fb40e880fb1cee18cc13d8e6b06260c5c7338e65215e1eac73987b510124b344208e71211a39b207dc0cb02e6055c731800d1cea044c73780b91cb603ec058935d26de39cc7338799061e056473b8e650f1218cc9bf41d19cee07440818e5d001a39d42d28e710b2a05cc0ab8e63022639bc05c8e5b27da18cc13d84f51cd6199c18b8e6483a3032c0b9800d1cea02e472d80fb01624d749b78e731cce) (q (ReplayFast.packedGroup 6 0x1a2c12c939e8047037c0b94021871a21b43c389c28017100c22f400980964802002c3ff0771000e67092bf19c633da000c0011cc64ca40018e6680034f84000400380020c0473b400180460004001923d0d91000e000815d0006008c07c80051ce220b49a48e6e800b149473b40038002008c05f85d480030014731800102fe396c011815d1b7e000c0b3816d1cd2397c1cd8291088a20f4004800b001b0d5c229400ba8f60f7a004c0010006008c0bf8e5b02ba36fc0b68e5f01e639a422286c902ce084473b90e32a8642fc7374003800601c43af87b702fe396c0ec8e5d0002001473191770012399c1f48e6524e6086c15940038002001473191770012399c0bf8e5b0046033c0ae8dbf00be443401a8003007a00ec8988e6d1cc20e1c058400582ba36fc0028e610432008c0678001001a1d7c893827300421edc0058e670566399413a817f1cb645dc1f4938f03b23972010c0051cc20864006875f224e09cc0008023019e05746df805f029645dc41d400d800a39840ae8dbf007605fc72d8023019e01cc03b816d1cbe1354364400582fe396c01180bd02ba36fc006802102da397c36480750ebe065473680050f6a1ebc88b880900f602340478e651da639c203dc15d1b7e008c0bf8e5b02da397c36481951cda033c02f914d262e046473a934f1cde132c8e68112800b008c0bf8e5b02ba36fc010816d1cbe1b2403a875f032a39b402d800501e6399c00080cf04e6052c403400582ba36fc0ca8e6d004602f405d800d042e0014019811308e239ba03ac00102ba36fc0bf8e5b0042008c067805f224e45dc41d814b03b243648ae40218016399c000817f1cb6008c0ae8dbf22ee00840e98e5f0d9201c43af912700ea39bc8c58e7680eb008c0bf8e5b03a6397c36481e11cea076472e80c1017a02ec0ae8dbf001a01d403d8e6d0d661ae203dc05b08e200cc10b82750c4a471a03ac02302fe396c0e98e5f0d92078473a815d1b7e13449a78e6c80e3008c0bf8e5b03a6397c36481e11cea033c0ae8dbf2a9201ec73691cf269e39ba010c00b1cce05fc72d8023019e03040ae8dbf00be20ec8a6910d218e1d7c3d7800500f609d426084a10c4a12f4737400b800245dc004c17f1cb6008c0798e5f03a603dc73980cf018205746df805f107644343af803d00f639b4265935a800305fc72d8023019e05746df8e6b03be000473380f31cbe05b401093330003008c067815d1b7e017c0bf8e5b1cd6077c000914d0f5e20ec3af807501820024736800b1cc60e3493188850b6203ec31280710226471c737400b80ea05fc72d8e6b03be05746df805f0046033c000883b0ebe0024736800b006a00ec73080b1844e008c05f80bd017605746df800d051a1894019937b08e239c44418e6e801701d40bf8e5b1cd6077c0ae8dbf00be008c067800110761d7c006910d2556397c0ab86c8801305746df803d0161000603a8e6b02fe396c01180bd001a023404780010016399473880091cc208a44108e6d01621d7c893811121ce398a058c023019e05746df800d032a01cc36480b080130c740ae823b054e008c73580750012397c36480f502ba36fc0468e6500020c7406781c30c4a1acc26a80770ebe1d9c40687cd108e0cac32f8e770d7e1a9ca11893a801305746df808b1cba023c7388009000205fc72d81df0046033c006816d086a44448bc81ab0ebe1d949a687e70f021e9473a88650406171420d407582fe396c73581df0046033c05e815d1b7e00341c380b51cc602e4046808f00123994738822f00ea39b44108e6102b21b2472f816d02a905660478e710046022c72e800900020e1c0bf8e5b0182055c3af8781246239bc10e819f1ce9055e0ae8dbf0046033c26a807682ab055488e917880eb02e40048001070e05fc72d81df0046033c0ae8dbf02ae399c07b80f31ce6397c268816d25a601d20abc0b9011e39c40468e6500120e1c0bf8e5b03be008c0ae8dbf02ae1b2472f816d08c205520abc31d070e05fc72d8023019e03040ae853b01f2055c3c0815502ce39a41cc83a302b21d9c3e686b306560ca421982cb04224d7caa1867526721b7a0acc15d032a36fa0abc15d1b7e1d7c0ca40b9870e05fc72d81df0046033c0ae8dbf00be20ec3af80fb0172065473640fb8046033c0ae8dbf00be39cc36480f71cbe487473340b982fe396c0ef815d1b7e008c06780bd017600347348399074602e4730803b09aa15fa05cc227247502d60bf8e5b1cd6077c01180cf02ba36fc931838702fe396c73581df0046033c060815d1b7e05b472f86c901e6399c05a8e6d246239bc26581570002002c902826c816b00f40ca84d10afe1d7c005912704e5008e05a8e6f0302008c29b81591ce9008e05a8e6f0302008c72d81df1cd61ef431b4023830a39cc3de80b51cde008c05c8e6305fa05746df800d02ca057c1c3816703a21d7c893827304f200143128917238e39c473680fb1ced07460c28e73016a39bc0ae8dbf00464dbc0ca807b1cda13040cec471096d06060c28e730f7a02d473780230172398c17e815d1b7e4dbc0c08e6d007a13442bf9113011e0ada0c0c7bd016a39bc01180b91cc60bf40ae8dbf26de017c2388181229a023c7388e77033a189488984c12131067605c8e630c5226320c0c0b51cde067425b819d030a39cc3de80b51cde) (ReplayFast.packedGroup 6 0x1532408c61b24be0994311480f8492095c019480d898201da404c4390fe21fcc3e9887924b9201e56985bb192520166fa8b26842f085c54b48018b7216f458647fb8ff63e7c3578fc28ff71acc3568fa08ff329fc51f81f5141d1fb656081fb15b11f9e12c94148b0715842e485828f9b1ba43718c268f93352c6c2427b8a8e09ea09ccd67090e3432094c129027200ca182c25d06091f1e37694968f2b00b43ca478d8f1a4bda004c18b001102d620280b482f705ec48d442587821092306c5ff0f910cfe19f860c803f00ac00f47898e0a1e223dec4e907111eee34191f48f731a0490f47b781122502095c40702551ec61fe916a8f570d848e047998a3e273a3cac01924950b5e37682d68f1b4d444eb40db81b648aa3c5c0191049007e00b801e8f131b8c5dc47878e7253d23c0c68b28a11dee1af94768ef311c485e4777997e334c2e28cca8ee720cc9b147719e620aaa3b7c0e727791d3602b90ea8e8b04240af46c980aa11cc24d46c581aa44f404e46c3a6a6411235cc6d30db60ee2358c13f025a26a2354c47122551a9e34490868d47100c1a1820908c51a8634386c48d37175c992468f8df24e7c14890f68cfb102479f467597aa2f6a333d3610e41199621683f08c6f0c74a0e4633849a0caa2f4c68b08020cdca22415388021d040a945e389e6070c1f645e18bc236cc34c8db88bc31a4434a8db08bab36dc6de868f1b75171e7d78e2e8b633eb47ad816d1c75017e044805f01a23dc22c2c3fd034a45ba2a6c3fb05ed026604c8e7d1cfd03ce07982148a9709ac18e82a48a4b053c1ca4521829e105a28ec2c7047114665a285b91685141e1fe81a5183913d67c68f3902da3872279c319051913c6a718a9e895b46ac0cb44aba1be0e4208bc683022d0d0639d83f70681129e030805f02e901d603a863a886b133c21a44978ca6194467d448b827e15e4a8544798db60d841af848f274111be39e8fee88db39242868e4688d33a147af4099813239f479782d31e8d119e90584b6886b14543078cb2843b087416982cf1f0a3f1421a8bf888c3039c056445f8d222eda229cdd71bb20b346ea40798c1e01e43fd848a888b14b427f4443839601440e4442780ae014c0e6441d9f7e1444751441b821606a220bc121077b05c43c690da8773482c25d43af879a4e321d1cb6b291a34521d0cd4b1b41000e0018e3d073219543278da2873338f46d5860b1c7a17a21c4c18b21410cae92f861e846b1a1416083fb05e904f609e823486531a2412b941a862f1a0490f89d921264cd218ac73906661af2187d52f29c2497c2479384860b259488543038c3e188c36d871507050bee1ff927685f317dc24b413786aa0ef409b8380856f04f41c142b586720a9a159c40903910a2e202825513a109ee2a18d0c84e72bfc2de8d0c846b09840064225805e00740a2422197022de42a28b58843f025c29a80cc843b087416782d11f9e14547e9421d843a0b4c8058515201d08767e485151f99085e592812117e10836388871508b5080e7ab8f0b02d638da0f9c5c31aa507b62e08d6283c735142e28d6883bb35b486e8d8283b72a042dc8a6083b316e453d41d1948a16cc5234199a152177a0bfc6d50dba0ec20a9c33f08b505468df836a82331a2c3104111822243b431286d50dae1b8408c81d102a2054c16586fd294a06640bf8d6683330b2c1fe86d7280207dc36a948528d205040ca857b00b619548b78ccb034212345ba41538596011c33183fd0ac2172487688870a9221dc43a840b082e209c86685b507de160c0cc927b09da11b440a926b0ca2346a0a8c6d50dfa52940ec951502320d3c0e886d707fa04440d586e121da21dc43a87d3104e1f74866872502a615842e482d710ce1614443858302a2102c237836b06da0fbc10f8045024a06643bd927b011e1d120a9c1110daa1bf4a5281d121da21fc3fb88750fba420443b884d0fa6070408c834f0dc218944da8d6b03b635b4aaf8c7f283251b493890c328460f5c06f869b02a64db20edc6d50dae1bf4a5283fd280207dc37086d325161a4420583ed055e0af45db8d670d163ccca6e916a83b3076436a86fd294a51a20ecc1d10daa1b5c37e94a5023204440ca81d904aa2d920ecc6d5028243b443a90cd210221dc413857b0dae06541fe81f70dc21b4c2b085c921d215242c2840b071216d480c83ed10d606640d0822924f620843328b4f01f6347a0e8c6d50dfa52945618d40832b101c9294185a31e22920c0c40903420fcc17181c682ff21dc3e98047231e08ec12e946d179905ce06f910e82b3053c8fd4155a1da104443f87f728ea10da0a5c2c113b1046638086e10da61b540a58c350232124c2bd861f023a050411d943d170d052e3808c210daa182c32a8c0520fe21dc3e9815502b2052c0aec4e30af5056638086511876195460281550aa2153c610907f10ea420420487011266308408881f70dae07040ac910508163b5c1f641558e02308432a8c050b1a41fc43b87d30ca230ec608943702a905662df85c915da30a20aac60b02aa055e2018741118d05562da8c292a86052e08e8141170e2cd41b84119980a4a4432b8c3a82271a0c345804682231bf436a94a50dfa4f2207dc685058219f205cc143298a003205ac26102860e0a058d21703ed01ee08594f280eb1b6c36983ae80e3)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19e007863280bb003c9bc924f057a24ca012c46d1b95005639f83ff06fa1b5c387400f801e00541ed800f018e1cac00a80bd0b1607dc3a3938d0282083c05094f112e5005600a800f004a0f341934025802a0c9c1a9800f00ba100c1a280c900da01ac034806702820e149378f6303ee4b440128203125e04ec1a94025804a048c45e401580ba509c007840306a6005405883cd08a20f0422780a111fa2484374834f2206047417481ce8163509c1a9800f068a009405888bb0cae229a058c0a106a6032400783450ab607dc4b88305089202c499f4305a84e0174035806900ce0eb449086e9060a3d447f88e2f12360e2c0b58141220623f2182c06900d60d4c007834512e203242ad81f700da019c1828f551e7237b47ab830901ba14fc4a5430583ee01a403583ad12420d4c007834512e203242ad838d1fea02c62a2895c80bb009402e800f079a02c417dc35724dd02c600783cd06a602c4457885d2aae04ec1a9800f068a27ec4f7864513e905261858888824700941a9800f068a22ec1e6806b00ce1944154825d116902c60128015001e0f3405e8353066e029c03480b1117a23d446e89ab127a053c741809b132502c600781f70af20c142dd8353001e0d1446d865111a9009600783d902460094058413b84ba003c1a2813b029225bc09dc6470ca227ca012c02502760bea0a4c00f068a09744f640258b1a0f14007806b00ce009405088fd0292248448382a8878b0f640074353818e003c0358067079a0aaa193c58d00b90bee00782fb04ba233a13cc13b0b2509de1e7938d031253c20a6c9e70705049e0a08b58801f18dc0638141001d031e395805c801f18dc1fe83530e56003c45c850f06ae227c1c140b787fa4eaa007c127081e07dc0fd872b017a085400786371eca032402e80b702ba031c0a6856904ed049e20781f703f61cac05e8215001e143c31b805d016e031c83f887d107205342c081270bd5053603680670d4a382a093c50f03ee103c0fd872b00ba031c83f887f0fee003c0a680bd042a049c05080670a3610f419389a0818f049c007850f018e103c1dd896d124d09de2ec85810789049e00786370e56103c05e806b00ce07dc10a81fb1bfe05ac77380b782820172059c59509fd003e0358069001e1cac05e8b6b042a3c82007c40f11b209dc05980b714e6171c31b81ab01421dfc43b887d0fa61d640b8803900ee1d7c3b09127223209e413a800f043251b4093477f86a6143c83f89a684ef29cc2e3850f0e56031c05080bd00da01a45b582151e4e1dfc791829b1e3e08645bc907f20f609da5bcd171081d2dae46c840e94e7103c46c872b017a01a403382151bc5171e20785c711b307ec0fb45c78e5602f403680690c560854793450f9eca0d4c39580c7081e02f4036806b00d223642e388bd00ba07dc10a89ab077607ec49e814f0a1e3c822e3cf650b8e031a46cc5c713e9227e12e8f368c6f0d4c0fb88d91eca162c05886e50e5601740fb863704ba191c539463783ee1cac44f840f03ee01ac03381fb0c6d2d660ca89e78dba15ea4e5c68b210d171e1ea85c6938f09540ca46378c6e0a9a4bac1fb0bd525be32589e6818f1cac02e80c7118705049c640c7818e1cac0fb889f8b76227a395c58d1ec9031e063816700b9031e0b380bd042a031c20780c900d601a40339387268605040fb81fb1e4a230c4d5814f0b0224f446283ad26821cac2ef48c380d207dc0fd8f2500ce01ac27a896d11860eb49a0840b0dc249624b6c38d24ad1e4e0a084070c8315ec36e837e8b8f164402e40c7a6d2103c06380bd00d601a40339345086219040fb87470f2616444e5821503f613d42e3838d1e49190606393450862103c0508641268a01b4035892112ea25b42088c2312dd19069a2806d00d61904050892112ea25c4208873d0e1e1be44b7c9c712dd190632080a10c8a25ba320c06d00d61be43204b3589261eea207c40f03ed2c9e1048c1a95db0b1c1f94ad380b2548a54fd26d15031b6c5bd48e38ad241f2467ca4507b2019c035858d0b1e009499b80a111fa509c490896d21fe521411d88cf11c529ce2dd88d494c320043288ae8948b0f6485d4a158bae381a256d29f0959275e84c926a939f053c3cd49c395fe2bdc2e48b10935f024c0664885977e22145e640e38e82434435e40e181c603824b2c089011e3a422d0c5a10a6a4ce2070c0e11f391f3637387cc928341e42bd49398dbe24ce2b8856f006511a674284691d0e14547b5450b8b7216f4285491b9e0a38ba488c3fb05824562485c6111b31017e0b5805e9003200457785bb1a4123ae0d388a38ae2046a448c21923a92226068899c910b2f842e48bc0910751cc6c748818b861704664487b884621ce1fb83ec90e31b044e946718db219c42d7451f8a3e4b5a437cef9000121b66db8dbd0c8a36ba434c9812511178601c80d902de01ca2adc0f70ab517562f085d490cb03640688e9e90b71cec211800a90af1ce435e48118d1620449c4848e90830eec448483b8dba15ac2b68b75032920ce8a293ea90631b5c36d863a905b2c142d98b0e904f0afc303948a904b0d848d644ab895610e22a6c33b08121c4c38a82590a9920762dd881c902f16dc40b481d8b6616e457248198b722baa40bc5b515cd20565678b9b024228fa409c25906761536a0a9281245e) (ReplayFast.packedGroup 6 0xeda5eac42b016d228e3258d8720fe21d4380828717aa102c1ae80b70b96359a0d1c1a311451dee2b4877b0af612542468033124217fc3ca41f783ee21062dc8d2a83ef2ba442081f69847048c0234c2189ce15ea03ac7010b8a221c2058074983704b40194bf9a98a08aa5edc705176f16e4859498ba0fe21f43ac86e716aa0a1c4bf81fb283a0c74153806f00fe05d4453885d828e38b2228c5b914b110ee83b8436860f16e463642b5850e0eb43808c1f02bd07de57481f7083e02dc3258bb917b507de574864b17f22ba41fe865712fe0a1c0fb830708a22174a82950716aa0ad20fbcae90cae07dc1e3898b15d210ec5458bb7081602dc6824bb783f610e43f9887920fe357221dc28715d20d7421d840b1bce2474716443b887607ec5db498b850e0ff44bf8c6116aa262c228885d2a0a541c15ac0470e3a068440780cd01020ad24c5cbbf081602dc4c541f795d2192c0fb8bf9992a2fe4205842b17aa369a5fcc0b717b716cc6b94bd5a1da21fc3fb90830f1f1abc21b41f783ee1c041ae82870766051ca2e842b08162efc1438bb703f610ec5f490e525861fcc11d878f05522f3603781748877420c87686af08752ede5458d5114d107dea2e840b0cae1c145db945d081610ac143870106ba0ecc0ad87050e8610a4574897f16aa020c80882a9101e0d2c02380c10bbe07dc6828d510b66350a5dfcc9d1aa231ea5dcc41f078251725dbc4971aa2330a3c5d0ed19390a2e851825b05160fe41ae897f0e020a1c1d9878b017a24bc905945890bb12cca66400586aa001442e8109076504de12d813696f333545bac6571b152dae2e2854890bb227c42e4b5f87f655524c9c9930d952d66a2d8cd895af0d5c1e6928e875f05041d7413d86ae04f49368ad58342143a555c1a507fa0d5c9444a7389fa19da50ac7770b86172466049fb9ffe20ea4fbc14f094527d60a785c90e61125e4638ce7092e33e24f9d3230a66487a20bc1ef082d250649f800e81431a043f291b30dae1b4c05083ee918f0c1c39c91cb118e216a1e2c3c5128101b639c806c93df1ce44f6c6a7118f0ff44634307860e216a290c1f10a411f663ec8adc92c31bf4a8f494195ae16d456a485b90b616f42dd8cb092131944400485b95b216e456a424f880a15ec0a6856d0ad60984127803286730cb419c80cc8fb316f465c4791927e249a349ccbb0a2b16f456f45118b7a3162286c7130e5d142637e8734860f0c1c96c8307080614342888509294e073a288c42308061cec38b850910b603a41749211027e15ec36a872e8a1b0c1c286833710b514361838509840e164a1dec1bd1e850c9e19383bd0a1a142475b43bda076145475d4025804a4eb428485151b990c9e75e904b0a2240f2192c6090f210c1e4d4898113da0c1c28d86cb064a163c4b883270b72290c5a18c0303f651bc94c911e864f2424193432592c227b2183c9ed0dee250436583fd0b1e25c41838cb1148632b40fd85b3195e06944f39507023a300c0a783bc860f1cdc92a86850dee0ff42da83cf034a15a4aa589e72a0e1204276811d0dbe16e41a68969148e330466c8c0506da053c37a87d70fa21f643e988510fba1d643f89237260619a4974839502e20c94183869303aa4eca4a0c3570282250400649ed930225cc32886ca93cf0694aa58a15153e4f424d7c357138d26ae60285b9180526a662c85b918bd269e45383b293431de47b149938ca2260665c85b919b503260648cd692e732ec2dc8cdc92e32e842dc8b9c92df335c2d98ccc8d971b2c66a496d85520a9402780ef81de02124aec91d22c1256e9c5916090830504420494b8db2537a4a0cfff028209841279541001d0d061e6834129e20d0c10748dd86862372007c00f1281250e00789ae9273003c49c4933801e24ca3a6c00f0e9920ee007883a901f003c4074129801e04a2408c00f102121a600788688d63003c358493d801e467a245c00f09150cae007832a88f3003c23c421f801e087a497c00f135124ae0079138924f003c91d4821801e2082490c00f23d523f60078f3c91eb003c92f48dd801e468246dc00f1555236600789f691ab003c4ad48cf801e250a45ec00f1e9918b6007862c861f003c18747b1801e1ec2102c00f04091e5e00787968257003c09548bb801e486245cc00f26f522d60078b5e86b3003c1ac48af801e427a456c00f1fb1229e00790f0913f003c5ba4889801e26023cfc00f0f3d215e00794fe8eff003c6e7448f801e123a3a3c00f23251cae00792c48d4b003c95d4637801e4f6a197c00f065d18ce00792268b8f003c8f24335801e0cd2066c00f019900ce00780328ab7003c83c406d858201b229fc6890f1901b6036872c8a3710ac86943b1923a0ec2287c0c716f511be39c928688db101c943439d873a058a228c2870c19113e344846e80db47cc03695508893003c34087390d7601ac97293b50cee479436987e4881f0cec035440d801e1bfc98e91e50e590f3e2dc8cca878b16f42db8cae87170b04a3880fa86fb003c1fe81a52a9613f43cf43538dba24aa193ccd5180a53dc5a24305801e24cc456803283ef4e5c92a867326f1067e1fe9274827710aca6d4123818e1b7a064c5b91969031e00791c2817b003c20640b1801e092c5ba8605127102860cf867680db18142f7406b8d02215a034c6850e2d)) (q (ReplayFast.packedGroup 6 0x1afa1aad4e112fe0eec1aa825d0c3a0e042fd83b6907324dc0f781f514f5147e002929110b6147c0029291103f193c40cc81915f51e2e084814500ae16223acd50d0d811b96a2b82f28b1325fc311861d093223d229ec5c11b2d147e00286872992505c02d85f70e0225fc28f42138182084a28fd4dd051318ec1448808894f2abc2de8bb4887716f46374415962616f469341eb95b616f465a41778caa4fa2002c00502ee27bc0f544138b72349a002cae90c8e001457a8afa83d725bc58181eb1b1e16246a6907f10ea14f4a578d66860f14c435d41eb92de34bc581896f060e10ec2c486e50c9e1c1c43e887f0eb220e43fb81eb03f64394a0e84a70b66102c2098415016e50d44dd89750a3e15220f5c1eb14d116264b78ae888772c0c4b78a110876284463d8bbf0f16102c43a80b70a7a320228fc5b90a3d0c1e46b830702ce2c0c327896f173e07ae2e286e5070e41fc6a88b6b10ea07ac2058413082a1a7431390cd0a7a02dc40f8589137615948984b9f8b1a330a46bc307160625bc1c38167173e1714372907f1aa22dac43a81eb0826105434e8627219a207c2c485bb0aca235c8984b9f8b762be2183c96f14220c1a5aac5bb15592c0e4b780051b4e361c6ac8d510b66102c6b980b70b762c4a4b7c0050c8e25bc57e8d9692df191c002896f16052bee57d8b0896072bec5848d1d0b6a52bc6b4496f92de191c0028b030b762d5487685b310fe1fdc872840b0b722bac05b8d1096ab16e452d4b039422001432385b918dd2bf62dc8d3495f716f468e4af5800a2b1632388198b7620624b7c58d000a191c32a8cef000a191c32a8cd7198a35442dd840b15b602dc4b74a1182ee281e1fb841f232d220e4418d6692f705e41d649218e82083435e48e580aa073a451c5690dbd21e638a94e890bb2ef42dc8be09013156c49048078242270a3bdc54f0aa203322e5c7152789160e21480cc887b247480c442f8b8e1aea1dbc14319650d867ab816d1c6d05c61ae890d07624fda03ac63d0c7614dcaa2406f80b64eba002c17700ea00140374137896618f2002c2870e0225fc1e083452abe25ec808804d000a04dc2c18ef50b3609a209bc3c1068a40444bd804d050e1c044bf8361125e18ea002c04d07820a1c3808b55010600142c1826880eb0a1c380897f26164bdc217863b0c7a180429b84b710c20332037c70502e2164c0b8806f050e0f1c09b8175030601d40fbcba10caa2f5a0c1cb9f0caa2f0a0bacbab0caa2fa20b8c06f179607dc553406f850e01bc0ba8807030605c463d865518b5060e644865518bd05d6037817518f216ec5e58ac482eb05d403781831796533a0c1c28702e105d663b806f83061c14037859282e343b443a90cd0dc635442e2840b02e901be0c1817700de43b443f87f702e2102c21b831d299a137435f4171a1da21f43ac86e3050e20242e583b715ee299c090951103de05c41a6885c876f43b443f87f710fa1d641b38701050e234c21e85b3063a1dec2dd8af506ba0edc2b48e2d17f2051c5e682a68ef716ec50345cba1da21d486686e30ef62d4437190cd0ef60a1c38094cd1062127471685cb028e24742c485870b7e1b3c703951115fd2026143870111451dee14385c502eb5334418849d1c5a051c2c4406f830601bc2058bcb1182202421c87f310f241fc537812115f901be5aa8183050e25fc472806f00fe229c71681470ef6230457d907f10fa1d640ba8a830b762842472c1830ef623044728afb9aae16ec57e48e5850e1b9c83f941d10ee21d418e87d3219a0a9c11d836b0d9e0d3471681470b0e1274a66477b96aa0a1c4bf8b030ef6355c2dc8d0a8ef71c044bf86e720fe21d48668c270dbe1ac43bd93c8892f139c00741838306125c4728655135123961838c88900f319432a8c9c892f05dca6d840b078e020c72c901106760d1c24b880711ca533a4c5c56917f123966a885bb158910ee2dd8aca8307536c20583c70e020a1c4bf843b0316060c03e83b31ec61de44534583805a0d7c96e4137878e0a1c380836112fe04da21dc28720220aa418e823b0875125e380835d07fa011c352868113e50ad60838bd68517123401941f787760a2a09bc137125e537a0bbc1f70c8e19440bb8bdb1b2505de38281770b2607dc328865502ee336c3828287198e125c1e3807482ef07dc328858d0b06262c6a98bb90dce194453f8655191e41fc0f7887d10fe50743ac87f70872102c17f82b507762f74090943d02ee090c12088e4931716ec2c1c1f70ca20a1c2c1898b07822f2c586807515f52c0e36e88a7141f1254930498b8b061b8c0fb86510b1a0a1c3808bcb161a2bec5078acf0b8a41fc443807510ea102c2d983bb219a0edc613898b17f22c0a5e5c2870e0225fca66863b0db21ac426d857a8b0716340fb8909177207dc32882870e0231842c14a9997962f723a6c5b91a0d160e5aa870112fe367c6b18a99195641fc43f87f70b6643946c1840b0ad21dec4c5812d0e9914f62e486e72102433429e86270b0532ce097803298db0f041a1845892af107c4ab43b786ba0edc48e932e984f1c042af86d90dba51641db849d028e161a1b0c36128a9228e1ae8c271bcd07de0fb8d8b0c96361c4518bb91911228e0fb8d4d15d2362c3258d870e020a1c5bc88a31b1e1634630c35d07fa541c2158c27923a) (q (ReplayFast.packedGroup 6 0x166c1e68345010612241074083868a25fc04182ab0a9b0a140bb44ad82ea554c55394d9000a129c5749485077e16e455144a7956a16e455b41778ef61afa0bac17502ee129c3828003095a09e612e897f04f112b60bb84ad02ea05dc2538705000609744bf8279103d05de0bb8175094e1534023417782ee216a2c2c1a52a49153600284050d123c5412a833b03860bdc15382a507a61ff2253c1750a9a129c064864b130112b60ba84ad0fb216f43258cb48a9b129c0ba854d174a191c5d1858510260e022a6c4a702ea15342c292912abe2bd40028c070c8e30222c2c0470a9b216c253c1750caa193c2a6858517c64a4432784a68a9b05dc40f86570c9e05d432a8da31a62001462485b521fe35f411d85690d4105de0ba881f0c9e19549488176882716d42dc8d6882ef104c0bb43818d120cec2a693e504b20e0417b481f82ea207a409cba50c8e4a445d146e58d12204a29fc6e505dd12b656d864b15b9060618a828c82eb12b40ba8357138e14fa0bac175000a060429f84ad12e226ac57ac907000a26ac374870515ea264c19d8689118e10244bf82ef05ee0af405288bb0ab63fb423987072a9621d4a7593c92102104450a90e895eb25fc345938929aa537445d41818a7e12b40ba897f2abe264c2fb868b2712535459494dd0c361ec401988891fc615e40c049bb84a6156a46dc491006506361ec818c915f4a4442d453f82ea216a256c175078f011c42d418384d60e3a0bac18300e205d213cc8af0a3d05d60ba8657008e20020fbc5b9183106362018135040e073c25681c8830705d432b865510822de20bac53f00e214fc0ba825502ea1c1413c800c82eb236c32a853f078e00143e6870710ea42040c6823b02ea50f408e824912fe095c2ad83fb06760f1c00287050d7e15ec26c85931f6a18f44dd8475050a0a44149802f086205941f6819705c643e40cf8af482eb00145c48b9702ea07dca768182937709244bf82570ab604a49ce418d8caa14fc00288db07f60cec344870505ee06344dd4aaf8146033253ecf952795063619d83fb0d120bbc15e82f7000a0f1c38286bf01d629f4300856b155e0ab4581922f031a15ea557c0eb0e0a2abc581cfed23a6433c364863913a62bd6a488110955f48bc0c5857a94fb25fc8eb81291f6a29f445d922f001d29f61fd80a500aa15ec471928894bb454471b84cd208926ee1ef87fd0559236eaaf853e917b35e42e08d5c8a7f25fc4dd88db0d0e5374a64849924922974a0b8005117a032c92184312a1214fa45ec68729ba532424c8005117928462dd8a10917b12dca0b94c912fe236c343853f229e1c4c2ae8a7d117929d687f8aa694bb1ad44dd4a118b7a30424ddc0470caa2ba2452cc350b72304a3c5cab90b7a304a350c1a5114914fe35e828f0d76136431e440d8822305a1e3c97f0a7d05ce83d887f0fee23dc295942307ae075c0b94189913e003205bc189031a1172002c0b7085625fc00280b7078e1034126825f0ab6124c37f86a10db623d4a7281090af51a8600280b712fe1034126825f0ab61bfc309c35d0dbd103600283c7092602dc21586a0878f2cdc2c68005016e1c144bf840d078e097c126855b0c2612447f6878a8c27097c37f887d114e28421e3c0b70dfe00144bf89bb0932124445383c70c261b7c2ad827f085646621e3c005016e0f1c30e858902b610aca474a1182b610aca7249758c2e3dba4b7c0c10695252e8dc82a68f0315343c04809a3fe1cb2206c68708191e260298057039d103639c897f0d76103435e46a18c461c4498e4355868e1a82187c5b516c902de00280b706aa124c28f8f61061e192c366cbd90b9b16e45da430f800a0d54249851f061e02dc54c4355816e0c3c00283551ec216121aac25d06a916162c2864b14b916165d3864f17d5147e12e8808816f001428f864b016e124c3dd954f1ec2011c40c45499a0616e46a742898b7216f458441eb95d616ec68e40b78a3e195c325800512fe07ac24c84911ec233143c48cef196a43b443a908112de02dc2fc918f166221f409685b50b0a333205bccef19d238ac94585cd081602da0f5c51f0cae192c00287bb03d60a246628cef1c56420c2a4840b0b9202de05b8ccc8513001428f865712960a24951857b04760d3408e86cd287a1b9c66441eb800a147c32b864b1ec207aa4b7c5bd15b5147e187800512de1eec249851f11af193c4c0451f861e00144b7897f0f761a0ca6e94e10a3e235a4b7c30f142200142498975100229d44b78d3d0b72367a4b7c70712de2a9669b85b91b3125be43b87d3105221d4840884d0be621ac1a6896e94230c3c4ba864f19e2331c67c869921da152443b85bf0b92213466789d309da518a4bac30f12ea235a4e8c5b91b2526ee4bf861f0db217ec2fe81290af525d67b08004926724cc2d4496f87fa4f3a1aac3550e2a274246bcd930b7234c243ec25f049a00ca404c97f0c3e0c0c2fd85fd076d0a262fb870112fe50e424c849105111e2e42d86571001147e2fb8499101111e65ce85bd15490c3e002868712fe147ca70830f0032124c2ad92b30a3e00143438493212225fc187801929c2156c23c815b0f1615ea23cc51f000a556c3698493282a25fc23c887d28ce0ecc14d86be90fb147c002897f08f2124caad86d3282a53942a785510b050e06917922d01d2) (ReplayFast.packedGroup 6 0x29142c941ed9c4e0d5c9c68603128d07760f681dc94172b5c45083ff0d1a4a32301c6db0c02180c502c3b706fd280e94e947a93f7193454249e799d633e24e4c5411a7507766a98d9f0b9207720f6d0dd03da07724e3d39b098638c217cd3932099094e24982f928720dec12949c3a09218ac7fc49bb9c6e134c81e49478aea1b7a2dbce2919e9104e2098d110b6634722a8c9470aa216ec2db8d0c933b15a449bc93708e616ba4c3c8c71755261603a930a84a7094c00746e58e721b924b2d005065e374c06647878f0e00ca4a3c5bd0b6a16e457f4129826a0feca0089470251252e0238aa6928f0d8c15e841b07e524de2b492651c0d24860f88b3a920f07bc352490194f6151452d48fd827e04b447a48eb991a544a095d2fb0d16187436d812a86230c44146412baa5604aa46aca230b722882456c9fb22fd21a650485b9140920ee345825902324ddc48085fb027e306a414c7390d4d07660ec8a5a903f537425d4819836a447a2a8c55115c91a9656781fb161910ee49b883908750d06352943f27c6322209ece27027909de13b834080bb4bd402e481388022c9a26ecfff09b90e2e1fd838a8f2b00bc3ca47b38116259210ec40b0439122e2ba848a8bdb04142f64079807601e21c9c6f507251e4e06f92408e9b261447e47498d0a3caa185c30b133916662cc87b28d9b3cec46a46a59596282c0fd8b068c630feca59460985e205841ad926e8beb07bc980458789061b5431f45618ffa0bda29fc5bd14a512960f789c288a31d0ca9c40bd879a0ffc36e856d0ad602f21efca030b7628aa133c259066e0ab205ac1350565020e13380830c96001405a8175986e16e460a40b587be02d40ba43df8106099c32880051149099e0ba858d04cd09d6a4894e684cf099c041864b0ca20f7c13a845114f109d6374870710ea12942dc8d011a522ecc4c4898704e91296374870710ea2f5c4e489cd1b12353413ac34f21fe4e9c022811f04e912165db8d8687bf05d44bf83df028220ec2bd8495091a0d644e3804687bf020c328826715d10d4634887c68613053c1a842758fba053c974839504320c2413a87ad0e9217d42b1875084cf05d413380b5894a182402380b484cf05d4041864b0c12124c13386cc810705d42c68082824f36b43238db48107020c00281f7024e020c3528a99090a158400286e90d4a1c141ef90ff04760d3c383887f0fee21d43ee8083029e0e54135853f0b7231cc15281fb283d14fe0a793a7023a1ba438388750fba14fc0418047191e348496d85b51b3e279c6b6412781061a9454c8485154a049c2b0ca7f03f316e452f41278dd21c1c43a87dd069e053c1ca826b21fe08ec9d3811d219a21dc3e98127010607e4414857b10ce161c36a86d90c6217c424e863f1b4512163a68d5283f30d3c3748127010605d40a7839504d612142dc8d2b290a0efc27381f8890b1ba4093853f010605d44bf8d8b0f2652140888b77066e0d3c6cc85f1090a125424688430476136c27389bf054e00cc1358795072a35b43ef856110d51a964bf81750a7e0504203883b0d4a15ec24a848d115a1f6612588ba824f020c002812703ef07dc61d412792fe14fc0ba8493024e020c54c8267a74e43fc08e823b0af61b6430f41278282049c2bd8267137518260ba84930a3d171e49788a285f3099c17c4415a16616f420a85c6816b2a9c29f864b02ea182405a47939b16191c6c946099032124c0029439120e129a2e3cb1d0c8e2c5a2a8c5b315cd10563258651082914fe04188008a1716ec55c42ef8926553a127ca8b145a104451d40b594c2020e0ba897f01060bbc20280b50282093c24a848d04aa22b205ac005010602d428582ee86ab171c39642ef81060cec35f80832abe020c19d80b50d1205d4002870512fe0d54204832905de09242ad815d0b1a0f7c27482ab038613cca5582f286ab020c0ba80b50702154419d8689000a1c144bf86bd0b961ce4177835504ae156c0c1815d0c121c0c08640b581060cec05a86be830716340a28033091a003a05ac0832abe020c1fd81750aa20cec344818304aa0d5c05a82f7138e44a20c1c08302ea153c2a8818312fe05d404186890aa20cec1fd853f05721dea3c3c1a110d11b8e5cb864717310bbe51a81c305dd060e19d80050e0a25fc06682850572060c4188a35096242b40d0880e8653102405283288a170cec34484051e2a070c12a894a86ab006c124955c8107011c285873902ea25fc041868706aa1e1c18a80cc8107020c3718ac515d11b8e574864715f5078e0f185c327f9142e023850a8d4b0f3426e450b95e605d4002850b0926147ca0a86a184761a6e53a84a68a17020c285800515d25344253864729962bea285c08308662ba4285864703d5166e0d389468a9b0d944754455868a0ab415584550632248226ec141080e1e4c1bf84ad892a12341ac4083808e020a0c1c97f0a9a18f209bc2850ef5020e0ba84ad026e020c579413792fe1e3438a81370b35020e041817529a20014253858d29961a6c50484110dc61c1c0aa8af710ea13740a787dd030618f234dd4cb0b7a50cc52b44a79422129a327c92f0c7d04de97b886112fe1e3438a86fd06ae01943bd86a50d7e0a5409b459ba5ee218437e835700ca428c9c686a521821a6c20d448988620d5c1fc90a324860fb2041c4ad02ea)))) (q (q (ReplayFast.packedGroup 6 0x302c2fa8ade86b32a3c62585f5163d08e628f808081f3020412e800d06ae0fe408b813707a602c4a1c807100b203e424893050aee453c31e80c1010a08e20a6c08104f202c408b813707aa020c63a85bd15a1045e0588081022e097400683f90bf20d5c1e880591e7604bc46d4081810202c41bc8083026e0f542ea83d306b20cb4157814d1b7236cc6d58ca918a636f4375840c829b04dc1ea8081024e02c409b83d507a602041bc8359065a0abc04185d5080a105422889af029a104455f85bb187905363758c17114205344194451989636c4377840c882b36a46d28c450be6546488a89e0865b0954006835707f202c431883f3017e0cb417681bf237910160418ca10c8a326a1acc0830baa0d6454b8ca918a636f40cd81fb1b390d661ac81270106175420280470c8a2a3c625908f163d10160418405008e2b42202c5bd18e90de644180b11c4e0d5c1bc88ad032a123424a87d886f304dc040888307aa0dd41bc93fa86eb02c409b83d307f20d5c1ba8e27080a003493c854d091a227a202c56901720d5c713813707aa04bc0638d5487a31474163827d29650de609b83d50102105213bc35707f204bc13b4375a7164a220a6c1ef164502060a6825506ae065409b83d5010213721acc08307a2251c6d58b7d188a36bc64d918728310536058808107f204dc1ea845081f30a142ae94b2810303e404088830162389c006824b04b622b424688ba81f3020444180f904aa10147f58383095a053207cc883010202c409b83d3001a0a7c14d8291015e0e7410885ff001a092c713825b0ab618f425884b3113e153495b82c5019a057407c4081828204dc441835901020a64004863c86b304dc1ba837b1106389c1ac8379091a0eda1bcc5ff117d0d660e08e27026e0de41ba837b0bfe220c058897b0e460a9c1408a05025e15d41ac83b6940b389c25883b692f7389c2ff84eb096215d41db86350a3919fe35c867e92df032c146472381ee4834391834a928f326c62284111b5d08e623880b11c4e062431a892f096e08e4161896f054d233604c816b1b8922fe140851c87a30f446d548a1952a228460b8a8891432a5454b86911535220e09b83d507a6164a0c4ce27076e0622436c14100190e16a68838515e51f264cb86ba8e13274c5324703809e021235bc04f09ca5254042413787f204da300cb250b7a34ea09bc8c3026d161e0d2856f09fa16ba2a2cd950b7234ca274d05d099a390a244cc250bbd120e31486271ff5045e12e811687ff18042c341e383c6281209bd0bb026d0c46156831105510dfe04185d51b6e3284a0c8c4a83db41cc2a24127824e21b209bc1ed06fe428c09b84e9053a1afa09bd38d0af2428c12d824b1c4e156c1db835703da162c1bf87c909d61adc15581370bc50e1620884a686ff0d5c1bf85790aea04bc05881ed0b161d0c851825d04aa092c7138717076e1a343e4860506b3120c27e827683db389ca8e835907fe02c41ab8489214602fc1c28333049607b42f182aa87ff0d64058835721464e34244824b04ba04bc1db80cb04ee0ffc98a868d0e2e1c243a143ff8bbe274a0f6c3ff03d9137604194b487ff1be42c943cd819625ba1acd0a30496096c1ac80b106ae4e3401786050ab60f3427e83050bbe14dc2bc8482879b00bc13bc1a9251102c600a83cd09ba09dc05843d19b5e1a446d443af8baa4142093c1270c9619446d342fb91060772058ca45079a0bec0a080b086ef25ec22c40b18162107c713812f119a096c12a824b079a182414788a08163233412a80b10e820f441ff83cd0162499c1a288be81630ebc05840bda94616aa058c0150b1652d450880150b161c0c0978e27119a02f41bb825504b6251c0588082928f048c4a34a11879a4bf4a5a88cd04ba2982450c459241222840cc8881060a0b22450c8a108b122f669985bd163d220e44181e30c8a50d445e41e383c635fc2e08d5e910728143228882940b078c6cb47c9896211f46aa43a19a960e843e485c11ac9246e2e08d0a8c07246c7a8446d8af229f21e8c46d008d06be3ce8dc1098e06b400083d1035e3b821e8ceef098e3bc200ac0150c060f44461454599ee32ec2a28cdc802b0f3400a494787fe106c51948a180f64062320c41b18390c0e5268a430a8a291a0a1c30302860caa00aca4507fe00541c2834301da28442c9401587fe251c46480150c051826a2f841f087b24741d64015928e29141ff801524fe4bf44509399268a281412d824b0daa1b4c97c86090c8210f41ac812f06620d0c5108483097a4a74854830514b600e44628a4a94b7154c4544a4b949a292c3228a489417296c53f854314ad19fe84c867e940b0ffc93f86d70af20dfa4f3c16b1ea9251e5228593128e4bf44f34947948a282c2c945b7928e16da1acc3591409296e2a0854714bd28d60ee827b0a8e351a4e3c9c71c3e189c71244f58b6218a427a4a23850a487c510c4f9019910f639f9399247e116a1cec39d0879285633c867b012e031a508c3ff07a21cfc231401587a200524f3d39908a9271e3148dc69377034406c8e9a871b40d47ac838d1fed220605f820e8eef0b74a3e4039942a1ddc4408cde806f00e401b8000928f38ac4f3445b855613cc22d42ff852218ea02fc2ff00bd22a64dd84d5099e38c21c2d2c1010a050c1c246c38d86271c4548e368c07) (ReplayFast.packedGroup 6 0x3242300c91d0a3d17d61438701003201fc24a92dd05521b74a6045ed97e219145f645c7969209045d5457784822dca223c6ff088d07b60f68d9d139233da2a6c35d08564912124c249104d147e2b480bc8a3b175c06644dd9a7e3682258c05704d105c637f842b02e10426a43810925b90c1615482ad05060d2c84a8a76857f0afc18244ad901e26844934447885624321eac02d06be09fc96e43bf87fa007c444825d29650eee39c86ba86af00340fb430597ee0c120fbc4a703ee0d5c1c5c7410d4d0d5e0fb80830ca225fc253835707762f745f98bc71aa2102c1c543bb894e19444de870710ea1f7443b87d30caa182c4c9808312fe0eec2dc8c3b0716020c3429087066e25fc205844723c209ac15582a5009a08ec12494210ab6139ca6943bb9a4234f468383bb1aa10d5e041868506ad07de04184a703fa194454c8651077e52140fb43bf87aa0efa19ec33d11690f562dc8b7687170cdc20183d505822444922838b04ae09241f88365104206fc007437d834a0df409f8ad324f1129e00686a102b112962bd848b80ae47240a2446d96a623e20acc159065a2ba2228c8c719790e1692290fb087d0566002815883d71a043c641599212003420e80830d02056455384a729a225fc323865510b60e14579878d03d50e16a658ae7281a163452b4159883a020c340800d154e16e42de84a712fe0d3c32386550512216c3c68af715e60e140ac858d141110761968ae90ca21074400443d801a2a9a20ec3450e82020c20ac6810d79019e00d806684c716cc40b412b84c604aa10ec31d04391036096848a880b01842f6422b801a08aa1ffc43310710c1697a830480cf00a4033407989a601e21fccbd529490f5611a83d3812202945bd86db018e068493643d187d227fa1ddc40b16bd0ede3a089ec876722e4499438382d63c9a1bfc1a713390dee36c88fd0af509de1ae83f7083e4a5c2ae827686f3307c86543578e76421212ec2c71175096e341925484ab0684a92424b912e4a420bec54719be150c692414d8e761a0c986414183c21dca099ca7d09d6231a097c8f5127102e6298873280db0b04206806c8163109c8b740af8d12259204dc0f70aa902063dd8082801b02c41fc8357001a0eec3808287290e43d4084817c801b0204a9f800d028202c404086fd001a026c1ab8e27016202e409785c6813704cc9fd400d8162020437e835707f2389c9c6800d049609540a682912182026c0d0889f124e482c98a83fe81370034040938d016205340068255271a02bc04d417d82fa4b720cac6b7054d02c60ca88c30161094e05d8084826f34b42dc8d8c816306541298379026e4e3409990bb0e8a02c4a3f94b4816302c40ca837f2146389c1fc8357251e43040d3889f06f204dc057825d271a1a3438b87430df611d41d9920b262a162c149828f0aa611b42db8327203e0efc62c83231971094e0ca90a304b6092c1bf938d025e094c0ca90a30496096c9c6837b026609743008b190c8a22f21bcd53f06f10dfe0ca938d2146092c12d8357251e0fe4320837906f70d5c713812f0ab6031c36f94b70dee02021b9c41d1f650d6e2a388b0835b06b44b38000832b0dec0a0837b06fe0f4c05884070776256c1ad8373034606521adc37b080e0e0c1ad819587a60f540ca8592873b3b6c9c0414389e61cba04dc3f906ae0034860829f07a60e741ea81330286026c41f414387a60e7471383d524f230e41e8409b87a60f541dd8133016206a40178505076e08440a1949b082a101404d882c882b348c2d98d16881b1b4caa844058002370c0b58e7a87a300342a6889e876f2d045688bff194e31d463e8c870136053c2778e8686ff0f5409994ac86f70f541bcc13329690dd624a927886b31d24028823483d307a47758e0302d63c8a181ca0b060504ce099825d065b463c041427990de3bda13bc43d07dd094e3408239942a02540638a73006504ce0028132831307ec0c4413381061c1409941959ffe22b40a08407091a12b444f838282670fe4040846f14c20654006825b04960d5c0998e27016222b461c88ba832b0504530418983de2a8a0a6c2910c19050e0fd81ef161d045e2dc8c6681f3241463f4081810226bc07c408181f2011c07c80b107f20d5c71380810d020654456824b04b61e1c23b84730ced03e609b83d509ba220c09b8e27010203e41bd824b04b60a6c35f855b02b903e6441800d01f202c41ba827681f302c409b83d501f2020c08b8aab2959045e09b83d509ba03e6040813707aa27641628883022e050c07c94b4828704dc04089d9058a220c43681179c4e0a6c0bb40f9810204dc05887b913b20b1c71383d3001a0edc27e8af30f9a1c1c43f87f7158e0e1425388870872532c2528a64810302040c480f88103020412e800d06ae0fe409b83d50162045c0418143195236f462983d3152e36e42ea8db3283217cc445884d029a5404196414da832224c3fb888b109a10446dc8b810cd6066c157843703de0fcc16682cf164a06fc7544143810209e40a18117010604dc1ea880482870fe4713808104ba05342499305028506260408e2704a604da0a6c14d0102097400683f90162045c041813707a60f5407c85d50472124498285770312144c370835906f210443268c0a86f31c7c449864d0fee0de21acc08306fe4d841ac4379949e)) (q (ReplayFast.packedGroup 6 0x77e36a94a481431ac42bd40539c6a38e42ce8df6809b077c0cc805700a6067c026805b01420254023871d042e27b42bd858d27de1b5436e8c25062e54ec3bd84ea842f1a0404a87410ef61aea0efc0a1012a0746343837a82933fc471790311d6a052481b40a1a52208a4023800d27aa12c40cf8199003a0ff421383e90142077c11483e903320134023800d096223e434086bf051e0a6c0e8867721261d7453e857b007226b4988838d11d5077e0068681088a19dc0e8c6d9104d05f60be84c509a6382a0d1c73d13d90666114800d04d103ee39c92e50d02112403583bb01ee14b43a395510da60d543f24011a4da1b6c07d4007a31e1eec331860b1f5a49ac00880071f4d004693585330f7611cc25b84db0f75001e29480071c0a0a4c7c6829d1f36477c42a919b098213247d480f10a5a1552003c627099a001c32d86af0d5a3e6c7d4828f05ce3e344dd830a800f189c294884510921ffc3b484a9000e00447c68293051e38141368f9a830b2a0c5158411147105fe4698a6682fb3ec42668e0882f74c54a254171984a0ed20a9d31509fd043e61287ea821302fc8f840e99de6383c0b58f2881bb1fb40f881ef18bd02f625e84bb01824dd2058c779097502a65288a91094229ba03cc0a900f2111a054c0790b2602a40588831021102c637d83d50c8215ec4b6882d127e12b2054c0790b261bec03f80a9016202f43fe85930df605e438740b18152164c37d8079016205ec0258225134d02c62c986410df615ec1ae893f25b902a603f80790b261bec05480b1017b04b41ae92dc8163190405e840912ba02c205ed47f105a0a8c08780f3241a03a43e740a980f2164c32080bd01521bec3a29366817b1804058c89b296d02a603f80790b26190405486b9296d02a6a3f80b080f301e4a3f859280f301e40b885930df61c3c388871302fe0a1c2c986fb0aa60b2c03f8153035605f42bc8575027e04b445483f90aa6176c05e88830072048c71c903f209a0e9c01e80dd00ee23143b080a90eda027475f417d8b261bec387871302f9054e2a9807f02a615e40ef41538aa6054c23d819882a7154c0a988ad016105f64ae817d0ad20fe20bec5530bb602f4101937300720774437817c816308442a985db017a02c401c8e391e1a05bc7d5417f852e0a4c2b041538422176c0a980391c723c340b781d08163176c10892bd276e2304058888514ca239c40340b185f238e203cc2870b261bec03f81850e1e01e43fe80b102f204fc09685750df60d7461140b18ffa0a4c2c98553016215e42ba804b2856021428f953505f6068a058c2110ffa0a4c2c986fb0aa602c493c857b0bb6054c36e8341077205fc01c81a39fb63afc81f8435209905fe44f86490ca60ffc40a40b18b261bec027849b06ba11d203cc2870b261bec38787130aa60a0c13f81a3016212c409f812d0af215d4156803311524254232874900f216dc1ae812280f338ec7ee85b100f24102058c6fb0e1e1c4c388827f060a257441380b102fe011c36c83e90cf1068e2a981a3044a43f40efc8a910b5068e10882870b261bec3878713034649e405e8eed07520ec20d1c5530d8e066652e885a830b4d142c9417992324fba0a9c2fb1f5503fe2b48550817b176c2a9830314ca413203fc05f0782182202fc05f04fe0a1c07f8293114201fc196918f27320f0424988970ab6003c1959225017a042c0c240ff80be22841e0826709261eec13b405f80be0f0407f82970c1103fe1e088a100be054c20f83c108b203fc1e08b0b08b1054e03f849704fe0454610405fa44a22841e0805f0e020a1c80883d5066e0aa42fa826880bf0f0402f8608823738e47d58ff720a2411c06c830a80bf046c02f827f11420f0420f83f707621b4c0a983c1066e09dca2f913512ae1c4446e841b09f619da0a9c13f0af204b4019833106860f0446e8745095e523c206892b09d5046e13f88a10782517c20f83f707621b5408d81a10af6283c145411b87ee107c2bd8495091a1d342a841158daa18c202fc41f00bd02f62ed83a1075d017e1e082ab11420f0422c805f01fe42a41129147097e45b202fc1150782116414180bd02fe0ab412b8153273205742bd848d101e229c08d876f02f208240d180cd0bb6145c17d8e39206a3d6480e8f0d1d7e077c02f4179833200140938b1923623c3c2f68e9d042e04843228900822b0f0405e817f04fe209c15640ff8376517a05ec3c1123a11640af8115017a176c00c817904fe10cc1c382ad04d210040a985510356073417182fb202640d47bf80ff1e1922c6016801904d122b636388a891434e642c9489f9e163c1c2618f089107176c2db803920a121be0ee854314690dee249837b0c350d6e56c835b161921b636c8f330ab511ee94e8917097611ec2d4483f85a2403241cc9fb14911eae37d870f0e224c1c9cf85f7050e43dc3d5847110f920ce0f78af687630d741d883ee905b1bec1ea8641104f09a447c94c082131c0408448178d021aea2a6c8c718c905c62a681708fb3000443782d31e011de611287788f0f0d7493687738c0a2dea3a4c74512b9181630281a1018e203c05282348e6704fc4724723a62a14121afc7110e2a118a124c35f04911b8609f8ad30af5043e08790ca8d6f247405e468d9a72366a1bac13f06e919ae9d28d9c8c831bec318c6d90dba) (q (ReplayFast.packedGroup 6 0x2ac3268b91143e07ec5d0412784d6003439e81272a2e4a042fe81090519049e39e8127130e2e445d28b83143e092c208814f071e1d6c4498146824f1cf4093864917d22e5c5128b8917861044250814f072622340a3d2c70d321af43408674824f2e2c5f78b99144e2f14208814f071e1d6c449916317b1038e0718ba50c8a2e8a071c6530c9a2f8a063cbe5018e260203ecbf3171a2e6c5f589810d321044274406780fa038c1e486f70e6e050c884802d0ae6019a071c00d00ee0262056c0470421029e5ca8bdd06462cb203ec71900ee003405380ad01c62f8c5f2864d00f9038e03e80c78ca619245f540ad8bda2f9a055cb99144e07ec5ec40a7801a27bc5534099977616e45ef407d8b16261a03bc2950522003403b8083065a01ac4d94077801a2174006800b05220cb400286e300ee2e2ca658bd880ef003419686e3000a070c3238b8917ae10440ac85b3110e2f3c2df9378803700345fd400b85220f040058357065a01da005c3c103860f6c1ec82950522003403e80ab165e006c04c800d05220a6414a83d907b60f0403e80ab0016070c053401b87820f641ed801a814f0ef4230407f919a1f6413c401b801a01fc51440198036258a005cb2f1452070c219800b003202b40b680a71b8902b659781c3015a3e1c7cb82d1014e3a62056cb2f038602b47c282d3014e3a5a056cb2f03860b3c1668e95014f02b40df8f428033051c0f4801902da05ac77282451dd100660a381e908a605a470082cd1bf9002e5978a290386002c06380e3051a006405381e91bca0b346f440e3846221ca053ca29003207a405386af01c62fc2053cf2d02de3b7a00cc0bf2716058400c9175014d031e0e1809981324e2c7a1400b965e070c00582f10131002e5f680ad00161c443a08bf10bda19345f38757175102b602894bd028a02fc75c40ab87b600341e081c305220cfc2f485ed00ed01f61ed800d0782070c14884f301562cbc9c4807d00ed02ae16583d9078213cc016915b0462006c20583db001a2e3c0e18295052209ac0568099071e1d6c44980c701561afa063cbed17e24fac43d8bf4815b0f04279802d04660f6c0068bed052202b4033951717e219342498ba8815b00341ed83d914520f0403b800d03ee01fe5c7814f179101f619f85ec80ef0f6c0068be7078200341ab82b480bf017c26684c91c1d017e7dc84d51c1501662ca85da8093011c001d45f00ee068476e83f706ba3fcc9129399140e017c1e08bb9252e0b141638ed5083e10cc03e845d18da116438880cd0006154c33b86d9141e031a001c005001a01643dd800321660c9c96493d5009213ac29b83a10159016690881cf00b2031c33b407d86ba00347f98077040e01fa03bd399000a52d202fc3c1244a2ee45038ed528be107c9cc843305ce1d7417d807d00be115c05681d500ee463c7ee8fd70e36049a0eac05f00fa0f041ae8ff328be107c17c4077801a0a5c8c78159100a07547d68e3b007603641cc80770ece211c10582b10cc1082e58c86450f7d0756295871b1f4638bc0eb83990076036403b8767108e07542bf89f113fa19144c641d58d2e1a7c32f40ad870e40d48288fdb1f56075418684190fd21d8c3d793bf1fee0a5c8c78e39000a0e6401d83ca80bf01f417d945f06ba3fcc912875d0782281c0069297058a3b5420f939908b218b417f942d00be082c4a184fb015a10741d08fdb209a407475f82d3044101f61ae8ff3001a107c182945f03424a5c163835d1fe6237427c80330a660b141a1892b07ee281c173845705f62ee49cc918f0e66003403f807d09d6000a17dc2e7252e0b1c76a945f07ee0bec0d088210616115c3c481998f760662185c2fb06ba3fcc006841f060b0f0c03f42fba8be0d747f983c1001a4a5c162841f05f6116417f942d00be082c4a184fb0aa10bfe94b9225058a517ca0785a709f61adc105894285f70f041ae8ff328be107c14782f9875a503c27d88dc85cf4a5c339930c85c70134a8b42dda4d6424c67642a38476152a149c6ef072230bc874428b8bee1be417f42838e6e272a136c2590659094ea94819108a9092e65685b9198108de11d832c845317fc3dc90992809084ea82842b0a1905264eb940a8237163c08d40db9fca386c7f380db1fa9046e36a8c250dba1b642c584670c71016e00b8252800f077c34382292822092c84985050bde13fc3dd918f00b6079440b86bf24d208dc16e829d259201343a0828f0f3e1664109829b08365264776819714ba001c0a4811b118206142f38f7484cf099412880328497092c13381df0eba1a1ca088097289a21f2125c229065a52e412594b484cf1a1c141861d04da1c4c13342838d0e504436c85f92a1a16aa136c6872822025c13685350b5615c443e426d8a021eec02d879e84cf1a1c35d82298d0e099c8c7824d0d0e099c3dd918f0a5a4c841148e07034e2082133d44b1292540a114c7bb231e016c296932108e61b342d285cb0f3d085e2fc955a83bf1a1c39c81df23661aec36686bc83bf52fca8691b282ab1a940f88907191d044604185ff13b2044418b88a307fa0f941be4111810625fc340878d0daa5294041897f0d021c14088812d027e1b543dc89d9212618f4117803311723fb44308a228223020c08886d512fe1a043c6800506ae1ee42bd81df211a3234a7581552791) (ReplayFast.packedGroup 6 0x83e07d808281eb0d140b386bf07ee499c07a83b7041d0ef685084e50af503960c3808501ca072a1ddc08329590ed64208d8a81d30e740744033806622245ad43b38e56072a1d7c0330b3e05121d4c0bf22e50bae17581c4874f0bdc1e882ec8733053c8134031897612f4018896e87231de425b438f8c6e1cba1c6c1870af50e0e37f842b0e5d0df61be8383176e36321c1c5450c8a19aa1bec37d0706192c242438386fa2edc6c5437d8ca2191c4e890b2831306245008a1303ea28620c4c18912422a721bdc5b9014d0dc63088d9086ab0d3c8a190da80d310240344353869208dca36432b879200342c58078862f0ff42b4954b249e0694239950d153e549213bc00304ed0b6e07a90ce84bb1a041dd4095812a0972147d2f5076502be20480ae851727dc367916684f31f040f282af05a907b611b94b0832b1a1c39e828a825f26ac365819503da09e41ae828f07fa500416d8cbb008e16d466881a5126e1b5409742db86ba0a3c1fe940106ce0cb4136824d21820684467428f8d260cb412f824d078a0dfc24892e7006509e636589ab03da06541ae82790c3e186c11d825f049a1c54a00824b29be1bc4007811d06e250f43eb87d119f633cc2a288512a5909e60f6819506ba17f44578279065a4cec65d85b519a2141c28a42798bee07b42db86d3032a0d7412c827905b6407c002828f0a8a1ae44e142db85360a44002854507723da213cc98105b60f0413c42dba9fa09e60028c6306462d1a0f6c003032a1a0c4578743205506561ae86fb032a06e68c789750f7506561e4835d10c61c4ca0087ab0e2251fc0ca86230b120dfc441419584b20f1a0a4cc371b2e104464540a7801601dc5ee955f014d01de03b8bdf032a052203bc1ed00ed0656053807117b201dc00593990c962f7a03bc0a700ee2f5c0ca8bdf00e2192c5ec4195814e01dc5eb800b066e17a412c889480ef002c1ab81b917bd019e445884d04f1002e0058bd9014e01c403b806717ba05260dc8bd680ef01dc0418bde80ef029c00581c117b1019e487806717ae031c553406780ce2f7c00582db17b1019e553867d014d002e005800517be029c487947f17ba01dc3268317174220445538bb10f2a2b8a005c0a70292002c5ef864b0106103c5ee400b82924d1439b8625014e551c005832b2a9e019c5ee864d09262e82033d54f04b21a2c19d806703290cae5eb8649230905265c38b95014e0cac5ef835300ee1a240a4435386562f7c5f080a7089e0d4c5ee8851111e4eea1a9c32b17be029c4878b7f27122cc4aa786750db6113c5ee864d20de2e84157848f215a0684553432b814e192c041864717ba0b043c08bd6862f2dfc053420d90521b92053c32b03d62f740538bd90c9a2e820f5c20d17be252c34081498e7a4954a6340a79296243c0a481eb029208345ef894b21a6102c39b85ff0df248fc28d94052a362e540538b87093a23545e0814f086e0e4c3f94149929617fc1068bdf0df22f8418b8b95067e029c0a48ba10c7650145e08287093a2e1c2c88eff11a90cfe37c873d113a1a04a30414982922f5c3298bdc865708342c58bde8293252c3dd8493129608340a48bde862f083491f8bde84cb1be434189f304c90c3637c8dd0842f0f243d5420d841a2f6410b864b17b9085e553820d042d031e34380c6842f020c5ec82170c8e2f5a10bc217252108361068bd7000a129c328811117b90b6e0888aa6841b252c1068b3512290836a6494c709262e84948891283db1c140028bde8373194c8c241b783da090419182db036e06e41b841b78fa61fc40db911e83db09043e187c506921fd440c837081cf0cdc21f939928be2ee4503841f084a0f04106845927e6039c0de820f0b1a05642a981ed0baa413a145d2f105164e7a185c30b12462c4a185c6490c9a2c5a182c87d06590bee32588d685f3162ca5641f98b1a162c0ed858d060a0be40fc82fa860b020400282fb0b1a0bfc1db89ed0e721f34383887521020c14323811114d62a4451794ed14790c165348a2d147653b454542ff800a129a17dc2f90b1a29fc041821714f2001432384a7022229ea109c6ff04250be6041858d05f22cd43288a7885f316e42c6865114b20206249808085e31cec9a542e780060d5a168ce0b02d237ba15fc16f07050ade75282b71d3d034643280d901a23a9415bc5811cf50ad69d4861c856300b42cd4297aa421af213cc1a50d22117c33482af09da0d4c1f9426991022c2c3b841bf87ee0ae421083f080a3014408581bf028909962fb861b24621a3a122c031003a09a2119cabd0d2a2aea118c4112549088620382b684170b4c18086af0d8907de39e92f08317062ca9b41e9a3b24f4a0eac23b231d05ae11b90fe82c3069454f412f881206941ae8b7f07e61e5424082bd025e0994569811882ab1a1420482f722a6029415f4147864652c2093c1550ff1038e0c98210818f0dec94840ab8a620332033c067250101de5ee864517ad002e00680770016026203ec27d046252ca005c58b0015019e2719414801701dc006800b17523e44a498bf125220034558400b80ce002c14a8291001a0f741e4812700fa038c063407d85220a54005806707ba0f240938299001a02ac14680cb017e463c2ab807c8157070c13e823129c21c54a59407d8cea0a3427980bf0196085425e807d0ff6))))) (q (q (q (ReplayFast.packedGroup 6 0x23e0c880ed0b164b02046d27f0dae4e6439f808903223d3c19b93451616071417581bd05ca0a9418c889881134e6497e873f08020cdc3b8845b04fa0aaa043c46f03ca49ac1f081de80f70e84804854480bb0174002808700f621dc02e907f1251021e03d887720f6017203dc05d000a01ec02e870700ba1ba4373892880f70034481807b00ba1f04044808d010e0cb40aa93310409021e3e987c1047651b40a9823711bd01ee04787d300ba021c03d816102b208eca62836b069a49b40d3850e80f701ec43f87f7011e067c11d8a810709067e3e9946d033e25f42d98982833f017400285b5125901ee0cf805d0e0e0174002805d0dd201ec49685b5124901ee02e8153050601ec49d86e9033e1c1a03dc05d0576017403d815306ae067c16c907f13450b6603d800d00ba0cb412685f700e2021c16c868301050b661fb861b0e2e233c39d81a70a3d0aee325898c850701ec503819f00f601741ab86b520f624d20cfc07b02a601741ab815500ba09b40cf42378112023416c419f833e081647485b911dd067e43b87c1011a022416c823b00ba0d5c1968155931216e44e640e784b2039a03dc07b02a7001402e407b8836247c02e8089011a054c470807b12aa0d4c3e1823705b1054e02e8083094e25140b085b51299023e041805c8117001407d407b81120234634405d80ba0c3c468805d85fe055415d81a500ba011c2c383fd010e52bc37b87370e2e19c42b483d1114501762c7819f00ba022c03d86f72202455c0a982c116be0f9c3db407b811601ec0cf805d011e08143db83e70506140c0a989110df611aa141c05d081253ba102c3e90582071c6128502811f067c045807b16be53e41be408b80ba022403d8409011e023475787b307d2434ca77805d0112023c3d9808d1d5e0fa4760819f040901ee0cf805d011e0224046808b1d5e1ecc1f48ec100f6434c102c089011e17747688ecf0e360ffa03dc05d0f66023c044819f011a3abc1f481a1057a021c06090d300f604fc3d8407b8112023c0468eaf010e007403d892f08fa26347648eab03860f2475d407b811e02243d9807b1d42021c0af85db1d0e3b3c532816d1b9a0024206408b833e0174204808b040a440414181cb0cfa0f62141c08705822dec30287b6840b021c28183391221022e0458089011a01ec6128e8b0582140a0cfc05d0812021c0458089011a06940cf81610f66072c74582bd05721e54a238e8f040a30948a090711d263a3428f84c30b160a0c4634205840a04c427b822c80bb021c20383090e6e106405180a50812495402e82e50bae0fc421680cc8833021c20480a5081e1cdc045808f011a455c7bb82e50e2d103e93683650a1d0c2633e830887ff0ffc4f143098576101c2078309014a106220dc00d11f5106604381610f2a1204019856f296e10642dc894488330ffc047808d0b72263c49286ef08224fc2207c407014a023c046895313b6278c907816100ba12044ea85a10d2219b4a5b88511262223ca0c4407834a0aee9e682ba87ff16e44cc43d987b2023c046895313aa276c4f1866d10a2223ca8c8931034a1bec1ae872287b316e42d981a512f90df62bd92790ad6141219ec68505820cf20aac37d02aa4f321bec155057726d42da898282ab055417f837d0576163c45942bba8ca00342c7860105750df60b3939907ee1cfc1be89310c021c5c4cf814f11a2022c044808d034a552c78e93d71cf10df60b3800d07ee1cfc300871705774e6448185b90b164aa415d430f8b7616e446543098b72264217fc2ff13bd05560aa92d905ff16e44ca42bb811e02240468925132222ac4bc895f0aa6151c0a78f6b1d124f5c7a4415593be234437b800d014e1cec20192250e2e24c42c7858b133e058c4598969029e055447780470d0623244e6898b13b6154c4c182410a863cd20aac58b12d2272c33e89cd0ca6276a026c047009a079207dc60b02aa1c1404180fb0576129a07dc0fb02aa0bfc32a8b4485ff16e425380fb01060bfc0aa8b4f07fa182c38285b3169a15a42c381a51fda1b8424d42ff894e0554041860b0e0a0aee0ee8fed127e2d4c0fc86c9104208d20fcc2c10d0a19ea0eec6d916f505561ab81dd0106129c0aa94ea822f045c63c41dd8106129c1ab815511d60d5c253808302aa03ec0fc951503ba129c1ab83fd28761dcc04141dd83f20d5c253808302aa0aec17f81dd0b6a350217fc0fb061d077616081dd0eb64a5215dc1f9094e0ff404180fb169e33fc2c682c124da295c1f8834d061107e62dc8357094e020c0aa81f90b6633f20fcc4a70b720d5c041815501f6182c382907f0b6621d45a6908129da34640e0840f06f907761fe83f107e6102c1a692e903f105561fe943b07b104460aa82bb0146147207dc1dd01f62bcc0ee80fb0c8e0bfc0888afc87b30dd404ac587034a025444483f28223077407d811107b241fc08886511ac50f6600681dd01f621dc3e980050ca22fcca378c5485ff191c0ee80fb1b2e04443288d9e83bb0b2c0ee835700920bfa0eec2ff001a03eca5780050c8e19441ec824121aa0774088841283bb077461d8c71191d0f663288647014e2a6408885cc87a31b844444317862e49e21e5c3c104ed03ee1e583c30106001407d86510b72521460c43cb801a020c32880fb15310f0e00680a7041e001432894851875) (ReplayFast.packedGroup 6 0x4d1471589ab0b1e092c0f1902702c6500a103c195247e0f6c07a8253204d078e9cc8194837b337c2dc8450832b06f44b981e3032906f60de81e3800a25ca0dec973001a26ac0de88770fa60cb411d946d12e106f64b9907b1355065607d86ca829b097c196411186c62bb206ec2c107fa1a141e982f504ae03740088097081d037616083fd0d0a0f4c17a825701262b52068cd1b0b6a06f205bc40922a6044408140138f52004a054c04d25b202a410394b481534b6402680a9016e547a054d2d9015102de1cf82f90b2502a6a5a804d829a00141ab804d04e902161ab8ae8809b108c9128357009a1cec397839f15d10136196804d21561cec00683f708464c3430c868324f2011c4ee404d865a1cec1fb8423261a186405b927880430b8c0f24007810e001c39e868727ba1aea003c58b0e7a0a3c010829b0e1e1b4c9d0800704be1a1ca7081288043001c006924710e1001e147834528fe021c235858f009a021c343873d28fe06543e4800729c20a3c199828d068e0d1422794d7010a02a40b1802114ca06147288f671f76400c98d925511a603447c14021815e078c27a83970536188c2bc8021057e4ee2057ce511ece05b47dd404d851e0d141a3858f009902a682e905b0906078a026c73d0d0e30942aa86ba800f1a1ca70828f066651fc0ca828d068a113c003804d248e188ca4180ac809b0a3c2278007068a52e402690f8800f001c147834528fe021c23540078b16113c34394e10e7a0a3c054829b248e0a5c80a86db0c460f7415093df093a0ccca3f8195051a0d1c1a287050c161aaca6b8579225a001c4e980af24aa0fd494f80dd093a1334010c9c703c637847118e11004237ca057c49d015e13a424181e305b102be01c80ae81530a3c39e870f0da6545c14e823b27421a1c9ef947f032a0d14006858f0b1615e400389d30152058c77640a991aa409c53280a927ce31c492a83de85b31334720428f8d0e1cf435e40dd80720372057cec31336390203dc3fb00f61a2c3f387810676096415c82f70d7e14c4057922e841b03142ef407b80f62cc2094d44d051d01ee1c086db00f60feca0085fb27120ca43d8407b8d8201ec094852f286d04a629c854f25220e0203dc3fb0db650042fb86d30db21b0410693890d1654ec16c873d0b520cbc35f807b0852160c3bd80eb05ee0bcc30b83e9025101ee04185e300f50b663458fee84a31ce435e872f085e1cb2094c35d04a2164c43682dd02520b62175c3c900f1083ea0c93d90a5610441a787f70fb61d6c21b843928da430c06f81d7041d03d61ed80f481570a64186408785d6021c39c868729ba0bfc17d8e210926225c404953d0e7203dc397872d06264bcc05542fb8d0e021c17d82ff8e720c1c99242fb8e72026c55042eb8e720ade34386bc81bb0844125902701ba38444cd82b6810f021c17586f707750bae369868729ba187430d808725ce0dfc43e42dd8ad6471216cc82504cd017602e874e82e701740b942d580ba448215dc05d0f25008e02e8022854b0174368428380ba101213ec05d224508de02e87988427017442f420f80ba4db2102c05d100507d602e914c8027017400941ef80ba1d2a0edc05d221d065e776819703b507a63d08b7083bf4bc4388939e82772ce450b8b6480bf51ec38c806d098204ec0f481df03e2280c39b86f721de0a841a395471c2e085446c805f03de27b410741f183ee0a5410941df8e3201b432481f1001a2f4438c813b03be07c4a3f8c2c83e31c640f8813a83bf1c6409d834f03be07c6985909b0d7d077e38c813b1be208140368d7b16d209040ef884283df07d40f881ef18fd07d651b81f514e1084e37b8984841f192458042058e3204ec39b943083ff433c9ff41e98e324b6407e41df890e34420e8ca710b7229520c8c00d00f104ee0c8865300db03f409d806d03a236042c5898083a303f409d806d03a20be446341d183be07a40e8855083d3162c4e241bd9ace0f0c5b2406d80da06f40efc3cf195d06f6040800d000a083c5e98b6d1aea067ea428c3080db09b40cf80fb010601b46ba419f87061ce40c8d0d71ad904ee09d819104da064432881548323064417c8cd0827703f40c881bd03be334409d8b35033d05460a882d4833f35bc0238aa8827706445b78c87033e35dc120813b186651bca7b86450fae1f4c20585450f8a1fc416a911f055e1bf439787111ade37ac0fa81e882772dbc120832304260abc16a8d6f0f8a1fd432293f50a8a04ec0ed41e9808e2c120efc0fd037a067c0ef81e9000a194404181ff190230ac191864b1ae63d0430684b304d608dc2058204846f47dc8f042058bb214220ffc083065a49ac0f2823b21260abc7a081ff0c9630b20ffc3530f86192c16a8c8283d31aac463808305f61a0c666921f21323d020efc0fd0ca22d9c041864b16d21bf416e41bd81fa06440de88c70e760fdc38b8683008e0f120dec0fd037a0be40a6c14d010507163dd8046837b03f40aa922506ae19144b08544833f00341bd8bae833348e43f941918b1632bc2c583ce82ab359c2dc8d0e82a7154c7ab40fda6d635c2069c2cf05a63f2a01ec03d244102760b780d30366075c2f087610eca1db43d281e8811f0664921408d80ba074c07e954d10061e0c3c2876d0f46027418f81fe81131cfc9498089011a0cdc047889505d9)) (q (ReplayFast.packedGroup 6 0x6dc00d414b83a204ec0fd805f0036052c1a78411260227dc3f790810a924fac097414b8042006c0de8c2d0b16051e3268012827704ec0108c2900be03e409d801b1ace001c6b683231056051c0ea8d6a827b182c3ba413b81f2090402f81391ada051c614801b136e182c19541398036068c0ca40f9827603e208fc34f08221d5207cc0f925aa03e40e881fb00be17144bb822281f304f402f871903a210cc00d8d671a8226c409d8c2901f20d3c0a792e90b161e6c39887df0fc61d6c3f08013047a090c2e785d10fa6202c44987f321b6506421c8437023e008c09c816f046e07bc24f84d68277006c2198195027610242cf813d065504ee09e805f08662d9409d8cb712ee2ccc476832b003504f60e8860b0042017c09e8b3316ca0d3c20889f716b904f60e8860b0042006c003805f0d16052c1a784110b16058c0098553027a27dc96a413d832a006c09e8d4104f6053c7ab870d210d052e01088ea80bf052c07e805f02a22d3400d8737139606520a8c14b0036017c07e8737032a16e44e58b648297052c02fc01b01fa017c0aa414b85960654023801b01fa1cdc12d819480db16e45384021803601b4010947f1ae9008603680210036001c86b813d803635b42278b6480430084036c27500da004c089c58b003501b600d897f0c9a085c209402180420b2c6ba801b0df606541ae81b9008d0086a3f801b832a006c07e806d295a020c1fe846e8037065403694ad0106044c165802102d6359c0ca806d295a006c0ab808302260b2c010816b1902532c615411382d652b400d8157010601b43558199027a054464089b918561044089814b1ae609c40b9888682a305440cc413d833205aca56808316fe065409e8bce833305aca56808300da06540108b6682d752b407d8157800a52b20a8c26d295901ee5bf807a80db52b404194ad001a05440368d7517a6055c5b68005033d055e03689c1032a1e1ca56806d02a203ec6ba406da95a054400d80050ca2195c6408c2b00da1ba4208815716ce06647a54157a95a0544328864b038235ca0a8c01b295a055c0a88c8482af52b40ab81f9000a30c2007c3fd049a50bc007825510f9055ea56800d02ae01b432b816b2959055ea56800d02ae05ae0b58bd282af1044a56826d001a055c0f68b2b1e960cb43f8823b04f1055ea56826d001a0c8c5958353111a1abca0c401ba95a020c0ab81e3066e006ca5682e71ae61a1432594811ae9078e00d94ad032a100c0f182e71ae6192c4648d7482af52b45dc835704ea006e00d815703f30544a564157a95a0654136815703f2000c0b58c3083f352b40ca81eb84da011a0f1c047032900862fc802083b7150c00941bd9856001c61841b78ca6162c0094195903a09ca0a8c6570102004a097cd43000e3522094c387094d044e20891e10eb6457a064c7d10fa642043f8878f0e3d019e06f81d703b500e61308220802700e40ca851b002603240ca80390b1e218c03387131b920caa033c60b001a0e1c0ca8217025e23fa01cc195025248fc4d4806720ce06544d5815100722b6400680a7281a044a01cc9ab02a2019c208800d014e0d3c0db87310b7e494401c41b7832a163c1cc824a82a326ac0db902703f625dc2e2824a8253004c0644067832a231c564824b032a1cdc006806702a2409c92a812882a3551c0ca412980262e946048cd70a422b6a009c01320ce216c03381950e6e4952009c01302a1044e2c790268027044c28c81bd069e044c3758067032a519409489810496078c445888d0fa61f84a36836d0e4a08ec08e804503d6004c5ac41eb96fe08d40fc81dd0d9215ea009c84d0be621ac322906f0aca158c10d801283c74eeca938c5e837b044c09481bd130104a603381950e7a50c494183fd09e1044e0a881291302044c0dec7190c8a04ba0a8c00d12e104a6089819528fe1cf44f68ab2822704a408986cb04be00341c386eb032a163c81380f5172251bc1a787d121021f741258a31072a317c31487c68253044c365800d0596065432289810b1e409c09494190336222c0fd87d328de07aa094c00d032a044c365864513021cf420880670d321af418e84370fe21f4ca378675250e0ff423c411385961bac0ca800713021a5408983230461044e03394e1022605442888ac104960d3c0238195000e260403385f90f76463c15a823b06d61f4484094090b7e17240948c5c836f163c0ca4151832a019c39f87170806216a089c195001a019ca328b9080cf00344b8885b00ce044c365406786ce019c30588c7037a171c5a481e30a9a1c541038c0d069e094c4c081b729ee0544570840b055e0fc40d284510b6a01b2129c067051d081e3888206837b078c0de8c5900ce094c4c0828f8d020f1a129c1bd00ce2d0c1208147037a1c440ca88631805081e4318194837b019c0f18195037a2604a3f85b90b1e409c1258b4518be301412089ce837b06f42dc8711032a218c0338b4506460904a588c04837b16e40f18c5e80cf1a145ac860b118e06f41038cb10e2a065479f898110b616cc657824b00ce0d42103c2530c1616e44b58715032a3cfc4c083670496163c813820705d63012103c14f040d094e0f189a8840f546461792da83c7065491f80c904a61b2c38a81e3040e097e322898084a7094c3418b5884a71c540f182071302065491f866307b6) (q (ReplayFast.packedGroup 6 0x25fc037871507da10b4035406f810e25fc18a806b8dee000c01b81290ef60202032c739001a01ac06180cb00ca10b436a86d3236642242ec89ed0212472c0ae83330b960c6c03782b10586012c0c1406f80ca1b4caad91cb0daa10b4006831b0586209c153406b92fe020c03591cb00dd01ae035844901ee24aa041c739084602a417880b9066901be041897f008e40043bd90f9029a23640ff80c1008e00dc03780f9025f0a2457540f9800e00340238037054e11b412284b9000e551c009817d0c920d02037c0070dee1ce4387800d008e00dc037801b13160a9a037c6f7001a165403740eb835241f4192406f80260a9c0378245116245f425c81a9035d020e023897f0ef600dc00680f11256433c8e981ff025201340d88871003613bc04140e7831615ea04ad109028501fe01b81c30e7255443698607028501d601b868729c2060201bd2f708461ce407382b7006e1a2435e403792fe039c97b86bf006e2d2c0bb40378dfa4c2c03a80e70d7e4c2c86780eb019e4bdc09782db026a14c439c84150dfa0034355839b05221574023815107ba058c1c88fb502f600dc6e281891bfa380c7068e01256a384a01bc6fd01ce1afc39c84151f6a05ec98590cf01d6033c16d8013001a1aac01b8189099a3e747c48f991f7a4ad47db40378026189435584d3099a03e40a9803700fe01cc46a87670482211c04a41539f963a9c1678fd081f315e411291db01f2408a0a8c0e70e7210540a6c04701a104d607386bf25ee4c2c00681f7029a0b6c0979011055a0aac45882270962059409a414d8d7e137c0bb412f82121562073c97f01ce04bc0a6930a81cf4c2c4bf80e7029b175c49e40e783e2039a045c5410025020e04585bb0105052e2ca80e6825704f4068407b825601ea09ec829295e039a09dc743139504de928801a8007000c09b41358006065a04cc003013104be00182f88253000c2a2410380061372073c0032959034600194b4816f000c32e409580061962045c0031a45020e0018af081031924009404d80061a32002c00318a2314c3488c568007000c00280808007022c0018ae8809316ac00d400f97ee006a005c5690035000e024800b009a003c37f8003065a3cec2fc814d049a156c3094003811609d40248705009a020c0ee8fed127e000c204943b00160924342800f012a274c2eb83390472095c05b40958d9213ec41083390205020e045800f0092002c5ea801b0b660342007c003003e020c007856d0ad60c14097400f8106012404587051fda09d4024800b009a000c00f8787001a0cb4094800e809b0134041c56900920fe4005404d83d604ba024c04905de022c13a804902c2020a024c0030116039c023897f04ea0dd41fe809480070134001826d0092002c073cb35008d000e02683f7001a04d40058dc90782039c001841f252e517c13b855d065a0eb4126877702b6503c467837724f104d62c6804d04da0f2c026800d0d420cb2026c08b15d20134a57812f811609d2094c2c72941044e93c801a8143028436f41078b52006a07ece07003500b6016894081f740fc81d859d1ef101be03782a70ae608aa07ccfdf05a63b1206fcdf90b3a391a042c30b00250206040800a80bf1bd4292400b80be002c11d800d0d3501de29783908017002c03b868300be003404280df29c2003e24c8f3b001d037e00587bb00ed003e467812d001d0216136800a80ef07ac005405f865a002e07d8077001a002c5fe8b9702521ba41a78c892206047402f400b914a04a400589ef02522cdc09a801302522dd402fc5b3062e006a022d4c30455002e042800b0252017c6c7400b810a01dc006841100160d3c0839423274e4b8443a887f02d242043ee8044801710440058d511785021661a850b186a017ea57805e808b4e9c87f8045069e1ba439287f7284623dc208888723f6083c1eb90c30a560c040eb862f04de037c0fa828310cd01de1ab827500ee02149d383571149021600a80f9010a047493c80fd08061612083d0ed1d0103f62b4815908da129207cc085031a01dc0ac823b21fe0d5c3c54085810a0e2c00983570cae0ed203bc357002a03e45f2810700ed03e600a83572abe029c07c85bb008e2ab207cc1fd16a9017e2d9801a80431bec387401b80360084a75401b80364b6402f406d93da154a02fc05f00da059c089801b02c603e400980fd185235040a7812f0a8603d46b6412f80da006c08983db01ea054a07ec0fd0bb601b407c81130026006c2a0813b025e17141ed80f50aa64132097c1130036004c097923f0c9a152209dc06d003604ec91f80f50a9219146a4413b8226004c00d80fd0bb6017c2e28649027648fc616413b80be01b40b3801b02c653ea036c01b0b1e01b407c41398d86004a07cc11300361cfc0ca805f0b1e058c4f68c0f1a1a295467e8553029e0e8c1ed8f5680bf006c9cc802100360f2437d90ef190a017c6418113028d017e010894f0036017c10b8c8080bf006c305800d032a163c09e4021801a2fec010858f0035008601080f90272074409d81fb00be006c1a786ef082212ac4fb826b061a350a010c0f90042088c09d40f983a204ec0fd80f900be090408f8c8d0c160d9c0ca801b086604f643183c90b163ff403c413981f207440a5813b03f6017c1208151023e182c00d8139027a270419541518296) (ReplayFast.packedGroup 6 0x1724091413b82aa4112098c14d028638ca095c1bb042104a64a88c1c8247170c53341198006162c0038552815f04242e480ae8073024c01c4111a1320592081c889024503ee00581bb041203f407590f3043d037602c904c81a31cbc02c40cd8aea06ec0598106817305644f38f0880a703ec0ab8052816b014c0ac90471ef6167482140a58a92172429e409982a6058471b40138026055c719404981060122048c34f0dde12aa03fcddf02a63c4a03ece550b3a395a03dcfc11f7e16747b9406ba07a38dc0ad90448007000c0684039812e03aa019c5b3001d000e0018047029625fc007c3fd0106002c37083fd0106003c0888c1b22dd00461fe871d0cc9003e03f80b901d500161fe943b0106002c07581110dc202e445d4003800a000c216842307fa00e4394943b210e003c00880b50396110c15982e5009a04b42c983f30a6a14dc019848d0f2d003e01c8005000601ac3be8083001d01ae0a58094801f0ff40028423287610b4319800f0cc601ec3be80cd001603b407587d5288e04ca026c091155d00e60a5813680073d1401c82b900060b7c035804d000a0ff40a58083012a0eca035c3fd0dae00441f7404d8e6a0012001c03905720abc7a2800f000a003404c807b00060ff40a5808307de1b741a686d7009203ac397809509da1c4406692370146213c17b81cd06920da201cc3fd07e200460a58082801f03740264005827a01ec0018011009a17c40a580830206003ca2f820100d6102c052810b01d616fc106855f0dba01fc03e8615215a00cc1578039182e02641a78004814b01ac0a58083001e204c04b88b50a6a03f2035c14b01060ff4035400f8296020c1fe874324b6003c035c3ef0dba0462007c0110296020c08183fd0816029415e82e507ca072c0e6806b001e042c07585df00fe01f4095400f809a13b4a5d81290e024c54a868501001e04ae612813104590296205804d01060ff41f986dd0dae1b6c07584ed288e0294a5d83190c8604a2008c14b01060ff4160801100d20fc404b80d302560cf43a1411981d6527c02440a587fa0fcc94d83f080f7046403d813b02320ff40a58083032a4e5410681970a6a03ac36e807f00fa0fbc1338033089a112c05283a6832f065404181bf10260834066411982960462059c0b320950466006809916fe01341fe8083272a065404a87290e4e3d141f883ef055e0ae436e834d0db6033407580a309da511c3ea81cd19da046408e812904760dbc2f9884a832b020c1fe810b001e012404b86d908fe1a2c019826715a61882085c0830035035e085895081ab035c06a8f02831b063478386c71e12054c0b08ddb1e1603c4381418d82a2053478589971e1105ce0b98fb902a6383a0b9c16102aa382a0aec15502c20b42063cf5702d23ea2059d04d0b3a3df2016c5730bee1be436f8491093225fc444401d803a00b4003818c805b00b405986a8805b031c059819502e625fc0cb892f0d6205740164197803a50140b940659b8a054c032419582e6007437c897f0ab613644df40c789c6031a0bec58f09c9031e063855282f70d0407c8126818f00740b98029067e15cc4a4826327ba041a059c01d092a05cc2a9873d0ae600a49ee82291292041c4f68262803b05f406880c7003a04fc194817b0166020c1fe952482f7031c19481730f72011a063c97f09c605cc0bd8285050e0a040ca86d7018e11cc3dc813d05920edc01483fd296506560b984e312fe136406384770c71031e063849a82f725fc06386a90c7a05ce271817b02e6063494880d082f7138c0bd41838b8a1044145417b82fa1cf4003802903060e1c29d800d0b1e13940c5817b032a065c5348a8b049e235451d8a79069e17141498c7126ca09ac9ab41978052065c5cb8be9014e2f0c20894ed0212053c1c9888c832f1bcc014834f032e045c6a68d5d082207ec25586290335065e014814f032e327420b89ed1635065e0cb8c89281a27b45834197829e0d3c29084a3082227b456541958a92369c6c38be3150a32542e2834f029e3aca0bdc0810a9200a40bd8a9117de365c29089ed164105ee0bd8c8b014e29eca06814f16121e6c353857682f717144f6843b0bd620dc41a87d321024f6451e817b25da2b320c6c4930aa5060e0c0947f0305062e1ed845483071cf4003818313da1e2a0c1c18309c602020c1c1750b1651fc2a941818b16154a0bec4e30aa505ee0068b9882ef28b40408a2e8193436c20880c882e704a40408002816714b4059416b8a621df20b2c00b020d02de26080b68027130c00941618992004a0adc4c700250566265801282af1344009415589aa004a0a9c4cd002505462678012829b1314009414389a6004a09ac54700250426250801281f3194c009401b8b5a006a075c5af0035034e27d801a817313f400d40a989ee006a04ac5d70035021e0d3801a8107069400d407f8ade006a03ec571003501be117806e80eb0104105405d80c20172037c27f00f901ae1fd928880cb054c0328ead059a3ac2032c0d3107d00de0be80128053472c03280290dee00da032c02904ba1ce402386bf0e5a019470b893c80cb175c2a8403784ba0532014c7390706472c03280370e72070c03f806b028602541b1807500de00dc39c814300520942037c047006e1ce438a83f30e5a168c075406b80ca00dc0e186d7010e)))) (q (q (ReplayFast.packedGroup 6 0x77c0014171802a05c210dc015075d085e00a9140842b099400141f783ee000a0a4c0150291062600a81888237000c00a811a80df0054037410f802a043a108c229000502b600a80ac830b00540c2417f802a05fa107d2f10005082e00a87488413085c0014207802a0efa101c01512b90806877800283ff280c00141fd802a0d02093c015024d07e6227800283eb005410e41f390c6000a0f8d021000507be00a88e683db005446041eb802a24620f1c01511a5077600a88ba803f005400f41d9802a20f20e8c0151849073600a859e838f00548b041c5802a4a220e1d47b000507069ef8002837f005421841bda68a000a0ddc737000506e63858002836f1bec00141b18df2000a0d7c73d000506b600a8c96822f005408b41a9802a31aa0bcc015172505be00a8c7282bf00545654143802a3262095c015191103ce00a834a81df005410840eb802a28ea06ec015147d036600a8a4081ab005465240cf802a28f2066c70f0005032600a8b3c818f005459f40b7802a323a059c015180102ae00a8ca2813f0054649408d8e1a000a03fc6ef019101ce0f98d62807735742e18d4c800300ec789807309c20002039c003002a00ec789800907920f746ef812102863c44088934f033a3c64a3d8c25013e048a01dc49d0076048403f403b80763c0c0048299053e000477e8efb05fa18ac44887b5109202dc30784e71e210006001800905323bf414f8efb043200ec78183dd0ffa000406a82d321623c6a01ec04105a61eb43d787a70f96091c07c87528077002414a8efd05363bec01d875f224e4ec478d403b8006005404680090542377c14d8efb00760f241ee880d007a01cc03f8f11033a309404fc16301d1023600a800300120a846ef83dd01b203cc779406b802a0f32030c0ab0005010e00a8488807f0054095402f802a0852004c0030b16000c2c7801500123c2c017806b00c2411401f81390ffa246475e8fa903661f3c00a817f0212283201fc00300d6018482280091e1600bc9a2809900861ff4027870320ea03bc75e80cf2a6a3ea480d803f0366413407e8527027a2474084808d1ead01ae001801500121be40fb806b268a1c3c02180190222411404c87fd20ea05e40bd8fa880d7000c0048113268a010e017812301b90026001802f00864d142bc9099207a050c71b87fd00120c9ca9a8a6314ae294c2e2904c80c3000c84c802f253a280c384904c808741140a68579207900be0218121005e080c03090990af201aa030c01500c23ea401780430406059c1088c250aea03340dd877d01d500be00a80611f52010c71b812102ce057c0178c25096e04ea030c0431c6e059c0b783610e8a3c2a021c0030b16000c00681670ffa3af40d481ad018e3c2c2bc903d008615d402580ef203654dc06780c100b63d5c0308fa9268a177c0a6904d208a12f41c890990df202840d58165064e412c059809f0a460f9c3b582bb206506b6001801502ce24743a281a91f52162c02d87fd02c60cac0e3947f042e049c0a3843a835300540b38918819704d468440578182032c29880568223485408841a7802a001402341a38016020c09b949f01d504be00a8003192604bc39e80071b1e02046cb86f910c60034a8d8c3f014e2a0c6ab814f082e27b4588418b8b1e000a097c12f1b1e03e46cf412f95e604bc0e289e5107504be6cf81470032365a090c58b000503d61e48002811351fc0014053835a05343ce402d8b92170c57b401580060f6c00a4019805a000a00ac01900a6005497f80890005005600180190b1e0054272858b0aa6000ca3f818a802b000c9cc8003247e00642bc80530b1600542c781a301ea06344008aa70242051c09741a5834a2a1c0408a8c834b03e441c41a38346000c00c90750b1e014c440923f226a1dc20c5c003247e062a0d1c0030b1e162c0298019247e1b1c2bc81a32a520d1443c41a3860621a40d181d9021214fa0d1cf131d9606cc7dc419f8116076c5bb408faa6629fa02bc92b02c9006600183db034600641af94648033000c98486d50b16163c1a180192a6e15ea00cc00326121b542bd8003034a110419893090dae4e640cf8ff307b648fc029858b002a163c11280190622122c02b887d011e51220d2c0030346067c98486d30daa48fc1ed939900a6162c00a858f0e7e117438a857b0c36006424583108347000c029858f226a000c2c7805311024c2436a923f07b64e642c5838d0ee1067e001923f07b64e64029858f0e7e0cdc134929281f703a409180fa80a7000c1ed80528337050c0a68e4e81bf05540a881611c8901f60ca80df0336050c03e8dfa8337418c2ce8f8081bf05540a880de832b03ec0aa81511c95014e001819b032a1cfc38786d50af604fc201871725fa162c2c7805308ba118c07782e912b20fa404481390cfe011a029c0030336065439f870f0daa15ec9a2858b030e014a07dd0650286395a029c0fb00b2014a0cdc3b70303060400140538006162c09c90990376014c0664199810603aa0cac00307b606520cbc099027638ca0cac0030b164e6497e858f0e7e1a8c38184550aa61b1c0ca813b813204ea0cace33003a02620abc3fb07fa06220a5c003005a4c1a010c003268a36d464f85490b8a060c3768c490df6008438983b10816199c872413d94f62a442e285488247048c70c8a828247) (ReplayFast.packedGroup 6 0x3e00181210326074402d81b102e2003c0178031007e061c00f4031823615ea017c0030326074402181eb02661df484c81570331003e0018193001e07448388573005e1df40cc402f8006064c0e881210ae6003c838805b1ea62d4c2bc8033035602340d88107006a00bc1c781c1015a028c01883e707d21e4417640358006064c0e8817120ea48c402d893f20e23d4c5a981b10c4a18e47da863d125e1e4414a803500aa01bc035803b807603e4039406f833601ae06d80691d9a40a403a906c80d305840a98e568067000c04689ec803f00b4009400f8006064c0e8808d00d2007c017806b0176003a00fc00303ce02340c9805b024201bc034801f006501be001821f00d203d4097801f001e01bc11780710822047a037c00301ea01bc038c5b5035101be21c85b50fe6304452b8cff10460b5a035c77d0385016e001807101c6085402340318812071a015c5370385005e0dd8016804f03d4001401781a20702009c0df02f9000e0de818b0006004c14394890026000c143802703e61c4c00b82a9202200ac1d583a50bfe2474672402b802606dc1bc4027822a004a00bc121002d008608b817f03c620ca00bc0030316004c006805b041201e2001c18b000500260cf82388007048400980890aa60024001860b002606dc00683d500d601e40378093002e009c015809700b64c9c05a40038062001c00181210156048401880070196048403f8031000e022c0848020811701fc00185c5013204840188007002606dc08c8009011605bc0fd835d0772411c0218fa6813300c40038236800700c404f81210062001c009823503e61c4440f904902a605840a68e3b0012000c820407f8062001c2a4807f1aa604840a3407f80fe001c09080ca80ff152408b8007024201fc0fd8099013e358434c85b31f5a03bc0218136813f004c0db918f0f760d744ba4099826a1a54004810f1f5901fe0908549000e051c5364031824200c445b8191002500c600981b70062080406540318062004c0db800d07aa01ac0378079002e009c01580bb0186031402d89a5264e4c3c01780ae80df004c00680fd012601e2035c013001a083403c4031802600344f4812100f1004e0c58012805b4264918801b80fa006a009c163024200b404f818b005a01bc12c800700fe02e401880130752033a018c02d00de09640038031097a01ac155401381320024009813b045902e603f802d00de096400380bf01821dc425e80f3032d01fe037802d037a001c05e92c101e20764a9a80090196053c115406f805a077c090806f29c2188c188818b00fe25b2037c18b024200b40ef8711019a1b4c30f86c7000e154c00481bd01961c54181896d0af201bc05c814f0239033e0798770813f083c388814a80ff0a3405f8702805b00340c5802d11aa027c03f8a69145a03ac53c85c501ed01fe006818b005a2354090809f0e3201fc0bb8081019e04f407b402d8316048404f871900fe00b40e88229097a036405c8579030e04e205cc0090242062c0e884bd0e32010c05c811320ea05448174113a6e6180c38d8e3a81b3062c10b402d8316048403f80d9017a04c43de84e5023a00b40a68fa4805b062c09080d902621ef404f871909ca044c02c87fd02b23a0c76c8f5903661f3c01641598316036409887bd00fe04840b4818c823b3d5408e8fa6826301fc0c5812101b202f4004814f02a204c20a7c12102c104c67aa90391f4e15e408ec1691e1103660908eed0af2393406c8151001103660908eed0af2393403f93710261027e0de812101b2027c03f812f029e07ec0ac811d0102311a065c12f0aa6032c0044159824203640408d5c829f048406c818b01022a2a08ec1670212053c7aa8f2503a212f206cc12101b2047406c807f03162a4206cc09f00fe03646268549025e07ec0068bef02ce053c2908f251642010c7ac819b026d036604f807f02ea15240ff81bb0052059c0a78f5501b23c9410e81fb1b260564036800882b3076c68e40d982ce07ac10b8ded02b2002204fc117013e04740c580d8823b00a411b40b38052154a04fc09f037a02ca055c1350155027e03f81bd013d02ae2a98008813f053c055809f0b6604840058109044e3d5203fc12100fd03de1a7841118e24d941518292816f2eb45de8b85030605e203fc07f03ee06f42a980b70012022c09a822118320d3c0b78411046e27dc68340f381ee03ca05bc00d0aa607a4004407f831606f4090812f001a029c05b811d047a03e403f812a847b048408f411d837a048409780b7023a047e07c8c34823b07dc11b81bd024204bc00680a7023a0164561814f03363d6208ec6ef069e04740898111047a053c0b48117023e104411d84ab04d625b211ecf55003a058400440b7801a029c0fb8c3b016e29fc6a9822f069e50340a7873113ea2c342df813684732d3c09a8b56846f062c09085530606002211ac12f04630dc434a890a845f02dc2088c3a80df01bc27940218042364a116d0390e0638ca115d04720921c6c818422983b200ba113d099253a041a0a4c5b3029100860108a8c84470d6c045813515dd0886065812e833717042e4812e82fb066c724815320c1055e29b86dd08cd005600a815680430054010417b802a05ea001c17d0005001600a800481c70054071421f867e000a10ec0150875001e003800283bf)) (q (ReplayFast.packedGroup 6 0x4e00583bc800b0484002801300360872009c0010242016c3fe8013097a003c01e8f8b1f3e3ee47518079007100f6000812100b61ff400984bd001e058474f8f891f3a038416980791f1e08648588fbc805f016c3fe800f005e3e2c7cf8fb91d4600e67c982fd043200f48ea402f80b61ff4007815102c23a7c7d88f891f3a010416985790d6601e43ce86c505fa3e3a00dc1470102049c00381fc80270484000800b0182062c02f400582420004002818b07fa003c3fe866e800b004400580010242039c060877d0386002c090800101ce0044060877d0af6062c03c8027017a1ef40ec800520120524017400580ea0042000c001024200140ff89970d8e4a7403a8194800b062c01381630072048400d80350af2003c018817300e200140c5800100161264a17851300860184047801307fa07340ee4043800a385c0ee804280730484002818b004e058c00d80350af2003c01881a480370604002c18b024200fc4f6801b000900760338122803700340c580b0800b003c00d8005003a05ca002c03f13da001c0908004803700fc4f680070242003c01b8005843a02040fe4001824200140b2891701fa021c008801b000200e403f804980720034024818b00a208940078037007e140404d855306b24a1c0c483e300c9012608c91ec8073002c01f857b1292154c04d84148003006c0028165122e03f40438011001600e4007803500c205cc038818b0af22474010821d006204240268001009200a418140018002393c04e8eca809b11cc0058055020641c2024c18b000a059448b800f02e600440f680fd123a00d42bc803100c207bc5a8401b801a00140b289170022003c02b80a901a605cc3ac818b00350016008800f009214dc02b8095024205cc0c5802103da0874084800520d6055472940498022177c014804382424a740c5800f0aa605cc00dc1270027051c10e4011801e002c1fe8049034e020c0d181cb00220254026400f807e003c00d808907fa062c09081d100da12f400985790086020c0e34043831607443be81c3011200fc090806d0036003c0c581d1097a1df403089ed033602940a3807280370484076800b030e01742bd400b807e1b5436e857303160484005800f01120ee403681eb0069002e01f86d5024200340c5800b0ae6014c02c808b011a006c03b8119006e07f40bd8021010250c40cd821d0312344c021806904822a9a00dc08d0116002c0298059024215b42b980352132254400d408d8116002c0298059007e15d4090818b0ae60ff44f6806d040603ec11081950b8600cc0cd81db1aa5022e2ba812103161ff43e780fe80a71b542ba8121031615cc36c8029011a022c3fe805b00f2187c31f87cf11c6014a042c16b0385014e0298084811b1b5409086dd0056119a045c029024215cc2a9801280eb16d401940699fc2386c0ad8fe480cf15e400e803080c7426440d816480c301a483481551ca1017e38180e68063017c01880e880bf05cc0ae839c80bb01d438140238b660612002c121004e001434a802300ba0204621405d800a009c34a80230d32313c93586830bf2504415a80050d321a5462781e5058a189438c805d040e08ca02ec5bd1831008e0038027000a1a6401180811881008e01381af0c4a1c6434081f10d761af4011833300d6402438d81bf09050016002800d070e1c640c588d5014e16e405b4005800a048404040238a5e4a1425c847d0ced001602e80230d3206b40c580eb0256045c29085b3000a057a02ec0230d2a1a6400380d500ba1f443ee834f0316037408b862900bd01760ea946c80471a6434a86250e32008c003818b00c251b402e823b231e2a4c0c1823080c30d3c3e883490fba0234861405d800e51b411d918f1ac1008e030834f0d321a7434a869f0dd6019c031862f04de022c96d808d0692214ca3690db047e008c9b280910afa0784082936300ba1e0c2b39119024a16ec0a04091a6ca15f42df855f281a2be42cb804880470184375869f0d2a1a7434c8067011a0d24a36823f00c618bc137808b25b60d3c42981050abe436c18e8321004625dc2df81e10afa165c13e82050092041c232940d162e2c540699355035e1af2011c1d322ca0a0c011408d8dd61a7c34e806100c618bc137808b25b610443f9888d087210dc9ec832103ae0d3c2f2808d21b61f443a8857d0b2e0a92046c169036a0b52045c411069e1f7c3ad87e10fa621ac44987f328da436c08093d9087210dc11f81d70642084c13e882f0ac6159c2f285d280cf10441a783552186024414987e10b7e1fcc21b831d036a17946c58367035e1af434086c1162a34a42da810a80c31a6434a806100ce050c0fc80c880cf001c06a8b7f018d018634a869900ce0d3c34c869d0d2a1a7c375808b000e10440c581f9143623c4030408b8822062c045808d16fe28744798060811b062c20889eb00c22a1a045c18b08222a4c4fc806180c24ba2033c0671ac22d8c5bf8d5a80cf001c0fc8b6080c31d6c3f088930fe61c8421c8067086d00ce019916880070184001408981c6000a03fd17d000501e614c800280eb063c00140718372000a037c2a1000501ae14a800280b70a7c00140438522000a01fc08d000500d627580128067170c48d400f8006064c00780ee806305840aa8ddc805f00bc0a8814d20b100be82a816120a5) (q (ReplayFast.packedGroup 5 0x1c004800303160484007893f1ea600340bd8172801b00040d88012800f00240038005007e0484005857b286224fc5a9800d00221afa009c04f00f2193a008c71500020484108800300d618f441881290221003601f86bb00130604000802927ba048400682110d8205940018262800b000c0c58121001a002c2bc80052852012ca618009006a004406b801327ba01240b24013824215e4001800d03160014a14804b001202cc01a4011800600340c580052852012c2bc8009006a035c02b4009800a048400680030316089484c91db01ae0592002c001024200340c580030af2002438a9307000a0e44009838900de01e443c80108027062c090800d000600141c88579006a154c00081b10006062c2bc80090e2a4c1c0078121001a00141c8803703fa005400982410042002c1fd8045044a00a4108875903da177c0b285c900d1004e001843c800b000401f80090e2a0484006818b000608940609537000a475c2a9863d00d61af2004c03f000206c40c58121001600241b2810d0bfe28cca18855300260304a9b8004802700fc0058001036200241b2810d0bfe28cc090800d0006062ca18855307e61c5c17085f70af20e4401a8079002300bc001818b024205ea004c121001a062c0018579028a012c0048391006a154c01f8717000206c400594310d023ed45194009800600040c58121001a05140258225000a475c02b80851f6a009c0e2400582420034001818b044a15e401a90990056476c03e80628007003c1fe8003039204b40044003807e00040d8818b07fa000c1058121039a01b4008800f00160684002883107ce01e400b80d1001215ec0e7805510ae12d400e8060801300fc000818b024200340028003106201e41b1806d07fa04fc2bc821b096a00d2001c001036200440018009034200141f38016801300fc090806d00220ff40c5800f0392110c0728579006a1df40164003807e0484036801107fa062c00780590006072422180e50af2007a001c01100b200fc090806d03160034005891d034200141ae83e707d6004c2bd80510036000c0ca803f024201b401a9099002227b4007819b006601cc012846903b605b41b94003807e0004090801100b227b40018009033600ea004c00100de016c17680470cc600fc090807900da27b4312800f004600240a89057204a07d47634023a02e40b47f48859200d006e01f818b0242004402c89ed00da048c181802320bd004e01f80010362062c09081a1000a1b6c48e801100b201b400792310af218fc03c803102460182002c0010362062c1fe81cd001e002c050857911ca1dfa000c18b02420004009806f0009) (ReplayFast.packedGroup 2 0xa000409081b1001615ec006819d08e203140018dd10932222431a40038316048400580050af600340ce80c10e06000c9168111269e42640038009001e24fc4a8801102f601ea008c00500060484007822302aa3702006c00b000a15ec00680190001003600580050af6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35684 : (runProg 6 (evenMask 217) (s35684,get4 s35684 0) p35684).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1_H3_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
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
  have Z728 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1309 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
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
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2564 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2592 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2688 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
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
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3116 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4209 := (m.poolC true [21, 37] [2] 0 0 (by decide))
  have Z4210 := (m.poolC true [21, 37] [2] 1 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4471 := (m.poolC true [35, 37] [4] 0 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4550 := (m.poolC true [37, 62] [2] 1 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4676 := (m.poolC true [49, 50] [4] 0 1 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4709 := (m.poolC true [52, 55] [2] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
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
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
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
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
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
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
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
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [30, 33, 46] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [33, 36, 39] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h52 h64 h79 h84 h93 h102 h106 h107 h108 h112 h116 h119
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s35684 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3644,Z7613,(R u1 Z4 1)⟩,⟨Z780,Z4734,Z780,Z780⟩,⟨(R u126 Z1541 126),Z5442,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u121 Z2547 121),Z6781,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u84 Z186 84),Z3866,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u84 Z947 84),(R Z4887 u112 112),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1704 65),Z5626,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u126 Z2800 126),Z6906,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u1 Z396 1),(R Z4270 u102 102),(R u1 Z396 1),(R u1 Z396 1)⟩,⟨(R u7 Z1139 7),Z5031,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1920 u102 102),(R (R Z5719 u102 102) u107 107),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u121 Z3059 121),Z7107,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4526 u102 102) u112 112),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨(R Z1338 u122 122),Z5310,(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2207,Z5835,Z2207,Z2207⟩,⟨Z3422,Z7372,Z3422,Z3422⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3718,Z7698,(R u65 Z25 65)⟩,⟨(R u1 Z823 1),(R Z4788 u102 102),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1581 93),(R (R Z5474 u107 107) u112 112),(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R Z2611 u122 122),Z6813,(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨Z270,Z3986,Z270,Z270⟩,⟨(R u84 Z1013 84),(R Z4926 u102 102),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1773,Z5645,Z1773,Z1773⟩,⟨Z2847,Z6940,Z2847,Z2847⟩⟩,⟨⟨Z452,Z4322,Z452,Z452⟩,⟨Z1196,Z5050,Z1196,Z1196⟩,⟨(R u7 Z1990 7),(R (R Z5735 u102 102) u112 112),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R (R Z3234 u61 61) u64 64),Z7189,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u93 Z631 93),(R Z4598 u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨Z1375,(R Z5356 u112 112),Z1375,Z1375⟩,⟨Z2332,(R Z5852 u112 112),Z2332,Z2332⟩,⟨Z3470,(R Z7443 u119 119),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3780,(R (R Z7747 u28 28) u119 119),(R u1 Z41 1)⟩,⟨Z882,Z4837,Z882,Z882⟩,⟨Z1634,Z5495,Z1634,Z1634⟩,⟨(R (R Z2664 u116 116) u119 119),Z6853,(R (R Z2664 u116 116) u119 119),(R (R Z2664 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z322 71),Z4058,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u93 Z1058 93),Z4979,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨Z1818,(R (R Z5673 u107 107) u112 112),Z1818,Z1818⟩,⟨(R Z2928 u119 119),Z7003,(R Z2928 u119 119),(R Z2928 u119 119)⟩⟩,⟨⟨(R u106 Z485 106),Z4422,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨Z1224,Z5245,Z1224,Z1224⟩,⟨Z2041,(R (R Z5789 u107 107) u112 112),Z2041,Z2041⟩,⟨(R u126 Z3305 126),Z7222,(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨Z686,Z4640,Z686,Z686⟩,⟨(R u84 Z1425 84),(R (R Z5383 u107 107) u112 112),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2402,Z6715,Z2402,Z2402⟩,⟨Z3528,Z7480,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3827,Z7798,(R u7 (R u1 Z99 1) 7)⟩,⟨Z907,(R Z4857 u102 102),Z907,Z907⟩,⟨Z1657,Z5592,Z1657,Z1657⟩,⟨(R u52 (R Z2692 u20 20) 52),Z6887,(R u52 (R Z2692 u20 20) 52),(R u52 (R Z2692 u20 20) 52)⟩⟩,⟨⟨(R u7 Z343 7),Z4203,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1106,Z5001,Z1106,Z1106⟩,⟨(R u108 Z1853 108),Z5693,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z3018,Z7060,Z3018,Z3018⟩⟩,⟨⟨(R Z543 u107 107),(R Z4472 u102 102),(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R u121 Z1277 121),(R Z5279 u107 107),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u57 Z2095 57),(R Z5811 u107 107),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3352,Z7267,Z3352,Z3352⟩⟩,⟨⟨(R u7 Z723 7),(R Z4670 u112 112),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1475 93),(R Z5402 u112 112),(R u93 Z1475 93),(R u93 Z1475 93)⟩,⟨(R (R Z2453 u79 79) u107 107),Z6745,(R (R Z2453 u79 79) u107 107),(R (R Z2453 u79 79) u107 107)⟩,⟨Z3575,Z7543,Z3575,Z3575⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3651,(R Z7631 u119 119),(R u1 Z12 1)⟩,⟨Z798,(R Z4744 u112 112),Z798,Z798⟩,⟨(R u126 Z1546 126),Z5449,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2556,Z6785,Z2556,Z2556⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3881,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z958,Z4892,Z958,Z958⟩,⟨(R Z1734 u42 42),(R Z5632 u112 112),(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨(R u126 Z2813 126),Z6912,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4282,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u7 Z1146 7),(R Z5037 u112 112),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1925,(R (R Z5723 u102 102) u107 107),Z1925,Z1925⟩,⟨(R u108 Z3103 108),(R Z7130 u28 28),(R u108 Z3103 108),(R u108 Z3103 108)⟩⟩,⟨⟨(R u108 Z585 108),(R Z4531 u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1353,Z5321,Z1353,Z1353⟩,⟨(R Z2214 u44 44),(R Z5839 u112 112),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨Z3428,Z7404,Z3428,Z3428⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3738,Z7715,(R u65 Z29 65)⟩,⟨(R u65 Z843 65),Z4797,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u93 Z1590 93),(R Z5481 u112 112),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R u52 Z2620 52),Z6824,(R u52 Z2620 52),(R u52 Z2620 52)⟩⟩,⟨⟨(R Z295 u102 102),(R Z4006 u102 102),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R u84 Z1020 84) u116 116),Z4944,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1788,Z5650,Z1788,Z1788⟩,⟨Z2851,(R Z6958 u119 119),Z2851,Z2851⟩⟩,⟨⟨(R u106 Z470 106),(R Z4335 u107 107),(R u106 Z470 106),(R u106 Z470 106)⟩,⟨(R Z1205 u20 20),(R Z5197 u102 102),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u7 Z1996 7),(R Z5739 u102 102),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3247,Z7197,Z3247,Z3247⟩⟩,⟨⟨(R Z647 u79 79),(R Z4610 u107 107),(R Z647 u79 79),(R Z647 u79 79)⟩,⟨Z1384,Z5361,Z1384,Z1384⟩,⟨(R (R Z2342 u110 110) u125 125),Z5858,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3495,(R Z7448 u28 28),Z3495,Z3495⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3800,(R (R Z7753 u28 28) u119 119),(R u65 Z62 65)⟩,⟨(R u84 Z891 84),Z4843,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1640,Z5500,Z1640,Z1640⟩,⟨(R u52 Z2669 52),Z6858,(R u52 Z2669 52),(R u52 Z2669 52)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4078 u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1072,(R Z4984 u112 112),Z1072,Z1072⟩,⟨(R u52 Z1824 52),(R Z5679 u107 107),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u57 Z2941 57),Z7016,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z497,(R Z4434 u107 107),Z497,Z497⟩,⟨Z1228,Z5257,Z1228,Z1228⟩,⟨Z2048,(R Z5793 u107 107),Z2048,Z2048⟩,⟨Z3319,Z7233,Z3319,Z3319⟩⟩,⟨⟨(R Z701 u110 110),(R Z4649 u112 112),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u84 Z1429 84),(R Z5388 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2413,Z6720,Z2413,Z2413⟩,⟨Z3546,Z7504,Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3833,Z7824,(R u71 (R u65 Z125 65) 71)⟩,⟨Z915,(R Z4870 u107 107),Z915,Z915⟩,⟨(R u1 Z1666 1),(R Z5600 u102 102),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4211 u102 102),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1118,(R Z5006 u102 102),Z1118,Z1118⟩,⟨(R u108 Z1862 108),Z5698,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R u57 Z3022 57),Z7070,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z547,(R Z4487 u112 112),Z547,Z547⟩,⟨(R (R Z1309 u28 28) u30 30),Z5287,(R (R Z1309 u28 28) u30 30),(R (R Z1309 u28 28) u30 30)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5818 u112 112),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨Z3359,(R Z7277 u119 119),Z3359,Z3359⟩⟩,⟨⟨Z765,Z4676,Z765,Z765⟩,⟨(R u93 Z1487 93),Z5407,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨(R u46 Z2469 46),Z6752,(R u46 Z2469 46),(R u46 Z2469 46)⟩,⟨Z3609,Z7558,Z3609,Z3609⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3665,(R Z7645 u28 28),(R u1 Z17 1)⟩,⟨(R (R Z807 u79 79) u112 112),Z4750,(R (R Z807 u79 79) u112 112),(R (R Z807 u79 79) u112 112)⟩,⟨Z1560,(R (R Z5457 u102 102) u112 112),Z1560,Z1560⟩,⟨(R (R Z2585 u54 54) u58 58),Z6790,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3885,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z998 84),Z4897,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u106 Z1746 106),(R Z5636 u112 112),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2827,Z6926,Z2827,Z2827⟩⟩,⟨⟨(R u65 Z424 65),Z4290,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1161 71),(R Z5041 u112 112),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1931,(R Z5727 u102 102),Z1931,Z1931⟩,⟨(R u126 Z3201 126),Z7147,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u108 Z590 108),(R Z4543 u102 102),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨(R Z1363 u28 28),Z5340,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u108 Z2288 108),(R Z5843 u112 112),(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3437,Z7417,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R Z7734 u28 28),(R u65 Z33 65)⟩,⟨(R u65 Z851 65),Z4826,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R Z1604 u79 79),Z5485,(R Z1604 u79 79),(R Z1604 u79 79)⟩,⟨Z2629,(R Z6840 u28 28),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),(R Z4022 u112 112),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1030,Z4950,Z1030,Z1030⟩,⟨Z1794,(R (R Z5656 u102 102) u112 112),Z1794,Z1794⟩,⟨Z2888,Z6985,Z2888,Z2888⟩⟩,⟨⟨Z477,(R Z4343 u112 112),Z477,Z477⟩,⟨(R u84 Z1213 84),(R Z5211 u102 102),(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u71 Z2012 71),(R Z5744 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R Z3260 u125 125),Z7204,(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z657,(R Z4621 u112 112),Z657,Z657⟩,⟨Z1390,(R (R Z5366 u102 102) u112 112),Z1390,Z1390⟩,⟨(R Z2347 u125 125),Z5864,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3503,Z7461,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3806,(R (R Z7767 u28 28) u119 119),(R u65 Z66 65)⟩,⟨Z897,Z4848,Z897,Z897⟩,⟨Z1649,Z5504,Z1649,Z1649⟩,⟨(R u52 Z2677 52),Z6866,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4095 u112 112),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1082,Z4989,Z1082,Z1082⟩,⟨Z1831,Z5685,Z1831,Z1831⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7026 u119 119),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z509,(R Z4442 u112 112),Z509,Z509⟩,⟨(R u57 Z1244 57),(R Z5262 u102 102),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2075,(R (R Z5798 u107 107) u112 112),Z2075,Z2075⟩,⟨Z3325,(R Z7248 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u7 Z707 7),(R Z4654 u112 112),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1433,Z5392,Z1433,Z1433⟩,⟨Z2420,Z6732,Z2420,Z2420⟩,⟨Z3563,Z7515,Z3563,Z3563⟩⟩⟩,⟨⟨⟨Z156,Z3841,(R Z7847 u119 119),Z156⟩,⟨Z935,(R Z4876 u112 112),Z935,Z935⟩,⟨(R u65 Z1689 65),(R Z5604 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2751,Z6895,Z2751,Z2751⟩⟩,⟨⟨(R u71 Z367 71),Z4229,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1125,(R Z5010 u102 102),Z1125,Z1125⟩,⟨Z1893,Z5702,Z1893,Z1893⟩,⟨(R u57 Z3032 57),Z7075,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),Z4502,(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z5291,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u121 Z2128 121),(R Z5822 u112 112),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3384,Z7300,Z3384,Z3384⟩⟩,⟨⟨Z771,Z4687,Z771,Z771⟩,⟨(R (R u93 Z1497 93) u125 125),Z5415,(R (R u93 Z1497 93) u125 125),(R (R u93 Z1497 93) u125 125)⟩,⟨(R u57 Z2512 57),Z6759,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3615,(R Z7588 u28 28),Z3615,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3689,(R Z7690 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z814 1),(R Z4777 u112 112),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1574 u29 29),(R Z5461 u102 102),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2605,(R Z6796 u28 28),Z2605,Z2605⟩⟩,⟨⟨Z247,(R Z3939 u107 107),Z247,Z247⟩,⟨(R u84 Z1004 84),Z4902,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u106 Z1758 106),Z5640,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2836,Z6935,Z2836,Z2836⟩⟩,⟨⟨(R u65 Z431 65),Z4306,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u71 Z1172 71),Z5045,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1981 7),(R Z5731 u102 102),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z3211,Z7164,Z3211,Z3211⟩⟩,⟨⟨Z599,(R Z4551 u102 102),Z599,Z599⟩,⟨Z1369,Z5347,Z1369,Z1369⟩,⟨(R u46 Z2297 46),(R Z5847 u112 112),(R u46 Z2297 46),(R u46 Z2297 46)⟩,⟨Z3446,Z7427,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3762,(R Z7741 u28 28),(R u1 Z37 1)⟩,⟨Z859,(R Z4831 u112 112),Z859,Z859⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5490 u112 112),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2660 u116 116) u119 119),(R Z6845 u28 28),(R (R Z2660 u116 116) u119 119),(R (R Z2660 u116 116) u119 119)⟩⟩,⟨⟨(R u7 Z317 7),Z4030,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u93 Z1051 93),Z4960,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1814,(R Z5660 u102 102),Z1814,Z1814⟩,⟨Z2924,(R Z6994 u28 28),Z2924,Z2924⟩⟩,⟨⟨(R u106 Z481 106),Z4358,(R u106 Z481 106),(R u106 Z481 106)⟩,⟨(R u84 Z1220 84),Z5239,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2024 u119 119),(R Z5748 u102 102),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨(R u126 Z3292 126),(R Z7217 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨(R u46 Z670 46),Z4625,(R u46 Z670 46),(R u46 Z670 46)⟩,⟨Z1421,(R Z5370 u102 102),Z1421,Z1421⟩,⟨(R u62 (R u46 Z2362 46) 62),Z5869,(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩,⟨Z3519,Z7469,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3823,Z7777,(R u65 Z70 65)⟩,⟨(R u84 Z903 84),(R Z4853 u102 102),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1653,(R Z5587 u102 102),Z1653,Z1653⟩,⟨(R u52 (R Z2688 u20 20) 52),(R Z6882 u119 119),(R u52 (R Z2688 u20 20) 52),(R u52 (R Z2688 u20 20) 52)⟩⟩,⟨⟨(R u7 Z339 7),Z4102,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z4995 u112 112),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1845,(R Z5689 u112 112),Z1845,Z1845⟩,⟨(R u121 Z2961 121),(R Z7043 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z519,Z4462,Z519,Z519⟩,⟨(R u121 Z1270 121),(R Z5266 u102 102),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R (R Z2080 u102 102) u112 112),(R Z5802 u107 107),(R (R Z2080 u102 102) u112 112),(R (R Z2080 u102 102) u112 112)⟩,⟨Z3337,(R Z7254 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u7 Z716 7),(R Z4662 u112 112),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u84 Z1437 84),(R Z5398 u112 112),(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R (R (R Z2449 u79 79) u107 107) u112 112),Z6737,(R (R (R Z2449 u79 79) u107 107) u112 112),(R (R (R Z2449 u79 79) u107 107) u112 112)⟩,⟨Z3569,(R Z7524 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3860,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R Z942 u20 20),(R Z4883 u112 112),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u65 Z1698 65),(R (R Z5618 u107 107) u112 112),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R Z2767 u119 119) u125 125),Z6901,(R (R Z2767 u119 119) u125 125),(R (R Z2767 u119 119) u125 125)⟩⟩,⟨⟨Z386,Z4262,Z386,Z386⟩,⟨Z1129,(R Z5023 u107 107),Z1129,Z1129⟩,⟨Z1909,Z5706,Z1909,Z1909⟩,⟨(R u121 Z3046 121),Z7084,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z573,(R (R Z4519 u102 102) u107 107),Z573,Z573⟩,⟨Z1326,(R Z5296 u112 112),Z1326,Z1326⟩,⟨(R u108 (R u106 Z2177 106) 108),Z5827,(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3390,(R Z7354 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z776,Z4709,Z776,Z776⟩,⟨(R u126 (R u93 Z1533 93) 126),(R Z5432 u102 102),(R u126 (R u93 Z1533 93) 126),(R u126 (R u93 Z1533 93) 126)⟩,⟨(R u121 Z2538 121),Z6771,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3620,(R (R Z7596 u28 28) u119 119),Z3620,Z3620⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3645,Z7615,(R u1 Z5 1)⟩,⟨Z783,Z4736,Z783,Z783⟩,⟨(R u126 Z1542 126),(R Z5443 u102 102),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u121 Z2548 121),Z6782,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u84 Z187 84),Z3868,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u84 Z948 84),(R Z4888 u112 112),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1706,Z5627,Z1706,Z1706⟩,⟨(R u126 Z2803 126),(R Z6907 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4271 u102 102),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u7 Z1141 7),Z5033,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1921 u102 102),(R (R Z5720 u102 102) u107 107),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R Z3069 u107 107),Z7123,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4527 u102 102) u112 112),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R Z1339 u122 122),Z5315,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2210 u44 44),Z5836,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3424,Z7378,Z3424,Z3424⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3719,Z7705,(R u65 Z26 65)⟩,⟨(R u1 Z825 1),(R Z4792 u112 112),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1583 93),(R Z5477 u107 107),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R (R Z2612 u116 116) u122 122),Z6815,(R (R Z2612 u116 116) u122 122),(R (R Z2612 u116 116) u122 122)⟩⟩,⟨⟨Z287,Z3990,Z287,Z287⟩,⟨(R u84 Z1017 84),(R Z4930 u112 112),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1779,Z5646,Z1779,Z1779⟩,⟨Z2848,Z6941,Z2848,Z2848⟩⟩,⟨⟨Z454,(R Z4326 u102 102),Z454,Z454⟩,⟨Z1197,Z5052,Z1197,Z1197⟩,⟨(R u7 Z1992 7),(R (R Z5736 u102 102) u112 112),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R (R Z3235 u61 61) u64 64),Z7191,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨Z632,(R Z4599 u107 107),Z632,Z632⟩,⟨Z1376,Z5357,Z1376,Z1376⟩,⟨Z2334,Z5854,Z2334,Z2334⟩,⟨Z3471,(R Z7444 u28 28),Z3471,Z3471⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3783,(R Z7748 u28 28),(R u1 Z42 1)⟩,⟨Z884,(R Z4838 u102 102),Z884,Z884⟩,⟨Z1637,Z5496,Z1637,Z1637⟩,⟨(R Z2665 u119 119),(R Z6855 u119 119),(R Z2665 u119 119),(R Z2665 u119 119)⟩⟩,⟨⟨(R u71 Z325 71),Z4062,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u93 Z1060 93),(R Z4980 u102 102),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨Z1819,(R Z5674 u107 107),Z1819,Z1819⟩,⟨(R (R Z2929 u116 116) u119 119),Z7006,(R (R Z2929 u116 116) u119 119),(R (R Z2929 u116 116) u119 119)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4426 u102 102),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u84 Z1225 84),(R Z5247 u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2042,(R Z5790 u107 107),Z2042,Z2042⟩,⟨(R Z3315 u112 112),Z7224,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨Z689,Z4642,Z689,Z689⟩,⟨Z1426,(R Z5384 u107 107),Z1426,Z1426⟩,⟨Z2404,Z6716,Z2404,Z2404⟩,⟨Z3530,(R Z7482 u119 119),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3829,Z7803,(R u7 (R u1 Z100 1) 7)⟩,⟨Z908,(R Z4858 u102 102),Z908,Z908⟩,⟨Z1658,Z5596,Z1658,Z1658⟩,⟨Z2719,Z6888,Z2719,Z2719⟩⟩,⟨⟨(R u7 Z344 7),Z4206,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1108,(R (R Z5003 u102 102) u107 107),Z1108,Z1108⟩,⟨(R u108 Z1855 108),Z5695,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u57 Z3019 57),Z7061,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R (R Z544 u79 79) u107 107),(R Z4478 u107 107),(R (R Z544 u79 79) u107 107),(R (R Z544 u79 79) u107 107)⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5282 u107 107),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u57 Z2097 57),(R Z5815 u107 107),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3353,Z7269,Z3353,Z3353⟩⟩,⟨⟨(R u7 Z725 7),(R Z4671 u112 112),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1481 93),Z5403,(R u93 Z1481 93),(R u93 Z1481 93)⟩,⟨(R u46 Z2456 46),Z6749,(R u46 Z2456 46),(R u46 Z2456 46)⟩,⟨Z3577,Z7547,Z3577,Z3577⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3656,Z7635,(R u1 Z13 1)⟩,⟨Z801,Z4745,Z801,Z801⟩,⟨Z1553,Z5452,Z1553,Z1553⟩,⟨Z2560,Z6786,Z2560,Z2560⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3882,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z961,Z4893,Z961,Z961⟩,⟨(R Z1736 u42 42),(R Z5633 u112 112),(R Z1736 u42 42),(R Z1736 u42 42)⟩,⟨(R u126 Z2816 126),Z6920,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4286 u112 112),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u7 Z1148 7),(R Z5038 u112 112),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u46 Z1926 46),(R (R Z5724 u102 102) u107 107),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨(R u108 Z3107 108),(R Z7132 u28 28),(R u108 Z3107 108),(R u108 Z3107 108)⟩⟩,⟨⟨(R u108 Z587 108),(R Z4532 u102 102),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1355,Z5322,Z1355,Z1355⟩,⟨(R u108 (R u106 Z2282 106) 108),(R Z5840 u112 112),(R u108 (R u106 Z2282 106) 108),(R u108 (R u106 Z2282 106) 108)⟩,⟨Z3430,Z7406,Z3430,Z3430⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3739,(R Z7717 u119 119),(R u65 Z30 65)⟩,⟨(R u65 Z845 65),(R Z4806 u112 112),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u93 Z1592 93),Z5482,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R u52 Z2623 52),Z6834,(R u52 Z2623 52),(R u52 Z2623 52)⟩⟩,⟨⟨(R Z296 u102 102),(R Z4007 u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z4945 u112 112),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1790,Z5651,Z1790,Z1790⟩,⟨Z2878,Z6965,Z2878,Z2878⟩⟩,⟨⟨Z472,Z4338,Z472,Z472⟩,⟨(R Z1207 u20 20),Z5200,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1997 7),(R Z5740 u102 102),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z3256,Z7199,Z3256,Z3256⟩⟩,⟨⟨Z652,(R Z4614 u107 107),Z652,Z652⟩,⟨Z1386,Z5362,Z1386,Z1386⟩,⟨(R (R Z2344 u110 110) u125 125),Z5860,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3498,(R Z7450 u28 28),Z3498,Z3498⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3801,(R Z7754 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z892 84),Z4844,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1641,Z5501,Z1641,Z1641⟩,⟨(R u52 Z2671 52),Z6860,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R u71 Z332 71),(R Z4079 u102 102),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1076,Z4985,Z1076,Z1076⟩,⟨Z1825,(R Z5680 u112 112),Z1825,Z1825⟩,⟨(R u57 Z2945 57),Z7017,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z499,Z4438,Z499,Z499⟩,⟨Z1232,(R (R Z5259 u102 102) u107 107),Z1232,Z1232⟩,⟨Z2053,(R Z5794 u107 107),Z2053,Z2053⟩,⟨Z3321,(R Z7238 u28 28),Z3321,Z3321⟩⟩,⟨⟨(R Z702 u110 110),(R Z4650 u112 112),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨Z1430,(R Z5389 u107 107),Z1430,Z1430⟩,⟨Z2415,Z6723,Z2415,Z2415⟩,⟨Z3547,Z7505,Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3835,(R Z7826 u119 119),(R u71 (R u65 Z126 65) 71)⟩,⟨Z917,(R Z4871 u107 107),Z917,Z917⟩,⟨(R u1 Z1668 1),(R (R Z5601 u102 102) u112 112),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6892,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4212 u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1121,(R Z5007 u102 102),Z1121,Z1121⟩,⟨(R Z1867 u116 116),Z5699,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R u57 Z3029 57),Z7071,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z548,(R Z4488 u112 112),Z548,Z548⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5288,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5819 u112 112),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3372,Z7278,Z3372,Z3372⟩⟩,⟨⟨Z768,Z4681,Z768,Z768⟩,⟨(R u93 Z1490 93),Z5409,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨(R (R Z2479 u44 44) u64 64),Z6753,(R (R Z2479 u44 44) u64 64),(R (R Z2479 u44 44) u64 64)⟩,⟨Z3611,Z7581,Z3611,Z3611⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3666,(R Z7649 u28 28),(R u1 Z18 1)⟩,⟨(R (R Z808 u79 79) u112 112),Z4771,(R (R Z808 u79 79) u112 112),(R (R Z808 u79 79) u112 112)⟩,⟨Z1562,(R Z5458 u102 102),Z1562,Z1562⟩,⟨Z2592,(R Z6792 u119 119),Z2592,Z2592⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3886,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u84 Z999 84),Z4898,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u106 Z1752 106),(R Z5637 u112 112),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨Z2828,Z6927,Z2828,Z2828⟩⟩,⟨⟨(R u65 Z427 65),Z4294,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u71 Z1163 71),Z5042,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u46 Z1933 46),(R Z5728 u102 102),(R u46 Z1933 46),(R u46 Z1933 46)⟩,⟨(R u126 Z3203 126),Z7153,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R u108 Z591 108),(R Z4546 u102 102),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨(R Z1364 u28 28),(R Z5341 u102 102),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R u108 (R Z2293 u107 107) 108) u112 112),(R Z5844 u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112),(R (R u108 (R Z2293 u107 107) 108) u112 112)⟩,⟨Z3441,Z7418,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R Z7736 u28 28),(R u65 Z34 65)⟩,⟨(R u65 Z853 65),(R Z4827 u102 102),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1606,Z5486,Z1606,Z1606⟩,⟨Z2632,(R Z6841 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z306 7),(R Z4023 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R Z1044 u29 29),Z4954,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1797,(R Z5657 u102 102),Z1797,Z1797⟩,⟨(R u52 Z2897 52),(R Z6991 u119 119),(R u52 Z2897 52),(R u52 Z2897 52)⟩⟩,⟨⟨Z478,(R Z4344 u112 112),Z478,Z478⟩,⟨(R u84 Z1215 84),Z5214,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u71 Z2016 71),(R Z5745 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z3261 u119 119) u125 125),(R Z7205 u28 28),(R (R Z3261 u119 119) u125 125),(R (R Z3261 u119 119) u125 125)⟩⟩,⟨⟨Z663,(R Z4622 u112 112),Z663,Z663⟩,⟨Z1391,(R Z5367 u102 102),Z1391,Z1391⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5866,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,⟨Z3505,Z7463,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3818,Z7769,(R u65 Z67 65)⟩,⟨Z899,(R (R Z4850 u102 102) u107 107),Z899,Z899⟩,⟨Z1650,Z5506,Z1650,Z1650⟩,⟨(R u52 Z2678 52),(R Z6868 u119 119),(R u52 Z2678 52),(R u52 Z2678 52)⟩⟩,⟨⟨(R u7 Z336 7),(R Z4096 u112 112),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1088,Z4990,Z1088,Z1088⟩,⟨(R u52 Z1834 52),Z5686,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R u121 Z2955 121),Z7038,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z512,(R Z4443 u112 112),Z512,Z512⟩,⟨(R u57 Z1245 57),(R Z5263 u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2077 u102 102) u112 112),(R (R Z5799 u107 107) u112 112),(R (R Z2077 u102 102) u112 112),(R (R Z2077 u102 102) u112 112)⟩,⟨Z3326,(R Z7249 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z710 7),(R Z4655 u112 112),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u84 Z1434 84),Z5394,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2423,Z6733,Z2423,Z2423⟩,⟨Z3564,Z7517,Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3854,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R Z938 u20 20),Z4878,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u65 Z1692 65),(R Z5605 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2755,Z6896,Z2755,Z2755⟩⟩,⟨⟨(R u71 Z368 71),Z4241,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1126,(R Z5011 u102 102),Z1126,Z1126⟩,⟨Z1894,Z5703,Z1894,Z1894⟩,⟨(R u57 Z3033 57),Z7077,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),Z4506,(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨Z1316,(R Z5293 u112 112),Z1316,Z1316⟩,⟨(R u108 (R u106 Z2164 106) 108),Z5823,(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3385,Z7302,Z3385,Z3385⟩⟩,⟨⟨Z773,Z4698,Z773,Z773⟩,⟨(R (R u93 Z1498 93) u125 125),Z5416,(R (R u93 Z1498 93) u125 125),(R (R u93 Z1498 93) u125 125)⟩,⟨(R u57 Z2518 57),Z6761,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3616,(R Z7590 u28 28),Z3616,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3691,(R Z7692 u28 28),(R u65 Z22 65)⟩,⟨(R u1 Z817 1),Z4778,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R Z1577 u29 29),(R Z5462 u102 102),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R (R Z2607 u116 116) u122 122),Z6803,(R (R Z2607 u116 116) u122 122),(R (R Z2607 u116 116) u122 122)⟩⟩,⟨⟨Z267,(R Z3947 u112 112),Z267,Z267⟩,⟨(R u84 Z1007 84),Z4903,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R Z1761 u102 102),Z5641,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2839,(R Z6936 u28 28),Z2839,Z2839⟩⟩,⟨⟨Z436,Z4310,Z436,Z436⟩,⟨(R Z1177 u119 119),Z5046,(R Z1177 u119 119),(R Z1177 u119 119)⟩,⟨(R u7 Z1984 7),(R (R Z5732 u102 102) u112 112),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z3231,(R Z7166 u119 119),Z3231,Z3231⟩⟩,⟨⟨(R Z620 u29 29),(R Z4590 u107 107),(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1372,Z5349,Z1372,Z1372⟩,⟨(R u46 Z2300 46),(R Z5848 u112 112),(R u46 Z2300 46),(R u46 Z2300 46)⟩,⟨Z3447,(R Z7434 u28 28),Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3763,(R Z7742 u28 28),(R u1 Z38 1)⟩,⟨Z864,Z4832,Z864,Z864⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5491 u112 112),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨(R (R Z2661 u116 116) u119 119),(R (R Z6847 u28 28) u119 119),(R (R Z2661 u116 116) u119 119),(R (R Z2661 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z318 71),Z4038,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1053,Z4961,Z1053,Z1053⟩,⟨(R Z1815 u107 107),(R Z5661 u102 102),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2925 u116 116) u119 119),(R Z6995 u28 28),(R (R Z2925 u116 116) u119 119),(R (R Z2925 u116 116) u119 119)⟩⟩,⟨⟨(R u106 Z482 106),Z4359,(R u106 Z482 106),(R u106 Z482 106)⟩,⟨(R u84 Z1221 84),(R Z5240 u112 112),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2030,(R Z5750 u102 102),Z2030,Z2030⟩,⟨(R u126 Z3294 126),Z7218,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨Z679,Z4627,Z679,Z679⟩,⟨(R u84 Z1422 84),(R Z5371 u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u62 (R u46 Z2364 46) 62),Z5871,(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩,⟨Z3521,Z7471,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3824,Z7779,(R u65 Z71 65)⟩,⟨(R u84 Z904 84),(R Z4854 u102 102),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1654,(R Z5589 u107 107),Z1654,Z1654⟩,⟨(R u52 (R Z2689 u20 20) 52),Z6884,(R u52 (R Z2689 u20 20) 52),(R u52 (R Z2689 u20 20) 52)⟩⟩,⟨⟨(R u7 Z340 7),Z4110,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4997,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u108 Z1846 108),(R Z5690 u112 112),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2962 121),Z7048,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z522,Z4466,Z522,Z522⟩,⟨(R u121 Z1271 121),(R Z5267 u102 102),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2081 u112 112),(R Z5804 u107 107),(R Z2081 u112 112),(R Z2081 u112 112)⟩,⟨Z3339,(R (R Z7256 u28 28) u119 119),Z3339,Z3339⟩⟩,⟨⟨(R u7 Z719 7),(R Z4663 u112 112),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1438 84),(R Z5399 u112 112),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R (R Z2450 u79 79) u107 107) u112 112),(R Z6738 u28 28),(R (R (R Z2450 u79 79) u107 107) u112 112),(R (R (R Z2450 u79 79) u107 107) u112 112)⟩,⟨Z3570,(R Z7528 u28 28),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3861,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z943,(R Z4884 u112 112),Z943,Z943⟩,⟨(R u65 Z1700 65),(R Z5619 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2769 u119 119) u125 125),Z6902,(R (R Z2769 u119 119) u125 125),(R (R Z2769 u119 119) u125 125)⟩⟩,⟨⟨Z387,Z4263,Z387,Z387⟩,⟨(R u7 Z1132 7),(R Z5026 u107 107),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1911,Z5707,Z1911,Z1911⟩,⟨(R u121 Z3048 121),Z7090,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z574,(R Z4522 u102 102),Z574,Z574⟩,⟨Z1328,(R Z5297 u112 112),Z1328,Z1328⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5828,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨Z3412,(R Z7355 u28 28),Z3412,Z3412⟩⟩,⟨⟨Z777,Z4722,Z777,Z777⟩,⟨(R u126 (R u93 Z1535 93) 126),(R Z5434 u107 107),(R u126 (R u93 Z1535 93) 126),(R u126 (R u93 Z1535 93) 126)⟩,⟨(R u121 Z2541 121),Z6774,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3633,Z7598,Z3633,Z3633⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3647,(R Z7622 u119 119),(R u1 Z6 1)⟩,⟨Z795,(R Z4740 u102 102),Z795,Z795⟩,⟨(R u126 Z1544 126),(R Z5447 u112 112),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u121 Z2550 121),(R Z6783 u28 28),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z189,Z3875,Z189,Z189⟩,⟨(R u84 Z950 84),Z4889,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1712,Z5629,Z1712,Z1712⟩,⟨(R u126 Z2807 126),Z6909,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u1 Z402 1),(R Z4272 u102 102),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R u7 Z1143 7),Z5034,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R Z1922 u102 102),(R (R Z5721 u102 102) u107 107),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z3071,(R Z7128 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R u108 Z582 108),(R (R Z4528 u102 102) u112 112),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R Z1340 u122 122),(R Z5316 u102 102),(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2212 u44 44),Z5837,(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3425,Z7399,Z3425,Z3425⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3722,Z7709,(R u65 Z27 65)⟩,⟨(R u1 Z827 1),Z4793,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1586,(R Z5479 u107 107),Z1586,Z1586⟩,⟨Z2613,(R Z6817 u119 119),Z2613,Z2613⟩⟩,⟨⟨Z290,Z3998,Z290,Z290⟩,⟨(R (R u84 Z1018 84) u116 116),Z4940,(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1782,Z5647,Z1782,Z1782⟩,⟨Z2849,Z6943,Z2849,Z2849⟩⟩,⟨⟨(R Z462 u42 42),(R Z4327 u102 102),(R Z462 u42 42),(R Z462 u42 42)⟩,⟨Z1202,Z5054,Z1202,Z1202⟩,⟨(R u7 Z1993 7),(R (R Z5737 u102 102) u112 112),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z3237 u61 61),(R Z7192 u28 28),(R Z3237 u61 61),(R Z3237 u61 61)⟩⟩,⟨⟨(R u93 Z635 93),(R Z4600 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1379,Z5358,Z1379,Z1379⟩,⟨Z2336,Z5855,Z2336,Z2336⟩,⟨Z3472,(R Z7445 u28 28),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3793,(R Z7749 u28 28),(R u1 Z43 1)⟩,⟨(R Z885 u20 20),Z4841,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1638,Z5497,Z1638,Z1638⟩,⟨(R u52 Z2667 52),Z6856,(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 Z326 71),Z4070,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u93 Z1064 93),(R Z4982 u107 107),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u52 Z1821 52),(R Z5675 u107 107),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2930 u116 116),Z7009,(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z487,(R Z4427 u102 102),Z487,Z487⟩,⟨(R u84 Z1226 84),(R Z5251 u112 112),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2044,(R Z5791 u107 107),Z2044,Z2044⟩,⟨Z3317,(R Z7226 u119 119),Z3317,Z3317⟩⟩,⟨⟨Z692,Z4644,Z692,Z692⟩,⟨Z1427,(R Z5385 u107 107),Z1427,Z1427⟩,⟨Z2407,Z6717,Z2407,Z2407⟩,⟨Z3531,Z7489,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3830,Z7809,(R u7 (R u1 Z101 1) 7)⟩,⟨Z909,(R Z4868 u107 107),Z909,Z909⟩,⟨Z1659,Z5597,Z1659,Z1659⟩,⟨Z2731,Z6889,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z361 71),(R Z4209 u102 102),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1112,(R Z5004 u102 102),Z1112,Z1112⟩,⟨Z1857,Z5696,Z1857,Z1857⟩,⟨(R u57 Z3020 57),Z7068,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z4482,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5285 u112 112),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u57 Z2099 57),(R Z5816 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3355,Z7273,Z3355,Z3355⟩⟩,⟨⟨Z728,(R Z4672 u112 112),Z728,Z728⟩,⟨(R u93 Z1484 93),Z5405,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R u46 Z2458 46),Z6750,(R u46 Z2458 46),(R u46 Z2458 46)⟩,⟨Z3579,Z7549,Z3579,Z3579⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3661,Z7636,(R u1 Z14 1)⟩,⟨(R Z805 u79 79),Z4746,(R Z805 u79 79),(R Z805 u79 79)⟩,⟨Z1558,Z5453,Z1558,Z1558⟩,⟨(R u52 Z2564 52),Z6787,(R u52 Z2564 52),(R u52 Z2564 52)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3883,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z969,Z4895,Z969,Z969⟩,⟨(R u106 Z1740 106),(R Z5634 u112 112),(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R Z2821 u102 102),Z6924,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4287 u112 112),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1149 7),(R Z5039 u112 112),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1928,(R (R Z5725 u102 102) u112 112),Z1928,Z1928⟩,⟨(R u108 Z3116 108),(R Z7134 u28 28),(R u108 Z3116 108),(R u108 Z3116 108)⟩⟩,⟨⟨(R u108 Z588 108),(R Z4535 u102 102),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1358,Z5324,Z1358,Z1358⟩,⟨(R u108 (R u106 Z2283 106) 108),(R Z5841 u112 112),(R u108 (R u106 Z2283 106) 108),(R u108 (R u106 Z2283 106) 108)⟩,⟨Z3433,(R Z7413 u28 28),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3750,Z7724,(R u65 Z31 65)⟩,⟨(R u65 Z847 65),Z4807,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u93 Z1594 93),Z5483,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2625,Z6836,Z2625,Z2625⟩⟩,⟨⟨(R Z297 u102 102),(R Z4014 u107 107),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R u84 Z1022 84) u116 116),Z4946,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1791,(R (R Z5654 u102 102) u107 107),Z1791,Z1791⟩,⟨(R u52 Z2884 52),Z6975,(R u52 Z2884 52),(R u52 Z2884 52)⟩⟩,⟨⟨(R u106 Z473 106),Z4339,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1209 84),(R Z5201 u112 112),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u71 Z2007 71),(R Z5741 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R Z3258 u119 119) u125 125),(R Z7201 u119 119),(R (R Z3258 u119 119) u125 125),(R (R Z3258 u119 119) u125 125)⟩⟩,⟨⟨Z653,(R Z4618 u107 107),Z653,Z653⟩,⟨Z1388,(R (R Z5364 u102 102) u107 107),Z1388,Z1388⟩,⟨(R (R Z2345 u110 110) u125 125),Z5861,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3500,(R (R Z7452 u28 28) u119 119),Z3500,Z3500⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3803,(R Z7760 u28 28),(R u65 Z64 65)⟩,⟨(R u84 Z894 84),Z4846,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1642,Z5502,Z1642,Z1642⟩,⟨(R u52 Z2672 52),Z6863,(R u52 Z2672 52),(R u52 Z2672 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),(R Z4086 u107 107),(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1077,Z4986,Z1077,Z1077⟩,⟨(R u52 Z1828 52),Z5682,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u57 Z2946 57),Z7019,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z500,Z4439,Z500,Z500⟩,⟨Z1235,(R Z5260 u102 102),Z1235,Z1235⟩,⟨Z2055,(R (R Z5796 u107 107) u112 112),Z2055,Z2055⟩,⟨Z3322,Z7242,Z3322,Z3322⟩⟩,⟨⟨(R Z703 u110 110),(R Z4651 u112 112),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u84 Z1431 84),(R Z5390 u112 112),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2417,Z6725,Z2417,Z2417⟩,⟨Z3550,Z7507,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3837,(R Z7831 u119 119),(R u71 (R u65 Z127 65) 71)⟩,⟨Z928,(R Z4873 u107 107),Z928,Z928⟩,⟨(R u1 Z1672 1),(R Z5602 u102 102),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6893,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4224,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1123,(R Z5008 u102 102),Z1123,Z1123⟩,⟨Z1871,Z5700,Z1871,Z1871⟩,⟨(R u57 Z3030 57),(R Z7072 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z551,Z4490,Z551,Z551⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5289,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5820 u112 112),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3373,Z7280,Z3373,Z3373⟩⟩,⟨⟨Z769,Z4682,Z769,Z769⟩,⟨(R (R u93 Z1495 93) u125 125),Z5410,(R (R u93 Z1495 93) u125 125),(R (R u93 Z1495 93) u125 125)⟩,⟨Z2507,(R Z6754 u28 28),Z2507,Z2507⟩,⟨Z3613,Z7582,Z3613,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,Z7668,(R u65 Z19 65)⟩,⟨(R (R Z809 u79 79) u112 112),(R Z4773 u102 102),(R (R Z809 u79 79) u112 112),(R (R Z809 u79 79) u112 112)⟩,⟨Z1563,(R Z5459 u102 102),Z1563,Z1563⟩,⟨Z2593,Z6794,Z2593,Z2593⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3927,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u84 Z1001 84),Z4899,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u106 Z1753 106),Z5638,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨Z2830,Z6932,Z2830,Z2830⟩⟩,⟨⟨(R u65 Z428 65),Z4298,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u71 Z1167 71),Z5043,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1937,(R Z5729 u102 102),Z1937,Z1937⟩,⟨(R u126 Z3208 126),Z7155,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u108 Z592 108),(R Z4547 u102 102),(R u108 Z592 108),(R u108 Z592 108)⟩,⟨(R Z1365 u28 28),(R Z5345 u112 112),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2295,(R Z5845 u112 112),Z2295,Z2295⟩,⟨Z3443,Z7420,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z35,Z3758,(R Z7738 u28 28),Z35⟩,⟨(R u65 Z854 65),(R Z4829 u107 107),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1614,(R Z5488 u112 112),Z1614,Z1614⟩,⟨Z2655,(R Z6842 u28 28),Z2655,Z2655⟩⟩,⟨⟨(R u7 Z315 7),Z4026,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1046,(R Z4955 u102 102),Z1046,Z1046⟩,⟨Z1803,(R Z5658 u102 102),Z1803,Z1803⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6992 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u106 Z479 106),Z4347,(R u106 Z479 106),(R u106 Z479 106)⟩,⟨Z1217,(R Z5215 u112 112),Z1217,Z1217⟩,⟨(R u71 Z2018 71),(R Z5746 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R Z3263 u119 119) u125 125),Z7210,(R (R Z3263 u119 119) u125 125),(R (R Z3263 u119 119) u125 125)⟩⟩,⟨⟨(R u46 Z665 46),(R Z4623 u112 112),(R u46 Z665 46),(R u46 Z665 46)⟩,⟨Z1392,(R Z5368 u102 102),Z1392,Z1392⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5867,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩,⟨Z3506,Z7465,Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3821,Z7771,(R u65 Z68 65)⟩,⟨(R u84 Z901 84),(R Z4851 u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1651,Z5507,Z1651,Z1651⟩,⟨(R u52 Z2680 52),Z6869,(R u52 Z2680 52),(R u52 Z2680 52)⟩⟩,⟨⟨(R u7 Z337 7),Z4098,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4991 u102 102),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u52 Z1837 52),(R Z5687 u112 112),(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R u121 Z2956 121),Z7040,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z514,Z4447,Z514,Z514⟩,⟨(R u121 Z1265 121),(R Z5264 u102 102),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2078 u102 102) u112 112),(R (R Z5800 u107 107) u112 112),(R (R Z2078 u102 102) u112 112),(R (R Z2078 u102 102) u112 112)⟩,⟨Z3333,(R Z7250 u28 28),Z3333,Z3333⟩⟩,⟨⟨(R u7 Z713 7),(R Z4659 u112 112),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u84 Z1435 84),Z5396,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2425,Z6734,Z2425,Z2425⟩,⟨Z3566,Z7519,Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z163,Z3858,Z163,Z163⟩,⟨(R Z940 u20 20),Z4881,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u65 Z1694 65),(R Z5606 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2764,Z6898,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z369 71),Z4246,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1127,(R Z5021 u107 107),Z1127,Z1127⟩,⟨Z1897,Z5704,Z1897,Z1897⟩,⟨(R u57 Z3034 57),Z7079,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R Z571 u28 28) u44 44),Z4510,(R (R Z571 u28 28) u44 44),(R (R Z571 u28 28) u44 44)⟩,⟨Z1317,(R Z5294 u112 112),Z1317,Z1317⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5825,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3386,(R Z7310 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z774,Z4702,Z774,Z774⟩,⟨(R (R u93 Z1499 93) u125 125),Z5417,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R u57 Z2524 57),Z6764,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3617,(R Z7592 u28 28),Z3617,Z3617⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3696,(R Z7694 u28 28),(R u65 Z23 65)⟩,⟨(R u1 Z819 1),Z4781,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R Z1579 u29 29),(R Z5463 u102 102),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R (R Z2608 u116 116) u122 122),(R Z6808 u28 28),(R (R Z2608 u116 116) u122 122),(R (R Z2608 u116 116) u122 122)⟩⟩,⟨⟨Z268,Z3967,Z268,Z268⟩,⟨(R u84 Z1008 84),Z4924,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1765,Z5642,Z1765,Z1765⟩,⟨Z2842,Z6938,Z2842,Z2842⟩⟩,⟨⟨Z440,Z4318,Z440,Z440⟩,⟨Z1182,Z5048,Z1182,Z1182⟩,⟨(R u7 Z1986 7),(R (R Z5733 u102 102) u112 112),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7176,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z621,(R (R Z4594 u107 107) u112 112),Z621,Z621⟩,⟨Z1373,(R Z5352 u102 102),Z1373,Z1373⟩,⟨Z2310,(R Z5850 u112 112),Z2310,Z2310⟩,⟨Z3465,Z7437,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R Z7743 u28 28),(R u1 Z39 1)⟩,⟨Z873,Z4833,Z873,Z873⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R Z5492 u112 112),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2662 u116 116) u119 119),Z6849,(R (R Z2662 u116 116) u119 119),(R (R Z2662 u116 116) u119 119)⟩⟩,⟨⟨(R u71 Z319 71),Z4042,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u93 Z1054 93),Z4963,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R Z1816 u107 107),(R Z5662 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2926 u116 116) u119 119),(R Z6996 u28 28),(R (R Z2926 u116 116) u119 119),(R (R Z2926 u116 116) u119 119)⟩⟩,⟨⟨Z483,Z4362,Z483,Z483⟩,⟨Z1222,Z5241,Z1222,Z1222⟩,⟨Z2035,(R Z5751 u102 102),Z2035,Z2035⟩,⟨(R u126 Z3301 126),Z7219,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z680,Z4630,Z680,Z680⟩,⟨Z1423,(R Z5372 u102 102),Z1423,Z1423⟩,⟨(R u62 (R u46 Z2368 46) 62),Z5872,(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩,⟨Z3522,(R Z7473 u119 119),Z3522,Z3522⟩⟩⟩,⟨⟨⟨Z88,Z3825,(R Z7781 u119 119),Z88⟩,⟨(R u84 Z905 84),(R Z4855 u102 102),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1655,Z5590,Z1655,Z1655⟩,⟨(R u52 (R Z2690 u20 20) 52),Z6885,(R u52 (R Z2690 u20 20) 52),(R u52 (R Z2690 u20 20) 52)⟩⟩,⟨⟨(R u7 Z341 7),Z4114,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1103,Z4999,Z1103,Z1103⟩,⟨(R u108 Z1849 108),(R Z5691 u112 112),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2963 121),Z7050,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z540 u79 79),(R Z4470 u102 102),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5277 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R (R Z2082 u102 102) u112 112),(R Z5806 u107 107),(R (R Z2082 u102 102) u112 112),(R (R Z2082 u102 102) u112 112)⟩,⟨Z3341,Z7262,Z3341,Z3341⟩⟩,⟨⟨(R u7 Z720 7),(R Z4666 u112 112),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1440 84),(R Z5400 u112 112),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R (R Z2451 u79 79) u112 112),Z6741,(R (R Z2451 u79 79) u112 112),(R (R Z2451 u79 79) u112 112)⟩,⟨Z3572,(R (R Z7530 u28 28) u119 119),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3863,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u84 Z944 84),(R Z4885 u112 112),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u65 Z1701 65),(R Z5623 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2770 u125 125),Z6903,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z389 1),Z4266,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u7 Z1135 7),(R Z5028 u107 107),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1914,(R (R Z5717 u102 102) u107 107),Z1914,Z1914⟩,⟨(R u121 Z3055 121),Z7102,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R u108 Z576 108),(R Z4523 u102 102),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R Z1336 u122 122),Z5301,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2202,Z5829,Z2202,Z2202⟩,⟨Z3413,(R Z7357 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z778,Z4723,Z778,Z778⟩,⟨(R u126 (R u93 Z1536 93) 126),Z5437,(R u126 (R u93 Z1536 93) 126),(R u126 (R u93 Z1536 93) 126)⟩,⟨(R u121 Z2542 121),Z6779,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3635,Z7602,Z3635,Z3635⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3649,Z7624,(R u1 Z7 1)⟩,⟨Z796,(R Z4742 u107 107),Z796,Z796⟩,⟨(R u126 Z1545 126),Z5448,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u121 Z2551 121),Z6784,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z194,Z3880,Z194,Z194⟩,⟨(R u84 Z952 84),Z4891,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1724,Z5630,Z1724,Z1724⟩,⟨(R u126 Z2809 126),Z6911,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4278 u107 107),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R u7 Z1145 7),(R Z5036 u112 112),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1923,(R (R Z5722 u102 102) u107 107),Z1923,Z1923⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R Z7129 u28 28),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z583,(R Z4529 u102 102),Z583,Z583⟩,⟨Z1341,(R Z5320 u112 112),Z1341,Z1341⟩,⟨(R Z2213 u44 44),(R Z5838 u112 112),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3427,Z7400,Z3427,Z3427⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3735,Z7713,(R u65 Z28 65)⟩,⟨(R u65 Z840 65),Z4794,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1588,(R Z5480 u107 107),Z1588,Z1588⟩,⟨(R u52 Z2619 52),Z6818,(R u52 Z2619 52),(R u52 Z2619 52)⟩⟩,⟨⟨Z294,Z4002,Z294,Z294⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z4941 u102 102),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1787,Z5648,Z1787,Z1787⟩,⟨Z2850,Z6952,Z2850,Z2850⟩⟩,⟨⟨(R Z465 u42 42),(R Z4334 u107 107),(R Z465 u42 42),(R Z465 u42 42)⟩,⟨(R Z1203 u20 20),Z5056,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u7 Z1995 7),(R Z5738 u102 102),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z3243,Z7195,Z3243,Z3243⟩⟩,⟨⟨(R u93 Z644 93),(R Z4602 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1381,Z5360,Z1381,Z1381⟩,⟨Z2339,Z5856,Z2339,Z2339⟩,⟨Z3489,(R Z7446 u28 28),Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3799,(R Z7751 u28 28),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R Z4842 u112 112),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1639,Z5498,Z1639,Z1639⟩,⟨(R u52 Z2668 52),Z6857,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨(R u71 Z328 71),Z4074,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u93 Z1067 93),Z4983,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨Z1822,(R Z5677 u107 107),Z1822,Z1822⟩,⟨(R u57 Z2939 57),Z7013,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z493,(R Z4428 u102 102),Z493,Z493⟩,⟨(R u84 Z1227 84),Z5256,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2047,(R Z5792 u107 107),Z2047,Z2047⟩,⟨Z3318,Z7227,Z3318,Z3318⟩⟩,⟨⟨(R Z700 u110 110),Z4646,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u84 Z1428 84),(R Z5387 u107 107),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨Z2411,Z6719,Z2411,Z2411⟩,⟨Z3545,Z7503,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3832,(R Z7822 u119 119),(R u71 (R u65 Z115 65) 71)⟩,⟨Z910,(R (R Z4869 u107 107) u112 112),Z910,Z910⟩,⟨(R u1 Z1663 1),(R (R Z5599 u102 102) u107 107),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2735,Z6890,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z362 71),(R Z4210 u102 102),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1114,(R (R Z5005 u102 102) u112 112),Z1114,Z1114⟩,⟨(R u108 Z1859 108),Z5697,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u57 Z3021 57),Z7069,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z546,(R Z4486 u112 112),Z546,Z546⟩,⟨Z1288,Z5286,Z1288,Z1288⟩,⟨(R u57 Z2100 57),(R Z5817 u112 112),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3357,Z7275,Z3357,Z3357⟩⟩,⟨⟨Z758,Z4674,Z758,Z758⟩,⟨(R u93 Z1485 93),Z5406,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2463,Z6751,Z2463,Z2463⟩,⟨Z3606,Z7554,Z3606,Z3606⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3663,Z7638,(R u1 Z15 1)⟩,⟨(R (R Z806 u79 79) u112 112),Z4748,(R (R Z806 u79 79) u112 112),(R (R Z806 u79 79) u112 112)⟩,⟨Z1559,(R Z5456 u102 102),Z1559,Z1559⟩,⟨(R u52 Z2576 52),Z6788,(R u52 Z2576 52),(R u52 Z2576 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3884,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z997 84),Z4896,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1741,(R Z5635 u112 112),Z1741,Z1741⟩,⟨Z2826,Z6925,Z2826,Z2826⟩⟩,⟨⟨(R u65 Z422 65),(R Z4288 u112 112),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u71 Z1158 71),(R Z5040 u112 112),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u46 Z1929 46),(R Z5726 u102 102),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R Z3119 u116 116) u122 122),(R (R Z7136 u28 28) u119 119),(R (R Z3119 u116 116) u122 122),(R (R Z3119 u116 116) u122 122)⟩⟩,⟨⟨Z589,(R Z4539 u102 102),Z589,Z589⟩,⟨(R Z1362 u28 28),Z5325,(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u108 (R u106 Z2284 106) 108),(R Z5842 u112 112),(R u108 (R u106 Z2284 106) 108),(R u108 (R u106 Z2284 106) 108)⟩,⟨Z3434,Z7416,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3754,(R Z7733 u28 28),(R u65 Z32 65)⟩,⟨(R u65 Z849 65),Z4808,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1597,Z5484,Z1597,Z1597⟩,⟨Z2626,(R Z6839 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R Z298 u102 102),Z4018,(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1023,Z4947,Z1023,Z1023⟩,⟨Z1792,(R Z5655 u102 102),Z1792,Z1792⟩,⟨(R u52 Z2885 52),Z6976,(R u52 Z2885 52),(R u52 Z2885 52)⟩⟩,⟨⟨(R u106 Z476 106),(R Z4342 u112 112),(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1212,Z5206,Z1212,Z1212⟩,⟨(R u71 Z2010 71),(R Z5742 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R Z3259 u119 119) u125 125),Z7203,(R (R Z3259 u119 119) u125 125),(R (R Z3259 u119 119) u125 125)⟩⟩,⟨⟨Z654,(R Z4619 u107 107),Z654,Z654⟩,⟨Z1389,(R Z5365 u102 102),Z1389,Z1389⟩,⟨(R (R Z2346 u110 110) u125 125),Z5862,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3501,Z7458,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3805,(R (R Z7762 u28 28) u119 119),(R u65 Z65 65)⟩,⟨Z895,Z4847,Z895,Z895⟩,⟨Z1643,Z5503,Z1643,Z1643⟩,⟨(R u52 Z2674 52),Z6864,(R u52 Z2674 52),(R u52 Z2674 52)⟩⟩,⟨⟨Z334,(R Z4094 u112 112),Z334,Z334⟩,⟨Z1079,Z4988,Z1079,Z1079⟩,⟨(R u52 Z1830 52),Z5684,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u57 Z2947 57),Z7024,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z503,Z4440,Z503,Z503⟩,⟨(R u57 Z1239 57),(R (R Z5261 u102 102) u112 112),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2062,(R (R Z5797 u107 107) u112 112),Z2062,Z2062⟩,⟨Z3323,Z7245,Z3323,Z3323⟩⟩,⟨⟨(R Z704 u110 110),(R Z4652 u112 112),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨Z1432,Z5391,Z1432,Z1432⟩,⟨Z2418,Z6726,Z2418,Z2418⟩,⟨Z3551,Z7514,Z3551,Z3551⟩⟩⟩,⟨⟨⟨Z141,Z3840,(R Z7841 u119 119),Z141⟩,⟨Z932,(R Z4875 u107 107),Z932,Z932⟩,⟨(R u1 Z1675 1),(R Z5603 u102 102),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6894,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4227 u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1124,(R Z5009 u102 102),Z1124,Z1124⟩,⟨Z1879,Z5701,Z1879,Z1879⟩,⟨(R u57 Z3031 57),Z7074,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z557,Z4494,Z557,Z557⟩,⟨(R (R Z1312 u28 28) u58 58),Z5290,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u121 Z2126 121),(R Z5821 u112 112),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3382,Z7299,Z3382,Z3382⟩⟩,⟨⟨Z770,Z4686,Z770,Z770⟩,⟨(R (R u93 Z1496 93) u125 125),Z5411,(R (R u93 Z1496 93) u125 125),(R (R u93 Z1496 93) u125 125)⟩,⟨(R u57 Z2509 57),Z6757,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3614,(R Z7587 u119 119),Z3614,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,Z7679,(R u65 Z20 65)⟩,⟨Z811,Z4776,Z811,Z811⟩,⟨Z1571,(R Z5460 u102 102),Z1571,Z1571⟩,⟨Z2596,Z6795,Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R Z3931 u102 102),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z1002 84),Z4901,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1754,Z5639,Z1754,Z1754⟩,⟨Z2834,Z6934,Z2834,Z2834⟩⟩,⟨⟨(R u65 Z430 65),Z4302,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u71 Z1169 71),Z5044,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1977,(R Z5730 u102 102),Z1977,Z1977⟩,⟨(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),Z7158,(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126),(R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨Z593,(R Z4550 u102 102),Z593,Z593⟩,⟨(R Z1366 u28 28),Z5346,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u46 Z2296 46),(R Z5846 u112 112),(R u46 Z2296 46),(R u46 Z2296 46)⟩,⟨Z3445,Z7423,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3759,(R (R Z7740 u28 28) u119 119),(R u1 Z36 1)⟩,⟨(R u65 Z856 65),Z4830,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5489 u112 112),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩⟩,⟨⟨(R u7 Z316 7),Z4028,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R Z1049 u29 29),(R Z4959 u112 112),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R Z1813 u107 107),(R Z5659 u102 102),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2920,(R Z6993 u28 28),Z2920,Z2920⟩⟩,⟨⟨Z480,Z4350,Z480,Z480⟩,⟨(R u84 Z1219 84),(R Z5236 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u71 Z2021 71),(R Z5747 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u126 Z3291 126),Z7216,(R u126 Z3291 126),(R u126 Z3291 126)⟩⟩,⟨⟨(R u46 Z667 46),(R Z4624 u112 112),(R u46 Z667 46),(R u46 Z667 46)⟩,⟨Z1393,(R Z5369 u102 102),Z1393,Z1393⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5868,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩,⟨Z3517,Z7468,Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3822,Z7773,(R u65 Z69 65)⟩,⟨(R u84 Z902 84),(R (R Z4852 u102 102) u112 112),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1652,Z5508,Z1652,Z1652⟩,⟨(R u52 Z2683 52),Z6875,(R u52 Z2683 52),(R u52 Z2683 52)⟩⟩,⟨⟨(R u7 Z338 7),Z4099,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1100 u30 30) u54 54),Z4994,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1840 u44 44),(R Z5688 u112 112),(R Z1840 u44 44),(R Z1840 u44 44)⟩,⟨(R u121 Z2957 121),Z7042,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z515,Z4450,Z515,Z515⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5265 u102 102),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2079 u102 102),(R (R Z5801 u107 107) u112 112),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨Z3335,(R Z7252 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z714 7),(R Z4660 u112 112),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1436,(R Z5397 u112 112),Z1436,Z1436⟩,⟨Z2441,Z6736,Z2441,Z2441⟩,⟨Z3568,(R Z7522 u28 28),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3859,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R Z941 u20 20),Z4882,(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u65 Z1695 65),(R Z5607 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2766 u119 119) u125 125),(R Z6900 u119 119),(R (R Z2766 u119 119) u125 125),(R (R Z2766 u119 119) u125 125)⟩⟩,⟨⟨(R u71 Z370 71),Z4254,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1128,(R (R Z5022 u107 107) u112 112),Z1128,Z1128⟩,⟨Z1908,Z5705,Z1908,Z1908⟩,⟨(R u121 Z3045 121),Z7083,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R (R Z4518 u102 102) u107 107),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨Z1322,(R Z5295 u112 112),Z1322,Z1322⟩,⟨(R u106 Z2171 106),Z5826,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3388,Z7337,Z3388,Z3388⟩⟩,⟨⟨Z775,Z4706,Z775,Z775⟩,⟨(R u126 (R u93 Z1530 93) 126),Z5431,(R u126 (R u93 Z1530 93) 126),(R u126 (R u93 Z1530 93) 126)⟩,⟨(R u121 Z2535 121),(R Z6769 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3619,(R Z7594 u28 28),Z3619,Z3619⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3716,(R (R Z7696 u28 28) u119 119),(R u65 Z24 65)⟩,⟨(R u1 Z821 1),Z4787,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u93 Z1580 93),(R Z5473 u107 107),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R (R Z2610 u116 116) u122 122),Z6811,(R (R Z2610 u116 116) u122 122),(R (R Z2610 u116 116) u122 122)⟩⟩,⟨⟨Z269,Z3974,Z269,Z269⟩,⟨(R u84 Z1010 84),Z4925,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1767,Z5644,Z1767,Z1767⟩,⟨Z2843,Z6939,Z2843,Z2843⟩⟩,⟨⟨Z443,Z4319,Z443,Z443⟩,⟨Z1184,Z5049,Z1184,Z1184⟩,⟨(R u7 Z1987 7),(R (R Z5734 u102 102) u112 112),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7188,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R Z625 u29 29),(R (R Z4595 u107 107) u112 112),(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1374,(R Z5354 u107 107),Z1374,Z1374⟩,⟨(R Z2321 u61 61),(R Z5851 u112 112),(R Z2321 u61 61),(R Z2321 u61 61)⟩,⟨Z3469,Z7439,Z3469,Z3469⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3778,(R Z7745 u28 28),(R u1 Z40 1)⟩,⟨Z881,Z4835,Z881,Z881⟩,⟨Z1633,(R Z5493 u112 112),Z1633,Z1633⟩,⟨(R Z2663 u116 116),Z6851,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 Z321 71),Z4046,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1056,Z4964,Z1056,Z1056⟩,⟨(R Z1817 u107 107),(R Z5672 u107 107),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2927 u116 116) u119 119),(R Z6998 u28 28),(R (R Z2927 u116 116) u119 119),(R (R Z2927 u116 116) u119 119)⟩⟩,⟨⟨(R u106 Z484 106),Z4366,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1223,Z5244,Z1223,Z1223⟩,⟨Z2038,(R Z5752 u102 102),Z2038,Z2038⟩,⟨(R u126 Z3303 126),Z7220,(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z683,Z4634,Z683,Z683⟩,⟨Z1424,(R Z5382 u107 107),Z1424,Z1424⟩,⟨Z2401,Z6713,Z2401,Z2401⟩,⟨Z3527,Z7474,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3826,Z7788,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z906 84),(R Z4856 u102 102),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1656,(R Z5591 u112 112),Z1656,Z1656⟩,⟨(R u52 (R Z2691 u20 20) 52),Z6886,(R u52 (R Z2691 u20 20) 52),(R u52 (R Z2691 u20 20) 52)⟩⟩,⟨⟨(R u7 Z342 7),Z4195,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1105,Z5000,Z1105,Z1105⟩,⟨Z1851,(R Z5692 u112 112),Z1851,Z1851⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z7052 u119 119),(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R (R Z541 u79 79) u107 107),(R Z4471 u102 102),(R (R Z541 u79 79) u107 107),(R (R Z541 u79 79) u107 107)⟩,⟨(R u121 Z1276 121),(R (R Z5278 u107 107) u112 112),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2083,(R Z5810 u107 107),Z2083,Z2083⟩,⟨Z3351,Z7266,Z3351,Z3351⟩⟩,⟨⟨(R u7 Z722 7),(R Z4667 u112 112),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1443,(R Z5401 u112 112),Z1443,Z1443⟩,⟨(R (R (R Z2452 u79 79) u107 107) u112 112),Z6743,(R (R (R Z2452 u79 79) u107 107) u112 112),(R (R (R Z2452 u79 79) u107 107) u112 112)⟩,⟨Z3574,Z7539,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3864,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z945 84),(R Z4886 u112 112),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u65 Z1703 65),(R Z5625 u112 112),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R Z2771 u119 119) u125 125),Z6905,(R (R Z2771 u119 119) u125 125),(R (R Z2771 u119 119) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),Z4268,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u7 Z1137 7),(R Z5029 u112 112),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1919 u102 102),(R (R (R Z5718 u102 102) u107 107) u112 112),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u121 Z3057 121),Z7104,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z578,(R Z4524 u102 102),Z578,Z578⟩,⟨(R Z1337 u122 122),Z5305,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨Z2204,Z5831,Z2204,Z2204⟩,⟨Z3417,(R Z7359 u28 28),Z3417,Z3417⟩⟩,⟨⟨Z779,Z4730,Z779,Z779⟩,⟨(R u126 Z1539 126),Z5441,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u121 Z2544 121),Z6780,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3642,Z7612,Z3642,Z3642⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35684 ok35684)
