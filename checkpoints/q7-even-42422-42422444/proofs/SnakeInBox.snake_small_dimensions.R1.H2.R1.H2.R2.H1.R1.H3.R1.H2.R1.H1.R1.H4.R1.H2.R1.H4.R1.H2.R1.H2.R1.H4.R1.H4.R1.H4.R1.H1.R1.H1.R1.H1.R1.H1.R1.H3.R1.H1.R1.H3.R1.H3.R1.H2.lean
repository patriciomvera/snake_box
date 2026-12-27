import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1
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
private def s29651 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3490139) (lf 7969885242734605287460) (lf 155653)) (node (lf 3422904355) (lf 1026943867054456843) (lf 3422904355) (lf 3422904355)) (node (lf 13624729795) (lf 1144008871808434220) (lf 13624729795) (lf 13624729795)) (node (lf 13134568224772871192612) (lf 8191327221019652587528) (lf 13134568224772871192612) (lf 13134568224772871192612))) (node (node (lf 614411) (lf 12214919222) (lf 999910180299456586) (lf 614411)) (node (lf 12550758563) (lf 109963645616186) (lf 12550758563) (lf 12550758563)) (node (lf 14698537163) (lf 1116994970222952506) (lf 14698537163) (lf 14698537163)) (node (lf 1007715) (lf 7453340366678639755276) (lf 1007715) (lf 1007715))) (node (node (lf 3422724115) (lf 9060401192) (lf 3422724115) (lf 3422724115)) (node (lf 483379) (lf 774704902915325980) (lf 483379) (lf 483379)) (node (lf 14564237461) (lf 139646433149004) (lf 14564237461) (lf 14564237461)) (node (lf 3187075) (lf 6272586621870053474326) (lf 3187075) (lf 3187075))) (node (node (lf 103914386186389) (lf 1026922976333217803) (lf 103914386186389) (lf 103914386186389)) (node (lf 1564735) (lf 1144016568389681192) (lf 1564735) (lf 1564735)) (node (lf 69825498701903) (lf 8191020976244990836744) (lf 69825498701903) (lf 69825498701903)) (node (lf 3309867) (lf 7453340374375221149722) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1335435) (lf 3506533) (lf 999900283486847014) (lf 1335435)) (node (lf 6778331173) (lf 94568469331996) (lf 6778331173) (lf 6778331173)) (node (lf 1026930679425286276) (lf 9371972904725949218860) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 135805726941351) (lf 82472767504396) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 702640716170477700) (lf 1138774) (lf 111063828348996) (lf 702640716170477700)) (node (lf 97318390292621) (lf 136352327729216) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465227) (lf 9371954898024021098554) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 6051225691885624573972) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832446984211) (lf 900814488306286603) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 8265006121918684200988) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287348809) (lf 1144034160575987798) (lf 53332287348809) (lf 53332287348809)) (node (lf 3178765) (lf 7305658333195195957270) (lf 3178765) (lf 3178765))) (node (node (lf 4228128799) (lf 1026926274868150283) (lf 4228128799) (lf 4228128799)) (node (lf 106115691405495) (lf 123151745466408) (lf 106115691405495) (lf 106115691405495)) (node (lf 9371954918371161129118) (lf 7969687068957837836296) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 3522869) (lf 96767761055776) (lf 3522869) (lf 3522869)))) (node (node (node (lf 11074084997) (lf 3473785) (lf 7969786166841337839658) (lf 11074084997)) (node (lf 56628540153895) (lf 12885426216) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535120453701) (lf 1008906378532192310) (lf 44535120453701) (lf 44535120453701)) (node (lf 15168258218) (lf 828750301761896460) (lf 15168258218) (lf 15168258218))) (node (node (lf 1695883) (lf 17046683659) (lf 8191327257303536304202) (lf 1695883)) (node (lf 3154468903) (lf 14630469718) (lf 3154468903) (lf 3154468903)) (node (lf 16040714443) (lf 981890277923536960) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7674566191972782178324) (lf 25233924214) (lf 25233924214))) (node (node (lf 85232590831888008332066826) (lf 837769595577647158) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 136902151184567) (lf 1116978477548617756) (lf 136902151184567) (lf 136902151184567)) (node (lf 104576584825608357357895706) (lf 9371981942711529554020) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3211543) (lf 108861718052886) (lf 3211543) (lf 3211543))) (node (node (lf 14966579351) (lf 123151745384459) (lf 14966579351) (lf 14966579351)) (node (lf 9371810785588751548574) (lf 8264961094718503436332) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 123710025212121) (lf 7231871349203642138632) (lf 123710025212121) (lf 123710025212121)) (node (lf 3408193) (lf 6494001601647080685604) (lf 3408193) (lf 3408193)))) (node (node (node (lf 1630343) (lf 3506559) (lf 882809992917844030) (lf 1630343)) (node (lf 1333091880732508196) (lf 123156845821996) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 119310502125705) (lf 8265006138411358617658) (lf 119310502125705) (lf 119310502125705)) (node (lf 16040911055) (lf 828755799320117260) (lf 16040911055) (lf 16040911055))) (node (node (lf 3288604689) (lf 981870486713761803) (lf 3288604689) (lf 3288604689)) (node (lf 1450033) (lf 139653278580836) (lf 1450033) (lf 1450033)) (node (lf 15101206673) (lf 9372062987713613070400) (lf 15101206673) (lf 15101206673)) (node (lf 1802428) (lf 972878684514615316) (lf 1802428) (lf 1802428))) (node (node (lf 1286173) (lf 1116992772206690358) (lf 1286173) (lf 1286173)) (node (lf 103916399583387) (lf 981879282806915112) (lf 103916399583387) (lf 103916399583387)) (node (lf 6241869901) (lf 118759604838488) (lf 6241869901) (lf 6241869901)) (node (lf 3211553) (lf 90170288537626) (lf 3211553) (lf 3211553))) (node (node (lf 123705863938193) (lf 136347495612427) (lf 123705863938193) (lf 123705863938193)) (node (lf 106115557171377) (lf 8265006130714777223212) (lf 106115557171377) (lf 106115557171377)) (node (lf 6913040483) (lf 999900281473581064) (lf 6913040483) (lf 6913040483)) (node (lf 3195211) (lf 96768029491236) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286739) (lf 3277151) (lf 8191327236412815376420) (lf 286739)) (node (lf 15235063971) (lf 1144037459715145824) (lf 15235063971) (lf 15235063971)) (node (lf 15235375299) (lf 1116987273641639980) (lf 15235375299) (lf 15235375299)) (node (lf 15369781412) (lf 130851011411976) (lf 15369781412) (lf 15369781412))) (node (node (lf 1663115) (lf 12483354682) (lf 999917876880851032) (lf 1663115)) (node (lf 26941055131661) (lf 123157785346106) (lf 26941055131661) (lf 26941055131661)) (node (lf 44535388921869) (lf 1026922976333447226) (lf 44535388921869) (lf 44535388921869)) (node (lf 13651140118577370775602) (lf 111060070252556) (lf 13651140118577370775602) (lf 13651140118577370775602))) (node (node (lf 10403094675) (lf 123154362794024) (lf 10403094675) (lf 10403094675)) (node (lf 12550856883) (lf 8486276978811053899804) (lf 12550856883) (lf 12550856883)) (node (lf 118761350267028) (lf 1144034160575987788) (lf 118761350267028) (lf 118761350267028)) (node (lf 3293443) (lf 7969687076654419230742) (lf 3293443) (lf 3293443))) (node (node (lf 121506840682645) (lf 1116994971498381370) (lf 121506840682645) (lf 121506840682645)) (node (lf 69823350956091) (lf 1008911876090232872) (lf 69823350956091) (lf 69823350956091)) (node (lf 105784551419033653416149022) (lf 6124994647185017716744) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3440941) (lf 107762474844186) (lf 3440941) (lf 3440941)))) (node (node (node (lf 1597603) (lf 3260783) (lf 7674728331454972461094) (lf 1597603)) (node (lf 88255274378863047984037892) (lf 109961632350236) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 56630151028807) (lf 837769591349788726) (lf 56630151028807) (lf 56630151028807)) (node (lf 1108016365720846502) (lf 6272586616372495335436) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 139275) (lf 15033491552) (lf 118760409858116) (lf 139275)) (node (lf 97318390243469) (lf 119860189937736) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 9372062984415078187066) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 7010456383720266088468) (lf 7986798679) (lf 7986798679))) (node (node (lf 10256777044239291965446) (lf 981879282806915079) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 105015777091763) (lf 8265042150715703230492) (lf 105015777091763) (lf 105015777091763)) (node (lf 1549291054346977352) (lf 1144039658134208598) (lf 1549291054346977352) (lf 1549291054346977352)) (node (lf 3293453) (lf 855785094336987158) (lf 3293453) (lf 3293453))) (node (node (lf 6375596059) (lf 1144019867529101376) (lf 6375596059) (lf 6375596059)) (node (lf 140200686117047) (lf 1026940568519524392) (lf 140200686117047) (lf 140200686117047)) (node (lf 53332690051161) (lf 7969714090555602108424) (lf 53332690051161) (lf 53332690051161)) (node (lf 3522871) (lf 972878685319921696) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221601413) (lf 3219847) (lf 108863060230186) (lf 13221601413)) (node (lf 88859811120685952419553286) (lf 14630469672) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 44535120453641) (lf 1026920777310191670) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 7674566187574735667212) (lf 7315497005) (lf 7315497005))) (node (node (lf 1433759) (lf 774704900767711243) (lf 118761215164496) (lf 1433759)) (node (lf 7449468967) (lf 16643981398) (lf 7449468967) (lf 7449468967)) (node (lf 1712209) (lf 1116998268757917760) (lf 1712209) (lf 1712209)) (node (lf 16712122584) (lf 7231871355800711905300) (lf 16712122584) (lf 16712122584))) (node (node (lf 120407194837147) (lf 100064618446902) (lf 120407194837147) (lf 120407194837147)) (node (lf 16644513974) (lf 9150566931048665137180) (lf 16644513974) (lf 16644513974)) (node (lf 121510733373595) (lf 101165137092630) (lf 121510733373595) (lf 121510733373595)) (node (lf 3326231) (lf 122055857782806) (lf 3326231) (lf 3326231))) (node (node (lf 53328528777233) (lf 136348770959436) (lf 53328528777233) (lf 53328528777233)) (node (lf 1581121) (lf 837764093791649836) (lf 1581121) (lf 1581121)) (node (lf 123710025179297) (lf 91268592222216) (lf 123710025179297) (lf 123710025179297)) (node (lf 3522881) (lf 7969741127546529169444) (lf 3522881) (lf 3522881)))) (node (node (node (lf 9740205138888510980100) (lf 102263641554955) (lf 12752191550) (lf 9740205138888510980100)) (node (lf 25841543503907) (lf 139649520484396) (lf 25841543503907) (lf 25841543503907)) (node (lf 119311039013001) (lf 9371810782835944980538) (lf 119311039013001) (lf 119311039013001)) (node (lf 17114718415) (lf 7969759128750899150860) (lf 17114718415) (lf 17114718415))) (node (node (lf 10805715085) (lf 1026906483658555399) (lf 10805715085) (lf 10805715085)) (node (lf 26941055115281) (lf 774704900767809564) (lf 26941055115281) (lf 26941055115281)) (node (lf 5839151171) (lf 1117002666804346952) (lf 5839151171) (lf 5839151171)) (node (lf 14093884496544902529086) (lf 7674737328758622568468) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 51129237069845) (lf 864793387331960843) (lf 51129237069845) (lf 51129237069845)) (node (lf 855787295844221098) (lf 1144008871808172072) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 6241755165) (lf 5682227753418909384712) (lf 6241755165) (lf 6241755165)) (node (lf 3227941) (lf 7969741122048971030554) (lf 3227941) (lf 3227941))) (node (node (lf 1008894837821505680) (lf 1008926169741606923) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 869299194305118368) (lf 900814488574951468) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789635) (lf 7305793433487435923464) (lf 15369789635) (lf 15369789635)) (node (lf 3490125) (lf 936849888569327652) (lf 3490125) (lf 3490125))))) (node (node (node (node (lf 1138821) (lf 3440993) (lf 130852890460196) (lf 1138821)) (node (lf 12013887651) (lf 1117018061242564708) (lf 12013887651) (lf 12013887651)) (node (lf 55530505150469) (lf 8486484153190006341676) (lf 55530505150469) (lf 55530505150469)) (node (lf 61029808365639) (lf 828743704692031500) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 42334217805837) (lf 12885426187) (lf 7969876249829001691198) (lf 42334217805837)) (node (lf 26941055082509) (lf 139650460008506) (lf 26941055082509) (lf 26941055082509)) (node (lf 59928820162629) (lf 8265123232001670463546) (lf 59928820162629) (lf 59928820162629)) (node (lf 1859795) (lf 122055186694156) (lf 1859795) (lf 1859795))) (node (node (lf 12013756563) (lf 136347495235595) (lf 12013756563) (lf 12013756563)) (node (lf 12550824083) (lf 8264961085922410414108) (lf 12550824083) (lf 12550824083)) (node (lf 52232775720983) (lf 1144037459110920268) (lf 52232775720983) (lf 52232775720983)) (node (lf 3449251) (lf 7010483406417541988374) (lf 3449251) (lf 3449251))) (node (node (lf 8117288054694580748428) (lf 900825487650652224) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 69823216705591) (lf 981894675969933352) (lf 69823216705591) (lf 69823216705591)) (node (lf 123710025195679) (lf 7969669054559328321544) (lf 123710025195679) (lf 123710025195679)) (node (lf 3178801) (lf 8191327230915257237530) (lf 3178801) (lf 3178801)))) (node (node (node (lf 2483101701) (lf 3482023) (lf 7969885243834116915238) (lf 2483101701)) (node (lf 125355869642914) (lf 123155772080156) (lf 125355869642914) (lf 125355869642914)) (node (lf 98531217785703672605851654) (lf 864791189114060854) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 9076870067985174806694) (lf 7305604284502109274124) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 81605370723245044590002182) (lf 15301640203) (lf 7969930297422576746566) (lf 81605370723245044590002182)) (node (lf 792728653582860428) (lf 136352864600136) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731143) (lf 9150485886046581620800) (lf 7449731143) (lf 7449731143)) (node (lf 16712130791) (lf 7969687075554907602964) (lf 16712130791) (lf 16712130791))) (node (node (lf 100065692762246) (lf 1026915282100977708) (lf 100065692762246) (lf 100065692762246)) (node (lf 135802505339063) (lf 1008892084881031196) (lf 135802505339063) (lf 135802505339063)) (node (lf 16711885001) (lf 8486511200076538052698) (lf 16711885001) (lf 16711885001)) (node (lf 3244303) (lf 999900282413105174) (lf 3244303) (lf 3244303))) (node (node (lf 10805829787) (lf 981894675969933323) (lf 10805829787) (lf 10805829787)) (node (lf 105015911309471) (lf 1117015860944044072) (lf 105015911309471) (lf 105015911309471)) (node (lf 53332690018337) (lf 7231862342004387381256) (lf 53332690018337) (lf 53332690018337)) (node (lf 3473723) (lf 107762877497376) (lf 3473723) (lf 3473723)))) (node (node (node (lf 1105927) (lf 3441021) (lf 999900284157935664) (lf 1105927)) (node (lf 1035923583015338118) (lf 16643981352) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 48933166948361) (lf 9150566945342316298294) (lf 48933166948361) (lf 48933166948361)) (node (lf 1648386740300070990) (lf 7231862344203410636812) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 1187857) (lf 837755301926486044) (lf 130856782774366) (lf 1187857)) (node (lf 12819243183) (lf 126458467762266) (lf 12819243183) (lf 12819243183)) (node (lf 53331750363153) (lf 8486484164185122619456) (lf 53331750363153) (lf 53331750363153)) (node (lf 1040507) (lf 91269397528596) (lf 1040507) (lf 1040507))) (node (node (lf 120407194820755) (lf 100061329932299) (lf 120407194820755) (lf 120407194820755)) (node (lf 34638576050203) (lf 9150593952646429409308) (lf 34638576050203) (lf 34638576050203)) (node (lf 120410684874907) (lf 101166076616740) (lf 120410684874907) (lf 120410684874907)) (node (lf 3277083) (lf 7010483408616565243930) (lf 3277083) (lf 3277083))) (node (node (lf 10625756950164884652048) (lf 119856096297046) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1441187619047604256) (lf 8412553061706957799468) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709890896033) (lf 7453277314084833198088) (lf 123709890896033) (lf 123709890896033)) (node (lf 3211591) (lf 7453250307880231714852) (lf 3211591) (lf 3211591)))) (node (node (node (lf 900799099506311300) (lf 10469212171) (lf 972885284000301124) (lf 900799099506311300)) (node (lf 10994520702000933650442) (lf 12214517814) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 972888033719779464) (lf 8265042167208377647162) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1949872) (lf 7305703363693911605260) (lf 1949872) (lf 1949872))) (node (node (lf 11879456905) (lf 1116978477548142603) (lf 11879456905) (lf 11879456905)) (node (lf 12953460911) (lf 85767007567900) (lf 12953460911) (lf 12953460911)) (node (lf 1728659) (lf 1144024264971305032) (lf 1728659) (lf 1728659)) (node (lf 140204310388927) (lf 111060607123476) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10478164982626875818004) (lf 102263910137914) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 855786745484361882) (lf 1026920777309929512) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1843421) (lf 5682263782215928414216) (lf 1843421) (lf 1843421)) (node (lf 3309863) (lf 7453250302382673575962) (lf 3309863) (lf 3309863))) (node (node (lf 1008911880453062800) (lf 1117012562409111559) (lf 1008911880453062800) (lf 1008911880453062800)) (node (lf 4765294659) (lf 9150485875051465343020) (lf 4765294659) (lf 4765294659)) (node (lf 15504007331) (lf 7674737322161552801800) (lf 15504007331) (lf 15504007331)) (node (lf 3408215) (lf 7305766427282834440228) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204359) (lf 3375461) (lf 96768163708966) (lf 1204359)) (node (lf 6778298403) (lf 1144040758250029158) (lf 6778298403) (lf 6778298403)) (node (lf 15369576645) (lf 8486511174787770613804) (lf 15369576645) (lf 15369576645)) (node (lf 13208400242012121219110) (lf 5682272791614206427148) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 95117487743109) (lf 1105996) (lf 118760007204926) (lf 95117487743109)) (node (lf 11068532857727317475340) (lf 119859653066816) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 100344827939109294114947140) (lf 9371927876426256826426) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 2023543) (lf 7305586274501646270484) (lf 2023543) (lf 2023543))) (node (node (lf 1243008891726479364) (lf 837764092583575563) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 20669939732) (lf 8264979100320919928860) (lf 20669939732) (lf 20669939732)) (node (lf 65426780905495) (lf 1008926169741606998) (lf 65426780905495) (lf 65426780905495)) (node (lf 3211529) (lf 8191093041535610290198) (lf 3211529) (lf 3211529))) (node (node (lf 8117414157133615890572) (lf 981890277923356683) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 69823216672799) (lf 123151745384488) (lf 69823216672799) (lf 69823216672799)) (node (lf 140202699612319) (lf 6125012661583527231496) (lf 140202699612319) (lf 140202699612319)) (node (lf 3391797) (lf 90170691190816) (lf 3391797) (lf 3391797)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 114360350015526) (lf 4630618117)) (node (lf 125355869642884) (lf 139648446742556) (lf 125355869642884) (lf 125355869642884)) (node (lf 1035937878814244998) (lf 8486367065097252634678) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 15235375275) (lf 8191048000041778364428) (lf 15235375275) (lf 15235375275))) (node (node (lf 1433745) (lf 16644104312) (lf 122059079008326) (lf 1433745)) (node (lf 1433647) (lf 15033172044) (lf 1433647) (lf 1433647)) (node (lf 14966989007) (lf 1026926274868248640) (lf 14966989007) (lf 14966989007)) (node (lf 16577781943) (lf 828750302298767380) (lf 16577781943) (lf 16577781943))) (node (node (lf 50031738724379) (lf 1144008872412823596) (lf 50031738724379) (lf 50031738724379)) (node (lf 9076653869361651925142) (lf 981870486714236956) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 52233044189211) (lf 9371972930014716657754) (lf 52233044189211) (lf 52233044189211)) (node (lf 3195157) (lf 7969876227838769135638) (lf 3195157) (lf 3195157))) (node (node (lf 10671579287) (lf 5771984907) (lf 10671579287) (lf 10671579287)) (node (lf 140200551833775) (lf 1144050653250650152) (lf 140200551833775) (lf 140200551833775)) (node (lf 12986944728738600517664) (lf 7969732104954111623176) (lf 12986944728738600517664) (lf 12986944728738600517664)) (node (lf 3309887) (lf 8191327234213792120864) (lf 3309887) (lf 3309887)))) (node (node (node (lf 581639) (lf 3359103) (lf 7674737344151785357360) (lf 581639)) (node (lf 26940786663461) (lf 109962706092076) (lf 26940786663461) (lf 26940786663461)) (node (lf 12101460473106039078920) (lf 9371981917422762115126) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 2089199) (lf 6272640659568023879692) (lf 2089199) (lf 2089199))) (node (node (lf 5435957261) (lf 85767007469579) (lf 5435957261) (lf 5435957261)) (node (lf 16040452267) (lf 126458870415456) (lf 16040452267) (lf 16040452267)) (node (lf 14027448521) (lf 8486529200181396406336) (lf 14027448521) (lf 14027448521)) (node (lf 1007709) (lf 855785094202769428) (lf 1007709) (lf 1007709))) (node (node (lf 8043492070650799079562) (lf 981884783653765174) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 11585104749883086422042) (lf 9372062967922403770396) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 990912328639266970) (lf 1071947979034574886) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3440925) (lf 87971265249306) (lf 3440925) (lf 3440925))) (node (node (lf 106113677910173) (lf 125351037157387) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115691421873) (lf 7379562415175108132908) (lf 106115691421873) (lf 106115691421873)) (node (lf 1013431976714698912) (lf 882806691161735176) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3375433) (lf 7010555471708161441828) (lf 3375433) (lf 3375433)))) (node (node (node (lf 1138699) (lf 1138728) (lf 972886383511928902) (lf 1138699)) (node (lf 11611234467) (lf 126456051843126) (lf 11611234467) (lf 11611234467)) (node (lf 50033081294923) (lf 981886979388571706) (lf 50033081294923) (lf 50033081294923)) (node (lf 1007735) (lf 936849886958714892) (lf 1007735) (lf 1007735))) (node (node (lf 14027202705) (lf 102258474024971) (lf 14027202705) (lf 14027202705)) (node (lf 12953460881) (lf 1116978477548240924) (lf 12953460881) (lf 12953460881)) (node (lf 14564352197) (lf 9371972920119112007752) (lf 14564352197) (lf 14564352197)) (node (lf 140204243271870) (lf 118757188632596) (lf 140204243271870) (lf 140204243271870))) (node (node (lf 88521223397525) (lf 981886979388424203) (lf 88521223397525) (lf 88521223397525)) (node (lf 12953559213) (lf 102259682132008) (lf 12953559213) (lf 12953559213)) (node (lf 53332690034775) (lf 7305577260705321746440) (lf 53332690034775) (lf 53332690034775)) (node (lf 3522857) (lf 7969786158045244817434) (lf 3522857) (lf 3522857))) (node (node (lf 6644080675) (lf 1144034161180262490) (lf 6644080675) (lf 6644080675)) (node (lf 13356277955) (lf 1008900880974053420) (lf 13356277955) (lf 13356277955)) (node (lf 55531981545509) (lf 111059801817096) (lf 55531981545509) (lf 55531981545509)) (node (lf 3359067) (lf 7674728330355460833316) (lf 3359067) (lf 3359067)))))) (node (node (node (node (node (lf 286725) (lf 3539291) (lf 8191246171619522560036) (lf 286725)) (node (lf 11208532131) (lf 1035951068658057312) (lf 11208532131) (lf 11208532131)) (node (lf 14161600707) (lf 981879282807259180) (lf 14161600707) (lf 14161600707)) (node (lf 1603340847750348836) (lf 118756383326216) (lf 1603340847750348836) (lf 1603340847750348836))) (node (node (lf 1155211) (lf 12214255627) (lf 972891881070067792) (lf 1155211)) (node (lf 6862972516324592599178) (lf 12482871354) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14698504387) (lf 1144016568389828666) (lf 14698504387) (lf 14698504387)) (node (lf 1007667) (lf 107761535320076) (lf 1007667) (lf 1007667))) (node (node (lf 1812127763) (lf 5771689995) (lf 1812127763) (lf 1812127763)) (node (lf 417827) (lf 8043555121041219354652) (lf 417827) (lf 417827)) (node (lf 14832672917) (lf 1008926169741606988) (lf 14832672917) (lf 14832672917)) (node (lf 3195139) (lf 828747003898052630) (lf 3195139) (lf 3195139))) (node (node (lf 103914386186381) (lf 1026922978950807610) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738356244535) (lf 900825483422728232) (lf 35738356244535) (lf 35738356244535)) (node (lf 69825364451415) (lf 81372987424776) (lf 69825364451415) (lf 69825364451415)) (node (lf 3326251) (lf 7969849208440028119066) (lf 3326251) (lf 3326251)))) (node (node (node (lf 1597579) (lf 3539301) (lf 12349390886) (lf 1597579)) (node (lf 3020201989) (lf 100066027552796) (lf 3020201989) (lf 3020201989)) (node (lf 1630279) (lf 9150620983040286703660) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 5903651734897633214476) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 774698310208405636) (lf 14630838362) (lf 7969930296323065118788) (lf 774698310208405636)) (node (lf 103915460059301) (lf 139650862661696) (lf 103915460059301) (lf 103915460059301)) (node (lf 5436465223) (lf 9371972912422530613306) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 6125012668180596998164) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832447049751) (lf 94563100622859) (lf 47832447049751) (lf 47832447049751)) (node (lf 11437512784544503578662) (lf 900805692481929244) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526963769431) (lf 1026943867054456918) (lf 66526963769431) (lf 66526963769431)) (node (lf 3195149) (lf 8191102048734865047574) (lf 3195149) (lf 3195149))) (node (node (lf 6375612447) (lf 1035933476472012864) (lf 6375612447) (lf 6375612447)) (node (lf 106115691405487) (lf 126450683002920) (lf 106115691405487) (lf 106115691405487)) (node (lf 1144037465621381278) (lf 84671522357256) (lf 1144037465621381278) (lf 1144037465621381278)) (node (lf 3359031) (lf 855785095008075808) (lf 3359031) (lf 3359031)))) (node (node (node (lf 13221568645) (lf 3506553) (lf 96768432144426) (lf 13221568645)) (node (lf 30239724199971) (lf 13422362664) (lf 30239724199971) (lf 30239724199971)) (node (lf 48933166964805) (lf 1026920777310109750) (lf 48933166964805) (lf 48933166964805)) (node (lf 130857051963562) (lf 7010483400919983849484) (lf 130857051963562) (lf 130857051963562))) (node (node (lf 1302663) (lf 17046790270) (lf 118760812511306) (lf 1302663)) (node (lf 4228243499) (lf 15033172054) (lf 4228243499) (lf 4228243499)) (node (lf 14966972615) (lf 1008911876090413120) (lf 14966972615) (lf 14966972615)) (node (lf 206716307161176) (lf 87970862596116) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85232590957989897477251082) (lf 864791193073483830) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12886417590) (lf 8265123215508996046876) (lf 12886417590) (lf 12886417590)) (node (lf 104576584816600607743361050) (lf 720650715424620552) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3227927) (lf 114359276273686) (lf 3227927) (lf 3227927))) (node (node (lf 14966841503) (lf 125351037075467) (lf 14966841503) (lf 14966841503)) (node (lf 9371810785588751483038) (lf 8412535047308448284716) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 123710025212113) (lf 7305658325498614562824) (lf 123710025212113) (lf 123710025212113)) (node (lf 3440961) (lf 828753601907441700) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122313) (lf 3539327) (lf 891817192172601406) (lf 1122313)) (node (lf 1333088032240467976) (lf 125355869110316) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 119311039013061) (lf 8412580091001303466042) (lf 119311039013061) (lf 119311039013061)) (node (lf 17114718415) (lf 7010528436916257636364) (lf 17114718415) (lf 17114718415))) (node (node (lf 5436088337) (lf 981870490002604060) (lf 5436088337) (lf 5436088337)) (node (lf 35737416622125) (lf 136354877866086) (lf 35737416622125) (lf 35737416622125)) (node (lf 1008921229322158224) (lf 109956934762568) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2089087) (lf 12349243412) (lf 2089087) (lf 2089087))) (node (node (lf 18143888236565) (lf 1116992771199516683) (lf 18143888236565) (lf 18143888236565)) (node (lf 105015911276699) (lf 1008900880973791272) (lf 105015911276699) (lf 105015911276699)) (node (lf 6241869853) (lf 122058139721822) (lf 6241869853) (lf 6241869853)) (node (lf 3244321) (lf 6272640667264605274138) (lf 3244321) (lf 3244321))) (node (node (lf 123708011454621) (lf 139647037456470) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557105825) (lf 8412580083304722071596) (lf 106115557105825) (lf 106115557105825)) (node (lf 6913024067) (lf 12349145096) (lf 6913024067) (lf 6913024067)) (node (lf 3293515) (lf 882806693040783396) (lf 3293515) (lf 3293515))))) (node (node (node (node (lf 548883) (lf 3318163) (lf 118758262374436) (lf 548883)) (node (lf 11476983971) (lf 1144037459110920203) (lf 11476983971) (lf 11476983971)) (node (lf 1613893) (lf 1144008871808516140) (lf 1613893) (lf 1613893)) (node (lf 125909249589412) (lf 5534689831825006821388) (lf 125909249589412) (lf 125909249589412))) (node (node (lf 1155085) (lf 12482723851) (lf 14497022040) (lf 1155085)) (node (lf 24741897609229) (lf 125356808634426) (lf 24741897609229) (lf 24741897609229)) (node (lf 42336231399437) (lf 1035930175722405946) (lf 42336231399437) (lf 42336231399437)) (node (lf 2023651) (lf 114358605185036) (lf 2023651) (lf 2023651))) (node (node (lf 12013707411) (lf 123151745089547) (lf 12013707411) (lf 12013707411)) (node (lf 12282388643) (lf 9150359765465805717532) (lf 12282388643) (lf 12282388643)) (node (lf 120960373522580) (lf 1026943867054456908) (lf 120960373522580) (lf 120960373522580)) (node (lf 3318163) (lf 8191048005539336503318) (lf 3318163) (lf 3318163))) (node (node (lf 121506840682637) (lf 1144016568994218042) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738356211759) (lf 1026926274868150312) (lf 35738356211759) (lf 35738356211759)) (node (lf 105785658228184424664121374) (lf 6493929528659879837704) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3457325) (lf 7674737332057157451802) (lf 3457325) (lf 3457325)))) (node (node (node (lf 7158066364012550996100) (lf 3285391) (lf 7969876236634862157862) (lf 7158066364012550996100)) (node (lf 125905692565667) (lf 10469605404) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687899719) (lf 8043618185729653817398) (lf 56630687899719) (lf 56630687899719)) (node (lf 1071983720075411622) (lf 828747003226963980) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 90119) (lf 15033171979) (lf 8781623064364780814404) (lf 90119)) (node (lf 103915728511117) (lf 123158724870216) (lf 103915728511117) (lf 103915728511117)) (node (lf 6375989323) (lf 900825483691229248) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7231817312605183361044) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 981879282806915083) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 101717107957927) (lf 9371846795140289593372) (lf 101717107957927) (lf 101717107957927)) (node (lf 1549304248956297302) (lf 1144040757645852758) (lf 1549304248956297302) (lf 1549304248956297302)) (node (lf 3326221) (lf 891813891356016662) (lf 3326221) (lf 3326221))) (node (node (lf 4228112407) (lf 1144019866924613643) (lf 4228112407) (lf 4228112407)) (node (lf 140200686117039) (lf 1117012562409111592) (lf 140200686117039) (lf 140200686117039)) (node (lf 53332690051153) (lf 8191075019440519381000) (lf 53332690051153) (lf 53332690051153)) (node (lf 3359035) (lf 999900283084193824) (lf 3359035) (lf 3359035)))) (node (node (node (lf 11074183301) (lf 3375485) (lf 114360618450986) (lf 11074183301)) (node (lf 88859811120685952352403462) (lf 15033172008) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 48933166964745) (lf 1035927976699150390) (lf 48933166964745) (lf 48933166964745)) (node (lf 1957999) (lf 8191075021639542636556) (lf 1957999) (lf 1957999))) (node (node (lf 1695903) (lf 819740897712504843) (lf 122059750096976) (lf 1695903)) (node (lf 7449600047) (lf 17046683734) (lf 7449600047) (lf 7449600047)) (node (lf 53331750412361) (lf 1144019866924793920) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712122552) (lf 7305658332095684329492) (lf 16712122552) (lf 16712122552))) (node (node (lf 102814874558611) (lf 100060658843659) (lf 102814874558611) (lf 102814874558611)) (node (lf 136352328261814) (lf 9371927859933582409756) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610245066955) (lf 747685507328426016) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162395) (lf 6051252716781923729434) (lf 3162395) (lf 3162395))) (node (node (lf 53330676293661) (lf 139646433067015) (lf 53330676293661) (lf 53330676293661)) (node (lf 35738356162593) (lf 837764094462738476) (lf 35738356162593) (lf 35738356162593)) (node (lf 123710025113761) (lf 93467615510536) (lf 123710025113761) (lf 123710025113761)) (node (lf 3547567) (lf 8191102056431446442020) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205152083120300038) (lf 9060401163) (lf 1071961177267748926) (lf 9740205152083120300038)) (node (lf 32438747504683) (lf 102266795671606) (lf 32438747504683) (lf 32438747504683)) (node (lf 972891882211819716) (lf 900822185156345914) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 17114718383) (lf 8191120057635816423436) (lf 17114718383) (lf 17114718383))) (node (node (lf 11879456909) (lf 1026906483658555403) (lf 11879456909) (lf 11879456909)) (node (lf 35737416572945) (lf 819740897712603164) (lf 35737416572945) (lf 35737416572945)) (node (lf 5839151123) (lf 981894675970048072) (lf 5839151123) (lf 5839151123)) (node (lf 14093884496544902398014) (lf 7969885233938512265236) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 18143888187405) (lf 900822189115768890) (lf 18143888187405) (lf 18143888187405)) (node (lf 855787295844221082) (lf 837769590141796392) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 15101305051) (lf 5903588682303826657288) (lf 15101305051) (lf 15101305051)) (node (lf 3162407) (lf 828755800259641370) (lf 3162407) (lf 3162407))) (node (node (lf 1008911880453079196) (lf 1008926172627337306) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 869299194305052832) (lf 900814489246040108) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 15369789603) (lf 7674728314962298044424) (lf 15369789603) (lf 15369789603)) (node (lf 3178833) (lf 999900283352629284) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 1204357) (lf 3490145) (lf 828759099599880230) (lf 1204357)) (node (lf 15235113123) (lf 1144039658738401380) (lf 15235113123) (lf 15235113123)) (node (lf 13490495683) (lf 9150566939844758159404) (lf 13490495683) (lf 13490495683)) (node (lf 56631493189671) (lf 7010429357724455305228) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 80999653353768227677749252) (lf 13422878792) (lf 7674737351848366751806) (lf 80999653353768227677749252)) (node (lf 59926672416781) (lf 109964048269376) (lf 59926672416781) (lf 59926672416781)) (node (lf 44535388872717) (lf 8412697184591615311930) (lf 44535388872717) (lf 44535388872717)) (node (lf 1859763) (lf 130851279847436) (lf 1859763) (lf 1859763))) (node (node (lf 14161240211) (lf 139647037456424) (lf 14161240211) (lf 14161240211)) (node (lf 837769598262853778) (lf 8412535038512355262492) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 48934106488855) (lf 1035953265466703948) (lf 48934106488855) (lf 48934106488855)) (node (lf 3547567) (lf 87970996813846) (lf 3547567) (lf 3547567))) (node (node (lf 8117414157133615939732) (lf 105558217064459) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 69823216705583) (lf 1117002666804314152) (lf 69823216705583) (lf 69823216705583)) (node (lf 140202833862863) (lf 8191029983444245594120) (lf 140202833862863) (lf 140202833862863)) (node (lf 3211569) (lf 118757591285786) (lf 3211569) (lf 3211569)))) (node (node (node (lf 4630585349) (lf 3359091) (lf 8191246172719034187814) (lf 4630585349)) (node (lf 1026915284114751620) (lf 125354795368476) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 98531217821735768159698950) (lf 864791189785149494) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878283) (lf 7453178237092054122508) (lf 16040878283) (lf 16040878283))) (node (node (lf 1187979) (lf 15436144742) (lf 114362497499206) (lf 1187979)) (node (lf 846773498580123788) (lf 139651399532616) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 7449862223) (lf 105558888251456) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 84672327663636) (lf 16712130743) (lf 16712130743))) (node (node (lf 100066162565254) (lf 1026915279751708683) (lf 100066162565254) (lf 100066162565254)) (node (lf 135802102669479) (lf 1026906483658948636) (lf 135802102669479) (lf 135802102669479)) (node (lf 136904298930377) (lf 9150593986731289870426) (lf 136904298930377) (lf 136904298930377)) (node (lf 3260687) (lf 12349259798) (lf 3260687) (lf 3260687))) (node (node (lf 10805829783) (lf 981894679258415176) (lf 10805829783) (lf 10805829783)) (node (lf 140200551866551) (lf 1144037459110920232) (lf 140200551866551) (lf 140200551866551)) (node (lf 53332689952801) (lf 7305649318299359805448) (lf 53332689952801) (lf 53332689952801)) (node (lf 3506491) (lf 7969885240535582031904) (lf 3506491) (lf 3506491)))) (node (node (node (lf 73735) (lf 3473789) (lf 12349472816) (lf 73735)) (node (lf 1035927981061849222) (lf 17046683688) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 48933703852041) (lf 8412724203990356328502) (lf 48933703852041) (lf 48933703852041)) (node (lf 1648378493358686254) (lf 7305649320498383061004) (lf 1648378493358686254) (lf 1648378493358686254))) (node (node (lf 1140957193) (lf 864776894657298443) (lf 1140957193) (lf 1140957193)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (node (lf 12396576851988690042896) (lf 9150566950839874437184) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 1007707) (lf 7305676346494193844244) (lf 1007707) (lf 1007707))) (node (node (lf 120409073901723) (lf 100064886964278) (lf 120409073901723) (lf 120409073901723)) (node (lf 11585104751532957909034) (lf 9371954881531346681884) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 999920078253867210) (lf 855775196920397862) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3293467) (lf 7231844337501482516506) (lf 3293467) (lf 3293467))) (node (node (lf 87046201075363972919820304) (lf 123154362794070) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 1441187619047604256) (lf 8486340038001930223660) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123709622460577) (lf 7969786148149640167432) (lf 123709622460577) (lf 123709622460577)) (node (lf 3227975) (lf 7969759141945038684196) (lf 3227975) (lf 3227975)))) (node (node (node (lf 109960357789828) (lf 10470121500) (lf 999906881764573252) (lf 109960357789828)) (node (lf 102816082665643) (lf 119858981978166) (lf 102816082665643) (lf 102816082665643)) (node (lf 972891882211819656) (lf 9150485882748046737466) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 15973613744) (lf 7969786150348663422988) (lf 15973613744) (lf 15973613744))) (node (node (lf 14026940553) (lf 1116978478823964700) (lf 14026940553) (lf 14026940553)) (node (lf 106114751766673) (lf 981870486713860124) (lf 106114751766673) (lf 106114751766673)) (node (lf 14698569923) (lf 8265123239698251857992) (lf 14698569923) (lf 14698569923)) (node (lf 140204310257855) (lf 7969930269934786052116) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 10478164982626875817996) (lf 102263641784378) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12953559227) (lf 1035927976698888232) (lf 12953559227) (lf 12953559227)) (node (lf 15101304989) (lf 5903624711100845686792) (lf 15101304989) (lf 15101304989)) (node (lf 3326247) (lf 93468823470106) (lf 3326247) (lf 3326247))) (node (node (lf 1335331) (lf 1117012563415990362) (lf 1335331) (lf 1335331)) (node (lf 5033746499) (lf 9371846803936382615596) (lf 5033746499) (lf 5033746499)) (node (lf 1859779) (lf 7969885227341442498568) (lf 1859779) (lf 1859779)) (node (lf 3424599) (lf 8191210142822503530532) (lf 3424599) (lf 3424599))))) (node (node (node (node (lf 1335431) (lf 3391845) (lf 891813892429758502) (lf 1335431)) (node (lf 3020234789) (lf 1144050653854679160) (lf 3020234789) (lf 3020234789)) (node (lf 13490495621) (lf 9150593961442522431532) (lf 13490495621) (lf 13490495621)) (node (lf 13208400238163494748198) (lf 6272568601973985820684) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 95118293082253) (lf 622603) (lf 122058542137406) (lf 95118293082253)) (node (lf 11068532859376786243596) (lf 123158187999296) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 100344827939107644646129676) (lf 8412724206189379584058) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8523817079) (lf 7453160227091591118868) (lf 8523817079) (lf 8523817079))) (node (node (lf 10537312403) (lf 837764098019508268) (lf 10537312403) (lf 10537312403)) (node (lf 169328146415636) (lf 8412553052910864777244) (lf 169328146415636) (lf 169328146415636)) (node (lf 103367511432038939215151174) (lf 1026940568519524438) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3227913) (lf 90170020102166) (lf 3227913) (lf 3227913))) (node (node (lf 1302559) (lf 981890281211904064) (lf 1302559) (lf 1302559)) (node (lf 96111964126363120197550110) (lf 125351037075496) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1144037465621479630) (lf 828747002958528520) (lf 1144037465621479630) (lf 1144037465621479630)) (node (lf 3424565) (lf 7969741125347505913888) (lf 3424565) (lf 3424565)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 8191327237512327004198) (lf 2483200005)) (node (lf 1368103) (lf 11543085096) (lf 1368103) (lf 1368103)) (node (lf 1035941177416278150) (lf 900819986133090358) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 15973761226) (lf 84671790792716) (lf 15973761226) (lf 15973761226))) (node (node (lf 1695889) (lf 16643981323) (lf 130855172161606) (lf 1695889)) (node (lf 3288719403) (lf 15301640268) (lf 3288719403) (lf 3288719403)) (node (lf 16040730831) (lf 1035933474257207360) (lf 16040730831) (lf 16040730831)) (node (lf 1144050661371723958) (lf 7010483405318030360596) (lf 1144050661371723958) (lf 1144050661371723958))) (node (node (lf 50031738740763) (lf 1144008871808172043) (lf 50031738740763) (lf 50031738740763)) (node (lf 9076626847213796245654) (lf 1008892084881113116) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 52232909840411) (lf 9372063002007264231514) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227925) (lf 107762206408726) (lf 3227925) (lf 3227925))) (node (node (lf 12819095707) (lf 9328836684) (lf 12819095707) (lf 12819095707)) (node (lf 140200551833759) (lf 6863008545114027376684) (lf 140200551833759) (lf 140200551833759)) (node (lf 12986944728738600452128) (lf 8191093033839028895752) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 3326271) (lf 118757993938976) (lf 3326271) (lf 3326271)))) (node (node (node (lf 1122439) (lf 3383707) (lf 108863462883376) (lf 1122439)) (node (lf 22542605918217) (lf 11543347244) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614661) (lf 7379562422871689527354) (lf 114912455614661) (lf 114912455614661)) (node (lf 1958095) (lf 7305658327697637818380) (lf 1958095) (lf 1958095))) (node (node (lf 2214731785) (lf 85771235721244) (lf 2214731785) (lf 2214731785)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 15101206735) (lf 9371972915721065496640) (lf 15101206735) (lf 15101206735)) (node (lf 893021) (lf 882806691967041556) (lf 893021) (lf 893021))) (node (node (lf 8043618172539944263818) (lf 1026920777309929483) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 105016045559979) (lf 819749693805658152) (lf 105016045559979) (lf 105016045559979)) (node (lf 999919527894007962) (lf 101166479269930) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3490077) (lf 6493992588950267789338) (lf 3490077) (lf 3490077))) (node (node (lf 123705863954589) (lf 125353654517846) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691389105) (lf 864785691555921964) (lf 106115691389105) (lf 106115691389105)) (node (lf 1013431976446263456) (lf 891813890416492552) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3424585) (lf 7305703376888051138596) (lf 3424585) (lf 3424585)))) (node (node (node (lf 106507) (lf 11543830572) (lf 999907981276201030) (lf 106507)) (node (lf 12550774955) (lf 136351656640566) (lf 12550774955) (lf 12550774955)) (node (lf 50032947060803) (lf 1008908577555447866) (lf 50032947060803) (lf 50032947060803)) (node (lf 974947) (lf 999900281742016524) (lf 974947) (lf 974947))) (node (node (lf 1204243) (lf 105562176487464) (lf 1204243) (lf 1204243)) (node (lf 864788446912544912) (lf 1144000075715117084) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 14564352149) (lf 119852807929932) (lf 14564352149) (lf 14564352149)) (node (lf 140204243140798) (lf 8781623037976501747732) (lf 140204243140798) (lf 140204243140798))) (node (node (lf 88521223397517) (lf 981886982677020730) (lf 88521223397517) (lf 88521223397517)) (node (lf 12953559197) (lf 981886979388424232) (lf 12953559197) (lf 12953559197)) (node (lf 69825498701915) (lf 7453151213295266594824) (lf 69825498701915) (lf 69825498701915)) (node (lf 3195179) (lf 891813891624452122) (lf 3195179) (lf 3195179))) (node (node (lf 2886000675) (lf 1144034160575987723) (lf 2886000675) (lf 2886000675)) (node (lf 13624713411) (lf 1026915279751970860) (lf 13624713411) (lf 13624713411)) (node (lf 1603340847750594628) (lf 7969930263337716285448) (lf 1603340847750594628) (lf 1603340847750594628)) (node (lf 3391835) (lf 8191237164420267802660) (lf 3391835) (lf 3391835)))))) (node (node (node (node (node (lf 155659) (lf 3162463) (lf 108862657576996) (lf 155659)) (node (lf 11476967587) (lf 1117015861950873696) (lf 11476967587) (lf 11476967587)) (node (lf 15235342531) (lf 1008900880974135340) (lf 15235342531) (lf 15235342531)) (node (lf 125909316706469) (lf 122054918258696) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1269899) (lf 12214951990) (lf 999913478834339920) (lf 1269899)) (node (lf 1417261) (lf 12482953274) (lf 1417261) (lf 1417261)) (node (lf 981897982089117834) (lf 981886979388653626) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 811059) (lf 7674737324360576057356) (lf 811059) (lf 811059))) (node (node (lf 3422740499) (lf 119855827861544) (lf 3422740499) (lf 3422740499)) (node (lf 417811) (lf 8264916049926136627228) (lf 417811) (lf 417811)) (node (lf 120960776290500) (lf 1026940568519524428) (lf 120960776290500) (lf 120960776290500)) (node (lf 3227907) (lf 7010456384819777716246) (lf 3227907) (lf 3227907))) (node (node (lf 121506572230797) (lf 1035930177937129530) (lf 121506572230797) (lf 121506572230797)) (node (lf 35738356244527) (lf 105558217064488) (lf 35738356244527) (lf 35738356244527)) (node (lf 69825364451407) (lf 5682272789415183171592) (lf 69825364451407) (lf 69825364451407)) (node (lf 3375405) (lf 8191210137324945391642) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1335443) (lf 3359079) (lf 104464745218086) (lf 1335443)) (node (lf 6778363941) (lf 102265050841116) (lf 6778363941) (lf 6778363941)) (node (lf 47833655337027) (lf 9371981911925203976236) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 6051225687487578062860) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 774704907479523466) (lf 14630469643) (lf 114362363281476) (lf 774704907479523466)) (node (lf 95119232770189) (lf 13422395464) (lf 95119232770189) (lf 95119232770189)) (node (lf 6376005711) (lf 9150620990736868098106) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 6493947549655459119124) (lf 8523800663) (lf 8523800663))) (node (node (lf 10256632915856606773254) (lf 94567060389932) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437512784544503578646) (lf 900805693153017884) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526426882121) (lf 1117015860944044118) (lf 66526426882121) (lf 66526426882121)) (node (lf 3244301) (lf 7305676347593705472022) (lf 3244301) (lf 3244301))) (node (node (lf 2080595991) (lf 1116998269764829248) (lf 2080595991) (lf 2080595991)) (node (lf 106115691405471) (lf 139646433148968) (lf 106115691405471) (lf 106115691405471)) (node (lf 1144036915530023070) (lf 7305631303900850290696) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3408183) (lf 891813892027105312) (lf 3408183) (lf 3408183)))) (node (node (node (lf 10000375941) (lf 3539321) (lf 7969876238833885413418) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 622632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 40136939708425) (lf 1035927976699068470) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315693645) (lf 7231844329804901122060) (lf 7315693645) (lf 7315693645))) (node (node (lf 1433735) (lf 85770966990876) (lf 122059347443786) (lf 1433735)) (node (lf 7449468971) (lf 15301640278) (lf 7449468971) (lf 7449468971)) (node (lf 16040714439) (lf 1026926274868330560) (lf 16040714439) (lf 16040714439)) (node (lf 25233924184) (lf 90169885884436) (lf 25233924184) (lf 25233924184))) (node (node (lf 85232590957989897410068490) (lf 864791188308672523) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 136352328261814) (lf 8412697168098940895260) (lf 136352328261814) (lf 136352328261814)) (node (lf 104576584825607806998102042) (lf 9127813128) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3277079) (lf 8191327228716233981974) (lf 3277079) (lf 3277079))) (node (node (lf 1318945) (lf 125353654517836) (lf 1318945) (lf 1318945)) (node (lf 9371810785588483047582) (lf 9371765739143089799212) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 123710025212065) (lf 7674593206973476683784) (lf 123710025212065) (lf 123710025212065)) (node (lf 3473729) (lf 7305658340891777351716) (lf 3473729) (lf 3473729)))) (node (node (node (lf 40134925950981) (lf 1105931) (lf 972881985465417790) (lf 40134925950981)) (node (lf 1333091880732491784) (lf 126455380754476) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 114912455598217) (lf 8486367067296275890234) (lf 114912455598217) (lf 114912455598217)) (node (lf 17114718383) (lf 7305676342096147333132) (lf 17114718383) (lf 17114718383))) (node (node (lf 5436219409) (lf 1008892087498440732) (lf 5436219409) (lf 5436219409)) (node (lf 35737416622121) (lf 139653412798566) (lf 35737416622121) (lf 35737416622121)) (node (lf 1728595) (lf 981894675969966152) (lf 1728595) (lf 1728595)) (node (lf 69826438225983) (lf 104463537258516) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 18143888236557) (lf 1116992772475125814) (lf 18143888236557) (lf 18143888236557)) (node (lf 105015911211163) (lf 1026915279751708712) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510321741) (lf 1507451) (lf 6510321741) (lf 6510321741)) (node (lf 3277089) (lf 828753601236353050) (lf 3277089) (lf 3277089))) (node (node (lf 123708011454609) (lf 139646433148939) (lf 123708011454609) (lf 123708011454609)) (node (lf 106115288670369) (lf 8486367059599694495788) (lf 106115288670369) (lf 106115288670369)) (node (lf 15504023779) (lf 1071957875511640072) (lf 15504023779) (lf 15504023779)) (node (lf 3391821) (lf 891813892295540772) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375457) (lf 122056797306916) (lf 77978150488493595035746308)) (node (lf 12013854883) (lf 1144037459983581280) (lf 12013854883) (lf 12013854883)) (node (lf 55530505150531) (lf 8265123224305089069100) (lf 55530505150531) (lf 55530505150531)) (node (lf 15369535652) (lf 6051198665889813790732) (lf 15369535652) (lf 15369535652))) (node (node (lf 42334217707533) (lf 12483387450) (lf 14899675230) (lf 42334217707533)) (node (lf 59926403964965) (lf 126456320278586) (lf 59926403964965) (lf 59926403964965)) (node (lf 51132458688525) (lf 1116994970223034426) (lf 51132458688525) (lf 51132458688525)) (node (lf 2023635) (lf 8191327223218675843084) (lf 2023635) (lf 2023635))) (node (node (lf 14161191059) (lf 125351036780555) (lf 14161191059) (lf 14161191059)) (node (lf 12282388627) (lf 819740899189112860) (lf 12282388627) (lf 12282388627)) (node (lf 120960776175764) (lf 1035951066443415628) (lf 120960776175764) (lf 120960776175764)) (node (lf 3326211) (lf 84672461881366) (lf 3326211) (lf 3326211))) (node (node (lf 103914386137229) (lf 1144016568389681163) (lf 103914386137229) (lf 103914386137229)) (node (lf 35738356211743) (lf 1116998268757737512) (lf 35738356211743) (lf 35738356211743)) (node (lf 123710025195727) (lf 828744803935240200) (lf 123710025195727) (lf 123710025195727)) (node (lf 3506477) (lf 108861986488346) (lf 3506477) (lf 3506477)))) (node (node (node (lf 872488965) (lf 3309935) (lf 107763280150566) (lf 872488965)) (node (lf 125905692565637) (lf 10469687324) (lf 125905692565637) (lf 125905692565637)) (node (lf 56630687883331) (lf 8412553067204515938358) (lf 56630687883331) (lf 56630687883331)) (node (lf 1108012517094375590) (lf 7010456379322219577356) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 253963) (lf 15033524320) (lf 122058944790596) (lf 253963)) (node (lf 103915460010125) (lf 125357748158536) (lf 103915460010125) (lf 103915460010125)) (node (lf 7449731147) (lf 900825484362317888) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 7305604288900155785236) (lf 7986667575) (lf 7986667575))) (node (node (lf 819742003734659206) (lf 1008900883591462956) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091751) (lf 85767678951452) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101272265) (lf 1144050653250650198) (lf 15101272265) (lf 15101272265)) (node (lf 3162383) (lf 936849887629803542) (lf 3162383) (lf 3162383))) (node (node (lf 6375596055) (lf 109960223178824) (lf 6375596055) (lf 6375596055)) (node (lf 140200686117023) (lf 1144034160575987752) (lf 140200686117023) (lf 140200686117023)) (node (lf 53332690051105) (lf 87970057289736) (lf 53332690051105) (lf 53332690051105)) (node (lf 3391803) (lf 12349341728) (lf 3391803) (lf 3391803)))) (node (node (node (lf 13221666949) (lf 3391869) (lf 118758665027626) (lf 13221666949)) (node (lf 127005875298467) (lf 15301640232) (lf 127005875298467) (lf 127005875298467)) (node (lf 48933703852101) (lf 8265123229802647207990) (lf 48933703852101) (lf 48933703852101)) (node (lf 69826438291535) (lf 87970325725196) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1695919) (lf 819740903416971292) (lf 122060286967896) (lf 1695919)) (node (lf 11879702699) (lf 123159932829786) (lf 11879702699) (lf 11879702699)) (node (lf 53331750395977) (lf 8265123235300205346880) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905708208312) (lf 7674593213570546450452) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 120407060603027) (lf 100064886882358) (lf 120407060603027) (lf 120407060603027)) (node (lf 16644571321) (lf 8412724189696705167388) (lf 16644571321) (lf 16644571321)) (node (lf 122610245066907) (lf 101165808181280) (lf 122610245066907) (lf 122610245066907)) (node (lf 3195163) (lf 6125039693076896153626) (lf 3195163) (lf 3195163))) (node (node (lf 53330676293649) (lf 139646433067019) (lf 53330676293649) (lf 53330676293649)) (node (lf 175926223028272) (lf 8043618180232095678508) (lf 175926223028272) (lf 175926223028272)) (node (lf 123709890961617) (lf 828759097586614280) (lf 123709890961617) (lf 123709890961617)) (node (lf 3457347) (lf 91270471270436) (lf 3457347) (lf 3457347)))) (node (node (node (lf 79174032212100) (lf 136348770959367) (lf 891820490707484740) (lf 79174032212100)) (node (lf 32438613270563) (lf 105565330604086) (lf 32438613270563) (lf 32438613270563)) (node (lf 7969930299079227113608) (lf 900822185827434554) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16040730801) (lf 93467883945996) (lf 16040730801) (lf 16040730801))) (node (node (lf 14026940557) (lf 1026906486276390940) (lf 14026940557) (lf 14026940557)) (node (lf 11215841098488869093392) (lf 837755296490520604) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 1794259) (lf 1035937872303800392) (lf 1794259) (lf 1794259)) (node (lf 14093884496544365527102) (lf 8191246162823429537812) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 51129505521685) (lf 900822184887795723) (lf 51129505521685) (lf 51129505521685)) (node (lf 855787295844155546) (lf 864791188308672552) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1810651) (lf 76974940848136) (lf 1810651) (lf 1810651)) (node (lf 3227943) (lf 7010528444612839030810) (lf 3227943) (lf 3227943))) (node (node (lf 8265006124671624773776) (lf 1026940568519524363) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 869299194036617376) (lf 8043681230626878980140) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1892579) (lf 7969876220142187741192) (lf 1892579) (lf 1892579)) (node (lf 3342673) (lf 12349374500) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1335429) (lf 3514795) (lf 7305703377987562766374) (lf 1335429)) (node (lf 1351717) (lf 1144039659006836836) (lf 1351717) (lf 1351717)) (node (lf 125907571876035) (lf 9371927868729675431980) (lf 125907571876035) (lf 125907571876035)) (node (lf 61029808136231) (lf 7305577262904345001996) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000833945388945089052676) (lf 13422362635) (lf 108864402407486) (lf 81000833945388945089052676)) (node (lf 11068262641749675245580) (lf 12885524544) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 51132727140365) (lf 8486484160886587736122) (lf 51132727140365) (lf 51132727140365)) (node (lf 1728691) (lf 5682272796012252938260) (lf 1728691) (lf 1728691))) (node (node (lf 1220629) (lf 139646432772107) (lf 1220629) (lf 1220629)) (node (lf 3422855189) (lf 837755297698627612) (lf 3422855189) (lf 3422855189)) (node (lf 47834326425623) (lf 1144039658134208588) (lf 47834326425623) (lf 47834326425623)) (node (lf 3383707) (lf 6125057705276382412822) (lf 3383707) (lf 3383707))) (node (node (lf 8117414157133615939724) (lf 105562176667712) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 69823216705567) (lf 1144024264971190312) (lf 69823216705567) (lf 69823216705567)) (node (lf 140202833862815) (lf 82472499068936) (lf 140202833862815) (lf 140202833862815)) (node (lf 3309873) (lf 828752502127362080) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1409392645) (lf 3391859) (lf 108862791794726) (lf 1409392645)) (node (lf 125355399856260) (lf 126454307012636) (lf 125355399856260) (lf 125355399856260)) (node (lf 927851487757353094) (lf 8043645207327418089526) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 16040878251) (lf 7674539165976971395084) (lf 16040878251) (lf 16040878251))) (node (node (lf 1187975) (lf 15435874315) (lf 8191327255104513048646) (lf 1187975)) (node (lf 846771849111306380) (lf 704588) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 14027448523) (lf 981890277923455040) (lf 14027448523) (lf 14027448523)) (node (lf 17114783975) (lf 6051252713483388846100) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 1116987273641295883) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 7010591510958326464662) (lf 1116978477548535836) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 136354476007624) (lf 8486529214475047567450) (lf 136354476007624) (lf 136354476007624)) (node (lf 3293455) (lf 7305766419586253045782) (lf 3293455) (lf 3293455))) (node (node (lf 12819112095) (lf 1144024265575612488) (lf 12819112095) (lf 12819112095)) (node (lf 140200551866543) (lf 1144039658134208552) (lf 140200551866543) (lf 140200551866543)) (node (lf 53332287299617) (lf 7453223270889304653832) (lf 53332287299617) (lf 53332287299617)) (node (lf 3522875) (lf 108862389141536) (lf 3522875) (lf 3522875)))) (node (node (node (lf 188423) (lf 3506557) (lf 104465416306736) (lf 188423)) (node (lf 1035927981531652230) (lf 102266124582956) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 12101460473106039095364) (lf 8486529194683838267446) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 1648386740299874350) (lf 7969732107153134878732) (lf 1648386740299874350) (lf 1648386740299874350))) (node (node (lf 2214731789) (lf 900805696441352220) (lf 2214731789) (lf 2214731789)) (node (lf 11745452199) (lf 139652607492186) (lf 11745452199) (lf 11745452199)) (node (lf 12396644407632502292496) (lf 8412724209487914467392) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 1007675) (lf 7305703368091958116372) (lf 1007675) (lf 1007675))) (node (node (lf 120409073868947) (lf 981884783385329718) (lf 120409073868947) (lf 120409073868947)) (node (lf 11585104751532957909018) (lf 9371972895929856196636) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 999920078253867162) (lf 891803993939427366) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 3375389) (lf 7305631313796454940698) (lf 3375389) (lf 3375389))) (node (node (lf 10625756967207516225552) (lf 123151745466379) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 175926222913568) (lf 9150422824656682041388) (lf 175926222913568) (lf 175926222913568)) (node (lf 1013431976714764496) (lf 96766150443016) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3260743) (lf 93469494558756) (lf 3260743) (lf 3260743)))) (node (node (node (lf 109960827576454) (lf 1105960) (lf 13154844740) (lf 109960827576454)) (node (lf 11745468587) (lf 123157516910646) (lf 11745468587) (lf 11745468587)) (node (lf 972891882211803272) (lf 9371846811632964010042) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 15973613744) (lf 96766418878476) (lf 15973613744) (lf 15973613744))) (node (node (lf 11879587985) (lf 1144000076319801372) (lf 11879587985) (lf 11879587985)) (node (lf 12953460909) (lf 1008892084880736284) (lf 12953460909) (lf 12953460909)) (node (lf 14698569875) (lf 8486484168583169130568) (lf 14698569875) (lf 14698569875)) (node (lf 140203773386943) (lf 114359142055956) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 10478164980977407000588) (lf 102260353220619) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12685107373) (lf 1144014369366392872) (lf 12685107373) (lf 12685107373)) (node (lf 1810589) (lf 6124985639985762959368) (lf 1810589) (lf 1810589)) (node (lf 3375401) (lf 8781415875692177211418) (lf 3375401) (lf 3375401))) (node (node (lf 2617548835) (lf 1117012562409111563) (lf 2617548835) (lf 2617548835)) (node (lf 6644392003) (lf 94563771973676) (lf 6644392003) (lf 6644392003)) (node (lf 1859747) (lf 8191246156226359771144) (lf 1859747) (lf 1859747)) (node (lf 3227993) (lf 104464611000356) (lf 3227993) (lf 3227993))))) (node (node (node (node (lf 1597575) (lf 3424613) (lf 936849888703545382) (lf 1597575)) (node (lf 55528357437477) (lf 1144050653250650123) (lf 55528357437477) (lf 55528357437477)) (node (lf 125907571875973) (lf 9371954890327439704108) (lf 125907571875973) (lf 125907571875973)) (node (lf 131407143526567) (lf 828744804203675660) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 95118293049477) (lf 1106006) (lf 7969885260326791331908) (lf 95118293049477)) (node (lf 97318390292645) (lf 125357211287616) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344827939109294114897932) (lf 8486511182484352008250) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 8121147495) (lf 8191029990041315360788) (lf 8121147495) (lf 8121147495))) (node (node (lf 10537312389) (lf 864785690750451723) (lf 10537312389) (lf 10537312389)) (node (lf 20669825044) (lf 7379562406379015110684) (lf 20669825044) (lf 20669825044)) (node (lf 103367511432038939215151126) (lf 1035947767908483158) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3260681) (lf 6494001593950499291158) (lf 3260681) (lf 3260681))) (node (node (lf 2214846491) (lf 1008911876090232843) (lf 2214846491) (lf 2214846491)) (node (lf 96114251527134608588390430) (lf 136347495530536) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 1008928926708908190) (lf 7010456377123196321800) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3473717) (lf 91270202834976) (lf 3473717) (lf 3473717)))) (node (node (node (lf 9463472261) (lf 3424633) (lf 118758396592166) (lf 9463472261)) (node (lf 30239321546787) (lf 12214255656) (lf 30239321546787) (lf 30239321546787)) (node (lf 1035941177349128326) (lf 8043681236124437119030) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 15973761194) (lf 6051252709085342334988) (lf 15973761194) (lf 15973761194))) (node (node (lf 1302667) (lf 16644137080) (lf 8191291228506517274698) (lf 1302667)) (node (lf 3288719399) (lf 16643981388) (lf 3288719399) (lf 3288719399)) (node (lf 13893198023) (lf 1116998268757835840) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 7231844334202947633172) (lf 2039929) (lf 2039929))) (node (node (lf 50031738707987) (lf 837769595309211702) (lf 50031738707987) (lf 50031738707987)) (node (lf 9076653869361651826838) (lf 1026906483659030556) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 104576584825608357357961290) (lf 9371972933313251541088) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3277077) (lf 7674737329858134196246) (lf 3277077) (lf 3277077))) (node (node (lf 14966579355) (lf 119855827861580) (lf 14966579355) (lf 14966579355)) (node (lf 7084410014100092207262) (lf 819749695282135084) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 12986944728738332016672) (lf 90169080578056) (lf 12986944728738332016672) (lf 12986944728738332016672)) (node (lf 3350935) (lf 122056528871456) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1237127) (lf 3408255) (lf 114361021104176) (lf 1237127)) (node (lf 26940786663433) (lf 11543429164) (lf 26940786663433) (lf 26940786663433)) (node (lf 119310502125765) (lf 864793388137316410) (lf 119310502125765) (lf 119310502125765)) (node (lf 1958063) (lf 7969741114352389636108) (lf 1958063) (lf 1958063))) (node (node (lf 3288473609) (lf 85770967367708) (lf 3288473609) (lf 3288473609)) (node (lf 16040452263) (lf 139653010145376) (lf 16040452263) (lf 16040452263)) (node (lf 15101206729) (lf 9150620994035402981440) (lf 15101206729) (lf 15101206729)) (node (lf 208915397443676) (lf 891813891221798932) (lf 208915397443676) (lf 208915397443676))) (node (node (lf 8043618171440365453450) (lf 1026920779927552054) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 105016045559963) (lf 864785690750451752) (lf 105016045559963) (lf 105016045559963)) (node (lf 1810525) (lf 104465953677374) (lf 1810525) (lf 1810525)) (node (lf 3522845) (lf 828752501724708890) (lf 3522845) (lf 3522845))) (node (node (lf 123708011454623) (lf 126452897726550) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115691389089) (lf 864785692227010604) (lf 106115691389089) (lf 106115691389089)) (node (lf 1013430876934635680) (lf 936849886690279432) (lf 1013430876934635680) (lf 1013430876934635680)) (node (lf 3457353) (lf 7453277329477995986980) (lf 3457353) (lf 3457353)))) (node (node (node (lf 221195) (lf 11543085067) (lf 13289062470) (lf 221195)) (node (lf 11745452195) (lf 139650191573046) (lf 11745452195) (lf 11745452195)) (node (lf 12175202411205714526218) (lf 1026922976333365306) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 974931) (lf 12349177868) (lf 974931) (lf 974931))) (node (node (lf 1543675923) (lf 105557411561483) (lf 1543675923) (lf 1543675923)) (node (lf 1466419) (lf 6862963500321660567580) (lf 1466419) (lf 1466419)) (node (lf 14832836805) (lf 123151745466444) (lf 14832836805) (lf 14832836805)) (node (lf 140203706269886) (lf 122055723565076) (lf 140203706269886) (lf 140203706269886))) (node (node (lf 103914654638235) (lf 1008908580172857402) (lf 103914654638235) (lf 103914654638235)) (node (lf 12684992669) (lf 1026922976333217832) (lf 12684992669) (lf 12684992669)) (node (lf 53332690001999) (lf 7674512142180183867400) (lf 53332690001999) (lf 53332690001999)) (node (lf 3244331) (lf 972878684917268506) (lf 3244331) (lf 3244331))) (node (node (lf 3422871587) (lf 1144034161448697946) (lf 3422871587) (lf 3422871587)) (node (lf 14161584323) (lf 1035922479140929580) (lf 14161584323) (lf 14161584323)) (node (lf 1603340847750594596) (lf 8191291192222633558024) (lf 1603340847750594596) (lf 1603340847750594596)) (node (lf 3440987) (lf 107763145932836) (lf 3440987) (lf 3440987)))))) (node (node (node (node (node (lf 286731) (lf 3211615) (lf 114360215797796) (lf 286731)) (node (lf 12013838499) (lf 1117015860944044043) (lf 12013838499) (lf 12013838499)) (node (lf 14161633475) (lf 1026915279752052780) (lf 14161633475) (lf 14161633475)) (node (lf 15369781444) (lf 8781650052977196253192) (lf 15369781444) (lf 15369781444))) (node (node (lf 1400971) (lf 12482723847) (lf 13960151120) (lf 1400971)) (node (lf 26941055131685) (lf 119859250413626) (lf 26941055131685) (lf 26941055131685)) (node (lf 59928820162635) (lf 1008908577555529786) (lf 59928820162635) (lf 59928820162635)) (node (lf 679987) (lf 108861046964236) (lf 679987) (lf 679987))) (node (node (lf 10134659219) (lf 119852807553035) (lf 10134659219) (lf 10134659219)) (node (lf 3959873587) (lf 8412490002516081475612) (lf 3959873587) (lf 3959873587)) (node (lf 120960776290452) (lf 1117012562409111628) (lf 120960776290452) (lf 120960776290452)) (node (lf 3260675) (lf 7305604289999667413014) (lf 3260675) (lf 3260675))) (node (node (lf 103914654638229) (lf 1116994970222805003) (lf 103914654638229) (lf 103914654638229)) (node (lf 35738356244511) (lf 981890277923356712) (lf 35738356244511) (lf 35738356244511)) (node (lf 69825364418639) (lf 6051207670890045292552) (lf 69825364418639) (lf 69825364418639)) (node (lf 3391789) (lf 7969876230037792391194) (lf 3391789) (lf 3391789)))) (node (node (node (lf 1597587) (lf 3457383) (lf 7305793449980110340134) (lf 1597587)) (node (lf 6778298373) (lf 105563585773596) (lf 6778298373) (lf 6778298373)) (node (lf 47834058006599) (lf 9372062976718496792620) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 6125012663782550487052) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 774704907278172292) (lf 14630871130) (lf 8191327254005001420868) (lf 774704907278172292)) (node (lf 103915728511141) (lf 13422477384) (lf 103915728511141) (lf 103915728511141)) (node (lf 7449747535) (lf 9371981919621785370682) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 828747003763834900) (lf 8523800631) (lf 8523800631))) (node (node (lf 10256777031044682629126) (lf 94563771711499) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512780695877238806) (lf 8043681221830785957916) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 66526963769417) (lf 1035953265466703958) (lf 66526963769417) (lf 66526963769417)) (node (lf 3260685) (lf 96767089967126) (lf 3260685) (lf 3260685))) (node (node (lf 4228112411) (lf 1116998268757737483) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117051) (lf 1008926169741606952) (lf 140200686117051) (lf 140200686117051)) (node (lf 1843297) (lf 7674566185375712411656) (lf 1843297) (lf 1843297)) (node (lf 3424567) (lf 936849888300892192) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074117765) (lf 3187075) (lf 7674737340853250474026) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 704552) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 48933703852103) (lf 1144014369366573110) (lf 48933703852103) (lf 48933703852103)) (node (lf 7315693613) (lf 7305631306099873546252) (lf 7315693613) (lf 7315693613))) (node (node (lf 1695879) (lf 774704906874748956) (lf 8191327260602071187536) (lf 1695879)) (node (lf 4228243495) (lf 15435874390) (lf 4228243495) (lf 4228243495)) (node (lf 16040845519) (lf 1035933474257289280) (lf 16040845519) (lf 16040845519)) (node (lf 136905775325369) (lf 6272640663966070390804) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 102815008792731) (lf 900819990092513334) (lf 102815008792731) (lf 102815008792731)) (node (lf 136352328261814) (lf 8486484144393913319452) (lf 136352328261814) (lf 136352328261814)) (node (lf 122610379350219) (lf 747674512212148236) (lf 122610379350219) (lf 122610379350219)) (node (lf 3293463) (lf 118757322850326) (lf 3293463) (lf 3293463))) (node (node (lf 35736342749213) (lf 136347495530507) (lf 35736342749213) (lf 35736342749213)) (node (lf 9371806279240076607646) (lf 7379535393577343860780) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 123710025179345) (lf 7969741112153366380552) (lf 123710025179345) (lf 123710025179345)) (node (lf 3506497) (lf 7453232293481722200100) (lf 3506497) (lf 3506497)))) (node (node (node (lf 9740061023700435124228) (lf 85770966892555) (lf 999903583229689918) (lf 9740061023700435124228)) (node (lf 1400875) (lf 136350985551916) (lf 1400875) (lf 1400875)) (node (lf 119310502109321) (lf 9150449853951027707962) (lf 119310502109321) (lf 119310502109321)) (node (lf 17114718439) (lf 7453250294686092181516) (lf 17114718439) (lf 17114718439))) (node (node (lf 9731940489) (lf 1008892084880637963) (lf 9731940489) (lf 9731940489)) (node (lf 35737416605737) (lf 139654620758136) (lf 35737416605737) (lf 35737416605737)) (node (lf 6107619411) (lf 1008916274136842312) (lf 6107619411) (lf 6107619411)) (node (lf 14093884496544902529118) (lf 7453376399873705295892) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 15944730714125) (lf 1144014369366392843) (lf 15944730714125) (lf 15944730714125)) (node (lf 102816351084699) (lf 1116987273641295912) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510321693) (lf 5460866824533992112136) (lf 6510321693) (lf 6510321693)) (node (lf 3293473) (lf 7305658335394219212826) (lf 3293473) (lf 3293473))) (node (node (lf 864779649745649808) (lf 139647305891926) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 869299194305118384) (lf 9150449846254446313516) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 1876195) (lf 104462731952136) (lf 1876195) (lf 1876195)) (node (lf 3457357) (lf 909828290805055524) (lf 3457357) (lf 3457357))))) (node (node (node (node (lf 1106053) (lf 3408225) (lf 8781650068370359042084) (lf 1106053)) (node (lf 15235080355) (lf 1117018059967332363) (lf 15235080355) (lf 15235080355)) (node (lf 55530505183301) (lf 8412697176895033917484) (lf 55530505183301) (lf 55530505183301)) (node (lf 1892455) (lf 6124985642184786214924) (lf 1892455) (lf 1892455))) (node (node (lf 42334217674757) (lf 12886007872) (lf 15973417070) (lf 42334217674757)) (node (lf 59926403964941) (lf 136351925076026) (lf 59926403964941) (lf 59926403964941)) (node (lf 59928551710733) (lf 1144016568389910586) (lf 59928551710733) (lf 59928551710733)) (node (lf 2023603) (lf 118756651761676) (lf 2023603) (lf 2023603))) (node (node (lf 10403111059) (lf 136348502523944) (lf 10403111059) (lf 10403111059)) (node (lf 12550824099) (lf 8043600157037493141532) (lf 12550824099) (lf 12550824099)) (node (lf 52232775721031) (lf 1117015860944044108) (lf 52232775721031) (lf 52232775721031)) (node (lf 3416479) (lf 828750302432985110) (lf 3416479) (lf 3416479))) (node (node (lf 6936696433977169445004) (lf 1144016569262653498) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 69823350956087) (lf 1144019866924613672) (lf 69823350956087) (lf 69823350956087)) (node (lf 140202833862875) (lf 7305586267904576503816) (lf 140202833862875) (lf 140202833862875)) (node (lf 3522861) (lf 114359544709146) (lf 3522861) (lf 3522861)))) (node (node (node (lf 1409359877) (lf 3342703) (lf 7674737338654227218470) (lf 1409359877)) (node (lf 94569074278532) (lf 119857237147676) (lf 94569074278532) (lf 94569074278532)) (node (lf 98530627489893313900199942) (lf 8486340043499488362550) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1108016365720617126) (lf 7231817308207136849932) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 385035) (lf 15301927012) (lf 111063962566726) (lf 385035)) (node (lf 846773498580123812) (lf 126457259802696) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 6375989319) (lf 8043681241621995257920) (lf 6375989319) (lf 6375989319)) (node (lf 17114800375) (lf 7674539170375017906196) (lf 17114800375) (lf 17114800375))) (node (node (lf 86871553228934) (lf 1008900880973791243) (lf 86871553228934) (lf 86871553228934)) (node (lf 105015777091735) (lf 981870486714155036) (lf 105015777091735) (lf 105015777091735)) (node (lf 16711950553) (lf 8412724223781565628506) (lf 16711950553) (lf 16711950553)) (node (lf 3211535) (lf 972878684648833046) (lf 3211535) (lf 3211535))) (node (node (lf 6375858207) (lf 981894675969933319) (lf 6375858207) (lf 6375858207)) (node (lf 105015911309487) (lf 1026943867054456872) (lf 105015911309487) (lf 105015911309487)) (node (lf 53332690018385) (lf 828752500516749320) (lf 53332690018385) (lf 53332690018385)) (node (lf 3440955) (lf 7969876233336327274528) (lf 3440955) (lf 3440955)))) (node (node (node (lf 13221798021) (lf 3416479) (lf 936849889374634032) (lf 13221798021)) (node (lf 819750800901554310) (lf 15435874344) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 44535120437257) (lf 8412697182392592056374) (lf 44535120437257) (lf 44535120437257)) (node (lf 69826438291503) (lf 828752500785184780) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 7600842271574581133446) (lf 837755296490422283) (lf 130856380121176) (lf 7600842271574581133446)) (node (lf 11879702695) (lf 125358956118106) (lf 11879702695) (lf 11879702695)) (node (lf 53331750395921) (lf 8412697187890150195264) (lf 53331750395921) (lf 53331750395921)) (node (lf 16711876792) (lf 7969741118750436147220) (lf 16711876792) (lf 16711876792))) (node (node (lf 120409073885339) (lf 100064618528822) (lf 120409073885339) (lf 120409073885339)) (node (lf 1531963) (lf 8486511165991677591580) (lf 1531963) (lf 1531963)) (node (lf 122610245001371) (lf 972865488697360416) (lf 122610245001371) (lf 122610245001371)) (node (lf 3244315) (lf 828750302701420570) (lf 3244315) (lf 3244315))) (node (node (lf 10625612834976808796176) (lf 119855827861590) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 175926223028256) (lf 8264979109117012951084) (lf 175926223028256) (lf 175926223028256)) (node (lf 123709890961569) (lf 7305703361494888349704) (lf 123709890961569) (lf 123709890961569)) (node (lf 3162439) (lf 828755800930730020) (lf 3162439) (lf 3162439)))) (node (node (node (lf 900799099506311300) (lf 10470088732) (lf 936856486981271620) (lf 900799099506311300)) (node (lf 10994466657705893576714) (lf 109963377180726) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 936859236700815496) (lf 8043681238323460374586) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 1949904) (lf 828759097855049740) (lf 1949904) (lf 1949904))) (node (node (lf 10805715081) (lf 1116978478555529244) (lf 10805715081) (lf 10805715081)) (node (lf 11879702701) (lf 864776894657396764) (lf 11879702701) (lf 11879702701)) (node (lf 1728707) (lf 1117002666804428872) (lf 1728707) (lf 1728707)) (node (lf 140204310388959) (lf 108861583835156) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 51129505521677) (lf 102259682131979) (lf 51129505521677) (lf 51129505521677)) (node (lf 846779546229620890) (lf 100060658843688) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 14832853149) (lf 5534689829625983565832) (lf 14832853149) (lf 14832853149)) (node (lf 3260711) (lf 7305676349792728727578) (lf 3260711) (lf 3260711))) (node (node (lf 1008911880453079184) (lf 1035947770123173978) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 869298094524989600) (lf 8265042159511796252716) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15504007363) (lf 107761266884616) (lf 15504007363) (lf 15504007363)) (node (lf 3359063) (lf 1071957877390688292) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1597573) (lf 3539297) (lf 7969786164642314584102) (lf 1597573)) (node (lf 2751766563) (lf 1117019160485757030) (lf 2751766563) (lf 2751766563)) (node (lf 15369543875) (lf 8412724198492798189612) (lf 15369543875) (lf 15369543875)) (node (lf 13208400242012121219142) (lf 81373255860236) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 81000834017446539126980612) (lf 13422911560) (lf 114361960628286) (lf 81000834017446539126980612)) (node (lf 11068532859376786292772) (lf 12885606464) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 59928820162573) (lf 9150566947541339553850) (lf 59928820162573) (lf 59928820162573)) (node (lf 135255098540210) (lf 5903633724897170210836) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1946329107) (lf 819749693805658123) (lf 1946329107) (lf 1946329107)) (node (lf 20669939748) (lf 8043618171436002656284) (lf 20669939748) (lf 20669939748)) (node (lf 52232641372183) (lf 1144050653250650188) (lf 52232641372183) (lf 52232641372183)) (node (lf 3178761) (lf 6493992586751244533782) (lf 3178761) (lf 3178761))) (node (node (lf 8117414155484147122316) (lf 105558888153099) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 69823216672815) (lf 119852807847976) (lf 69823216672815) (lf 69823216672815)) (node (lf 140202699612367) (lf 5903651732698609958920) (lf 140202699612367) (lf 140202699612367)) (node (lf 3375413) (lf 8191093047033168429088) (lf 3375413) (lf 3375413)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 7969930279830390702118) (lf 2483134469)) (node (lf 1026915284114751620) (lf 136349911810076) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 8486430125394151096454) (lf 8412580088802280210486) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040681643) (lf 7969687071156861091852) (lf 16040681643) (lf 16040681643))) (node (node (lf 1302673) (lf 16643981319) (lf 118760544075846) (lf 1302673)) (node (lf 846773498580074636) (lf 14630469708) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 14027448519) (lf 1008911876090331200) (lf 14027448519) (lf 14027448519)) (node (lf 17114783927) (lf 6125039689778361270292) (lf 17114783927) (lf 17114783927))) (node (node (lf 1269787) (lf 1116987274916986924) (lf 1269787) (lf 1269787)) (node (lf 9076653869361651925158) (lf 1144000075715411996) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1794139) (lf 9150612001129799385178) (lf 1794139) (lf 1794139)) (node (lf 3178773) (lf 8191210135125922136086) (lf 3178773) (lf 3178773))) (node (node (lf 14966595743) (lf 9060401228) (lf 14966595743) (lf 14966595743)) (node (lf 140200551866527) (lf 1144040757645852712) (lf 140200551866527) (lf 140200551866527)) (node (lf 12986944728738600517712) (lf 7674584199774221926408) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277119) (lf 114359947362336) (lf 3277119) (lf 3277119)))) (node (node (node (lf 319495) (lf 3539325) (lf 7969876242132420296752) (lf 319495)) (node (lf 8486322024707295297670) (lf 105564659515436) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12101460469257547055112) (lf 9371972910223507357750) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1958119) (lf 90169349013516) (lf 1958119) (lf 1958119))) (node (node (lf 3288473613) (lf 85770967285788) (lf 3288473613) (lf 3288473613)) (node (lf 12819226795) (lf 125359358771296) (lf 12819226795) (lf 12819226795)) (node (lf 123709085573321) (lf 9150593972437638709312) (lf 123709085573321) (lf 123709085573321)) (node (lf 1007725) (lf 96766955749396) (lf 1007725) (lf 1007725))) (node (node (lf 6862900449933387776138) (lf 981884780365135883) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 11585104751532957843482) (lf 9371981903129110954012) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 999920078253801626) (lf 936839990213214246) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3391773) (lf 7674566195271317061658) (lf 3391773) (lf 3391773))) (node (node (lf 10625756967207516209168) (lf 125353386082390) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 106115691421881) (lf 9371783753541599313964) (lf 106115691421881) (lf 106115691421881)) (node (lf 1013431976714764448) (lf 855785093397463048) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3342663) (lf 828759099465662500) (lf 3342663) (lf 3342663)))) (node (node (node (lf 109960827576452) (lf 327691) (lf 936857586492899398) (lf 109960827576452)) (node (lf 102815948431523) (lf 125356540198966) (lf 102815948431523) (lf 102815948431523)) (node (lf 1663051) (lf 102260353368122) (lf 1663051) (lf 1663051)) (node (lf 1704112) (lf 891813890684928012) (lf 1704112) (lf 1704112))) (node (node (lf 14027071633) (lf 1144000076588236828) (lf 14027071633) (lf 14027071633)) (node (lf 11879686289) (lf 1026906483658653724) (lf 11879686289) (lf 11879686289)) (node (lf 14832836819) (lf 9150566955237920948296) (lf 14832836819) (lf 14832836819)) (node (lf 140204243271902) (lf 8191327227616722354196) (lf 140204243271902) (lf 140204243271902))) (node (node (lf 10478164982626875768844) (lf 102263910219834) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 12685107357) (lf 864793387331960872) (lf 12685107357) (lf 12685107357)) (node (lf 1826911) (lf 828743704423596040) (lf 1826911) (lf 1826911)) (node (lf 3408169) (lf 7305703371390492999706) (lf 3408169) (lf 3408169))) (node (node (lf 2885984291) (lf 1117012563684425818) (lf 2885984291) (lf 2885984291)) (node (lf 97322144410151951708749891) (lf 981879282807177260) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 1876069) (lf 108860778528776) (lf 1876069) (lf 1876069)) (node (lf 3342681) (lf 7305793448880598712356) (lf 3342681) (lf 3342681))))) (node (node (node (node (lf 1204363) (lf 3457381) (lf 972878685722574886) (lf 1204363)) (node (lf 2751766533) (lf 10469310492) (lf 2751766533) (lf 2751766533)) (node (lf 15369543813) (lf 8486529189186280128556) (lf 15369543813) (lf 15369543813)) (node (lf 127008828350631) (lf 7305586270103599759372) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 6346382602072256233604) (lf 704523) (lf 108864805060676) (lf 6346382602072256233604)) (node (lf 103915728511147) (lf 126456722931776) (lf 103915728511147) (lf 103915728511147)) (node (lf 1695823) (lf 9150593969139103825978) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 82473304375316) (lf 8121147479) (lf 8121147479))) (node (node (lf 85771907383428) (lf 900814492534374444) (lf 85771907383428) (lf 85771907383428)) (node (lf 1499191) (lf 864776895462899740) (lf 1499191) (lf 1499191)) (node (lf 1777753) (lf 1117012562409111638) (lf 1777753) (lf 1777753)) (node (lf 3293449) (lf 828753600967917590) (lf 3293449) (lf 3293449))) (node (node (lf 2214846487) (lf 1026926274868150279) (lf 2214846487) (lf 2214846487)) (node (lf 96114251522628260181950494) (lf 139646433067048) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 1144037465621479582) (lf 7305604282303086018568) (lf 1144037465621479582) (lf 1144037465621479582)) (node (lf 3506485) (lf 828759099197227040) (lf 3506485) (lf 3506485)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 122056931524646) (lf 10000343173)) (node (lf 30239724216359) (lf 12482723880) (lf 30239724216359) (lf 30239724216359)) (node (lf 1646665) (lf 981884780365316150) (lf 1646665) (lf 1646665)) (node (lf 15973564586) (lf 6125039685380314759180) (lf 15973564586) (lf 15973564586))) (node (node (lf 1433739) (lf 17046757502) (lf 114362765934666) (lf 1433739)) (node (lf 4228259887) (lf 17046683724) (lf 4228259887) (lf 4228259887)) (node (lf 14966972619) (lf 1144019866924712000) (lf 14966972619) (lf 14966972619)) (node (lf 206716307161176) (lf 7305631310497920057364) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 85231410240267290920763402) (lf 837769590141796363) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 9076653868811560468630) (lf 1035913683047989276) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608357357961242) (lf 9372063005305799114848) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3162391) (lf 8191246163922941165590) (lf 3162391) (lf 3162391))) (node (node (lf 12819095703) (lf 119852807847947) (lf 12819095703) (lf 12819095703)) (node (lf 9371810785588751548590) (lf 8043600165833586163756) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 12986944727638820388896) (lf 828753600028393480) (lf 12986944727638820388896) (lf 12986944727638820388896)) (node (lf 3375425) (lf 130852622024736) (lf 3375425) (lf 3375425)))) (node (node (node (lf 1368199) (lf 3441023) (lf 118759067680816) (lf 1368199)) (node (lf 26940786647049) (lf 119858310889516) (lf 26940786647049) (lf 26940786647049)) (node (lf 119311039013063) (lf 8043645209526441345082) (lf 119311039013063) (lf 119311039013063)) (node (lf 17114718439) (lf 91268860657676) (lf 17114718439) (lf 17114718439))) (node (node (lf 5435957257) (lf 85767678558219) (lf 5435957257) (lf 5435957257)) (node (lf 16040583343) (lf 136354743648356) (lf 16040583343) (lf 16040583343)) (node (lf 14027399313) (lf 9371981922920320254016) (lf 14027399313) (lf 14027399313)) (node (lf 1810621) (lf 936849887495585812) (lf 1810621) (lf 1810621))) (node (node (lf 8043618172539877081226) (lf 1035927978913873974) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 103916399648923) (lf 94563100622888) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321755) (lf 108864000188486) (lf 6510321755) (lf 6510321755)) (node (lf 3178785) (lf 7305649328194964455450) (lf 3178785) (lf 3178785))) (node (node (lf 106113677893777) (lf 136348502523990) (lf 106113677893777) (lf 106113677893777)) (node (lf 106115691323553) (lf 8043645201829859950636) (lf 106115691323553) (lf 106115691323553)) (node (lf 1859683) (lf 972878683709308936) (lf 1859683) (lf 1859683)) (node (lf 3490121) (lf 7969786163542802956324) (lf 3490121) (lf 3490121)))) (node (node (node (lf 352267) (lf 11543863340) (lf 972888582535184458) (lf 352267)) (node (lf 12550791339) (lf 105565599039546) (lf 12550791339) (lf 12550791339)) (node (lf 12175256455500754599946) (lf 1035930175722324026) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 974899) (lf 7305766414088694906892) (lf 974899) (lf 974899))) (node (node (lf 1812111379) (lf 109960223064104) (lf 1812111379) (lf 1812111379)) (node (lf 450611) (lf 7379472334386467536924) (lf 450611) (lf 450611)) (node (lf 14832836757) (lf 126450683002956) (lf 14832836757) (lf 14832836757)) (node (lf 3162371) (lf 5903651740395191353366) (lf 3162371) (lf 3162371))) (node (node (lf 86322065875085) (lf 1008908580441292858) (lf 86322065875085) (lf 86322065875085)) (node (lf 864795044787617948) (lf 1116994970222805032) (lf 864795044787617948) (lf 864795044787617948)) (node (lf 69825498701911) (lf 7969660047360073564168) (lf 69825498701911) (lf 69825498701911)) (node (lf 3260715) (lf 999900282681540634) (lf 3260715) (lf 3260715))) (node (node (lf 6644097059) (lf 1026943867054456839) (lf 6644097059) (lf 6644097059)) (node (lf 15235326147) (lf 1116987273641558060) (lf 15235326147) (lf 15235326147)) (node (lf 1603336999258325028) (lf 114358336749576) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3473755) (lf 7674737337554715590692) (lf 3473755) (lf 3473755)))))))
set_option maxRecDepth 524288 in
private def p29651 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f3c38b470181621c043964249849202c28cac2c123291f8642487e0a467021c16680ce85ef0bdc06751b1816246c409351cd834e01f48e640038642000a8e6c10306424732918c02d012d48be2e984e2a45b1b941cf522b80a6049a914c3c905f5489e1c181cea44b1cb405842398472091a41ac84f106a1a228dbc38916d546be025811ea343014c12d803100cd1d1e17a83ea8e3f169c271400981b6097415e800380a61c7c4058771048a002400191a08e3f014c38f8747236d09268d78248a4471b941ce47b790561eda8d1c0b123460752397c00d01621cbc3815221820e487a098c05d0261487e02e81c1025d487610282b2825b041c09647d78f7a1f5a90dd1e7243345d48ec5217840a08ba90ac2d30cdd484e8f883d4a42303ac17d520fa39e073a8d6c2032359483609c8acea4171c6c392520982060492903c55f09ce15e429f52058af234f28c7c05f231d480e0dd82d10785480617383d4a3ff0e241e651fd835a06ac8bc835523f721743d6c84f0f5947e602980db033e073c09291f78e861d8a3bfc82b0efd47d60dd82db0785460602d803f230144b68f3830122ed1fb602d803f22591e0617a822e8e571fb43de872a886b018425b83f908691ca63c0880b0e5147ce07582a905f547c641e87c2a3df202c38451ed859e093a8f5c6c123d31b7441d884f1099463e167918e902320442dc51e78d361b028f2c85d0ff7213c3fd51e38d421b028f0c64b0ce1477e2dc88110d8520f641f883c8e6b1cd405851dd89ba17728edc301063145861e687aba2c21eaa375c6a50afe1baa8ecc301062d1c3e38786dca3af0c1c1c8835490b3216c42c9178a3ab0c041aa87ab10b620e436051d38976033a8ddc0e7237547460798676825b01740df812ca3970c048e5477b84de02c4397877a8edb20dc3b651cf8ec61c6e41b871a8267017409951c380ae09748e151cd80aa02c48d8812aa3970c5c8aa8354a393216c3d551c781960f1a8e2c3170f2745d436040a38106028a176c77b0f260bb28e1c02f00cd1c8e42487228f231e4417651998e2a1baa40cc689233220628d7d1af0ed947060f183eea37f06740b280b1012a1cb44238720a37b035c14882eca377020c01e809e8e631cc405847d3906e1f4a8dcc1030f2946de033800102491e4e4248792a36b02248d9c4b5019d1e563ca80b08e8720dc3a151b18e8646be41b87308f2b1ccc88c81248e171c2c3ca473f908e1cfa8c9c0670162464c38b51ad85b6017c196824ea35720ac3a8519d8442348a050c08301411dae8ce876aa353069409251a7908e1daa3a6c8490e991f3e42387ce8e5f212439751a58ebe07428d1d1930ebd056e042815a8edf02dc17d406d81ce01b23a2c74510561dba8d0c12500ce467e39f919d908e1c5a8cdc7610e73212439c519990b620ca096c32f025908e63b880b10e161cd2118c231002a08e28cbc46700e546560fd82448f2302c43c89193908e1cb28c8c0b701720f1a8c7c203049d01ce02d8072a31b15dc2ec518b8d3e302a8c4d0e70d7d461e03083f90871461600b8029045d11960218464a3071ba438ac8590e2a212e42586dca30303bc036415f810a057a874c4c30b490f0634d90e8877f0f0406483bea2ff032c1e147a98cbe1be2389c7130f5145568aa87aaa2fb08341078696a2f714c436451798d3645628a3d1470f5545de18c917590761e664278798a2e720ec3615171a2a216da388c83d0e221f0c1e6516f85c20f32380c7010fd6134a8b6c6b306821b2a8b5c6a90856146a8b4c4c90ce5459e0e183c322cb03342d151638d660d0436651618e2a1efa119c205008e08ca8afc6a70dd545763df87a390b61e8a8adc1cb079d456636886ea8f371e6c1e787110f85455e42c915590b61e5a8a9c31922231b74888879aa2a31324337514f84820c8a3fcc7f910b61d528a6c6af0df1452e40088150f65452642d87f8a28f216c41c514581ea0bea3f7c85b0fdd450e41f879aa2830fac89fc2f905e2033a89ec37b0dc144ee16b8282a2731afc2db8811907a20fc40851378d4e0e3c1915135840e08141b75133840a0a8c1415131874e0daa897c05b225b03c4036512b86f20dcc5e450fb880243ea894c107023d449e08f8025046944961ba836ea24702dc05d859ca2430de4370511f8176032c0f4511d888e37da88dc061086944664158744a22f0304063802aa22b180c889c6dd103a444641f8850a21f081c1048696a21b018425e8434a2171abc2cd510980c21b24358843ca20f19bc33b82d3220b131c06751038972440a77bcef71d3a144c7765103836e1672880c0ef100b016c036406f81de016c233806e83e3211c40241ed816a030c0f641eb83e202dc0f550ff8a661b3a87ec05b01e201c287dc089097a121287cc5d10dc143de2e186e0a1eb02241fd90f48b3f12dc030845b07f210da2cdc59f0196166a232c05b01e6119403750f5896a121286ec6dd079a213442787c08e1f2144388879b109a1c3c41d90dca1e70df437050f184160a0a877c6c10bfa20ec40dc84f103543b636e878b1062214a875c55f0a7d43a636086e921cf20e4872c85b10b1438e0898158a1c31a8436150df89de13c401550dd8d86436e33f8316a1b31b54183838306a5435e10582d504ad43562af86d30af2139c29e50d38a42133422ac42b08a9) (ReplayFast.packedGroup 6 0x1b82976c665019d07868f883ce83b707840ed80cea5d70e041e752e9a3921d52973c27b0c794b9636e86790d854b8e2f38608a5c31b54425830123920d6296fc27b06d14b7632c866ea5b70e9c96b52d985ea19ca96bc6590df14b561808358a5a747a436152d180fa01ec967c1cb02e54b3690387fd259720f436152c98972138406752c7810603a406752c5802608ba7c2c3f908ba446a79bc04901413c2e78581a51e6d3c2e7858f05035a3e12785c1ab034e06bc7854f378352069c79b47d18e461f42961c03500aa035496088490e7e1c82960c16b01254afe2f6863a8e5b15cc0cc443180661114218872d00d1415e222844b20ad4af62a690e2a4ff024c93f81d0a5771a5c887802b0bd208da95cc1ab0642049204bc0d90072124c04b52b782ae056c0898552a56b0124051446988d201d2904c5f524114ace29b859ca56312e42d152af8aea1b82956c6b70ded4aae20284030d2d062e0c580a0a55319b431f52a78aea0652952c37d05f50bb619082ec8ed707d48d0876b04894a8e38b84a50f954a86012811ea53f0f84370515da2ba0f3294ec04501454a6e33486f6a34b1cfc8d252998bce181a94bc6590c7d4a1e1e183c506ee4a1a94ac2d305f54a4e2f08600a523033427150f981ea43e4271528f801e0282946c1c307794a2e02280a0a20b03ac0239104a51306d40f3528786120dba1d2c3a5019d4a1616881c30f9d441615480a28ed3070c882422983ee09bc3b48228a5070fc421752818cb6033a93fc7230ec149f6261843ca20b0b7c882527b898610ea93cc5e70c8149de39d87248e731ce408c5275a39e0742939c3f924e3130c88d4729805a034c394526f86020d4a936c2890e5149ae2108029046949a618b87990f820f32933c7450495499615686e0a4c708dc930c0290841497e0b0811ea4bb0fe421e525b803608ba92cc0470141495e8878236a4ab13141fc8436a4a70c7c1a15251896e10f2927c4dd0ced493637a82df0789492e8898600a47b03a40515195804a08da176d1950e8a46a215dc2bb05d948c621f84e2a45703b4050522581da028a8fec045014d1ca6049872904dd1df615d877ca3af1b743e483ce87fb0ffc1fe8696a33f019c8cf91a8a3ab0c8c8e6c7a30f2d472e15d82870efb07dc176c2ed04dd1da63b4877ca37f00fc4025199909a457e40985b6a24f03dc271511d8fd22132875c70d2286476219ec43f0a690cd619a868f067908e602b82388493015c124485b8da2466242bc6a123a9215606a91be90a706948fe4271858609c2428c2c723990f0636883c0909f012c8934849833e48f2423c19f245500260cf8008907f01ec91848378daa472a419c6d523ad20c6025822e905f1b448af482d88a64472033c05300cd01a6029806880d7014c03545458da615122a0c6d30a8114f6369853c827f01f409f424580ae091204bc07b012d09be03f826e828301f40a0414580fa0512218c0590861024e03d809288fb020423e442f80b210ba219c0590865050e03e81428497015c125424780ae091a095c0550255049e02a812682530154094412580aa049204ac07b012911fe040847e8dcf1b4437343538daa0d4a2a1c6d30a8514fe369853e90571b4c87543598daa0d621abc6d506ad0d5636a83548dd31b4437446ed8da21bb23f9c83f0fe51f6e41f87da8f4f20fc3d3481d907e207240ac84f10651f9642787e48f0f213c3c34757909e1d5a382c8370e091fd641b87f48ed320dc3b4473b906e1cea3e5c84724491bfe42386fe8f931f2c3e447b58f961ed23d0c7cb0f411e3e3e5878e8ef31f2c3bc475d8f961d72409c8151025200640a88008fd320543f447df902a1f7a3adc8150eb50fde41883f6904f20c441347e790621f9a3eec8310fb9207e418881e8d13216c344482590b620923dec7bd105d1fde3de87f69017202c4164809905620223b2c82b0ec91c0e42487028dbb215c36e484d90aa1b72419c84d0db91f3642986dc8e1b214436e468990661a221fbc7cd07ed0036386800c8e131c2400647078e0e0032382c70500191c0e381800c8dff1bfc006520f81b6014c907519580ae46528d4c10300aa46a2921c19d248547b602f91eca40f1b4c90346eb8da21baa924c6b122f544ee043913aa267021c899448581121212053c083014d093e02f824e84af017c12b425380be094a128c05f04a1095602f82548507021c14150f1810e43c221bc061086d04d602e813480eb016c03a409f8106027a052c083014904be02e812e80e3016c03850e3810a438a0acc08502b1055e042815682bb02140ae443980c210e221dc0610875491e35886c8a21b10048865245808243f2037c04300dd435e02f90d6a41f483c033524380fa03fc0b1813ea41317cc01551f78f3a1e2e418878aa38703748e1435186f20aba0c8c1b30265063e0c886df031d09c603f81a706a209c409f5103834e1fac8fb81ce8fd7069c02b832124111d462e5910289ab1fac26a443d80c210f2138c75104e149062e481b70b4548fe1ba836c8eff196437e47518efe1d423dcc80b0f7147be34686fa8e97211c3a54771801a47bc3b8523d81fa049291dc085037a1f3a91cc109005548de05b80bb0b491cce25c867281631ccc058406d807a016c0365235808244ba3e7c0f90972033a03bc04300ed1cf6415873c8e5b)) (q (ReplayFast.packedGroup 6 0x1b1249bc1812671246e319869691ef04bc19f48f386e64d1a3fcc83b103617ea0b9c7f902e523b635786c891c70dcc37048db8cbe1ad437b48d18c921262450c645114122b6238925108e900fe01f8072914f1adc1d486fa9143103c2fd4873836a4d62436d29d03251b362f39279265e18ea2adc5e50c0d12762f382750c79107632480910f9a1f9c24e4415882a1074015426d8c8e0874173829a84d70e3c1e7413d8092029a09dc241204504d6386808fa2860c5a046c40b0a110046008808d1312250448d8983026a25fc4bb808f107620543688ea9131d04d6008801f1236020c4e288d112e2024473e408f8abe3a5c4bd408d803e21ca010c7ef0a3900460088021003e095c29786cc804300444e28135003e24dc4798083010a27240488e97114227da008c1350ab6007c4e48e9713ee24dc4368089010601e400880870042021493c8a11046e08947ae8e4f1fce3f3c09d813d011e0234135826d1c59228609c8e2a8f531ad43d4488d843a180a2adc8a1003e156c4468577114e233445648a7811202142b78556911b007c44688a7119b1abc36548a7803e030405f80bd078e168c45348c38d621b2a453d0670722230a2adc88d003e030405f80bd010a156c2ce88a70d5e0f1c4568f7f20ce0e449ca813911ed22b645689eb0afe27f2456c5790b062832453c01f0d95156e00f86cb018202f404480850d1a1abc2d1855a911b04d400f887312c921fe9ae85b890e71b2c12bc089010e1a2c3204135803e21fc12b8873026a233474b89590272020c042894d1c5504d609a801f10fe095c439888d114e02fc0418087004202142b18139060e1b547b58e2b1e060a3c36e87b506aa0c841278f64911b3a5c471888d0d421b5446d856123d521ce4e288ac84af095c439488d8112021c4464873910a21ca446c64724f223b212bc87f0daa159c12b895d10963a5c8a489590272481c4a9425790fe159c36a888d0c8e205441d86dd0f6a0c1c74b825706aa04e4870852313a1095e74b838104ae04e44dd425787023a5c12b89bba72a169c06080bd0b3a1dfa12bc39107023a5c09a887f0ace1b544468647109645242d380c1017e02f40418021010a481c4f3859d0df61ad412b8e19012226ea446c6a10ace1b540448087111a205441d86c30a4649e44ed488d8c9222329d3c64b0dd13ae632b8670929b02444a64e119d723a9c0b28e109b3315ac6cc53a586324e8e3d088450d854e862968504a73f207c3ce539d86f2020c04382f505654e6617f8318938b0dec0418085138925de870852312ed260e04480870c8e49e44c1473590161cd2453ce97114d383675a81651c1938b623c847b0e5d386670c8e27064238b26cec79923b1007e00f83489b330224042858f0aad27162b981e30329223604480870c8e271200fc01f110b0dec957401f817e00841278135273a21cc4428e97003e004408f80b3100a02f44468879114e04e445093a11b324e7c6ce852f03d24e629d0c0851e194e7e0598011100a030401180851b3236747b4851322123d9a6cec32104b620da6ccc083010a36646b4832102d636741ee8d96a73b21cc74b801f0022047c05f8021049e04d4442939d11193a5e04480850ada4e6a705ce951c16059474b539d860e0214453831902721e5c74a8ea323920c841aa52a781060214953539b89da156209ac0bd003e04d29ccc083010a3d34751816b1c4d4e5e3e6881f0bf54e564fe839112b14e4e008802104694e46192938f0d81271693c89c49d771b5440a4ea98112021c94b4e139c263aa2721c6a12721384e7098ebb02ce390a754cea91ea14e4619286c3271f1c4c422495d8112021c323895ca4170c048a9483f805a01a4905883e92bb49e44ae51cd8d420c1c18c91cd06494e360b581631c694e2e32c86729d533aa40b58e2c9c27058c0b28e12a7130b541058250a70f0b3c9c342118422084c34b5387840609429c2d22506fa02829c1c0f507ca0bea9c0c10323614dfe04084ab0f9537f62d885b51bf94df607582a101454dee35186e8a6f303d49bbc1b5019d4dd687a84fd0aa94dce07a81b7019d4dc6262843aa6df0b3414e936d840a0a0a42cc85910714dae8f490e0a6d3479429f5367890a190a9b2c3430d994d8e0d28103027d4d8616882faa6bf0a248e1920b01254d76409884ca6b7172c2715359810e0b5c067535785b6093a8d8c05523614d56027802aa6a71ae434b53518372043c09a532b897a4caa9a7c1bb06ca0b5c1de534d8702099c1b4534b81d6028a9a4d1430f854d1e1d0830906d14d161f792850bb94d0e2f085fca683204c430533f8ae21b8299ec5710a094cee35986caa67304240ab533787021baa99ac5e725fd4cce16b83c4a66313b4282532f85b244ca996c52f26414cae2008436a6531b243458608a64f0bfc3d08316a64b15ec991c55f0b714c862b684ed0a0d4c7e2c18544a63b13b4285531b87120d5a98cc14f032d4c5e2bf85230b714c5698593138f5e450c8ed531184f64492987c3770dc14c362f3863aa61701f403f92d4a613078c1f4530787020daa982c56f26014c0e40785b6a603053c2aa52ff8832181a97ec69b0d8620e487286e70c9619ba97dc57b0a814be63438358a5ef1a6c36152f5823a142a979c5eb0bd200aa968c56725a14bc6276855285ef0bbc17b52ef86ea) (ReplayFast.packedGroup 6 0x4f1c2e0935d102e11049d744d58f9613529d7c50100b637ba40bc5c1102d4e8e0a7830906d5393e35b8e4ea6bb1704502c05b00c237da2e0c62f0b821114297851f276917069e3862f140a170428f8019001e14bc44e88b90d3e1b8408f83772163222484ed3a323b5281628090ac940749d48d0462fa6ba28149d790b1213a18bc50150b180b64f3c701509d8856274a502d35d00c2016c50293cf1be52816502843f018e02d403093cf213a113c8584a05a75e062c50293cd278d4f4e33f8318a79f4ebc0c593cf14094f4641d879927314f369e693cf8a4a274a9e6c43f018e02d4271850100c2016c9e48df29fcf018402f90311fce40ba9e5d00108a63ffa9e4d0b308a642da9e3d3c1087e031c05a929d0892112c77c8ef51dfa171c27141ff84ba24220fec1ff03fa1a226bec51311391f566bf84471af91f4e3ea87d322321cc40028126a75f169c9d7490f8482243a9e2c5e50c11417682e8dc8a75f10fc06380b5275e138c9e248ef91de072c4d253c580b60cf46ff485580fa21529dcc37b069918be225862f21994ebe9e293aea163138c85853af887e062c9d793b8a78b10fc0c5844508964f1429a90a8a78b112c9e2833d087e031c05a850109c643229e2c33d087e031c05a84e31de94f0e3cc831c8c5f031c061862ea7830184777462f93fa168a315c62f0d1618aa9dfc0c3016a07ba9ded08b2777112c83e53ada0ea111483e528f888a41ba93bc06120f93d5605a928e9c8f05ac93b4e319c623d540b38e469c6305ac0b18e30867b4eb4229833d087e4ee60c580610a6a42da9dbc6870cfe146a9dac8b9113a1a7c362883b10721e643f783190d0e146a9d9c69b0dcd4ec615582faa75b062c9d693af8a4e14844ef53ad80c20cf402d935d1be50cf60c5805b0892111c19e8e0293fb1ad44fe53ab871245e29d4c37707854e5606280c307ae0f126cbc83b1ae71e6418b4d6b844247626b3cd691ae6359c0b28d709ad335a46b581671b2d35a60b581631ad14d7621f818b0a6949de04a927702314d668368ddaa68f016c6f1529d80b6360a3a2c05d00b636520c5c18b253a1d14997c53111253e861bb8fa0911b191c446530186f20bd41f7529d9152133444c52698abe216a836c449089e41b2928c37b1eb948b62b79120a2bf1124702474583161324030805b0e8a11cc4494fcf8d661b223a2cfcf03161d14030805b1c02112485a50d185fe49a2218c5131e290fc61f884309f9f062c264806100b611cc7e7501580c2017c02d8dc31f8b3f1412f90149fcf018402f805b088e114c6e14dd384b2096c6e94fb3a73e0c5a716c8c503963eca3a2c7450d91062e716874503161b227e7c8a91126148444e4745818e030c3a24e2d83164334716805d1e9138b644e85131263018485c486180c2017402d8e011b26144c6fa47458d5e168a095c24b0e8a04aa3c0d03f07a742e430a90d083170f4c28f80c7018a030c45488bf03164cec44087810d961a34347889d0b4624c41c083c7105e218440985b70aba157c2b388a3260221ba498c8a9018602d4833839111120dcc1b583e9026e07140f485bd029e203c45187fb240d1e0644083d3117e031c06280c3111e0f141c785a320cd062e45483d3117e147c007801b0d8e062c10a878111020d044478235045e3f9c4f388b30d46456442e88610f32204c7b285b7101b0dd42ae86e08f0322fc18f83430f021a9c007801b045e0de4370855d0b6e203487291e10dcd1e0618f878083170f4c45f88a90d8e21d428f8e2d0316457c447834111021a9c4988fcf0dcd24c6030805f0c9618bc459824105ea4b8c4988fcca32f159444c515f85c222fc030805f0cda18bc45986a3232e22047f3915f22b13f9e02f805d1fcd465e1c7882f22bf0f347ebc7c910c5062e45488751fae223c1a0888105fe1a9c02d818b105e217442f87990f4e0c5c191825b20bb09646ea418b85fe02d40078381072222241b983eb038a16f44078799062e086c43d88e303160ada7ebc8a900be01741e483431fae3f9e1c08389067e0c244444fd78ce2192c3768fcf913221842b2915e9f4315bc0a7819287a721d4466851f0a620f4c1a086af00be003c00d8881137638b411a89e72072090445943d3818e02d443a83d3111e22a40e5886f09c6031405a805f1c5a205c81c825d20ba0bec15392ae902f016c6ff43d3818602d40f788a9111e3edc2de88170f92017c02d8dad1f3a3e8412e83d30cda0e048a64fa180be016c4b2c9651b593d968ec88889263086c11089309ebb15bc3704e4f80be01741d98309067d1e06007801b0f020d0a716c05f00b637fc81c825b200d2846459889308562272506c25d04b63f5a4fec06100be197c31749eb84b637fa4f3c06100be276e2f2862c9393018402d8ddb04b63f924ddc0c7016a138a4c7c5490909262631b86390c4d260e15e823892ff06e4097497b967a148c5a6424783ea0b241234735807a1cd24bbc043232d008e00b801d004600a486f850892e3131421b49659f4209747ce495d819602ec0f749598bda189a4a9c3fb09091f8e35b86f88a9b15340af4783a2fa093a23ec47d0ca6202c3f14773835e0b2c916473581ce01c2174c0590c2a02040fd82e9048e1cd43b942e985d209be13787830e6b1ef432942e985d21cd4329494d883e012c305494183c2))) (q (q (ReplayFast.packedGroup 6 0x17c030902f018a02d400d837706fa0dec14190471b520bec82c4da982d6036c017935e90d7067c06d80c5016a49fc472886b050a0dec496c2fb1b222722164c00100c201747958f3d1c3e0cf4496409f818602d400c800f03060b2404f492d818a018402e801b02d623941bb837d050624b4792893185120a2c6d447d5887e031c06280c3016a018402e87d5033e06740d081a31e563c1c79a8f3f126216bc1eb835d0786163c27149318faa067c02e806103463cfc00081150c5e170c49893b5033221ba3eac43f018e02d43ea84e29b531b7c0308d911b1e3f6a6d2c0c5016a4ec24e4cde900c240544ddc25b1fb51f564dd89c90faa21bc2b993b49393000408a89c90e5a24c443749c9940a000406d802f0ec61c6c03387610e46018436f89c925820a1493b8d8f1b2237a480a91a11fb53646007925a9b1f031405a929f05f527260308e869377169c502800101b6031406180b500c200640e881d502c205ac1e487d51c62055c498837506ba39fc1e582fb1ce124c606181610032018400087d51c620564492c56b0dc11f560b08f54867b16cc19e47d3806a059c08c474f8e761d3a2e0c00f0036499411742ad806a03547234001887e031c05a800109c617043e9806100b637dc001cdef088237fa000c7d300b6378c3e9800100c2016c2b880031af21f5437040038ae217043e980030dc2017402d82ad1b291f566c78da4855b145c062805b00361f541568d831ada36946f593d706ee37541418dca855b003c00d82ad045d1f5628b805b1b0636f430693d7124a08944eb47d380c2017c3e990350faa00cc3e980010006018449889bb0b4e17342e989d30346364476e86e11392369600c800f023d272606d800f003605841be886b045e27226c8c5cd00c200640078eef0dc2047c6c7c52f2771274e0308fb49377031c49880b5246124c63ea844f0fa6240603090b290d749d403347d58b821f4c030909e8fa7111400185c100ba062479d45c18002000c02e85c10a02062474f45c180c23bbc28080008b5f030c00c815f0a1f0ddc0ac42398f420c720c4c517113900262e989ba800300042b8800880171a7c36140098c5e00040018061001615c400482e90471002606180b5031207a2000c00300020024174806100b615dc02e8df11be6363c2d785110baa274a004cded00c24f22000c05d0b82143c2258f47000600242e0850f08961f4c000905e8fa7017c81e450f80c2017c81a806100ba3d0400180090c5e15dc03087d30a1e3b523e9c5c104ba000c31785770fa61f5240bd1770d811f56030850f1dd500062578051035a145c43580dd04ba0af43e591b10e2e000403347d38a2224022e0c5c10c5f10fc4dd45c1800615dc94e850f8dc21f4c2eb400980b600246c18009278210ce2258ef88017018400584331dd6114c774443388961124779400b80c2016c3ea8d788013000c2bb805b00361b842e084330baa37ac3e9862f0012002c287844713a616c46d3462f9bda0f8406280b500c23f9c9e5825b05f6240447d890906fa148471645c18aee10fc06380b50fa6175c271443380c210cc2e0844b0892420a2e0d07908a641da174c05b1bda4f342238dfe848f427c22890b684734f24004400b80ba016c6d48dfb1b2216cc28b89d2801315dc030805d00b636946f98dfd1b1e14444e94003a78e18bc2e0800b12621124222844b0012000c40b8449088a112c00486e10fa6017c00d8deb20163eec81e803104b6036c0338717234e19b48678615048d002628190a70b86428a001d3c70c5e170437080030fa61772001d3c70c5e170400589310dc2112c22280c50186017c02e87d30bae0ba47d790711e7240ac82b80db033e002412e82bd00060c7c848939507ae0ef437a835d06b642ac7c390450962185403e81fb04710ba69e3862f0b82002c498844b0dc21f4c2eb80c50186018402f805d277a3eec81e8f4720be036c0cf800904ba0af4001831f21324e541eb83bd0b1e1bd41ad90f5219e413486184b105d14f5e00c800f06fa047a9eac647044a0c749e7d39f0c0537b62258449219124c62e0800b00c224c49e44deb854e20c2498d277001618bc9e385c11262172c2e180611f6a37ac370805d00c23d0402f9035110237b4952c321212937b61eb939511da0d1a6f5c05d00c23d0402f9035063e002482d80c5016a006400786e107c24a9408f476b84b61daa6f4c2e104ba40526efc1ab0005002e2e0862f278e018402d800b1bd637cc6f8844d1bbe37a26f5c05b1bd637ec2208ddf1bd937ae02d84470886377c6f5538190b2479a6efc503102f177437087d38032003c0c3811e8867018402d8ddb1bbe111c6ee400b8c5e4f1c2e0800b102d0b261ba81568017170c005805b276a35b2005c05f00b637249e6806100b637dc87b807b0b96017402d80511b2a36b4289819f01aa10cc3368e09059212c430a800a8867016c2e58dad01aa01746ca85130ce2375421987d31b97372c14489248fa7031400d828306c218dc9c0443380b6172c6d6805d1b2a144c061837506fa24dc6d1816511b9002e8d887d3001610ca9e6c05b1c054ed605a800f270a1b824c1c25913054e0602f805d00b636546e48dad1bf2368c28982bd033e02042549380a75f067c0ea535d8f264e6240bc05b1c091706317805b0b82205c2e38e04902f) (ReplayFast.packedGroup 6 0x9747ee4dd184b2096c6e84ded89863e126f5c6d10da627ea6f4c68f06d1377e11282989bab14b42ea4dcb907a1b026d4c14f11c93696101824e9b2326fc4e0932d138d35f62968d7c9b1f1a343644d7d89da4cf2508c3a90fc5281610e864726851dde167825484c7087432382632686206c3bb49e7804a004c11a49d38656094a4e4c20304a526ee349862c930703b405245a1898e070c37a85a0926315c4283492d88920cf2484c6b90bca189a416c9091bfe20b470149099bda4f222a6c1130a9909160fa82c7048924062b588e589da1552462c1bd26711f5634d87d490d70f1c1e2837306dd1fe6089855102bd1d167e2825d137518be0d291a5235117361e192ad0779172625f854f0b410ba6174821b04422c1a174cae9044a2bda15ec0f503ce07bc17d82438ae643ca0ffc27b055d062603e8103034a1cba04fc07500e602ec00b911a80131a742f087f90d81000e32290ee80030174000800303fe1d142258f468003000400181ff03120174224862f1e850006001809f000200240c485c90b8e174c02e8243057a068c7a442bd80ba3c4a121c5d300ba3c4c12180b500ba003c9c28e208487036c01785cd0b4e017402f816b03a249fc3b182850e36019c6c78d910486097412f8f1484870174793418980ba016c0018d948013000c3a281ff000601742248f42800707fc0018445089221ac85282e9087e00240ff82e9087e0624000800303fe111443582e9087e169c2e38fb101b6090c15e400385d207fc21f80030313062429a400390d60ba40ff805b000622742e385171c0921ae174843f10d6169c29a886b0b4e07fc0c4c189031521ae45482e90a3e07fc21f806100be007400784210a5e227450888b90a2e146431589e70c961ad445f87d5a3121b9a39cc1f51305172e32b862a8b93173437045af86b644ca212c22f0c150af60cf80fd057a1d0c3b181d102d63a0a15ec2bd21590ba60ff82e903fe172400084250b96062439c843f0896090c87b8fbb022a1f5499085ae8fab04540c7886f02d6058c71b45cb8b9207fc21285cb113a145c39cc1ff0896433238cc18b1171172621f80c7016a138c17481fe8b831ce43a04425a79a35f40ff42c987aa16fc40987c6848f1a3434a833e813f027c9a34243818e02d400784e3270a4cfa04fc1ff087e031c05a80610892027c06d93bd210e48bc7d6409f83fe1124843843f013e07fc000806100be408c8e190530cda18ac508409f83fe112421f80c7016a01849d693bd210e48bc38b873f0e32000401781ff0896045402f805d00a22194123809f1f523cbc80f87d51092067c07e907f09520fcc12142478002017443287170e7e1c640ff8449005e017c0288fa71e5a4074424819f01fa049c21284270487090c381409f887e031c05a84e30e3a1d94000805d0b4e17342e386e1048e3c3c79881a303a205ac0b18e1d013e3c0a123c00110ca1c5c39f81ff01fa091c7d582bd835a145c0934247800203f438b873f0e3200bc0ff805f00a2211c424819f084a145c21387032042090e12187ca83ff018483e81ff140a000403082c920b6170412381ff0002281447280dd022a10fc06380b500c2017c02893c90faa40d485782bd23861c5c9ad85c921711f5699090f48b9306b49bf45c1887e000450281ff00120b2447288650b820f749df85c900c2017c02890352166416c85c82bd01be470c0d692a28b832394030805f206a42cc82d9095057a037c12e8dde848f07fc5028061087e091c004833da13e113c85942c980c2045421f80c7016a007400782c92792091c27190f90842174428386910c120a9c6c842c987ca4efc2e783e5018a030c05a81e70dc20df49c141ff93a6018402e87d5059207fc19e819f1e810cf6502800100c2017c02e833d205e3cf482c85c123850cf6502800101b6018402f833d03a21d8c38d886b238640d2435c06120b507fe0ff886b118a24c4463c5730dc12316462833d140a0b2400080db00a223940cf88c707b607443b1874324a6212219ec5a70679231e0ff886b140a240400088e501fa0b2406d802f022a031403088c7079215d408c81990e6e1cf48f9873f0e3a4ae48d08ff09203018402f903491cb018402e8f40918f018495291f8918b1f54480486b859221ba2e0c0fd005e1ce438c42c9800205840b580611eaa3a1a0ffc00100c202d400782c903fe05842e080a11c6107fe502800103fe21bc16485a701b600bc030805d0b8221ac033871d0eca07440cf819d1e0d21ae1bd837d018a02d449645c180c2027c74342c98faa1b7c0ff85d90aee1774000811501860064045816b10de0ddc0c7837b02be163c2978889111e22e445f8389270107fe3ea8a05000200bc08a893103fe1704045816b0592063c435833d00be018481788c5118e09746c882a720b117063ea893103fe000408a80610b82063c7188e85067a23922e0c1ff0dbe281400085c1118e0cf448489c9253e3692463c0db005e0314061806100be01748178f3d1f163ffc0cf816304b6483c462919f07920ddc18f8321077a424a0ffca0500c2017c04f88c71d0a396c19e8da903fe39c26d4c05f00c2396c36f80c5016a4a7c48482fb04b60a9c72949318faa018483b833d1151231e000816b013e0b24502802f0186018400c886b067a36a40ab837506c2231c49890469b53)) (q (ReplayFast.packedGroup 6 0xcb41b45463a88e1562999c36f26660daa676c6a319d951862c18cfca8bf02ec2d1545d902a2174373545b8aca3c4a91ec193247a065a9a9c5e526a550ce97287a128660c5aa2cc57b17bd515e17f86a10645515617383cca8a700044495451a8760da2a26c55f2899513e34d86a10d3a3162a26d2070af244c2a25c4bf09824d6aa24c5350a09511e25f85a2a86b0ddca1a836b036a064aa22c36b06da021ca1d5443810a021c1b654418a46149c553543f816602f40f792a6a87b2aac2928ac2a8770c3c188802a98671a8434f8c32a4ef49dca1754398aca157c55b5437a40e29caa1ac193032e03a40f752e5908a4b92a19c6830cfe4b4aa18c11923360742a17c3a70df550b63d085650db9447634d93a491a34474468542b899a23428dcc57922624352840c0552371122e8409073091639eaa14c51f0a1943c6272868721e1509e2bf8cc0a84b1a3427c86c891ef0e8418488f6a847086c18b54218c5a18a4262911aa83f15fc29187d4a1e343c4285541d842a4712a0dc30907660daaa0cc30907660da2a0bc21b25f5505640a87c107a944561129114a8271fcc3fe4f279e4e19e434193a4a823479ca07d0ef10761a146b94fb38cfe3eca80ac1150a3e405436250018856400218dc7590eba450c36e8683063550363ac875d22861b7434183189df3159c77c540b844a30428d2c57b234950262b2855f1a09501e1c786eaa80b08941108b62a8070b3c3385401a80215842af8d0ea80334cc2b28d06a7ff3144669838f1a7534962c1857b1a494ff69fe8d330ac62d429fec55f0ace2d229fdc83d26714f4634793d0a2a704548a953f9899a16da9fbd3f7196e158466653f78abe159465a4d0b9a1615846974d218d3634829fac22516c1348634f8d20a7e71a7434f8d2a9fbb072c7ee53f18d260da29f7c56d09da141499093ed87f601342104bb3983a086c5d953eb8aca2d3a793d2d30e1a19fc79353e98d86085480a53e7a21a18aa9f2c21b175d4f8e9f18b350aca2d429f1c5690ace343a9f0c51f27be4e629ecd3d90aca159c59953df822a4c829eed3dd196e15a459053dd8aca159c58f53db8ad22bd29eccd0b0ad22d325a9d3d91a2215a45a953d98aca159c59b53d78ada13b49e9c04f0096142a9e8c57b0ffa217c7169307a2f204dc98353cd85ce43729e5c3090d661a5a9e4d14325f54f1e191823b0c551c4638886c0a7830e3c86853bf8c8e20529dec22504422d728a8c6e722a216da86dc7a121b54ee640e87c2a2e70bfc41a9172a76b160c69150578396415a9d8c22116d14eb62bf86e68c2f10ac2928616a3df054c1db91ef0aa9185e30b86c2904b209441c46179082209c30b53a1844a4e562f0869d21dd4e1617f86ab0d114e0e1c0916ea6ff4e7c18e5215a42a19da19dc3090d720cea9bcc2251b2f365c870535f8da21b729adc6af0ded4d1e29986c8a6731a7436053278992192c339531f808e029a981c22525f70bfc18b4df38ade0ddc6f9423984721b72974d3c50c5619d4484918e881300a400b8408a597024424d52c181f20bea95ec4dd0cdd45a61709168a5734c9c36e52ad86e60c241d0836a8fd343b414c4425812221343f4849a881310241fd8424a54b0b843385057871e415a1e8c75d0f92072c1ba912506d204dc1c092cf07a2022c17082b2a2a3192c8a852a387021bf27d7c4b51f5d4a7627a81550aa949fe1109342a4ef1a3c70e52758c8a0022936c3b324cb1adc37d487f8afe21fa92dc46b008611ca6f4cde90df5494e892836903760562926d1130bf9365e17f8d96a4734ba4985523183ce1762917d1db06320bfc616521383962b5a907c08921be141428383fb023600aa905d3410b6d470e06583c4a34f0224282850707f648e28d2c57f1a35467e34d92caa313042408f4f3d87063cf24dac001136926460008990a2ef0e3c79e515782724b5273fc69f1cfd45560dd83c2a2631fec98150f9822a476a87bc02502bd43c608a8318a19f484c36150c38d0e0c5a85bc6a7071e1ba2855c2f70ce5429e8aa926ea1471b5490550998712479c8a3926ea1271024848c3fb0c0d41fe10982050c113ce679c885ea0e3455c374505f8816181a0dcc339021f06e40878158a0b3365c36250578f364e62789c6d11e25414640a870d1076450c9e986c0a09b17948225047839605da822c6b10c4d40763cb83169f3f413c7cf85b320a140569e1883a9fe31abc94d4fe78af64e027eec3d523e21b027e2c01704693ebe26086729f5703240f74f8ba5aa45548ec485990b21b0a7c3c42b0c2d3d562bf85b89e8f47c48ad4f3fa7a2438279ec1e121c13cee116860a9e7320f48f34f27a2860c62792c1b1019d3c56386914327313c4e40a883b23cd3c3e1c488369df3072c0b84ef388be18aa775c6af0df53ba607287909dab47ec3744e858da21a6c9694e83a3d21b1273fc52325a511f6256847c883b15a420e4e7181ae49b242bc6d510ad18be06d862e9cb703bc03a48538da2214a496c4c912591f4e07f87d29c8f0b449bc4e3789ce4c7a716c55f25f536a62b893a093a715b46d4420d841a274a2e4c1bd0b9125fe087897e9c430e3c4174e1f83864932424c055109138761b991308a9b06f42a645af85ae16ba6fec1bd257937ee16a90f09be7053c6f8c5550d2a0dba6e8c4c705b2033a6dacdd11b6a) (ReplayFast.packedGroup 6 0x2ffc5ea84cd07123024375885f08a9316e20f8c5a98c3319c5f38cd7197a541c8ec864928592e0e5c185e7179f182ca868df29707221497b950d261e2f3c5c1841f10761e6434d85e70c12085490b863d0c96439c1c48c61193a31c418b86850c2e321a630d2f710721fbc630864928b5318663f8c6b18ee41642bf842b276d316ea8c92e2971354343704b8388162214a868bcf25ee20ec3cc883d0da24c3c5c18477261a192c3ea857729824fdc386864918ba2e248ec4b838fca1e6462d94f30fca1e648ec821b170a50ac5c14c5b98ba318462d942b8aca50aa5e7c5e7179e51263058df3a61e51245eed4ff26de51ba5e7d2f710821f742f3840b083e2f7430492172a3218f432587d521ce15dc6f98bce97cb099c9374bcf87122f3a506c089050250eca678fd30a0228325eecbdb17b22f945f090d317b954ae2f393c50cae53d431e8dfb27cd54a6042808706dd541e10d8b8ca9870e24a2a50f7a1ee0a0a820ccc90afe335a48fc9910002530c48f4fd38112541a739c1c306d539a673490411ce60a2c7ef4e699fa60a1c1488e689fa739541448fd297770e3c1c48bbaaa4f0e241aa4bb397664762a92c04100e5424605a80c505f505360a69090a9fb0334a7e5523859a0b4c31e55218bce4f1432b936f0c79547e1668282aa3b010c039546d816e51b25e9c5e70c1254245e9551b81921dbaa8cd21729fd545e9719515a9fe544e90b95118bce5422a7ec0bb05f551bea7a951129f9081e349820728dd544632d8faf2619543e0dd815ea58b0094962550d8bce15bc97194ff2a17485ca84c04f0c0d541e1fd802aaa0b0fec7d78484aa0719543de87baaa0303f409354ff8bce18f4320865b29fb102424254fb85ea0adaa7cc3492601538660d821b1761453e180914ea9bf101c24254bf8bce52faa24c4ed289134966928d1f0afe34caa2cc2e71755247e48f94df28aa26423cdc79b062d06160c286e0a6970b6c12842a985524d2ca708047045e17ac3034b899712086ca2c8be0a9ef0e241e747ff8ffe1e2c14a5441a8825152a7ac5e7261a190410294e885530df4463809b26960aa430654e1a6961832a66c1490aa951066ce87c0a86b046c506c14b286923fe0008a0d11fd0aa615494da97132e242bd8b86a36f1ae4185869698d31b0c41d87870f3246dc8ec8c68a36f5334173864905352e3e5ba8b8107062e3a809c21b1f153f0ea7091b716d928368098daf141a3f0a42fc7db10bd50f6a20943ca98313b4a6054f3a9de2e22a78c21b299953be10d91d8a9db02e405b83c2a6970124a6b934b29d9457e85c915f219553b6a6b94eb0ced53a6320865d05052f4e2f38641242e18225e7cbc717a62f3c5e590d317910c2e18594e8a7e7017c06293f2a9d7012491254d9a4de451c3625013a9b2404aa5fd4bf0c7953a6186802aa9cf12e427154dba9b619daa72c3d32065538e6ca85171bed53861c7839116ed537e00088fea9bb0b7412854db89c612ec33850e78d36439a8fdc565099a16fa1abc38922b247ec1ab54d984be09646df54d786fa4abaa6ac46329a71b24504c6cf0d660d0a4fcca0913f215e44f154d19bc6414c12e9022a99f15d486f802b0236141aa66cc831a2e0c0482c4ed587123b541ab54cb87120d4aa64c38315215216a428acd0b062b0aa63cad5298b15e45655013a02628346e654c3871225aaa60c56f0aa5429e8ec8389214d122e2bc848aa97f0df42f386410982181c1fd8f5d090925f61c4897d0afe25ca898c57b22614fce02e80c307860cd2943c69f1a0148b634f8ba4a12313d42aa4df18d82479c9f9414786fa179c13d863d028e3ce40a7856f1be20db416f86f503864a1a79cc5e7074b09ec31e86410982424424242f39e724eca0a3d22d04f6179c320863d09820224242801d04f60df417983a306da051c32e80ce87470e8c1d242f386fa026c17982b2a97b130c23954bba79e0c5a92dc47324b62012a08c2252821247e000891ea973053c2ac54b78d1a14128c0d18108d952d65698561157952ce05c80b7078952c626e8472a95f15dc71054ad85a20f12a55c6b90c5152a61c783cca94f163c98254a589b61772a51c6b3268d520ea41829aa9433f5c374549f8d624d1a9b4c6a50b06139c9b486e6911b103c446549d876a199437c536b8aea141a8a9c2ff26d6147c8a985069f673ecc2fe53078b064c1a931c04f24c5526e323949aa60f20ec41c87fb21ca4c1c29f48598d3621628cfc6eb233e217a010c0211071526e112870d290f20748a1831d062e045434294870a154b3629192cc9583148c5605499a2921502a4bc6eb1a3d52562bd8ad2a927197c46d8671250a19ba8b9c6a122e552463f78838a8ff139ca3f853ea91f0e04a464809816220242c4548d8d4a139c2c1936922b14ec611293b0a7eb08849fa53c9844a4f22a45c7df1041522611282e7052d521e2058600a90b15ec2bf8ac0a84f15eca1354838f1e208aa40c0ef033151fea09851ca8fb12fc2ce539b8aea053c9cd52eb8aee4bac775547b97b64c0c6185479829e50d2a3bcbdf043a2e1aa3ac677246a11baa39d2ab087951c616e8782a8df181c027822ea1cf1b0c87386e8a59b1a7c966546d8196138aa35c6b50df1454640a880f901e21748a851318abe44c429e51518d4a15fc8a85469a47a519e0248196a8cb)))) (q (q (q (ReplayFast.packedGroup 6 0x1a6445486bd00d61b0c421881310721e8c1a3868f00c21ad444788b311021bc462d82ff0dde1bcc43793a5022a26b444483831cee41ac30a9062935b15bca3c4955829e0ddc1b5486980d6030c35e80c70b3a22fc35a86b7068e1bc6030805f00ba358c798907b2042145445988810c2645ca035c06b117e25543788869115246e444e88a3130b1a6434586c30faa20ec32587fb21aa11dc31d4955a37224f6a1a88a8920b017c02e903b06423d12378c56d11c6030c2b686f10032417a46bc7ad276d1bc606380c300d6168c34686f080d721a48dc88a9018e030c4d6806b0b3a1bbc92886990d86210c40991710ace159446b406ba37222a44d688690d1a3d7403589050ade41c2482c06b0d1a030c00c81570de315b42aa41898272481a035c6990d6a1adc3618843102620e43d1883b07921dfc1c086f1137a16dc2dc80e3120a01ac3fd87ad0d16253c49e90d524de11dc133864280d7000436987ef0f461fec3d6879900a20bfc191832500d627744c284e721aa481c8ed91d924de146c0fe83f3095200ec160818880d709044aa819f0ff61e6403587170e3a1cfc3b281cf2732058c903950092ab018402d8df50c2a381a482c95513de0bfc4828322937b157c2b289bc935b1ad44548523135a27727aec0c3003249dc4db815913af15d447149b78ada238a434c8a923723d749a0486790ce4c2c9828868935b00044d6806100b6147c4db8471000226b4205841924ea275aa1ac52311393d7635a868d1eba50b40078019023e000445988930ada142c44c840b083249d44574f5d86f63d74a16c89d285715e445153b786020d529a0d091115124161208904a66318543ea52ed90b20c84010c02100154b7e02e83211e614aee06d81cf239f473c03451b99172466e454818b231b1abc8485133888a42924fcc8a913f215fc2bd89cea12322fc2bf889ca0e341c42aa4a1b943615fc4ef507181860064471905f8dc20dec0ab4fab8f321b541808689102a15748784dbf9b7e18546ed4e77860e0e0c1914e718cb2345a6f9c6592619345e17a867099bb0dd496f4cd7a5ce09ec9f84cc98832156a3b8c62329b909160fa8771048932f62b794b883ff0dd40ff414d8ade0532630c6d118c132c62b693308f2b01543ca4a0381b6280a654c2a3226608dc16c930c994b067ca804ca18b6e4d048ac4c9f8ac21c32633c56b18cd17be2f7911a993b1abc37b82df1dd53266a4987a8991f03dc8e94c8d8ac24b4a640c1e5075507860f086c08cc7198c9764c758cca1bf2639c593253531a6169937287570eb41d580ce98cf163c2ec4c5b8396159c2dc4c278af620ba612c049009a063a611c63d1bf618c2198c3310d2d302607380a28bd317a420b860697e71a4c345833897cf188434b472d86f6078c3964bdd871229aa5eac1c3078523fea1d88fe96cf159473f491f89da13c40af41878aea43cc0c348ff8aea50d4015485f8bd608ac30447db81723eaa3ecc1b102bd052e015814b288912562bf919884fb0e2483891d883b71974a918672830f12540ed851f2a1a221446387d91d2e4c84998804d0302061c01f8417069a24042ee85910bce23fca6792c904fa197431e47d997e61252394c389141a290a24ac495110a076c28f950d09da4c845c481810ab2155424085a30ddb02dca8d94da892b2f74a86930e83b7076c42f821f2a55115e8cd811885530c04a93421f86ee231a0edc1db2532102c57382a9110a217c0ed88c706ee179c22b860b29ea102410f4457882e087e21c8a691902192436288410fba20ec3cc821f0daa476440a821b176e2e546138ba4843f320432486c510821f746538c7517021a7410d8c692866115464741db8bce417c15488852a1a217c5f988c706ee179c0b081db25c653d4204821f29ea4cac204821509da179c22b86ed194a31cc646842b069a41f222ac49508a9115e21c86d1196233746338cbd2a0e19248ec879d0f421f7436e8c271991087e21c84ed18462f545f38b6717e21a8c1c486ed042e30242158c25043e0f343e087c30f7e1eb43ed90e524de115c37482c50e51087e10b821f05ca097c738845724de47243ec41db8bce181c442885f118e0ddc34d86c3108a1f2448f950d17e63a5c2f3841f25c653d490b84810c7a192c32e81db0faa13842bb80cf02922402613c45508561254612c34d1ced2fce463837717bb179c5ee86089767087c8ec41db8c9619743ea81db2319283610d9440936b0a1c1e6485f910a2ecca86885f136a156c20f84170bca195ca958b93141a4c325e7c55f23712ece2f38bcf10be5434205841f261e316c5f98bb31a7e2ee468b8ca9043619242b28c0b8daa43aa5d9cbf309da3a5c2f389b50c120854962820725761a64361883b0f322ecc60591d91905302e324856528652ece5d98ca097e7309c6008c1d184a2fcc36288410fba302a640d4f1173d318636986d51931302e8698c0a97ff105c277850a90bf217c5cec55b278a179420f92171727195c31e48ff8036017c848822f11fd2e0e8ec88d1850e49ba42fc5e72a1a51245c188852a1a2f4c368930f18c2102c2f3847718b613b442f88d1193e538437648d18da22ffc376821b172623445ce46ed8712429c78791d904ce04dc3cb863d0aaa439432585770dd92ffe6398c8111a31334324856511a1217e60d8bf11846) (ReplayFast.packedGroup 6 0x17c0288611074e1d4c80f832120c9048629188b880d700741cf831f00ba0d24797401d8b56147c1cf86ad063e22a406380c3016a0074007853511720bfc005883b0f3201ac1a3888f25f60484091856d0aea16744518899090a0284245412391524e9408a800b10721fbc41d87fb0f32031c061805f00b643c428584ed0b3a228c369857921aa20d44c290730a36378481084a90c260fc2090c419115e088443a406b8a3e22e429a839f0d5a1474028856d0d120f4a028c39f0242048c00c88a90016210c40988390fde1e8c41d87fb0f5a1e6417f88650d5a01ac06380c300a21674a1588a30df650bc369855f09ce43541c088891eca16dc2dc88350a3612a41fa945724de125c0fc80e3058200ec39746898a3e1a221e9c3d311c6222228ec0190a3e22e400588390fde20ec3cc839f05fe14d4356806b018e030c72183810df615dc2ce851d0ada43c4344c419115e4de4890887a873f0e7c2bb80c3018e167400c86891102062c4548e4f0c2322e430888888d130e7c2bb818b0186031c2ce80190a3e14d42b688811172393c34f800b111221d441d830107a61e6418b8419044222ba24bc69f21390e7e454839f0af2006403588811146393c44484970c221b2445c46118a461a7c9ef909c892f22a400c88811c9e22241cf8579114616ac2b69197092d16ae000932e892f1b544548001112622e434f8e7f07a6106444c8645115d0f4e28f909d022a4c721cfc001003222a406180b500ba016c0c588b91102148c34f800b114e393c41d8839108607bc44788890f321fbc4098985213a476462d84eb0076046439b873d0e7e1c740348dab1092364a00cc3d300d60e7c2d5889d092e147c454800b1072439441d87990d7a030c030805f00ba006429a834d069223dc308857f0dd61f541c0864b067e1a4c31888b28c23244c4c58a1923b208846648a1287a701ac1cf85ab113a125c45486bd018e030c2d18349117e147c005883921ca1a7c030805f00ba1b442bf86eb0faa0e04325833f05fa0f4c030805f00ba40cc79186110a2a1a2224bc51f1152002c41c90e5018e030c2d184970a3e22a406380c30b4622fc005883921ca018402f805d0afe1bac3ea907b20420e043259331066a18ac4af4497917e017c2bf84970dd521862f692e68ea70c7c1a44719826e4eda2d5c8a9117242440c5439f873e031c06185a31152018402f805d117e1b442d5869b0e324bdc41c90e5113a15fc37590b520763d1477b8905058e145499880fd035604940fe92668e3324f42d5c8bf00d616ac36489de8b5722a42bf8718873f22fc1cf889c892f4b7c810439f873e27e406380c30b46125c38c44a1a112144c83d44978032003c92f8019001e047c35288a90a46017c81d805d1e8a018485a851525da218424b80db033e228c29186a510b20b1c25044978d4a22a4291805f207601747a28061216a14549768115018602d47dc81ef02f20f247c881a50206125c0a0875310b21ee484e82c70735125e29186a50abe477a1cfc0c70186168c1cf8497031622a445c86a50a4613b408a8019001e047c98290b0892f062c276811513be16ac24b893d060244722d5c019001e497a1cfc0c70186168c454811500d6006400785ab24be13b42bf8497060244741cf45ab915224f41cfc6c9143501ae8cd806b127a22e20f6cfd729ed01ae1cf8719073e01ac2d589de80d716ac1cf88a914361adc03586b5142e1a341a28961115215e44f98577018a030c030805f00ba219c795901b064227741de930511de07b47d2486780be017428b890f1e3d1bc6030805d20f2145c79745aba31a22a2252c8a9134a062c35789a90afe26521cfc06b111e1bc4454942d0ada1a6445486c310761eb437885770d1a155409b839f039612942d584970e030e0c9db45ab80d61bc434685770aaa04dc1cf88a90396129418f86bd018a030c1a3886f260a0ef4444838313b9129645485770d321b0c41d87ad0f3212942bf85ab11011296346894f10ce4edc24b439f8de215dc45486990d8621143e4806b079e0e7c2b38565094a1c044a788678d1a21a41c484968e0322a4378857f0d321b0c41d8799129215dc2d5c6b711ea24e448944a58de222a4035839f0b56159c34c86c3108a1f241e780010aee1a3418f82ff07064e9408a93210a16129446a930512d5129635e806b018602d40f7834708c63e9a24bc8dd260a25ca1cfc69911521b0c42287c907aa210c40985bf01ca01441e782bf035e1294346857710761d5c3d688670f961c5c2aa81370002016c380839f03da278c9678ef9006a125c0348d4325a50e7e34c86c3108a1f241e783810aee1dfc3468577260a1a6445486c3108a1f241e783d5057e06bc25280e500a220ec3ab87ad10ce02c43db8799073e45dc1c1898a873f1a342bb9305057e06bc4be839f127247648e592d493c70e042bb877f11ea15fc46e4867a5a2219a4eec06100ba3ca428b9062937b159440a49398d1a4c142b7898b29de43cc49c44a18d86210c40988390fde20ec3fd855f09ce4b3486a85b70a3a01f42509080930b21143e48843102607342de80e507a913ae07e84eb0a391bc637886e3115201ac34c868d018e030c44786c310b2210c1c488131112316c437889d0b46261498288a28de31bc444e48698d6e278a378c6f10d6e22fa378c869117e)) (q (ReplayFast.packedGroup 6 0x4a60a183c901aa01542d38571038a3acc0ce81d30ebe07c43b087230e9a1d8c3a1808b0e5a00b42258095012608fc2eb89010a5e43d41ce8427037e04a409780fb0281109e324819d1d3a3a6c25780b0873b1924225819d26c6040c31786d50282211c3568c8d146d08fe06a80550792169c0e9844b0ece202c045872d0b8e12e40e193210b4a28b437186f5084e10ac3288efa82870f2406a80550b4e119c759819d03a61d843a68143047d0e4e6bf8d6f0a2628b211fce9f0206050429b90f50252171c2198d82828701641e480d500aa169c759819d03a61d843a6875f01161cb403d8105120243d47728129167205040a1842701f61f2c0988393114e2d2a0eac53b1af504a677e853b1de104162b885c70382141c278812e816314ec2468b491d0a162a02ac1c502c205940b5839d0a5210fc05884350b1201541098eb108963ab202ac589073a14a4058805502ca05ac2d3851f0a5e171c759816b12fe04140d1819f1d3904160b58105087e10d40b58efd095e3bba082c97f087e10d408281279d3e3bf428b8eee820b25fc1c083c91d3e00b402980d500f6075456487630ebe1c6c3a187cb00ce049c094823f020a1a8435f938f064516261ce8529087e02c421a81c501aa119c02a816102ca05ac1e485a71af235c44bf81bb1ade067c10985c71b0212bc28b81d50ec61d7c3a181f1024e162407d84298a6e0562109c571085102c62b888e3016104b62258f40816315c41ce852908ce05840b28055038a14042eb88c501620f5c109812d1b350fa6108913a825b0594437844b1ef502c62b881c50a02175c0b088c5073a14a421f80d508ce059402a82bf0792169c1f7812d1e1a067c0ea87630e3610d41f480b11b3d0fa6058802d00ce3ddc4a7825d235a3d9a15fc3d90dc10156294839d08ce07142b8805507d20dcc15f85010bae05844628501087e059421a80b11ef50afe0b581651d6605840e28571057e10a62eb8dfd0a0d0afe0e280d5073a14a421f843502d601541f4837306f20fb40b0807b079215c42d384f90b8e0afc2cf897302ae0574064819b0aa607541fd875f084219b400a8ee50c7a17b4128896b1dba016421487ca92e710fc482459f873a14a421f81c500aa0fb41f4837906e60afc2cf496b858e0b0c763459f8bce19b431e42bf859a4dbc141801500524b8c21040558ae24a7c2b881c500aa175c2d3839d0a52140421f843502d60f247728eef00b2068406a807b1dfa3b5c25782bf234510a62138429158d0156294843f073a05ac0b2816108ce15c42e380550a0e10d46fe8ead1ae2112c7584055838a15c40b0929f07d60dcc4628161038a15c41ce852908ce059494f83eb009a0de42e383c90b4e25ac08f92c50c1201542f2859e820f0684782405581f6041c02a496b809a10fc4afc421004e047a058cf930896368a02ac0d500f6243c02a819f03aa1d8c3b2871b0e86049c4a78513084e3e0c7bc82bf0161253e6cf8f5f1eee00b412f8066921f3614784844b1e0d1fd622d84348a530e742b881c5121e14042eb804d02ca058406a84670792169c47188c50dc2253c22d897312be25ac9d787630e361fd44b085290a26367a4b9c161225125ae1e4816502c203546c289610e3a1d940ea81a112d63c0a4a7c5712242253a437c16110dd25ae1eb91291e092586016806892bf03546d08f09005a067c49ed1cf03a9243e2b8890f1262147c296852f11c644840b5895f127a258424b8c6a92c3024424b8bc692bf338c0488bea929f2a940488a58921f071406a846702d605940b0808b079215c42d384f909e2175c6fe8d71005a01a438e8765275e0754705819b025d0e760e285710bba14bc1ce890e927b2fc40488ce8921f448455e87538122299a1cec1c50ae21774280852f0bb237b449e88e30dc244841ce8161038a06f40ad8c67121d0e760b5816501aa022c03d81c507923ab47578ea700b2128c1f083d71d4a384c15f81a101621edc3a9839c920b004c4824949860e0d5249ec1c50ae2177428f85d90aee4bf249cc1c10265201e027802b082e201a233c1c50ae2010c23380f30bba14b403949138c0a201a487ca6901222afa47bc0fd11ed2416013842091ef067c0b5803508af115c0ea4467838a15c423348f5a0360c8483144678086119403884670bb911a6079846885ab2c4457a8241169d093e10582d5049d23be12a80c90265237607781ee880312f4200843c91ab15fc451ca97039628b2449caa315ba072c51c488f80aa015c19348898ad6163c2aa487b85ba0952437c16b02ca3b844628f7c90d321a433d8fb290d3503c36048678af24c8a432d1d91791201e02782368e8f148c8cf473f8ae213746ea46f1897e1212344c58902821d3440346138bda18a2308d0df0a0916e67d7865b0c7516de36f85068b57120c2a9451d8ad23c4a254c3790e8d12862b48e828917013c7e943f58c2a41f21f8c1b1010a03dc8d943d3a2fa094a1cfc20d087a51cc014833304a5084e22d927283f303fc0ce814082470a0c109863a8243179c31e40c78cb219c205ac8d70f8101ae32c863c80a315b4472401d913a006400e88ed11520484035805111520e7c45c812105fe0074356831f018e030c05a806103de0d1c4478fa90de212840e5859d274a21bc30881151f410146454839f024201ac45c801d0032) (ReplayFast.packedGroup 6 0x62c05b82ec8ed719bc32b927b03a2361419e90a5088a37fa19ec449088237ba038c82d01e201c4021833d214a110c864433d8882111c85441d18cde196c6c2882d03160744176c52f0b4507468598d851bee037c19e882d0cde195c90a86770382070c0db81bd1e8242547c6907d054240d4163832103a21dac0279004854313e402a41d181be066c84a8fb5020601f4163832105421fac3ca8e870e86132c0b281d08543425405b8d9323e64014a8d82a12092096c1764d938952028a6c2c5c70ced360607880768b8f03c403a448da84a15620c5c8ed1d521964246935b0cde15dc2e3818a9aff1f248ff4d7ba1c2451c86c4d798a5a47726b9c52d126109a61348e209ae315e48cc4d6f86e654a26a1d14b0a85189e34786930c4d338e7068ea099bf38f47a581671d6902f606080bd1d2e14bc2ce453f89ce14fa654c1cb282932361be92a698d3021c0428309224931960b38e3e83ab38c40ea4c39845e4ca205fc0bf017a00441de49bb8d1e26ea604c089010e19025f5c087010a2faa5f8c087010a48fa5f5c37306d9256635a865f12b10c4e014802706252f1e1ba82a105a20dbc0dd80ce97271b6c3564b19963232442b38b169633158c2af8b1894370dd450d827728a1286e0158155288928662b285691631285e2f3802704f60c449739279224a13040aa84849427021c044927893f3107c79d49f384f60dd40ff89ef856a028607580a093c70e24a5094f693bf0c1408b831893bb206c4cacd730d0a17fa4c5c64510d126165aa822115f525f6350879325f525cea0293e5182d25ae8ce8ba092c31a1418b494fa3d24ce239dc6470e75243e0f185d6920309ec47940e788e2039c79b48f78386175a462c6a103c121be1128ade8ca31944337484789be19da073c0ed01ce11ca405d485298e2b723f0c6b9067d1f4e2f6863c8f9f088490d448d8cb219bc24686708ecf21ec3b0c7770ce11d7e8118f33064241a239dc22510d11c6e00a92608e0b0b6c19687828d5b08844344651898e31a2317c3910d42453c9c791e68c23131c25f92be8c0306f4739459f8b3e41746de459f8b3e097412d8fe08b3f3f3412f90188b1303742c4458b86060c622c4c0e101ca369a294c69b0c8e5042255c56d0dc112369ad9285229911fe2bd93b288f71a7c2bc913888f303f40cf943083a31d8c0e844678ad615cc0ac445b8dbe0aca22bc5750c2100f601e8c08886b013428243d787220c1c1a941bf8bda2e4a0a1c3d7028606fa219c109021a1552213c5750a150fb632b92be87af05ac0df439d82d6058c713439380fe01f47b942b999be31941c88c38852712dc21d426b9fda414c12c902284d33f5c135423f8baa03dc2eb42138a5e1b220f9c1f302ce058c72241f39c5e05ac7a941d583aa38520e9c1d31c1d07c600b807083af3aac0b28ebc83ab3afc0b28eac83a73a8c0b28eb6837f39040b18e2a8287059c7a741299d86385c0b28eb281ab05ac0b38f588117088410d8bc280cf097472f4037806e019c04581bf024e013408f802724f2108202ac25504a20ccc8be40378ae2448437081c501aa015403381290792169c0eb87610e46022c09385010bae238c462803703a6013420581d507ae37ec06a811f144a288401291d9050632a43ce82d9261a18ec0a1881f1466177c149860083ab0fb408f80252275074e2b888e3009a074c166912125420a0a0e9c5710a024aa42ee4037806e024c10d8a1e828336f42259004824f15c489e41258ac2454a07dc5e7024d022e2b881c500ce14042eb85dd21ea0154045854f020a28b42c78a390d4a14dc1e485a701aa075c3b0874d0ec61d0c0948577009a045423381bf145210d44718a25023e03ec8ed879721ca45640d083910282049448741bf80ce14040e2857123b9050e78b8fd91eb6440c7e041298ae2071403385012442175a093d5230f9d04161bd819481630844141406781aa119c02a808b0e5a02c401a85a7079223dc0338129038a28b40eb8a370ec61d8439d872302321f4c0498101020a14b45148127143d04162b885dd0bae084c0828d84825307141e485710b4e14bc8b185d7042624e46c2819d01fe115a033c5a70792035405888f7006a0714233808b0e5a01542b88a2d03ae1d8c3b0871b0e761c8c4b0806702321f4c049843f0202049c51b852f0bba458c2eb8213086a24e448741278a4a1a7c35f9175284502c60e280550ae202c42ee852d024e04a40e285d90bba37b477a84491ddd04a62338d82824f022c3968a288163119c02a808b0e5a071405881270ae200b409485d70a5a28a2094c3c9025207142e3810504263a540ce92ba8253067c95d4127838a049c2e38105072635e422d8a28824f15c42eb8d810a5a13e421a8b251af2145c6b7897f1ae224049ba81d5164d02c60e2808b0e5a015405882130b8e28b44bf843f086a049a058c43f086a071406a846701161cb402a807b079215c42d38eb3033a074c3b187610ebe1d3439181f1025235e40168095012619240a185d712023bb428f852f21ea3b9c25580b082870a14029819d0ae2171c25c81050a0e4c8474c94df26c6040c7738a2f069e11ec23c87050f9607cc13482b905063b4a094c3c901aa01542d384671d6606740e987610fc2022c39681290286171c0828392828724046c090f5095e35ec1f9853b08fd))) (q (q (ReplayFast.packedGroup 6 0x401a4ebc9d713d6096c7ce85b3207d27ae6d685b31c09275e4f5903893a30fb40df90fb1311273e32b886092d70bd433b465d8cba4a02429c68121dd1fa6690869f0d3a273c68e89d11931064e1be81928fab4e7c2ff450f8a1e0da2144c027002e047a143c2891cea395c1438e6c8e3306f4a3e46e9a9ba18f2344c37b2611182e17a83e68a730dec1b9815686731acc4bf8338884b1924212447d8c9202442b487e8872f0a548fb831684ef1a2c97f41258d6a1a64347868d0c1e2f74305853917ce049413b8acd06ee1b4427385830dd24bdc42c87d5107620e43448381072e1fec3f7856106d6146c09b8e3707e611f2374c575195a2b5c55c8561293509de5308bdd0d1a1a3c29c86b517ce049413b837718b11a26273930684ef0ddca9485751152147ca1e85050826106c5668ab9299e158413b836f06d204dca4741258a72182c5ee8125071e275c66141258c160bfc346868f0d6a14e45f38d1917ba1b4434c868905fe04949d246898aea1ac434681150a0e33c429a41258aea147ca1e8505083233f46918645024914e62ba860b17ba058435886990d1a1c646438307072233b46788115213a473428f88530a0a106467e8d230c8a25ac36891d9106e1e5c08190e522f21ba425986890a7243aa678c5750d321a3428384270a3e117497b90e71072192c3d193c699db15d429a8507287a045484e47199512182c5ee86b50d1a1c641c88575101633b238cc60b17ba0e442ba868d0e3233b6417885910ba147c3cc90f90a0d1c663058bdd072215d434687190a3e1444283811523991c66346857517ba1c643054cad8aea147c292850508322aaa38cc39125ee216441d85770f5a1c642aa4ca7a222505a5f3c37717cd10561408415253131c612790fb0c5531b63258d1698d70c94288882e8c171ae43058c5329ae1cec5e04c5990c209ec32583690702439a305c6b50d62061c34c868b0d1a15d420c84270a0a182c08a851f27d130be051818e97cf4c1465e8601288d2f7635a8adc978b070c2d14bbb84f619023a5c377255d0cde349868b066d123616f9376851712343a5838f072229fa144c28920860a2c7f0428985220a247ea4b958086201253ec0f914f9044e08881130c3d189630784008c3f187c31286968c3b18745f34b8b8dee1a2c31d4a7d85a6474a2edc0f300e9117e22092828257117c149400789ba176a002c005000e04aa536c3fd26a90af60da82bc84df0b141374851a6264eda04dc37d0136066241fd4552692508a399c0cf0cc61ccc94d482594c61fae3248aba8f2b191c3228c008eeb191452d461ba672209430d41438286384215cc2b9194e0e0c62c477198ae336c1c18ca28edb1dac61b839118c51dae1c7838918591da615c838f071230ba3b2cbbb178a0e0c5eb474b891a5324551448d891a29f2398d0e118ad186e2f0861a8a2b0dd428a472b8ade5332393c0e123951c9632b866e8c4713143b88623005210f2390c0fd0f29034e069883e8e3b131433746e7898a10f2269c72b09a50b262b382c88c27195c30945199fda408c12d8de28a2b44940dd836880cf39d40338d6c891b2f7453642ed840e08c2155c4690b3d0a865258a410396287a132ced71b06097476842578222055a125d3bd171502f6038818b04ae092c05e425789721b24109946d05d9092e038818b027e14bc0c58071027e095ca29868b03ea4b242c886b30d1a1b7c28290f50c76092c471912117a61c6ca74424b86861b3a124c649053107f6273851a83eb548c0e8c65d0ce104fe25c946d0b4501c6a29818b0cee19bc90a865b00e21b24367868d04ae4dcc09f80bd0dbe177488585a3016e06f42ac93ef25c60a9c17d40bd817a1b8209fc3e1253e02f62558571221501c629780bd253201c433786570c9615dc0c5859b0ada13b4255850b03162acc08a81d10dce21743cc813f03ea339c2b48b2906ee476c63841f5822a159c2b28b2306ee476c63541d18d4a33b209fcaad0da22054071c645154902f6337865b031607f4297818b0b36514c337865b242a19dc05e937300e2192c2bb818b09fa12341fd86330c6e152c17680b70386038c365868f0d660dc45598a8114de0e4483440e38a021b84a29818b0d8e4a7c34b82e106860bec9e5830b29ae0aac15389f901c604fc5ca889319f208847cc413f8d4a2a4c37388631afe2a02071cb2519e232b463683891c2501c633b876b1b02038c038866f0cae49ec0e8813f08923652038c6770cde195c93d81d100e2196c0c581c105d9038e337865b0cee195c93d81d100e204fc224818b01c6379c0e182ec81c719bc32b927b03a204fc224876b0cee01c490a80e3064237241508de281c719bc32b927b03a204fc2248de30cee19bc32b927b03a201c4a29865b242a1dac05e9373027e11246d6819f01c6351425182e103160a846e481f51b4607f60de82ec83eb0b1c02c807d10a21cc421585150a321db4124824b03ea07f43ba8264827f514c337865b242a19dc32b927b03a201c43b580bd26e637fc7db80db210e1fac8838769033607040de90971e863e3c39091a922321c7409f8e8b0092364c8f9900723420a8481c413f8206036c0168165027e024c142922923f11c8618f83210ece40e209fc1030e4a1c8439387430e961d948d49227027d1fae33b866f0cae49ec0e880710cb6) (ReplayFast.packedGroup 6 0x14cc8b148af8ada4c72454c25b1e392276109852f0d1a24c2061c96502d6019a000c01d28a6000429980c291330e047a9488186ee4e8a1fac537090900061a6800086770e0c4da90d8818b0df415740618da6327a02ec5231021006617f8f448003514c030801d0a5a15c40008fa51f7d000600088b928a6102c20c88af113249d445989fd28a6007444e852d00be017445f801911020cec9f940c380c2016ca58401987ea0314061831f071e0f1402e80191e52144c8324001a6760002252c4a51fc90066030805f00ba22a2000c019018a030c46683c5000122a647a8f34800300044d28946803343fc466801887eb26441fa89a31152003c00d8cc9046922a6454805f00b6146447d44a58c2a3fba1fac8a9094a018402f83f4894b0174454805f094a0e0419a8f25128512963258659094937562b88dd4935315c42ea44a5894a0f044d44f25827623ea4d2c05f00ba1d7a252c991134a22a487f84a50d9522a680c8f25115140662d3801c9e57097c6e34f25869a264426e805b0a663caa6bcc5711af13bd6140836e9d830134a33492d89da438a316c69706ce02c219ec33d1bfe44cc85946278d261a3c34a862d28e2189a16cc63b0c820b64058433d925a0cf46fb4e498aea14322f5c5eb04061822671c3b325ad337e66f8ce282cb39240b381651d81392670b81631c9139be09c92e09c4b02147924cdf99be05ac0b18e2481cb3edc74592c31de9035e06b8e7901ca39ba06bc0d701b2413a256ce7d02d63eb2253c4a7096612b485e50078dee0f1a719c07b010238ca7ecc6971faf152c25f94de9fab04e4a464fc186ea0da27dfc52d1f7315c42864fb3a1be142a7d7c69709eb13d4279802a9f3b3efc7da86151f393ea62ee81b70ba93e968ee84dd23013e4e37d85d71d4217527c8cbbb09824b9a7a8c04704693c462b293da9dff13843394dd1a9c638120d3c5f504f218f2083c107034a067c0d58f50820f041c0ce81a71e21041e0838efe8fa30dd4287c27b05650a962878370812f0a943e8809686c7021c6e8425783760d8c12b45ff8bc208842ff4f83a76a34f27bed2190d7d3dee1d38f7986e60da27bbc6d125710fd684783f52045190e2f984830c853dce2408f7286630c2c1984f738ad616342ab4f67831e06642b7950e9ccb50f4558431b80fe01ec7324177863605da7b2c27b0241330e32382e7043a330a7afc68f0d2618a27aec6470ee91846308859c90333d6c2f0881883cf02ec06581e69eb717844504f5986fa28da7a9c6a30af64562415c65926b50d563d687fb06aa1a1c4154e4d945619145194e3b8df6204c2bb8c5a81ab035472681631c7520d61c48f3a8bbf177c41a40b5816a0f3a7a7c5e70d2d3d2e26084849e8b0c647a0c7a1108a478a79dc3cf23e2479a797c25127120b3c15841b38bae06cc11f4f2b80c211cc4c8423f847e079c2eb485b87121b44425885b239219fca93461b8d3a186a746cc7b0ace2c525c0c6ad17011dc60e594f68edb058ca7b44898eda1dc2069d0c1218e3a34700848901a5055e0ab85588a37139c2c1851a9e470e443754f1f8d3e139c2bc86bf2922146a786cd251a753a8607b8ea09daf06bc76b4f098d4a4eb277dcefb0f513b0e2b392ce9d4f0f64761445f8ae23a9a152c4a308bd08ce152823292270824489435185ea0d420fcc16303f13c1e2b692f09e0b03b479b414b86ee052a30bc69f0c2d377e3238dde9df727f4a494ef98aea483a778c37929f53bb62cc91ee88070fe4201850a9dcf0dcca22445b846208d4102845a8e33153c38c4ee5823e01346584ee180920fec2104ed78596488a04dc365016e02e4a8790f70212026a769d35920ed3b462b8852f0ba93b1e16d82549d870d7490142c983960b2275fd48b21a532862bf8ca09d7b15fc7584eb78fea18aa423c2f9108d2046408800a9c270bd470994fa9d6b1ac482689db278a0b746d24eb388ea49742394eb1839609a2756ca0527724802755c6a5071247fc7eb91589d4f14bc2834ea58ae60dec9a28688921f15cc4874ea387024992750c4bb09193a7e2f0864522262282305c3790c153a76004840b267220ec7d5883890b3068c0d088589d37165c94d4e99812215a4876829a9d2b199c95f4e7586ee15bc0a7923c8ca3194433b477b80fe1dea0f7c0f503dd39ce2bb80509c9f14bc3674e458d4247aa721c2211c8116a69c085a90b5a2502720c7cd0dba207c3d085fc9c7f191c112881b12c31e642fec9610bf938f62ef867b274e18f2718d21925ed38be29392f69c5713b4a434e278a46002a70ac3890dd5247e2ba8199031e0ddc48f4e138462487411a4e0fa41219022d0c5a1227a383a708c56527f1383e16f81c30dea168470784c70786053c2d24e0f832a04149d445a18ade15cc2d04e0d860252ea6b8c55f0a4235c2705c69d2389055e0ab815d037a154a703d2ab223537d616d928c9bdb03a40524dab8bce369ea858608942319645084da1896a1212340c70d0d0217ea6cfc37504f6285c0a392529b370de42554d93808a48aa6bfd2ab087135b63248645181d35166838649182534863208cf98982254a678cd251a7d1cae2c8872a8fab08843ea831c99db0d942a64cc3a90617f2656c6d525a5321e2cd81c30f510ad613d837505693166110830123892f76a8892e293af275c7cc900d0b66)) (q (ReplayFast.packedGroup 6 0x3a762c7877e9c8f0bfc7054e0f9c1e2ac2643c56723d5184646d8c870c21204629188109c4b178434e8e9c9c1f2ab407186ad1485380635b8ce29bd319643f1417382e6150a498c38124dd22fe96b86f7126222fa6b1c40b022a50a26a7cd4f0ded10ce2198ee499cb158c2b48ce49abf15845914aa980a22aa21d5c3ab0ad2159c67343ab965215945914097a0fa39f484690871e66025c83a43a9802a0a0a05fc3a9017e0eaa6aec5950df50f7e1ef81969ab7057c0824d59a7de4e6a23dc55f08f5355e024842086270c4c7034d558d5e4b5a43ac58f10e9029607580a4800300047d9436380020d8a6a9c0011c4935460008fae89eb000427a4d4f80023e4a6a5c0011dcd0cc600083309a9300047504d4780023a92328c0010ca133de0008e0e882b000420a465d8002197267ac001236929b60008a6c891700042454a7d800229f2246c00109191cce0008732978f00045e34a1b8002286a679c001236d33be00092f281f7000407d48078002201a22bc00108ad33ae0009450875700041d54c8180023202647c001191d0fc600083f08cc70004331414b8002052a47fc00111fd32f60008fd2874700041d14caf8002533a185c0010615327e000943a993300048d34c7380023be2439c00110e530f600092329847000472342f780020bda5ffc001258d2fb600092c897d700049424b91800248ea5c5c001227d27f60009106819f0004067402b800200aa4dac00121bd26c632c827b136126ce32c92e704f61a4c3459297224a1c6437b49b1917e1bda408c579102126be16b92d6934b19643bf86f70d1a1a2c35b8555269e01aa152c6590b1e0a94161877f0d1a1adc035934f1111268e95b8556932308842f082ff270a40724acc47707d9251e2f68c229287000463992c9215524c616b81230cd60fa245fd297117e01aa377c659018e1bbc33748f584ce4a5a404c4c909311f6600086590cde031c7548b8b0c764a1434592d68ddf000435b87e3250a1bda36cc95921f63a52335c68d29be3f5c94d4643a15a428429d8f8882ef1b440bb8ab28c5b09ec9f88bba8b571e2c6ef44d5883e253428540a7814e04f4023860c87ff1b6436b915b0f924b921aec00109ea16ac01542c38ad6163c348868b0aa618cc15241c78ad6163c32c86fd00d60d6c3704177831605da0d7c377263105de0e38177264214d43ec81c7035e1bbc9eb84ed0ada05dc285841f00920ad42c7926d068e296447a8d50835f00040e384ed0ada05dc28593211d2e1bbc3ec86d30c860ffc2f38bff28761a5c8c386b70d5e14d42d3858f11121b847838eed12fe0d841ae8481068e04846ad8d5f1aba35246b1866b00fe0b0c02c81af09aa12bc06780d110110ffe3ec81c709da15b40bb850b26424bbc21083fb07fe3c1c2ac858f0a6a1abca4e862d252d23d61128aac8c87000435a85ed0cce1a5c187831128763f4c32183670ab121868ad8c5b047f0e042bb877e8423179c0354177838e08fc43081150dde1f64108850111ea24c402580450c1a0ad452c86d90dae05da498c6ef038e08fc43088f50fb21abc08a84ed0db21b5c4988697023e055498885e714b205de5498a29155a2a945558091044a072c0bb49318622047a47ac001047e071c3578e9709da1f649cd811b023a23d434b8483287523d674b86f2842300040e3856d09da1f64282804d11ea0ddc0a789d327363be41fd830f042123d60e3856d09da141402687d9047e1abc47a855902aa3b9247ac0010ada13b42828e9707f650ec7a793ee90c31abc2b6852f10c108fe08a81c70ada13b437787d90db21b5c47a910d1262163ca5388891dda49b44bf823f0a3e0d1c6af8d631a92145c7938cee9263000447a81c70ada3a5c27687d90a6a141402683fb287624c41bb814f13a6084477c49318a6a399437781eb1a9e0ed651483b5152523d60e3856d09da1f647838cbd0ab2163c0aa85351dc91bce000920884230004a22836f0de60842430c0010b1e36647c982a489ab358c7838517221a357a1dac1cb15550bee3338860854b163c37b41c78da619640e38cf30dde32bc36c86790dae031c337818b05c2132467b8ceb0a464b9489c87c90aee4a8c1e641c78cb223d4345868f0fb2071c06480cd076a09fc9b380270549071e00082fb0da626cc49886fd0b2a033c06888f50d6a10ec3ec868b25ce2fb467a86b7187a169c3778caf136226bc10f806b25923bfc59390d726e603ac5c882411ab235546a58d531a8e355c25881c70596024426a493180020bec36987d913660edc06784e10cdd0bee3ec88f50d164b9c37780bb05f616e247ac7d9293a31cc00086d30dde32bc4d987d90d0619e432c92d719322e441c083b3076e33d461e80cf04823bfc19182e122b922fe2f986f08ddf1f641d392d7000222fc37785930b2a1f641d38beb06e61a3c7bd827f019e07948a046ef917e1f6447a868f0d161bbc70e88fb8e3218ea47ad2db0fb122fe3ec83a70efd21d6a17868d074e1bf41b98de90ad618dc2a947d98daa2a021efc7d903310d961b2815a857b0f7c15e40978a2e025a126c24d29550006000887480bf045440b405b8c8a018200ec37b23810006000945280374024700825b2075003e7ca8feb0b663fa2000c01d000213744b585710002017c02d800f003608bc927929f0a3122e636991ea9167) (q (ReplayFast.packedGroup 6 0x191c3f5506795b6072c5504f219e42112c6c450378ace340a818c43712e24cac0668122a05753a431d4fff8a4229d20abc0270ada120c0ab4a9fa1562a7a236c43d08d93dfe36986d5192d3c369028d38835b06b47bf4e03a8c61552696c6d519453496a2786c299e334946788f0d0af234b26e3c4451ffd37166e28dc69bff112c0ea41d383a6359a6fcc53b1bf109967db84491f69030e06182649bdf090451a44539c06114c228844d1bfd114e6f78453214940a616d80549ecf3d9c1f54e03a15243242278e029ddb195c1f68eed037d337e32b894683a7337c12d81d280cf019c8454d499a924c0280bd10d26e24c327efcac915a6160c5734e659cca50f48c64fc98ae244826e0cdc308863702795d08720ea124c73e4dc59e56371422890289e57114c2268dc09ba747b49ab83ea9b733cac6e98db904ba3f7a795d0171e563f226a4d39d1a91371e6e3902b089e40da817d02f1b8a111c6e1502f8896114c8174db79b6e371a810cdc72062112481b4321a0ce3cc419090209b6f40ac22290309b6302e406481e892cb36cc6db84411b6100be017802d1c2d019e9dd8de2806f259401b80669da7421c6f1844f20e937667698dd9251e37728c6cadb0a422b228c0cde3210e112483e506da4f64dc49ad4dd9a0da11046ec5179819a471a8bac1c3178a03341e350e98aca15842b48b429f4b15c428684dd0e7e3e947d490e8a2e714945625171a2e215a42b08b02a2e32c042b18bf6a2bb45742b48561162d457663c85631629454e34f87e90ac61584596514f98fa15a458d4ebb8ac615845984cc78d3a1a7c6634bc784be2f1a3b6c2a90eda476a340c6c1107620f440d868082d31c040b48ebaa277045489d514b8aca47aa8a0cd2f0ac62d3289fc3830e02058c462513b881622ba12bc2570d2d44ce55a8525154944a611092faa24b01d439a803f290144763bb887b0ce5446608e811b19dd444e2b38e82a22311146f151078aca3912876d0ed165d3c7e5199213153902fe1d380be838f0b0c0e3451b8d4a146a429c5231e3d17c633c8852800b02bc002447b8a4611ea12bc68f04ad09362f8824c86cb06ec1b241af8ade06ba316c3750c5938ce03e8e3298d71a946354d219a4218f219cc341067135c63698d70978f014c8c9424580ae09121e8c56707a110962b484248107020c5e34415810e1052429c6d710a500160568004a207191ca444a1b97e2286a07dca1301f533aea218cea97ff06c45ff4d0ba15a42e42228e049113502468542578d2a095c44450f98a4a2a5a396c55f0ace2d12082c1e30ae61cb40848104929314b44a450f7829e4cca863d0c7212315a484850ef822a22ba876c55f166143ae34f86a118913e0e519856915752fae5f586f69e9b10643064ef38c563bcc31487f5296d319620d804b0a191da68d28f82873b476497d8c2c85731da415c41d383a60e746328f4c98971a746254c1d9802159460e4f1186920f9a588cb110ace15a46204b999e222e642b38af096232c342b28b10a0f72c4c2b48c4295ef41ec57b403d930600f2870c56927d5312e34f86a11895423e84782aea1bf03a4159506ba0d64c8237dc1391f151986330867484af163c12b86faa1a751b41e350c7968a158459950918ac6341275bcd9716e9276e75b866e8c0b181484846698cd21212332c5e513b60fe4a1043b9877219943f1501f882e407a38ac5650e2a3c22860c4f50aa542f63688e98a03f179420f901ea16b137439250b38ae2032c2639230a1630dfc99f46e9a7121ba2128c25129ba500a24ec25129ba1272373c6e70cdd42ae51a81cb15b142860e591faa13b339c3248bee95ff2bfc3248b22a12313e434b508fa4b20aca846c3e5223e449c33b5089883e33ba103c693040d4206a92951d0c19081e10386089a93345c4b58d490c153576167805491a31adc1dd8d5c88eb4bdc42287c910761eb41c48e3111a247fa09eca3315760244531403d827a00f423a4caf882632ba4dec6451379358632285651ac137566ea86511af141ee2b48b9aa0f3197433750738026028a838d4ef17513e0e7c18d2e8247048c31f486d90da0412835c4ed0ada055c0848558a0bf1ae482f50658d22154a82fc1bf0cae184c68b8dfaa0bb02dca2f4e1386f2384a829c6571a2d412635c85ed2071410e35c89d0a0770eec1dc84dea07313b434b501f936a33ca26fc4d909be033a80ec3b9019d0ebe1d783b1019d326621a8c98a037168c0de8558a03315a452245ef8c5618a426185ee9ea30abc7a882b2886b10d42834fef85c219da7f5c69b0abe15ec89c4fd59596148c56e4fd38386033a7d9c583275520462af881083730c241d081b925593ebe2ba86950616106c97a4e998c923a627cac5631fa93e4e8ec934923fd3e262c684810aa53dee4bf833e9e9f0ecc4404f458bda33ca79ac3810e8d35866b092d29e67072c6afc57f00b93396185869699af0dd466b4be995fe15a45f44b2799ca357c5934f2985fe5072792c115084d0d561c88c270af604e41aa885c995b19146564ef989661e424a4c349121d20be1c890e5239220bc2bb8ef912913c762bd92689df304dc02842698af609a2776c24f27cd351e1338e3c921f078c4e28d47121d3b9e0c58e0e800324140004ea58d5e084a750c4e7132123ee32c92d70efe1a3c34588fb06d5) (ReplayFast.packedGroup 6 0x342411086fa8e5709cc9718ae08c6327142b98f890e5509ce13994d70039145613d89f31a2619a40098017115e16ec3498515262116ee5dd8f91090909ce23f91e710761eb400e92e30d7a0d44778826710b20d2413987931b3618c432285bb0f9e2a0a3c9d3d91b363c4c72691e710761eb4545920d25a909ce139879290b34c04305911f01d221ca3c9c3a1255a12a488f8bfe8c633c4c3568b988b772de45789157172d11fe7e4801c87c711fc9938fea814b192c66b401da5c6029400e8bd50e761ab45b443998be246948f543278e76300200ec0a5003a4b8c44283270a52243c3e7823d17f244ac5e492ad026e1b842b68bf7259a2fd2193c1270ae214a41938b5f0f9e44ac37043278a52191411e851d15d108f632286ac814b4b8c0528ae0827b443466f40a5910a4b8c53191e710761e6434d86d1014a0e648f5857115ee53bc471914e814b2d94052821b027a395a0e4c52d0ae21b8426e8d7907c63ea200ec1c9003a4b8c11e832716ca252429486d116c62d7c8838b5a864f4b8c00e81c9047a0c9c5ea82210e7617c460e8e40864f4b8c00e81c90b7608f611e8793129108f650191e710761e6411e832717f508f68f3883b0f321a6c368823d0c92452c4b992fb18a508f6318823d0aea2162318cc1723ce20f41b986e10bda0fb432b81bf0ada11dc87d824f181e4f4431841c983924b8c4a488852181072635e81c9044241ea0e4c1c925c6280e62b8c7d184107268f3883b0f324b8c8e6857110b10076971801d039225243c98529147525265b4873b1769243e5cc8e8c8f272ebc5cd85651d19072697181c917aa513c3c98221272a2b920e4c01d289e4b8c2dd81c910b344f48e5479398ae1e4c61045bba3ce20ec3cc91cc839315742ba856d03910e669ec88148393479c41d87991e26465c0e48649064f505c62141c99e26479c421881310721e8c872883b0ff61e645838c171786307c4998bfb1ea615ec23f824126ba0bfc4ef82cb0732193419388590a4646c40e484cf0b7521667f59325090e058c71646898a4e384200ed2e3003a1a245da8bb716ea4ec47234689a5c6007435e834915c208847f6401da38e4b8c2d386bd069243040b0894903c6243c344801d1f5a147c76385c71fda21648118a031bc543065b291e71076430471f8a3aa38f479c41d87990ae24b8c35e8349238e472c8e6c8250d593e966588fa4a397238c11e51c792921a2400e85c71d8e1462860cf831e253c461bd8f10904b44a413747eb810a02242ab40a5814a260c33b4775904a1fac3ba4f7b9d2e13b46794cbd997a43021b1d12306c50dae1848f7b06d533fe67f85231a1946e65658525156533e62f38cf8982b1b4c60a4cf98c8233e4090517f9a26183288cc66b0c7541ce066917e9ab71a4488c8426975b23cc956938917590f7e2ba8013023a0f7a082d073020921b60f1857306f621b25d6c10f066904160f18573020a356a57dcbad1cde2bea8dac1c100a144be6188c292132311a863c28111fd41ee1a48fec874f0dcc1d388fa8f271e4ca0b4fa98ce617747d481e50cb9348613d8d209b971b7c15b4d1393e6012415a4229858208a263ec21b12f92f4633c8dca905f15a496543d7a7125192191c56915dd09be3228647177908f68f388390d361b4413791eb17a208f45e18649188508f61c8823c84df431c8a7882f20f508f68f388390f4620ec3d683c1270212cc34d862f060e0f5c1918267047a06fc13786491a252f4663e864917a12d967ae8b649d1b1a6c36891e723d620ec5b293bf0c8a2d7a4f7c2e113dd2d965b28649173509ae28c912f04d5286650c8e8c98e3195c0df8c7107d93bfe32b85ed0ce207d496087249beb3bfc06740218d3e0082378c5f30cb21bc494b4ded9bda260c2ee4971a65625c431f46fd897612e437e4dcfa37229426e1c7451b8609646e749b188f6121c86a46b584f646d44d845158a2a0562333c5ed0d6a199c6fa8e9521f618c28e1c6a1060e4e4264ac241192947068e08a88a35b1a4c34791ad04ea01aa8e0c523150917ae2f58252a373292c2918a46841f094c127820f00d546de32c92970c761a2c4d7514181f2138a396c72d2281165633387d311b651ac13a85949fb31ad42f688db1fb23a52759c6d30daa2a1a4d7c9af23591556a5e8eb285bf1a2c34682df0aa946b632c91ad25ad385e6318c9b03962c6a0f9c6d30daa317a0ebc1f303ae385a8d1c7d9117e468c8dac68b00d516562ca83bca367106c4574d938c7a18fc2f984848cd327cc02282b488db4a2c6c980bb08d90abe15786410c7a005c33451ada51a1bda8cdc5691d3d455632e863c97ab1e548cd4555a2aa2f542aa51a78056120c67b46f18de2121437e80cb0b990b7e16f82d70c79349e34f869d1a4d469633d924c9beb199c35a88db1bea1be28d1c659018e19bca8f80291b4122fe32c88bea343191436e519f95061914545519d8c8a191c5fc506ba7de41aa8cdcd150c92308269dc6d10da634ea8cbcd6d1a092f6e322864717b51cae39580cea3270da41e2836903760dba8c6d32b24aa18ea833d067146d460e9b89031852619ba599c649166540ae9959031005240aa783cf071015432627a855489e7053c2b784f309061562855c0cd238542a64ae9240a05717cc81550a58da251724f7d1e123050abe4f782ae8fd7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8f433d913b10b10e166418d1116a61b5473f8d00864f479c789883b108a4f7450c87990f5a1f241c4876d0b522cc218ac315003a017c139800d064e11fc1c2856d070e1adc1dd857d0d6e0ee436c92d7028a0e04133926f0f5e1eb441e87c12672456c686457d98f61b6496b8c7f07023d1c99c43bb98ba32d436c92d7027232ec1c093b7228e4ce21c3ccbf1a2234240e58386870b1b6c02f800d003a16341c2857d0d6e0ee475486590dc24b5c0a286f707760a7c89187328afb003435b801d00be15f42cace970d6e4b8c1dc865925ae3a6c1c083bb05ee033c33980ed20760ac483582670a3e53622becc7b0cb24b5c4d283810aee10bc63b4385803a003402f86db0b1a191c68881cb070a34241c3c8111a010e1602f8c83250e072c18089cd13961b0440b8fdd1076210c42281150f32204c3e493211ad60f3c680851f070e0e1402e85bf0afa3ba22c6ccb7197e317435b83010cb24b5c37b83810aee32cc34f8e2700ba205c41d816311ad11fe00e8b1f16622cdc35b865925ae1bdc1c08577165a10be36d869f0a461c448b49138864f0dfc0b4879484e709cc02f800d08fe10bc28a8326885f017c139842e8a3b3a0c33d8d6310b108f68ae823d0da631e2193c73b064e1adc12b849797ea1a7c501447f801a4b8c21784678a2a0b0a217c00d003a42c410c8abe871715c4977427380be09cc28a873b14b509ce00e805f071609cc7898a9523ce21143e4883b0f5a1e645c9876d16f109ce00e89490e761454139438b80be191c18a851514b50c5602f831523ce21143e4883b0f5a1e6400e92e3152a0c8e3b6919e862b191c00e82730a2a2522041c309056a27cc9888cdd03fe020c00981bb02b2119c7c8858d09024192161ce0117a9086635b88d10cb23aa410c42af99ba4e0c0ff4273a3ce21143e4883b0f322c7c58a91ff29ee42643e791d901c21df202fc273001a380402f4273801a017c32282730ad2158439d82af00120c2428a8b0320922c22157c73b0ac215a42b2840b081e20345818b051afa2fa2139c05f0c8a145433d840b10b20454457873b1e263054191405f8c8a0034356805f04e615a42b08b990d6e2bcc12bc4ed0586095a139c05f0c8a0c5497186bd0cf62164205840f022a383c4578fbf04e61b5471291eb1d061a7c28f850d0a121b7c3488611055e2cfc68e82671cdd09ce33d840b10b2045445786ad047a1b4c5bd423d90b2045433d840b23d63a0c4a7869f0a3e142434a8fd91915017e322823d10d21ab413985690ac20e2c712805f092e10bc5a9847f21c1125e5a58b4708ff42641c482670782192c3e9442f8c8a1ab41c58e250ad215740068e9709da055c217852d1ae610d408a912d1e8a2d5a217c6450d5a0e2c2b492e320d6147c362883b1072206c87285fb130a0e3684c83891a8d017e2b4840b081e017c5a990e921de44b202fc301071a2c9c8a9805f1f7d0e362768cb1115e36a428f8115092e2c921c5c56915d909ce32286ad1e2619ec42c840b022a22bc6308272862b1914356801d06fe003418a81698d6e05a218ac6450e760c5436a83230ad22ba2191c73b1e26462c8f5431595fa14745eb423d847a00745bb86d506461914789867b1d0647ac205851f0d3e32c442c81150a1a331c66585710c2108661dc89430ded05a625588be801b00345c98169001a0864395801d04421ab423f851505f746b46148fd90602382c62242458a6e43ea10cc169001a08643958c46843300340b491e71e2620ec23f8799225200343e78afa82d308f4006411785f61652006c00d16de1a8400e8b8515e21b0441d87ad022e1cec9ae8b5f0a2a05a45bc4117801a2dbc350801d170a1b0441d87ad15e24b8c5b2935d0a2a44fc5bc40598d4220543e0838f13de52a2006c00d0ad2287a006c645022e21a410c82271e2619ec42c840b081e10342fc8115062a091400686a11c8a1b0436986d502ee20e43d1888f00b222bc7df8ba6801b0454113873b003a4b8c35e8b751c1e2d6c4578fbf0a2a199c0068b72848b2bac4578e450da62bca08bc01d022e2db20a2c6f100d5045e00e8aef0ad2191439d8e4516ba1b5428a8b7680b31a8436088450f9220ec3cc875713be3f74968915b0e121c1c1c6838b0e1646ac0a291bd1d85003608a82190e761a7499c894f1076210442286d30daa1d5c41387c91012257c0e5811725a2456c122861b0c3201642588709001a1ee43eb877300ba10ba4afc8af161d202636a86d3178214544af46818cb21f643378477101119ee340867b0cf24e5a57dc51518512bde070847894071cec8b888b917ed27166238cbf166e320c35082ff0706231442b8163102d257e4578c9092931cec580490f844a0244728487396662c1a42cd0510cf21a0c40b4825844a024472b47938a0e10d44af850482af13b40ab4433a1d243b21f7c55f1d7509de13b917a85a302ec85941738ac605ca15ec2d105790d763f5835c86cb1a94650409b81360d92041c0eb01050eb62b6843326410cfe6ae833e83bf0dec0ef834907dd007600e82f18fb2031c32c82f505e20be43378cf5075a1be43bf868f1722166470e91a28e5708844be46fb85fe0c045b5447f904a3d041374273a45a47aa00ec01d06f24abc23f827316a61cac00e82f506a207fc1338d9b0df619145c086ad15f51bee5cf8b371906) (ReplayFast.packedGroup 6 0x42246ad415789da15b42f3903902ae13541854595923e109a2c9c6b3083e13e420b8ce48b1b13746ea457d84f633741e8838110c61baa0dccbad0d7206e228ec6b9037e37ec309450b9496291c5278a430866291226dc6d110fd125e112822114751256144840286730c241d08339255912362ba811d1d82109a23cc5ed05b243ec4a344678a5e458a22bc11d23650d764bf91b506b910ce2078ebf1eb510be210850887ff1b4424a43ef861233721efcff71ff211244b242d189b60b44339435d8ada0d721c3c309076633721c2c6b719c622fa18ad0e906290d762768e02864b4f5c006432382c6481a18ac43307de40da17dc647222904f609e83ec858702741ef42bb995e115a11fc68d0d2208fa0d6c56f029a0d720d2c1a5035a3c0a0d2c1a503523cc20e3c0291f89052e0e3814a820b21b4082815e83bf17dc0ef82739ce2095a0efc08d0d7a17dc2ba801d04ae4e4c17a88e31e22077c8bc8d17091a53e2137c5f704af08c400e423f935e01aa119ce5f0c2a3a1a0e6d0950c2a40920e3c28119d502362fb808c816b14b47d2408d803202d4046800d042a25f400682150e7631045868c31177a071c62281bf139e099c17d8c29213227120e3ce0b26720bf41808845185205a613d83d0816b02d408bc6a11e52003205ac08d003200346208b11016a06fc1f68657046208cc96c8e13002e4f5c6d040b5842a311434e8399238a4ce413782fd060220e46cd8c2921ca30fc35a8cdd1132311a046c019011a003410a897d001a0854434826f016a31140df8117139e099c89740b5801a08547058301071630a2046c00d042a21a4006821512fa3f2413740838cb24af202ec50b009601668ca811e8033003410a898a801b003400c92e315750066971800d003a016400c93d900ba020c046869f0d82210c40991eb0daa1b4c16180b502d2071c23f8d2e838f4b8c00e800d00b24f6402e801901060b0c046869f0d82210c40991eb0daa02d40b48859022a4c8428f886100324b8c006805927b20174046869f23d61b5405a86b719c6326a0b4c6b719c62c6a05ad2e3001a016400c93d902d10236971800d0032007402c93d900ba020c59e82c31a46456c1c08f131bd234a2041ccc519aa148c73f8e850daa336c7008c6280bb0034971805927b20e140e381cd01061b443698d2f168a34e40e5852307fe08fc02e4083a5c6003487593d900321c343e68b6725a6450c3f38c530a3e4e6417f8115016a34f432c8681010602320e6c1c725c6007400690eb00b24f6400c86bd039a0d1c0f58f1f1a9907363868b6725a6450c9f08c52838f4b8c0068ac480b3003497180590ad228ca02cd2e3001a016400c8ac50d3e47ac3698169159e1adc12b41699e262b8202cc169003a4b8c00680590ad200640e392e3003a003472286d315c20a9456741c7a1d6315c15288b9189d01660b4856925c600341c280190da2016453b4169870a05a4971800d1f0505a600692e316260bfc59e90eb0b4e006405a8b5502d22c6c00692e31c8a1b4c0e38b4482d30bfc36a8c0b0706437440a8f150076475c07087a508f20c9205ac6d11d0a0e3c0e6884a81071a4488c40198032192404180b502d24b8c2334169a5c60074006830902d2479c42287c9055e1b6c00692e310e6305c7998c0682d333145f18cd51e6a337205ad2e3001a0064041801d0db62a7413982bb02d202d434f86c11076210c42287ad10261f2418a8ae10d6e00741dc859525ae05141c08be4862b15f465140b5801a4b8c6448d291a461adc0e592d70702165405a81391a3505a6971801d001a1b6c00c8083153a09cc1bf816917a90aee5a68b3d16aa1adc32c92d70dee0e042bb842e84e7479c41c90e504e60eec70b8c9b1abe3222139cb4d167a385458d4083803209cc97180830ee909ce00c82bb001a0074971827321610aee34d86c1070a003497183231072439441d87ad167a2c6c1548fb3275604dc7398b4480330e1400e86490db600349718387003214544398c17180e0c540e5881100ba465c2bb856d1349073687287a318d5006600e92e3001a43ac3608839108621143d188130f92073415d849721d61b0442287c91086204c41d87ad0032147489f857d993611fc644451d8912456c69e44979892314c62b847f8a46218215dc76b1e760eec70b41cda1d62d344bd8b13163625f479e8d7b070639dc0e681f70e22096415d4387a5c60e141c385150ee90eee41d88450f321eb43e4876c870f4b8c00e800d21d60e1c36d86c110761eb43fd832307764b8c00690eb0d8220ec3d6879915160e0c38088c502c648ba1ddcc4918ae30b41528301189e139c09c854306b211dc47a4323a5c621143e4883b0f5a1e6419143878b4e4b8c0068b1310e61454360897d00322c6c422803b0706470c3e488c515ee0f321c2c01d25c6003454e43278da234b218acc1717aa2f0c0e590571d6245dc08a857b0a3e4c848cb427384322b8211ec0911ca5017e46886b70cc61bdc3f185932039003602f82730e76003411e851512922fe42b3867b10b2102c08a88af092d0b0e3e087c317a22052006c23d0c8e1b6c006801d00be09cc9718515058625245ed919d0396357c5fa423d803a017c1398315064e0e14356823d0daa38945cc867b1d06147442c840b0a3e15b408a850919fe19ac74a423d9432)) (q (ReplayFast.packedGroup 6 0xb2c32a86530dca183c80183690c2a3f2a104c37311e60a0418483ed06d20e8417c868b04120cda17cc3730c7612ac1b983a105f20dcc95683091ade19740de83d71422240419c933f04620074678861b20190be617c83eb01ee19da1ebc90117a60e8401b43aba92a2b9a1b8d2ff0a690dae36e90db23d50d460a3917e867f179435894211b4a033416e911b209907b60f68e1484130dcc1044335a4360a6e10a92e2851f0dec5c44265907608546ce420986120f5c1b542038712316441a90990e760f049c0871101c2068c1628ef882e30e041f7404786e609ec17a83510fa23d444f381c7008e082489a8cf71f22263a07ac5ed07da443482240e58f921e843da876c806f022401b909301ca121405d80cb20f1039601b8677212601c407d808901ea17242a88549040603942ad85e5009e33cc8c786572a4206fc9f3929d082904be1a186b3069903961019105042a03d42a4855100e203ec2e4813705c2424c01b808927ae0cd464f929d1436238c0a98cef0056181c97f8697040a36044b895230c7a4514325812f08164c140b88507067e457c28f869923021b1c1a28265051e03949f1829b16a234fc68790bd18350a6e0e58b0b16822d642fd8b3481cb0c7c36190591076210434286830f0e1f7414d85ad0b660394741429b86e20a6c60c861718090a6e32484a10e1e0a6c59d8455169d0dc6686861719f90a3e18f93dd06e250cc36b80e50b662c845f08e99196d03968258e8b051e0392132c2651b590dc68208ce0867f147c34c83ab067e11741fd837114b10fee1fd81cb17dd11760bb8aff16462cac594871516490fee0bb8e990396339a19fc33f16390dc686783d50f8205dc3cc881525f6192467493cb187505c608a8501105a0eac0bb831d0f3e1e843ad86dd15fe05c419f81cb21390cfe0bb8bd91d3232aa19ac203042a03d42a4855101f60b8401b83350cde0a9c319860725fe11e492a9245067e494494f918102ee2a9452c8e9914510cfe92282a7042a0b84a8d837f126e061c9b586b30d8e0a2c8c08a9321a229ba19ac0f50a921b82176c57f1d55080e01b86090c6619ba0d6c68b0d260cfc5f940f580a23f5c2a392e3006e03ec33786e10c660a9c31b81bf270e03d40e081ad253e0cd417686970d764bfc05e41ad8a8e4b8c01b92150dc20a9c3b780f482a3327c1b840f5897e01c407d85a280e300dc337863301f6130430389530c6e19bc26092150cee022403880f50ca2354c02840718cee1824044858d0cde2494153856b098217642c8854f00e22e2c0c3837f05da0dc201bc089096a179c94c92e308ba254c1fd8215009e164c2b584e1124a07d40d684ed00a233d40a481b102a611e40a885d70c3a1a64015851f08d214bc0908203045619b41bf80370ceb29447be8a3e8b27179c97f85928c3b18dc309d36f0ce106b602792b524b208ac0d64599948a292c51d8a470dee294a26fc1f509bd164e94c92e3096a254c22e85e701121bc4276856d00a216641018c991b4a164c29a4599a5c6117425a929912a6179c2cc84ed00a211e435980fb030e14d41d64599a5320fec25a85e725c6254c276845d00a211e488d85cb09c603e4079856d01f64d4435d86e10c3a184c363859886430c8451e461d8c3a1b1ca688701149518760288613a64206041d6459da0b637dc12e90348b330c84a688a3c88f31a5c88781110915117604485e708ba03ec95881f517d9117625a929912a6179c2c892ff28d908be151907f045d03ee3bf8659097e4a64337867112a6166407d440789520de42ce405585ba015430e832b0c4d0d76234867684974ef4125821b17c5082e8df87ed23a104963a581250d72195c1f6820b080e120ca6b847884171ae42f68c0904163ebc81c86e68417535c35c813c824b17b46048efb024a077c0df82670cae15d435e8eed049e42d4309862b1ebe3bcc638868d0cea115c5f3835d26fa0d2c1df908b0ebe1174795912e824b077c28f85ed1812195c1f681bf0d7a3bec3b48c7304160a049f386130c560efc85a812521f6148c1ae83470ebe29c23b4c575023a10d4990868d13a11b9e4e886b918e1144e28987691a511366373846e876f136483c4283aa2608c20e8c74b040a0a0c9b781d0846f196475487d9018e4b7407c84b5046e0edc035868b17d64b5a1dbc2cd187a16644d2877f0ade0edc9b6800c846f1f6496e84b5018e03e432c8da11b2600a400b8409059a30f41418237076e00341bb88fa8f4b4c443498bba8f2b11dc2a0477d90c638523a2c22525250c4e189911a8d0317b431e829d0461144e3b48f0c88631a04218874504b2370c2898d888e8b36cc2898d8688631d1412f825d086106d60da81b71dd51a0634085131e2e22a46c5476b91462b0a399cfc3171d1cae7fa905504be379a385c95d224d07be6f78a22832f06640f781968563093c3bb82b08e13363c284470194a615fc52346f78c921c52378c0b925211a066e18fda8cd73b1c43d914c83e310ec21c80bb03e1199e24a84388cc72acc572842b1595186e4378a6685830b9c74c41fb83f60b043bd41d78832356c30341d583ae0754220816582ca3d5c0b2938d1d5d0da69c4934b06d103960728f428b3b437c84741ef836207ba2a5c54b0b3918669b691548bf7148432485f9899a0ffa2dfc40b253116a6185860489ab) (ReplayFast.packedGroup 6 0x19244174087810e431a018c031178d1d3e1bd8f668e2b1b4438a40958fd632f201cc03901291ca605e90cc8e1f14bc7e74701a3921612116c309045a367a37eca590e522a4a1d1c2f506ea09ec1d1830f1ea10e8e1d18cdc8def1f0c8b743f993ce056219fc55b278a3ad41fc833e8c27184c97146d78bce2eec50b848a8c1709041a4860a878f345c4b584bb273a1bc4a369127095219641d183c68c17182c76390228d7704e454446558272350c98d4653875e0fba319c9cf0bb118963548f8683a34b8c0e8821083af075c0c34619a66a061a2c7c795261912162f394f50812121406680bb019618622c2c65904224c34133893101f5080636986dd0f6a216ca93931b0b0a08043bd44d9845a0d42152ccb1202a22ba119c2150019078e359917a83bb103c3228221279e44a2082c29b25f5033e1198e92817f0a946cc858f020a02fc0ee8c8103ca31d406740bf98ce138408284d9017e3a72082c4d90b1e229c43a856b019a02ec06581e318ce12d437e84bb020a268a0f1c0cb0b1e21d42b581e30902268a2d7cfb51f6211146d644d98ad644820c4cd3704422eaa063c47b15bd000e001853109b2062451b852d27c62b2456d851f0b5e2b9c96e80c705e2132417082c9154116be368915089b3000c29884d9266a2b7a26cc531000613620c4c531000622f40eb8adf031213663228abc8313535c0c4447b844229420c4c52d0a62000c45e81d70c362b6c0c4874b151d062660585651579000e99a85af0a3e11ec362883b000613643198a330312043c5454189958a1fec3cc8189159e366c3128a628c67221426cc51f0a5a16bc001847b158a1364362883b0f32535c3a58a6315161896a778a4c89b32a74362884310264f645198f1f18b63d544a085771d462b8223dc00308f64cd4562447b8c4a000c2d7851f0d3e1afc41d87990c663d346648419042a1364264847b063a4bec08a88af14e518ce08b8a768c4b2214001851f0d8a4cd441d884514ee2a743d687c912fa535c3a58a6306762a2a001c5af0a62147c001808d03be1b1441d85f1068e1b1441d8d65137917c6a6b85d19c7e296a001c5af0a3e1b1441d800307c6003410a85f10ba228e455f8645222517463cc8e0123b2125e4de8a8287c717dca6b8775092e21a2001c3e30b5e147c362883921ca000c31285d10da226f441d46258da220ec2fb85af0a3e26f455a874707020fbc440877528723a12001c69b0da220e4872883b0bee003410a86330612189434d8cdd04f60e043a38e3d00062ad2319c6d11072439441d89bd0ba32ad454a8e1515050f8e2d7851f0d8a20e4872883b0a22284444285d10da21a6c31982f51b360f8ca1c8a87195a2ada319c5f70c4b1dd464389bd1455174654886d5137a2afa2e2c12515b116be296933515ae2ae432286ad1495168644285a10a3e23b420c80711cc9168628f850d0a0a0364348894c81eb195c07a458da68e04bc87f4511821e077a198d2c10cdd04b66e8812d0896144485c40718bce18c4038427f8ad20e82117c5d10b8a26a2038c5710bce4b8c3708071045e1902090cabd0ea628da038c1210ce2284c33b84e10cba179c0fa860700e2541413f81bb11c90486509858d024218940388571057d04865ee8625221a179c50992e30c0e01c48499105248a15c499f85af00d6048467c8ea70cb619b427680511846387c2d085dd066214048c08143145118c6a8492e28c4b4b8c2f38641053a2f4a30ec1250019184e30981208bb3548475c408b81162d6c1128b708b734ec45da821b1841128e24b84a285d30ba44b981cb049516d652888cd14a5041680381050d1a18c22d6c0cb017603044fe4593849e043c6fd4591869204ea116c5e7177608ac1168a17090600aa2a8c215073105fe0e589410d8a0e0471d8842808b0114084817f023d136633b92350c0e51d420284d88a9f2ee45c689e316fd143ea7e951b18790bae2c18cce84fb36fc6f241fb88c64a620cec27d0602429c7878f93071219343cd819d05d607ea269c3890781130601b8bd2897b15bc97744a394c6086c52641f982321d3c0fc4493a036166a04ac4a30926110404a41e98a6e43d2086d46d03d1036608f810d0a09025606c84d3012912862da893c893f1f04a61447985c245841a941c183824ac222eccf9253111566d5821088631b5436e87b51816085486e926f018b0b8413380c4882b099c10a90a687470bd41bc896b1a2e12ec1d180ed0a1d101e0aa91a687f70bd496a93b70702099c20343a18c921c321cdc283037d0da686a94130a350cde2188db8805b00b401a8d8285f315fc9058f0884ff12e47e94015802a4a82104cc25185d06e68179020834314dc2cd410f92020f5c118801d034223cc13f92ad06e60e84104863705f20c246b78b8b02a628440dc888512020f5c118828106720f2430d8337021e403c99f8cf0866f1b842a48fdf1fe50be633983f107d5043e1a7831f0356043a0dccd6f06e618042e48b8b1be906ae16584b30ee61b94a81410f85960d3c18f86e10a92043c78c81ab07361eec3de81b9096243ec80141b985960c24329862505f1068644288f3041218dc31c890107ae08c4508828107420dcc184833907920c7c24f85b9097a12fc240801d0372186c1f2933f19e2403c7f9834f05960be441487b707363b5c0d08f9685f3))) (q (q (ReplayFast.packedGroup 6 0x640108a911512089c41d86d1092d0066545822f04ba42d435c80190279097654582271076206c546825d14aa006654794d70031097650281d6845f089c41c90e5150a00845488a8f14d602340ef8a8314fe1914a038a89024a090c54693a114a9089e0108a9123ce2a3a00cc019150505de33f86c0804300845458071150a00845458103151e4b8c10a8a891c4e20ec3fd8799063a0c5c08a868326422a0c54389b116cd00865478a850d3e05dc54491c1020600840ef8a83068e3582010ca851c4e20ec445888700422a1c990811508ce4f0a081c0030a69008618f8e2710761fec3cc90d50af24b3440884e710a600841f991a902061d043a69243063a162c113870282ef1a7c05f8eb3150e1b0439d883b14aa535c5128563102a191454140d981b214320b7c0e302de297407a8a65230610ac0eb85f7044208c480241718b9e08ba0b7c2430ae217dc297832081c705dc0718aad25c60cd4549816f1562075c0718aad00e22aac10a952504ba2acc0c3869b243628a41da8a811fba3cec173817084bb0cd40b7834d1562075c54980e3155a225c32c82111df61f8c9869389155e0e04995902304fa1a7412e8710866b05dc0b78ab101c62ab4508810f15660cd4540417782de0d2453781d701c62ab42f392e303ea3bb46d2813b155d05be0718aad02ee142c0b7916d14de075c2a88a59194e1924552416f9526038c556818b15664b8c10a929902de29642f2822b0dae2a020b7ca9303ae038c556818b15664b8c10a92990bce0a1417386fd27822a0453794252795038e2da80e314b2191c0b78a930bee3b9c559817722da02f453793030f2e1e848e486dd0aba1b84471837b150228a44198563026e2aa22dac0e314b217dc7738ab30a522ac2071c16f15260de42fb88970dc2157402381d7150208840718c0a82df119c1e485f71dce2acc0bb85ef14b23bfc3238aaf0bc2075c37e8ead15023904661855d02de16d437045ef88ce17dc7738ab302ee179454089cf25de2abc2ae85e1154a191492645e587123e4c8ec90a705c21e5c13390e5037e2abc8f0937a82e305c452c45b586ee28a22a8c07122da0f1a285c0711556159455244678442075a20fc6450aca390a1e2c81b0442265219fc07106431e4c185c68d0425075e522823d03ae02cc5268565149614bc9238321149d08f60598a4d03ae1b6c52888690946157411e8a4f1c4a4bbc51f423d94a2075c36d80b3149a21a410a861c83af02cc5268a4503ae294411e94d70946262a11eca510166293452286450aa200320ebc1d70a3e29149238a4f047a45ec52388ed0d9e04bc442830a847b02cc52681d70a3e491c52286450a160f140eb851f248e293c0598a4d1486142c2b88a470856291450f85e50cce28ec25182311bda08f20ebca47083e0cfc0eb8115016629342da8a4f08ce4dac346869529ae45ec6bf84a30462400452145b5867e166692480f4883f16d437186d1067e075c08a80b3149a2914322830b149e2274525857f249216648cc430b81662934185841e8b6b294c0c5833f94a202cc5268a450c8a50cc10a800d29ae128a0ebca47067e075c528834d0d3e4fa400e41d7867e075c0598a4d148a191444e8a4b0b6a294c35788ed0006290c26684331ae2293c524865f0f52236c27687050bdd16d60598a4d148a191436883ff1e2a133451e81e314850cfe0eb80b3149a29143228a47067e1af444e85b514961b3c1ff80030b331334521433f8166293452286451e4e29420ebc1d701662934522864529ae1d2c19f41d783ae29440598a4d148a191443c859906161794527852f00063bec5258a43148e17e452945e5816629341859247149d1666059884f143e29145268a3b094647f40488e5500061404521840f121d075e0598a4d148a191479340b380e2291c52585e514a616640eb82770afe02cc39445e583ae292c52380b311d916660eb82771486292c2908a4683af373c52881d7147a0a6c6cb41d794a2075c52985990d6e338c14d86748b331a7c52341d7a5c61b8c43c859903ae287a2ccca5125ee20ec10a8e31147e1e6452588790ace3a1497d8a3d148a19241168a3a88cf14bc298850a8617291c307830b0d5e45ec752850a86171914529830b14961c54219864b148645ec29886cf1a2e04ba20fca1f14a61b442fb8a3b09460c2c2cc864b254a3a62185c6d10d5217dc43c830b148214bc2b884670392238c37d8a430f26139440c43c58ae643cc038821f067f28fc2518c0a864317dc2ae8a450ad2158450f8a4909da14bc22f8cb1022a102c8798a3b09464dfc3a2430b943e40643688a450c8a3a7c4258a4321ca14cca5184dd135252bc51e413389464762059c7690afe04cc2ad93c50d6217940278cc90bd213e4521833f21021994059830b0c4619ba099c57f0dc614c45219017210204cc19e946d067a4ac46854133826614c48409017148617a4359857f083e13e418585e701661822185c0bd22bd02ce34b910f061a0c2c88b80b309c504ce2bf86e30eda1d9c29883432102290c80b918128da1bc409983c525620c823b6c27722da0cfc52790810ed2062c8b6833f202e1d9c521851f085622145cc876d0cee0cf427e929f23011db62bf84c928da0be4958864b29c91da60c58a5289b3284c26c47458c8e1d12158c9c905610b0e1be82c28ea7) (ReplayFast.packedGroup 6 0x36486a408786ee50fc04340df81be039e3a5808c81bf023439d80e701be535c5e540df81ce29c436a80df0c8a1a848a580e701be19143568ba081cf037c32280e70daa2d9c083410d8d5a2d8a083c08d1c4a1712073c6bd0031037e55a869f0d8220ec2f8808c81b304dc23b87a4810f115c279814f010e034e64f836e81430ddc27684f3029e2f9c2468c9e809b476c17d4041846a00be01485f504f2006a013d3d30469008e1ef8965089e371a00dc63d1e96190200acb8d15f2072c5d84007910a006c003806d2a4a010491a827708b6213c06c94250a0d001e00d8027009e1b3c08683ad000e075c011916307921b2447694250d62005428386df009a279c11881c7046a10840988285040a10fc405817101421fd487d925d0176032c88f8f37211e05647de816501a60f6c0838d6701be00ba050d1630d9e008c0eb86c90d6227244f3813111da05c4003880b009e08d410281c7084208c4347847301ce3bdc22d83e507b619b47de8fc10f02058c0b5815d1c3229e2026c01b0d92458c35888ed021a0eb4003802304ee405c02692c50262202c071812d219901360039163078d005600a8503224220c2013c01b0d921c243458607109d006e08683ad000e075c8b188ed0036202c3848289041601343068026809b40247fd8dbb08a2038c92388ac804f128c1108a7715ae28cc5678ae106aa145417d401b8d9e047c026802722c61b3c08f816707ca075c00d841b0142008c08683ad11da491c13b800702e2074c09b880b08160c540d887fd037206443ce881f0a7e2b3c2ff8ad08373001c0119163286e29d20d8d143103a064453b85ff14f10646a0b912905ea298a0b8ca33147228bc51a8a230da23a8200dd24722c6047c0b3802711da04341d6918700350136281929e8037001c0eb802322c6006c40580e3009a148456c842b048240ca0b3d2470eed047e08f80070d9e458c36494250d6240a412a82531b6200542db83ea823f0ed4013c0272a390436003810d0ada059a086cd8f0d9e008c8b18939000e075c21a85070512047c00a9121258a4a7c2839247021a094c19b91bf11da41720b3d10b0d91049e6fe84352312141a003c1270ae20cfc4768167000e15aca4f81710b8648dc5ca8805002e49f4235417189ba26a2003c16702e2059c003949f0b8615520b3d1dd00e2059c0f284dd24b5059e36783e5293e075c8b181670322005c0e391010b3d0646a4f810d087a135c2ea416784aa03341cf401b83ae202c00d410d89864422061cc0b05f501367ff80e2804f211c5ca402383ae491c02680c3046222144278023004e384c20d8708818701340118885145a2ad45628ef1104a2972026c277004d008e44280231e0a01240508676804701b40138885009a008c456404d851211b2017c02f0941009e3679163154e2b1c53886ab0482009c19080c3009a07c48c3850c809b458c3678a71158e1aac12080270642030c553804d092e00fc2ed844c81870e04538866b21ae08345658f7907220bea026c88522c629c401393990f3a207c56386ab04820c8420585ff158a17aca8e916314e22a9c81e804d1aea112c765404d87020a24281804d0b42047c56581090722352c17d4027958e458c5388241110a28b4553811503aa043422980c30a123c140c88e5d02d6059c7cd8f690362009a0c8d0d713921ddc1588e6914b9043621c91870045030e3678885154e28b408a81d526422b1c8b18a7104821af40618453085e06e41ee81910ea23c2c2c58f212a021d243fb852b0b4e04322c5d16304aa22746d8445388a62a9a0dccaa7145a04540ea9163085e06e47828509892e3ee43788254885f2a9c516811503aa458c35e9351004e0324065819b04aa3c84a8087490fee1c7c29541b9822a37fc6b44027a642056487180250026009c21785511871030e05c8255092e06e478280f701f2030a0ead51d0e6a01d40f885db0a1202dc077892d03a911367668ecf089a3b22229c82d230e114a286c2931b89142e027926a892f36dc6e084510896409a1f3cec70eee0f9a24acd2919120e246624467892a446a1b1c6b706ea506c1d9941924da06f41b186f8886715a455b43ff8a4a34a21f9d1db15110ed62cf81d6836b06d446e437b9442295c0e58a60868f47645444335a76e058c8ed43238a420ffa190c2ff23aa4e6217dc25d1522098c1908019045e1ac435986c7151a29ac5448a850afe075c1208767207e45d449c875e845f0bec2ec8a83151a098c54483230c960cd40718613045d0cd68bd80188647098c5448019064613348bd80e28647098c544856504ba2a44190851f05f22a12190c0190d921acc5358a85248e2a341318a8903ae09041908a8b0ece40f4290827701c50c8600c81d70d921acc5358a85248e2a3412e8a910da217844c884e7150e32c4990840b022a1f5217dca8b03ae098c544825d15221b4420f8a8284c7006417d8321116629aca4f8a8d0a66075c120807109ba2a2c4b589a914aa15540318262864300642c682fb81c6006454180711516103c17d855d0ad215845128a8721e64cb452a811527a90bee54180e300e22a2c207825d15221b4400c82fb02dd09f6191886684bb062c00c422f951610cc542422780060aea00cca8500422a4454782271072439400c80711512507c375864b070200dc98640199516)) (q (ReplayFast.packedGroup 6 0x38dc4dc417386ea25d20b3c12d132d05968558d9282930014438812d024601f4040807b029227ec4d581cb02e6139c4f24149824601f40408deb025a05249688755229238b42b381670eb2450c3ae81231bd61b740028079137e1454322821513da4bec11689568293159c091812d00fa02044cc8e2d100620043da884d261625a413d89930c8a11744d04123824605d40a48165131905d645d86af029215b4977822e82b300144384149800a21c409188bb02920564505932d022a4c520acc0bf115505260ac923925a1048e0a48123095505c613d931119ba15241c093a70c7d05962b692ee824700141ba815902ca233c09188df0f6a1df20b2c07d00fe4b443aa91c902e105660968890829322ec002812d00fa01ec0a488d3133a15ac977896926161ecc3ad932d022a264c2b4817482931b44002814906ea136449289c114021914473856900fa020403d87cd0dba1f9c3ae849b227605d20a4c6d1117600140a488cf151215ac03c807102ca26044b680f512de466c45a414980fa01fc98d87af2286052403888aa829322c46b5890b050a22ec03c856b02ca05ba091c005025a01f403f88cf2636234a002c005024615cc0a4878523924c2c9878986829300140a48935024604b44d3807b00e2283c13689108293001409181611eb24cfa091c005140e05244fa815910061ed4091930b130d048e0028a07029227d42af86d3024624d40ac8801109a051c5078645138d056603e920713c105260028123126a052425e8986829300140ac8a0682470014503814913ea04b44d3812312c601f4040807b00fe060c4c38e01143a244471682e704361ffa0c1c07d00fe060a0a4c00500fa01fc0a4898703073e2c10d89108293001409689a70246258c5038f4f1102271c50e83810c92159436893cd1221048e0028a07029224d40028183130e04b44d384bd13ea048c35a8a1c830700140acc07d00fe3e2c4e382150aca4b8432292e3141d05260968005134e1d2c4c38383141a2442002c12d02b21d2c0024123871e01f40408e2d23ca309a075c0eb0a1d00160e1812329ae01f403f800502924c6c1c487ad0f820f3443b82e710f9052603e807f036224ea002c185000a048c03e808100f60efc0a481d3131a24fc1c7818283a7048c0028149077e01f4040807b03a6259c1c1818283a7048c0028149077e01f4040807b0712060e7c081831d01052603e8969135626744a288330f6a218c7918996800b048c0a4857729ae070c00281d48387535c48e896900fa01fc0ed4005838601f403f800515124c6c3d6849f121500160e1800503a61f0442e888b2986385448141d38c6e01f403d807f0f0e1eb498d88f904da184c4c041c3824623020dcc7ad2615001609194d703a6535c03e807f000a24740ed8968800b048c0a485c900fa01fc0028185077e24fc1c78f6c830b1acc11740058aee01f403f835707121a8c35386a51eda0efc0e183c305b63dac7b1832f000a3c020a4c07f029206140dc807b030639aa0edcf8b043623f20eac07d00fe247448c893b06ae1a944934185829206140df88b483a724ec4c6807d00fe06c68098914830b183c0a481b90246535c03d807f080206c40c281d513ca060c0e9831a83ab01f403f857f0d4625d476a8996836305240dc81230c1e10040c1807b00fe0c6c30a8e59036247d473141b180f601fc0d881d38a2e25fc70d41498372074ca6b86370ce212d4a8f80f9005230f40a48da083a718dc33741b9872618dc1c994d700fa01ec31c81b91c72074c31c922503ea0ea20dcc39329ae06e433882cd258106e61c9863929ae01f403d81b91c6a074e33981db242106e61c9863929ae048c0e986130371074e03e807b0b6619cc0ed9211228a388a0dcc07d00f601fc4ce8a0b151224bc500931b0b561ec20c2c07d00fe26745058a891daa1a8c77f88b4824720ac35792d70246535c0c281b90dea01fc03e8f750c7a01f403f85ed0bea22d42008f6f0c2a4d2c7b141b9a8961abc31b914d0386152c1f4418582461abca6b81850c6e4d6c8a68ced07d1061609181830e321abc03d807f1dd64d6c64e81bb077a1fe473083291235048ea6b81b903063554a6b807d010201fc7b882d70cb2048a0c1c183030906e6357808100f601fc7338e3303723bac8a6854d0c6a0b620dcc6af00f6020403f8e671c660fa416b81bb19da19642e641b1932e27941c4897483234c2c4b44171a636222a0b3c07d00fe47240b3899913f64c6c4bc4167a392452403e808100fe38b42a192f913190566121815882cb14cc8ee84dd0ca226a20acc8c706ee01ec03f887d11164c2c3d8878b1bbe01c4458412d825a05640aec52f000d05660ae8935025a01ec03f816506e6261c98587b10f16377c0ac4165a67e04b20aecfc9025905660388a0e825b04b445588bb000e147c03e88a50a62227c07184e70af2481c3fe88030fe61ed48b5930b116a222c19c88e310ee220c27e889b0ab6077445840cf916a056403d807f1cda18dc0674159810201ec744412d80fa01ec455812d136e261c98587b10f661f9c3ad925111e2159c0ba8115115e05642b691211269056620580810ea6271a096c12d02b245b44414159936e222c98587af2286505c43b412d8ada448443e411f8ade43ca083c69109e213b4277802f0b760b0c01540d9a59a) (ReplayFast.packedGroup 6 0x16c1c391e700f61b0202dc05b042a006c03c82b503fe00ac002800d097a027405986c30a3e1ad405483c9097a00bc1ba827b025a0b4c8c9869318e62eea03cc02b0f5a0014360869f261625d202dc02b0f320014027c177062d006e01587ad0eae001403c807d00fe016c040804f0e76026c9718215003602b4360867d0d3219fc0ba815706b225e200dc02b000a02ac3ab802b00b60204002804f0e76026c9e2801b0ab5026e0548a0125a223aa040c00501520f2499f807106fe020404d88b5216a2ab44ec85250015026e99c80048103001404691e70d82380403dc69f13c9016e01587ad000a016c040821f00f6048a040c02b000a02045008e2713b10206002807ba672049445a405b800a1af40e88618809f02a449792d1119100ae01587ad261602a400288390fde210441387fb0f320f2403c807d010225bc027891900b60c7418b92fb022a1a1434382fd127e262c4ba81230bce4b8c4fc822b136a1a5c9a986b7116a12744c68e3712f215b4152932105be10648c6851f12da45ac31281ab0399016e3d6930b005608549718123044223e2027c7ad0f0e01ec03f8ddf02920a6c091402b8ff61e643c3807d010201ec03f8173009e00ac10a831d062e045434388af00b6052414c8165137d016e03e808112460414495402b809e05cc002883d0ff61e643c3807b00fe4b8c006857521e200ac0b68ddf1246016c495402b86ee01e4457814f09e6047408d8c9f1dea00aa027c1730152001441e87e50f0e0f2403c808100f601fc205801b25c600342ba8377009e377c491864524ea018424d88b5125615942f6814f09e6274c4978ec1193e3dec30080bf21ed013e3f2808100f624cc4e186490936087c2b28a008037102c00287990f0e01e410a8913009e0c7418b92fb022a0bf44ee8183082e10640c281911242249c29280af01464c7c074857506ee39d4a34814b0136006a057c419010201ec0578e891d1e39f48868909019e0ccc30241918f0e1d5c05483c9000a1af40a48071046e270430c92d111b106164a58149122d060e4998149138505d63fd878700fa020403d807f0a861b6c2b18299119105ce1ba84ab0152001442287c90f3205cc10a82af001a1a5417e86930632348479241738f3200140b383750ff60c5c343816d02e626e44df80d9267e27020b9c98b000905b603e8081138604144f6416786a2085418b82fd09b2367a0b2c6db0a8505661168018829301ec03f8248825b02a41e4827b19ae12f40b241058ac2150a075c0791df502ce00286a10d3e2542057c08100f601fc74486371cd902ae99c88b48153001405480ab003a4ce445a9053037e195c2f682310b26276c30340ab815220ec05980af0f5a366c2b680ab11c6048a055c7ad0f0e01ec03f80aa815f20ec3d687fb01d608543cc807d010204b40878a110246041499f80af12f226347168a88825b00140ef92fb12b5048e9858980820b1eb43c3807b00fe0de4055cddf015503ae00e8004816702cc1eb80eb09b220ec471855d25c608543fd879900fa020497d89572186150a075c5e7051e238c03e807b00fe029c5e9840901d6006c2a48e2881d72f4c9718281258a122c94c40b390761fec03e8081015a02bc0388a8901660de4508898d1c5a12ac4bc40b3a5c624643c3807b00fe085414c864912dd02be0dc883a815b1eb49858799020a24fa055c0050a224c2c48c40a981520a6c05589a0815302a4469807d00fe3e2c3a589688157088447e40a9800a0584054899d00e2268404689930c8a15a4006821500fa01fc7c58f1312d238044d540a9800a02a441d80ab0a46265a055c6c5000902a60028161001a08544c9807b00fe1e1c3cc87ad0152092448e40a9800a003410a899300f2064497d8945045a262c4d04005825a224400280a910f9001643b80050156220a002c005042a4b8c002822504362432011c7ab23fd0016054812d015a3bfc054823100f6395c054823111761acc002812d010201fc8dd80af00463f449c48fc710ee03ac6da4023815200148dd8983004502be8bd88ba80473b849958023112902b605682e7016502b60ac807d010201ec03f8295072e1e243c2878d0f161a0c343914322921d6c3e2847d063a4b441ea811502da150c6c840ab85fe01ec03f82e704360e5a054c0050102048c05480ab015a238447388df21aa1ff440191430f6a4c2c467836311964bec10a8514815b048c452812d112202a405588bb1156158c03e808125a2072c3aa875b22921f1c9758540815701e445d80a90d5e02ac2ae852f1a9e15dc0918005015a4bbc467856312f102b645d807d01024c2c98a87b3022a200422f84e50a8a2292055c8bb01521abc091807900fa02042b8852f1a9e15dc05588030a822292055c0a90ae24bbc3da930b04b902a646081490152048c0ac89e90ac604b44ce807d01562a241c4948d13a902ae0a480a9024601f44f48081015638dc4ea40ab829202a40ac812313d2158c6f58801109a3ce45008645138102a60388123025a01f403f80a9133227b499f837512f24c6c3d791431ad6241a054c15902ea060c0b389d90ac60a1405480ab015a02bc03e8645040205cc99f4183a67e01f40408e3710061ed42738563025a01fc1ba81910caa0bea0bac12d132601f403f817510061ed498d933f06ea098a0bac07d0102)))) (q (q (q (ReplayFast.packedGroup 6 0x5352093c6e10c0e13f4364810b1411048e977856d0749048650985a8823312e42d64015802a153a085d3351a9204641a0810b004104662a88348821728441eb86bd030e003410a8105809e20ec3cc805a82071adc0bf4101a9ae115205ad0b71c4212cc1c782ff0f921e8438983cd079e4bec89b80e1034602d207dc3310ce103be9b094da803304cc00c40eb973a4b8c027883b0f3208548ec86bd1426056202fc04f1076205478986d315a9013e02f804f00e21b0434f91e71a522e9435686451a01017e02f804f809e1b0434e869f23ce2844087905f1a55013e36280eb287a1b0434c92d707023aa434e869f266a3bec81d8ba31a4e331c9c58221009e1bda075c6c523ce3f5202fcea900be138496e40e984620032069c96b191e345a027d143107a013a067c36b0cf21a0c8e24005800a1c82063c005040500c600280308187001439740b5800a1ce2059c0050e0d02be00287ca815b00143c8403980725342055d075222241f2054c2eb19b5029e0dd81bd1dd5028e27194e71fe1024e0c58ad4811f001c9b2408195aa02040c58020810734cc6548cd281030bc404780831dce020463740838126020c649809b8cb2184a041c0830126026c10a92e3001a341469794090db234d434e86d523d6535c6b6409b812647643cb91c901361614697409ba3b21e8442287972392024c71385851a350206971821501024762049c09b196a19140f98c5f1336024c9fb8efb23d61a74668409b813631e439d898b179a0854a6b800c81370c0404980df0d6e0ee475492d7028a0e0481d826708f24e2a049c7e90d8220ec3cc91d9042a003412193f4812308845c3408f8d6a023c0388236811f380435e8ea91df608c41a2820f001a023c10f80de811f313c69a813b1751021e109812f1c9d01fe08c8101011e0e8201cc09f00ea03bc07990870e6a39f483e803f2a3a3b8c83a84ad007101f6002819f01fa32948d887410e861c8c3b1809305c6073a03ccdc91bee1854704403d84f6101c988402180f22b7c03e803d15b62af42b2802105f601ee3228c0a804301ec5338abd00f22b7c01e8adb0aca008455083a7021e2b9c53d86d127920e8203dcabd00f22b7c322807d007a2b6c2b2807b018501e699a8021154201e457183ed0cae17649e28eb927ce043c8c74079807a2b6c071807d00422a84043807915ce061c51b809106f20bd43e882b305f6099c03f8f8a81232af42b28a670bf62b22043c07d00422a8403c8187146e029c03d82fb23b21e5c8e483fb00ff04e46cd8ad280f3183c0108aa10cb2284403c8a7a80fb085497180c680f708f40108aa1139e043c571860b14f5016e8ec82fa807b0084550807115be2af401e8ad30ad601ec5718645047a088493f88230f42476402d407b8c8a42d411e80e30442103c706805b91c6006201ec07115be2af43228021154214dc01e810f047a0bec11091d90f3a207c93f904315c500f601e8ae70da201c453d86a705fe016c571807b09ba44742c8823c80f72af456f80e31032139c5644079847a0d243b0813a80b729ec55e807115be42d411e81dd01c500f601082f11541008603d8019004252d455e8ad30da600f40df83ed0cae273c13390fb14ce192436e878f00b62b7c8818a5080b7156c87a92e8807b01ec00c8abd00420f2445e8ae3007a19143248adf14ce179c1a8822d005e1ba411e834d027629ea01ec07b0032008455e8ad300c2450c40e803d047a059c93f8ade807b01f457386a3004252d456986d30dba1e3c55e80612286299c01e807115b608f41d58f1d0436508c173807900b60c141818271052d00f60028a67157a00845698061103a450ca5a86d3079222dc56f861b1d3e1d1418b82391562102c2068411060a0c0c08a86ff0e6e000c05a81191c9200f47ef859b15b602440e581eb1c9501f60108ad300f60064a5a86d31c021ad453d8a67194e294203dc021296a2af403d8adf0c8a11ec605407b85360084a5a8abd079222dc8ec8c0b0f2e19248e48a670c6600bc2c28ae3093a08f41a68ae70d460674811402180f62b9c03f802100fa2b7c2b686e1042237cc1ad80fa80ff01f456f807b15ce01fc08a91db01031c043cb407f817e040c990407d957a191403d8ae7017e2b6c2b283c90bee13b403e810326d604548518021010e356203ec07b15ce02fc0818a370ada2af4322807b15ce02fc56d856526420eb409381151dca5034823810b02424c4485182fa80f701ec00c86d1079222f455e807d00e22b6c2b2807f14ce192436e87c90102419c9008a5081030ddc0a784f30bce18c46d380d280ff01ec00c84d900fb01ec00c8abd0da22b7c322807d14ce12f451b85690e1a15b4276847b290d01f656f807b00322af436883c9117a089403e8317063a4bec17e811514f601fc0a78fa112aa26b40d780e91ee60eba03fc2250c8a28dc13f856d1c5501f655e86450f42450c36e827f0aca28dc10f8ada80f7294455e807b0c8a2b7c0388adb0dc60f2430c906703da2b2203dc389060220fc533807b07121b4436e843101ca28da03dc5650ad22b6c7ac892480f31a8c368884b214a4524325858e80b71b44160402b843a191c17387c90f1e530c1e68297269a0bea00dc5810c9a0bca002c005003620ec360869f23ce2794002801b10764ce407588b48037006c015800500f2) (ReplayFast.packedGroup 6 0x34ec09a82390d0a0c0c182924b081a1044059873d00fd01ee02f8d37182608940488d070c8a4bec3d081af00be34dc609822525f61e743f3881f00f634cc0488d070c8a103c2668f5b09322564571407b9826033c64b805f1a6e0894048807b1a0d033e10f804681230244023821f2801024664b8d0700be34dc322809101c6103c5d582211c1902460488047058627dca00852d005e0aea048cc970602017c69b8047182608940488081062e1e643e08bab29862214669409180be34dc6098225192e341c322840f1c19017ea8b8047028e545c0238c97021604cc66994bf25c6105456a4047812200840d58091004228bc0c58ad5019e29cc0238647044a10cc7bb4047808e024402f80210b1a05ba067c09100be1c3c0104091801a0854048898b156d026e42287c910761eb4a7b91ff0e4e532a048c05f0122017c038805f0ae2067c027883b0f32017c0069091042a033c8ec818525de0712048c0711689020e90f81b280bf020c56a86d100be02545668acf033a075a041c18b00bf011c02f8ccd19a6020c667819f0e76013c5ef883b0f32330404d8c5f0122476204dc19f008e060c1f78f3515a9020e0238133266a2b5497180e3042a149c97b8d97107620e461a87990fde0c5c66080eb284e1a1c8b58cd080bf017c69987e91686011c0418ad5026619640cf8183009e1f8c544883b07021e643d6817e8107017c699809b01c61fa404186c30a4a3462041c05f168634cc04192e3042a17dc04d80e3107620e442283bb0f321fbc3e48a8925f60c5c0b38c4d0d0a1a1c6068d19037a149430b916b174e1b94a2a408381062d0a04dcb43087e4cd40408083833e013c1dd81871511017e04181330136017c64b93fd266a038c0c4813315aa2d240e581b1079e1efc8729496836304cc023838127fe0fbc6a2418995aa2d240e58d1f0a42136a041c09b1a6e017c64b8083182606244d98ad483132d240c48c511d7a347a0c4c3090afa347a041c09b27fa2d240238647031251640414189844a191c3418d3b062e18443ce8ae3103e4d0a04dc05f01360624023818315aa067c027883921ca06c45a2873b16060fbc99b8b388363013c42287c91086204c2b381cb22b60e041f793171a361cec6014189833e013c42287c91086204c58b8b1903963214291847f1eaa2b5204dc05f02662b5404d8b171632072c99a80e30a4e38bc42188131eaa321204dc13315aa4cd40718e2f1076210c3cc881302ce149c18a809b039642847aa8cfa81372cbc58185fb1671017e1808189042a47643cc87c100be47643cc87c10f4221143cb90e5069e013c0cf809b15aa38c4a7b85b127550626006818923b21e643e0830100bf2d240e587710f362b541c0838300be4b5a0c4c00d03122d240d8813315a906c60e581ed1a3d017e35b8c50808f017c0dd804703620084027883d168604bc56a86d10386303413f8d02838b01c464941bb838606c40108047025e2b54038810f0376013c41d87990a5241c464941c39f92070c0d88021025e202a0e1c1b1004204bc56a8c6d05e506f669880eb1a5d017e02f804703620084027883b025e2b5436881bd0afe042c68d89bd19f506f602f8047036200840278843102604bc56a938105e60e0432584a925b207142648ac10b79017e02381b10042043c02f8a13090a003202fc1b1004204bc56a805f0377303c0dccbcd0f9e2d8202fc5a7008e06c4010804f1086204c41d87ad025e2b54294872d19262d1468d805f060244b490d85231eaa058c1468358836345b402341afa6be0202023c1af008e067e0468117189d011e0d7819f18a234dc0d883791a6e27dc5d591290f423f249fe86e1008e3dfc8d08d068363067c62889f703622eac0dc81c901c506c60cf8c1318a24ff43238bab03621b8c04081b983ba341a0d8cd3b194d06be0d7819f00e24ff4628810b1826351422a8d3b194e2eaa0d7c12f15aa003410a810b12fa01c45878c4d177e30fc0d7933501c506be36884cd0b7e10720cfc0070a5e067c04941ab812a2b3a0cfcacd03ae1b4404a8acf033b107c55b419187220c1c3d787b5107a1e9c43192f718d6346a0c3c0e9001a0c241f7931107620fe20c2d1971ada191c5fb4183801a08c44d98659017e4cfc15382a305a2364a0bfc33503c105de12787d282eb18545714173803a0d320b6c0cb01760eda0b2c4ed17cd056642f83510dae4a620abcfe10b8e36f20a5cb1b029308cc8ec414584660e7209dc30f1de904e673b833b045235ea099c65908aa3d9404d412f84e6042c22a82728247279c00e412192e60d1a088d1d91b2e30b204ac0950246044400383d907b61b2c34586e109fa181a04ac12f0d661b2404a92e3230a0482097c123012a546c22a94ad0981048e0918127800e534a091c67703f6048c27e92988247048c3638127025b17a49718121a5322f74090412782460d0c471809508aa19dc03886f121a60442091c095040e115433b867100e24cec365868b0dc2048c30486f10222536ca3692c5296614e443541238c6e2f4a088c4c1012b179c42f810b0c12181c3188123024e1b7c153812d025e0214099809509ea04442a98d510d5e0b7c01b41338cee04cc304412f825a182409382a70c0e19dc36f81230c62217c0978133a1ea1b32097c7eb219104b605e8609024e0a9c33b86070216)) (q (ReplayFast.packedGroup 6 0xac74b8b0101433d3c050405d9eba016406f804f10761cec789881507321b4c10a802b001a3d3c5344059843e028c27685f7001a4f5c02e80591ae5028e01586d30e760234027883b0bee45c43ba881480c715d40018107005e10d411340258d2206b2000c0250001008e01182a880c30884031900b00c23e642e980f70a6a13e427e80a280c30884031900b00c2140476284fd09f23fb405a82ad1cae03b405180b2816b03f407f8f1b12fe3d82059c1730041018e23280e304421fd40a0406181c60884322840f0c0620843ef84c900c6116428f88230f42207418e81152642018401540638442038c20786450c0602cc40f884110461de405a844b0d8a0314031826104763ff47f080f909f213f4051866d202218ac0ba40a38a5e1bc4a3694e7014633d480685531015018e062822101c6103c03180b305c23fb47fe859f09f2015433840c581c602d42258221201502d60718221081e4014059c7f51ff902ae04a823080d70cf40714067853e1b8201dc32b137500e60718ed3015600de25b8466802b002400a92e308aa01c42f3929917a618c401b921719f215b401c82bf11c64644a6d403997a600dc03894b301dd005600480710d7a042ca6b83450bce04cc94c92e31dda0564a2782150bd646341df8613006e192c93c829d007600e400a403b8012038c28f908100cd00466b780108013002c06f808d001201ac01d82430c8a02d201dc00b001201ac01d80b3016b479c2e8883a8077038c005800900d6479c41d881b10724394422803b011a103c93a88a10e9602d4356838d16d5002600580df011a090c3ba800b01be02fc015808d0486038c06291330d8a049410f883b1072312c06385e10012102c71f8fab1791031e39d8bfc818b103c2b0867a80d701ac005808d0e960efc35e834b007646e4362883b20d2037c0468e3f04861d9201dc00b01c601ac05990f9186600ea059c00b0103023412180de80771afc5ed883b10361e64a3d840f277a180a005c06b153a038c01d8081016615c46248525001620ec3cc80c504864bbc0a240c598921494005883d018a087c292800b10761e64045839c818b2f0c05f802b0da6031a059c081007601ac0598c2d0e96060a059c0e3007602040598c530602149c04590588167314c29390eb0d86535c42287c91086204c629852710c22c4a040c1170102535c531408181c645cc6cb86a10d8621143e4883b0f5a1e64a0b833b16fa1d2c08b403b81c602cc0408117018a30841ff85750d42024c6cb8f3f107620e4422803b04361eb43d187c902724c3c65140c5810202cc531838f05fe20fc0eb40818166038c62b8bc30da202046248525001620f40628571261e031e589827f18850316292800b1086204c629857f0d12310a040cc2d010211d2059c06b01c6535c08b8b1318ae02cc61683bb01024bda059c11718920dd408b8c570a4a002c41c90e5014b029499f8c52814b1baca0f8381014a1222049d2f70e610176276856d001a498c02e40818a4a312203fc27d0d7501ae12b81df01c63f24a6b800d042a01ac293807b92fa314a035c00d042a04bc0ef806b1b2e315a035c00d042a077c97b883b0f324bec6298c43099a366c7f5802a808f18840bb40158e6600548738eb6805700ac54c8885008d017e6ec80e28057017c049806b00f6297c55b864900be011c11281d705ce3e4c9e082fb14e60ddc184802b104649fc4468ad12492038a035cacf012a017e02380b315aa0404a6b806b00be0e14627405f80fe02cc040805f0d3a1b0441d881b1eb6011ca6b873b17ed01fe023805f29ae01fc092873b182101fe035804701662b5402f94d7020201fc6678c4f181e34d402787a9107621141c083b30f321eb43e483cd1706324a035c04701662b540808ea900d6031477d8d34818b01ac023805f29ae0494a05897c80d7011c0598ad500be15d403f831f0dc20ddc32c94d7010210fc080860f205603140c288bf0d160d2c035826721ae0a0c81184a5018e1ebc067800921b2103c63c40cf808e535c03f9476818f4fec02f40c5808e02cc56a805f0aea01fc37083770d42535c0808161199e303c649830112fa0e0c8e188170446215c0f080fd03f102ce02f80b3018e03141429517189e033c64980e11a6a18bc5d440e180be031c03f80b3018a0a14a8b80cf189e324c1838ccf071e06fc133819106a5033e03f80c7008e017c05980c5050a545c6678c4f071e087c09a40c5818e017c03f80b3008e033c12180c5199e313c697838f01d5031606280cf00fe02cc02381470bce52fc83f83450c6630ac5bd86e9192a408a062c0cf018a038209acd2f01d71d1c68d40e1818e017c03f80b3199e30d45c386330c5e3342067c0c72a2e303a062c38900be1a6c023921b21321c4410a80c4818f017c059804701be090c10f81b90e76017a059c0b3019e01ec03f805f018e14a45ef40c780be033c03d869b01c224a40638bcc81c3017c29480cf8dc6038403d805f009e02cc06740e18c32011a067c83b0f3201fc6078ccf192653bc8ec8301013502ce3a580468123479c42287c91072439441d87ad0552426441a93ab23fe134c0d482c501c212cc3bd407f80fe4b8c085951480ff017c03d825680bf017c03dd4d7008d017e0488d0700be34dc32289f1008e0584609822500f631446058c971c02) (ReplayFast.packedGroup 6 0x20c797824729da4a240864117801214bc185933c810b021408b4135a21a0142099c5ed0d2d04be75580230aee160c09b801882230684842404787da011c08886e0824b030c0fe405180160142088c24500f503260649164821b23dc08840ed81da378a04dc10d1db5026666b865b17e2197417b87d104f63f04188837506da18b405b80990852026c64f4123a0c20374831411f9f1e432c29d90be8117092c4b985b901160ba4134411781120292088c5d7294a02d2087c0bf289902061bb943f0aea020400580a50276123404d88fe821b35dc06e8edc821738146fc8da2820f3edc082cfb501b236b2081ca6114d20be452e4101802630943a580a880a301ec028404787da06fc2e58047131103fe05f82f881ef002c03d850681df057404340ed81b2421a075c4b507e903a625c92b280d310fc03440e38882038a073c4d101c5038626580e281bf111c07140dd888a038a06cc44901c5034e22580e2819f113c071406580ca038a063c45101c5031622180e2818710ac07140bf8a42038a05ac5370b4902ce29b815a815314dc0af402b8aae00aa052c5590055028e240802a8143054c015409b890600aa049c597005502462a3802a811b05540154081829e00aa03fc56f005501ee2b6802a807b025401e4071818205b2031cc690ca5017675281b480630374018404b8d6611a436440418b5e038a01ed17b0e3500be15581d68043443c013401d8316002200dc8511511005619180e280130024010400d829a00aa005c4ed00550026004800b002a1af430c4009801601c41be800d00124e7417a9251003a048c01780411ea2027402582750e9e0764069400980fe00ac031808d010215ec00488890d36003400a832700ba00f46f88fe723d60bcc41d884110720b2c3cc87ef0122318c66c899f1972486c89683951766006c10b807b0929024600680091fce0e24545408d80e2090c005408180e20a14006800913fe2a2466a9099243607dc048406380e201fc0048015001601746a08d152672090c4218d3d1026144c34480e3002a002450a807100c6002a03fc00b023e01c203dc5650a4613ac89c84870922133c06184e90bc610b41fb4071801615d489e800b0d7a005430c86bd04620d34027c4a31fd9005600a8ea90ddd005600a812f001a013c0518236809f535c005400d8e96002e038800b02b2003410a804f020a0052027d335001701fc02788450f92210c409883b0f3201ec0388387001604bc004800d042a0d1c8ec8c63191211fc58d407f801601ec097811700ba002461b8c491626315462993391086211440987c908fd002e03d8071001202fc2b8807f001614b40068c65008101fe038821900f70024040807b022e312203dc08100fe01c40048fc9001a0854046852300f502360048081012620ec3cc800d042a01c403f939d07460442040c07f00e20024027810f1076210c3cc87fb10263f24040800d042a476418e83471b363224291827d00550206004814a80ff01fc027883b0f320024040808d01360524631409b809e002404d83bb1515026e027883b0f3201c4142803d001223a458d91d9042e0242046c0090292328a040c07f009e2114004807104f60c241ba808116aa336c1e8933f1a79020603f807107de0e041ba830904f6013c42287c910724394004805d1a4e0f049c0864b034e3d4417083cd198a02a40b886e080ff002408b8071189230dc5898c5700fe0eec41c8c2d21ca0dd4052407f80ba002499c8c5480e303a4038800d042a01740998df110761e6418e81150bce1af4a8a83712641017602e800900fe002c01e86bd010200740068345037e1b9c127845704d50206040839a80ff01fc184851d010301740df809b0cae1b8475c8681001a15bc373407f81021ae402e807f216a04f4118821f0019020604086b913a202340df409b85460df4006408d84862494151800c8103017403fc5ed0d721a5c272804f10761fec0049039005622241f6861108ee144c29e405d8bda4f140df86310c66485a01ec6bd047900260048081007a0f8c006403d807a1914027883b103608544b04059915e00aa01ec009007a017402c837507c6023499f807f197e32cc65b8f3507dd01fe28880598012535c046800d042a013c41d884310261fec004805d007a026c6cd802b00b22c546418c7722ba4f0c2c18fc90a7e2a24291807e8137003410a8cbf2436317202ec03d001204bca6b809b00b2317201ec05d007a0024a6b82190119017601e805d0012037c0508c771512535c29181031629028601e83c9013700242fb94d7030500f602e803d0012320c1ba933f0012340468880df06121a7c360883b0ff6211404d802b02ca05a459b409b81b2002202ec3e300b302340068265009d00f601e91e70f9e0c0404d921a807b0bec00480e707de0e049c083c10c96069c1c5803d00563f9ca30403d861231a4050832500790026137800880a3154c015401980a200aa004c05d00121e6402c85f70d7a0062004c0590bee20ec42e804f0012037c26e90b50ae6028ca2780b30a3e175499c857715ca0ae48ac40b3809e3492051c0bf236e08fc39f84bf12a636a202ec08d009e20ec3cc881b001a085402e86450bf90176046800d042a013c41d8799103601642fe864710c9016602c80df0e76017405186db0219028e2b2855f0ace))) (q (q (ReplayFast.packedGroup 6 0x1a02ac055000d015e1968006809b0cac003404781ee001a01fc0d1016a052a01cc46f00d500d609a86608057360c06c8eee80230044865402981de04b200fc0d5000d004e39a897700ea396c01f80b70b29001e0268083000e04c44f38013027223bc13581d68023042c06c90af217214ec7c6400f823e00aa003c139000e000c094400783ae001c041800f29ae08c2007c175001e020c28c825504a6033437880290e360042007c007003a04a4234806d12ee05d400785c701e211843378157050a43cc03f81a1012d003e1ae8128800f05d4094800301a204e400f809f0e6a00fc2e3807512ee5494039846901d6035c05c80b70176004c01a842925660074041825502860694095902305aa05cc02b80e11f3e003c1638259000e0a14056401f827200e405c8255204602dc0ba80d1003a020c82e812b003e011c0eb81ef042a08c404c80d2803f04a400180bb08760344280884f00be010400f812301f2051c12d8170807304a4001809b0a0213fc01c409b8106007409c8129000605d406881d702ee408c0f78047042a071c118843901a64bbc03d84fd24b204340d0809b008205ac73d40d385f6052406988371db2058c7d14047808e05de09c876682eb02540944173a0c2038c83141238246375a0b8cd8d1bc237346ed83cb0a2e010a0b7c0cb085105b62bc858315b9022e0c086e0807b0cac30f4007800e022a004c03d0011012e025800882d3001c37640fb800e03ea0b3c007153d0596003870a82bf001c839415d800e1f6a0adc007032d0566003837a82af001c94a40f581ea00220aac0070ed5054e00392c0829f001c9b0414d800e3c7a0a5ced1001102f605e80088293001c1454147800e0a820a2c2130011050600388d4827b001c449413b800e451209ac00729f904ae00394b2824f001c4ae4111a84a0022082c00722cd03de363800881df1acc00440ed800e0f0a069c007077d034600381ea818f001c54a40c5800e2a7205fc007144d029e0038a9a812b14bc004407da946002203bc599001101be364800880bb001c8544043800e2a5a01ac0e9006a420c02e804320ed017602e806f03e23772037c05d006a420c063918720dd01760048035248d010e06980c51bba54748374035800e002404a8edf0a5e04e405f9077006a016402f80ef0e6a017473c8fa702d6010c213818f014e247a021c0070ed6030c51a4035801204e405f90770a5e025476f88cd01da03bc39a804300ee01bc87e8e7901a241747d3904f006a05ac8428019095e049c4bf80c300fa3cb2077c10d022102560048095118602fe004910d0a5e49ec8368f072109025683b803f01d9013699d80088093013402480948157032c05d80cd097202aa024c0e9000e01ec005808301de141407b8085025603ac427804915ba07ac44980bf020903be00480070a5e14c40f5889301d603bc02c828900824434938805081df0024003853101d614bc44981eb15ba147c005807b025603bc3588021020b001c0eb81051b5a3e6412f898505922a8a077c6631f690256004809501dd04ae939813481df03a407741298d9e0022077c04d01de01ec005879281df0024003852f03d6224c2dc82311f310136004804d0016020c22f8add03ae2b8420f8abe8103001c1be8197056d013603d90f3001203bc08a808115ba01345349143157e15941d04081800e0202043c007010e002205fcacb017e2b72075d51d007e016205ac00703ce06dc05a40e98012078c00485310d9e03560038342809f0e247ca401f9fc6102c6d7801f019e04ac7f4402f81aa04a200fcfe51fc603746d74011886e017a003c0e90012001c298815d02761bc4004804f000e14c40178341003e04ec3fa8eb50462189c008951d0d8e13e43c1862b01d629f41da413b8e4a007e074801e81d70024003853102ba51b200fc009005e001c27e88e30012013c1a080070a6200bca8e86c709f2007c1e980eb076a045e962910f100d03ae02783e1001200bc00384fd0dc1013e02780e98012001c01784fd2241013e00480950462013a055ccf500a100be00480070a6200bc2e3835c805f0024003853122da2214017868b0d621b1c6a480390dbe181c1f38231008f14640eb402f8012001c29886cb005e221436f916d06e6011c1f0837902ba007404a86710462128c0eb82ab05ba1e0c00581a1011304348064047827a01ac065910d0986014495b811e805f0024365815d000e14c4442908d0012001c370853122da05040178047052500be004916d000e1b840ae853109ee221409d814128da020c03d80ab2282022421489e7005d02ae00480070a62057404180bb0976536c68b82e10156128c08b815681130024370807b000e45b427b815d0a6204ec0a0808928da03a48a0810b0c86075c06e859c81130024003815d0a6251b40418089096a03ac5c581c70769050600480070a6201ac004807b02ba050400e81a0828300240a080070a62446c8b68e07080a0c4c886807b023e0d9c32041418012001c298871d00d504f6189806a827745f46e9411f8216190c067811e8273230c004412795b22b942bf8ac6821b0434a628adc821b160c0864117a00a03747fe410d8af62b0a047c1270011020e04a800880934cfc1ba8117001215c40ae8ea50a5e491c04a87930e3624143468695001626d4536808f0092) (ReplayFast.packedGroup 6 0x1a340a280070e960342003c68d00de13dc00181450016044400e8007001a003c01b8008801f0034003800b0d1a051400e81a100de13dc00184f102221a5401c910d1c0e05bc007400d8e960002003c68d00de000c2ed868d00de000c6c24005817601d2000c01d01d2007c0778145000203440024001803e003400080ef000e05140d0801702da020c11889732019001600f800d000a000400987970fde03bc037851f028a2b740038ac30a36108c0418010802703bc0a280830241004607781450bb608c44b98f9900120534030814680130684020815502da42e485680dd1c09000600f8005000e03bc0a28011002600040068a8900122b72000c575191a0df40c98199010651b404e80010151004e00f80ef028a05940024011801a007c077814515ba01bc0038005022a140427d84ff07e61e5c3f7801302ca0042009c00d003e03bc0a2811507e61e5c3f7806f09fe147c56e8007000a108c01b851b002d00462ed804101de01bc28f814521e60554009816d0d4a04940b340099586029c0278a30800f007c00680ef028a2b7400380a7003204dc077814515120e24011801b05c204540044007803e03bc0a2813f000b003400f800701d600440198a8915ba009c03580050aee041456180a70d4a03bc0378a8901d6002c03d83891d564564170885d10c61e643d680e5068e0aa410a81370e5602940178af4800b03ac0838033063e006400a813712fe068c0eb8ac3014e161c1c4812f1e1e21442c482e5006200146ca4027801601ec886805900a10046003801f01de0514037805d0095001e00f80ef000e01dc72d8011028a0684093843b0029005e0068a89002e2b72008c007007e00342bb814b15122b740b68016800f00cc08680330342001c00840178aea010c5d08389141a43cc6024007803e003401980ef00de0444086951d15120c040d08add002a3e14003815f00860e2484d4015a196381406c90b8802703bc01d8132800f147c27386a50da603bc2118f85230e001c28d84c50c52177c3f84011a19642b406780e31c0a027c85c400d8b4e018c047800d0342004c00b8011004e3ef40a380150106053411090ad201a033ca928e04804f169c08640158abe169c0aa813d01fe192c01292bf02cd0046031808f001a004c00b85a70342157c28f85012a3a13f400884c9006e3c140138155027a15e41b280ff002a3a4470290b9218a043c16584b1091e00b40298854804f169c0d08021821a3ef2008c08f09fa007ca8e84f90a02018c0068013002e169c0d0851f063e00443338467018213141268007203e009c4eb81d68023169c0d0855f020e055409e86a50af2004409b80b3291a4da4087947f03360b2c25380e7000a00aa00bc5a70342147c23b910d002e54740f4810702aa04f42738369226203644f54017a21a008401c807300ea005c05d83f48043443423b851f0b4e13242ed8041179e0552009c021003e023c00981610b4e00340d08063063e00d44bf802903ae04347028f491f7a3bf4032884901fa1702014c11b005100d62d380630aea008400681a10dc20df401a818f29d6109c34886070462128c04440358aea023c37084fb023a063400f808f00c600342d38021099215d42af851f01de06541be80830de2495c0a980b10ce20a1c3258102805351b40544021811e004c2ba85a7001a068401480210a02022c00740218042007c2ba800d00c6100c21c911b0196057c01e8193006900f64bf80a902260c343f040218106023c00f8013007213e428080630aea169c00681a101de00840eb89d7009a0ff46ab80ef0aea008401c808102d204042104029803e023c0098575001a157c03185a708ee443401c8501005e04dc0148ee1007a016c08694990f2d00f610a8081094500be280818f00523b82006c063003e03bc03d800b010a03ac02a802f00a2443401c81d705f61b540248067001a535c08b89d7009a015c34b803d09aa0e2402f4067811e00bc028910d01d60154031803905f61b5402481d70816041c28f85a702aa01b405f8567010603141e2880e805f002c03d85a700ce169c02a80eb011e018c03d800b00b2041c0348155027a00e4280905d0b920bec03680bf1e6e00ba036cfef05d901a6047805501d6169c03d800b00b200e4280905d00c601a42e48193041101a62d3807b0016019e08c849280b3130c886849280ab169c09f80ab0b4e4504028910d0032007c075800b011e018c2d380090a0204240338041235e051c15580550ce1002607580ef00b2020c285800901ea09441da4067803201ec04540638b4e0594068815d0cee535c09d404b81a215d40ae801900a205e40be817b07e2056c33b403d820e425c2d9909a806715c404a85dc804b007c077806f0c9a193c30786e30c9619bc338804b01f2019c03f807d00e2118c01e8063034e0bbc1288025039a0af4076819b0c9601e4029806d1f3a00cc06d80af0e2e01a2033c64b0c1e40c4048864b0ce2020c11884a301f60b3c03340918dc602f4325860f206219c433780f9034e09443c08087021a02ac271407f880201c431d85f3087901b684f86152059019e7e686152009017e062841f018d009632586710cde183c37183810dca1e040e081a1004a18ec31e809100cd00f632586710dc603ec0a782cf019207343728780800f00f4003403b8076)) (q (ReplayFast.packedGroup 3 0x284200800d000611c420d84730de6137a006c00b00a210040008019011a003403d800f0022004c8d78013002a011400480410002450433486e102b20d84143401581064fb2009c0070002141c02391410dc219c41af891a80230074005805108020024083800d027a00e400a81410da2102c23b807b1462000455c842525de0562007c00b01460142005c00d0012002c26180ab0126131c007810702aa04f40b380c3004a42ea007c0030aa9002e003807b010a00040058375001e0294200801d01922f1405e800308e210d420981510c6e03ea007c001014200742d1400b80f61b82004c00d011e025406840078002) (q (ReplayFast.packedGroup 2 0x4004815502ce030c8028e8720b60a440ac8dcb25dd002607480050876000c0048fb71f6a037c0718fbb12ee3ec2002c0e9000a000a003c0e9000600041bb85752249000e0749183000600740d080090042000c00e81a100021d2c074815502ce05b406190b88007001c000807b010a002c00c8051011a) (ReplayFast.packedGroup 1 0x3b8087000a03a400180070b8e0002003c0f309c5000600180e92a4a1cd4002843b000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29651 : (runProg 6 (evenMask 217) (s29651,get4 s29651 0) p29651).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z307 := (m.upC 6 0 [4, 2] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z659 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1024 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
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
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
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
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2163 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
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
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2491 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2719 := (m.sepC 52 (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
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
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3919 := (m.poolC true [28] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3966 := (m.poolC true [59] [2, 4] 0 1 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3993 := (m.poolC true [11, 28] [2] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4015 := (m.poolC true [11, 42] [4] 0 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4050 := (m.poolC true [13, 19] [2] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4135 := (m.poolC true [19, 28] [4] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4155 := (m.poolC true [19, 42] [4] 0 0 (by decide))
  have Z4158 := (m.poolC true [19, 44] [2] 1 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4250 := (m.poolC true [21, 62] [2] 1 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4400 := (m.poolC true [28, 49] [4] 0 1 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4445 := (m.poolC true [31, 49] [2] 0 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4481 := (m.poolC true [35, 44] [2] 0 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4549 := (m.poolC true [37, 62] [2] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4600 := (m.poolC true [42, 49] [4] 0 1 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4649 := (m.poolC true [47, 49] [2] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [4] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [60] 0 0 (by decide))
  have Z6023 := (m.poolC false [3, 51] [60] 0 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [60] 0 0 (by decide))
  have Z6195 := (m.poolC false [10, 27] [60] 0 0 (by decide))
  have Z6299 := (m.poolC false [15, 18] [60] 0 0 (by decide))
  have Z6311 := (m.poolC false [15, 27] [60] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 43] [60] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 27] [60] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 30] [60] 0 0 (by decide))
  have Z6423 := (m.poolC false [18, 34] [60] 0 0 (by decide))
  have Z6431 := (m.poolC false [18, 39] [60] 0 0 (by decide))
  have Z6447 := (m.poolC false [18, 54] [60] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 27] [60] 0 0 (by decide))
  have Z6535 := (m.poolC false [27, 30] [60] 0 0 (by decide))
  have Z6543 := (m.poolC false [27, 34] [60] 0 0 (by decide))
  have Z6555 := (m.poolC false [27, 43] [60] 0 0 (by decide))
  have Z6559 := (m.poolC false [27, 46] [60] 0 0 (by decide))
  have Z6563 := (m.poolC false [27, 51] [60] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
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
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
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
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 30, 36] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 30, 46] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h12 h26 h28 h30 h52 h64 h76 h84 h90 h102 h106 h107 h116 h117 h120 h128
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u42 := (R u106 Z2136 106)
  have u53 := (R u117 Z2719 117)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u118 := (R u126 (R u120 (R u117 Z2800 117) 120) 126)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s29651 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3739,Z7548,(R u1 Z5 1)⟩,⟨(R u1 Z828 1),Z4651,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u65 Z1698 65),(R Z5267 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2585 u58 58),Z6878,(R Z2585 u58 58),(R Z2585 u58 58)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z3990 u12 12) u76 76),(R Z7756 u28 28),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u117 Z1067 117),(R (R Z4814 u12 12) u76 76),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u117 Z1911 117),(R Z5540 u102 102),(R u117 Z1911 117),(R u117 Z1911 117)⟩,⟨(R u57 Z2942 57),Z7003,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨(R u1 Z395 1),(R (R Z4154 u84 84) u107 107),(R u1 Z395 1),(R u1 Z395 1)⟩,⟨(R u57 (R u26 Z1242 26) 57),(R Z4926 u102 102),(R u57 (R u26 Z1242 26) 57),(R u57 (R u26 Z1242 26) 57)⟩,⟨(R u106 Z2177 106),(R (R Z5724 u102 102) u107 107),(R u106 Z2177 106),(R u106 Z2177 106)⟩,⟨Z3318,Z7176,Z3318,Z3318⟩⟩,⟨⟨Z684,Z4399,Z684,Z684⟩,⟨Z1553,(R Z5114 u84 84),Z1553,Z1553⟩,⟨Z2409,Z6745,Z2409,Z2409⟩,⟨Z3524,Z7364,Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3782,(R Z7594 u28 28),(R u65 Z29 65)⟩,⟨(R u26 Z879 26),(R (R Z4734 u12 12) u76 76),(R u26 Z879 26),(R u26 Z879 26)⟩,⟨(R Z1761 u102 102),Z5302,(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2657,(R (R Z6915 u52 52) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R Z295 u102 102),(R (R (R Z4016 u12 12) u76 76) u107 107),(R (R Z7806 u52 52) u116 116),(R Z295 u102 102)⟩,⟨Z1105,(R (R Z4836 u12 12) u76 76),Z1105,Z1105⟩,⟨(R u7 Z1981 7),Z5571,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7054,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z509,Z4207,Z509,Z509⟩,⟨Z1358,Z4984,Z1358,Z1358⟩,⟨Z2247,(R Z5795 u107 107),Z2247,Z2247⟩,⟨Z3372,Z7220,Z3372,Z3372⟩⟩,⟨⟨(R u7 Z713 7),Z4447,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1580,(R (R Z5158 u84 84) u107 107),Z1580,Z1580⟩,⟨Z2451,Z6775,Z2451,Z2451⟩,⟨Z3570,(R (R Z7442 u52 52) u116 116),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3862,Z7639,(R u65 Z64 65)⟩,⟨Z926,(R (R (R Z4755 u12 12) u76 76) u84 84),Z926,Z926⟩,⟨Z1819,(R Z5457 u102 102),Z1819,Z1819⟩,⟨(R (R (R u117 Z2770 117) u118 118) u125 125),(R Z6936 u28 28),(R (R (R u117 Z2770 117) u118 118) u125 125),(R (R (R u117 Z2770 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),(R (R Z4047 u12 12) u76 76),Z7837,(R u71 Z326 71)⟩,⟨(R u7 Z1141 7),(R (R (R Z4868 u12 12) u76 76) u107 107),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u71 Z2019 71),(R Z5617 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z7077,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z621,Z4316,Z621,Z621⟩,⟨Z1427,(R Z5027 u107 107),Z1427,Z1427⟩,⟨Z2319,Z5856,Z2319,Z2319⟩,⟨Z3424,(R (R Z7276 u52 52) u116 116),Z3424,Z3424⟩⟩,⟨⟨(R u71 Z749 71),(R Z4527 u102 102),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1602,Z5215,Z1602,Z1602⟩,⟨Z2481,Z6810,Z2481,Z2481⟩,⟨Z3615,Z7490,Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R Z7733 u28 28),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z4777 u12 12) u76 76),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨Z1853,Z5514,Z1853,Z1853⟩,⟨(R u120 Z2857 120),(R Z6972 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u7 Z342 7),Z4091,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1182,(R (R Z4893 u12 12) u76 76),Z1182,Z1182⟩,⟨(R u120 Z2076 120),Z5652,(R u120 Z2076 120),(R u120 Z2076 120)⟩,⟨(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R Z7133 u28 28),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126) u128 128)⟩⟩,⟨⟨Z652,Z4362,Z652,Z652⟩,⟨Z1481,(R Z5065 u84 84),Z1481,Z1481⟩,⟨(R u62 Z2356 62),(R Z6555 u28 28),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3470,(R (R Z7318 u52 52) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z799,(R Z4615 u107 107),Z799,Z799⟩,⟨Z1643,Z5240,Z1643,Z1643⟩,⟨(R u57 Z2509 57),(R Z6845 u28 28),(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3663,(R (R Z7520 u52 52) u116 116),Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3754,Z7561,(R u1 Z15 1)⟩,⟨(R u65 Z847 65),Z4670,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u65 Z1704 65),(R Z5283 u107 107),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R Z6883 u52 52) u116 116),(R (R (R Z2608 u116 116) u118 118) u122 122),(R (R (R Z2608 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z3994 u12 12) u76 76),(R Z7763 u28 28),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1079,(R (R Z4819 u12 12) u76 76),Z1079,Z1079⟩,⟨Z1928,(R Z5553 u107 107),Z1928,Z1928⟩,⟨(R (R u57 Z2948 57) u58 58),(R (R Z7025 u52 52) u116 116),(R (R u57 Z2948 57) u58 58),(R (R u57 Z2948 57) u58 58)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4162 u84 84),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u121 Z1274 121),Z4932,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R (R u106 Z2186 106) u122 122),(R Z5731 u102 102),(R (R u106 Z2186 106) u122 122),(R (R u106 Z2186 106) u122 122)⟩,⟨Z3325,Z7184,Z3325,Z3325⟩⟩,⟨⟨Z691,Z4416,Z691,Z691⟩,⟨Z1557,(R Z5120 u84 84),Z1557,Z1557⟩,⟨Z2423,Z6751,Z2423,Z2423⟩,⟨Z3530,(R (R Z7375 u52 52) u116 116),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3822,Z7607,(R u65 Z33 65)⟩,⟨Z887,(R (R Z4739 u12 12) u76 76),Z887,Z887⟩,⟨Z1771,(R Z5420 u102 102),Z1771,Z1771⟩,⟨(R Z2661 u116 116),Z6920,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u7 Z302 7),(R (R Z4022 u12 12) u76 76),(R (R Z7813 u52 52) u116 116),(R u7 Z302 7)⟩,⟨Z1114,(R (R Z4841 u12 12) u76 76),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5586,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7059,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R Z518 u12 12),Z4221,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨Z1368,Z4995,Z1368,Z1368⟩,⟨(R (R Z2264 u12 12) u42 42),(R Z5806 u107 107),(R (R Z2264 u12 12) u42 42),(R (R Z2264 u12 12) u42 42)⟩,⟨Z3378,(R Z7248 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u7 Z720 7),Z4466,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1586,(R Z5166 u84 84),Z1586,Z1586⟩,⟨Z2455,Z6789,Z2455,Z2455⟩,⟨Z3579,(R Z7449 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3868,(R (R Z7671 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z942,(R (R (R Z4760 u12 12) u76 76) u84 84),Z942,Z942⟩,⟨Z1825,(R Z5475 u107 107),Z1825,Z1825⟩,⟨(R u62 Z2792 62),Z6941,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u71 Z330 71),Z4055,(R (R Z7844 u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z4874 u12 12) u76 76) u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2030,(R Z5623 u107 107),Z2030,Z2030⟩,⟨(R (R (R Z3118 u116 116) u122 122) u128 128),Z7099,(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R (R Z3118 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z629,(R Z4326 u102 102),Z629,Z629⟩,⟨(R (R (R Z1444 u76 76) u84 84) u90 90),Z5034,(R (R (R Z1444 u76 76) u84 84) u90 90),(R (R (R Z1444 u76 76) u84 84) u90 90)⟩,⟨Z2330,(R Z6195 u28 28),Z2330,Z2330⟩,⟨Z3430,(R (R Z7290 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨Z773,(R Z4548 u102 102),Z773,Z773⟩,⟨Z1606,(R Z5224 u102 102),Z1606,Z1606⟩,⟨Z2487,(R (R Z6816 u52 52) u116 116),Z2487,Z2487⟩,⟨Z3619,Z7497,Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3919,(R (R (R Z7739 u28 28) u52 52) u116 116),(R Z163 u12 12)⟩,⟨Z1024,(R (R Z4783 u12 12) u76 76),Z1024,Z1024⟩,⟨Z1862,Z5520,Z1862,Z1862⟩,⟨(R u117 Z2865 117),Z6978,(R u117 Z2865 117),(R u117 Z2865 117)⟩⟩,⟨⟨(R u71 Z362 71),Z4097,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1194,(R Z4904 u84 84),Z1194,Z1194⟩,⟨(R u57 Z2097 57),(R Z5661 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z3233 u64 64),Z7153,(R Z3233 u64 64),(R Z3233 u64 64)⟩⟩,⟨⟨Z659,Z4371,Z659,Z659⟩,⟨(R Z1495 u125 125),(R Z5072 u84 84),(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 Z2368 62),Z6715,(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3491,Z7328,Z3491,Z3491⟩⟩,⟨⟨(R Z806 u76 76),Z4623,(R Z806 u76 76),(R Z806 u76 76)⟩,⟨(R Z1655 u128 128),(R Z5247 u102 102),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u121 Z2541 121),Z6856,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3677,(R Z7526 u28 28),Z3677,Z3677⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3760,(R (R Z7566 u52 52) u116 116),(R u65 Z20 65)⟩,⟨(R u65 Z854 65),Z4688,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1731,Z5287,Z1731,Z1731⟩,⟨Z2625,(R Z6891 u28 28),Z2625,Z2625⟩⟩,⟨⟨Z267,(R (R Z3999 u12 12) u76 76),Z7772,Z267⟩,⟨Z1088,(R (R Z4825 u12 12) u76 76),Z1088,Z1088⟩,⟨Z1936,Z5559,Z1936,Z1936⟩,⟨(R u121 Z2961 121),(R (R Z7034 u52 52) u116 116),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z430 65),(R Z4183 u84 84),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u121 Z1280 121),Z4959,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2196,(R Z5737 u102 102),Z2196,Z2196⟩,⟨Z3333,Z7193,Z3333,Z3333⟩⟩,⟨⟨Z700,Z4422,Z700,Z700⟩,⟨Z1566,(R Z5130 u84 84),Z1566,Z1566⟩,⟨Z2431,Z6760,Z2431,Z2431⟩,⟨Z3545,Z7392,Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3830,Z7614,(R u1 Z38 1)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R Z4744 u12 12) u76 76),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨Z1788,(R Z5432 u102 102),Z1788,Z1788⟩,⟨Z2665,Z6925,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4027 u12 12) u76 76),Z7823,(R u7 Z317 7)⟩,⟨(R Z1125 u118 118),(R (R Z4847 u12 12) u76 76),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u7 Z1996 7),Z5596,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3046 121),Z7064,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),Z4230,(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨Z1374,(R Z5005 u102 102),Z1374,Z1374⟩,⟨(R u106 Z2282 106),Z5818,(R u106 Z2282 106),(R u106 Z2282 106)⟩,⟨Z3385,(R Z7254 u28 28),Z3385,Z3385⟩⟩,⟨⟨(R u71 Z733 71),Z4483,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1591,(R Z5176 u84 84),Z1591,Z1591⟩,⟨Z2461,Z6798,Z2461,Z2461⟩,⟨Z3594,(R (R Z7466 u52 52) u116 116),Z3594,Z3594⟩⟩⟩,⟨⟨⟨Z88,Z3876,(R Z7694 u28 28),Z88⟩,⟨(R Z966 u84 84),(R (R (R Z4766 u12 12) u76 76) u84 84),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1833,Z5486,Z1833,Z1833⟩,⟨(R (R Z2846 u53 53) u56 56),Z6951,(R (R Z2846 u53 53) u56 56),(R (R Z2846 u53 53) u56 56)⟩⟩,⟨⟨Z334,Z4068,(R (R Z7852 u52 52) u116 116),Z334⟩,⟨(R u71 Z1163 71),(R (R Z4878 u12 12) u76 76),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2048,Z5627,Z2048,Z2048⟩,⟨(R u62 (R u57 Z3125 57) 62),(R (R Z7105 u52 52) u116 116),(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z638,(R Z4335 u107 107),Z638,Z638⟩,⟨Z1461,Z5040,Z1461,Z1461⟩,⟨Z2339,(R Z6363 u28 28),Z2339,Z2339⟩,⟨Z3446,Z7298,Z3446,Z3446⟩⟩,⟨⟨(R Z780 u12 12),(R Z4592 u107 107),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨(R (R Z1630 u30 30) u64 64),Z5229,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2495,Z6833,Z2495,Z2495⟩,⟨Z3644,Z7506,Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R Z3975 u12 12) u76 76),(R Z7744 u28 28),(R Z190 u84 84)⟩,⟨(R Z1049 u53 53),(R (R (R Z4804 u12 12) u76 76) u107 107),(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨(R Z1868 u116 116),Z5525,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),Z6985,(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2926 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z366 71),Z4115,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u120 Z1217 120),(R (R Z4910 u84 84) u102 102),(R u120 Z1217 120),(R u120 Z1217 120)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5679 u107 107),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3255,(R (R Z7161 u52 52) u116 116),Z3255,Z3255⟩⟩,⟨⟨(R Z675 u30 30),(R Z4380 u102 102),(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R Z1499 u125 125),(R Z5096 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u126 (R u106 Z2386 106) 126),Z6732,(R u126 (R u106 Z2386 106) 126),(R u126 (R u106 Z2386 106) 126)⟩,⟨Z3505,Z7337,Z3505,Z3505⟩⟩,⟨⟨(R Z810 u76 76),Z4641,(R Z810 u76 76),(R Z810 u76 76)⟩,⟨(R u1 Z1663 1),Z5256,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2548 121),Z6864,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3718,Z7532,Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3775,(R (R Z7586 u52 52) u116 116),(R u65 Z25 65)⟩,⟨(R u26 Z873 26),Z4706,(R u26 Z873 26),(R u26 Z873 26)⟩,⟨(R u106 Z1752 106),Z5293,(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R Z2635 u52 52),Z6901,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z285,(R (R (R Z4006 u12 12) u76 76) u102 102),(R (R Z7792 u52 52) u116 116),Z285⟩,⟨(R Z1101 u30 30),(R (R Z4830 u12 12) u76 76),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨Z1945,Z5565,Z1945,Z1945⟩,⟨Z3018,Z7046,Z3018,Z3018⟩⟩,⟨⟨(R (R Z462 u12 12) u42 42),Z4199,(R (R Z462 u12 12) u42 42),(R (R Z462 u12 12) u42 42)⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z4972,(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58)⟩,⟨Z2209,(R Z5789 u107 107),Z2209,Z2209⟩,⟨Z3352,Z7212,Z3352,Z3352⟩⟩,⟨⟨Z704,Z4439,Z704,Z704⟩,⟨Z1572,(R (R Z5141 u84 84) u102 102),Z1572,Z1572⟩,⟨Z2443,Z6766,Z2443,Z2443⟩,⟨Z3564,(R (R Z7409 u52 52) u116 116),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R (R Z7625 u52 52) u116 116),(R u1 Z42 1)⟩,⟨(R (R Z916 u84 84) u90 90),(R (R Z4750 u12 12) u76 76),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R Z1815 u107 107),Z5438,(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R u117 Z2764 117),Z6929,(R u117 Z2764 117),(R u117 Z2764 117)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4042 u12 12) u76 76),(R (R Z7830 u52 52) u116 116),(R u71 Z321 71)⟩,⟨Z1129,(R (R (R Z4852 u12 12) u76 76) u102 102),Z1129,Z1129⟩,⟨(R u71 Z2012 71),(R Z5602 u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3059 121),(R Z7072 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z609,Z4250,Z609,Z609⟩,⟨Z1390,(R Z5021 u107 107),Z1390,Z1390⟩,⟨Z2299,Z5827,Z2299,Z2299⟩,⟨Z3413,Z7268,Z3413,Z3413⟩⟩,⟨⟨(R u71 Z742 71),(R (R Z4519 u102 102) u107 107),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1597,(R Z5192 u84 84),Z1597,Z1597⟩,⟨(R Z2477 u64 64),Z6802,(R Z2477 u64 64),(R Z2477 u64 64)⟩,⟨Z3611,Z7483,Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,Z7713,(R u7 (R u1 Z101 1) 7)⟩,⟨Z971,(R (R Z4772 u12 12) u76 76),Z971,Z971⟩,⟨(R Z1844 u52 52),Z5502,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R u120 (R u117 Z2853 117) 120),Z6959,(R u120 (R u117 Z2853 117) 120),(R u120 (R u117 Z2853 117) 120)⟩⟩,⟨⟨(R u7 Z338 7),(R Z4079 u102 102),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1171 71),(R (R Z4884 u12 12) u76 76),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u120 Z2062 120),Z5638,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨(R u62 Z3182 62),(R Z7128 u28 28),(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z647,Z4340,Z647,Z647⟩,⟨(R Z1472 u30 30),Z5056,(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R Z2346 u125 125),Z6447,(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3454,(R (R Z7305 u52 52) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z787,(R Z4599 u107 107),Z787,Z787⟩,⟨Z1634,Z5235,Z1634,Z1634⟩,⟨(R Z2504 u128 128),(R Z6840 u28 28),(R Z2504 u128 128),(R Z2504 u128 128)⟩,⟨Z3652,Z7513,Z3652,Z3652⟩⟩⟩,⟨⟨⟨Z194,(R (R (R Z3980 u12 12) u76 76) u84 84),(R Z7750 u28 28),Z194⟩,⟨(R u117 Z1056 117),(R (R Z4808 u12 12) u76 76),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1873,(R Z5534 u102 102),Z1873,Z1873⟩,⟨(R u57 Z2938 57),(R Z6996 u28 28),(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4135 u84 84),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u120 Z1228 120),(R Z4919 u84 84),(R u120 Z1228 120),(R u120 Z1228 120)⟩,⟨(R u106 Z2164 106),Z5697,(R u106 Z2164 106),(R u106 Z2164 106)⟩,⟨(R (R Z3259 u125 125) u128 128),(R (R Z7168 u52 52) u116 116),(R (R Z3259 u125 125) u128 128),(R (R Z3259 u125 125) u128 128)⟩⟩,⟨⟨Z679,Z4391,Z679,Z679⟩,⟨(R u126 Z1541 126),(R (R Z5104 u84 84) u102 102),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨Z2402,Z6741,Z2402,Z2402⟩,⟨Z3515,Z7349,Z3515,Z3515⟩⟩,⟨⟨(R u1 Z821 1),Z4646,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u65 Z1689 65),(R Z5261 u102 102),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2570,(R (R Z6872 u52 52) u116 116),Z2570,Z2570⟩,⟨Z3733,Z7541,Z3733,Z3733⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3741,Z7549,(R u1 Z6 1)⟩,⟨(R u65 Z840 65),Z4654,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u65 Z1700 65),(R Z5277 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R Z2586 u52 52) u58 58),(R (R Z6879 u52 52) u116 116),(R (R Z2586 u52 52) u58 58),(R (R Z2586 u52 52) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z3991 u12 12) u76 76),(R Z7759 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1070,(R (R (R Z4815 u12 12) u76 76) u102 102),Z1070,Z1070⟩,⟨(R u117 Z1914 117),(R Z5541 u102 102),(R u117 Z1914 117),(R u117 Z1914 117)⟩,⟨(R u57 Z2944 57),(R (R Z7014 u52 52) u116 116),(R u57 Z2944 57),(R u57 Z2944 57)⟩⟩,⟨⟨(R u1 Z398 1),(R (R Z4155 u84 84) u107 107),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u57 (R u26 Z1244 26) 57),Z4929,(R u57 (R u26 Z1244 26) 57),(R u57 (R u26 Z1244 26) 57)⟩,⟨(R u106 Z2180 106),(R Z5725 u102 102),(R u106 Z2180 106),(R u106 Z2180 106)⟩,⟨Z3319,(R Z7178 u28 28),Z3319,Z3319⟩⟩,⟨⟨Z686,Z4400,Z686,Z686⟩,⟨Z1554,(R Z5115 u84 84),Z1554,Z1554⟩,⟨Z2413,(R (R Z6746 u52 52) u116 116),Z2413,Z2413⟩,⟨Z3525,Z7366,Z3525,Z3525⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3783,(R (R (R Z7595 u28 28) u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u26 Z881 26),(R (R Z4736 u12 12) u76 76),(R u26 Z881 26),(R u26 Z881 26)⟩,⟨Z1765,Z5305,Z1765,Z1765⟩,⟨Z2658,Z6917,Z2658,Z2658⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4018 u12 12) u76 76),Z7808,(R Z296 u102 102)⟩,⟨Z1107,(R (R Z4837 u12 12) u76 76),Z1107,Z1107⟩,⟨(R u7 Z1984 7),Z5576,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7055,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z512,(R Z4211 u102 102),Z512,Z512⟩,⟨(R Z1363 u28 28),(R Z4991 u102 102),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2248,(R Z5796 u107 107),Z2248,Z2248⟩,⟨Z3373,Z7224,Z3373,Z3373⟩⟩,⟨⟨(R u7 Z714 7),Z4450,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1581,(R (R Z5160 u84 84) u107 107),Z1581,Z1581⟩,⟨(R Z2452 u107 107),(R (R Z6777 u52 52) u116 116),(R Z2452 u107 107),(R Z2452 u107 107)⟩,⟨Z3572,(R Z7444 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3863,(R (R Z7641 u52 52) u116 116),(R u65 Z65 65)⟩,⟨Z928,(R (R (R Z4756 u12 12) u76 76) u84 84),Z928,Z928⟩,⟨Z1820,(R Z5458 u102 102),Z1820,Z1820⟩,⟨(R (R u117 Z2771 117) u125 125),Z6937,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4048 u12 12) u76 76),(R (R Z7838 u52 52) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1143 7),(R (R (R Z4869 u12 12) u76 76) u107 107),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u71 Z2021 71),(R Z5618 u107 107),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R Z7080 u52 52) u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z623,Z4318,Z623,Z623⟩,⟨(R (R (R Z1441 u76 76) u84 84) u90 90),Z5029,(R (R (R Z1441 u76 76) u84 84) u90 90),(R (R (R Z1441 u76 76) u84 84) u90 90)⟩,⟨Z2320,Z5971,Z2320,Z2320⟩,⟨Z3425,(R (R Z7285 u52 52) u116 116),Z3425,Z3425⟩⟩,⟨⟨(R u71 Z751 71),(R Z4531 u102 102),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1603,Z5216,Z1603,Z1603⟩,⟨Z2482,Z6811,Z2482,Z2482⟩,⟨Z3616,(R Z7491 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨Z141,Z3886,(R Z7734 u28 28),Z141⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z4778 u12 12) u76 76),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1855,Z5515,Z1855,Z1855⟩,⟨(R u120 Z2859 120),Z6973,(R u120 Z2859 120),(R u120 Z2859 120)⟩⟩,⟨⟨(R u7 Z343 7),Z4092,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1184,(R (R Z4896 u12 12) u76 76),Z1184,Z1184⟩,⟨(R Z2078 u102 102),(R (R Z5654 u102 102) u107 107),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨Z3211,(R (R (R Z7135 u28 28) u52 52) u116 116),Z3211,Z3211⟩⟩,⟨⟨Z653,Z4363,Z653,Z653⟩,⟨Z1485,(R Z5066 u84 84),Z1485,Z1485⟩,⟨(R u62 Z2358 62),(R Z6559 u28 28),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3471,Z7320,Z3471,Z3471⟩⟩,⟨⟨Z800,(R Z4618 u107 107),Z800,Z800⟩,⟨Z1646,Z5241,Z1646,Z1646⟩,⟨(R u57 Z2521 57),(R (R (R Z6846 u28 28) u52 52) u116 116),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3668,(R Z7523 u28 28),Z3668,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3756,(R (R Z7562 u52 52) u116 116),(R u1 Z16 1)⟩,⟨(R u65 Z849 65),Z4671,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1712,(R Z5284 u107 107),Z1712,Z1712⟩,⟨(R (R Z2611 u118 118) u122 122),Z6884,(R (R Z2611 u118 118) u122 122),(R (R Z2611 u118 118) u122 122)⟩⟩,⟨⟨Z247,(R (R Z3995 u12 12) u76 76),(R (R (R Z7764 u28 28) u52 52) u116 116),Z247⟩,⟨Z1082,(R (R Z4820 u12 12) u76 76),Z1082,Z1082⟩,⟨Z1931,(R Z5554 u107 107),Z1931,Z1931⟩,⟨(R u121 Z2955 121),(R (R Z7029 u52 52) u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4163 u84 84),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u121 Z1276 121),Z4935,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R (R u106 Z2187 106) u122 122),(R Z5732 u102 102),(R (R u106 Z2187 106) u122 122),(R (R u106 Z2187 106) u122 122)⟩,⟨Z3326,Z7185,Z3326,Z3326⟩⟩,⟨⟨Z693,Z4418,Z693,Z693⟩,⟨Z1558,(R Z5121 u84 84),Z1558,Z1558⟩,⟨Z2425,Z6753,Z2425,Z2425⟩,⟨Z3531,Z7378,Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3823,Z7608,(R u65 Z34 65)⟩,⟨Z897,(R (R (R Z4740 u12 12) u76 76) u102 102),Z897,Z897⟩,⟨Z1773,Z5423,Z1773,Z1773⟩,⟨(R Z2662 u116 116),(R Z6922 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨(R u7 Z307 7),(R (R Z4023 u12 12) u76 76),Z7814,(R u7 Z307 7)⟩,⟨Z1116,(R (R Z4842 u12 12) u76 76),Z1116,Z1116⟩,⟨(R u7 Z1992 7),(R Z5587 u102 102),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7060,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,Z4223,Z519,Z519⟩,⟨Z1369,Z5001,Z1369,Z1369⟩,⟨(R (R Z2265 u12 12) u42 42),(R Z5810 u107 107),(R (R Z2265 u12 12) u42 42),(R (R Z2265 u12 12) u42 42)⟩,⟨Z3380,(R Z7250 u28 28),Z3380,Z3380⟩⟩,⟨⟨(R u7 Z722 7),Z4467,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1588,(R Z5170 u84 84),Z1588,Z1588⟩,⟨Z2456,Z6790,Z2456,Z2456⟩,⟨Z3589,(R Z7450 u28 28),Z3589,Z3589⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3873,(R (R Z7680 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z943,(R (R (R Z4761 u12 12) u76 76) u84 84),Z943,Z943⟩,⟨Z1827,(R Z5476 u107 107),Z1827,Z1827⟩,⟨Z2825,Z6943,Z2825,Z2825⟩⟩,⟨⟨(R u71 Z331 71),Z4063,(R (R Z7846 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u7 Z1149 7),(R (R (R Z4875 u12 12) u76 76) u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2035,(R Z5624 u107 107),Z2035,Z2035⟩,⟨(R (R (R Z3119 u116 116) u122 122) u128 128),Z7100,(R (R (R Z3119 u116 116) u122 122) u128 128),(R (R (R Z3119 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z631,(R Z4327 u102 102),Z631,Z631⟩,⟨(R (R Z1445 u76 76) u84 84),Z5035,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨Z2332,Z6299,Z2332,Z2332⟩,⟨Z3441,Z7293,Z3441,Z3441⟩⟩,⟨⟨Z774,(R Z4549 u102 102),Z774,Z774⟩,⟨Z1614,(R Z5226 u107 107),Z1614,Z1614⟩,⟨Z2489,(R (R Z6827 u52 52) u116 116),Z2489,Z2489⟩,⟨Z3620,Z7498,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R Z166 u12 12),(R Z3939 u107 107),(R Z7740 u28 28),(R Z166 u12 12)⟩,⟨Z1025,(R (R Z4799 u12 12) u76 76),Z1025,Z1025⟩,⟨(R Z1865 u116 116),(R Z5521 u102 102),(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨(R u117 Z2866 117),Z6979,(R u117 Z2866 117),(R u117 Z2866 117)⟩⟩,⟨⟨(R u71 Z363 71),Z4099,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1199,(R Z4906 u84 84),Z1199,Z1199⟩,⟨(R u57 Z2099 57),(R Z5672 u107 107),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R Z3234 u64 64),Z7154,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z663,Z4374,Z663,Z663⟩,⟨(R Z1496 u125 125),(R Z5088 u84 84),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u126 Z2377 126),Z6716,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3498,(R Z7333 u28 28),Z3498,Z3498⟩⟩,⟨⟨(R Z807 u76 76),Z4624,(R Z807 u76 76),(R Z807 u76 76)⟩,⟨(R Z1656 u128 128),(R Z5249 u107 107),(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨(R u121 Z2542 121),Z6858,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3689,(R Z7528 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3762,(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u65 Z856 65),Z4690,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u106 Z1740 106),Z5290,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨Z2629,Z6892,Z2629,Z2629⟩⟩,⟨⟨Z268,(R (R Z4002 u12 12) u76 76),Z7777,Z268⟩,⟨Z1092,(R (R Z4826 u12 12) u76 76),Z1092,Z1092⟩,⟨Z1937,Z5560,Z1937,Z1937⟩,⟨(R u121 Z2962 121),(R (R Z7036 u52 52) u116 116),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4186 u84 84),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R Z1282 u90 90),Z4960,(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨Z2198,(R Z5738 u102 102),Z2198,Z2198⟩,⟨Z3339,(R (R Z7200 u52 52) u116 116),Z3339,Z3339⟩⟩,⟨⟨Z701,(R Z4427 u102 102),Z701,Z701⟩,⟨Z1568,(R Z5136 u84 84),Z1568,Z1568⟩,⟨Z2435,Z6761,Z2435,Z2435⟩,⟨Z3546,(R (R Z7393 u52 52) u116 116),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3833,Z7615,(R u1 Z39 1)⟩,⟨(R Z913 u84 84),(R (R Z4745 u12 12) u76 76),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1791,(R Z5434 u107 107),Z1791,Z1791⟩,⟨(R u117 Z2757 117),Z6926,(R u117 Z2757 117),(R u117 Z2757 117)⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4030 u12 12) u76 76),(R (R Z7825 u52 52) u116 116),(R u71 Z318 71)⟩,⟨(R Z1126 u118 118),(R (R Z4848 u12 12) u76 76),(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨(R u7 Z1997 7),(R (R Z5599 u102 102) u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),(R (R Z7066 u52 52) u116 116),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),Z4231,(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨Z1376,(R Z5006 u102 102),Z1376,Z1376⟩,⟨Z2285,Z5821,Z2285,Z2285⟩,⟨Z3386,(R (R (R Z7255 u28 28) u52 52) u116 116),Z3386,Z3386⟩⟩,⟨⟨(R u71 Z736 71),Z4484,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1592,(R Z5177 u84 84),Z1592,Z1592⟩,⟨Z2463,Z6799,Z2463,Z2463⟩,⟨Z3595,Z7470,Z3595,Z3595⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3877,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z967 u84 84),(R (R (R Z4767 u12 12) u76 76) u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1836,Z5488,Z1836,Z1836⟩,⟨(R (R Z2848 u53 53) u56 56),Z6952,(R (R Z2848 u53 53) u56 56),(R (R Z2848 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z335 7),Z4071,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1165 71),(R (R Z4881 u12 12) u76 76),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2053 u56 56),Z5630,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨(R u62 (R u57 Z3130 57) 62),Z7111,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z641,(R Z4336 u107 107),Z641,Z641⟩,⟨(R Z1469 u30 30),Z5041,(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨(R Z2342 u125 125),Z6415,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨Z3447,Z7299,Z3447,Z3447⟩⟩,⟨⟨Z782,(R Z4594 u107 107),Z782,Z782⟩,⟨(R (R Z1631 u28 28) u64 64),Z5230,(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2498,Z6835,Z2498,Z2498⟩,⟨Z3645,Z7508,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R Z3976 u12 12) u76 76),(R Z7745 u28 28),(R (R Z191 u76 76) u84 84)⟩,⟨Z1051,(R (R Z4805 u12 12) u76 76),Z1051,Z1051⟩,⟨(R Z1869 u116 116),Z5530,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R u120 (R Z2928 u118 118) 120) u128 128),Z6988,(R (R u120 (R Z2928 u118 118) 120) u128 128),(R (R u120 (R Z2928 u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z367 71),Z4116,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1222,(R Z4913 u84 84),Z1222,Z1222⟩,⟨(R u121 Z2126 121),Z5680,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3256,Z7163,Z3256,Z3256⟩⟩,⟨⟨(R Z676 u30 30),(R Z4386 u107 107),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨(R u126 Z1530 126),(R Z5097 u84 84),(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u126 Z2390 126),Z6733,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3506,(R (R Z7341 u52 52) u116 116),Z3506,Z3506⟩⟩,⟨⟨Z811,Z4642,Z811,Z811⟩,⟨(R u1 Z1672 1),Z5257,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 (R u117 Z2550 117) 121),Z6865,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,⟨Z3719,Z7536,Z3719,Z3719⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3776,(R Z7590 u28 28),(R u65 Z26 65)⟩,⟨(R u26 Z875 26),Z4730,(R u26 Z875 26),(R u26 Z875 26)⟩,⟨(R u106 Z1753 106),Z5296,(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R Z2637 u52 52),Z6905,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨Z287,(R (R (R Z4007 u12 12) u76 76) u102 102),(R (R Z7794 u52 52) u116 116),Z287⟩,⟨(R Z1102 u30 30),(R (R Z4831 u12 12) u76 76),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨Z1949,Z5566,Z1949,Z1949⟩,⟨(R u57 Z3019 57),Z7047,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u106 Z473 106),Z4200,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z4973,(R (R (R u26 Z1312 26) u28 28) u58 58),(R (R (R u26 Z1312 26) u28 28) u58 58)⟩,⟨Z2210,(R Z5790 u107 107),Z2210,Z2210⟩,⟨Z3353,(R (R Z7213 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨Z705,Z4440,Z705,Z705⟩,⟨Z1574,(R (R Z5142 u84 84) u102 102),Z1574,Z1574⟩,⟨(R Z2448 u107 107),(R Z6769 u28 28),(R Z2448 u107 107),(R Z2448 u107 107)⟩,⟨Z3566,Z7419,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,Z7627,(R u1 Z43 1)⟩,⟨Z917,(R (R (R Z4751 u12 12) u76 76) u84 84),Z917,Z917⟩,⟨(R Z1816 u107 107),(R Z5443 u102 102),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R Z6930 u52 52) u116 116),(R (R (R u117 Z2766 117) u118 118) u125 125),(R (R (R u117 Z2766 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4043 u12 12) u76 76),(R (R Z7832 u52 52) u116 116),(R u71 Z322 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z4853 u12 12) u76 76) u102 102),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2013 71),(R Z5603 u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u107 107),Z7073,(R Z3069 u107 107),(R Z3069 u107 107)⟩⟩,⟨⟨Z615,Z4251,Z615,Z615⟩,⟨Z1391,(R Z5022 u107 107),Z1391,Z1391⟩,⟨Z2310,Z5837,Z2310,Z2310⟩,⟨Z3415,(R (R Z7270 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨(R u71 Z745 71),(R (R Z4520 u102 102) u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1598,Z5208,Z1598,Z1598⟩,⟨(R Z2478 u64 64),Z6803,(R Z2478 u64 64),(R Z2478 u64 64)⟩,⟨Z3612,(R (R Z7484 u52 52) u116 116),Z3612,Z3612⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R (R Z7716 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z973,(R (R (R Z4773 u12 12) u76 76) u102 102),Z973,Z973⟩,⟨Z1845,Z5509,Z1845,Z1845⟩,⟨(R u120 (R u117 Z2854 117) 120),Z6964,(R u120 (R u117 Z2854 117) 120),(R u120 (R u117 Z2854 117) 120)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4080 u102 102),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1172 71),(R (R Z4887 u12 12) u76 76),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u120 Z2064 120),Z5642,(R u120 Z2064 120),(R u120 Z2064 120)⟩,⟨(R u62 Z3191 62),(R Z7129 u28 28),(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z649,Z4347,Z649,Z649⟩,⟨Z1475,(R Z5058 u84 84),Z1475,Z1475⟩,⟨(R Z2347 u125 125),(R Z6455 u28 28),(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3456,Z7309,Z3456,Z3456⟩⟩,⟨⟨Z788,(R Z4600 u107 107),Z788,Z788⟩,⟨Z1637,(R Z5236 u102 102),Z1637,Z1637⟩,⟨(R Z2505 u128 128),(R Z6841 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,⟨Z3654,Z7515,Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z3982 u12 12) u76 76),(R Z7751 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u117 Z1058 117),(R (R Z4811 u12 12) u76 76),(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1876,(R Z5535 u102 102),Z1876,Z1876⟩,⟨(R u57 Z2939 57),(R Z6998 u28 28),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z387,(R Z4138 u84 84),Z387,Z387⟩,⟨(R Z1229 u84 84),(R Z4920 u84 84),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R u106 Z2166 106),(R (R Z5717 u102 102) u107 107),(R u106 Z2166 106),(R u106 Z2166 106)⟩,⟨(R (R Z3260 u125 125) u128 128),Z7169,(R (R Z3260 u125 125) u128 128),(R (R Z3260 u125 125) u128 128)⟩⟩,⟨⟨Z680,Z4392,Z680,Z680⟩,⟨(R u126 Z1542 126),(R Z5107 u84 84),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2404,Z6742,Z2404,Z2404⟩,⟨Z3519,(R Z7355 u28 28),Z3519,Z3519⟩⟩,⟨⟨(R u1 Z823 1),Z4647,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u65 Z1692 65),(R Z5262 u102 102),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2581 u52 52) u58 58),Z6874,(R (R Z2581 u52 52) u58 58),(R (R Z2581 u52 52) u58 58)⟩,⟨Z3735,Z7543,Z3735,Z3735⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3750,(R (R Z7550 u52 52) u116 116),(R u1 Z12 1)⟩,⟨(R u65 Z843 65),Z4666,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u65 Z1701 65),(R Z5278 u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2596,(R (R Z6881 u52 52) u116 116),Z2596,Z2596⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z3992 u12 12) u76 76),(R Z7760 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1076,(R (R (R Z4817 u12 12) u76 76) u107 107),Z1076,Z1076⟩,⟨(R Z1919 u102 102),(R Z5551 u107 107),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z2946 57),Z7017,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u1 Z401 1),(R Z4158 u84 84),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R u57 (R u26 Z1245 26) 57),Z4930,(R u57 (R u26 Z1245 26) 57),(R u57 (R u26 Z1245 26) 57)⟩,⟨(R (R u106 Z2183 106) u122 122),(R Z5726 u102 102),(R (R u106 Z2183 106) u122 122),(R (R u106 Z2183 106) u122 122)⟩,⟨Z3321,Z7179,Z3321,Z3321⟩⟩,⟨⟨Z687,Z4402,Z687,Z687⟩,⟨Z1555,(R (R Z5116 u84 84) u102 102),Z1555,Z1555⟩,⟨Z2415,Z6748,Z2415,Z2415⟩,⟨Z3527,Z7367,Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3784,(R (R Z7603 u52 52) u116 116),(R u65 Z31 65)⟩,⟨(R u26 Z882 26),(R (R Z4737 u12 12) u76 76),(R u26 Z882 26),(R u26 Z882 26)⟩,⟨Z1767,Z5306,Z1767,Z1767⟩,⟨Z2659,Z6918,Z2659,Z2659⟩⟩,⟨⟨(R Z297 u102 102),(R (R Z4019 u12 12) u76 76),(R (R Z7810 u52 52) u116 116),(R Z297 u102 102)⟩,⟨Z1108,(R (R (R Z4838 u12 12) u76 76) u102 102),Z1108,Z1108⟩,⟨(R u7 Z1986 7),Z5579,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7057,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4218 u107 107),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1364 u28 28),(R Z4993 u107 107),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2250,(R Z5800 u107 107),Z2250,Z2250⟩,⟨Z3375,Z7231,Z3375,Z3375⟩⟩,⟨⟨(R u7 Z716 7),Z4462,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1582,(R (R Z5164 u84 84) u107 107),Z1582,Z1582⟩,⟨(R Z2453 u107 107),Z6786,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3574,(R Z7446 u28 28),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3864,Z7663,(R u65 Z66 65)⟩,⟨Z938,(R (R (R (R Z4757 u12 12) u76 76) u84 84) u102 102),Z938,Z938⟩,⟨Z1822,(R Z5459 u102 102),Z1822,Z1822⟩,⟨(R u62 Z2789 62),Z6938,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4050 u84 84),(R (R Z7840 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1145 7),(R (R (R Z4870 u12 12) u76 76) u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u71 Z2022 71),(R Z5619 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z7093 u52 52) u116 116),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z625,Z4319,Z625,Z625⟩,⟨(R (R Z1442 u84 84) u90 90),Z5030,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2321,(R (R Z6023 u52 52) u116 116),Z2321,Z2321⟩,⟨Z3427,Z7287,Z3427,Z3427⟩⟩,⟨⟨Z758,(R Z4532 u102 102),Z758,Z758⟩,⟨Z1604,Z5221,Z1604,Z1604⟩,⟨Z2484,Z6813,Z2484,Z2484⟩,⟨Z3617,Z7494,Z3617,Z3617⟩⟩⟩,⟨⟨⟨Z157,(R (R Z3895 u12 12) u76 76),(R Z7737 u28 28),Z157⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z4779 u12 12) u76 76),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨Z1857,Z5516,Z1857,Z1857⟩,⟨(R u120 Z2860 120),Z6975,(R u120 Z2860 120),(R u120 Z2860 120)⟩⟩,⟨⟨(R u7 Z344 7),Z4094,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1187,(R (R Z4897 u12 12) u76 76),Z1187,Z1187⟩,⟨Z2083,(R Z5655 u102 102),Z2083,Z2083⟩,⟨Z3231,(R (R Z7143 u52 52) u116 116),Z3231,Z3231⟩⟩,⟨⟨Z654,Z4364,Z654,Z654⟩,⟨Z1487,(R Z5067 u84 84),Z1487,Z1487⟩,⟨(R u62 Z2362 62),(R (R (R Z6563 u28 28) u52 52) u116 116),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3472,(R Z7322 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z804,(R Z4619 u107 107),Z804,Z804⟩,⟨Z1649,Z5242,Z1649,Z1649⟩,⟨(R u121 Z2535 121),(R Z6847 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3672,(R Z7524 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3758,(R (R Z7564 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R u65 Z851 65),Z4672,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1718,Z5285,Z1718,Z1718⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z6887,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩⟩,⟨⟨Z263,(R (R Z3996 u12 12) u76 76),(R (R (R Z7766 u28 28) u52 52) u116 116),Z263⟩,⟨Z1083,(R (R Z4821 u12 12) u76 76),Z1083,Z1083⟩,⟨Z1933,(R Z5557 u107 107),Z1933,Z1933⟩,⟨(R u121 Z2956 121),Z7031,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4167 u84 84),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u121 Z1277 121),(R Z4955 u102 102),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R (R u106 Z2188 106) u122 122),(R Z5733 u102 102),(R (R u106 Z2188 106) u122 122),(R (R u106 Z2188 106) u122 122)⟩,⟨Z3327,(R (R Z7186 u52 52) u116 116),Z3327,Z3327⟩⟩,⟨⟨Z695,Z4419,Z695,Z695⟩,⟨Z1559,(R Z5125 u84 84),Z1559,Z1559⟩,⟨Z2429,(R Z6754 u28 28),Z2429,Z2429⟩,⟨Z3533,(R (R Z7381 u52 52) u116 116),Z3533,Z3533⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3824,(R (R Z7610 u52 52) u116 116),(R u1 Z36 1)⟩,⟨Z909,(R (R (R Z4742 u12 12) u76 76) u107 107),Z909,Z909⟩,⟨Z1779,Z5425,Z1779,Z1779⟩,⟨(R Z2663 u116 116),Z6923,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u7 Z308 7),(R (R Z4024 u12 12) u76 76),(R (R Z7815 u52 52) u116 116),(R u7 Z308 7)⟩,⟨Z1119,(R (R Z4843 u12 12) u76 76),Z1119,Z1119⟩,⟨(R u7 Z1993 7),(R Z5589 u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7061,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R Z540 u76 76),Z4226,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨Z1372,(R (R Z5003 u102 102) u107 107),Z1372,Z1372⟩,⟨(R u106 Z2279 106),(R Z5816 u107 107),(R u106 Z2279 106),(R u106 Z2279 106)⟩,⟨Z3382,(R Z7252 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u7 Z723 7),(R Z4478 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1589,(R Z5171 u84 84),Z1589,Z1589⟩,⟨Z2458,(R (R Z6791 u52 52) u116 116),Z2458,Z2458⟩,⟨Z3591,(R (R (R Z7451 u28 28) u52 52) u116 116),Z3591,Z3591⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3874,(R (R Z7683 u52 52) u116 116),(R u65 Z70 65)⟩,⟨Z958,(R (R (R Z4762 u12 12) u76 76) u84 84),Z958,Z958⟩,⟨Z1829,Z5481,Z1829,Z1829⟩,⟨Z2842,(R (R Z6944 u52 52) u116 116),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z332 71),Z4064,(R (R Z7849 u52 52) u116 116),(R u71 Z332 71)⟩,⟨(R u71 Z1158 71),(R (R Z4876 u12 12) u76 76),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2041,Z5625,Z2041,Z2041⟩,⟨(R (R Z3120 u122 122) u128 128),Z7102,(R (R Z3120 u122 122) u128 128),(R (R Z3120 u122 122) u128 128)⟩⟩,⟨⟨Z632,(R Z4328 u102 102),Z632,Z632⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z5036,(R (R (R Z1446 u76 76) u84 84) u90 90),(R (R (R Z1446 u76 76) u84 84) u90 90)⟩,⟨Z2334,(R Z6311 u28 28),Z2334,Z2334⟩,⟨Z3443,Z7294,Z3443,Z3443⟩⟩,⟨⟨Z778,(R Z4551 u102 102),Z778,Z778⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5227,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2491,(R Z6829 u28 28),Z2491,Z2491⟩,⟨Z3627,(R (R Z7499 u52 52) u116 116),Z3627,Z3627⟩⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z3966,(R Z7741 u28 28),(R (R Z188 u76 76) u84 84)⟩,⟨Z1028,(R (R Z4800 u12 12) u76 76),Z1028,Z1028⟩,⟨Z1866,(R Z5523 u107 107),Z1866,Z1866⟩,⟨(R u120 Z2914 120),(R (R Z6980 u52 52) u116 116),(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4100,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u56 56),(R Z4907 u84 84),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R Z5675 u107 107),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R Z3235 u64 64),Z7155,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z665,Z4375,Z665,Z665⟩,⟨(R Z1497 u125 125),(R Z5089 u84 84),(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u126 (R u106 Z2380 106) 126),(R (R Z6729 u52 52) u116 116),(R u126 (R u106 Z2380 106) 126),(R u126 (R u106 Z2380 106) 126)⟩,⟨Z3501,Z7334,Z3501,Z3501⟩⟩,⟨⟨Z808,Z4627,Z808,Z808⟩,⟨(R Z1657 u128 128),Z5250,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z6859,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,⟨Z3696,(R (R (R Z7529 u28 28) u52 52) u116 116),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3763,Z7581,(R u65 Z22 65)⟩,⟨Z864,Z4692,Z864,Z864⟩,⟨Z1741,Z5291,Z1741,Z1741⟩,⟨Z2632,Z6894,Z2632,Z2632⟩⟩,⟨⟨Z269,(R (R Z4003 u12 12) u76 76),(R (R Z7780 u52 52) u116 116),Z269⟩,⟨(R Z1097 u30 30),(R (R (R Z4827 u12 12) u76 76) u102 102),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z1939,Z5561,Z1939,Z1939⟩,⟨(R u121 Z2963 121),Z7037,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z440,(R Z4187 u84 84),Z440,Z440⟩,⟨(R u26 Z1296 26),(R Z4968 u102 102),(R u26 Z1296 26),(R u26 Z1296 26)⟩,⟨Z2204,(R Z5742 u102 102),Z2204,Z2204⟩,⟨Z3341,Z7202,Z3341,Z3341⟩⟩,⟨⟨Z702,(R Z4434 u107 107),Z702,Z702⟩,⟨Z1569,(R Z5137 u84 84),Z1569,Z1569⟩,⟨Z2437,(R (R Z6762 u52 52) u116 116),Z2437,Z2437⟩,⟨Z3550,(R Z7401 u28 28),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R (R Z7616 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z4746 u12 12) u76 76),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨(R Z1813 u107 107),Z5435,(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨(R u117 Z2758 117),Z6927,(R u117 Z2758 117),(R u117 Z2758 117)⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4031 u12 12) u76 76),Z7827,(R u71 Z319 71)⟩,⟨(R Z1127 u118 118),(R (R (R (R Z4850 u12 12) u76 76) u102 102) u107 107),(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨(R u71 Z2007 71),(R Z5600 u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3055 121),Z7068,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z545 u107 107),Z4247,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1388,(R Z5010 u102 102),Z1388,Z1388⟩,⟨(R (R Z2293 u76 76) u107 107),Z5823,(R (R Z2293 u76 76) u107 107),(R (R Z2293 u76 76) u107 107)⟩,⟨Z3388,Z7258,Z3388,Z3388⟩⟩,⟨⟨(R u71 Z739 71),Z4510,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1594,(R Z5182 u84 84),Z1594,Z1594⟩,⟨Z2472,Z6800,Z2472,Z2472⟩,⟨Z3596,(R (R Z7472 u52 52) u116 116),Z3596,Z3596⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R (R Z7703 u52 52) u116 116),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z968 u84 84),(R (R Z4770 u12 12) u76 76),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R Z1839 u52 52),Z5494,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R (R Z2849 u53 53) u56 56),Z6955,(R (R Z2849 u53 53) u56 56),(R (R Z2849 u53 53) u56 56)⟩⟩,⟨⟨(R u7 Z336 7),Z4074,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1167 71),(R (R Z4882 u12 12) u76 76),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R Z2054 u56 56),Z5632,(R Z2054 u56 56),(R Z2054 u56 56)⟩,⟨(R u62 (R u57 Z3131 57) 62),Z7121,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z644,Z4338,Z644,Z644⟩,⟨(R Z1470 u30 30),Z5046,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2344 u125 125),Z6423,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨Z3451,Z7300,Z3451,Z3451⟩⟩,⟨⟨(R Z783 u12 12),(R Z4595 u107 107),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5233,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R Z2501 u128 128),(R (R Z6837 u52 52) u116 116),(R Z2501 u128 128),(R Z2501 u128 128)⟩,⟨Z3647,(R (R Z7510 u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R (R Z3978 u12 12) u76 76) u84 84),(R (R (R Z7746 u28 28) u52 52) u116 116),(R (R Z192 u76 76) u84 84)⟩,⟨(R u117 Z1053 117),(R (R Z4806 u12 12) u76 76),(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨(R Z1870 u116 116),Z5531,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R Z6990 u52 52) u116 116),(R (R u120 (R Z2929 u116 116) 120) u128 128),(R (R u120 (R Z2929 u116 116) 120) u128 128)⟩⟩,⟨⟨(R u71 Z368 71),Z4118,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u120 Z1223 120),(R Z4914 u84 84),(R u120 Z1223 120),(R u120 Z1223 120)⟩,⟨(R u121 Z2128 121),Z5682,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3257,(R (R Z7165 u52 52) u116 116),Z3257,Z3257⟩⟩,⟨⟨(R Z677 u30 30),(R Z4387 u107 107),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨(R u126 Z1535 126),(R Z5101 u84 84),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u126 (R u106 Z2393 106) 126),Z6735,(R u126 (R u106 Z2393 106) 126),(R u126 (R u106 Z2393 106) 126)⟩,⟨Z3508,Z7342,Z3508,Z3508⟩⟩,⟨⟨(R u1 Z814 1),Z4643,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u1 Z1678 1),(R (R Z5259 u102 102) u107 107),(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z6866,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,⟨Z3727,(R (R Z7537 u52 52) u116 116),Z3727,Z3727⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3778,(R Z7592 u28 28),(R u65 Z27 65)⟩,⟨Z877,Z4731,Z877,Z877⟩,⟨Z1754,Z5297,Z1754,Z1754⟩,⟨Z2652,(R Z6907 u28 28),Z2652,Z2652⟩⟩,⟨⟨Z290,(R (R (R Z4014 u12 12) u76 76) u107 107),Z7799,Z290⟩,⟨Z1103,(R (R Z4832 u12 12) u76 76),Z1103,Z1103⟩,⟨Z1950,Z5567,Z1950,Z1950⟩,⟨(R u57 Z3020 57),Z7050,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u106 Z484 106),Z4203,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z4979,(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58)⟩,⟨Z2212,(R Z5791 u107 107),Z2212,Z2212⟩,⟨Z3355,Z7216,Z3355,Z3355⟩⟩,⟨⟨(R u7 Z707 7),Z4443,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1578,(R (R Z5146 u84 84) u102 102),Z1578,Z1578⟩,⟨(R Z2449 u107 107),Z6770,(R Z2449 u107 107),(R Z2449 u107 107)⟩,⟨Z3568,(R (R Z7421 u52 52) u116 116),Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3860,(R (R Z7628 u52 52) u116 116),(R u65 Z62 65)⟩,⟨Z919,(R (R (R Z4753 u12 12) u76 76) u84 84),Z919,Z919⟩,⟨(R Z1817 u107 107),Z5446,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R (R u117 Z2767 117) u118 118) u125 125),Z6932,(R (R (R u117 Z2767 117) u118 118) u125 125),(R (R (R u117 Z2767 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),(R (R Z4044 u12 12) u76 76),Z7834,(R u71 Z324 71)⟩,⟨(R u7 Z1135 7),(R (R (R Z4857 u12 12) u76 76) u102 102),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2016 71),(R Z5606 u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,Z7074,Z3071,Z3071⟩⟩,⟨⟨Z618,Z4314,Z618,Z618⟩,⟨Z1392,(R Z5023 u107 107),Z1392,Z1392⟩,⟨Z2316,Z5842,Z2316,Z2316⟩,⟨Z3417,Z7273,Z3417,Z3417⟩⟩,⟨⟨(R u71 Z746 71),(R Z4522 u102 102),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1600,(R Z5211 u102 102),Z1600,Z1600⟩,⟨(R Z2479 u64 64),(R (R Z6804 u52 52) u116 116),(R Z2479 u64 64),(R Z2479 u64 64)⟩,⟨Z3613,(R (R Z7486 u52 52) u116 116),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R (R Z7725 u52 52) u116 116),(R u71 (R u65 Z125 65) 71)⟩,⟨Z976,(R (R (R Z4775 u12 12) u76 76) u107 107),Z976,Z976⟩,⟨Z1846,(R Z5510 u102 102),Z1846,Z1846⟩,⟨(R u120 (R u117 Z2855 117) 120),Z6967,(R u120 (R u117 Z2855 117) 120),(R u120 (R u117 Z2855 117) 120)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4086 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1174 71),(R (R Z4888 u12 12) u76 76),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u120 Z2073 120),Z5645,(R u120 Z2073 120),(R u120 Z2073 120)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R Z7130 u28 28),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u58 58) 62) u64 64)⟩⟩,⟨⟨Z650,Z4348,Z650,Z650⟩,⟨Z1476,(R Z5060 u84 84),Z1476,Z1476⟩,⟨Z2348,(R Z6535 u28 28),Z2348,Z2348⟩,⟨Z3458,(R Z7310 u28 28),Z3458,Z3458⟩⟩,⟨⟨Z794,(R Z4602 u107 107),Z794,Z794⟩,⟨Z1638,(R Z5238 u107 107),Z1638,Z1638⟩,⟨(R Z2506 u128 128),(R Z6843 u28 28),(R Z2506 u128 128),(R Z2506 u128 128)⟩,⟨Z3656,Z7516,Z3656,Z3656⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z3983 u12 12) u76 76),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u117 Z1062 117),(R (R Z4812 u12 12) u76 76),(R u117 Z1062 117),(R u117 Z1062 117)⟩,⟨(R Z1894 u53 53),(R Z5536 u102 102),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R u57 Z2940 57),(R (R (R Z6999 u28 28) u52 52) u116 116),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u1 Z389 1),(R Z4139 u84 84),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1235,Z4923,Z1235,Z1235⟩,⟨(R u106 Z2173 106),(R (R Z5718 u102 102) u107 107),(R u106 Z2173 106),(R u106 Z2173 106)⟩,⟨(R (R Z3261 u125 125) u128 128),(R (R Z7170 u52 52) u116 116),(R (R Z3261 u125 125) u128 128),(R (R Z3261 u125 125) u128 128)⟩⟩,⟨⟨Z681,Z4394,Z681,Z681⟩,⟨(R u126 Z1546 126),(R Z5109 u84 84),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2406,Z6743,Z2406,Z2406⟩,⟨Z3521,(R Z7358 u28 28),Z3521,Z3521⟩⟩,⟨⟨(R u1 Z825 1),Z4648,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u65 Z1694 65),(R Z5263 u102 102),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R Z2582 u52 52) u58 58),Z6875,(R (R Z2582 u52 52) u58 58),(R (R Z2582 u52 52) u58 58)⟩,⟨Z3737,(R (R Z7544 u52 52) u116 116),Z3737,Z3737⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),Z3752,(R (R Z7559 u52 52) u116 116),(R u1 Z13 1)⟩,⟨(R u65 Z845 65),Z4667,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u65 Z1703 65),(R Z5279 u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R (R (R Z2607 u116 116) u118 118) u122 122),Z6882,(R (R (R Z2607 u116 116) u118 118) u122 122),(R (R (R Z2607 u116 116) u118 118) u122 122)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z3993 u12 12) u76 76),(R (R (R Z7761 u28 28) u52 52) u116 116),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1077,(R (R Z4818 u12 12) u76 76),Z1077,Z1077⟩,⟨Z1927,(R Z5552 u107 107),Z1927,Z1927⟩,⟨(R u57 Z2947 57),(R (R Z7020 u52 52) u116 116),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4159 u84 84),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u57 Z1248 57),Z4931,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R u106 Z2185 106) u122 122),(R Z5730 u102 102),(R (R u106 Z2185 106) u122 122),(R (R u106 Z2185 106) u122 122)⟩,⟨Z3323,Z7181,Z3323,Z3323⟩⟩,⟨⟨Z690,Z4415,Z690,Z690⟩,⟨Z1556,(R Z5119 u84 84),Z1556,Z1556⟩,⟨Z2418,Z6750,Z2418,Z2418⟩,⟨Z3528,Z7373,Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3789,Z7605,(R u65 Z32 65)⟩,⟨(R u26 Z884 26),(R (R Z4738 u12 12) u76 76),(R u26 Z884 26),(R u26 Z884 26)⟩,⟨Z1770,Z5312,Z1770,Z1770⟩,⟨(R Z2660 u116 116),Z6919,(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨(R Z298 u102 102),(R (R Z4020 u12 12) u76 76),Z7812,(R Z298 u102 102)⟩,⟨Z1113,(R (R (R Z4840 u12 12) u76 76) u107 107),Z1113,Z1113⟩,⟨(R u7 Z1987 7),Z5580,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),(R Z7058 u28 28),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4219 u107 107),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1365 u28 28),Z4994,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨Z2259,(R Z5802 u107 107),Z2259,Z2259⟩,⟨Z3376,(R (R Z7246 u52 52) u116 116),Z3376,Z3376⟩⟩,⟨⟨(R u7 Z719 7),Z4463,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1583,(R Z5165 u84 84),Z1583,Z1583⟩,⟨Z2454,Z6788,Z2454,Z2454⟩,⟨Z3575,(R Z7448 u28 28),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3866,Z7668,(R u65 Z67 65)⟩,⟨Z940,(R (R (R (R Z4759 u12 12) u76 76) u84 84) u107 107),Z940,Z940⟩,⟨Z1823,(R Z5463 u102 102),Z1823,Z1823⟩,⟨(R u62 Z2790 62),Z6939,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u71 Z329 71),Z4054,Z7843,(R u71 Z329 71)⟩,⟨(R u7 Z1146 7),(R (R (R Z4871 u12 12) u76 76) u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u71 Z2023 71),(R Z5620 u107 107),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3107,Z7095,Z3107,Z3107⟩⟩,⟨⟨Z628,Z4322,Z628,Z628⟩,⟨(R (R Z1443 u76 76) u90 90),Z5031,(R (R Z1443 u76 76) u90 90),(R (R Z1443 u76 76) u90 90)⟩,⟨Z2323,Z6051,Z2323,Z2323⟩,⟨Z3428,(R (R Z7288 u52 52) u116 116),Z3428,Z3428⟩⟩,⟨⟨Z761,(R Z4547 u102 102),Z761,Z761⟩,⟨Z1605,Z5223,Z1605,Z1605⟩,⟨Z2485,Z6814,Z2485,Z2485⟩,⟨Z3618,Z7495,Z3618,Z3618⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3899,(R Z7738 u28 28),(R Z162 u12 12)⟩,⟨Z1023,(R (R Z4782 u12 12) u76 76),Z1023,Z1023⟩,⟨Z1859,Z5519,Z1859,Z1859⟩,⟨(R u117 Z2862 117),Z6976,(R u117 Z2862 117),(R u117 Z2862 117)⟩⟩,⟨⟨(R u71 Z361 71),Z4095,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1193,(R (R Z4903 u12 12) u76 76),Z1193,Z1193⟩,⟨(R u57 Z2095 57),(R Z5656 u102 102),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R Z3232 u64 64),Z7152,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z657,Z4367,Z657,Z657⟩,⟨Z1490,(R Z5071 u84 84),Z1490,Z1490⟩,⟨(R u62 Z2364 62),Z6713,(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3473,Z7325,Z3473,Z3473⟩⟩,⟨⟨(R Z805 u76 76),(R Z4620 u107 107),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨(R Z1654 u128 128),Z5245,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R u121 (R u117 Z2538 117) 121),(R (R Z6854 u52 52) u116 116),(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,⟨Z3675,(R Z7525 u28 28),Z3675,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3759,Z7565,(R u65 Z19 65)⟩,⟨(R u65 Z853 65),Z4687,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1724,Z5286,Z1724,Z1724⟩,⟨Z2613,Z6888,Z2613,Z2613⟩⟩,⟨⟨Z266,(R (R Z3998 u12 12) u76 76),(R (R (R Z7768 u28 28) u52 52) u116 116),Z266⟩,⟨Z1086,(R (R Z4824 u12 12) u76 76),Z1086,Z1086⟩,⟨Z1934,(R Z5558 u107 107),Z1934,Z1934⟩,⟨(R u121 Z2957 121),(R (R Z7032 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4182 u84 84),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u121 Z1279 121),Z4958,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2194,(R Z5736 u102 102),Z2194,Z2194⟩,⟨Z3331,(R Z7192 u28 28),Z3331,Z3331⟩⟩,⟨⟨Z699,Z4420,Z699,Z699⟩,⟨Z1560,(R Z5126 u84 84),Z1560,Z1560⟩,⟨Z2430,Z6757,Z2430,Z2430⟩,⟨Z3534,(R (R Z7390 u52 52) u116 116),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3825,Z7613,(R u1 Z37 1)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R Z4743 u12 12) u76 76),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1787,Z5426,Z1787,Z1787⟩,⟨(R Z2664 u116 116),Z6924,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4026 u12 12) u76 76),(R (R Z7821 u52 52) u116 116),(R u7 Z309 7)⟩,⟨(R Z1124 u118 118),(R (R Z4844 u12 12) u76 76),(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨(R u7 Z1995 7),Z5590,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3045 121),Z7063,(R u121 Z3045 121),(R u121 Z3045 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),Z4227,(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨Z1373,(R Z5004 u102 102),Z1373,Z1373⟩,⟨(R u106 Z2280 106),Z5817,(R u106 Z2280 106),(R u106 Z2280 106)⟩,⟨Z3384,(R Z7253 u28 28),Z3384,Z3384⟩⟩,⟨⟨(R u7 Z725 7),Z4481,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1590,(R Z5172 u84 84),Z1590,Z1590⟩,⟨Z2459,(R Z6796 u28 28),Z2459,Z2459⟩,⟨Z3593,Z7464,Z3593,Z3593⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3875,(R Z7692 u28 28),(R u65 Z71 65)⟩,⟨(R Z964 u84 84),(R (R (R Z4763 u12 12) u76 76) u84 84),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1831,Z5482,Z1831,Z1831⟩,⟨Z2843,(R Z6949 u28 28),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z333 71),Z4067,(R (R Z7851 u52 52) u116 116),(R u71 Z333 71)⟩,⟨(R u71 Z1161 71),(R (R Z4877 u12 12) u76 76),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2045,Z5626,Z2045,Z2045⟩,⟨(R (R (R Z3123 u116 116) u122 122) u128 128),Z7103,(R (R (R Z3123 u116 116) u122 122) u128 128),(R (R (R Z3123 u116 116) u122 122) u128 128)⟩⟩,⟨⟨Z635,(R Z4334 u107 107),Z635,Z635⟩,⟨Z1447,Z5037,Z1447,Z1447⟩,⟨Z2336,Z6335,Z2336,Z2336⟩,⟨Z3445,(R Z7297 u28 28),Z3445,Z3445⟩⟩,⟨⟨(R Z779 u12 12),(R Z4590 u107 107),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5228,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2493,Z6832,Z2493,Z2493⟩,⟨Z3642,(R Z7502 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R Z3974 u12 12) u76 76),(R Z7743 u28 28),(R Z189 u76 76)⟩,⟨(R Z1046 u53 53),(R (R Z4801 u12 12) u76 76),(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨(R Z1867 u116 116),Z5524,(R Z1867 u116 116),(R Z1867 u116 116)⟩,⟨(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R Z6982 u28 28),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2925 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z365 71),Z4114,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u120 Z1212 120),(R Z4908 u84 84),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5678 u107 107),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨Z3254,(R (R Z7156 u52 52) u116 116),Z3254,Z3254⟩⟩,⟨⟨Z667,(R Z4379 u102 102),Z667,Z667⟩,⟨(R Z1498 u125 125),(R (R Z5091 u84 84) u102 102),(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u126 Z2384 126),Z6731,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3503,Z7336,Z3503,Z3503⟩⟩,⟨⟨(R Z809 u76 76),Z4630,(R Z809 u76 76),(R Z809 u76 76)⟩,⟨(R Z1658 u128 128),Z5251,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u121 Z2547 121),(R (R Z6861 u52 52) u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3716,(R Z7530 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3764,Z7584,(R u65 Z23 65)⟩,⟨(R u26 Z866 26),Z4702,(R u26 Z866 26),(R u26 Z866 26)⟩,⟨(R u106 Z1746 106),Z5292,(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R Z2634 u52 52),(R (R Z6899 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z270,(R (R Z4004 u12 12) u76 76),(R (R Z7789 u52 52) u116 116),Z270⟩,⟨(R Z1098 u30 30),(R (R (R Z4829 u12 12) u76 76) u107 107),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z1940,Z5564,Z1940,Z1940⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7038,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨(R u26 Z446 26),Z4195,(R u26 Z446 26),(R u26 Z446 26)⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z4971,(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58)⟩,⟨Z2207,(R Z5752 u102 102),Z2207,Z2207⟩,⟨Z3351,Z7204,Z3351,Z3351⟩⟩,⟨⟨Z703,(R Z4435 u107 107),Z703,Z703⟩,⟨Z1571,(R (R Z5140 u84 84) u102 102),Z1571,Z1571⟩,⟨Z2441,Z6764,Z2441,Z2441⟩,⟨Z3563,Z7408,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,Z7623,(R u1 Z41 1)⟩,⟨(R Z915 u90 90),(R (R Z4749 u12 12) u76 76),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1814,Z5437,Z1814,Z1814⟩,⟨(R u117 Z2761 117),Z6928,(R u117 Z2761 117),(R u117 Z2761 117)⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4041 u12 12) u76 76),(R (R Z7828 u52 52) u116 116),(R u71 Z320 71)⟩,⟨(R Z1128 u118 118),(R (R (R Z4851 u12 12) u76 76) u102 102),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨(R u71 Z2010 71),(R Z5601 u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3057 121),Z7069,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨Z599,Z4248,Z599,Z599⟩,⟨Z1389,(R Z5011 u102 102),Z1389,Z1389⟩,⟨Z2295,Z5826,Z2295,Z2295⟩,⟨Z3412,Z7262,Z3412,Z3412⟩⟩,⟨⟨(R u71 Z740 71),(R (R Z4518 u102 102) u107 107),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1595,(R Z5186 u84 84),Z1595,Z1595⟩,⟨(R Z2475 u64 64),Z6801,(R Z2475 u64 64),(R Z2475 u64 64)⟩,⟨Z3610,(R (R Z7481 u52 52) u116 116),Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,Z7708,(R u7 (R u1 Z100 1) 7)⟩,⟨Z969,(R (R Z4771 u12 12) u76 76),Z969,Z969⟩,⟨(R Z1842 u52 52),Z5498,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨(R u120 (R u117 Z2852 117) 120),(R (R Z6957 u52 52) u116 116),(R u120 (R u117 Z2852 117) 120),(R u120 (R u117 Z2852 117) 120)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4078 u102 102),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1169 71),(R (R Z4883 u12 12) u76 76),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2061,Z5636,Z2061,Z2061⟩,⟨(R u62 Z3181 62),(R (R Z7126 u52 52) u116 116),(R u62 Z3181 62),(R u62 Z3181 62)⟩⟩,⟨⟨Z646,Z4339,Z646,Z646⟩,⟨(R Z1471 u30 30),Z5050,(R Z1471 u30 30),(R Z1471 u30 30)⟩,⟨(R Z2345 u125 125),Z6431,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3452,Z7302,Z3452,Z3452⟩⟩,⟨⟨(R Z784 u12 12),(R Z4598 u107 107),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1633,Z5234,Z1633,Z1633⟩,⟨(R Z2503 u128 128),(R Z6839 u28 28),(R Z2503 u128 128),(R Z2503 u128 128)⟩,⟨Z3651,(R Z7512 u28 28),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R (R Z3979 u12 12) u76 76) u84 84),(R Z7749 u28 28),(R (R Z193 u76 76) u84 84)⟩,⟨Z1054,(R (R Z4807 u12 12) u76 76),Z1054,Z1054⟩,⟨Z1871,(R (R Z5533 u102 102) u107 107),Z1871,Z1871⟩,⟨(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R Z6994 u28 28),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128),(R (R u120 (R (R Z2930 u116 116) u118 118) 120) u128 128)⟩⟩,⟨⟨(R u71 Z369 71),Z4120,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u120 Z1224 120),(R Z4915 u84 84),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u106 Z2163 106),Z5685,(R u106 Z2163 106),(R u106 Z2163 106)⟩,⟨(R (R Z3258 u125 125) u128 128),Z7167,(R (R Z3258 u125 125) u128 128),(R (R Z3258 u125 125) u128 128)⟩⟩,⟨⟨(R Z678 u30 30),(R Z4388 u107 107),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨(R u126 Z1536 126),(R Z5102 u84 84),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨Z2401,(R Z6738 u28 28),Z2401,Z2401⟩,⟨Z3509,Z7346,Z3509,Z3509⟩⟩,⟨⟨(R u1 Z817 1),Z4644,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1680,(R Z5260 u102 102),Z1680,Z1680⟩,⟨Z2560,(R (R Z6867 u52 52) u116 116),Z2560,Z2560⟩,⟨Z3732,Z7539,Z3732,Z3732⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3780,(R Z7593 u28 28),(R u65 Z28 65)⟩,⟨(R u26 Z878 26),(R (R (R Z4733 u12 12) u76 76) u84 84),(R u26 Z878 26),(R u26 Z878 26)⟩,⟨(R u106 Z1758 106),Z5298,(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2655,Z6910,Z2655,Z2655⟩⟩,⟨⟨Z294,(R (R (R Z4015 u12 12) u76 76) u107 107),(R (R Z7801 u52 52) u116 116),Z294⟩,⟨Z1104,(R (R Z4833 u12 12) u76 76),Z1104,Z1104⟩,⟨Z1977,Z5570,Z1977,Z1977⟩,⟨(R u57 Z3021 57),(R (R Z7051 u52 52) u116 116),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z487 u76 76) u90 90),Z4206,(R (R Z487 u76 76) u90 90),(R (R Z487 u76 76) u90 90)⟩,⟨Z1341,(R Z4980 u102 102),Z1341,Z1341⟩,⟨Z2242,(R Z5794 u107 107),Z2242,Z2242⟩,⟨Z3357,(R Z7217 u28 28),Z3357,Z3357⟩⟩,⟨⟨(R u7 Z710 7),Z4445,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1579,(R (R Z5147 u84 84) u102 102),Z1579,Z1579⟩,⟨(R Z2450 u107 107),Z6772,(R Z2450 u107 107),(R Z2450 u107 107)⟩,⟨Z3569,(R Z7434 u28 28),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3861,(R (R Z7630 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z922,(R (R (R Z4754 u12 12) u76 76) u84 84),Z922,Z922⟩,⟨Z1818,(R Z5456 u102 102),Z1818,Z1818⟩,⟨(R (R (R u117 Z2769 117) u118 118) u125 125),Z6933,(R (R (R u117 Z2769 117) u118 118) u125 125),(R (R (R u117 Z2769 117) u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4046 u12 12) u76 76),(R (R Z7835 u52 52) u116 116),(R u71 Z325 71)⟩,⟨(R u7 Z1137 7),(R (R (R Z4858 u12 12) u76 76) u102 102),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2018 71),(R Z5607 u102 102),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),Z7075,(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z620,Z4315,Z620,Z620⟩,⟨Z1393,(R Z5024 u107 107),Z1393,Z1393⟩,⟨Z2318,Z5852,Z2318,Z2318⟩,⟨Z3422,Z7275,Z3422,Z3422⟩⟩,⟨⟨(R u71 Z748 71),(R Z4523 u102 102),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1601,Z5214,Z1601,Z1601⟩,⟨(R Z2480 u64 64),(R Z6808 u28 28),(R Z2480 u64 64),(R Z2480 u64 64)⟩,⟨Z3614,(R (R Z7488 u52 52) u116 116),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R (R Z7728 u52 52) u116 116),(R u71 (R u65 Z126 65) 71)⟩,⟨Z982,(R (R Z4776 u12 12) u76 76),Z982,Z982⟩,⟨Z1849,Z5513,Z1849,Z1849⟩,⟨(R u120 Z2856 120),(R (R Z6969 u52 52) u116 116),(R u120 Z2856 120),(R u120 Z2856 120)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4087 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1175 71),(R (R Z4892 u12 12) u76 76),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u120 Z2075 120),Z5646,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨(R u126 Z3209 126),(R Z7132 u28 28),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨Z651,Z4350,Z651,Z651⟩,⟨Z1479,(R (R Z5062 u84 84) u102 102),Z1479,Z1479⟩,⟨(R u62 Z2351 62),(R Z6543 u28 28),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3469,Z7313,Z3469,Z3469⟩⟩,⟨⟨Z798,(R Z4614 u107 107),Z798,Z798⟩,⟨Z1640,Z5239,Z1640,Z1640⟩,⟨Z2507,(R Z6844 u28 28),Z2507,Z2507⟩,⟨Z3658,Z7518,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z3984 u12 12) u76 76),(R Z7755 u28 28),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u117 Z1064 117),(R (R Z4813 u12 12) u76 76),(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨(R Z1897 u53 53),(R Z5537 u102 102),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u57 Z2941 57),Z7002,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u1 Z392 1),(R Z4142 u84 84),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u57 (R u26 Z1239 26) 57),Z4925,(R u57 (R u26 Z1239 26) 57),(R u57 (R u26 Z1239 26) 57)⟩,⟨(R u106 Z2175 106),(R (R Z5720 u102 102) u107 107),(R u106 Z2175 106),(R u106 Z2175 106)⟩,⟨Z3317,Z7173,Z3317,Z3317⟩⟩,⟨⟨Z683,Z4396,Z683,Z683⟩,⟨(R Z1547 u90 90),(R Z5113 u84 84),(R Z1547 u90 90),(R Z1547 u90 90)⟩,⟨Z2407,Z6744,Z2407,Z2407⟩,⟨Z3522,(R Z7359 u28 28),Z3522,Z3522⟩⟩,⟨⟨(R u1 Z827 1),Z4649,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u65 Z1695 65),(R Z5266 u102 102),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R (R Z2584 u52 52) u58 58),(R (R Z6876 u52 52) u116 116),(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3738,Z7547,Z3738,Z3738⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29651 ok29651)
