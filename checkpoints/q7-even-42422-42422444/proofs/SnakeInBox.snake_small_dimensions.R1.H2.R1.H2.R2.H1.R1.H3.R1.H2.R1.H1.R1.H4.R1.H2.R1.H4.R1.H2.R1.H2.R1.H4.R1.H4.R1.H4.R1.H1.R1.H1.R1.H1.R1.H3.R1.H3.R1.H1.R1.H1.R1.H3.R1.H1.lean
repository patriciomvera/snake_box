import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1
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
private def s40403 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 5682272796012252938260) (lf 57349)) (node (lf 1302679) (lf 123152416636968) (lf 1302679) (lf 1302679)) (node (lf 117111747289283) (lf 126450951569466) (lf 117111747289283) (lf 117111747289283)) (node (lf 195719848296484) (lf 1103489670912180246) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 9740205152082650513412) (lf 13422878792) (lf 104464342564896) (lf 9740205152082650513412)) (node (lf 1035923583015338118) (lf 1080958476085968940) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 58829979607107) (lf 9150539933640156676168) (lf 58829979607107) (lf 58829979607107)) (node (lf 1666396739890462770) (lf 1103489671851704356) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 3288604689) (lf 126453166194790) (lf 130853695766576) (lf 3288604689)) (node (lf 35737416622121) (lf 117661971955796) (lf 35737416622121) (lf 35737416622121)) (node (lf 6107586579) (lf 1035947769519194202) (lf 6107586579) (lf 6107586579)) (node (lf 3350935) (lf 138004682702958) (lf 3350935) (lf 3350935))) (node (node (lf 14563942537) (lf 11543085096) (lf 14563942537) (lf 14563942537)) (node (lf 532509) (lf 7527172402059630149686) (lf 532509) (lf 532509)) (node (lf 136904298930389) (lf 1103472078054785036) (lf 136904298930389) (lf 136904298930389)) (node (lf 3309873) (lf 90169080578056) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597573) (lf 3449251) (lf 107762072190996) (lf 1597573)) (node (lf 15100813471) (lf 116559775957036) (lf 15100813471) (lf 15100813471)) (node (lf 8412670172895966150788) (lf 8855337980866691924032) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 135805726941383) (lf 1130494776270176282) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 15435874315) (lf 828759099465662500) (lf 42334217805837)) (node (lf 90067113590792198824411146) (lf 136351656640566) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 44535388921869) (lf 1080973869248757832) (lf 44535388921869) (lf 44535388921869)) (node (lf 9224480056518695862450) (lf 1130507971215212582) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 14161191059) (lf 109961632350236) (lf 14497022040) (lf 14161191059)) (node (lf 132504104607889) (lf 14362329174) (lf 132504104607889) (lf 132504104607889)) (node (lf 12544182333624451366932) (lf 1080990362862747750) (lf 12544182333624451366932) (lf 12544182333624451366932)) (node (lf 3162383) (lf 16443277380) (lf 3162383) (lf 3162383))) (node (node (lf 85231410240267290920763402) (lf 15033172008) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 864796144030826654) (lf 8855419040162426601526) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14698569883) (lf 134699570298892) (lf 14698569883) (lf 14698569883)) (node (lf 3211591) (lf 101164197216264) (lf 3211591) (lf 3211591)))) (node (node (node (lf 4630585349) (lf 10469212167) (lf 12349259798) (lf 4630585349)) (node (lf 11476967587) (lf 819749698637578284) (lf 11476967587) (lf 11476967587)) (node (lf 127008023109831) (lf 954868682575216704) (lf 127008023109831) (lf 127008023109831)) (node (lf 62129856929895) (lf 16845586458) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 7527046286980775231620) (lf 981884783653765174) (lf 12349390886) (lf 7527046286980775231620)) (node (lf 97318390292645) (lf 112163071557696) (lf 97318390292645) (lf 97318390292645)) (node (lf 5436465227) (lf 9150666036628746534988) (lf 5436465227) (lf 5436465227)) (node (lf 16712130775) (lf 1130511270018580522) (lf 16712130775) (lf 16712130775))) (node (node (lf 117108525670533) (lf 8486322014807327686684) (lf 13153992772) (lf 117108525670533)) (node (lf 65425170161703) (lf 131956697071716) (lf 65425170161703) (lf 65425170161703)) (node (lf 103367511405016791359471638) (lf 1130493675550572552) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3162395) (lf 16845979722) (lf 3162395) (lf 3162395))) (node (node (lf 15944730714125) (lf 8456192040) (lf 15944730714125) (lf 15944730714125)) (node (lf 106115624272048) (lf 105560230330426) (lf 106115624272048) (lf 106115624272048)) (node (lf 15101255887) (lf 1130494775867523092) (lf 15101255887) (lf 15101255887)) (node (lf 3342673) (lf 9127460872) (lf 3342673) (lf 3342673)))) (node (node (node (lf 13221798021) (lf 136348770959400) (lf 972878684917268506) (lf 13221798021)) (node (lf 94569074278532) (lf 8486421102795223040044) (lf 94569074278532) (lf 94569074278532)) (node (lf 48933703852041) (lf 8855464081656258527296) (lf 48933703852041) (lf 48933703852041)) (node (lf 131407076245678) (lf 1103492970118201376) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 1695883) (lf 1008911878976176192) (lf 111062083518506) (lf 1695883)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (node (lf 62127843418185) (lf 1080980466318524500) (lf 62127843418185) (lf 62127843418185)) (node (lf 2056411) (lf 16443113520) (lf 2056411) (lf 2056411))) (node (node (lf 10134659209) (lf 864776898818342940) (lf 10134659209) (lf 10134659209)) (node (lf 9076626847213796245654) (lf 1008906378532044854) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 53332287332425) (lf 134699301863432) (lf 53332287332425) (lf 53332287332425)) (node (lf 3260711) (lf 7305577260705321746440) (lf 3260711) (lf 3260711))) (node (node (lf 990879889489035404) (lf 1008922871206674472) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 15235375299) (lf 1008922871206674490) (lf 15235375299) (lf 15235375299)) (node (lf 15101304993) (lf 16442884116) (lf 15101304993) (lf 15101304993)) (node (lf 3408225) (lf 90169349013516) (lf 3408225) (lf 3408225))))) (node (node (node (node (lf 548869) (lf 3285391) (lf 6272586620770541846548) (lf 548869)) (node (lf 53330676293661) (lf 1080990361923141672) (lf 53330676293661) (lf 53330676293661)) (node (lf 125907840344261) (lf 136347495776314) (lf 125907840344261) (lf 125907840344261)) (node (lf 1099004218327990436) (lf 134700241387542) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 900799099506311300) (lf 14227767307) (lf 8781541979780278698016) (lf 900799099506311300)) (node (lf 26940786663461) (lf 12214288438) (lf 26940786663461) (lf 26940786663461)) (node (lf 99740291233317385788735498) (lf 8265123239698251857992) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 2007251) (lf 1130514568150859812) (lf 2007251) (lf 2007251))) (node (node (lf 10805715085) (lf 10469310492) (lf 972881985465417790) (lf 10805715085)) (node (lf 62126769446957) (lf 126458065109076) (lf 62126769446957) (lf 62126769446957)) (node (lf 14295916691) (lf 8486529217773582450784) (lf 14295916691) (lf 14295916691)) (node (lf 3383707) (lf 138001460625470) (lf 3383707) (lf 3383707))) (node (node (lf 972865490509791368) (lf 94565113888808) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 35738356244535) (lf 8486421108292781178934) (lf 35738356244535) (lf 35738356244535)) (node (lf 16711885013) (lf 1130496974353940492) (lf 16711885013) (lf 16711885013)) (node (lf 3178813) (lf 7969741112153366380552) (lf 3178813) (lf 3178813)))) (node (node (node (lf 1597575) (lf 3187075) (lf 8781559987581718446100) (lf 1597575)) (node (lf 106113677893777) (lf 125355869110316) (lf 106113677893777) (lf 106113677893777)) (node (lf 47834058006599) (lf 7896125303430559924288) (lf 47834058006599) (lf 47834058006599)) (node (lf 1108016365720846534) (lf 138001058578458) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 81000834017453136398098442) (lf 1138794) (lf 882806693040783396) (lf 81000834017453136398098442)) (node (lf 783720904639398026) (lf 13690830906) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 1495239061920104460) (lf 1117002667207360584) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023543) (lf 1130514568285077542) (lf 2023543) (lf 2023543))) (node (node (lf 14161240211) (lf 119857237147676) (lf 108864402407486) (lf 14161240211)) (node (lf 1080969475564880016) (lf 14630600794) (lf 1080969475564880016) (lf 1080969475564880016)) (node (lf 121510599237829) (lf 1117024657439916144) (lf 121510599237829) (lf 121510599237829)) (node (lf 3293455) (lf 134703462613062) (lf 3293455) (lf 3293455))) (node (node (lf 87421711769747) (lf 16107044904) (lf 87421711769747) (lf 87421711769747)) (node (lf 864796144030826654) (lf 1008906380545622070) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 14832853205) (lf 16442818572) (lf 14832853205) (lf 14832853205)) (node (lf 3342663) (lf 104462731952136) (lf 3342663) (lf 3342663)))) (node (node (node (lf 2483200005) (lf 954848891969896476) (lf 108861718052886) (lf 2483200005)) (node (lf 12013854883) (lf 981879282807029804) (lf 12013854883) (lf 12013854883)) (node (lf 8486466157489772093574) (lf 9150548936441364922432) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 69826572574799) (lf 1103473178908606496) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 253959) (lf 105562444922938) (lf 111061815083046) (lf 253959)) (node (lf 792728653582860428) (lf 123158187999296) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 7449731147) (lf 8855401042256591503444) (lf 7449731147) (lf 7449731147)) (node (lf 16577650871) (lf 1103500667370799146) (lf 16577650871) (lf 16577650871))) (node (node (lf 10256777031044682629126) (lf 900805692213379100) (lf 972886377069412422) (lf 10256777031044682629126)) (node (lf 101717107957927) (lf 131956831289446) (lf 101717107957927) (lf 101717107957927)) (node (lf 14430134471) (lf 1130496974085505032) (lf 14430134471) (lf 14430134471)) (node (lf 3178785) (lf 2007120) (lf 3178785) (lf 3178785))) (node (node (lf 2214830093) (lf 1116998268757737512) (lf 2214830093) (lf 2214830093)) (node (lf 1597507) (lf 918844280247222330) (lf 1597507) (lf 1597507)) (node (lf 123159933796558) (lf 134702523645972) (lf 123159933796558) (lf 123159933796558)) (node (lf 3473749) (lf 7010429357724455305228) (lf 3473749) (lf 3473749)))) (node (node (node (lf 319495) (lf 900814492534374444) (lf 108861986488346) (lf 319495)) (node (lf 1368103) (lf 8265096202707324796972) (lf 1368103) (lf 1368103)) (node (lf 119310502125705) (lf 105561572851776) (lf 119310502125705) (lf 119310502125705)) (node (lf 202317723713584) (lf 1103500666699710496) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 1433759) (lf 1117004866834595916) (lf 12349472816) (lf 1433759)) (node (lf 11879702699) (lf 136352864600136) (lf 11879702699) (lf 11879702699)) (node (lf 62128917192721) (lf 981902373625217110) (lf 62128917192721) (lf 62128917192721)) (node (lf 210015244697710) (lf 138001461477438) (lf 210015244697710) (lf 210015244697710))) (node (node (lf 12416458903) (lf 918820094346887196) (lf 12416458903) (lf 12416458903)) (node (lf 136902151184567) (lf 1116992771199549494) (lf 136902151184567) (lf 136902151184567)) (node (lf 12691900407449987498056) (lf 16442785800) (lf 12691900407449987498056) (lf 12691900407449987498056)) (node (lf 3457321) (lf 82472499068936) (lf 3457321) (lf 3457321))) (node (node (lf 4228128799) (lf 116556688949288) (lf 4228128799) (lf 4228128799)) (node (lf 55531042021443) (lf 116556688949306) (lf 55531042021443) (lf 55531042021443)) (node (lf 6913040483) (lf 1130488178931875862) (lf 6913040483) (lf 6913040483)) (node (lf 3375461) (lf 792710505600253964) (lf 3375461) (lf 3375461))))) (node (node (node (node (lf 286739) (lf 3457393) (lf 6272613642368306118676) (lf 286739)) (node (lf 10625756967207516225564) (lf 8456585256) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 125908377247941) (lf 136347898544186) (lf 125908377247941) (lf 125908377247941)) (node (lf 65427854647335) (lf 16442900502) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 352267) (lf 14362435670) (lf 118757993938976) (lf 352267)) (node (lf 1333091880732508196) (lf 116560447045686) (lf 1333091880732508196) (lf 1333091880732508196)) (node (lf 981897982156300482) (lf 1008916274808094792) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023635) (lf 16443015204) (lf 2023635) (lf 2023635))) (node (node (lf 11879587985) (lf 7527046286976412385308) (lf 107764488208452) (lf 11879587985)) (node (lf 91882494649641645491191824) (lf 14228111444) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14698569923) (lf 1080987063388291168) (lf 14698569923) (lf 14698569923)) (node (lf 3260681) (lf 16845881406) (lf 3260681) (lf 3260681))) (node (node (lf 972878685320413320) (lf 12214255656) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 69823216705591) (lf 8412670160794827784246) (lf 69823216705591) (lf 69823216705591)) (node (lf 16711885001) (lf 138001058463756) (lf 16711885001) (lf 16711885001)) (node (lf 3350935) (lf 7231916385199915925512) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1335443) (lf 3383707) (lf 5903651740395191353366) (lf 1335443)) (node (lf 15101075617) (lf 136350985551916) (lf 15101075617) (lf 15101075617)) (node (lf 98531217821735768226848774) (lf 9150503900445091135552) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1108016365720617126) (lf 1103490770692259866) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 95118293049477) (lf 16643981323) (lf 891802891542118436) (lf 95118293049477)) (node (lf 1417261) (lf 15033172026) (lf 1417261) (lf 1417261)) (node (lf 112713566560397) (lf 8265123241897275113548) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121147447) (lf 1130522264866586662) (lf 8121147447) (lf 8121147447))) (node (node (lf 1243008891726479364) (lf 10469851164) (lf 118760007204926) (lf 1243008891726479364)) (node (lf 3691405331) (lf 125359358771296) (lf 3691405331) (lf 3691405331)) (node (lf 9003002018649834406036) (lf 1130484879457419272) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 3227925) (lf 16443293766) (lf 3227925) (lf 3227925))) (node (node (lf 8043492070650799079562) (lf 100064014286888) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 4362592289) (lf 1080963973644107830) (lf 4362592289) (lf 4362592289)) (node (lf 15101305037) (lf 1130485979774369812) (lf 15101305037) (lf 15101305037)) (node (lf 3375437) (lf 107761266884616) (lf 3375437) (lf 3375437)))) (node (node (node (lf 10000343173) (lf 94560953106439) (lf 130851950936086) (lf 10000343173)) (node (lf 8338730055520019054755) (lf 7822284272944942678060) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 48933166964805) (lf 8855419045659984740416) (lf 48933166964805) (lf 48933166964805)) (node (lf 69826438324303) (lf 1130500274231050272) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 81605370723245044590002182) (lf 119856096297018) (lf 828759099868315690) (lf 81605370723245044590002182)) (node (lf 96768634421388) (lf 131954281152576) (lf 96768634421388) (lf 96768634421388)) (node (lf 16040714443) (lf 8855446078252865290324) (lf 16040714443) (lf 16040714443)) (node (lf 206716307161176) (lf 1130534359763107882) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10671546515) (lf 1035913683047759900) (lf 13556645962) (lf 10671546515)) (node (lf 101717107859607) (lf 16643981418) (lf 101717107859607) (lf 101717107859607)) (node (lf 9076770979996205891734) (lf 138001058430984) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 3293473) (lf 16846094424) (lf 3293473) (lf 3293473))) (node (node (lf 121506572230797) (lf 1026930672914726952) (lf 121506572230797) (lf 121506572230797)) (node (lf 13356277955) (lf 1080973869248479290) (lf 13356277955) (lf 13356277955)) (node (lf 123159665295518) (lf 1130511268542185492) (lf 123159665295518) (lf 123159665295518)) (node (lf 3490135) (lf 6125012663782550487052) (lf 3490135) (lf 3490135)))) (node (node (node (lf 1368199) (lf 94567329153068) (lf 6493992592248802672672) (lf 1368199)) (node (lf 88858040197222780681601030) (lf 954857687458938924) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 110514207752328) (lf 8043699260418551283784) (lf 110514207752328) (lf 110514207752328)) (node (lf 16175186096) (lf 1130494776941264932) (lf 16175186096) (lf 16175186096))) (node (node (lf 1187857) (lf 963886877818667092) (lf 107763951239216) (lf 1187857)) (node (lf 11745452199) (lf 119860458373196) (lf 11745452199) (lf 11745452199)) (node (lf 101553901350691461298454544) (lf 8855446079352376918102) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 3187075) (lf 134703731900490) (lf 3187075) (lf 3187075))) (node (node (lf 14564139159) (lf 8265105201110486532124) (lf 14564139159) (lf 14564139159)) (node (lf 4228341803) (lf 7896071254737473241142) (lf 4228341803) (lf 4228341803)) (node (lf 14564384981) (lf 1103463281961631756) (lf 14564384981) (lf 14564384981)) (node (lf 3244331) (lf 6125039683181291503624) (lf 3244331) (lf 3244331))) (node (node (lf 10805829787) (lf 1008926169741606952) (lf 10805829787) (lf 10805829787)) (node (lf 55531042086981) (lf 1080983764853276730) (lf 55531042086981) (lf 55531042086981)) (node (lf 15369789635) (lf 1130493676490096662) (lf 15369789635) (lf 15369789635)) (node (lf 3506533) (lf 12349177868) (lf 3506533) (lf 3506533))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 96766955749396) (lf 1106053)) (node (lf 10805829789) (lf 11543199788) (lf 10805829789) (lf 10805829789)) (node (lf 8412670172896167502018) (lf 8043681241621995257920) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 13208400242012120989734) (lf 1130491477735243802) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 1400971) (lf 15033524320) (lf 7969741127546529169444) (lf 1400971)) (node (lf 1400875) (lf 125356540198966) (lf 1400875) (lf 1400875)) (node (lf 981896882577490058) (lf 9150611991234194735176) (lf 981896882577490058) (lf 981896882577490058)) (node (lf 2056371) (lf 1130496976098770982) (lf 2056371) (lf 2056371))) (node (node (lf 1812127763) (lf 774704906270769180) (lf 13289062470) (lf 1812127763)) (node (lf 132504104607919) (lf 126458199326806) (lf 132504104607919) (lf 132504104607919)) (node (lf 48933972369429) (lf 1035953267077333092) (lf 48933972369429) (lf 48933972369429)) (node (lf 3195149) (lf 134703328395332) (lf 3195149) (lf 3195149))) (node (node (lf 50029725442067) (lf 13690830888) (lf 50029725442067) (lf 50029725442067)) (node (lf 96111964126363120197550110) (lf 8265123229802647207990) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 190221619183642) (lf 1103490769752735756) (lf 190221619183642) (lf 190221619183642)) (node (lf 3227973) (lf 96766150443016) (lf 3227973) (lf 3227973)))) (node (node (node (lf 1089541) (lf 3506559) (lf 91269531746326) (lf 1089541)) (node (lf 2617548835) (lf 8264961094718503436332) (lf 2617548835) (lf 2617548835)) (node (lf 118211393167559) (lf 8412670166292385923136) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098538) (lf 137999044706330) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 6346382602072256233604) (lf 100059450884103) (lf 828759099599880230) (lf 6346382602072256233604)) (node (lf 3020251173) (lf 16107044922) (lf 3020251173) (lf 3020251173)) (node (lf 120960038027404) (lf 9150611993433217990732) (lf 120960038027404) (lf 120960038027404)) (node (lf 7986798679) (lf 1130500274902138922) (lf 7986798679) (lf 7986798679))) (node (node (lf 117108525670547) (lf 819740897981153308) (lf 108864805060676) (lf 117108525670547)) (node (lf 1499191) (lf 136354475212896) (lf 1499191) (lf 1499191)) (node (lf 1761367) (lf 1130488177992351752) (lf 1761367) (lf 1761367)) (node (lf 3227927) (lf 138002265931850) (lf 3227927) (lf 3227927))) (node (node (lf 1286173) (lf 123151745237032) (lf 1286173) (lf 1286173)) (node (lf 106115691389089) (lf 918839882200645690) (lf 106115691389089) (lf 106115691389089)) (node (lf 14832738461) (lf 1130491477332590612) (lf 14832738461) (lf 14832738461)) (node (lf 3178833) (lf 108860778528776) (lf 3178833) (lf 3178833)))) (node (node (node (lf 11074117765) (lf 126450682626059) (lf 7305631313796454940698) (lf 11074117765)) (node (lf 10773096719422698307588) (lf 7822320301741961707564) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 48933166964745) (lf 8855446067257749012544) (lf 48933166964745) (lf 48933166964745)) (node (lf 131957436235982) (lf 1130507970812559392) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 1433745) (lf 9329000506) (lf 12349423658) (lf 1433745)) (node (lf 4228259887) (lf 116561655005256) (lf 4228259887) (lf 4228259887)) (node (lf 53331750412361) (lf 1026937271729553492) (lf 53331750412361) (lf 53331750412361)) (node (lf 136905708437688) (lf 1130512369932877872) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 14429708439) (lf 7822284264148849655836) (lf 15972810832) (lf 14429708439)) (node (lf 105015642742935) (lf 16644030584) (lf 105015642742935) (lf 105015642742935)) (node (lf 66526426882133) (lf 1130511267736879112) (lf 66526426882133) (lf 66526426882133)) (node (lf 3309861) (lf 5903588682303826657288) (lf 3309861) (lf 3309861))) (node (node (lf 720662262378037388) (lf 112157300195368) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13624729795) (lf 1080976068271767610) (lf 13624729795) (lf 13624729795)) (node (lf 193520556769360) (lf 1130514567077117972) (lf 193520556769360) (lf 193520556769360)) (node (lf 3473755) (lf 6272613637970259607564) (lf 3473755) (lf 3473755)))) (node (node (node (lf 40134926016521) (lf 475147) (lf 96767761055776) (lf 40134926016521)) (node (lf 88859811120685952352403462) (lf 1008900882987483180) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 7896161336625625464904) (lf 1663051) (lf 1663051)) (node (lf 974931) (lf 134702523777060) (lf 974931) (lf 974931))) (node (node (lf 5435957261) (lf 1008923973604081750) (lf 8781541988576371720240) (lf 5435957261)) (node (lf 16040452263) (lf 13691076684) (lf 16040452263) (lf 16040452263)) (node (lf 6107603027) (lf 8855446081551400173658) (lf 6107603027) (lf 6107603027)) (node (lf 3252619) (lf 134704671424600) (lf 3252619) (lf 3252619))) (node (node (lf 12416360585) (lf 1035913684658733084) (lf 12416360585) (lf 12416360585)) (node (lf 532539) (lf 864791191127326774) (lf 532539) (lf 532539)) (node (lf 136903762043081) (lf 1103466580496564236) (lf 136903762043081) (lf 136903762043081)) (node (lf 3178801) (lf 87970057289736) (lf 3178801) (lf 3178801))) (node (node (lf 10671579287) (lf 1080983764853276712) (lf 10671579287) (lf 10671579287)) (node (lf 97926681079912863791333380) (lf 123152416636986) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1035953273856082082) (lf 1130500273559961622) (lf 1035953273856082082) (lf 1035953273856082082)) (node (lf 3424615) (lf 111060070252556) (lf 3424615) (lf 3424615)))))) (node (node (node (node (node (lf 90117) (lf 3441003) (lf 82473304375316) (lf 90117)) (node (lf 1564831) (lf 1080987063388209192) (lf 1564831) (lf 1564831)) (node (lf 125907840311491) (lf 1080990361923141690) (lf 125907840311491) (lf 125907840311491)) (node (lf 125909316706469) (lf 1103490770423824406) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 9740205152083120300038) (lf 13422362635) (lf 107762877497376) (lf 9740205152083120300038)) (node (lf 1035927981061849222) (lf 94566456573996) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99739700883462732043010058) (lf 954873080621727816) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 2023669) (lf 1103490771363348516) (lf 2023669) (lf 2023669))) (node (node (lf 5436088337) (lf 1080990363735162982) (lf 882809992917844030) (lf 5436088337)) (node (lf 62126769446959) (lf 119860995244116) (lf 62126769446959) (lf 62126769446959)) (node (lf 14430150867) (lf 1080983764853407834) (lf 14430150867) (lf 14430150867)) (node (lf 3482023) (lf 1130511271360757822) (lf 3482023) (lf 3482023))) (node (node (lf 14564139169) (lf 954857684640038952) (lf 14564139169) (lf 14564139169)) (node (lf 368669) (lf 8043681236124437119030) (lf 368669) (lf 368669)) (node (lf 15101272277) (lf 1130493675819008012) (lf 15101272277) (lf 15101272277)) (node (lf 3359031) (lf 828753600028393480) (lf 3359031) (lf 3359031)))) (node (node (node (lf 1138823) (lf 3473785) (lf 108861583835156) (lf 1138823)) (node (lf 10805813393) (lf 117659287601196) (lf 10805813393) (lf 10805813393)) (node (lf 8412670172896167501956) (lf 9150485886046581620800) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 135805726941351) (lf 1130496975293464602) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 868359) (lf 7969786163542802956324) (lf 80999653353768227677749252)) (node (lf 90068884478223274941366282) (lf 12214845494) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 42336231399437) (lf 109959619362888) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040053) (lf 1103489671985922086) (lf 2040053) (lf 2040053))) (node (node (lf 10403111059) (lf 112160655638556) (lf 15973417070) (lf 10403111059)) (node (lf 864788446912544912) (lf 123159932829786) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1531270608053633044) (lf 1117019159881777254) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 3211535) (lf 16845930564) (lf 3211535) (lf 3211535))) (node (node (lf 85232590831888008332066826) (lf 15301640232) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 105565935550638) (lf 981884782781349942) (lf 105565935550638) (lf 105565935550638)) (node (lf 14698504347) (lf 137998105182220) (lf 14698504347) (lf 14698504347)) (node (lf 3227975) (lf 972878683709308936) (lf 3227975) (lf 3227975)))) (node (node (node (lf 1409392645) (lf 10469212171) (lf 104463671476246) (lf 1409392645)) (node (lf 12013838499) (lf 864785690750566444) (lf 12013838499) (lf 12013838499)) (node (lf 7896134315035445444742) (lf 8265105220901695832128) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 69826572574827) (lf 1130534358689366042) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 253969) (lf 1008906381418037302) (lf 104464745218086) (lf 253969)) (node (lf 97318390292621) (lf 116561118134336) (lf 97318390292621) (lf 97318390292621)) (node (lf 5436465223) (lf 8043744303011894837332) (lf 5436465223) (lf 5436465223)) (node (lf 16712130743) (lf 1130512369530224682) (lf 16712130743) (lf 16712130743))) (node (node (lf 954848892909928580) (lf 819740901202378780) (lf 118760409858116) (lf 954848892909928580)) (node (lf 11437260579116744491030) (lf 136354743648356) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 14564384967) (lf 1103473177297993736) (lf 14564384967) (lf 14564384967)) (node (lf 3195163) (lf 1130534361910591562) (lf 3195163) (lf 3195163))) (node (node (lf 1946378261) (lf 963875879145439272) (lf 1946378261) (lf 1946378261)) (node (lf 106115624272032) (lf 1080969471201902650) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101255839) (lf 1103475377126588436) (lf 15101255839) (lf 15101255839)) (node (lf 3375445) (lf 118756383326216) (lf 3375445) (lf 3375445)))) (node (node (node (lf 1105927) (lf 11543863340) (lf 12349292570) (lf 1105927)) (node (lf 125355869642914) (lf 918828889097732140) (lf 125355869642914) (lf 125355869642914)) (node (lf 12101460469257547055112) (lf 8855473088855513284672) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 1974385) (lf 1130514567882424352) (lf 1974385) (lf 1974385))) (node (node (lf 1302663) (lf 105560230330375) (lf 11409162282) (lf 1302663)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (node (lf 62128917192781) (lf 116556689129556) (lf 62128917192781) (lf 62128917192781)) (node (lf 2056413) (lf 16845766704) (lf 2056413) (lf 2056413))) (node (node (lf 12416376981) (lf 7822320292945868685340) (lf 12416376981) (lf 12416376981)) (node (lf 9076653869361651826838) (lf 1035927976698921014) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 66526963769429) (lf 137997836746760) (lf 66526963769429) (lf 66526963769429)) (node (lf 3309863) (lf 666607517010395144) (lf 3309863) (lf 3309863))) (node (node (lf 1302559) (lf 1026937269984591912) (lf 1302559) (lf 1302559)) (node (lf 1613893) (lf 1026937269984591930) (lf 1613893) (lf 1613893)) (node (lf 15101272225) (lf 16845537300) (lf 15101272225) (lf 15101272225)) (node (lf 3440993) (lf 91268860657676) (lf 3440993) (lf 3440993))))) (node (node (node (node (lf 155659) (lf 3375473) (lf 6493947549655459119124) (lf 155659)) (node (lf 53330676293649) (lf 126452293746728) (lf 53330676293649) (lf 53330676293649)) (node (lf 125908377215173) (lf 8456585274) (lf 125908377215173) (lf 125908377215173)) (node (lf 134155788124324) (lf 137998776270870) (lf 134155788124324) (lf 134155788124324))) (node (node (lf 1138699) (lf 14228217940) (lf 111061412429856) (lf 1138699)) (node (lf 22542605918217) (lf 105565330604086) (lf 22542605918217) (lf 22542605918217)) (node (lf 113813212455107) (lf 981894677043822664) (lf 113813212455107) (lf 113813212455107)) (node (lf 2007219) (lf 134701180911652) (lf 2007219) (lf 2007219))) (node (node (lf 11879456909) (lf 94568469331996) (lf 12752191550) (lf 11879456909)) (node (lf 62126769446953) (lf 14227947604) (lf 62126769446953) (lf 62126769446953)) (node (lf 14698602707) (lf 1035951066711900256) (lf 14698602707) (lf 14698602707)) (node (lf 3178761) (lf 1103500668712976446) (lf 3178761) (lf 3178761))) (node (node (lf 972878685320429716) (lf 1080958476085461032) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 69823350956091) (lf 918834386655871030) (lf 69823350956091) (lf 69823350956091)) (node (lf 136904298930377) (lf 1103478675124649996) (lf 136904298930377) (lf 136904298930377)) (node (lf 3244351) (lf 91268592222216) (lf 3244351) (lf 3244351)))) (node (node (node (lf 1204363) (lf 3219847) (lf 9932767252) (lf 1204363)) (node (lf 123705863938193) (lf 126455380754476) (lf 123705863938193) (lf 123705863938193)) (node (lf 56630687899719) (lf 8265060184905422045248) (lf 56630687899719) (lf 56630687899719)) (node (lf 1108016365720846502) (lf 1130507970409906202) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 95118293082253) (lf 16107044875) (lf 12349374500) (lf 95118293082253)) (node (lf 95669055742090) (lf 14227767354) (lf 95669055742090) (lf 95669055742090)) (node (lf 1495237412451287052) (lf 8265096220299510841420) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 8523817079) (lf 134701315129382) (lf 8523817079) (lf 8523817079))) (node (node (lf 7748434236364146507923) (lf 123155772080156) (lf 8781541996272953114686) (lf 7748434236364146507923)) (node (lf 1080969475564863632) (lf 131956025983066) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 119311307415701) (lf 1103458883646619656) (lf 119311307415701) (lf 119311307415701)) (node (lf 3326223) (lf 138001997496390) (lf 3326223) (lf 3326223))) (node (node (lf 120407194837147) (lf 16643981352) (lf 120407194837147) (lf 120407194837147)) (node (lf 105015575691422) (lf 1035927976967716918) (lf 105015575691422) (lf 105015575691422)) (node (lf 14832853197) (lf 1103512759985618956) (lf 14832853197) (lf 14832853197)) (node (lf 3490121) (lf 7305793433487435923464) (lf 3490121) (lf 3490121)))) (node (node (node (lf 4630683653) (lf 963856091224653852) (lf 111060741341206) (lf 4630683653)) (node (lf 15235080355) (lf 1035922479140782124) (lf 15235080355) (lf 15235080355)) (node (lf 8486466157489704943750) (lf 8412697187890150195264) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 69826572574767) (lf 1130494776672829472) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 112159514787898) (lf 11140726822) (lf 385055)) (node (lf 96768634470564) (lf 125357211287616) (lf 96768634470564) (lf 96768634470564)) (node (lf 7449731143) (lf 9150548947436481200212) (lf 7449731143) (lf 7449731143)) (node (lf 2039929) (lf 1130522265135022122) (lf 2039929) (lf 2039929))) (node (node (lf 10256777044238822162438) (lf 918820090991296540) (lf 13288210502) (lf 10256777044238822162438)) (node (lf 101717107957911) (lf 136354877866086) (lf 101717107957911) (lf 101717107957911)) (node (lf 118211661586583) (lf 1103478674856214536) (lf 118211661586583) (lf 118211661586583)) (node (lf 3211553) (lf 2056272) (lf 3211553) (lf 3211553))) (node (node (lf 88521223397525) (lf 105561572507688) (lf 88521223397525) (lf 88521223397525)) (node (lf 4765294659) (lf 954873077803057210) (lf 4765294659) (lf 4765294659)) (node (lf 1008926177661403294) (lf 1103486372243030036) (lf 1008926177661403294) (lf 1008926177661403294)) (node (lf 3490133) (lf 81373255860236) (lf 3490133) (lf 3490133)))) (node (node (node (lf 581639) (lf 1035922481624170540) (lf 7969903251635556663322) (lf 581639)) (node (lf 30239321546787) (lf 8486457131592242069548) (lf 30239321546787) (lf 30239321546787)) (node (lf 119310502109321) (lf 9150666030031676768320) (lf 119310502109321) (lf 119310502109321)) (node (lf 202317723467824) (lf 16442982432) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 1695903) (lf 1117004867103031372) (lf 104465416306736) (lf 1695903)) (node (lf 11879702695) (lf 13422805064) (lf 11879702695) (lf 11879702695)) (node (lf 101553310987325458780586000) (lf 8855419057754612645974) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1720444884563640382) (lf 134703329247300) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14563942551) (lf 7896161312436369653788) (lf 14563942551) (lf 14563942551)) (node (lf 16711622839) (lf 100064014319670) (lf 16711622839) (lf 16711622839)) (node (lf 123709622509781) (lf 16845438984) (lf 123709622509781) (lf 123709622509781)) (node (lf 3522857) (lf 7305604282303086018568) (lf 3522857) (lf 3522857))) (node (node (lf 2080595991) (lf 981902372551442472) (lf 2080595991) (lf 2080595991)) (node (lf 46734412161093) (lf 1008923970718318650) (lf 46734412161093) (lf 46734412161093)) (node (lf 7181475939) (lf 1103469879702585366) (lf 7181475939) (lf 7181475939)) (node (lf 3391845) (lf 96766418878476) (lf 3391845) (lf 3391845))))) (node (node (node (node (lf 548883) (lf 3482023) (lf 7010483405318030360596) (lf 548883)) (node (lf 87046201075363972919820304) (lf 1117024657037197352) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 117111747289221) (lf 7527172407557188288576) (lf 117111747289221) (lf 117111747289221)) (node (lf 13208400242012121219142) (lf 16845553686) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 614411) (lf 14630469643) (lf 130852622024736) (lf 614411)) (node (lf 1333088032240467976) (lf 117659958689846) (lf 1333088032240467976) (lf 1333088032240467976)) (node (lf 8043708269824413548682) (lf 8855446071655795523656) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 2023603) (lf 16845668388) (lf 2023603) (lf 2023603))) (node (node (lf 1204243) (lf 7822194192156302082076) (lf 13154844740) (lf 1204243)) (node (lf 91882494649641645491159056) (lf 119861129461846) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 14698569875) (lf 9150666047623862812768) (lf 14698569875) (lf 14698569875)) (node (lf 3293449) (lf 1130534361105285182) (lf 3293449) (lf 3293449))) (node (node (lf 1269787) (lf 475176) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 954863185017077814) (lf 69823216705567) (lf 69823216705567)) (node (lf 9150593986187843240136) (lf 1130507969470382092) (lf 9150593986187843240136) (lf 9150593986187843240136)) (node (lf 3547567) (lf 7305703361494888349704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1597587) (lf 3408255) (lf 84672461881366) (lf 1597587)) (node (lf 123708011454609) (lf 11543756844) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217821735768159698950) (lf 918839885556187200) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9076870067985174806694) (lf 1130512368456482842) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 112710479093893) (lf 16644137080) (lf 108862657576996) (lf 112710479093893)) (node (lf 26941055131685) (lf 15301640250) (lf 26941055131685) (lf 26941055131685)) (node (lf 121509793800333) (lf 8855419052257054507084) (lf 121509793800333) (lf 121509793800333)) (node (lf 8523800679) (lf 16443031590) (lf 8523800679) (lf 8523800679))) (node (node (lf 10182981046450943836164) (lf 131951865233436) (lf 130854635290686) (lf 10182981046450943836164)) (node (lf 12282388643) (lf 126458870415456) (lf 12282388643) (lf 12282388643)) (node (lf 9002984002601856041108) (lf 1103464381204840456) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 3277077) (lf 16845946950) (lf 3277077) (lf 3277077))) (node (node (lf 981871590655615114) (lf 105557411708968) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 35738356162593) (lf 100064014712886) (lf 35738356162593) (lf 35738356162593)) (node (lf 15101304989) (lf 1103466581033435156) (lf 15101304989) (lf 15101304989)) (node (lf 3391821) (lf 7453376393276635529224) (lf 3391821) (lf 3391821)))) (node (node (node (lf 11074084997) (lf 94560953106443) (lf 6125039693076896153626) (lf 11074084997)) (node (lf 1351717) (lf 864785693569187884) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 9150566950839874437184) (lf 40136939708425) (lf 40136939708425)) (node (lf 69826438291535) (lf 134702523744288) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1187979) (lf 125351036928007) (lf 96768432144426) (lf 1187979)) (node (lf 1433647) (lf 136352327729216) (lf 1433647) (lf 1433647)) (node (lf 1695943) (lf 9150593983432754987092) (lf 1695943) (lf 1695943)) (node (lf 25233924184) (lf 138001058758704) (lf 25233924184) (lf 25233924184))) (node (node (lf 12282159251) (lf 85769020981276) (lf 118760812511306) (lf 12282159251)) (node (lf 135802102669479) (lf 1032298) (lf 135802102669479) (lf 135802102669479)) (node (lf 1777753) (lf 1103486371437723656) (lf 1777753) (lf 1777753)) (node (lf 3326241) (lf 1130534362850115672) (lf 3326241) (lf 3326241))) (node (node (lf 88521223348365) (lf 954875276826345512) (lf 88521223348365) (lf 88521223348365)) (node (lf 13624713411) (lf 1117002666804314170) (lf 13624713411) (lf 13624713411)) (node (lf 119861130412190) (lf 1103490770289606676) (lf 119861130412190) (lf 119861130412190)) (node (lf 3342681) (lf 6272586616372495335436) (lf 3342681) (lf 3342681)))) (node (node (node (lf 1630343) (lf 12214919222) (lf 90170691190816) (lf 1630343)) (node (lf 88859811084653856798556166) (lf 8265105209906579554348) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 972888033719779464) (lf 8265060189303468556360) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175186096) (lf 1103475378200330276) (lf 16175186096) (lf 16175186096))) (node (node (lf 1140957193) (lf 1008922873824018516) (lf 8781532981377116962864) (lf 1140957193)) (node (lf 12819226795) (lf 123158993305676) (lf 12819226795) (lf 12819226795)) (node (lf 101553901350691461164236816) (lf 9150593984532266614870) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 3195139) (lf 138002266783818) (lf 3195139) (lf 3195139))) (node (node (lf 10805747849) (lf 8486511165991677591580) (lf 10805747849) (lf 10805747849)) (node (lf 4228341787) (lf 8043645207327418089526) (lf 4228341787) (lf 4228341787)) (node (lf 123709622509769) (lf 1130484879725854732) (lf 123709622509769) (lf 123709622509769)) (node (lf 3260715) (lf 6493974564656153624584) (lf 3260715) (lf 3260715))) (node (node (lf 10805829783) (lf 1026940568519524392) (lf 10805829783) (lf 10805829783)) (node (lf 55530505150469) (lf 1117012562409111610) (lf 55530505150469) (lf 55530505150469)) (node (lf 15369789603) (lf 1103473178237517846) (lf 15369789603) (lf 15369789603)) (node (lf 3539301) (lf 107761535320076) (lf 3539301) (lf 3539301))))) (node (node (node (node (lf 1138821) (lf 3375481) (lf 8781442893991406600212) (lf 1138821)) (node (lf 106113677910173) (lf 105564659515436) (lf 106113677910173) (lf 106113677910173)) (node (lf 7822338331541218279556) (lf 8265042170506912530496) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 131407143526599) (lf 1103472078994309146) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1663115) (lf 15301927012) (lf 91270471270436) (lf 1663115)) (node (lf 58827026571307) (lf 126456051843126) (lf 58827026571307) (lf 58827026571307)) (node (lf 981897982089117834) (lf 1035937872572366920) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 1859795) (lf 1130500274633703462) (lf 1859795) (lf 1859795))) (node (node (lf 10134659219) (lf 100066027552796) (lf 13557497930) (lf 10134659219)) (node (lf 106114751766673) (lf 14362165334) (lf 106114751766673) (lf 106114751766673)) (node (lf 48933972254741) (lf 1080990361923174502) (lf 48933972254741) (lf 48933972254741)) (node (lf 3244301) (lf 138001863278660) (lf 3244301) (lf 3244301))) (node (node (lf 50031738724379) (lf 14227767336) (lf 50031738724379) (lf 50031738724379)) (node (lf 96114251527134608588390430) (lf 8412697182392592056374) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 190221619118106) (lf 1130512367516958732) (lf 190221619118106) (lf 190221619118106)) (node (lf 3293509) (lf 855785093397463048) (lf 3293509) (lf 3293509)))) (node (node (node (lf 872488965) (lf 9328607239) (lf 93468555034646) (lf 872488965)) (node (lf 2885984291) (lf 8486322023603420708908) (lf 2885984291) (lf 2885984291)) (node (lf 127007486189767) (lf 8486457142587358347328) (lf 127007486189767) (lf 127007486189767)) (node (lf 1630363545428901930) (lf 1103500666297057306) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 7526974222789667537028) (lf 100064886734902) (lf 7305703377987562766374) (lf 7526974222789667537028)) (node (lf 24741897609229) (lf 16643981370) (lf 24741897609229) (lf 24741897609229)) (node (lf 990904631520952460) (lf 1026932873683042380) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 7986798647) (lf 134702523826218) (lf 7986798647) (lf 7986798647))) (node (node (lf 10537312389) (lf 7084369465202851627036) (lf 8781541999571487998020) (lf 10537312389)) (node (lf 34638307680295) (lf 15033417824) (lf 34638307680295) (lf 34638307680295)) (node (lf 48934106488855) (lf 1103469878763061256) (lf 48934106488855) (lf 48934106488855)) (node (lf 3277079) (lf 1103500669518282826) (lf 3277079) (lf 3277079))) (node (node (lf 18143888236565) (lf 126450682773544) (lf 18143888236565) (lf 18143888236565)) (node (lf 106115691323553) (lf 954868679756480570) (lf 106115691323553) (lf 106115691323553)) (node (lf 15101288663) (lf 1103472078591655956) (lf 15101288663) (lf 15101288663)) (node (lf 3211601) (lf 909801896888844296) (lf 3211601) (lf 3211601)))) (node (node (node (lf 13221601413) (lf 126453166161960) (lf 87971265249306) (lf 13221601413)) (node (lf 88255274378863047984037892) (lf 8265042159511796252716) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 48933703852101) (lf 9150593972437638709312) (lf 48933703852101) (lf 48933703852101)) (node (lf 131957436235950) (lf 1103489671583268896) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 1695889) (lf 9329164346) (lf 891806190077001770) (lf 1695889)) (node (lf 7449485359) (lf 117661166649416) (lf 7449485359) (lf 7449485359)) (node (lf 62127843434569) (lf 1035944469642133588) (lf 62127843434569) (lf 62127843434569)) (node (lf 1121531563521802424) (lf 1130514568956166192) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 14429905047) (lf 8043645193033766928412) (lf 130856380121176) (lf 14429905047)) (node (lf 7010591510958326464662) (lf 864791188308705334) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 53332287348809) (lf 1103490769484300296) (lf 53332287348809) (lf 53332287348809)) (node (lf 3162407) (lf 7305541231908302716936) (lf 3162407) (lf 3162407))) (node (node (lf 990879889489084564) (lf 1080976068271767592) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 14161600707) (lf 1117004865827602490) (lf 14161600707) (lf 14161600707)) (node (lf 193520556769312) (lf 134700107169812) (lf 193520556769312) (lf 193520556769312)) (node (lf 3490139) (lf 7010483400919983849484) (lf 3490139) (lf 3490139)))) (node (node (node (lf 9740061023700435124228) (lf 1138746) (lf 855785095008075808) (lf 9740061023700435124228)) (node (lf 127005875298467) (lf 1035922479409578028) (lf 127005875298467) (lf 127005875298467)) (node (lf 50032947060803) (lf 8265096218100487585864) (lf 50032947060803) (lf 50032947060803)) (node (lf 974899) (lf 138001058660388) (lf 974899) (lf 974899))) (node (node (lf 2214731785) (lf 1117010364392734806) (lf 111062486171696) (lf 2214731785)) (node (lf 16040583343) (lf 131955086458956) (lf 16040583343) (lf 16040583343)) (node (lf 5704933395) (lf 8486529214475047567450) (lf 5704933395) (lf 5704933395)) (node (lf 3260675) (lf 138003206307928) (lf 3260675) (lf 3260675))) (node (node (lf 14563844233) (lf 1080949679992946716) (lf 14563844233) (lf 14563844233)) (node (lf 483373) (lf 8855301946572114755638) (lf 483373) (lf 483373)) (node (lf 14564384969) (lf 1130488178260787212) (lf 14564384969) (lf 14564384969)) (node (lf 3211569) (lf 828752500516749320) (lf 3211569) (lf 3211569))) (node (node (lf 12819095707) (lf 1117012562409111592) (lf 12819095707) (lf 12819095707)) (node (lf 97926681115941660810297348) (lf 1117015860944044090) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876069) (lf 134702523662358) (lf 1876069) (lf 1876069)) (node (lf 3457383) (lf 9395896332) (lf 3457383) (lf 3457383)))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 6051225691885624573972) (lf 155653)) (node (lf 1318945) (lf 1117015860944044072) (lf 1318945) (lf 1318945)) (node (lf 125908377182403) (lf 126452293746746) (lf 125908377182403) (lf 125908377182403)) (node (lf 134155788370116) (lf 1130512368188047382) (lf 134155788370116) (lf 134155788370116))) (node (node (lf 9731907717) (lf 13691347020) (lf 8781532972581023940640) (lf 9731907717)) (node (lf 1035927981531652230) (lf 9150666019036560490540) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 99740291179273090748661770) (lf 8265105225299742343240) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 2056437) (lf 1130512369127571492) (lf 2056437) (lf 2056437))) (node (node (lf 5436219409) (lf 136348770959466) (lf 891817192172601406) (lf 5436219409)) (node (lf 35737416605737) (lf 123159530176596) (lf 35737416605737) (lf 35737416605737)) (node (lf 14698586323) (lf 119855224012890) (lf 14698586323) (lf 14698586323)) (node (lf 3514795) (lf 1130512370872401982) (lf 3514795) (lf 3514795))) (node (node (lf 14564139145) (lf 1026915279751708712) (lf 14564139145) (lf 14564139145)) (node (lf 1423172670513840156) (lf 900819988146356278) (lf 1423172670513840156) (lf 1423172670513840156)) (node (lf 136903762026697) (lf 1103473177566429196) (lf 136903762026697) (lf 136903762026697)) (node (lf 3424567) (lf 7305658325498614562824) (lf 3424567) (lf 3424567)))) (node (node (node (lf 1204359) (lf 3506553) (lf 8781541973183208931348) (lf 1204359)) (node (lf 12953329821) (lf 119858310889516) (lf 12953329821) (lf 12953329821)) (node (lf 1630279) (lf 900825487046672448) (lf 1630279) (lf 1630279)) (node (lf 131407143297191) (lf 1130500273828397082) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 1106026) (lf 96768029491236) (lf 81000833945388945089052676)) (node (lf 90068884532267570048622602) (lf 12885426234) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 44535388872717) (lf 9150666034429723279432) (lf 44535388872717) (lf 44535388872717)) (node (lf 2007269) (lf 1130511269750145062) (lf 2007269) (lf 2007269))) (node (node (lf 12013723795) (lf 116558702215196) (lf 8781532989073698357310) (lf 12013723795)) (node (lf 1080969475564880044) (lf 125358956118106) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1531272257522401300) (lf 1117024657037197418) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 3244303) (lf 1130534361507938372) (lf 3244303) (lf 3244303))) (node (node (lf 85232590957989897477251082) (lf 15435874344) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 105565935550622) (lf 8412724203990356328502) (lf 105565935550622) (lf 105565935550622)) (node (lf 9224362949183415074970) (lf 1103500665357533196) (lf 9224362949183415074970) (lf 9224362949183415074970)) (node (lf 3260743) (lf 12349145096) (lf 3260743) (lf 3260743)))) (node (node (node (lf 2483134469) (lf 10470121500) (lf 107762206408726) (lf 2483134469)) (node (lf 15235063971) (lf 918828887084318764) (lf 15235063971) (lf 15235063971)) (node (lf 8486430125394151096454) (lf 8412679173491640680512) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 62129856929871) (lf 1103472079396962336) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 385041) (lf 100064887128118) (lf 891803991053746214) (lf 385041)) (node (lf 95119232770189) (lf 117660629778496) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449747535) (lf 8265105231896812109908) (lf 7449747535) (lf 7449747535)) (node (lf 16577781975) (lf 1130514568553513002) (lf 16577781975) (lf 16577781975))) (node (node (lf 1237015) (lf 819740902544556060) (lf 111063962566726) (lf 1237015)) (node (lf 11437512784544503578662) (lf 15301853284) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564384919) (lf 1130494775062216712) (lf 14564384919) (lf 14564384919)) (node (lf 3244315) (lf 134704670638160) (lf 3244315) (lf 3244315))) (node (node (lf 18143888187405) (lf 105560230330408) (lf 18143888187405) (lf 18143888187405)) (node (lf 106115624206496) (lf 1116998268757737530) (lf 106115624206496) (lf 106115624206496)) (node (lf 14698602703) (lf 1130496974890811412) (lf 14698602703) (lf 14698602703)) (node (lf 3391829) (lf 130851011411976) (lf 3391829) (lf 3391829)))) (node (node (node (lf 73735) (lf 94561892663303) (lf 7305793443383040573466) (lf 73735)) (node (lf 125355399856260) (lf 918828890439909420) (lf 125355399856260) (lf 125355399856260)) (node (lf 119310502125765) (lf 1080969471202246720) (lf 119310502125765) (lf 119310502125765)) (node (lf 62129856716849) (lf 134700912476192) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 1433735) (lf 1116998270033264704) (lf 118758665027626) (lf 1433735)) (node (lf 7449468967) (lf 13422641224) (lf 7449468967) (lf 7449468967)) (node (lf 62128917192777) (lf 1080980467258097748) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007261) (lf 1130534360165761072) (lf 2007261) (lf 2007261))) (node (node (lf 14563860629) (lf 8265060165114212745244) (lf 14563860629) (lf 14563860629)) (node (lf 9076653868811560468630) (lf 100062672142390) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 66526426865737) (lf 1103500665089097736) (lf 66526426865737) (lf 66526426865737)) (node (lf 3375401) (lf 81372987424776) (lf 3375401) (lf 3375401))) (node (node (lf 2214846491) (lf 1080980466318344232) (lf 2214846491) (lf 2214846491)) (node (lf 55530236715075) (lf 1035944469373550650) (lf 55530236715075) (lf 55530236715075)) (node (lf 123709823844512) (lf 1130534358286712852) (lf 123709823844512) (lf 123709823844512)) (node (lf 3490145) (lf 828755799320117260) (lf 3490145) (lf 3490145))))) (node (node (node (node (lf 286731) (lf 3408241) (lf 7010456383720266088468) (lf 286731)) (node (lf 10625612834976808796176) (lf 131948912394280) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 117111478853765) (lf 1117024657037197370) (lf 117111478853765) (lf 117111478853765)) (node (lf 1892455) (lf 1103500666028621846) (lf 1892455) (lf 1892455))) (node (node (lf 106507) (lf 14362402902) (lf 972865486348484640) (lf 106507)) (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (node (lf 120410416455883) (lf 8855419050058031251528) (lf 120410416455883) (lf 120410416455883)) (node (lf 2056439) (lf 137999715794980) (lf 2056439) (lf 2056439))) (node (node (lf 10805715081) (lf 6715389547731715719196) (lf 1071961177267748926) (lf 10805715081)) (node (lf 91880723694654925561987088) (lf 131955623329876) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14430134467) (lf 8855473106447699329120) (lf 14430134467) (lf 14430134467)) (node (lf 3211529) (lf 1130522266477199422) (lf 3211529) (lf 3211529))) (node (node (lf 972878684649324680) (lf 1116987273641295912) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 69823350956087) (lf 8855355989767643299894) (lf 69823350956087) (lf 69823350956087)) (node (lf 15101272265) (lf 1130500272888872972) (lf 15101272265) (lf 15101272265)) (node (lf 3277119) (lf 7305676339897124077576) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1335435) (lf 3416479) (lf 118757188632596) (lf 1335435)) (node (lf 123708011454621) (lf 11543593004) (lf 123708011454621) (lf 123708011454621)) (node (lf 98530627489893313900199942) (lf 8412634137495366893632) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1071983720075411622) (lf 1103489671180615706) (lf 1071983720075411622) (lf 1071983720075411622))) (node (node (lf 112710479126669) (lf 16107266160) (lf 7305766427282834440228) (lf 112710479126669)) (node (lf 94569476931722) (lf 14362001466) (lf 94569476931722) (lf 94569476931722)) (node (lf 1495239061920055308) (lf 8855392030659290234956) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 8121147495) (lf 137999850012710) (lf 8121147495) (lf 8121147495))) (node (node (lf 1220629) (lf 125354795368476) (lf 111063425695806) (lf 1220629)) (node (lf 3959873587) (lf 136354072559706) (lf 3959873587) (lf 3959873587)) (node (lf 121510330671253) (lf 1130480481410842632) (lf 121510330671253) (lf 121510330671253)) (node (lf 3178773) (lf 1103500669249847366) (lf 3178773) (lf 3178773))) (node (node (lf 120407060603027) (lf 1032232) (lf 120407060603027) (lf 120407060603027)) (node (lf 1581121) (lf 8855473083357955145782) (lf 1581121) (lf 1581121)) (node (lf 14832853149) (lf 1130534357749841932) (lf 14832853149) (lf 14832853149)) (node (lf 3195211) (lf 882780299124572168) (lf 3195211) (lf 3195211)))) (node (node (node (lf 4630814725) (lf 1008892087498440732) (lf 10066984982) (lf 4630814725)) (node (lf 12013887651) (lf 94565114003500) (lf 12013887651) (lf 12013887651)) (node (lf 1646665) (lf 8486484164185122619456) (lf 1646665) (lf 1646665)) (node (lf 69826438324327) (lf 1103475377931894816) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 119855827861562) (lf 118758396592166) (lf 647199)) (node (lf 96768634470540) (lf 126456722931776) (lf 96768634470540) (lf 96768634470540)) (node (lf 13893198023) (lf 8412724220483030745172) (lf 13893198023) (lf 13893198023)) (node (lf 206716307161176) (lf 16443064362) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 10256777044239291965446) (lf 954848888547131420) (lf 118760544075846) (lf 10256777044239291965446)) (node (lf 105015777091751) (lf 15436071014) (lf 105015777091751) (lf 105015777091751)) (node (lf 14430036119) (lf 1130500272620437512) (lf 14430036119) (lf 14430036119)) (node (lf 3244321) (lf 138004682096720) (lf 3244321) (lf 3244321))) (node (node (lf 88521223397517) (lf 918844280247222312) (lf 88521223397517) (lf 88521223397517)) (node (lf 5033730115) (lf 1008916274136809530) (lf 5033730115) (lf 5033730115)) (node (lf 123159933796510) (lf 1130507970007253012) (lf 123159933796510) (lf 123159933796510)) (node (lf 3359063) (lf 5682272791614206427148) (lf 3359063) (lf 3359063)))) (node (node (node (lf 1122439) (lf 94567328989228) (lf 118757591285786) (lf 1122439)) (node (lf 56628540153895) (lf 8855392013067104190508) (lf 56628540153895) (lf 56628540153895)) (node (lf 118760746303684) (lf 1080969472141819968) (lf 118760746303684) (lf 118760746303684)) (node (lf 1974510) (lf 16845635616) (lf 1974510) (lf 1974510))) (node (node (lf 1695919) (lf 963886877550231636) (lf 7305793455477668479024) (lf 1695919)) (node (lf 12819243183) (lf 116561923440716) (lf 12819243183) (lf 12819243183)) (node (lf 101553901283135817486237712) (lf 981902374967394390) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 210015244697662) (lf 134703463465030) (lf 210015244697662) (lf 210015244697662))) (node (node (lf 12416376969) (lf 8265096193911231774748) (lf 12416376969) (lf 12416376969)) (node (lf 16711688377) (lf 7379562420672666271798) (lf 16711688377) (lf 16711688377)) (node (lf 119311441764553) (lf 1103512759717183496) (lf 119311441764553) (lf 119311441764553)) (node (lf 3162411) (lf 84671522357256) (lf 3162411) (lf 3162411))) (node (node (lf 4228112411) (lf 1008923970718318632) (lf 4228112411) (lf 4228112411)) (node (lf 55530505183301) (lf 1035947767908483130) (lf 55530505183301) (lf 55530505183301)) (node (lf 7181492323) (lf 1130491477466808342) (lf 7181492323) (lf 7181492323)) (node (lf 3424613) (lf 855785093665898508) (lf 3424613) (lf 3424613))))) (node (node (node (node (lf 548899) (lf 3359091) (lf 87970862596116) (lf 548899)) (node (lf 10625756967207516225552) (lf 131949851967528) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 125907840311429) (lf 7822320312737077985344) (lf 125907840311429) (lf 125907840311429)) (node (lf 13208400242012121219110) (lf 1130534358420930582) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1155211) (lf 14630871130) (lf 828753601907441700) (lf 1155211)) (node (lf 1333091880732508168) (lf 119858981978166) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 927853687049044106) (lf 9150593976835685220424) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 2056419) (lf 1103512761596231716) (lf 2056419) (lf 2056419))) (node (node (lf 1543675923) (lf 8412490002516081475612) (lf 108863999836230) (lf 1543675923)) (node (lf 106114751783085) (lf 123159664394326) (lf 106114751783085) (lf 106114751783085)) (node (lf 8043744303020015894674) (lf 1117015861346893920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 3326217) (lf 1103490773510832196) (lf 3326217) (lf 3326217))) (node (node (lf 32437673631771) (lf 12885426216) (lf 32437673631771) (lf 32437673631771)) (node (lf 69823216672815) (lf 8043744286519220420662) (lf 69823216672815) (lf 69823216672815)) (node (lf 1794139) (lf 1103489670241091596) (lf 1794139) (lf 1794139)) (node (lf 3178821) (lf 792708306576998408) (lf 3178821) (lf 3178821)))) (node (node (node (lf 1597603) (lf 3441023) (lf 87970996813846) (lf 1597603)) (node (lf 8265006124671624773776) (lf 819749694074175532) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 118210990497987) (lf 7896161332227578953792) (lf 118210990497987) (lf 118210990497987)) (node (lf 61030076604459) (lf 1130514567479771162) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 112711552835717) (lf 1106046) (lf 130852890460196) (lf 112711552835717)) (node (lf 3288703019) (lf 15435874362) (lf 3288703019) (lf 3288703019)) (node (lf 120960038027460) (lf 8486511192379956658252) (lf 120960038027460) (lf 120960038027460)) (node (lf 8523800663) (lf 16845684774) (lf 8523800663) (lf 8523800663))) (node (node (lf 10537312403) (lf 136349911810076) (lf 891820483728162884) (lf 10537312403)) (node (lf 12282388627) (lf 15033253984) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1130485978969063432) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3162391) (lf 1130534361642156102) (lf 3162391) (lf 3162391))) (node (node (lf 981870491076804746) (lf 112155286781992) (lf 981870491076804746) (lf 981870491076804746)) (node (lf 4362477601) (lf 1080963974583681078) (lf 4362477601) (lf 4362477601)) (node (lf 14832804045) (lf 1130488178797658132) (lf 14832804045) (lf 14832804045)) (node (lf 3457357) (lf 891787498379329544) (lf 3457357) (lf 3457357)))) (node (node (node (lf 13221568645) (lf 1138728) (lf 6272613645666841002010) (lf 13221568645)) (node (lf 55528088969251) (lf 9150449846254446313516) (lf 55528088969251) (lf 55528088969251)) (node (lf 48933703852103) (lf 981890280339488832) (lf 48933703852103) (lf 48933703852103)) (node (lf 132507192058063) (lf 138001058627616) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1187975) (lf 7114014727) (lf 855785095679164458) (lf 1187975)) (node (lf 3288719403) (lf 12885934144) (lf 3288719403) (lf 3288719403)) (node (lf 16040714439) (lf 1008922873220038740) (lf 16040714439) (lf 16040714439)) (node (lf 136905775325369) (lf 1130507971886301232) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 14429642899) (lf 1116978477548388380) (lf 130855440597066) (lf 14429642899)) (node (lf 105015642841255) (lf 136355548954736) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287348821) (lf 1130507969201946632) (lf 53332287348821) (lf 53332287348821)) (node (lf 3178789) (lf 16443621486) (lf 3178789) (lf 3178789))) (node (node (lf 121506840682637) (lf 1008918473160097832) (lf 121506840682637) (lf 121506840682637)) (node (lf 14161584323) (lf 1035940071326974010) (lf 14161584323) (lf 14161584323)) (node (lf 1843297) (lf 1130512368053829652) (lf 1843297) (lf 1843297)) (node (lf 3391835) (lf 7010456379322219577356) (lf 3391835) (lf 3391835)))) (node (node (node (lf 1122313) (lf 12214951990) (lf 6494001599448057430048) (lf 1122313)) (node (lf 88859811120682653817520134) (lf 8486511174787770613804) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 118760746303624) (lf 9150503904843137646664) (lf 118760746303624) (lf 118760746303624)) (node (lf 1974448) (lf 1130496975964553252) (lf 1974448) (lf 1974448))) (node (node (lf 2214731789) (lf 1008922874092453972) (lf 891809488611885104) (lf 2214731789)) (node (lf 16040452267) (lf 125358016593996) (lf 16040452267) (lf 16040452267)) (node (lf 1728595) (lf 1035945570495938646) (lf 1728595) (lf 1728595)) (node (lf 3219847) (lf 16443179088) (lf 3219847) (lf 3219847))) (node (node (lf 12416458901) (lf 1026906484061798428) (lf 12416458901) (lf 12416458901)) (node (lf 3959775259) (lf 8265006136212335362102) (lf 3959775259) (lf 3959775259)) (node (lf 136904298930391) (lf 1103464381473275916) (lf 136904298930391) (lf 136904298930391)) (node (lf 3309867) (lf 7305631303900850290696) (lf 3309867) (lf 3309867))) (node (node (lf 12819112095) (lf 1035947767908483112) (lf 12819112095) (lf 12819112095)) (node (lf 55531042021381) (lf 119855223881786) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504007363) (lf 1130494776001740822) (lf 15504007363) (lf 15504007363)) (node (lf 3359079) (lf 891789697402585100) (lf 3359079) (lf 3359079))))) (node (node (node (node (lf 1204357) (lf 3408249) (lf 12349243412) (lf 1204357)) (node (lf 123705863954589) (lf 109962706092076) (lf 123705863954589) (lf 123705863954589)) (node (lf 8412634141899923931268) (lf 8412616123096857378880) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143526567) (lf 1130493676758532122) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 15301640203) (lf 828755800930730020) (lf 1155085)) (node (lf 58827831877675) (lf 12214681654) (lf 58827831877675) (lf 58827831877675)) (node (lf 1679437) (lf 8855473093253559795784) (lf 1679437) (lf 1679437)) (node (lf 1859763) (lf 134702523793446) (lf 1859763) (lf 1859763))) (node (node (lf 10403094675) (lf 10469457948) (lf 118759604551760) (lf 10403094675)) (node (lf 132504104607917) (lf 131955757547606) (lf 132504104607917) (lf 132504104607917)) (node (lf 1531272257522516036) (lf 1117019159479009382) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 3260685) (lf 1103500669115629636) (lf 3260685) (lf 3260685))) (node (node (lf 50031738740763) (lf 14362001448) (lf 50031738740763) (lf 50031738740763)) (node (lf 106115691372719) (lf 8486484158687564480566) (lf 106115691372719) (lf 106115691372719)) (node (lf 1558295504352788506) (lf 1103492968776024076) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3342661) (lf 882806691161735176) (lf 3342661) (lf 3342661)))) (node (node (node (lf 1409359877) (lf 112159246352395) (lf 96767089967126) (lf 1409359877)) (node (lf 2886000675) (lf 819749697295401004) (lf 2886000675) (lf 2886000675)) (node (lf 127008023060679) (lf 8855392024062220468288) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630361895557480490) (lf 1130522264061280282) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 7527046280383705464964) (lf 918834388870463542) (lf 7969786164642314584102) (lf 7527046280383705464964)) (node (lf 3288703013) (lf 1032250) (lf 3288703013) (lf 3288703013)) (node (lf 120960037978252) (lf 8855473095452583051340) (lf 120960037978252) (lf 120960037978252)) (node (lf 7986667575) (lf 138001058709546) (lf 7986667575) (lf 7986667575))) (node (node (lf 14295474325) (lf 7527091322972686172188) (lf 7969903274725300846660) (lf 14295474325)) (node (lf 30239992635415) (lf 126459138850916) (lf 30239992635415) (lf 30239992635415)) (node (lf 12618104419557713788998) (lf 1130491476527284232) (lf 12618104419557713788998) (lf 12618104419557713788998)) (node (lf 3293463) (lf 1130522267282505802) (lf 3293463) (lf 3293463))) (node (node (lf 18143888236557) (lf 7114014760) (lf 18143888236557) (lf 18143888236557)) (node (lf 106115288670369) (lf 981890277923356730) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101288655) (lf 1130493676355878932) (lf 15101288655) (lf 15101288655)) (node (lf 3244369) (lf 111059801817096) (lf 3244369) (lf 3244369)))) (node (node (node (lf 11074183301) (lf 9329000488) (lf 93468823470106) (lf 11074183301)) (node (lf 125905692565667) (lf 9150485875051465343020) (lf 125905692565667) (lf 125905692565667)) (node (lf 44535120437257) (lf 1008911878103760960) (lf 44535120437257) (lf 44535120437257)) (node (lf 1080995317645164718) (lf 1130511269347491872) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 1302667) (lf 900825487650652224) (lf 108863060230186) (lf 1302667)) (node (lf 3154468903) (lf 119860189937736) (lf 3154468903) (lf 3154468903)) (node (lf 62128917192783) (lf 8855473099850629562452) (lf 62128917192783) (lf 62128917192783)) (node (lf 1121531563521802424) (lf 134701986218032) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 118209782145171) (lf 864776897476165660) (lf 118209782145171) (lf 118209782145171)) (node (lf 9076653869361651925158) (lf 918834384642457654) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 66526963769431) (lf 1130512367248523272) (lf 66526963769431) (lf 66526963769431)) (node (lf 3211559) (lf 630578719991365640) (lf 3211559) (lf 3211559))) (node (node (lf 990879889489084556) (lf 1117004865827602472) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 15235342531) (lf 112158642372666) (lf 15235342531) (lf 15235342531)) (node (lf 1585320401054597152) (lf 137998642053140) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3318163) (lf 7305631306099873546252) (lf 3318163) (lf 3318163)))) (node (node (node (lf 9740205138888510980100) (lf 12885426183) (lf 882806692772347936) (lf 9740205138888510980100)) (node (lf 127005875364007) (lf 8855473077860397006892) (lf 127005875364007) (lf 127005875364007)) (node (lf 58829979623499) (lf 954873079279550536) (lf 58829979623499) (lf 58829979623499)) (node (lf 811091) (lf 1103486373316771876) (lf 811091) (lf 811091))) (node (node (lf 3288473609) (lf 119856096428122) (lf 11811815472) (lf 3288473609)) (node (lf 8781505959783715651750) (lf 136353133035596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 6107619411) (lf 1035947768177016922) (lf 6107619411) (lf 6107619411)) (node (lf 3285391) (lf 2007224) (lf 3285391) (lf 3285391))) (node (node (lf 14564139157) (lf 85770363551772) (lf 14564139157) (lf 14564139157)) (node (lf 483357) (lf 9150449851752004452406) (lf 483357) (lf 483357)) (node (lf 16711885015) (lf 1103469879031496716) (lf 16711885015) (lf 16711885015)) (node (lf 3244337) (lf 7305649318299359805448) (lf 3244337) (lf 3244337))) (node (node (lf 1302683) (lf 119855223881768) (lf 1302683) (lf 1302683)) (node (lf 117111478853827) (lf 123153758814266) (lf 117111478853827) (lf 117111478853827)) (node (lf 195719848542276) (lf 138001058545686) (lf 195719848542276) (lf 195719848542276)) (node (lf 3539303) (lf 118756651761676) (lf 3539303) (lf 3539303)))))) (node (node (node (node (node (lf 286725) (lf 3506539) (lf 6125012668180596998164) (lf 286725)) (node (lf 53328528777233) (lf 126450951569448) (lf 53328528777233) (lf 53328528777233)) (node (lf 117111747322053) (lf 131948912394298) (lf 117111747322053) (lf 117111747322053)) (node (lf 134155788370084) (lf 1130514567211335702) (lf 134155788370084) (lf 134155788370084))) (node (node (lf 13490069641) (lf 14228185172) (lf 108862389141536) (lf 13490069641)) (node (lf 8486322024707295297670) (lf 1080958477025542188) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 99740291233317385855918090) (lf 9150548940839411433544) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 2007267) (lf 1103492970386636836) (lf 2007267) (lf 2007267))) (node (node (lf 9731940489) (lf 9329164394) (lf 104465953325118) (lf 9731940489)) (node (lf 62125695672361) (lf 125358553464916) (lf 62125695672361) (lf 62125695672361)) (node (lf 14295916739) (lf 1080983765792981082) (lf 14295916739) (lf 14295916739)) (node (lf 3547567) (lf 1130514569895690302) (lf 3547567) (lf 3547567))) (node (node (lf 828750302433935496) (lf 1035922479140667432) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1564735) (lf 8265060179407863906358) (lf 1564735) (lf 1564735)) (node (lf 14564368585) (lf 1130494775330652172) (lf 14564368585) (lf 14564368585)) (node (lf 3522871) (lf 747672310303211528) (lf 3522871) (lf 3522871)))) (node (node (node (lf 1335431) (lf 3539321) (lf 111060607123476) (lf 1335431)) (node (lf 15100813469) (lf 123156845821996) (lf 15100813469) (lf 15100813469)) (node (lf 47833655337027) (lf 7822338327135587500096) (lf 47833655337027) (lf 47833655337027)) (node (lf 135805189808295) (lf 134702523695130) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017446539126980612) (lf 868363) (lf 855785095276511268) (lf 81000834017446539126980612)) (node (lf 90068884532267569981440010) (lf 13422362682) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1495239061920104516) (lf 1080973870188331080) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 2007253) (lf 1130512369261789222) (lf 2007253) (lf 2007253))) (node (node (lf 14161207443) (lf 117658213859356) (lf 891817185193279550) (lf 14161207443)) (node (lf 1080961229026328720) (lf 126458467762266) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 136347898544234) (lf 117112149942421) (lf 117112149942421)) (node (lf 3260687) (lf 1130514570432561222) (lf 3260687) (lf 3260687))) (node (node (lf 85232590957989897410068490) (lf 868392) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105565935485086) (lf 8855446061760190873654) (lf 105565935485086) (lf 105565935485086)) (node (lf 15101305051) (lf 1130522263121756172) (lf 15101305051) (lf 15101305051)) (node (lf 3293511) (lf 7305766411889671651336) (lf 3293511) (lf 3293511)))) (node (node (node (lf 4630618117) (lf 864776894657298439) (lf 891795194960723990) (lf 4630618117)) (node (lf 11476983971) (lf 954857684640153644) (lf 11476983971) (lf 11476983971)) (node (lf 8486466154191170060422) (lf 8855401031261475225664) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 69826572574823) (lf 1130493677161185312) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 253963) (lf 1080963975456096310) (lf 108862791794726) (lf 253963)) (node (lf 97318390243469) (lf 119859653066816) (lf 97318390243469) (lf 97318390243469)) (node (lf 5302214727) (lf 8412679184486756958292) (lf 5302214727) (lf 5302214727)) (node (lf 16577781943) (lf 138000118448170) (lf 16577781943) (lf 16577781943))) (node (node (lf 10256632915856606773254) (lf 864776894657544220) (lf 8781560015069509140550) (lf 10256632915856606773254)) (node (lf 11437512784544503480342) (lf 15435907174) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 119311441649815) (lf 1103475376321282056) (lf 119311441649815) (lf 119311441649815)) (node (lf 3293467) (lf 138003205521488) (lf 3293467) (lf 3293467))) (node (node (lf 2214830101) (lf 1080969471201902632) (lf 2214830101) (lf 2214830101)) (node (lf 106115221553312) (lf 105561572507706) (lf 106115221553312) (lf 106115221553312)) (node (lf 14698602655) (lf 1130500273425743892) (lf 14698602655) (lf 14698602655)) (node (lf 3424597) (lf 6272559594774731063308) (lf 3424597) (lf 3424597)))) (node (node (node (lf 188423) (lf 94567328596012) (lf 891797393983979546) (lf 188423)) (node (lf 125355869642884) (lf 7896161321232462676012) (lf 125355869642884) (lf 125355869642884)) (node (lf 110514274869385) (lf 1116998268758081600) (lf 110514274869385) (lf 110514274869385)) (node (lf 202317723713616) (lf 137999447359520) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 1695879) (lf 109960491941960) (lf 855785096081817648) (lf 1695879)) (node (lf 7449600047) (lf 131954818023496) (lf 7449600047) (lf 7449600047)) (node (lf 53331750363153) (lf 1117009264277127252) (lf 53331750363153) (lf 53331750363153)) (node (lf 16779215068) (lf 134702926594110) (lf 16779215068) (lf 16779215068))) (node (node (lf 10805764233) (lf 8486421093999130017820) (lf 10805764233) (lf 10805764233)) (node (lf 12953526455) (lf 1080963973643714614) (lf 12953526455) (lf 12953526455)) (node (lf 66526963769417) (lf 1130522262853320712) (lf 66526963769417) (lf 66526963769417)) (node (lf 3408169) (lf 7305586267904576503816) (lf 3408169) (lf 3408169))) (node (node (lf 2214846487) (lf 1117009263874179112) (lf 2214846487) (lf 2214846487)) (node (lf 55530505150531) (lf 1117009263874179130) (lf 55530505150531) (lf 55530505150531)) (node (lf 1859683) (lf 1103466581167652886) (lf 1859683) (lf 1859683)) (node (lf 3514795) (lf 93467883945996) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 548875) (lf 3441009) (lf 84672327663636) (lf 548875)) (node (lf 10625756950164884652048) (lf 136347495776296) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 125907571875973) (lf 131949851967546) (lf 125907571875973) (lf 125907571875973)) (node (lf 61029808136231) (lf 1130522263792844822) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 221195) (lf 14362001419) (lf 10738073632) (lf 221195)) (node (lf 26940786647049) (lf 112162400469046) (lf 26940786647049) (lf 26940786647049)) (node (lf 120410282221763) (lf 981894678385999944) (lf 120410282221763) (lf 120410282221763)) (node (lf 2023651) (lf 1103500666968145956) (lf 2023651) (lf 2023651))) (node (node (lf 11879456905) (lf 7084324429206577840156) (lf 891820490707484740) (lf 11879456905)) (node (lf 91882494582086001678942224) (lf 136353669906516) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 14430134419) (lf 1035951068054077536) (lf 14430134419) (lf 14430134419)) (node (lf 3227913) (lf 16443228222) (lf 3227913) (lf 3227913))) (node (node (lf 972878685320429704) (lf 94566456066088) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 34638576148527) (lf 918834387998048310) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711950553) (lf 134702523580428) (lf 16711950553) (lf 16711950553)) (node (lf 3309887) (lf 828759097586614280) (lf 3309887) (lf 3309887)))) (node (node (node (lf 1597579) (lf 3359103) (lf 130851816718356) (lf 1597579)) (node (lf 12953329809) (lf 131952938975276) (lf 12953329809) (lf 12953329809)) (node (lf 98531217785703672605851654) (lf 8855355995265201438784) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1108012517094375590) (lf 1130511268944838682) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 112711552868493) (lf 16644104312) (lf 104464611000356) (lf 112711552868493)) (node (lf 95668988559498) (lf 14630469690) (lf 95668988559498) (lf 95668988559498)) (node (lf 121509793849541) (lf 9150539935839179931724) (lf 121509793849541) (lf 121509793849541)) (node (lf 8121147479) (lf 1103500667102363686) (lf 8121147479) (lf 8121147479))) (node (node (lf 46731190509587) (lf 126454307012636) (lf 12751339582) (lf 46731190509587)) (node (lf 3691405347) (lf 14630764634) (lf 3691405347) (lf 3691405347)) (node (lf 9003002018649834406084) (lf 1103463281693196296) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3195157) (lf 1130522267014070342) (lf 3195157) (lf 3195157))) (node (node (lf 711654513434574986) (lf 100059450884136) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 4362592305) (lf 1035927978309894198) (lf 4362592305) (lf 4362592305)) (node (lf 15101305045) (lf 1103464382010146836) (lf 15101305045) (lf 15101305045)) (node (lf 3244363) (lf 7969876220142187741192) (lf 3244363) (lf 3244363)))) (node (node (node (lf 9463472261) (lf 1116978478555529244) (lf 118757322850326) (lf 9463472261)) (node (lf 15235113123) (lf 94566456180780) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453701) (lf 981890278997311552) (lf 44535120453701) (lf 44535120453701)) (node (lf 61030076833871) (lf 1130496975696117792) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 119852807700491) (lf 130853024677926) (lf 647215)) (node (lf 95119165653132) (lf 12885770304) (lf 95119165653132) (lf 95119165653132)) (node (lf 1695947) (lf 1008922871877861460) (lf 1695947) (lf 1695947)) (node (lf 25233924214) (lf 16845717546) (lf 25233924214) (lf 25233924214))) (node (node (lf 84023517546408279781031942) (lf 981870486714007580) (lf 130855172161606) (lf 84023517546408279781031942)) (node (lf 105015777091735) (lf 16107044970) (lf 105015777091735) (lf 105015777091735)) (node (lf 135804116066455) (lf 134702523547656) (lf 135804116066455) (lf 135804116066455)) (node (lf 3277089) (lf 16443441240) (lf 3277089) (lf 3277089))) (node (node (lf 86322065875085) (lf 954873077803057192) (lf 86322065875085) (lf 86322065875085)) (node (lf 5033746499) (lf 109958276907066) (lf 5033746499) (lf 5033746499)) (node (lf 123159933730974) (lf 1103489670777962516) (lf 123159933730974) (lf 123159933730974)) (node (lf 3424599) (lf 82472767504396) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1237127) (lf 1116987274916986924) (lf 6125057710773940551712) (lf 1237127)) (node (lf 30239724199971) (lf 9150539918246993887276) (lf 30239724199971) (lf 30239724199971)) (node (lf 972888033719779464) (lf 1116998269160849472) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16175186096) (lf 1130534359092019232) (lf 16175186096) (lf 16175186096))) (node (node (lf 7600842271574581133446) (lf 963886874261880843) (lf 882802289357127728) (lf 7600842271574581133446)) (node (lf 16040468655) (lf 117661435084876) (lf 16040468655) (lf 16040468655)) (node (lf 101553901350691461298487312) (lf 8412724221582542372950) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 3162371) (lf 138001998348358) (lf 3162371) (lf 3162371))) (node (node (lf 14563860617) (lf 8412670146501176623132) (lf 14563860617) (lf 14563860617)) (node (lf 136352328261814) (lf 7527136373262611120182) (lf 136352328261814) (lf 136352328261814)) (node (lf 136903762043093) (lf 1130534357481406472) (lf 136903762043093) (lf 136903762043093)) (node (lf 3195179) (lf 6051252706886319079432) (lf 3195179) (lf 3195179))) (node (node (lf 4228112407) (lf 1117010363385823272) (lf 4228112407) (lf 4228112407)) (node (lf 55531042054213) (lf 119853881704506) (lf 55531042054213) (lf 55531042054213)) (node (lf 15504023779) (lf 1103472078725873686) (lf 15504023779) (lf 15504023779)) (node (lf 3457381) (lf 882806691430170636) (lf 3457381) (lf 3457381))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3391859) (lf 93468420816916) (lf 77978150488493595035746308)) (node (lf 10625756967207516209168) (lf 100067101294636) (lf 10625756967207516209168) (lf 10625756967207516209168)) (node (lf 125908377182341) (lf 7896107289032050409536) (lf 125908377182341) (lf 125908377182341)) (node (lf 13208400238163494748198) (lf 1103469879971020826) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1269899) (lf 15033491552) (lf 7305658340891777351716) (lf 1269899)) (node (lf 1333091880732491784) (lf 123157516910646) (lf 1333091880732491784) (lf 1333091880732491784)) (node (lf 981897982156300426) (lf 1008916276150272072) (lf 981897982156300426) (lf 981897982156300426)) (node (lf 2056403) (lf 1130534359360454692) (lf 2056403) (lf 2056403))) (node (node (lf 1812111379) (lf 8486276978811053899804) (lf 972886383511928902) (lf 1812111379)) (node (lf 132503030849709) (lf 125358687682646) (lf 132503030849709) (lf 132503030849709)) (node (lf 1744981) (lf 8855473108646722584676) (lf 1744981) (lf 1744981)) (node (lf 3178765) (lf 1130512371275055172) (lf 3178765) (lf 3178765))) (node (node (lf 32437539397651) (lf 13422362664) (lf 32437539397651) (lf 32437539397651)) (node (lf 69823216672799) (lf 963870384271835190) (lf 69823216672799) (lf 69823216672799)) (node (lf 190221619183690) (lf 1130511268005314572) (lf 190221619183690) (lf 190221619183690)) (node (lf 3195205) (lf 7969786148149640167432) (lf 3195205) (lf 3195205)))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 90170020102166) (lf 7158066364012550996100)) (node (lf 1335331) (lf 7527091331768779194412) (lf 1335331) (lf 1335331)) (node (lf 127007083520195) (lf 8265096213702441074752) (lf 127007083520195) (lf 127007083520195)) (node (lf 1630363545429098570) (lf 134700509823002) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 112711552966797) (lf 1032203) (lf 93469628776486) (lf 112711552966797)) (node (lf 26941055131661) (lf 868410) (lf 26941055131661) (lf 26941055131661)) (node (lf 112713499443340) (lf 9150593979034708475980) (lf 112713499443340) (lf 112713499443340)) (node (lf 8523800631) (lf 1130534359494672422) (lf 8523800631) (lf 8523800631))) (node (node (lf 14295408787) (lf 10470015004) (lf 7969885260326791331908) (lf 14295408787)) (node (lf 100067571941522) (lf 131956428636256) (lf 100067571941522) (lf 100067571941522)) (node (lf 9003002018649834291348) (lf 1103466580228128776) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 3211543) (lf 134703731048522) (lf 3211543) (lf 3211543))) (node (node (lf 981871590588432522) (lf 119852807700520) (lf 981871590588432522) (lf 981871590588432522)) (node (lf 106115691389105) (lf 1116992771602710582) (lf 106115691389105) (lf 106115691389105)) (node (lf 14832803997) (lf 1103469879568367636) (lf 14832803997) (lf 14832803997)) (node (lf 3490125) (lf 7969885227341442498568) (lf 3490125) (lf 3490125)))) (node (node (node (lf 10000375941) (lf 3892641799) (lf 7010483408616565243930) (lf 10000375941)) (node (lf 55528357437477) (lf 7527172396562072010796) (lf 55528357437477) (lf 55528357437477)) (node (lf 44535120453641) (lf 8412724209487914467392) (lf 44535120453641) (lf 44535120453641)) (node (lf 132507192058031) (lf 1103486373048336416) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1302673) (lf 9060565050) (lf 972878685991010346) (lf 1302673)) (node (lf 3288719399) (lf 112163608428616) (lf 3288719399) (lf 3288719399)) (node (lf 1958095) (lf 9150611997831264501844) (lf 1958095) (lf 1958095)) (node (lf 136905708437720) (lf 1103489672657010736) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 12282224791) (lf 85770363158556) (lf 14496235600) (lf 12282224791)) (node (lf 100617327796375) (lf 16107159664) (lf 100617327796375) (lf 100617327796375)) (node (lf 48934106603593) (lf 1103489669972656136) (lf 48934106603593) (lf 48934106603593)) (node (lf 3195173) (lf 16846274670) (lf 3195173) (lf 3195173))) (node (node (lf 121506572181645) (lf 1026932871938015272) (lf 121506572181645) (lf 121506572181645)) (node (lf 15235326147) (lf 112157300195386) (lf 15235326147) (lf 15235326147)) (node (lf 53332287299617) (lf 1103492969312894996) (lf 53332287299617) (lf 53332287299617)) (node (lf 3440987) (lf 7305604284502109274124) (lf 3440987) (lf 3440987)))) (node (node (node (lf 40134925950981) (lf 1105978) (lf 91270202834976) (lf 40134925950981)) (node (lf 88859811120685952419553286) (lf 9150593961442522431532) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 118760746287240) (lf 918844283602698312) (lf 118760746287240) (lf 118760746287240)) (node (lf 974947) (lf 1130500274499485732) (lf 974947) (lf 974947))) (node (node (lf 3288473613) (lf 1117009264881107028) (lf 108863462883376) (lf 3288473613)) (node (lf 12819226791) (lf 126457528238156) (lf 12819226791) (lf 12819226791)) (node (lf 5839167571) (lf 1080981565830152278) (lf 5839167571) (lf 5839167571)) (node (lf 3227907) (lf 16845832272) (lf 3227907) (lf 3227907))) (node (node (lf 14563942549) (lf 1035913683316555804) (lf 14563942549) (lf 14563942549)) (node (lf 34638576050203) (lf 8486367065097252634678) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101272279) (lf 1130485979237498892) (lf 15101272279) (lf 15101272279)) (node (lf 3326251) (lf 720650712538939400) (lf 3326251) (lf 3326251))) (node (node (lf 1319071) (lf 119853881704488) (lf 1319071) (lf 1319071)) (node (lf 97926090784102505085681668) (lf 1035951066443415610) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 15504007331) (lf 1130496975025029142) (lf 15504007331) (lf 15504007331)) (node (lf 3408231) (lf 108861046964236) (lf 3408231) (lf 3408231))))) (node (node (node (node (lf 1335429) (lf 3424633) (lf 104463537258516) (lf 1335429)) (node (lf 12953329823) (lf 112161729380396) (lf 12953329823) (lf 12953329823)) (node (lf 8412670170696942895236) (lf 900825485704495168) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 127008828350631) (lf 1103473178505953306) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 24740152582149) (lf 15436144742) (lf 93469494558756) (lf 24740152582149)) (node (lf 58827831894059) (lf 131953610063926) (lf 58827831894059) (lf 58827831894059)) (node (lf 44535388921925) (lf 1035937873914544200) (lf 44535388921925) (lf 44535388921925)) (node (lf 1728691) (lf 138001058676774) (lf 1728691) (lf 1728691))) (node (node (lf 12013707411) (lf 105563585773596) (lf 1507408) (lf 12013707411)) (node (lf 132503030833297) (lf 136353804124246) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531272257522515988) (lf 9150666050922397696102) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 3326221) (lf 1130522266879852612) (lf 3326221) (lf 3326221))) (node (node (lf 50031738707987) (lf 14630469672) (lf 50031738707987) (lf 50031738707987)) (node (lf 106115691372703) (lf 981884781439172662) (lf 106115691372703) (lf 106115691372703)) (node (lf 14832853147) (lf 1130514566540247052) (lf 14832853147) (lf 14832853147)) (node (lf 3162439) (lf 891813890416492552) (lf 3162439) (lf 3162439)))) (node (node (node (lf 2483101701) (lf 123154362793995) (lf 882806692101259286) (lf 2483101701)) (node (lf 11208532131) (lf 8855256905078282829868) (lf 11208532131) (lf 11208532131)) (node (lf 127008023044291) (lf 9150539929242110165056) (lf 127008023044291) (lf 127008023044291)) (node (lf 1957999) (lf 16442933274) (lf 1957999) (lf 1957999))) (node (node (lf 7527046286980976582794) (lf 954863185889493046) (lf 96768163708966) (lf 7527046286980976582794)) (node (lf 26941055082509) (lf 109964048269376) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 1035940072937799756) (lf 1695823) (lf 1695823)) (node (lf 16712130791) (lf 1130507971483648042) (lf 16712130791) (lf 16712130791))) (node (node (lf 14295408773) (lf 8264961085922410414108) (lf 972885277557784644) (lf 14295408773)) (node (lf 34638307581975) (lf 15301689444) (lf 34638307581975) (lf 34638307581975)) (node (lf 12618104419557713788950) (lf 1103472077786349576) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 3326231) (lf 16443326538) (lf 3326231) (lf 3326231))) (node (node (lf 2214830107) (lf 131948912001064) (lf 2214830107) (lf 2214830107)) (node (lf 869299194036617376) (lf 1008911876090232890) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 15101288607) (lf 1103473178103300116) (lf 15101288607) (lf 15101288607)) (node (lf 3260753) (lf 972852292208951304) (lf 3260753) (lf 3260753)))) (node (node (node (lf 13221666949) (lf 131950724382760) (lf 855785094605422618) (lf 13221666949)) (node (lf 125905692565637) (lf 900814491930394668) (lf 125905692565637) (lf 125905692565637)) (node (lf 48933166948361) (lf 1026926275271098432) (lf 48933166948361) (lf 48933166948361)) (node (lf 131957436039342) (lf 1130512368859136032) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 1433739) (lf 954868683447631936) (lf 7969903260431649685546) (lf 1433739)) (node (lf 4228243499) (lf 123158724870216) (lf 4228243499) (lf 4228243499)) (node (lf 53331750395977) (lf 1035944470984310868) (lf 53331750395977) (lf 53331750395977)) (node (lf 136905573990584) (lf 138000521101360) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 7896026205551422750854) (lf 9150449837458353291292) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9076653869361651925142) (lf 981884780365168694) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526426882121) (lf 1130514566271811592) (lf 66526426882121) (lf 66526426882121)) (node (lf 3227943) (lf 76974940848136) (lf 3227943) (lf 3227943))) (node (node (lf 990878240020267148) (lf 963886874261880872) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 14161633475) (lf 963886874261880890) (lf 14161633475) (lf 14161633475)) (node (lf 15101305049) (lf 1103500665894404116) (lf 15101305049) (lf 15101305049)) (node (lf 3375457) (lf 87970325725196) (lf 3375457) (lf 3375457)))) (node (node (node (lf 79791760605864921497911300) (lf 12885426187) (lf 12349341728) (lf 79791760605864921497911300)) (node (lf 819750800901554310) (lf 1035922480751755308) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 58829979639883) (lf 8855392028460266979400) (lf 58829979639883) (lf 58829979639883)) (node (lf 811059) (lf 1130507971080994852) (lf 811059) (lf 811059))) (node (node (lf 5435957257) (lf 1117015861950873696) (lf 118759067680816) (lf 5435957257)) (node (lf 1450033) (lf 13691240524) (lf 1450033) (lf 1450033)) (node (lf 5839151123) (lf 8855473103149164445786) (lf 5839151123) (lf 5839151123)) (node (lf 3318163) (lf 2056376) (lf 3318163) (lf 3318163))) (node (node (lf 12416458889) (lf 1080949680932519964) (lf 12416458889) (lf 12416458889)) (node (lf 532525) (lf 864791192469504054) (lf 532525) (lf 532525)) (node (lf 123709622493385) (lf 1130491476795719692) (lf 123709622493385) (lf 123709622493385)) (node (lf 3260721) (lf 7969732104954111623176) (lf 3260721) (lf 3260721))) (node (node (lf 12819095703) (lf 1026943867054456872) (lf 12819095703) (lf 12819095703)) (node (lf 125907571876035) (lf 125352782102586) (lf 125907571876035) (lf 125907571876035)) (node (lf 195719848542244) (lf 1130507970141470742) (lf 195719848542244) (lf 195719848542244)) (node (lf 3359083) (lf 130851279847436) (lf 3359083) (lf 3359083)))))))
set_option maxRecDepth 524288 in
private def p40403 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4b1c26286651a3633fc601829d061e1de437887210eb60344961819d1c414b1e3708ead1e564b0c26587630dfe1e9c2178431079e14e479c84cf0ba54b1611b82aea58708f413952c19db24afe30783cf08654af637092b0a57747c417992b980620aba95bc06904e2487c11b8eb9256b0bcc15752af86724abc1d152b3a4d23942958c54d0ba54abe1dc8ed2a4ef1b8426484cb243b3b6c8d28ed8a3fb025c90e4233a3fa4964133927704663af2940c113023248e47114233a4ee0bdc11983c724b508ce9408f5723fa49dc92c82f703ea0e9c1d5835904663642956ca0d053a26fa954c07b000a051a94ec105098a4a7294dd29b01a108ce1198dfc90a326244c788510ca2486a119c071255207ac119529fa53e4aae2628d628467019c07b82b7075a0b8404892ab046603bc25f80d10e421bc43bc9285062108ce37080db0466173a955c09b10da18d477952a99c52089492152819da649de17b834d241147f617b807124ee08fc940820323f94a9e95180d0a52f4a5c06852a590321ce2631cc6d18ca193463149cb938a272c32189c6a5471ce4950c8190e494a5e37e8726a3fb0bdc8fe9277012a01c494b80eea53f0b6c93e8d63253b0344332929b8e520c443c0c6ff0f014a66004842ea52f134c11f80710d2a1a3494ac62905014a4631a8e06a513023c0488e22a4fb041407e8d62a4ef0bdc04a927700e23d5c10183a707560eb41a6835923fa0f1c077926924fa4a2475e8dfd1da638a417081eb25214a4e3268a2aa523023c25f80672436041477b528f9c4a07ac6fc528d9c4607ac6fb52899da64a2473d528b812a074c907528985663af293fc8290e6949f617b83ab069a49fc027927ca50f034490bd2170e154a163328ef6a5070bdc0389281869a09fa93fc2f7012a49dc16583a707560d348fe83c7044a02e293ece7b1da60a3c6a851fd81ae04248fe527b853a270432689baa4f326244c7864d130d49de12382aea4eb0edc939c34d074549c619c83ad24c1484e9098e6e8dfb1bf439d8146a4df0b5c03480d124361c941d686f907461d7c19c8270a46348c43ad526d83d6051a935c2f706c149a60e69242a4cf17542e752658292498e29c85d2a4c30c348d08270a4bf20a43ad525d90561d0a92dc203074d496616682d101320bcc92a525785a2495612082aea4a720a43cf525190561c8a927c1f505da49361dd83a6a4971bc43a4820ea4930e9c07783ad097e491e106924581a2485c3a452438dc2490604b81b2a42348440de80951b59482e34c868d00de01c41b0920aa47f035c191523d83ea0ee41d3523b80b20254371810704c202e4018817903b648e60fd91f0a46f1cec4048760a46b051c03d92338e6a48c6414870a8e5f20ac397522f90622052133c09904cd48b637f8762a45705fc6b752299066489e4168800a44b1d8c06886ff0e514876370921c84cf0bcc155426384c6007c1335223869e0ee41d15221812e4872064c0cb0192487e11e8270a43b048c0db521b861a48660688779242f20a439052158dc2041418687790de21c8406884c109864832909c1031e9948460dc81bb037a37946d6920f80ae02e2906cf35234a3d0a905c0e301ca0eaa904c2030755481e06b80d90755481603882f7240708fc13f520180e20bdc11f8280902320dc33487038e0620428ffc0d9021e47f61e383a6a3f71aac38486eaa3f301cc1e883a4a3ef00848fac03504c147ce37186970d0a102c29751f18dc247be04b81b6a2db1aac8b643a589a611121d1c3a501d20e8a8f6c2fb0cc203ac1d351eb8d920d9c0ad833306bd47a62b384e523651e1e35384070b6a14ba383c7070f0d092e124824b0d4102b62dc80aca3cf1a8c2c286d68e0b1c1441247098e1220ba8f2c15b06c1478e0968188a3c31aac37647098e12206c36851df89ca17628eec6b9085614f28edc6ab0da1476612280368fc7176c27b87e30f8e147a8ebc6b70dd947564188782a3a717643e2882d0fc1474611191cf827a076a8e6c4fd0b31472e35385030ae216dc09e8530a39313e428f51c78b561b9a8e2c6c10afa47023e3c8210f8d470e0888322a3831a8c36b51bf8a7a1f0c3e6c8310f9946f61e291bb86420c6407740ad845202b40ee51b98d2a1a1c8bd51b785e20aa28dac6e90cce20bc418880aa3671b348d8c5d9235f207c41087e2a35b1a9430251ab8aae46a627b851ca34f0074019841aa34b026c26683d90935468e18791a18eb620a43bc519f89a608042a685caa33b11547dc40018012001400084c308aa14ec216814923371e948ccc8090e75465e07080e7006d091612182450d41465603984cd0885464e04d9191899e126a8c7c66d0cea4636177918b89ae03ba8c4c5b109711b7635f86dc89df130427751878b6212f236fc6a30dbd46160748234a30701b40878088a3031e7c8bfc8290f71173637185e48b93173407585c8a2fb1a5c344917b8b721b9a8bcc2f5055518ee23e863aa2ef1b3c2ff9175903a1fae41687eaa2e716c437351718d3e1a440fc81fb06bd45be23e859ca2db1b3c375916b903645a6418882e99e31a6c348862f0c520be413f4cc9999233442ac8cf0999315742b18cc8a2cf159c36951658d621b428b1c5070a1200da8b0c4fd0b2d457e8af855d0abe306a8afcc170ace310a8aec26d052132de27084e5196d) (ReplayFast.packedGroup 6 0x4caa99ac1fb07554cae15682ab006203a48f85315846e0ab2985c11d036d47f60fc91fca607025c3709302a60b025c370803b007a364c6e69303823a073c0da528b82124a2a417c831105e4782980ce230c6a38d2135c26b1dfd47fe06b810d23fd4bfe26b8660a557135c946c6750cbd4a0608c9316a4f30b5416b8e98a4df0a3c738498f823a48e2135c2ff04d6263c923523d847e0982907c0d701ba483a6dccdb9247a35cc0dd8d7aa47b07140de8db49b7336e470c81c11afd48ee1be8a4ea3470db453ec36b074509ae135898f85f6080c37a485185f60b5c034823d24de12fc330865f0c1a198c8d192c28deb0eac1b383a684d71bd40bf82ff04d61bd442881e30dc247f45168f5704d2099c34a868d10a618d451986430c9a26248d286330ce229f24c4ce6303ce381a428c17f02da488a37ac6f513120a346b546f584d6078c7ab82d704d201a413386e10d2a1a3437a88530c6a263c91191f100620074130932910a1488e9808de903ca37b24c7cf5704ce09ac37a88530c6a078c13486e10d2a1a341a791fd075603b491181e51a7a174c2a6828d131d488e13486e10d2a1a3469c8e35051a46944c7c63324f1214e0f18e4f03ca079c71191fd1bed1bd613580c701863d5c1339223247a037c07686f5251a352414693028deb0b5c13480690dc21a5434686350dea0a34428d279131e18343198643234a4b9237ac1e30dc234d46af81eb093634e401991f084d73d5c16b806904ce4c2c519826b10a20a3437a817f02ea34d46a48d31012208f408a81470e76202493e86528deb21441468f5704d2099c429923b1a924aac37a523b90a20a24429826b14663d5c98582d700d2099c0bc923b1cea37c46de8091047a045437ec6fd0ca548ee13392810122023491d8d88a503214c1358f5726160b5c034826725fe37dc94081470e76202439380d10992132c93d52ff80a61b8c0bc885304d628cc7ab930b05ae01a4370823d247609840f0802d006206d432988090e76384c0a38119022a36d2329c0690e4e1d84068865304f1214e0808e6c90a328cc7ab82d704d201a437086950d1a49e44c488530c66190c32891a524324cac982810102fe4bfa135ca331eae0b5c13486e10d2a1a3419c83a3075a0ee413592791312214c4288633260a04048d292ff8c6a398a135c33907460ee41d68267051209ac97f8ecf05ae01a404893150c86192415180d124a21dba98ac09105ae01a494d83110ca21de415188290ed94bfe07b9307020235fc91d8e46a5fb4c5497f8d888df3132c26484c526123ce237ac0691eae0b6c04880d10e4a1be43af87230dea1dbc11e86e10d2a1a3415186351abe4bf48d2860f0c6629fc13c864306724a6c1d683a2a4f71b8476291a51d851bc603482db01a21c9437c875f0e421bc43bc823d2586487c937860d067249ec1d18a11075a191c189533381320bcc15582af056208dc9375331847a183c13c532f828e37da996c0fd01ee34b2995c0fd260a18d46af532985120a346a05315857e0adc73a530b83fe0d3c91183a307560eb407682f3261605b4983530ba3fa4a249858e4f02da058c6a48dc5262a4aec993c74d264b2064387530b82da058c98586f10e161d2498a8d3d257636e298ac6e124cf499c10a530b80d20b6c390875b01a2132426592fd051a4b0c327865314214bf63708d5f234a357295dc069051a4bf2923cf5705b608cc98d931525764c2c0ff91fd069e488c71083a31c960eb40f2816d02c635146e080650376491a985c23325764c547ab86e11bea4c2c0f181e703d6392c710923d012e47c493480ed05e600cc92c8d870ce23ab474c849b056e1994754863515014aee045808f0122388474c81fb25754c5608093151c954c2e1198df52616019c7ab931b05b6034439087250de21be43a48739264a392c1dc83a30672051a992d30b00ce1b840a38149067214e41d183ad042a4c8e2ea85c8a64318d4754531f8372083298ecea9234a3a9a98dc4c51d594c6611385cea62f019c06892a3029d4c5607e931382fe3512985c11302324c2a988c6e124c54c3e08280d0a61b183c799530ba4723882984c6e1234a3caa983c10101fa34f2982c267020203f4727817f1a914c0e13381fb23e204746e29243037201a416d83b924d20e8c6c483390086028c38b87190de21bd43ad877b04ee0c3c320864715054c060f381eb1c314bfe1598d8297632ecc5d8864717554bf601e807aa5f71a6434681f5247a0d841d552f99d52183c79352f790561c6290cd219061d4bd619c921ea5e71b847108e350c1e469471952f1a57a3caa977d2bd1b3548be2ff8681245e1fa2682c6470c823412976c05901714bae415876ea5434a843af52e9845a0f1a95ec4d325794b9e3218d00a5cb3aa46af92c301fa468a971c1e5037a034405292e18e4220a438b52df812a013c05c52dd8c8625e296dcc050c86300296cc6e302ce05840ed52d78dc6013c02881dea5ab00ec37f807f04e61c2c00a86f10f3e10ba94cc4c909963c9a380c7a901a21c0439546ff8eb61d8c37886ff0e161e9c94c52d38e4a0342968d27d05b61b849448e231d863b1c6a484cb0cca33fc601819d259f034439087250de21be438587a325334a6403f52cd90321e8a965c2c505554b263b187dd0f4d4b1e034806b1d4d346e04882db0dc2)) (q (ReplayFast.packedGroup 6 0x3c249fbc44d01d6038c22b845d1e0a3c0c1e88442a7eb07f419c83a3067e38ac08c81e300ca1b842ea85c90a72052439a88290e164fbc9fa8f0d0a863c1422b8f08a7eb175c78453ef8dc608140fe81dd03720ce41d1833f1c56051407d806500fa020c01f828d27de4f329f8c6e10e8a1d0c40c882b0e721d2c9f5814897d30eb49bb8339074603ec10281fd03c601943718e211d42023c08c8389071a3a7c9f881b903b6068409e817d0e8a1d0c5f48eb1103220ac39c874b0292155410753f183fa388410286e312ae06ec1048dc117fa05f42f25377875a3ad4749c1fd1c82078c9eb8e9301f60194047939f0e6a1cec41488090e161c9c3b093771b1a4fc401d828b00f54f5e07d828d05ae48d29bbc06503c64e7c39d88090ec21cd4414870b01f603ac074937727ae48d403d82e5000e00fc9f6827527e7183433053d785164f5a9f6ced1274e3a5a9bbc06503c64e7c39d88090ee61d84393808f01f603ac06b80e9047a0b7406882790c1a0c8c33082b105460a84327837704063c4a749c0fb03c603a40329377011e4e7c39a873b1052202438587270ec24fb4146828b27e24dd474953f183c603ac0748e77047a0b74068827924ee18343308ee4a7df03a49dd93751cea080c9e48e7ea7db03ec0f180eb01d2019491a807b05ae0b741728007007e39dc13a93bb0c1a1984768537781f607f40f180e926ee48d416b82dd1c4a4eec711537783fa03a4146828b26ed4fae10793238a724c8a9bbd3771c494fa616f82d51da94f9e3128660a7cb00ec01e8d87260637029f1c2e71da14f861d98312a7bf4eac73a920381d2038c90153dd8c4a3cca962c60d05014aa607480dd243e09c49628e4ea46b019495487dd0ec609c4008800724694aa603287130e7a4aa2950d2a104ed4f6e3708ba307162d7a9ecce63234a397a9ebce93274e3b3a9eac8090f194f4e72793a71c8d4f4607d8e6ca79f0eb41588322a79b3b5419f8df8a7970bb499a53c9823207ac0488377067e06849cf93c7a54a1d1292acb791781494600b80d124a21bca73bce771d72026492a53c585de19829dfd3bf1c854e9e12093a6a787126c74453c18f4610b29dfc3771da11d1e0f6808f0e8d1e6640c8798a77b090416647a98f221ea29ddc09505860aaa3a3c39903421e3c3ee8746a5c34b8406853b980b20b149dbc24104c14ed641593b38e4603429d8c0d109e245fc39053af85de19b29d6ceb906ee3b529d5c09926dd4ea608583229b2306e40de92ed1b214e9e04c82c105594e9611f9282a6831a543469340a7470ddc0d04dbd80ca03cc9d14d73807600f46de8d7325da371a9d1c0a300fa4e86992871aa73f04640a3539d86ee0a829c5c11127154e6e038935aa72f07ec9c8c2ed074d4e2e0f891f1004a00c48fe80970d321a34927938b06c94e3627c851c94a7024415041b38f0639040d98a53272e4e3403a9390a72b0de455b47698ed24d4a9c9d36b10454d969b280d0a71b47f404b86990d1a07c48f89269004a4d341af836526de0b3408883bd27170bac19480ef05024e1632a866c94a706cc720809714a607c48f8926900624e2a529d38d1c8247f40d98b53012e1e0c4d380750d321a349c293830d56294c1b2826926de0b3c165930305fe06242a986d10ed3208c40987690521294e0fd86f505e60bb416541b3a71a39043c189a700ea4e549c9938306ce06cc1a681fb0dea39c4176828d1ced06ce9958e7523fa1a6434683651cfe294c0d982b51ced06ce04b86e30dc20bac19180d7021606cc9ccd1f1023a07829c9ce4123fa4e349ca932b012e269c3c186e10d321a340f881b324d239ec112822327320d9473f8a5325fa4e4c73b5399a49e0d3473b828d1ce14e567208783272a09849cbd1fd0d321a34018823f24720d929cac0970dc61b8400e805d00b206d40db81f103c14e4e1758322a71b39043c18075271a4e469c18367270f4e1c55b538da71a4e3e1bd8ab6a71b390404b825303e249a48f88031145a4e2e16882cf27130ba4157538786f22b3a9c2c7831c8201d49c1836b06ce319c1bc8c08a70747f434c868d030e263c1af538180ca03ec0f3820d028e4dfe952874ca6fb1b8c370937b8bca17229bcc7c10f221c7a9bbce1d26eb042c1638322a5db025408582c725d94dce9278e24a6e308940ed536f848e0bc4157536d85d609fa9b5c8130ed1485e068921700f94da600e804f03c206d29b3d24504254d9640487268f072a7455b878307222d4a9b1c17302f20f0a9b0c6d109fa20749afc7d50b314d7611885e48e0b1c143e5535b85d6480a9acc2270bc94d5e0fe91f08f071e0c55b5355a6a620be417881a8f071e0c54e53538d561b3a923c0970dc206dc0d986e30062007408e8261058e07828d1d2471d351f5641687d48f072d4c3c18b510d0a1a3478891a30db11e0e35b832d134e1a54346916d0d9e18fc40d88310f060d14134826d0c562d1a9a8c5db235e1b4240fc821103d4d3e71591fd1bfd4d369279258a69737f49a4d1fd1c511f1641687c4a68f126c783533f855e3afa5bcc3ad16f24cfc60553458cca301a529ca4d15060e2c529534396f22f025d9c3b71c512de65bc8389072231a25bccbb307162de29a0c62b0c5e135432f533f871a2d9299ec22d07894cee35a86eca6734c2478353379e0e1324789532b812e) (q (ReplayFast.packedGroup 6 0x1f0440c87910f461cac21780d107920f3c16f849b1d89480e1018f109cbb49d46fe4c65a64a1ef2627c635054e0a9400883830341005616f8377002600540d38481054d1e2e77180eb01d24a343c549cb80ca4b3a3c5c78b27ee313c1c793ab04664fe43c581fd2512078c0328c65136603440fb87251c32393c1e2881906ee2f1c5e087a30c6a272a634c03f051e01ea632c1f71cdd313e3c583af27ed272e4d980eb01ba0194370864d03ee398c8d2849b1cbe0f241e9842f08a639724d9c1f727b10a8e1c793ab1d7e07f494480eb01ba0194370803f0476005c15183c90c6a4d1a3c5c38f01d603a433a865f04661e2c1d98f108f1719d41c780eb01d2197c1198205078a31944d993ab27f207f463489cb1c863b449ff82cb047e0e3c9d581fd277e390c0f180e901c6019413f8f0106720d441cc8e1527ae1e2a4e5c1fd071e4eac94481e301d603a407180dd00ca1b844e5921b051e313c13f93df268600d411f86352785313e0fe838f27564a240f180651396034439388090f1a1c8441487490dc20ce41cd83990c863904627819b041931a60fe838f27564a240f180651c563c4c4e580d12406486a4e5c6450c9231a24d9c0eb01d2197c18483071366272c78949b3860e0c244d98307061203ac074865f03fa0e3c9d589cb277d3196102838f01d603a433a865f04660f149d581fd0dc24ce49568c6d18a22f0c632829d1c463afc0cf819b072208049c08df6a55b4eac1d98305255a3afa99cc38f275603ac07486750cbe08cc9fc8205078a07f40f1806526724a2494d8c6d1786319432893bf1e254ce61d98f1327fa131426484cb26714ff61d981fd1c560e3c9d5928903c6019490c80d124070a3c3928e7f27fa20649018dff0e720ce49cf5299a5323cd42638f42a80708046ff54018e4203429ffc3b306ee290a9fece7f1dd20d4490153f9a7d20b6475f52a9a512388c11e89b0a44b115c2784e939d260b941738ea09d273adc1718f129b83183c75649b1a44a09ca3b0c63506ea2fba1c7c38f0402384a329ce150dc21a5434682a718021dbc319882b234a1c8c70384c901a10e3e0f180e900ca1a643468145071e37044d893f9070e0b8c19f83650ca63a4c9fe80f303ee1d849548d7f0ebe4eec40c8e4f0f161efa9fec1e3067e0b8c3299234a7b31b8426484cb27b11d86749838703ee0f143b053d385620aaa749c1fd1d25194e0fe8e4105160a3419f82e303c603ac0748065011e07dc72893d127a608f41bb8b6b07321e2c3c6881910121d7c329827927e639ba9fdc6351d7d4fe61c793f693630e3c4d893f783ee080c72c4817905a205c34049b1875a37041c781fd0ec23a4a4d7c9b1071626ba3b0c08f067e0b8c0f180d701d201940fb939f0e7620243b0877325520a341458e5127a60c8c9f7c23d06ee4f6e15882a0a7af206439c939e9d2707dc70c4dc1871e07dc7254bbd8dc24f6c1c4838d17e92dce3708b7318aa0e445de438f84060e3a5f4c28d1dc52e86158920e8efb0194145803f00f50e3e5f480fb03fa078c032838f0efa4f5c5d08e2b1daa04649cf93810e6a06e40de882927ea364c385807d25da00fc73f4ba183c60e3c3be8be901f6081407480dd00ca0b8c91a828b17420aac6e08119273e4e0439c81b9037a2064749878b078a0e641bb8d8925da39d26e0c1fd1c812e863be81e3071e03ec171923505164f5c0a286990d1a0d945f481fd01d603a43708695174206cc7128e1d274e388c749831d0cbe390c9808635234a4bcc3198baf0c862eb25d0c1e301f60b8c91a828b040a03ac07480650dc2023c08c939f27021cec39c880910323a4c393878b078a0c7406883990cbe0ddc0cd93ed173e19145d0477d871e07f45f480fb03c603a40328e211d4204649cf93ef27021ce46c381b9037620646e0878b241e1df474c82df0f7f0ddc1cc438f83fa2fa43df8e211d4206fc1c7477d856201949dd82c51d3639c416c828f007e0c3403d93250ef90e3e9f78d8703fa38845f480fb03c603a406e8065041a4ddc3a7838f06ee202474c877f055e0aac9dd824105623a6c738828f06194fbe0fe8e21011e2fa407d81e301d2037403281bd041a4ddc3a7837710123a6438e82ab056200ec05153778232023c9f881a08f7f08140fe80fb03c603ac07480e300ca1b8c370833f1c564cfc047811926ee06e40ed81dd27de083402b83c50e9a1d3c9dd881910123afc37b870f0e721c9c3df82dd0292034429c85c90baa4fdc03e8017089a10a41e484431e094fde06b80e901ba00fc0208e7f1e060b1c05e8327093a12c43318f0909de3c1a9bbc1fd067e38ac047933f01f605140f180d701ba01949fa8f0927ee00e401d803f0082364c73f8f03017202ec97682b109624f34783828d05ae130490d4be981f605140fe81e301ae037403283ad26ee0ce41d18be9067e38ac04793ef27ea4cfc78493f7007200ec01f80411b2639fc78180bb25da12c49e68f07051a0b5c2609287a50e020a9fbc1fd1c560464047820501f6078c07580e301ba019437186e100fa1c2c41486ef0e6a005c0a483c90a72126c2e48f070bca0f341e78f031e0a1194221533f81d2037411b823d267d4fd6784845708c24fdc78285431e194fbe0fe833907460cfc715811901f6078c03281b927ea083c3a688190e1e1ce49f781490a72) (ReplayFast.packedGroup 6 0x9041718e8901a20a2c01f8725264a01fa05fc1f7017d0e3e9d58ec6832f4f9c79540bfa7a20e3c0fe80eb01d21b840cb80bf1c6646949f393fc817f07dc05f470f86ee069a05fc0bf032e07f41c793ab2512078c07580e900ca1b8410182011e06365c3c5870f234a35cc72e874310561c8c0689347266e0ddc5fa8bef252219447374e5d8346069408c83771bfd35ce07480eb071e065c1018f0303fa4eac94481e300ca480c6b980d08f17365c10180bf032e1b8472e878b2746469499b837717ea2fbc32892c4a7473cd494c89b3898a4c223c5ce5d1b2e03a4075838f032e080c7818201017e1e2c0fe93ab2512078c06b80650dc203443908723105220ac38587430ede1eb44d98dd5234a4ddc08c81a706ee3c1c9fa8489001201f29bbcdff1c0e00542444dd59e0a0ddc6ea520fa4ea3af2789d3ab1d7926ce7378f1324220ddc15881a700220a820cfc72b01a102fe0fb8197071e078c07580e90dc2080c10080bf1e06067c907870f234a4f9c99b8377268e4a444d953479c2a1324703529180ca4dda387c2010406065c0fe838f27564a240f180651cbe3814387811927e1483e9d58ec327ce480a781cf0305be0b8478293e71e253c0e9d58ebf1d864f9c9eb419f817e0804101819703fa0e3c9d5928903c603ac07480650dc20344391882b0e861dbc38791a527ce35cc0cf81a10022046415392911c29067e05f8d730e4a206439c872110521d2410181e30dc2067c1bb8f031cb135ce39288190e721c84414874904060e3c9d58d731d7d1c3e7028ec31e0a04649d140bf840202fc6cb870f136726cc737470f871e4eac0cb9203019e06640cd81b90f1607f494481e301d6038c03281bb037a4b1426284c92612381c6ec8d9f1e4e4bb49078e89056200fc11d82a10ee2206437b870f0e72005c03e940d0792113429c8442a58b0a8c94ac4c11e99483640c86f6a40749ec2648ed0817f080c1c793ab1b2e02fc73ad3d7258902fe6cb819b0372065c3c581fd071e4eac94481e301ae037403286e101a21c8c41587430ede1eb472e8dd5234a06fc73793f71cc6005431a8485054a127405082b1017e35fa6eac1b91cbe06ec0de8dd51b364bb490793db1d0939761c78dd1a7563b3a6cbc197071e03ac0748ba1a7ba1982151c6e12419065e0fe838f27564a240f1806524064d1c0cb8e431c46365c17080d0832f2e84901838f27561b840cb82a317de080c75f8f131ba218d478342a3832e39d45d081e300ca0a8c10193f726ee37fa151c1f703320a8a0cbc19717424d1c90181fd071e4eac94481e300ca4a549e78e7517421e2c0fe838f27564a240f1872310561d0c0d181191cba37fa94ac19717424d1c90181fd071e4eac94481e300ca067c94a93cf81a2080c962cebf05c23c4a94acba103c61b843908725105220643a4873904064fdc781d40327d6503273acba1028a07fca014dd183fa0e3c9d59289268e078c0328ba124063c4c75f82e101a203ac07480e301ba1b8424d92c507a63c0a0cbc19703ee0a8e10181b917424d1c901878b03fa0e3c9d5928903c6019475f8f131cb20b840dd81bd01a237346c9872325da483c4158e7f05621bcc3b782a297434d1c90181fd071e4eac94481e300ca4f5c0688d9703ee2e826cbd34724060e3c0fe80eb01d2038c06e86e127fa126c96283d31c5d2e860fe838f27564a249a381e300ca480c9eb80d10e4a206439c872110521d245d08d73174207f41c793ab25124d1c0f1806524064f5c068872310561dbc3a183770342004c008811905420ac4a04845908ae3d1c7058165022e37726b9d3df1c9d2e860fe838f27564a249a381e300ca480c9eb80d10e4620ac3b787430f16035c07480e301ba06e45d08d731b72365c1bb93cf034e004408b82a11ba20ac402d80b89b2f393c0dd8dc49ae72e840dc81fd071e4eac944934703c6019490193d701a21c8c415876f0e86035c06e8d7306ee4a540d3940b002600446cb82a1056202e4a0484571b4535ce0dc81fd071e4eac944934703c6019490193d701a21c84414870b0f163b1c7278457037a36249768e75007e01f25d0c1b903fa0e3c9d59289268e078c032920327ae0344391882b0ede1e2c17f819b252a502ca088007007e35cc73a8d8317420a82a08c1fd071e4eac944934703c6019490193d701a21c84414870b037e399ca07c45700f94f6e11d93daa81b01940a4540b837a393c723823b05760a826cbc38f2756480c9eb93470f1607f494481e301ae03a4071805f00ae36249e78d96a52b0e3c21280e901c61a54346823f252950260fe838f27564a249a381e300ca480c9eb80d10e4e20243c6872510321e8c3c580d701d2038c217860d280f0a141918339075a0e629e7c06501a21c9c404878d0e4a20643d1872310561dbc22983cb085e18341408285046e0ce415093cf0731501600f8280a7fb0e3c9d581fd27c706cc9808e42891318d424453df83fa0e3c9d58e2303c601941008df7273e4ddc1c4820ca7af0b7c9f152c58e4a20643d183c9006a019422992c5085d4f0e19c827ea68f480c956c4cb09863d32901d20309863d2a901c0eb01d2197c33186610c1a0e3c0fe93ab2512078c06e80650dc2480c7678f4b05be115c06892ad0e4a13b440c849d0f46125c21783cf1e814ce629c92cf82320522956c6e10f7a)))) (q (q (ReplayFast.packedGroup 6 0x14e4a1e842c8c2348943aa82df011e07b403280d10e4a20643af872310561dbc1bb8f471d523b6c11e828d054e4b0c2f686370c22200441688330dd227027a3c75505be023c0f6806501a21c9440c87a30e4620ac3b787430e4220a43dc877906ee0a641c380bf0dc20054a2492ad2646174c2e782fd0a7210b421984590c1a19643318ead1dbe3d1c14685e327c2399a912c75505be023c0f6806501a21c8441487b9017e1b84a2682eb280a3d0c26b865f0b9e198c79c85d524495016038875505be023c0f6806501a21c9440c87a30e4620ac3b787430e4220a43dc8377017e1b8400a932308ae4f74752842d0c1a127423e84a10a72501446c82a50ba60ac406d84d7017a36b2a26c4250d2a1a34a268f4309ae513e1778d72a89b1d5416f808f03da0194068872510321e8c391882b0ede1d0c39088290f720ddc00a944926460bbc7a65449817e019437084571d4a10b423e8539054e174c11e84d71d6d4c8e05f80650dc24ab42e98539086618343308f4ca55b135c7a64ea580ca1b8422b842d264613aa3aac1ed011e1d5423c8ea52882397495689b393660a8aa20c47924f63b062618ec69d4b1b8405f84cf0ba614e404d849b07a60f2401a91a5070e0194760936f1cba0abc74982e901a21c84392882910321c2c3d193f51d4a51247534ea580ca10b421984530c1e3a92760c6e1017e133c2e785d50136126c1e983c9092e127423c927b1d825134229879f10521ee42758ec68eab51043aa84c509923ce23aad44105ce07b404780bf00ca1b8406887210e4a1c9c414881910121ee43d187390f1a1d549d58ec5279e3b0c95e84d3267237da9e7d3ab00ca1b841e7944d279e3b1c75c866508ae13c4991842ca89b02fc03286e10ba614e421684571d8d4f3e17583cf275601c417380650dc2036c763845727ba10b430685390b92175414284f10672198c3238329075a0e6a3aad44105ce07b4a1f847b279e07b4173808f00ca034439288190e721d54a0dc0bf00ca1b8475392bd09a637d499cd3390ba51d5604c82e700ca034439288190e721c844148779070e02fc370875501ca03b42e9853928924af4a25828d28360ab415883af0619506e39288190ebe1c84414870b00ca00d411b824104e609c4306833f074a37c4226941aa89701949e6814d1bf1512604c872110521de43858ed9051a512415882ad04821df4742544985ce0c3c3328f2a8eab026405f86e30dc20aac15782b1004e08dc12082d10eaa134c2e985cf01de150c08485e48eab1c8441487551db23a14146803f04b14f3e173808f03da0194068872510321d7c39088290e1610946348ea925f23b6c1468273000e01ea634c08f00ca034439288190f4602fc37083cf1b063a6c63480ed0ba614e421684571d5931a604c872110521c2c03282af048231a47384d83879e026403280d10e4a20643d180bf0dc2183c9ee84330a72174c07682af1dbe08dc9e7447b8132023c03280d1017e0ba49d393bb05560abc1588027046e360ca23847b1e4d511e37186e109a6174c2e780ef0a86508608885e488f71c8c41586f30e4220a438b808f00ca3a146cd803f08f5360e047806501a21c8c41586f30e4220a438b8d83007e51147548d87079e5082a22c0650c1e0a2c4d84d838e4620ac379872110521c5c04780651d12360c1e7803b28435084051543f85ce023c0f6806501a21c9440c87a3017e1b847628e9928863b0c95e84d3287e37daa21c60f27ba3b1aa20cd971e864a54768809926de3adc1c38e9303da023c05f80650dc2034439087251052206438587a3286e3b9414692cb1e6a4af42698e15287f174c08c833f0a724c5a965c3cf259650f622b8f4ca597026405f80650dc210b403f8539007600fc2e98dad1d2e03b496554378e4220a43858ed101324dbc75b877d27d9365e6e880bf09ae07b4a15942d1b2e50dc95e942f1d323ae46fb943b851a50e619f9234a86f50cc793943589823caaa19c4c709863ce2a16c2d905c63a6a6cbc0bf2856135c0f6808f00ca034439288190f461d7c6cb94311d8650b417a93f2a8631b8426b85d30a7207b404792bd285e3a64a148df6a85f0bd4946542d80ca3a9c7618ed901320bd4157828d046e09ca6cbc6e1017e135c2e9853900ca1e2c1e78433085a183422b8d970cc150ae37084d70ba614e42e781ed011e1b8c34a868d05de19843178073257a150c2f2811101de02647628e991d8e37dc17184c12853046419f9316a84f19943388c0f0c9a301aa12c6332847183c60053bb85d24eea23dc97d014611eca10c199002d507e784941da4ea3bdaa0dc03f00fd506606d8328a82f03ec07e80ff1e123b7ca0ad24f1ccd468e8d18e9ea8273c141d39411876e3bbaa05c0bf27fb3a849fe83a6a8130ce41d553ff87a6042c25e53fd876e3a7a9fac0651d6e3cd47728f25051a0104229807e92ff19b4194497d8076029a4bcc97f12fa19044bc53f1877a3bca9f5c28d0de1468614683132342487a9eec4c100ca0f3c9ee53df80ca4f7622b842ea7b703f40798d8c8edb01fc38588290eda0ad415053d18f7213b29e7c28d13614e8e8dd83b724154b1615b93fea523001403e5203856609aa72ec09905ea0abc01a86e109a2126a6cbc2f51d8d1e2e0328ec51e7202649b782f501fe1e2a6b9c62f0cc11e2e15784571d52) (q (ReplayFast.packedGroup 6 0x370626584250dc202fc2e9853900ca37041e483cf28264be49f08430a8271b84a05c09b09354ff61728eac9b83132c37080bf0ba614e40328dc10865282e308842508f6235c7ab84cb0dc202fc2e785d50ba614e4047806508ae4ff42488a0b0c1e502c75082e1249e03440f28e4a9417019423d86e1017e174c29c85cf0baa184421288d71eae115c9fe849109961a3434a8633011e282c96d540b884a1b8497c860f0136126c74c803527114b6e26592db230310c48c084f08923132c21286e10e421c9441488190f721e8c275842d086212741e4849125f14ff622b8611084a11ec46b8f5709961a3434a86330dc202fc2e785d50ba614e40478065079e10b43cf87a3105220643dc872509e213ac23e8a071417067406882d305ca502a503c6631816191c601447b8c221a5434684d309ae3d5c23d8f0528aa281c76c8671046619947538633051a28265048a0d0c9a2852503c0bf01da1844269941308f7184426b8f5709a61a54346847b1e124ff476f867104663ab4319860f051a281c504864314154ff605f80ed0c2211ec78483a7076e3bda23dc61109ae3d5c267847b27fa19c4a2e82331e0e3b5431a866506ea301aa2ec4d727fa19c47ab847b05c2115c26784d3097e023c0c980650d2a1a343198d1b0c6a313c068819d2813300c6058647180d346e05f80651db63aa497c828d1a35313e39288190f461c8441487b908ae019437083cf27ba10b430785391d3617243328c4ea7fb184426793fd28123c1c93a8ef2a813502426b8f5708f6134c31a8c0b28ba3004323866d180d517634a868d0c5150261ba847aa7fb184423d84cf01da02fca0493fd1e0e0e9c1db8ef2a7fb135c34684d30d2a18cc3088f5701da02fc31a8c010c1e4ff2a04c61109ae3d5c23d82e1099e12fc076808f017e01940ce80d10e4a20643d1875f281608f430793dd04f25024783447b89ae184423d945d275608cc75f545d89ae11ec33884571eae133c26984bf01da03840c986950d1a18cc90782ab056231a40ce8c032887183ca138e9a98074b6c6014c69a5a2023c0328c691db63aa4146866524314b4616d82e51d35483e03280751d723a64146860f25a111ee308847b2756483c75f447b8c22135c7ab84cf09a612fc07680e1011e02fc03286950d1a18cca2e945f17ae11ec9dd8ebf1d32493c172944310a61c0223dc6111b2611ec92781e51afd2f5e371809d094212e45eb545f9d8a4be478382ab25b60e9c18e8c0297af2f5c5ee864d17a9517630884bf01da023c05f819d03365174a2d847b27763afc1d383b71d7911ee26b8f57099e12fc6c4847b1b0d517626b8f57099e12fc7628ea908f70b9423d545b80760f3c25080a50e361c6440c882b0f461eec7525459867e515e31a8b64a8ab134c795545380e20bac07747559e723d3431a8754a89f368c9dd8ec6a84b3b449dd8dac91af1a54346944e8c231844400c0ff1e951db63a1876f10011d5621286950d1a50947564611817e1b843aa82df06ee184423c84cf0b9e235ca29876d246a4c244d9c4c51e8e0a8a3b6c09b0dc2133c24d83d3234a3c5c05f8029011e3a9c4d993391db24c24146823d0082019422e876c936711e44d9545391ae1b8405f8611099e173c3aa84cb09863d3478d82f9246a4a3278dc09b0dc2133c24d83d3079200a405f93391e353c7e22c84531e3d3c6e04780651d5a3b7c78d823d051a0104229807f0e1620a43778017022e04646ee8e0b02c63bda46bc6e1017e184426785cf0baa174c29c809b09360f4c1e48497093a46943aa82df03da023c03280d10e421c9441488190f721e8c46b8f17261250ce22e84eaa46b026c370849b07a600a424b82eb01de042c8c348d780ca3a9421684531e3518463aa837703da023c05f80650dc2184425f85d30a7250cc46b8f2700e64af4703811902921cec4048773246a4f9c7a184c51e714f9e17c93e6a46b381c25f82df070e02fc34c868d1d520d9411e833f054e22ec5b592350ca20a347a193391db5235e3aa8611286612fc1bb84c9098211fc46b8f4d05f2065a46bc8d911ae1b8405f84bf0b9e0e1c34c868d28a64ce494c94491d6e4af419f836516c9514e1c380bf0d321a3479592bd06ca2de45e08231078950f61d98bc0a6731a5434682ef0cc2511c31746118eaa0b7c0f6808f017e019437080d10e461c9441588190e861dbc39c8611287a200479392bd09a64ce4703543d8c221d5416f808f03da0194068872510321ce405f86e1280a174c29c94511742506ca1e94291e4e4af47034ba185f22e82a28c6e1017e50142e9853900ca4b3ca24543d8dc202fca0285cf0baa174c29c875505be023c0f6806501a21c9440c87390e4620ac3b7872110521ee41bb941b047a0a9c23e9429289250f45f486590cc613bca26d2f11c152fa6032860d17d226c2a1ec2ef2879512679a92bd1c2950a60f6808f285150f603280d10e4220a43dc8f4b0dc202fca0285cf0baa174c27784eb0cc6118432f8f530a863cd2a02c4d309ae3cd29f0c4571e7148961c182a0989f175427846118c221d5416f808f03da0194068872310561dbc3a18f4110030ddc16f81ed011e313a308d2250c2220047a1932389ae3d1e17c928c90031d5416f808f03da0194068872510321e8c391882b0ede1d0c05f86e1002a501407682f90ba6) (ReplayFast.packedGroup 6 0x506c4838c4d03da023c03280bf08f635cc74980d10e4a20643d18f4d1b821b842e9853928525132626c47b0dc21a5434680e101da134c26b84cf255a51547568f390c66183c67e8bed1a0218d41c58643287e313467f89cb863a0aaa483c9cb1e5e12fc26184c50982241c1514f2f93963a8423d808f017e01943708f2f0ba6173c48385390baa3a4c7ab941f0dc21a54346842508ae1bc430786330f3e340467e88292557190c3dc84f09e5f11ec04784d309ae133c7828f571e0e183c1e793dd282e1e84744c82b0f59272e23d80bf139612fc26184c5098235cc15149cb83da11ec04780bf00ca1b8c37089cb0ba6173c29c8d731d2603443918725105620643a1876f0f5a1e8c39c86f11d125144a0d8073234a4af42a1942926ee1794a1f81111e2f026417480ee9d131b8405f85d30a7211ec6b9808f03da0194068872510321e8c378872310561eb43b787430e4220a43dc870b0b9e17547538f35285238142a28f2f08c213ac24e8e891e4e3a9604d84969d1311ec04792ab094212246cd93bb1d851bc603284570de135ce37088d705de01cc8d2944728560ddc46849cb83da11ec047806509a6135c2678e9301a21c843918725105220ac40c87b90f5a1e8c4e58ea71d523adc1e78d731d49272e04781ed00ca0344391882b0f5a1dbc39088290e2e133c26980ed01c211ec4e58457280a3c9c78b8487090618d400493ee9397023c0f6806501a21c8c41587ad0ede1d0c39088290e16135c26984cf08f6272c7938f172556120a4e5c08f03da0194068872310561d0c39088290e1611eca30808f03da0194068872510321e8ca1b943f0c1e4e9c4e593dd05163a22a30c37725234a440d3545f80ca034439088290e1601fc00389b0a84f02641559421863e03baa0bc48909063afc25093bb1b255046391882b0ede1d0c0f6808f054650dc00a872310561eb43a181ed097e036c070847b011e0a8ca1b848306ee127424f84a1034a3c946d681b900b602ea9f7cec327760aac6cd82b1014d3c5e17180db01c2023c24e849f09423c5c6cd93bb00b63b0c9f780bca55707b404780650012005403f8ec305164e9c7424d73891212843c5ce992776361a378c425085a10c41e483cf28264be47a146119b264eec75f449183da11ec0478013079e069c1bb878a88f71844a0b86f108f6508417b92ab046511ee6b984910dc202fc23d85cf0ba61844a2e86e3255e3caa378cd7309225044a2f9427011e02fc3708ead1dbe3caca26828d234a07ac79c84c90de24ccc7635427a8be1b8405f847b284d517ea08863f092218443708f0528be469499b54119ae61b8405f847b0b9e174c3088f5728224a1ca10c6111ae63c22a08c6e311ae5174957c5430bc935ce248847b0c2235cc9478f57098a4abc1198ed505b65082957c61108f61b8405f85d30b9e12446b9928f1eae13149d58539011e1b8c17592af0756493c19c8359179e4a062f285431d8638141709280a55f184423d84911ae64a3c7ab84c51e065082947c0bf05f24f9c32f8f05074e504433a4d7389221b8405f847b0b9e17542e985390dc635cc7ab84c528be510c33892d128c24af42a185e525f60bcc9478665255e07ac0ce8df5051a26fa957c665098a023c03280d10e421c9441488190f721ce4278941b08c20a343788ecaa51f023c0c9928f1bf204649579316a8c319c434a868d1d4e3b64319828d0cca2822a2fce932841510e37094278b9e174c37186990d1a0bb492783a7075617941db854506c1508624886e1017e11ec2e985390c22023c032941f9e0a4af46ff811903d6505606892a3029135ce23d8611120e35cc169928c9ae7184423d890709221b849438f051ae646942608f06a50f0bec9464d7389221b8405f847b0ba6184404780651d423c1476a828d257a150c6ff8f0d03d6118494349078dc202fc2e785d30dc6235c2a185e5249e3c42248c47b0c22241c2488d731e8e08cc78453fd81a21c84392882910321c2c3d1807d001210b26b9c491120e11ec04780651ae63d5c2658dc125a21e8c40c872501a2067434684250d2a18cc75686710c1e300a395c4250e5535ce248842508f6184439582fb1e111cae34a868d1ae5124648386e1017e11ec2e785d50ba614e4308808f00ca130c22b849127564b6c7ab82331d7e3b54170866509e21ef43e088190f221e8c395843101a20674a1352db85f24ff2248c4570986241c37080bf08f6173c2ea85d30a721844047806514163d5c96892db033a03446278490a5b71a3421286950c66510c96d4a0b88ae130c03293fd05a60bec17a8ebf1d423b5411e828d141610b41e483cf28263c1a505c79f0f4e20a43ee87b90ec613c413986630c1a1962483c6111416241ca0f4bcf832607949118e5906b20eaa483ca0b05d602fc370847b0b9e48d49d585d50ba614e4308808f00ca130c22b93fd1eae241c7838ec5249e0eac1708e6306720d640f292811c0d241e032847b0dc202fc2e985390b9e175450582eb08ae4ff47ab84c3011e1b8c1e7842d0f3e1e8c41488190f721c9427884eb094211f448380d1033a23645e794530ae65082483d3ab05c2192c6c489070216514a9fec4c30cbe198433191818c1a4602505c42508f61844047806511ae3d5c2658a0b27fa37043d188190e4a03440f2945d282a3962a2ed24f1e11))) (q (ReplayFast.packedGroup 6 0x3440f68f5709223b52378c0bf0dc21c9440c87a324c61bc2248c665189d122647e8195250e065447e8f47017e1b8424481ed0ba6173c29c85d51415122622b8195011e019424493e901a21c84391882910561c2c3a18491179e0ddc750828d01052f3e23d808f00ca4a42248c08f00ca06549f480d10e4620ac3a1872110521c2c14c847b275a4a42244c19509121244a1682d71d41124624488fd08ae023c03280d1179e397417a93f309212f3e047806501a21c9440c875f0e4620ac3a1872110521de4385847b1d323afc146945f00fe183400280070cb2069c138866307120c4a244c1951daa3ae472e82f5091123f60ca847b0dc223f49d584d7046619c46458bcf03da3d5c75f84cf0cca346e78386351a052f3e23d819511fa4eac26b82330ce2322c73a8457011e019406887210e461c94414882b10321c2c3a1876f0f462f3c1ba8c8f88f6023c03286e1034e2fc4002801100fe0c1c1504c8b8dc24eb47728bef17ea31a63218bf0979f19c43708eb91da219946838d030c9a4f742678ec491fb115c212819508f6064c37086950d1a135c3388633189a2f3c0f68f57189e199476a8e9b11fa183c2678cfd0c6a346a627c6e11a0e340c3268cfe91fb03b40328e9b1cee23f4307828b0dfd2f3e0ca84d7189a03b404780bf00ca03445e7872510321d7c62783ab1eae0ce499891a2989f065426b8c4d179e0a64047806501a2109434686950c6619c422b847b191631a47508eb7099e0ddc62792f91805322e212868d0d2a18cc3708e9b275a3b943078bec98d3023c146945f0c1e3d5a626d2d11ead2f3e0ca80ed01c2064c22b84d7189a0aac157824105a20ac401a808f00ca034439087251052206438587b90f462f3c6458c691d6e3d0c14692ca9917115c21286e10932127425884ed0cca4fd2626c4250d1a1a543198671241e3b425e7ce9b1cee3b9411c9444974303b407082af055608dc1589260920f49e416e8e9a91fb02fc07683ab0672038474d8e7705164ada3d7c377136d12260ca808f00ca50b406884910c1a19d432d4195817e241c1758195097e12243d781971eae13243b047af891212fc26387618dc23ce491a85ce891312fc37084c3098a130415185cf27ce48d47934195920e0bac05f8195091207b4a2e8bce89130654483941d032a241c9d5847b00ca023c7848c4d1d8d065648382eb00e211ec04780bf0dc21d8424481ed03d62f3c92781111bfe03bc2e9854d012a026c4688f051b263c1c0ca945a89131d8448382eb2756023c05f86e30dc212241c3924f07560ce41ac87af251e3d5c2e985cf0a724a023d7c489120e02fc17583ab06b21d8423d808f00ca1b843468697084a115c3d78f131eae0b842e985cf01a215442ea87210ae620a464592ab191d12263b0890705d601c423d808f017e019437084891e06034439288190e722e846e08f571e0a4694a2388fd1e0d370617593ab00e211ec05f86e10ba6173ca2892350e1e0ddc5f788d10c6a511c793470f8a720194761854d259e37da244c761120e4eac23d808f017e01943708457241639d4068872310561eb43878ebf1eae12242e792351e0d1c3e39288190f461c8c4158743120e11ec04780bf00ca1b842e985cf0a7248d42168dc100261c3a905c9071e27115c05f80650dc2174c2e785390baa4b6a3b0c90705d64eac05f8761070e493c1d59275179e0ce41ac8f1324163d5c04780651d7a0b84068872510321ce49cf8dfca41713547774f2fa6fe0852789c761120e02fc17583ab06b20ce41d383ad070e493c5e7847b011e0194370845709ae3d5c26787af05c2034439087230e4a20a441588190e921eb43d187391e2614e42e485d5091208547314489879e1222789c42d00260f3c0a78e068f5f241c93a8f128ec31ebc3b081ed09a63c123b0c7af120e4eac26b847b0dc23cbc75f8f051eae46943b08f069e5f241c9d584d71cea023c03280d10f5e11ec37094111ae60ddc5f78bf50c8619b45f84d7389a63b0a3d7c4d7120e11ec04780bf00ca115c79781ed03d63d5c6ff84cf1e0e0f3ca0b87af10321e8c6b94f2f920e4eac26b8e7508f6023c03280d10e4620ac3d68f2f1eae133c78383cf282d3cbe48393ab09ae39d4047806501a21c9c404878d0e4a20643d1872310561dbc3a180db05d601c423d8f2f06ee069c009801127be0a8430682b1280d3cbe2678dc18e4e20243c6872510321e8c39088290f724eaca1b93cf1d8935ce77482eb00e20d449b68285006218340af8539086131361bb82df01a21c8c41587430ede06940d380112449124639288190f461c8c415874327ba4f7c2488f06920f02fc4838d731899364695e88d69ae712fca214c4d989a241c05f9442989b313448380e105da02fc1d383b72416511c7774d01817e0bb41d383b7249e3952626c907017e0bb41d383b7249e31340f28e54989b135c4838f5705da02fc1d383b71d3e02fc48382ed07560ce41d383b7075a493c047806505ca183c0688ba30e420a2c4148e551cf61d246c8820c97474a840684b9f85ba487a483c907173e3c2247ec6e101324fec47e4b9f920e11ec05f86e10d321a3462684bf1ae6340479591a5257a0d949a38f4d26360cfc5d18651173d34062658f4c989b07b4483847b011e02fc0328c4d1ae63a4c068872510321e8c39c8f4d1b82) (q (ReplayFast.packedGroup 6 0x124606080bf0dc238ac75f809709211c0606080bf0dc238cc2488ec28a8f030405f86e11c6a3b14248d2b9036d0e3e03280930e024f72060c0c101fa03fc76f838f018203ec680447b9d423d5c37086950d1a18cc782860f19f90e3e05f847b018203f407980ff071e1b8434a868d1dbe3c247a6944f06ee2fbc5fa86350c9a3ce45f691a5099e1d84319438f818203fc07980fd01e211ec05f86e11dbe3c246d1944f05de0ddc04a88cd2315030606088fc832b01948d040c1832a03041c784910a8e12fc066847b011e1b8476f8f471d5a0a3442889b7053a27da2a3c5471dbd124647e8491071e12fc060819508f602fc37086990d1a3c247a383771d5a27f4a2692f1067e0d945af49fd832a0e3c25f8f470182131c78d8f3893eb2ef45b94491892223f61c780c10dc23d3426584c91e56469479c470fa4ee3b92248c38f032a122475f8ec124f611e46cb4489897e50ba1c7c19508f612241c7870f1eae08cc62688fd0922019403a86e10d2a1a344db89fd13ee193414e86350c8627d49728a0ba34a18ca47ec38f091203042a3475b80ca0a345d045479d8e0bcc2a3470f8182065438793231d591c3e244870f05aa02fc1c782fb07560ce41d383ad00ca0a3490f875b10521de418986630f5b135c32f470f871e0bec24480c10a8f02fc1d58339074e0eb40328ec701324dbc13382af1d5a0ac411b828d05ae49821c7c0c11e12151c1c780c1032a11ec1bb86e117ea2fbc3388c691e99151e2a393ab01823b1a1c7c0c10e1e023c0328489032a151c9d593f901a21c8c415876f0e860e3c78480c1032a11ec04786e106ee23440d381a50022045c0dc82a105620adc1598ddd1b463a347a3805d01b602e22a3c0c10e1e122404780650a8e3a4c06887210e4620a4415870b0e861eb447e8f0908f60304370837717de4c245058bf1a6423ada505c0c10e1e023c23d8377034e0014032828d00f523f60608f090f5a0304387808f00ca151c74980d10e4a206439c941b01821c3c04780650a8e3a4c244819508f60a343708ec70ce23d3447e860d1a0a313a47ec09901a21c844148779174626c419c8237177a0ab4158830c8f5b03042a3819508f61eb23d7c2ad056248623d6c68d0d2a109431986e11d5a19c47a6860f11fa33fa387c1ed1e11151e3878489018211ec3708ead0a8e3c22387c48901823ab47638f0905c6026417a82af055607b411b82b123010a8e38580828183065423d80bf0dc21a6434680c1097e130c26284c1054626cc94384870f5a469495e8f071d521c3c6cb47ad898a130c26082a308f61b847538f051e4e0a3472e87af28811c3e1b28e0706ee0cfc5af4547851a1eba243c6e1243903060ca847b0dc2121c33880c104663d5c244866513f2124614691a28913065477140c1832a121c338848908f6023c05f80650dc2322c78180c1275639d468d81ed01a21c9440c8739092219945f883770e1e174a248c48701824eac73a808f00ca11ec24481950ce2322c68d81ed01a21c8c41587ad0ede1d0c39088290e16064c3708c8e81833c0c6458195090e19c4244847b017e1b8473b80c103da07ac50540c1890e3a4c64581950ce2122423d808f00ca03047ab8ea11a361994248828d0132183490c89b105624c52060c4871d26023c03280d10e4a206439c872110521de464581950ce2122423d86e1018219946838bf107160c4c146941a8183482c04c84871d26023c03280d10e4220a4385847b091206543388c8b1cee01cc78182a31d6e0a34060807f089a118422e8f531e4a0f4422185390a8e50a470a40c1811e0194068872310561eb43a1847b0072002400280070076120c0d191811b5a12740dc82b10181482e2438e93011e0194068872510321ce4391882b0f5a1dbc3a186e108f612240ca8671191639dc8d28f03017e174ca0d9451287e153429c942926ed3c0e6458195090e19c4244847b24164eac7818d1b8dc23d5c7828ebf0cca469468d4f03a75606542438671091211ec269920e991f0a8c76893bf002a3c0c647520f8dc23cd4761866506ee2fc2905cc8b032a121c338848908f6134c73b5181811e0194068872510321d7c23d828d243609c419c8bbc9e072fc427084829cef1a543468f350c661242645c195090e19c4244847b011e019476a8ed91dca322c0f682e701324dbc0688e9b0e4a206439c84d3017e1b842e9854d0a72512a243c487032a2f3e26b9286890f06549918489017e1b8426b848703da07ac7828a0ba56237fa243c4891416135c0ca847b011e01943708bcf1e0a3a848d2942f051a0b5c7838ebf01a208f43918be91056198432c87430f5a037c06c866324320ac415b82b31b2639fc02c80bd017212740dc8487053a06925e7c1950cea2f3a6e0c8170fed2f3e04780650912282c16c80d10e4620ac3d6876f0e861c84414870b09ae065423d86e10cb22f3c1bb8c8f034e2fc4009801109c22fa4241931c979f135c32f82f51d9d282e0ca808f1daa3b640f684d5285e4f9c75c8e9b285a08f45f486f18cea1962244c19508f61b8434a868d084a122433886f104663d5c3198491189e3a6c30788fda5ce33f2378c195091219c447e845708f602fc03286e10de24eac6458f570ba6173c33284910a7217548c046f1832a122433888fd084a11ec04780650d2a1a3474986330de2) (ReplayFast.packedGroup 6 0x20a440c87170e161ce45fa87010e564f940518d8700f60b14937472b81260194068872510321d7c39088290ef21c5c15880c103660a34187921b0c822ef44d8827708fa001c11c833f014e37c41628d768e0301946fc8bed1d351bf63ca8f568923030405f8e4318d2389471a8e331c42024c264849103de4af46f44491851a03f404c80c10366019406887210e4a20a440c870b0ebe12446f4833f174609c432082370f5d124614680fd0182124408d92bb1b6912460398099018201943be807b1c3a00e40208241006e0f4471742a3818e0cec06081b305464eac63491fd1a020d045f88c690dc2025c05f81b7023a4f5c212929900ca12447628dd9012200f4068872110521c2c9f0807c89231b8404b80bf036e044c8fe93d7018206cc03280930726034439288190e7249949eb80650126034439088290e921c2c06081b30dc2025c05f81b7023a490c0dc87010922516c31a8ba10de30ecc106439397de38521a0cedb1d7218d477242a3884a031c19d8e93054647f41a08d050dfa1c021a0c33b018e3a4c15186e1012e02fc0db811300621a348fe8d01084a1a5c5b680ed055e27f2151c4250d1a1a5431992990182390c6348e251c6a388430782a30ce238e4601866507263482151c0930182389407e8d82818f0cec26b8f470546135c19d80bf0dc21cac04b91fd248606dc0dc811d251a0bd41a080c703de07a46828df91b6237dc6f685d30a8600f49348e0f1aee513415b84611b790d0619d84d705461cac04b91fd017e340437081b7023a4a3417a8113285a01942e985390de23a646fa8ea90122052439a873b10522024385872706820342378c4d706761bc426b86e1017e174c29c833b05461cac04b91fd1a0206dc08e928d05ea044ca1680650c1a35ec1468c8f2586024411e876317d21f74389873d0682381c6cbc33f029d0d0619d84c1068135ee19d8ee29a3750ec7024c8fa87237da395d42d018202fc3708e251c66388407e828d0ba615346f481ef28710a8e26b833b1e8e135c21282a323fa341419d8d01285a1cac17a8c8f1db6341e754943b1c0d341605f86e10d1a1a5c0f781e91bda174c2e785e30aa1340605f80fb01fa4acc9ed4c8f879e131c049942d0dc2025c05f81b7022647f403280d10e421c8c39288291056206438586f30e721d7c6458c8f1bea4c440a44c8f8dc2025c05f81b7023a044c8fe8065047a005c01e8dc71b620a3419f921e99171b8404b80bf036e047475c8dc525763a625b6c5d3191e173a151c4d70676030471a8f47079e131c19d80c11c4a03f405f86e10d321a34710828d0ba6173c1518e3d0a8a15cc2f18de906ca38e41e28e19067e115c1d98b6c85471b8405f85d30a72019422c842d0f3e20a415148fda7d24fe475c4491900201946e28ec7007a503a1a0c8011d5a377495d8ede867703040d980bf0dc223f419d8e2b1eae025c0db8033068218d41c7d1911e0d0d0619d849105d23afa19dc8fd017e1b8c370838f06764eac17589b718d2026c24b849b27fe514a19dc38f018202fc370833b0682026c8d2849b1c6600cc0db4341867623f4749838f018206cc05f8341136e0ba47ab8c8b0c6a3d02645d1fd1d8a37dc0f787958dc2025c05f81b7022647f406081b300ca024c26486351d3237dc19f81470e76202439380d101f603cc72792691b110d0606080bf1c6631a4039809905d2511a19dc8fd1d260e3c06080bf00ca1b842e98539191611e404d84970936127401a803307920f4c8f88e2f1c863884979804108a6132c219879f0f421e9c414882b0fba1e54379876307f20fdc9c480c1036617ac03292891c4608f49619331002e0a2c1a0833b09f648ba645c38f0dc202fc2e985390b9e109447e8e930d1a1a5c64591fd191f15dc2a84c8b884a4a6406080651c86388471a8c690c1e0f3c9d384331c3a1e9c11c828b0fba1d8c13949b78dc61b844db4c6981824f8a627cdf72702393a1c7c38f0e0303b407080c1036602fc37092ad099e38e479c81b70c6a00c41578ec6871f0e3c07680e701c203040d980bf280a511c26787010c6a3c9a4fec4bf018206cc03289fd0122034439288190e722fd431a8ea917da381a5fac0651c2a2fb475b49fd897e03b407080650a8e3a646fb8093067e0344951932e871f03b407380e111fa03040d980bf0dc227f48fe81b70062047415793d70dfa0a0430684cf17e2115c07f84bf01da0384032838f0a8e3764048803d242d1bf607680e10dc202fc0db8031055e044c8fe80c103661a643468365099e1bf45f8c1ef1c2a381c5f7c6351bed1bf69eb80ff097e03040d980650dfa2dcc04880d10e4a206439c8bf100ca183c70a8bed867e051a37ec4250d1a1a5431980ff097e03b40708065071e3d0c75485471c0e08f404886fc974339bc9348dac8dfb0cfc37e8bae96e73b443078e9893fb03040d98e4313fa4eac5b949fd8182390c173845701fe12fc0d98e210c1e27f45b9c4cf260127f60608065274e4eec70e8d7b05164b524fbc2e31d3123f617780c1017e1b8c37084d711fa38e44dbc097248606dc012811d119b233407748fd89ae030405f86e30dc223f44db93e71c66025c92181b728a6047446649b7818226dc04b8e40936f135c46b8073017e4ce247ec80109ae109478988d6919b042c08881e090a310b43b0d2530e15))))) (q (q (q (ReplayFast.packedGroup 6 0x26da0cac0c901820e3c00640c9818200340ca8233017e032404b82f700e2490c1d383ab069a0f1c114918a832b032400680c1017e0bdc1d583592756493c4db849709ae3d5a064c00d018202fc17b83ab06b24eac14d922318d2493c99140c1817e1b84064809b0922032404d833b0536030c065800d018202fc3708e211c4a065471182f3074e0eac15783ad067200d43ad849a832b0cec0608e251c420a3437080c9234a38cc23c829b019a030c0658065032a3d5c97992c30dfe115c71c41958536030c065800d017e0bec26883a70756197c1d683390cc60652064c00d017e1b840648097036e00c495a86e10192025c05f81b7003a00c48fe833b001a03040d982a31eae0d0424b926924b209ac13092fc8a8f20243994497853603040d988530c6a2622151c00d06762f3a064c33b0536030c065800d018202fc0328e211c4a0a34064809904ce0bcc15782b1074e0eac11b927081930a340608e350536030c065800d017e31a471182fb074e0eac1d68339032a032433187630cbe196c3ee84d50c1a1e9c71c93dd1c650a7e26b88d68537003414d8801053e0a8c1c7c48704650a8e006829b10020a7c05f82f707560d6419c83a7075a4eac04d86e1249e0a8c92181b70dfa26dc0dc811309a2313c1708f56854702fc00688010c8a0a7e14d809b017e1b8419d829f036e00cc24d80ed097e13446268496853f0a6c19d86e1234a003406080650d2a1a347108e331c4a0a3416b82a31eae18cc265860f25522164999429b900200341c780bf05ee0eac1a683a72756151c14d9243053e193e11283c6853f0a6c05f800d075601d492793828537003405f83a7018206cc6348e2305aa0a7c14d8e2509ae197c9d1831d10cd151e006838f017e0bdc1d5834d074e01c403286e10c9e025c92181b702261bf41e3822901de12fc38080d10122024c2a34701801a02fc17b83ab0672019439288190e72051c00680bf05ee0eac1a680c126951bf63708097017e06dc0898031248606e400682f707560d6419c83a7075a4eac0388065249e26dc62780db097e024492480d10dfa37b2327c00d071e02fc322c2f707560d340608e28871f003434c868d071e19148fe8d01272e4f2c1db83608c8b03f407d800d01824dcc70c438f801a02fc37086990d1a0e3c16983a707560eb419c8645012e47f492181b725f60d840dc803102260edc1578907189d191600680bf05a60e9c0608e2105ae2ecc712438f801a02fc370838f012e06dc01892b50e020cec06081b300ca01d43ca8f570682132c264931b0c9e1914328927b051a270414e92e48f2b1c0425f800d06764a1a380c38f001a125c17987010122024c7624701818206cc19d800d071e125c17982fb06823d5c03280d10e4220a43858c8b0c6a4fac75444978dc2025c05f81b7022600c492181b923fa003403283a707564bec15783ad0672313c04880d10e421c9441488190e921ce410681471bd90e3e19d80c11c4a38d4710838f098238e21c7c28d018238d4049800d017e019406893330e4a31a4711881905f61d7c97a83aa8677003406080bf0d321a3417683a707560edc9a48360801b030405f86e1001a38ac04b81b700660e3c060800d067606cc24b8ea127563afc31a93231ead1bf6032872510321ce49e18146892f024c060800d269e38ac3708097017e06dc08e8dcd248606e419d8d01260a3b5495d870d10561c6424b81e71cb23c249348d930942029224bc33b001a3b54060934f1c561b8404b80bf036e04746e68d0125761c2c41487350e420b5c049811300ca031e0688149097e498a006c33b018202fc03286e1018e026c8d2800d275623f424386fd0186033426785d32826125c682853907920f4c24e91fd0a8a38947198e431e3e10b471c879f22fe1c0237ec6e1234a026c06080bf0dfa124471946fd8dc2026c05f84910df91c0622b866509d91bf606080bf00ca1b8471292891c8603f426580d10e4a20643d184cf28260f241e98e2f08a6498c216448789a23d1a006c6e1018e469419d80c1017e019400680c3019a133c2e994131a0a14e41e483d323fa15147178e251c66388478f8041051a214403f400d867650b437080c7234a11e4060800d090e38cc75380fd23fa346a006c33b018e1b8404d80bf001a12460db803323210036a1682a308f203040328e431c4a388497984cb01fa0a34267941307a638bc229945f0dfe003413942a3818202fc2689413006647c472040c7818206cc0638491275631a48fe8bf1018e12449d58c690dc2025c05f81b7023a044c0198031067634048fe93d7054601943808f271c0e3764762803d01221bf406884bf13663ce237ec07100ca1c84392882910321c2c39c807d0292051c226853906721bf2380c0c709224eac63486e1012e02fc0db811d022600cc018833b1a0247f49eb82a300ca024c380872b01a11c0606081b327560e4c03880650e421c9441488190e161ce47ab86351d863714997803d067201f40a4844d0a721bf613f80ed0885124615180c7067602fc3708e93092247f492186fd03de07a47028ded09a64c6237ec33b018e0a8c74984911a0247f437e8d07090d1bf60638e9306760a8c24891fd0d321a341b286fd0e021cae26492948e034cac15880930dc2025c05f81b70226490c0dc8d0123fa019406887210e4a) (ReplayFast.packedGroup 6 0x4cfc1e782a31bfe046423d86351d7e18449d38e7f008a005c379882b0e46034407a93f688f71a3475080eb11ae3d5c782860f001a355434a86330dc611ec600819b12ee3ba40fb838f82f2076a151c145280508a6346809f01d6235c34a863301d2037434c82291d523d0c97c8201092108a604f80eb11ae1a3434a8633258e023c07480dd0dc61a64329836503ee3d5c1518299274e4eec15582af03ba0ac411b838f0dfa3a9c6fa8e4b0f1639c41e78119037a011407a80170452028a37ec33f1c250e3e75a930d0dc22d8c5ce819b12810a8e34686950c660a8c1c78eb48ca7080404f449186ca381c19f8b6317562ebc1bb838b0c863b145bb89cb17590e3e19f865306ee37da151c38f03670ddca2b409f813e026417482af004e511c04f81b30922390c7108e351c564eec37186990d2a1a343198e330c1e0a8c1b28de9067e12e437f42a38366003469c816d1c5106ce04f809905d20abc0139447013e0a640d98611274e39fc0228ea100d2124499b8f07011e3a4c04c82e9055e08dc78283cf054637fc08c81eb002e1bcc415872301a203e478442a39d4212447ab8f050c1e1a3434a8633001a355404f82990c223c1c9dd86e309723c240b081670942077c6dc89668367027c04c82e9055e009ca2381b285371bfc5d8864d0c822ed20cec00d1ade13246a28069033906ce0f6808f09223a4c04f86990d2a1a3431986fd06ca06cc7548e071e864be419f82a283671b8c9dd84b901324e9c17482ab05620abc04781ed03661a3434a863325324b1c11b829905361c04399878b1d5a39c425080f9008a3a7c971817f1c951cce37184b9067e382c6bb8e0509422f5c3078391197d1c069dd82990dfe1ccc3c587011d591bfe37086ff17391cce3078f2b1b361c062508b8b0c9a2e3a37fcbab08fa2e2214dc08f1c2a3d34a1293ed1e6a046414d41b3a5324b1c0d946fd8d1a124434a863325324b1c04f809905d20abc018802705560ac49dd93a705321b8c34c84b90366043c0b680ef06ba057c0b0816f02ce17040ef8db91e021bf43c58eb11d5a392c2eb896509423bca37eceef1caa3bdc77d860f0bae25ca24dc94512720e2c49d4491813e135c04c82e9055e009ca13865e85370f3c02284a101f2029c00b8229a41a1c6a0d9c00d1abe06760068d451ac6350469682e3008a128407c80c1a5c2029a04fc6950d1a027c0608e4103da07ac7838ea11d7e3d5c6ff92bd0c6a18cc782847b0c1e067460040c1818238ac0f781b31bd103060f681eb036637fa04fd289001a1b8c37080c104523904248829b013e3554774817f09a6173c240d2af0ba5027e34c868d06ca02fc3708377013e3aa47038f4300d208f408c833f16d62d94326827909a6174c3b185390fba1cf40a7409f8d321a341b280bf09a610941bb849b021e027c37085cf0ba614e42a184811d6e37d43b68067023220ac39b814889030ddc371833f072637f45bc8bc1077a179204fc3770dc222e445d8b5f16ca11fc1c986350902046475b9405047a174c29c9429029e1cec39c880910321bec3b98745002e0a840d08039013e0ac40dc80b91b590a6e34680c1001a1a5c14d8d551dd206140bf855126f90a6e34682290d2a18cc2488e410d3203041b2837705363aa47038f4325f20cfc5b1429b892208a472086990d1a03041b280bf25120ddc14d86fd0d1a1a5431986531d6e18d45bc8e9f077a2f02329c33f1c0a38541c9942285370ddc94c92c70dfa194c75b8ead0536392a329d2c7047a0cfc7028ded1c1638541c9860f0206194a37ecb650c8b18d47ab449b801a351469a94591add12461148e410d321a340608365017e1b8475f8ec51d3237dc768833f09920e3c26985d30a7250a437084d30ba6150c2e7800d1a92043c03686e31d8e179407c8d89009e124424bc4b508ce0222248c04f012a043c11380ba871f1a543468ec30c662dcc151c37316c508a672082ef0d321a3406083650dc61b84114829f00e61354a2385cf0ba602542a184b90bca3c4437083771176236c46888d911960e3423e93f1119108a617786990d1a0d9400686e30dc2352475f8ec51d3237dc036810f067e0a7c26a80ef012a231446084b908fa22f2060c0c103663904151822902ce1b8c37085cf0ba615142f242a383660304114816705450cee31a9408854703040d98229054605b477942a38d1a06cc34a9289018208a495e8633017e0a8c7508f051eae183c31a847b1802066c96c8976854705141bb82a30eaa5132151c3770d1a1a5431992c7097e0a8c31a876d180220ac39180d10206392c3078e5e854712fc06d8eb71cde08f408180d10e4620ac3a1876f05420ac490881a1022e05846f2429b82064ed43b64229801a1a543468d451aaa357c6b783770c6a4af431994231ab906ce26b8d90832b3c240818e588193003469e81031ac503060068d4902ce3b140608ed109923a6403480bf2512393c06481951da2132474c80690dc21c9440c87a3257a174c7618539079e2dcc21940c99c9e3b1476884c91d3201a405f80c9032b03440818ec681933b442648e9900d200346a4872510321e8c6b983cf16e63b1c217845502de3b2a060c00d1a92059c7638e231d7e393c081942a817f02fc16f82dd1d4102fe4fb8ebe801b02fc006829b01820bdc1d58359019206549279223099e)) (q (ReplayFast.packedGroup 6 0x392c7278e6f1bda0cfc0d9464593ea07b404783b302024d0c23f839300ce034439388090f1a191431a8e99067e1bf2322c1ed1d6e3b4419f87be88670d049d692548537027c1e28229285a07b404786e105363aa476d8f431cc601a41d981010866191439485cf0e1e1d3c40487270df20342394c4bf0e51191676d8e630202023c37186e11b3e077415381bd01da25844ae85cf0ca217549b344339db6398c1d98f43078a3b141bb8bc1178e0a86321867117850a6e04f83c5045250b40f6808f0dc61b8414d864508660a847258e6f0c2201a49ec809901da0aac73382b1058a04143328e470512486237ec37316b50a86a1681ed011e1b841d981010dfa3adc98d82a10b9e1c3c3a788090e4e034403392c7257a37d2150ceb70d2a1a3426986711d5a18cc15046fd82020ecc0f6808f0dc201a437e84c901a21c84414874924ce1ca6034809901da0aac15882c5253a486c1448e8c8dfb01a408083b303da023c37086fd0b9e174c29c870f0e9a1d3c40c88090e721c9c06884c7289204646cb470f8baa085237ec069013203b495682ab05620b1490a82891d2d10cea1681ed011e1b8c37081dd054e03b42e785d30baa14e42198e4b1cde4f646bf806901ee0344a1487251bda206495e87a3257e397a219c1ed011e0ecc08084331b0e06f442386fc886707b404780690dfa06f46d684c9285203446bb872525de20641e7860f0f4610ca37ec6e10df91916a1681ed011e003437186e11a9a3a6c728870f1dca191402781070c2201a40068d4d00da134c76f8ed906760f3c307872510321e8c044844d085d191603481ed011e1b846c680f501a21c9440c87a3054e03b42e98539285237e495e92c0854f026492b82aa8537027c1e28229285a07b404786950d1a0bf4244870100da0a6c04a810701de134c33892c70c661ca41bb87550e8a1c8c415876f054e08f43b68eb6854f191415347299da2393c76383b305431994631429b813e08a41e284890dc60b340ee87330e52027c11483c509121b8c0ee87330dc21a64346829b047a01a41bb942d03da023c26982a110561c8c19d87558eaa3caa150c377011e1dbc3b682a1056e36b2399c2cd1c9e36241d981bd121e0dec4a34701801a35bc6a48d3d0c6a0ddca1e4489a85a1a6434683411d363ae49d68ee511aa302c5e0838d0eda2de441583650eba4af49988ed8845308a424446538e02357a114c09f04520bd43294489813e08a404c82f505560abc12082d109120424013918a8913027c11482f50912194e075928c8913026417a82ab055e09041688027056250b40f6808f001a122426b80ef020e35340068d451a7a4c1c99480690766486a114c22901d603a4329865e8e53392c9628d868ca7027c33a4229801a08a46af86530e0305fc77946ff82fe0f0237ec21312ba256c3a7847f26c9178e39380d08453027c11485e30ca605fc74f45e3813e08a4a1681ed011e1b84034865309ae173c2f186fd0dfe0ddc11e873305621c04150817f0eea1f743948ef70e8b13049874733821a089c96f470182fe3b4a37fc4d70dc2174c29c942d03da023c75c8ec71d96041437f46fd89ae1b842e985390b9e178c034942d0dc60b3425c870106ee1bf476f8da3056e2934524847d14891bf603481ed011e13043998d8d1b4e041406894290e4a35dc40c86fd25dd1cce260837701f21284a148a45056e059c6fc470189ae1b842e98539285a07b40478eb91b123b1c76580f70dff130406894310e4a3b0c40c86fd879e11549e046538dc61b8426b86118b9e174c23dc5770bc90cee26080d1020a040c728429b8b9e174c2f2854506ca11ea114d42d03da023c0068d451ac635246a68069020a13041bb823d01a21c8c393882b10121d0c3b7878d05420ac415b82b31a5a350404a805904524a2c0848d310172045c0dc81a0845307b400686e30dc234f41d984d70b9e174c3df85e5067e151469a409f9c82027c788419d9aaa05fc774409f9e82027c07480dd06760aac15886e303ee4eec0ee93a705321a64346865306ca08a404781e30d2a067425c866d0c563d5c14d86fd0c220cfc7568bd70f151bf637181dd072225e40cd8db926c627d219dc09f0d321a34329836504523a4c19d449b8c6a495224bc06927910cee0fb86950d1a11ec336862b0dfe0ddc19d8f5684533d0404f80eb01d2197c330822901ae038c06e800d0dc61b8434c868d0ca60d9424b93bb05560abc25c831d003e07dc0ee849b0dfa351404487331d3d126e4fa82a30336126a24bc6990d1a194c1b2809f0452023c0f180d701c6037400686e3017e07dc23d86ff06ee1c046fa8d451d5a392c0338119009e130408180d10e4620ac3a181a10372125c05d470183ee03a4075866101ae038c00686e30dc21c0419f8d351bfa013c0448733830a10f49bd4701847a01a407480eb0cc218340f186e30dc20a8c5b28b5f04f212d423f876300b61f7439480d10192119c8c146ff83ee035c071800d0dc61b846a48ec71c9e3a646fb804f0982040ca1485390b920224248c58d0bc911ee37184b903ba12441bb82a30c220cfc7568e4b08f6361a308cded1c1611ec6bb44919d8e393c74c8d891bee12840de833f127911ee0de84a112950a8e3708b6516be11f45ae4229811e027c0f180eb258e235c94c8e9304523c1c7508f571e0a) (q (ReplayFast.packedGroup 6 0x1b5c1b741f38912043c03680970dc607cc0278089054202f425a8467053d0a86177831d2682196a0f9c6e3091205e40f080c983fa490a008c01523fa1a6434683650912043c17780bf002202443c180532306113406483c306520c8c9ba866305623bcc060c6fd13ea0a6c23f847d1bfa07bc06881f30e42001441480c10f7213b46d140c989121a340c280c923820dba14dc06700d237d20f9c0d10e421c9441488190f721ce42768147067e3ab2064c05323060bbc3428695248e03ac46b865f08ce0c743028262802347f47628e991c9e214c6fb8ec7012601a419f84c10206034439288190e721d7c0a38069022600448f8827901d64fca04fc03126ad0056720809f1dd2027c14d8014813f03240f98015013e1a6434682a1068205fc0b3835f26460e3c7804341802a0a840f986fe854b11a431442a183e6027c9d59323001a35346af8d6f0ce20d020f9c015013e1a6434681f301920a840b3817f06be3c04152838f89363bca152c09f00e200540f993ab05421a6434682a50ca20b3c0278167022205fc1af82eb050a022404a821f28a610ec1c7465182220bac193865106450a8608882eb054225fa152c17f054919461de811105d601c434c868d02ce0d7c10f936d050a00b49c2945283e7027c219801502220bac03886990d1a12240f9809502ce05fc1af8285071e0ca49c2861183ee03ba1c7c68d0d2e00540c085510dc208c42e441f38dc612e40bf811105d64eac03886990d1a0a941678327071e007c00d936d05020d7c9c281f301dd0e3e34a8685054a181c219811100e21b8c34c868d0d2e059c044835f030205cc9b6853108da00d421042a580e21a64346935b02ce0d7a150c00d077a3542064c09f002a00349d58d4902fe3af200ac0c91e0e027c9d58ebf002a4c8c7ab86351daa00346aa86e30dc219c47848665180e340c0cd8ee9071e25ea064c015078a027c9d580c91db6398c76283b306ee2f1c5e0932305423d0a114c23f04c9069e0a9812a8193027c00a83c501924eac0d382a506ee08a403886e30dc21a6434686110112194418984d308ce179425a85c90b9e467c21e80dd01d20a04142823f06be0b2c0bc80bd03b636e47ab863512a5184637186e101ae036c3084651a7560f1415280710dc61b84346869701120c4c2f285c90aa205b40ad849b1e010c4e370858d0af61722152c6711d723b447278ec7076619941b98bc284531b8c3708051009e4b5c02a8db90976253c4a9847d1295069e04f8015264503269d5800d1a9a4c8c38040158192027c00a800d034e3552064c0c9001a357c04f8015034d032600a809f27564a2406481a78cda043c17593ab00e21b8c370868d0d2e0ca419383c306260b3c027808906ce05b40c282850bca17240cbc43d0aa103260f693ab1cea00346b78d49099218d41bb88d50eda20ac39180c901a100567888f41013e0bac26b86610c1a197c21993ab251212240878229064637441bb8651002a39b416f82b10866194c08782eb0cc21834038810301ea1be40cb870f009e0f3c11d8089273a11343bb87a9085d00561bb82df0562194c0f680d10e4620ac3a1876f054a4e7400880070476069c23e80c10e1e0054736470f9d1a0b1c6d146518866135c033806b107638141009452802b0ddc16f865303da198c00a80d10e421c8c414882b0f721d0c3b782a5273a00440d381a108fa08242774229813e10cc32993ab25120bac26b865f0cc2183424486850d2a0eb41e1831d0626181c6e883770ca2005411486fd8df2399c07c8d7e8df3040c07a8da28453043c37182288ca7131ca1a4015802a39b2328c06b10ae234c43282571d09005616f810f03da01c406887210e461c9439388291056206440487490e861dbc3d1878d002a1efc19c936d003e00b40449453089a08342178dd4891300346b5443389aa4f9a189c07106ce4d6a04fc09f1c810bf604c9178853700340bf8d54813f027c7884229871e4b7a0d9c06d00a6022204fc00d0366194c114809f036619c434c868d05fa0a6c219831306ba0ebc9428bc318da0e445bd431383660034989808f03da027ca168229036619c414d84c9091210cc189817f001a1a643468d630cca05a41b28d35067e2d9c1c58bb4886710cc76942a385460e2c5c74489813e08a40d981f705fa0a6c34c868d091219441ae8ebd09370ddc24d46518ce2194414dc29b1e010bf6a1681ed011e0eb41e0829b09920bf4219831382fe02640068d4524fa358c03480d10cca4a7c39082b110520ab43bc824126520c4a17ec3c1053619c417e865182fe0d060068d491ac60ddc31a934485fb0bf433881f7001a1a543468d4d06824eb4036810d11b2301c0778a070c8b134c3194433801a05fc6a6429b801a48aa0d9c229013e50b40f6808f0d321a341e2829b01ba03a40d98ea91db63d0c73180690766040410083651c0e4d0c19f8b5b16fe0ddc32886431d8a4f4c94d41b3853603a406e809f078a08a434c868d04020d940d982ab054e0b142198e4b1ca237b4723833f051226bc37e443385621a64346836513ea50b40f6808f08660ecc080934308fe191437c8df500ce4a6c3218373178d1be69a180692536486c321828916fe0cfc6f846459d6e3a5c0348289243510ce34c868d06ca3a6c9e683b10df906ce34c868d06ca0f14a1684330c8a) (ReplayFast.packedGroup 6 0x2f2303c6a50c0d09fe038827e892b026c24a449981361262143c071050d0a0e0388282850301c4140428580e20a12157c099055d0aa604c82a88557026415542ad81320ab2298c6a70a61169637085a4888b01cc222415f80de057a05dc095017502e604a80b88c171a9430546098d4a182229bc6a70a6d14ce35385328a5f1a9c29745358d4e14d2044c06d01111b6635186d88db71a8c36d41b1812e06c20d7c097035d06d604b81b4888f01cc223444980e61122221c0730885030623c80c08e3302649c4470f8d7e4702380c3d923291bfe02991828dfb00346b746f9801a359a36bc00d1ac51a160068d5e8ca700346ae4651801a3562302c00d1a99126e0068d4888ff00346a2444b801a3502219c00d1a790e4e0068d34871f00346984341801a34b219dc00d1a710c4e0068d54854b1d3410642a3811e045c0dd81a0853f03f495d429b8af21b0436b41f383da072c9bf820c839707b4034833f273d06de039844a833b173c2e8850b0b4903463ee878e8183030400880c785da4822060c011249e1a6434680c106c2031c0b7815b26f9031e15080c180220bb41db925a802b20a43a04011818e3bcc00880c71dd1004600a91fd018e03440f886990d1a0d7c3c1801127561b8404b81b7004a00c413f82f90181004600a86990d1a47f4063835f0f0600441e080d103e249a437182a309720d02068c0c71dd2005400880c70542034434c868d23fa0d7c3c183c103e64d5c328806d23fa1a543468031023a09fc141818b01b20be4152808881a30054328806d018e47f4371819d01ae02240e5930301a2062a0e5c6e30971067600a865100da031c8fe80970dc61b8492181b7023a07840c581070112034623584b4818f004400a800d018e05fc6af8d55012607c492181cb037249a48fe800d1a9a34d49968d2d1a620b6403381ef00860344051871910561c8c3a28d6281a3003415882b726563522063c015001a06740638d55030a3c340fe801503264d3c72c80111daa3c1c0f38067275623f414f9242818f004400a800d018e357c76d8e6302f204041d9818503fa47f47038dd9022a019c7318989248606e4106874d10321ce419d8148818f00440ce93ab11fa0f1400a80c702f206140fe801500220f149d588fd018e0a6c0f78067012e1b8c3709243036e0784089810706260cec0688148867714e49be431380e212fc07782f90e55034639d88090e4e034214dc09300224eac47e83c5002a47f46f68df907660a6c18984c7268e10cc702429ba75601ac4718e0508660e4a063d1fd001a35349838d351a7a07bc1d9829b1a6204540fe800d23fa34d403380930dc2490c0dc820d0e9a1d3c40c88090e721c9c063429b801a35246a693031a5a0b3415b837114850676008801523fa064c006819d269e35547838ed5030a03247868e591d420b5c0f3829b053f06e4784810101261d142eb924b0e41067600a91fd05360044006819d1abe3aa476d89891cc6381c0bc833f02020ecc6ec8195030a1cd479e88290e9208542eb8f38833b005400891fd0d321a341b283c5033a0614342829e81a3024c19d80d11dbe04047334313a3fa37b46fc81e902020ecc068872110521d2410681b9019106764fa878308fe024ca1691fd0536025c00686e11a8a35349838d351a7a0cfc0f783b301a21c84392882910321d2439c81951a62047498f81b4832b04540a34011802201c400a91fd012e1b8434c868d032a07c40db803126da0d7c1de938a832b0044038801523fa1a64346819506be06720cac015002201c40ca819d813e4db20cac01105d612240878367065219b424480150022061437185e50d2e47f4370868d086615442e440bf80661082008c015012e1b8400881f1036e00c49c48015002247f434c868d06ca003405f819d0dc2025c0f881b70226490c08892690f0647f40ca822505460e3c14d86e309720c4c7628f431c0e3ce46cf809103de051c26280f9254d0e3e3708097036e00948c64341868227d2151c2a31bf90a860068d50832b0ef40bf89f5001a1b8c6a28d5f1a6a0cfc23e84b90541004600a80111e0e00346aa80970dc61b840ca93bb05d20abc01881b503c205e47744195812639640c9934f03ce47f414d80bf1e12065426080d10e4220a43a48ee903ce00346aa8179030a373478685d7038e083a0f9c1f313e9030675e86351e01004600a91fd0d321a341b284890ca20044749810f00da1e0c04b86e30dc20224226838f26564eec17482af056200c40da81e126c605e4194866301823bca1c7c01523fa1a6434683650912004474987830c0a0f0c24d866d071d19460288650871f043c8fe832b059e4c0c1c7449b8912043c33680970dc20ca424d80e92615194604b86e30dc24da2189c9f5072611f418982a08c0b12243c1817923fa0e3e7a0839303de3b3c31a8de5242604541c7449b8dc60ca419580e9058e0784921438f8536024c1c9872b01a21c9440c8739028e0c4e19f8e990c6a3ada008c2ef002a47f434c868d06ca12243c180970dc61b8400893bb055e12e401881b503c24d8c0bc89f51de607ce23e8dfd05460a82060c09301810046177801523fa1a6434683650912043c036801103e60f0c19182cf2606013c0c5831301110d0623e82a085470cfc74f42a185462dba0f9c4890d0a1a340c281f3053f)))) (q (q (ReplayFast.packedGroup 6 0x7640c385b9009e02f2405cd3106da1afc6278ab50d861b043548691155a2f3c69a891d070628646a283c1063a34f455c880b0c8e340a6a2c91d070628641c3933b106e20e438187771a7a0f1c102821f045e176c63683ab0aa6156c55582f3154e14cc3c38d41859a103405d4d3d85fe0c7455c8d398c8e19a269ac22507860e1c99d883310721f143ea87771a692f3e3418bce9a631b0c36086830d1a2af45528381123a2ab4544838d1a622ac499d883310721f143ea87770dce34d62db85b90b5a2aac5548d2d155d34c655283811a0a2472696c4f70aaa14748b0849f0bb1340e8b486e898c716cc3734c4f98c6340c55e812d0d861b04341868d155a2a24552838d0702247409e86e7155616cc6278ab09a070db4631812d0d822af45568d071556340c68d8ab09a0f0db46964c639a0e0db46318d2d8b121b7a631cd0706da0df409686c30d82318c49b8927123624941c88c4f1256346e2c786de98c7341c1b686c318c5341e1be8379025a1b0c3608a8b123e2b545628391027a2b0c6278ac91a0b163c5ddc5b326b125364a683811775340e627855519160e1c3e283c30fc2340610285da991f17a42ff4c8b89ee155428f4c4f89ee313a636c5552676176c634c7771071318e11283c3018e0f1a627c5552676147c3e38834980708942d985e497eb08941b683c3078e0bb418d83ab03f607fc0ec818b030e02c42c8808897e316bc3734bef8b5e14ba5f6c6c30db12fa608e81ae97af190c3754bcf8d1a1b9a5e3c69b23592f0e2828786978314142974bbd86da1b6a5d9c5fd0f12200a3aac6e10dcd108e3aa84aa88331064010842297631c0c3354bad80b612c45d5c3d308352e8e2d485050a612e863e287eb0bfa19f428e4b9f89ee1f1428e4b9d8a0a14d25c5c6c906bd2e262058b7f8a0614ca5bdc40b0a6d2dde08881f7231d0f5634d8607235a01841ea841a96e7140c2984b6d882218225b5c6c902b60d7a3d8c22d07851d563aa87b096c71f842ec4b5f881646b25adc5f3006d292641286d094870fe439a87ba940f207436849fd8d4a1b9a4fbc1410a6927d62f985f1006d272e2b1851d07c612f2115c31728410876115821d01dd270609e8530936f0c741e249b3863a19d24d8c17d03b526be3ac87d893130c7433842a984820aa24bfc093012225da4bec81f100525ee3eb8979903e1b424bbc5eb0c7925ce27c859c92cf0bcc99a4965812a04240774961803a0982056c5b9015a03bc04a81dc92bb16ac2d2495b87a2119422149539b821852410c20d1042028a4a7c05b0175252e752940b07a6461a4a3c05d04c9251697b87a0927703fc07980fd1fd124e63b0807e921f010c03380f511fa0654483d27f0e2d23f60e280a291c71a9413248db8b66078246cc76100f9235e2d385b10362007405d48d5809e02ea469c0a31042083a468c1ef067e051a465c3d10a9a2012310c0f9008e1294053461b8c36188435045f98bf21a82464c5b511831a9c37348bd812a077a45dc28b0e650f762db86e687b70f741ed86a0917316c425a41cb867e072c91b827090cf0f5c20d486585da04441dd832290b313e42cb485784721df4918827090a7129427648518e720832423c2ef064520ee1bb81ed034120c61018818905b15b4281878690570f2c21648298236057a410d2f70e95206617d918a902b028c409c1310e621c6a404d327041d201626984429003129405247ff8b6a14c23fdc03b00f51fe601a82648feb175c10747ef87a2106a3f6c03508391f9e35186e68fcb4dfc0a447dd829249fc39647db8ef24f423e9c51b02650d8e15883628fa305249e381a2802f151c00b47cf86724c5a3e5d32500fd1f061e5842e8f7f0bec1d447b9881246e48d647b78232079438d871d254a1ce40a3820d06720eb41d047af81461ebc38d47b587a2107a0eac1d50dcd0f5e1eb83d50d411ece919872a8f5f4c9403d47ab8eee17623d3c4f907d614721b1c1b901710d6e1ad869306c509de13b92c9085d1e8e048939c8f3f03fca19479d811a36f21d2c073074906560f381948f2f079ca064795811a25f23c9c05d04c11e46230919c8f1f1b848c9407f80ca01fa03dc06500f50206032808080fb019403e408380ca020a0d0c08f034109c60348270814f023405341a3811e068a217c06b085d028e04680a2890b024c242442d80d610b2218c06b0861069604781a484eb01a413a427980d209e2139c06904e509de0348276829f019c0a7414980ce05220a5c06702950536033814c828f019c0a344838126120a052c08d014902a604680a885371a8c14d478d90421fe23c5c8210f9d1e1641087848f1320843f64783905a1eca37bc8190ded1cc640c87308ef320a4a0046ef90521bba3b5c7930ed51dde3f387e48eeb1f9c3ed47738fce1f423b7c7e70f951db63f387b68ec71f9c3d5475f902620123adc8130ff51d6640987b48eaf204c3f7468190621a023aac8310ffd1d3e41887f48e8b1e443e947438f221f023a0c7910f391cee3ee87588e7320243a746f390561bca39ac82b0f2d1bee41587568d03205434043858f120e1200bc6fb002d1bde37b80168de71bcc00b46ef8dde005a399c069173d1cae08c872980ce49b2393c5b723a10a8e0f282a28e4b01c49b647238d7e479a390c099236d1b7635186dc8927026c24940bd812a) (q (ReplayFast.packedGroup 6 0x11547e1817d1eca3a7c3e881831d351f460f38595022a1f440a48f6d0e6e168c7448eb71f793ae607380e30ba13ade1e784829af707ac6bd4eb581c600948bd81b09d6316a43734ead81ce038c37085ce9d5339fc7cf4ea780da3e92750c06d1ec93a7e037806d1ed13a6e0368f789d331a8c8e34e97893a1082749c04100fa0fe439a870c9d1b13dc8ee4e85863a0f1a73fc45708ba443a4a2c945014939de36183690db139c67c29097051e42ea733ce671ce2470273ac28905163e5a737c0e701c601cc03785d11cde173a738c0e701c61b042e84e6f8a161542733c0e301ce15f42e84e638dda397e3d588389cbb0a247cc4e598b5a1b9a72ac28d05164282728c07300e2383e2f7862e96c7383c5b14e4f803e09fa725c6c907b5391e2d681e08f9713ac3e587bc9c87465c2224e4189aa111271ec3d3092516862d091ee9c73092c13f414f83d604640a74e3587c21a8213cc2dd04f11f460f5811903761f42719c107011138be0ee88db023a47ba3ecc75f0fb138ae40e87eb0bf938a635686cc9c4b140c711c6c90d4138861f78e1d8bd617f270cc3ed0bf9202e405867d0cf2385631b92290dd1202e40585969c1f1584705c3ef17412ece0ee81db00ae02f25d5c5ef2359240e30391ad00c22eaa480c6430bd62ecc31b48c78c8217b431b48c5816e0b3242fc3ff081e00da05fc01d017d21762c18ba290b70bfc334465d81be00b413f887b1be20dd432e88c710be371c481465d90f637c41ba88c510b6038406f885d0cba190489148c590f637c41ba80e101be026c04c88c521b2446c32e89010c6a448a462c0df10f637c41ba80e10cba037c016827f1b8e23148914e078f12203a462c6411189371e13690c090f7371c43d4e05a1b23fc415b90e89bff08c41e14dfd857e3f926fcc2570c01254e13689529bef13843334ded8d7e1b626e3c37b10c5369e2d88dd49b3f08c40c548e584620f1a470c76f0a39226623e9160912b16e425c43759b8e008c1b688b31bda0dd443d4875a0160a24802437590c621d41ba888b812a006c04c802d04ca0b3a1bacdf701be00b413f83bd076e025404b86a50dce0dd40ec88e510890dd609683750d6237146f485ad1116238444c488b8da220743e2888b23922252472cd9f11ca0ddc6d34df7812a02641664df58afe14ba6f8c09501320c741664ded86f621ea6f4c095012e16dc09e81de9b8b025404b8dc49bcb1ac43674ddd8b5e15ac5b94dd9872245b26d3c095012e369c4724dd58136025425c4dd184ae37362f585fe9b3f02646cf8dcd037a07048084dcd9b3e025404c8fc703763f626e3c0df01ba026c1d580109b8b16cc11681dc8adf15bc6e0c6c1238136e604d80970b5236e26dec47d0c7936e628285a49b6b025404c82ce9b63006c6d6c02d04c1369e6d3833f200240c40e28fcc9b4f025404b9053200e07147e84da391c60b3a6cfc0950132025c7e99055038a40226cdc2cd01be034c1944d91859e363600d802d04c936266c4905e91cb025404b88e51b1a404c0e08fda91cb364482b48bf8e0e209a1d0c6ff078d008e011887b06eb0df442240ad807601f49d08794804721ec01580dd02be366c6cf88e5117e239401580dd1b36057c8e5887b01c2037c0118095012e0e8411280ad118607742d6888b110a226444a85631152026c04c809708fa437c1ba906a91c3158c44548bf917e237e11283c2917f368c8e58099012e230c45f90d506ea417a461c095012e16cc11381dc917f230c2b188df071222fa461c8e10712230a6d1c099012e418486b83772211367e04a809702d2058c0ec48e5805603746cd815f10f6368c11281691b3e0de44724da3805603746cd815f012a025c0ec81631166367e36086da9b37025404b816502d607626cbc0df01a60c9a6c9c6c10afa1b6a6c8d00d038a3f526c6c1bb037a3f226c4cfed037a41ea6c3c2f1048e0a024f1c2eb1afd274e02d80bc939f278c4e983ed139d360e126824f0d4135fe11f82809af7046469a4d7783f606ba6b9c6b30dd535be08881f501dd35ae08886109acf13542244d639fe2010c80e4d5f8bd645da6aec4f90b3135668ba86ce92fb25f431c49398cd2236638188228cf7236421643478986115c49c843086870d0c33d83469aab00ec25080a49aa30bb41914d4da742028a6a4c4c11a691f4e02587d29a83026417980ee9a730bdc13f4d3580ce50520d0c1eb03424f1c0a44d3180c200da696c5f518db1b1c350412383f2048c0af4c4f83ce4a9c0a64bf585d60c9a405c77510721f643af86430c6e19dc374432b821602f2192c32b01b20c92117c5b9016e07820ffc6c3189e202c1be837b045e31b40ff892b17ea289a636c37d06f21a0c346891f18c62b22117c6c3189e202c1bc837d06f634c436086bf0d061a34348822f158a247c5458391267620cc41c87c50faa1ddc37385b70b7216b45618ac11a5a2b1a117c37b06fa0db41178d35121508be1b6837906fa0dec6988bf5125e249c48d8391267620dc41c87030eee34e41e383c1040a087c1178c6d0bb60eac49285530ab60bcc2998531124216d46a04d3985fe0c7469c89329a632b545198bf5126d202e3618c4f1a6207fc55e880b156107fe1b6858f0462062c1e183c703fe351617683aa9a7b163c6014d35844a0f0c1e382ed0756035c0fd81ff03b6) (ReplayFast.packedGroup 6 0x118e0f982c511fe14b44248115107e03ec01e812d01ca01cc23183ad1096145c2db813303c21cb42a3937524fe1c44468877d2159212e226852d058a20fc3e8845d03e623fc424811508c60eb409680e501aa01cc01480192272106c1178322909301cc037904888c701cc9c0833f225107ce41f82c50a5a03ec096844d00e601c4037806d030e06244268463218a411c8338849075a0edc0f99126909301bc0399047007a1cbc0378073208e01c486280fb01ca038c06a877d21620c8c16393a705623fd486d80a3092e1edc89344638aa60b1422e84630b0615dc2c788491096213c27b86af1dc61b3247fc07300e2431a426c02501c606ba397c1e7022a03ec01e870b0e1a1c4493f872f0e721e5c099820f0a72145c2ea8e670b2520fe29680e300e600940dc81bb107e06bc833483f8a5a06e4162845d107e0714039884d1fed235e294841a909b0b1442680d5003202ec0718025036216ac039806d0ca612c475686e6909b035400c80bb01c600940d885ab00e601b4329844d1dd212d241fc1bb037201cc036865301aa00647188ebd20ca3ad405d47dd8d5e136e29e87731491118e273884c861f14b4096806f00da061a162c07300da14b47cf84630fba3dd41628fb50baa01b4039806f1ece079c08a8149254a1d346ad865301c60354081820f037207140dd8f5b1ed6235c37342c580da01cc0378f670a5a3e7c23187dd1eea079c08a8149254a1d347da810309ce083c0dc81c51eb6040c036807300de3d9c0f3811502921cf43c0919900e23e1406a8063003202e41878f8d058a0b0c27284db1f2620fc16b85e2861f040c036807300de3d9c0f3811502924a943a680711f0a038c012809105ba34d426c820f035e06ec7b542c581aa006405c82b100e201cc0368f85058a0b0c7be8f9305120b5c080830e91e7071447942c581aa006416280b891ef024411e86f291e703d405247dd80e601b43ee81831f6d23b636483648fbb01b4039844d01c6035401480190fba145c2b0851b0aca3eac20d88f311ee23b42d8823506da23fa47bc06d00de154c8f148f3889a1f7428b8029003201cc036851b1f56106c2dc88ed80e601b46ad8eca8fbb01b4039812d11da1f747ad8d5b0ca6035400c88f301761b9c039806d09663ed422d8faa91e701b4039806f0fba3d6c2a9812d031201b40398d5b0ca607523eec06d00e601bc7b3811511e63dac0f587dd1e0d23ce071802523dd23b62a98ba311da16ec73388f30ace23da231c06d00e63ed423187911f6d3c1e02181c102653b7e01480190b5e3b7a231c4630b06118c03680731ab6194c8b9844d0052006420d8f009e0b1a6c29a47638b6a10445e3853488c701b40398fb500e601b47818fb70a7214b4096844d01ce038c73384e70b96164c47f85050b521abc29a83e30d9a1d8c2314f038ab6157c73388fe9e0301cc0368fb91f62113c7e0480991b2199a03dc80900f53bee15f80a69def208c36946138c8e184a779c7050da53bbe15086e69dd33b543734ee58d5e1b42771c7050a393b6e0398ec69d97194c373463180da3a8431884551f813ab6794845d1e293a8622c8eca8c6301b47e1452d889a3a843188ead1db63b9422b845308b23b8c296913e9dc73b6c7728ea10c623ab422c84571dc64472772cea10c623ab476d844d00e63ba422f8461226a3b9488a4ee980e6113488b914908ba3b9489b48578516215a76dcead0c623a84226807300da3b6c7748fb71f6a116c7728faa9dd33b6c036844d1dd23efc2278ee51f5d3ba676d806d089a11542288fad1dcb14b4771c1750bc914b601480190a5a3b7e2d8841a9db701cc0368f9f1f4611547d04ed180da3b443024ed983ce085276ac02900321a9c352841e9d5b3a843188ead00da177c0be82a11a9e1b9a769d20309353b46073807100da00a4a098ecf81821a12756cea11d9e11741f180731d593b3e00686311d42113401480190bbe05f42c1911313fa107a756c17d1d593b2e22b91568c6318c444b4ec7a29611848a64ea180e6408c7508457205515d6360857523813b06340881a8c6301b42ea84e70c623b047b1400b8f4a4b348cc92d300160522760c5d51cce3b04318806d1f4a18c4273806d02fa3efa762c5ef0c0d3b0e34d868f0aa1397672e8f8a8ec71d8c4124ec18ace22ba318c4e70c621f46039914a8c6311643e8863102fa139c8ab463189ce40aa316c6310d1e18b275fc5b516e53ab688a88e988a644423e8d11f09cf01cc3e884e7223120f629c859289cf20f4273844d1cce1f4447485930d4e3ab407380e31d62172a75ecebd20b207047ee4ebd838a06ec7eb48e988c201cc8a644e7907a1f4426f84e711d214e4230807300e201bc00c8027218e41248a690230306045484387970e6e466497b87110efa0a7c85990f704c20ac416387951fed3ad625986e691f71aac37448e9907a11843e8807302fa453241ec7d109be399c039806d107a154c2b385610bae156c47488fb11ee3dd42da817516e520f675684df0fa201b4039883d09b2139c07380e31f6e05f40c18f611eea3ad429c85d09d6b01b4039806f1ece079c08a80711f0a03940718d3505c60b5c7d38f93076e0e9a41ec06d00e6356c049808f107a3ecc7b585a31d693ade05b84bc8fa3115c26c84df01ce038c0368fa51d7214e42e7845700da))) (q (ReplayFast.packedGroup 6 0x324e2b18565192540062048baa9ff70f8c8d64ff587c62eaa7f6d1e915c93fa61e991ac9fcb0f8c3044fdd926a0e045694fdb903a1b3a7e6cfcd16213f662f78fc69faf489c406c80d0ccd3f561b686d89fa713943334fd18d66191c3744fcd90162c327e4cc8f0cd20a2430a4fbd9f7a33827e3c6bf0c513ef63238cda993b190c3268c9c9f77190c3268cdc9f73190c3268b4898f315742b38c789f67147429e844f0bb13e9e28786a09f472e8440e4f998b2247027cbc1050fb53e361b781869f1700841324f8789a219c27c2c5630a493df618d82d09eef2aac1bc8ac29eeb17748d786d29edb0de455e4f6b8c82337a417c82f0da13da61f791aa9ecf1dbc41291da8eab16ac3aa4819903232827b2c4090c113d8e32191fa9ec3018425e4f5b92660e045684f59926e0e0456a4f53882a3d3612f86089e87207c9a94d738c8e35ca7a0c1f101dd3cf620a84bc989f019c6274f39903a476a440c00d11010ba617483289e6b0df448f4f2b831611ac0c34f2795960e044964f2592623c7e1c08ace9e3702240c34f1585ea19ba789cab906fa24ca643c5610ac615546434f0d83e208d25fbcbf70c9a2ff2784cab106fa24aa783c92506fa2aaa781cb490c9a2d5a780c2f50cbd3bee35586b115453ba6559837d12593b8e76d8ec09dbf158c2aa8b1e9db70e041bc891c9dab0dbc77c4ed18ac2158c5744ecb956e3b1e1be89309d83247c1be8aa49d7b2afc1bc8aa69d6b24841be8aa68f9703fc3e54e2f8b6638ba469c0f511a5184e3598612868f03ec10742e381fe0d1a0e5c2e30395245608889148a831abc2a04709812a1c22756c0451df523de03488f69017190c4054e258d4e3892400c0f9100135be1768d6e834304640d048fd808623f23d1c2df0f451e7601d879c9beb16bc6fa494d84922532410c1fd104123ce02188f29d4f16e475b4bf5821e2fd23e7c38d23ad1efe10187be832b019c0ca479581e61e52072c02701ca0abc01280e323e24a24037806d07260cec08c80730ca600a437080e728161a142638ed100e211fc16b85d30a7207ac00892fb260e1f3c1d545a183fa1682719c04f1c653a861b68d929d3f3a9424a850507a614d274dc0ed0929399e2f6863c9c63134c2a1895a9c5704f429a4c9f870e4cf264dc4e30bb1292611f827e939b15b4297495985d60a123b3c7eb0ecd19ee018801d04c9000e9fe8003001e19ea4a6c349050524561de8234922708fc14149118cd6236436948ff8d3e0d8246bd23300f92356029923c91a3135c13cc2030b9d08f611e8278909f01740a1484d929a0de41be89589097446c891863521b115062ac84f70a8121261c18a308d731ae435786b51a451e2636486c7088d1dd63eb87750f1220e42ff86770dd920fe40c8c9f0c82328a40cc6470c86326a3d7c6c70bde18a23c8c10f06511df63be8fc10f223f0a3becea11d8d1c861f883ef1399139e01d84e68b4304a42d0470980da041c40c46f5820e235232dc911122a0fc448946598d420f5c2a3c5f7006d018e35580628a5b091c39044e781e61eba257c9091216095c49644638cb203b432d44298c8e1bac41a87850f1a0d1433f8614884f0bac14042c580b602e214fc6ad0bd238ac367426f9d821b3a03dc5b903c100360068e9f00f600340378457209904ce2da8534811b0edc33a40638e121ba2006c4630a5a0a7c03d8183001a1df4214808d026601c403680631d363e2c7de84a1084d04ce226877d02663b7c14f877d08521bd42268ee8826701ec296829f08c600343be8429011a1bd40c181151d7214e413781e70206139c0a492a50e9a04ca137c44d1daa01b47ac82c50dcd04ce10a8381041d02360c18115089a01c4036806300520064257808d00863eec7c38f77098e0f3c0f381c501ea109c24e841b0a2e160c2c481330a8e1cb493f86ef04de0652213c043011a04540f380f5084e23ca257c44d00da3d7416286f51dd110a600c844d0efa00a421480e708c6106c2949413107d10a63be802901ce504c257883e884f1c6c97b92a5085205240678427061d20fe2268ee90ef920f60f081b09043168c0d847d184c2182237ac0e501c61bd400844298e6e10a49d94547822a34d43bc85390e5a151a214c42902911df60068f008e5f0714318c0f51041151e3978132801b01ec2a3844d08a6115c318800d0dcd1cbe28b85928a8f01ec14f84630a8e115c0c1908f00f6115c231852d022a11343be8529058a1cbc3cb8e6710791cbe01480190836127401e872f0e6d1df603d845708a645022a3c5df0a8d1cbe97b88f31ff518c676a8f188a8f115c0068f490dcd12ce28a86a088c718c403d429f853e3a9a187c043011a04540f388f301ea1c6c38b92a50dee1de41378146858b00a400c84b311ad0a7e03d8457223d01ee039807b2231035629486e680f701ec76d82c480f7060c03d80d483e70e0418640d580e6421a03dc07300de20fc06a807b03ce412203dc2c50a5a03ec01e844d00e601c403781f3218a411c87a8115053e0a34385807b24fe17543cb8f030e5e45220f9c2c50a5a03ec039807109ce083c3a6932503e60a7c86341f380e643da06ac30f0fa2139c162845d03e620fc29680fb007a04b422680e501aa01cc0148019109204540f38463076e083c3a683230e6208bc0998517083644e2273c5d509cd) (q (ReplayFast.packedGroup 6 0xde4568532b95160e445524f4395f6137c5734c7189ca3234638494b95a62d5418589aa88e73d0c47d4019803200a40368073084211ca245d1891296122c8c95329982a157c61a53238d8a18aa70ccabf10d317ac70c400d801a21a231ec29908f218f21d4c0d901ae0ea2990c3d1088d4c7e2f5863699d713e427b8ceaa63b0bb41d4531b8d62485298cc6431272476a988c3f1262120363f5880ca2ff1afc8bf53178b16179298ac0db0ba54c4e2c78bbca6230fbc63a530f87da37e2986c55d198d1d1e17381170e8d1f6631b87d90b354c2e21f8628a6131b1435085478bea151a203c40709694c167a1926e8cb31b1432c52038bd6480a981c1030fb5483e3e2920e905f1aac4174ef79dee17fa4bcd33b12f220d2533c55d0ac6299a961c55d25853bde3ab8ef6a2eb1b348ba8dcc98e70fc41f78c72a603161456f52fd816601ea5b1c56116c54bee2808331102d48a69148a32a5f30db446f52f586d61b62979c13d0b1214c231cc5eb0c714bc67dc92ef8c822d325b1c4e516c54b9e2f686bb0c824b961368614a5c7058c0b481daa5c3101c93243df89a20f7ca0552df8fb218da96cd2d915954b6e1f78ad6a5b30dfc51452d587b606da968c55109a6173a967c6ff0c0d4b2e17c8e38a59346b4963c06104c14b1606d85d0a5871abc9b048038d5a200c46352c18616244295fc64719a5483e419920ea57b133c75252bb8a1a1a8295cc4e3256f0c1c48852b58c86498a959c47907c612d27e6caed16062c2c23e8fcca3a715848e991aaa5630dfc50e52af87d6137c2b092ada3a64e323e3c7d70f8e4e32907c6b5241d4aae2c8926c997f190465f52a989c6137c61052a780b6077a951c85f23594a863219054a3eb01848fa841a9363060c4d8529f8c861adc374529d899e1252930c3eb235538a693088d91c514a66411875b0c290cbe2f78758802f0cc4197801702614a5685d929385f209fa948c43d08e9294e11d86f70ee2294a947c5ef0c114a361b38b6a8eb310f485d44a789f211f42b083eb09be147425387590f9126be4d784a691db056c476528b89c63cf632186669da3007c01a841a98db1a942f78c6c92f711f44bd497d92fa1b3a679c6b70dd533562dc80b31e79320e66a85671905334e183926288531adc2144ccb8c8645b2290cef30a4133163568b4c990f28841bf8ac2990b32145748b390ac22c3a642cc851da2159c56c4c8595be15945824c7b9c66061a63ccc7b190e31e46654c7b98f632146794c7b998a334c2af8c7a990b15642b28c8499e732542ab8cf29997332c2ad8c80975f1aac35886ad175d47c623e91f0a513138c2728ad68e4f16dc09e872713a6077a943c55d15b5468e8d18a1ea50b17b43208638a503288c1bf8ac490131384404527d932a0dfc4c0527b945e0dfc568527983ea076a45ec097117949de11181e1020e06225b8c6b10d5e2dc293ac0ed01b60c9a938c41107a61252937c64311f5202e23e880aa4db0db436f52698b6e154c9234c8d89c6137c6464ca189c6137c65052679012476a932c5b7027a161c29b5213827a484a931c93926a549863238666a4af18bc31584d50885495620891ac8b3b064c2ce524b8b221b723f1c5550fc549261e98498a48f04f429b5243871a4cea8fed1fd15a548f636385f70d4148de1c189369c5716dc715522b8d361a4491552358b6a02cc20984bca45f137c2ec522b84f618ca424c849126948a612b89aca44b45d436652238d8a1a8290fc257134148762c38530a4371b1c32c52199d4a126426889890fa1087632b821ca42f46c48ed52159ab238728c6d18d145946063f88e1c91c30fbc71087f191c21fc288ed11d23010c3e034830ea42708940f05211a24e3a92907d1090dd14836030841ea3f747ec564520b8c9a1acc374520987e22e82901c25722ed47f61bf8a30a3f70dfc51351f1958e0dfc51251e394660dfc56a51dd8d061a1c31451d194420e0c49251b7803e1c928d1c37f15813f5635f8fd4a3430e0c496519f8c3209b44d3519d8e9e206a8cac56316652d6e3058607082a2d6a8c8d3af0ce93ece9e286748ee71ddc3b9876f0d6a13dc7d9518d86fe2b3a887d10f15a9462e9498a32a303242c1bf891ea2ff162c8e04e358d5a1b3a1efc3df1c6945e62ac856319dd1f4601a80210fa1449e07680db224d44e62f6864d0c6d44761c0911ca24f0c8c7c3511d8706286a3e8c3e107a61f4288bc0590175443e3268acca21318fc3364f3997423ce286fc92307022b0286dcfe90929435e1b383c0a1ab18fc33750c789be129a862c3f1235142ee3628628a1670f64266849492e315644b850b185f619c2856c84306fa21e2850c4d10cd9425e019940a8efb1df475e49f78b6a104c4fb49798d5625e283dc4e50bb9237600688dca0d700c401982af01da502a717c22d1c5d403607480eb2019419e27c80b71397158c4e586d2a0cb0de455a506195620de4564505f955e0de4563481f844a0f12401c803103e1b3a82cc4091d4d415e2dc87e6a0ab1adc1c686eaa0a70864077504787c2502a4e5c5b9103a1f144e5503186fa24a2137c5ed0d5a09ba809c7d90b394046a058fe987c23fa2127c24f0482181a806c2af006a502a7e6cb031f9a2c2a4bdc6ab0ac625ec42c500b925e0e045664f439e8620d2804c50f006d40162b185651921) (ReplayFast.packedGroup 6 0x2682006c00d0cb208742a9813d17451966642821c801b08740069269190918160448188801b0e3c10e88f7011a32143938417080a025c2a9800d190600c48f781f1027a07821a0c69701ca14c47698175054108761a08ec5175601842f786a50cb223dc0468261004e00b411f8c630d1a4e14072821d0c550d063528659071e02341a091872312100c8938f7a86831a9432c936f178909ae302826b06812f161c7921111ee0e3c35291ed179a19c232cd2e317f20e3c47b86a517ee2eac76283e30822105c3e88bad04c2009c016900d1f4e1b8428285a50cb207f45e2849b0ba13e9e8fe8fa706fe476c40d916914320e2c8f04fa7a3b63e9c40e509d882212f25fbc38f17ee47f2806d12724e12f365e693589f4f3e9c8c691f115813e9e56487831582431c55f4f838d8a3e9a5fccbf9071e47f26fed0d11bfa4272342c09b0d092fe61c78bf923c51be600886f924724cd25fcc8f7011a2fdc7c184b91d8a3e0c5d5841504c208fc2f7900d0c7e018a5fbc38f17ee2fe2971c38f23c54b2606980df06451df62c9877ca55f0de41bf8a18a47f0e24551521986de43d62c99120a01b18b499187009c47142c7114f878dce4e640ee449b81da126a7c1cbab23ea3b12769c055267123de47b86749aa30e1c8b64c4d81d248fa47bc38f0b7216dc47b866d0f2647d45d54bcda6c2354247bcec5071e19b43c9cf83108d126e06d8322871f0234352838f0b6608b463181dd03c21e4c4c789b6871f0234352838f0b6e1b9c370849b063a49641668011201a3e1c2e7449b8b6e08943c9426b84ce09ac15b849a9003011c40047938d4a1b9c34a80e50f2618221c7c08d0d4a0e3c47b86e7179a0c7492c881e979b08943c94bcb84820ab23c9c1dd03c2027c3c948f7844a23da5d6c69d04864b2247bc9b311ed25860fd91ee91ef16e41c788f70276098401a85f3083646b247bc5ad071e02340ec87d103fa47ba3e8c03112c11dee03091ac871f0234352838f0dce1a54304822501cb03940ee81e1012e027c08e898f00be0044342c3d3006d0e3e112838e892f125c5e6856517c1125e2b18bca886712642f883d30c110e4e1bd8a32871f02343368ec50b7216b4303860b0cea17c48d3831908361984075805f18a50cee08a814886270c74168421381f60832046d0f50d4a084c2db86e71c660a8404686a50b6e1b9c3708011243202dc3e8878e842743d418982130b72182c02d92ae86230bcc15742139d8a0eb471980950cc606e435286e70d2a0394150844b0c122eb400883b7077218142199307071e076c19d816303ca0e4c2ea82130ea21e0424b82b101560b2c18888311b0e313224bc2671da50e4e346869702fa1be463c91f90aa10e3e5d680112472027c8d380b7055a3b4a189d0f51c661a9418985b318c60e3c34a91ac8627016487a8e3306260e3c2dc841b006a26cc130438f975a1a9437382a1011a0042189d3b921ea38cc3528bab071e075c0e786e70542126c370868d0d2e0cec0dc836702fa4b8c48986f9072611fc63c849725a2080c189438f975643d4719838f0b7226cc9b9438fa77201641d686630d4a1b9c37086510542126c1c7804b26e2098415880b7063a486430280110d0a0b549d283b9079a11fc0ed930724720c4408988f70ef54dc604f9370a6ef504c008537380b243bc05e4f6d9eda2b5246ec6970dcd0036006837f11b94c5606b9314a6df1b84631536d82b6339c5c5936985ee0a029b3c1cd039e06429b2c2fb0cc14d261b2836ea21f1a9472c50f5a6ca01649a4910f04c217cc8d64bb798220e245db50ef82164d6a7cacf9521de114c87a5349a6924d96887860a9cab16b472a4e598dc2396272ac513035a4a742d24b7d8d8e29bc3504b6996d22df23b7c0630ede395284ac1e71a693deea098c629cab2c449c68b2e97cf2f9c7bd8e5521292f2e2b38bcaa6c70d8409386a0a6c3036406b83a6a6b73e0c338534f95760a745a8510f9c66443c02d8675021602f4258832305d63b3c2dc89fc94ef1b247d34a5994b6158c52c4a6f86664d3a52eca5d14ee158453751eda3da1b9a9acc0110dcd4d5e0a981889f07036406d866097cf3e0c5f34bc58b9214145e2534f866a00da9a5c2f90501443e8879349858e19d28f6d1ed00212f162e485ad0b4a06ac2e884d70ce52df65e2839116f94d1e26f85dca55f106c2f8860697a70de45e94bf7a6a6018c9aa882507161ddc5fb93470bb5443e02d80b7255d2fe65698063221e2b3a5fbcbf717f14d1e1d893549f070a3c1448f82a68b06ac10c81daa55f1a9430386950be20f7420d51e586de448285ccfa521d20a3486041a9835204d410c81d89f1f1b2428783350d41320e2db9163006e04e42984c5b932a0de44c94c239846316a3b7c76f104a2cec8b38aea97f707840ef821923dd2fce5fd8bf3190534560ab818899cf1b248f24ca9816e225264bc15b06b52fee6548ce70ac234525f9c5650ac6325a5f3d0b91caa3e3a001c06b00052f6e569837915752da61c6838b16d12f4e5f38bf317b62fec9578bd283a3074437353438b661f9a9a0c11f02421a8299fc18303c14ce61118088a66f07dc2e850538446414a99ac1dd02ee077a97ac5b90975314e8f781d898631b0c97a4c239862314c61f92af18454cce1c58992a6631ab467a532f8d9e4d4c662532d9572)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fae1318e90a7d31c1c3fe53e58aa61b94341868927ca146c7358efd1e4205b42f28f490bae4f9c58a84670aa14f9e35186a719094f9673593e327be175c7a453e38aa64f329f0c25714414f7e3538b04a7b73c8403093cea7b308e4139c2d704e54f5e2588420928b03e445a84a112890cee0f7833aa7a703fc8c353d1893a02fa9e7c6a50d4e1ed29e6c6e50bc9404e341868900de01cc2a84eef8dca19d45bb85e4919b1b9446645cb8dca1a240708eef0b951f6636383648c771f6423e863b0cfa404a3ecc47d0fb14b9635d92e4a7974cfc4ac866e867f4304820833f221525f62f6864112f94c1e3209307118d4f2617f85fe87bb1a9c1ee50bf9742281a3f6c01f0fd9426e270866a9e7316d4208852e9847308c01b48bf87221ac443b88bf26a539761f58f3890ef09b443b4a6d94da39747c04a6d94da0a3414590a494db426c14790be9307260c1858a6ca78f08fc4a353c58a064f0e364815b0aa13ac635386e11d614f0635791b2a5ff16dc97f4903809e240a531c4a30576298a9dfd37707a600429ddce210aca48929dacddd0b5e15ac02f852ea37f46a427b91bea75f056c0c6538389ae4e0a9d6c5b70a69273628189cca74f191c35991b4a7471b940ed505d8122023c82e4d39847e0d6469c539f8a7647b29cec0f300fd067e0f48103033d0bd617a82aea19343248a2860f22a94e669cc8e17038a35e29ccc1c1037635f282dc1c50382416a46cc8d90cd54e2e54c8257142d4e2601f807ca7070bec32f477f8e721dfa9c0c02f08390dd61b38374918316bc460537f879e131c217537d807601f29bdc12702bd4dbe00e936ea6e707f40d75371a4ba1d2a9b7c03308393cbe0f38f2f028d4d7e3a0871ea6b3014c8d682648feb040c3fa42f1848e0bc413f4d73821e0bac19448118c8e35cc1858810a6a30f4c94e534d898a176299fc2f905094ce60ad818ea66b1304276533184f609824bcc55d12f13d9e27b85591ece147a994c6ad0c9a1ba2993c6e10b5a1f9a98bc6471bb1381e27083ed0cce381c2fe5307893e199a97fd1630a5d4a5e10f839f077d498e3ad88368ebf143c2a8463986ce08941df45ff8bd61d5c3af86390bfd35463218d5124c5216e42d83c6a4c70f1417f92629faf3f5c31b524d80c21a1290ec559252d27063079118907707c40d7436390760d8c3d1462383ea493208bc03d022e06ec07d81a30c4601f246bc94d036e4b5401a8353050522d626383cf085922be07e807e913f03ec0ca803d11ad226e2658431022a07bc3d291990291000e07d800289ff045427f853e912f16dc4e048878b6e04f490e4877865a0d12439c4f70a79039e07d820d264e01f2071ceb90d8222bc43986c501ce038c44f85710b9e2f041f1888108160a7c44d48738d921b0444b8873115e22d44438563105e0e4443b52f58ac64d42979c07300da11d2971c70310b5236646c86cea5770cb41c48344a55f1fac9138c8f0c7318e4129829905954a5e8ed9271973e20727e4c5e9106620d441b87eb0f1a1c0c7e45269a64a01f2927c40b1755491e312934aa47302dc97a521b8b624c5a908c5b725e5101e2da84068e13080c3844ead81ee3ab247ec0f511f92f062d48bc0a13b1b0c1b5909ca3fb469400851f180ce4a5a005c067001547b60f3833aa30f1174020807c9af7023c6bd5127887a43462bd8474a18f0c6c18a80eea13b163c36d508d8376127c846500583364d7a7d9c2090bb5333e7d9866c98fb401463e8567199d403616882cf062a0aba7bec0ab1ef93e9e07480eb0cbd3dee04a809b09753bbe04b809b0b4939460ae83a50aa137a60ae8360984729bc53b4bf982a60d825e9c4410caa42ea481c1070179236e2f8840523591df61c58aa68edf493c00846f98d3a1a3c1af4623a4ba1c321c7c6230d41023611688da80531b1c317400d811a00a42db909d0052308c5d584050b6e003404686a5071e220401485b7001a023409e81df1bd2308c762825d1756105c2028037035a00a48e585c887ab141428491ee871f318c37080e5269a126400843578be60974303424f849e0aba014c00d011a308c762825d00520b3433981a98cae0aba014cc23175600a420185b9001a0e3c04688951d8a1bfc352809b1dde3b1412e825f06de1b1c728803703524e141154029984617bc4818bab001a3b1412f841b07a200a401783d5234e09741c7808d0d4a0d5c7d38bcd059a1bfc7778f7b201a31e437c4357984617bc5d5800d1d8a097c20d83d1005200bc1ea91a704ba0f8c1c7808d0d4a1b8c2d685b317f20c5c37f900d0efa4e6c90d87af06ae18fc32a9053031e154c3b78bd28efb18bc362877ca01b0dbc363921b069218ba637c1f123dd308e046800d18de0b44166824117f12f4e5e98c2298df003418b92ff0cd92ede5db8c6e979b4e9c5e64fa7844e318c46d81dd1f0e1b8409a896101d63a940084f7b86de1b240ad855102fa4cfa78ac5f30c0d3b4e1bc838d15112fe61668bcd9e2a0aba47bc6c92575216609a81a68f8f442403146b98d724cc21a0c2cf05a20c5c157421d8f8e2162006c38f23fa003410e855311ee02343528bcd18c60d0434b8bee979b08741c792af17992fde1bc8a18979b3af42b28ac2978b4ca42ac8565182d1c9e8558ff105764362006c8f7043a00342a98c850822491a32cc9970ace) (ReplayFast.packedGroup 6 0x364408d8e8a9b230104353807d0f3a1c340dc81c525ee213c3108dda8f6701047228e6526ea11746be811b823618823cbcdaf11fa35d20a8c6a5063e08ac78b80951b21046e934871a804b1a94351831d0cc619ec0a8942d02360474012836f02ea05f419c87971d1e37bc70d8e450e561cfc8cc87430e223a2c07d86a50d4e11842eb918727a213ca3cbd42d004a05d40a893ed0d4e1a943d980bf003a00cc20f86e5285a1a8c18e802502fa05d42f2844d093a0dbc19c811b02a2044c33187972712355c385871524fe1d0c0a58deb1c12175c27947b382a20094a16817527da1ecc79053ed81fe03ec73247b3863a1a8c012836f067250b40be81750236054408986e50f2e117c9c4870b24fe17946ab814b1c211e5e18e86a3004a0dbc19c942d02fa047408d81511c76509c70687b32711072e708872b1c7d00960a8802501fe3bd2012d42d023637ec0a8831d063e1a9433d8e79007e072c012802b045650cc72984bf00ea044c019801d0d461a9c331818f1dea4fb420f8eeb286a1174385871524fe1d0c3cb84f10a7217542c95433897e198c09a8177046a3be42ea94331de9072ea16811b023a389c352867b1cf205440188317040637ec341868b06be3b9c13f8e9d051608e40e5543ba3321c44a1cd42700f950de923866ca7db054401f84bf00ea00cc00e86a50d4e198c226943700fa1c543a184ed093a4fb2a1bc4d50cd950d6a13938881970ce406580c303de215c785834d1d5d3b563518ed49e5300f401194331e5214ec704543381fe11842788c6500f950be6e4941f9aae008a9efc3431aaf1a8c3538d570aaa15745874d578d4650bc9ef4151863e00746ab8089063a009401583170cda507c32a80ef02a2078c306844d02263d2428c8e110672051c39f87a92866189479884c3086210bc29d83cb1e9e11ac79054338d061a2c34487d906c207ec0bc812aa83f0c7418b831f0cda009401580310d061a2c140851902a620c41b24d579ac2355c012802b16ed355ea0f8d3b063a50c419c831f0226198ca16811b023a34cc69b81eb028e1cfc3a18d56a8631a8c1b78d4e9aaf04d46ab810309e6175c6b2817d1a9d355e019801d0d4a1a9c24e84210176355c2528d2aa85b0c7ca16542f8ab22ce2a16c02500561a2c344918f040207f4095542ba6f213b2730c4a1038a3982906c6a50d4e0b3c6d1920ca853361c4f182ce8a331a8c28c4da3806a00846d14907920e0532a13cf49283f507c22d845d1e9e35a4a12c1851df9507e226941f1c662234a11cf212843016c9e7541f889a1b9435286a7062e3c8420c941f09720b3c1e9841f003e0abaa0fc6e50d4a1a9c20c806109720f4c20f518781fe4e248c38e80a83b34d400580130859506e85590c105163e92a0bc58f2381167e0fe859f2481505628e91690cf21ba2a08cbad04c5503e1c5838d16c150362e7819d01dd25261c083791291502608792df80aa022247cc01b005a4b7a47ac5b3044e1242478c8f10ab2158c47c48f191e2157447a540789c61772a02c4f70ab2147aa01c40b251d3dee2da84111ef5500620589cca5bf0984762459788fa4b7c2cb53ff8136025420484b6a7fb3fd48d4419d8dc2038406e809b012e06729fdc2df23e14fe635f8f98a7ef0254015801b012e050c0ba81dca7eb1a4c34e8628a7e703e425084eca7e306f410753ef8a56107a9f6c42108e1334e3218cd2a7d304dc0aa857103193c162da84111e0a2db2288c0330a224dcc4ae5225a44a3872480c4bd09720f8c23c89009e9b105c7a653e7859e042c05d53e58be609745b653db8d4a4fb223dc6e508f54d261f88e1c911b35a44468f48a3c34e843ca43b987722c3a809c45708ba404a6f8cdf110f5404e9ed8f30911b115c79843b987e22bf214fc02d0132006c04a8da310f5008e14f80231df90a7e2a990131119008e9f291e1053e008c2a9812d0d061a241dc93e703ee154421c9348a7cf0a7c1a1c6a30d4e0d0c58053e38872154207ec0ff01fa3b721dcc02302fe4f8c8f086a31ad23844770803d022a03f41dc53e5853e4f9a9a4c6e5122a044445e9348877301f4385927f0676052c787833907720dba9a4c6830d161a8c6b783bd28a64d229f1c0231dfa05fc6b484611e914016a29862a95a704540a5427584720a2c13a451986de3bf214fd1e10046089c11893e30b761a8c353829f15862b4c56a891f158e14649a9881d200a2a9214fc6a31fba1a9c14f851b27c90a7e353829f27cb2c449aa838b15550a7e34185530d121544352856527ca10f41c0900b053e24b29f2caeb0efa4d529f1c023044e08c45628381124d478601181691df9008e9f191e10aa604b49f281890d46008c0ad83439dbe2c52011d1e10686008c35286a327d2158c9f5cb431356095c51853e98d4a1fe64d08b3104ae289a1a1d1e1025a154c9f281890d4a1fe41a193ea8ff3154c37286a302b63b7c2f28b148687154c37285e5004501be03087f9083d008e9f286a30d4e3214011855308e9008e2a9812d27ca06248f086a30d4e32149f78a9716721ac43528b31084a008c0c8836f00de051458a89a102b210e421e90c716660f1413685e9070e185c9f48342a7df1a8c2a68edea7db0b1c13151e18aa604b49f2818923c21a9c580815b1521478635186a7161e1ac4367881b22d22c448f083911555)) (q (ReplayFast.packedGroup 6 0x363c6fd890f1b9201440bd80891df212442338ef5097a3bac2eb84a5170d0066341868b063a0064040868b0d061a8c18e836f06ca0c7c06541a180e60254372804f1c6605e4233803727460f6425a86f4819701cc04a80ad906219b200cc2c3002a0c740568d691d9a38447a48f3102f2024416e81e70206130c00c8de0815b1a0c345808186c2146200cc11523e1005604080fb1dfa0c74351836f01960d3c1a6833900320b0c00a8025284e4e24385927f24be02b414587331d9902b63538df3032a1cac6df8e1f039e045a040cefd063a1a8c1b780cb069a02b419c80190586005401f8e4d1c920a2c399925f0e160202065c0ad1cd63bf406581711c223bf4065817d1bc203ec00a831d0d463bf41b78339007e50ec0ca40cb80320b0c766801900ea1a8c18e8efd015a0054161836f019606840c486a7004a045c0e78339056208ec0e680fb0395073672b8deb0236385a0e5c0190d460c7477e80ad002a0b0c1b780cb03423c3c00a823b003201d4351831d1dfa02b40c486a7004a045c0e7836f06720ac40e58e0d1c76046e08d872a8397005411d801900ea02b40c486a7004a045c0e7803f0562072c6f387a30ee24c94a1c41cb83d2006403a86a3063a3bf405681890d4e009408b81cf03720dbc19c81cd068e1d3495281ca839b07a400a831d0d463bf41b78339007e17546ab943b0299068619c816306a236dc6e18dcb1b7e03ec16f8856819702b418e86a31dfa0dbc19c80190586005403a86e5025a06241a880cb0bca507a065ce691d923abc07d82dd10ad02b618e86a31dfa0dbc19c80190586025400a80250d061a2c18f83170562198c0ba818302d202b42ea8221044e0684311836528a612fc2698f291c1a032c7858f45022a03fc76481a381224fea0d0cdc31b5e068441d8db2834308ec19c872b0e6e1cf4975922d0f4607c2056cefd0d460c740b4818302ea0dbc19c80190586005418f82b1015a377c6e18daf1aae08ec0d181b9039a36cc39581a10e7a0ddc91681f19b960d3445d8dbe8347245478681e303ea36cc0a68dcb02371cdc97587a2815b3bf4351831d02d2060c1b7833900320b0c00a803f00ca0c7c158941f1d923834048823b022a032c0a3873725d61bcc05689151e1a07d471d87a31e1502b61e486a50d4e02c405b84211e3a0f2c1e68f2d21663cea040d4270101006600a803f04a6009418f831d059e509c0d180ff00fa1c2c93f80191b1e1a8c1b780ad067235c408d818302e235f40ca8d74823702b46b886e51b4a008c6ab85e5044e1a8c1b7833902d2046c6ba872b1af102b6351836f06721b940be816302ea36946ba85e50e2235f200cc1a301fe509c00a803f00fa1c3497b82b1015a188424e84a105820c7418f942705621e740dc81a301fe005401f807d0e1a4bdc31080ad0e1649fc12982cf004a1b9435186a706de0ce400c81f1028605f40b1817500be179472d8f1d1c021c466ab84a383ce05320f8d4270562068c07f80ad0942127400a803f00fa1c3497b86211b9e4d446eb4019837212740e281c1003239849a88e5a8033026435286a70306046c7168e3b0832008c6ab80191ddd046e04c8d7703e23c3408d81b085833bac9a88ef08347509c01286a705620b0425181430042017c6d480f3015a12740d144a383721e746d042c19bb6509c00a8253059e009418f831d056202646d0879d037207140e08e651c6e35dc0f881b11e1a3bd408dc6830d161a8c1b7816906ca16f4a294015a84e005408d8da8819b018421040158946046c00a82c11b460ac40668711094a3c82388c0ff0159033607f86a50d4e018406644a3823600541608da30d4a1a9c15884a3241a01842268421093a3684276c0f30159128ea13811b1b420ac407980ad0236368424e811b002a0b046d181a3a53a3cdc2518f18802b3a2c08d8d810076509c079831d00fa1c543a182b10f3a06e4056849d002a1a94353831f0cc612842528e871d020f4c0d184211d06017c2618dbb09e207042ea8f0d1c35068e039811b059e02645bb8014822f015c0a1402780b61a9435381a2802b0c5c18e801501f603cc72293751af90056a1380150d4a1a9c18b831d0562009c7458f1926ea0b040308da11b46033674b80ac804f005401286a70562046c38880271cb636543ce81b9038a213c6e740278582368c37286a50d4e0ac40308421093a12e401380ad1af9009e352806104ca009c35382c11b46108424e80250562198c6ce884f015a35c401e807d0e2a1d0c2768d91019a35e48c98595022d367615881b90f3a36a26c8c66309da208625f87b383fa0542388c6a71c8a3a046c0879d037207146dd82a380be050a0d1c3d327ad046e1638e90802b0c5c18e82b10cc60f8c02087b302360b1c745845d00fa4c9438a87bd002a36ac7434015858e01f438580151d160b0c73980250d4e198c3a184cf03463a9424e8ea7016a13cc2768143104217542628dbb1c363a5415188d106ee39f20d1c5950b46386c0f286a700fa045c38587111b76005439c8057028606e43fa81a31d1e04640b28dee82370ac418e83170f6601041f180250dca1a9c33184bd023636846c0845d0582368c03e87150e86364426b8dab1b3a124c2ca85a31af207740f28117109e35c26d5c49f266936466d584c5253a13b424f8d9c8237009415894270082) (q (ReplayFast.packedGroup 6 0x1f062058bc70a651ece3478b5e8f4715648624797a42a1dc61f18ea68ea704d4117474586f62ac21aec69d0d1e0d7205ec10b00b202f48bd92ec896312c4924473d8e7a434c15d90a48e7b0afc15b909e8e7708fc4f18263258e2eaa399c4b113a51c4606c827e8de708fc0e546238aba158c61a45cb87a2110a0d4c04108ba06a2160c2f127360b3a12dc28b047200fc0d4825b0e761c4a13ac275007e0b02007c24b0501002e26181e708aa14ec005800f2839002e22a81e70a76002a2cbc4c3089e1f02138c4cf0b46502a003c28d090a001c13845698c3e189c350438f8c3a0e3a279c6c704f618aa26ac333245648f225fc4c505ce4b4a242c28d115d002e005842c885f113c4154421a466020a1ecc1ef03e90f2608182dd039a1d0c39f436389820f342424347879e10ba1a1c6651f2d0b06918807e847701b408780ee83eb024416f92d283970f5c69841b781b602220d4c0ff00fd06863a2856882d3393c0444151a36e02220a6c5a3234902ae05581e0823714c444b8be8822f045c7d78457227d045e22784531f7d032e1bd837f154902b65b48bb681032dd41c88bbe80e729bc5c5404989fa165a012c5b90969005607c84a1098250ac0514001802a00040128d3b010205d40c181691a5e359469980230a76356c0398048810300546a7802580021a8c18e808106de394c01281811da9009618e86a301020dbc0008e5302ce37ec0128dc900da008c29d8eed009307dc0244081804a0004040817f030a36dc1a38e6881030004729808103023be2040c0251b920004729806d0046059c0008e530d061a2c6fd835f0a7607d4776804989a60542012c00102f205cc7294001802a009435186a7063e0c74331800106720dbca18804900a20584044814302f637ec22681b91daa079c77a81030bae1fd43a98743039a13c42798eed098212748598ef080930c74351800106720dbc6e482b10092363c00a9431040a1b943318ef5010237ec0b78ed50bca50ba040c8fd0e3e1d0c38e87390e364a940e2804301ea1a8c1b786a703ce47b446987f50a72175476a859308d211ac2268eed1dd6130c4294049863a1a8c000833906de372400a943100da0814372831f05860b1c719804f1d7639e424880910476507c0248ed502de11a42358dfb02363bd47768eeb00ce079c08a8ee70206130c1e582df24a100061028015063a0ac40008071015a032ca188d611a66040c0f38081030e34bc1a6890f022a06546a98d2b0e6e0b0c16392eb1a8e34fc11d81a30f4612fc3d98d3681030c7400a80cb015a34cc6b094310102000403880250d061a2c18f831702fa0d7c0a681a128520a0408b8035097e11142bd81b6834309eca1b414d8d061a2c056831d002a032ca18808102fa0d7c6998d61000201c4012831f1ab6130c08b942904f6053402e88e2829b000418e8015019650c4a14827b0299045e0f381030d4e02541618117039e351c69b8091023247c417088311ad9032e040817b0002032c0408185015a068417887251bf639e46e482cf1d7608dc0338115032a012471980910e6e11a423586f31dda0f2c77541a18002032c0408185015a01c4341868b063e0c5c1af811b003e013c140814d829a0b3a08dc2050dca0224248857b0cda20c410185ca8197014c0f840ad810200540b780ca8103081437285e5023602040568161285e3be2056c2050dca179408d808100020094341868b0d4e0c7c18e818b00a2050c0f88db503420b0c0e780ad06be3b5477a8ebb1c4e3b9c2eb837716c102b603880ac834307c4a1482cf048e05360d4866c81030814040818e823700041028015004a1b9435286830d461a2418e836f06a20d340a68d331aca06246a993c71a7e046ca14827b0bca50dc6ab85510685046e35382b10586045c6a381cf0476046c69b414d82f2000418e86a306de0d440e58daf03ce0d346e58ddf00e2081401286830d120c7c6ed82c10a7215440a684d30e6e4a940a892eb24ba1d340fe87f51b6606f408c8d710586013c0d08dc3046e0d8a0e5c1790d460c74000836f069a0d44038820505620d1c70681cb1e16079c08a819505860b1c39b8ec91d1e4bac11d87a31c763d14081882103450d1e011853905831b942f293de8033135400c41f18d4a08a200cd2470c4a00d40db4001802a1a0c34586a3063a0ac40008d431d3a0dbc0bc816d06ca36fc6f9890f1b0a1c243364001802a000400c8081019705c46a74081802a08146b293cd1a9e058ca0f8d2e803300040b0816d1b920814000816f279a05b4a0f8ef880030ac400c81f1000202040c28dfb121e05ec0c28dc8810306146c7400183e2020400c8025063a0ac433182c10002032c1a38d991c06243c6e94347820607343de87bb254a4bdc3cb82dd83ce14ec0a640018d4e05e402881430372363c6fd8eed1dea079c2eb800111a50b06341868b1daa072c0bc836083e3020400c80150d061a2c18e82b10cc650c46998d5b1a560d840f380f5121e34bc0be8d650a76053439f87431ac2073626185d708aa13c2040c019002a1b94341868b0d461a9c18f831d056201cc040836f06ca07346998d2b121e34bc9fb80ac839b00640408179030a0ac40e582050dca1794a0f8de083973694706890f1bbd032e6d08ddb121e3822040c205002a1b94341868b063e0c7415883612862) (ReplayFast.packedGroup 6 0x2f0c58584f7243a4bd40cfc53d033e1ea42cb44dd885e2b9426e92ab159d13762178ae5052a2d3c2c5807d0a72172459a83ad0af220cc41c87c50eee147c27184dd15f115e65a98fd126762d1c5bc836b249513761d6858b166a137458585551916176c7d9812d040a24c4117918c8a3f162c29c85c9166a137458585550bb113761fa8f24885f0a545a7858b00fa14e42e48b3516a6156c8f48b51057a2b3c21788390eee1dcc7d98b0b12621414908442f8a7235b45a942bd8b162cd4272836d057a20e47e88ded168d0af62c58b350ab61eaa14ac58b00fa2cd45a98295057a2d442ae87c687eb141444342bd8b162cd47cc86d918624704572836d153a154c2c48acf1616490c3b98838852b162c03e8b53166a1a3c14a8b0b0aaa0af45a886bf168e0fd4572842b1b6e46fa1facc31153a2d4c9558acf2486269c41a826d0f0a4aec55b42bd8b162cd42aa86631146229c4bc921d1dca018c97a83e3103a209417381e9235a1f143bb8773167e1e8c2ec934d26050a56348858b16a62cd414a8ae50ab60af44989211156e2d444bc838707160e4456788df15390af63e38b511a0e3c7a14ac58b0a7217242d48691166a161c5d18bc10f0e0ff494e85a503fa1744269847502f21b7c5a8855d224101f62c58b3516a62c6c03e91c516a20a542b18b0b239624c41c08473159e18fc4c48d1e852b0a545678b53105e0e2c55b429580fa09664d98d1e80fb2c6c03e8b3f052a2d445a78b530b162cd445288a904b22d1c32380630aa6159c2b18ae516162e242058137027e27d48d64259852a2d4436282bd0bde383c12c8628857b2d3c2c58b35087a3fb214acb4f16a60a545a38fd110721ddc6e0858b166a154c2bc91df15c90a5636082950a86470214ac5ef1c1e3f1c12cc2f90f5901f658d8b4f04b22d1c4d3807d1a45094613d825080fb2d3c2c58b3516a62d8c57282bd09c62be403e84d70f5a3c041778d1f118a3b2a03ec58b166a2d3c5a98b6315ca0af42718af909ba13a445188a7085e0a6c5a8882f00c6476c68f864b0cca207441188250f8a2e849b5877707c60fa41fa85db1d4e07a449892d3038e4c9428f807d09f60a5414b823924a110be21e858b166a154c2b18b5124963f1c893816d1d850af62c58b350d8a0af42a9856316a22ef49258acf06d62ec454e42bd8b162cd490b829b16a109662c58b3516a63f4432388290bd24e9c3098833106a20dc26e87eb0f1a1c0c64785fd0c2a19a4026842f04721e8437d82bd04b1162e2c5885b0b7a2d449898f248b1716f45a88d03169e1aa436186c10d7e2a745a98b1b168e3f4432388350f1a162c572842b233d162e6818b4f0b7a2d445a986bf168e3f4441a878d0c8e118c360858f16361b0c54e86a90b16269c136861920a214ec8ad4bb18f9e0c2c5d8883690b716f46828b509053191c7e48fd08b1f163c2d982011ba6048c414822703b5163e79285bd16a2340c5a7858f06da370c1188b4716a6191c7e888370e06216a6e9c5bd213a2d4249cc583112d16f62de8b528b7f24e436745bd914a22a49a99355103a0e1c3ea8ab707162b3c763822d078a0dec1b98a2d0b7a431c2e185bf1ba516f62e085bd1ba72c6c8e68b289b9f1c0425a4dcb8aca1e9a6e1c6bf177936fe2f492e49b6f0f8c1f791ad167d348e58591cb1d95340e3368d0316a218fc6918db70aa6370a691c4d71a062d442d785b30b62169c2ef85e1161624c457c8b2909f236fc58d85591a4620743e287d5235250148b0908d0b31370e0318b529b7f229445485c30cea46ec7924db78bca08c41138f249a0715d458d8db70b02162c5858ae51b6619b45a9863f1a061f0c7b491ab1fea2cfa681c6b51a0536de3878db38cda34a626b8cce9a4f159472e4d23a3b62d4a45dc8bb2291347e9c78a2c9a3b347468f864d1a49347632186471a3916ae6918d290c82349a25dc5ab091e100c25d4daf8d8a154213bc4cb0c1e09da6d2c5ed0c9a18526d1c1e9105d367609283369b3310248d646138bd23f449318612901b190c4068e1c96ef2ddc33a4d958b6a14ba6c8c05f27dd363e2f79222801f0d7c1b082f7001d35f61968816901f203c6bcc78d25c90fde02383f726be02926bbc36b1b2535d61ae862a9ae315747724d6d96362b3c55b838b2675356e13193bd04c9354e8e2836e9a8f135c9b2420f83ce083a4ebc69d066a0ccc95144d98ace136490b49cf8812182a4d7c4cf135d1c8639089cf13ad350e1ed84429a6f00c401a8ed116b6107a698cae11a5f2b5c4e8c3f115b1273e4e7872107d62742390c721139d323625e85ab281612da46fc36711bd31c606980dd0469103621a86c90a061a9c206846714de12249f48ce7049600da0d8c11d036130d608480bb80ae02ea5f4c3db088d065e2bd8196978f31c46468cb285132f1c1448f73051641d2144c28f05123dc25e3d0711ede0a348374bb789c6199a1f0c3e109312e2e86790b505163f1236dc5910d861b6a5bac6cf27260a4a5b9c3f10bf91d9e3b38dcc96d317d49854a77869209ec9d293bf14ee072a5b0c43d1c1d26be1e9940a8e7b16bc2f246118136133c30842b38e7a3fac7f082b31fcd2456348869f06bd22ee08b845d1f6d215e9c18f5690a711f44d788988de701c4379483b8a0a1aac5d185350aa60f8c912482b8a063ce2410c57116e5)))) (q (q (ReplayFast.packedGroup 6 0x44c48ad84c301220ecc33284bf25364b3415882b70f6e1ccc7fe41078206079c03385d700164374894914f01220ecc26292451db1033e0f3808b08d6119c11f902b22ae452c08a853b019e0bc49cd827f21c643f416982f90122040469a84cb22b1033e2268467229611ac8ab853b011640ac9cf873f0f5222d48a88f4b040a0514029806d018b08fc342833503e209940c5860308120d4c35085132491022e0458179223d022e045811d022634745b881e713860ce42358467089a08fc0298147254a1d34062914d20d2175c3fa81e503723fdc08380bb08120992062c11303ce0ce40a3873f0f52040c08e833500a608fc26180c50c1a10c429d8f51024103166c3905d0b1d022e036823f249a2dc44e183391a3a11ac233844d00a6340c04b80df1afe1834045914b22a2131c16e408b818a022c04b817916e2270c19c8d1d08d6119c08181192231031606f8d7f0c1a037404a8099012e2dc44e183391a3a11ac233844d019e0b748a580c50562235216ec7b70f4a466416e872b20d91ede21883470a76454a062c0c521ba3fdc8a2906905be12840de91290f6e02a208cc1e70986002c8f8811920d92f0e68f90f682430484636826496e305840bc9040938734740b9846b08ce113411f825304d201d403682f1273609fc902891302c233c416982f902f20efc925819713864144826904920862f0c81e903b098a040c332806b03d202449d849c3a2322dc468f89c30a76448268fd0fd001643fa5b8d12f001644c24e1c3b3138631245b88b749a3b05cc0bc907e9a07217c1324cb1996208a216cd01f205a40ac811901905b2002a114c053045132c63d78467175530d684990870c1e41da42bc85700210a8e42782a30c1125f6356897c97df016413247ad86fa24d2186c3b3061910862108148807b01fc3d6803d1f9501c60388037050209fc2898c6c871f13449a58e3d0a260e3a5f4c49f0c6d2f368b2916b20a9298e88d8ff121b2444c855884b14c52f0e82785d72099296e2b2856314b501a6033806920711c463888088977b01b400e808501de09f419b4bb1a006146c8224a3384ae28ca5d0d123138243025cbcb210ab22c421a1c4c5068516ae68e85aa97132b941ab885e858b12e416284b496f7350c31941a7866a069a453c3d1114d2de628185710a5e47e43d54b6989c619aa585c57b02b6062c58580310a1e047c0cb936c96c704340d94b518af606225a3c01b27012cfe1b7818a966b2ca40c443a7874e0bb48584ae595ca46b2594c0330042050a58dc69d0d3605740954b0b82b6062c99c805102852be61d28ec295cb27d412f860a959f0d5c95141a183421cfa3bfc0df02b615dc3b98ddd139a1eac0ba83d10efd2a7606f877f94de2a72186c1e902020c343bf8214956f469c1514a9d8d9249ac03947fb81e61fea4e6c50317dd262691f8abc926303d405348ff8d3a003a45dd10721ce199488648a98d3a0cd495148a78696154217ac69d0d261a6434f8d8327560bd431548a5a6e61692451c391267513f6556837d124d136e35784fd09b5221e35886ab172d21de27284e1196116f609b813f006d07960f285bc90b71acc6d241978d8a065a005c1030015073608181cc8a231ad4374448f891e1442109c1e704250d8e24f836289d31a1c27446db86d61b6a41cc6c516d10546087815084d74964135482f81e64df23e3c31d05951eb601d939c8f5715c49e2478786ce4a5a3c2c56d1711192e365864a83a7074c61a47738a064ed20fcc1f924411bee1208bcc8d870cd49b146b98dc2388a325c6ab0d7119262d884908c3316b49a24615866648f2309c7010971178e02e91d88b7b03d49f8459785d635aa2c7c28305020ce416991f0817b0b1c05e458b8b62179213bc2e504ed116634888fe822f162c08b845908aa11447d6458b8b16163c22f845b1f69163e89a84611f55162e45d91368a3f3aa488a44e98d1e1a7434a8be88733050409c8546870b0bdc142434587e2158c85f42bd8b0e2dea14ac3b51ee909667d186d280fb01f49c3420d8f0a0d120cfc5b7239d01f62c58b3500fa2c6c14a858b166a01f458d8b53033e2d4412c882f041a2a741cb8391169e018c35a86cd104a1ddc324864b0b1e0eb445188a7242e47a42ed84e915ca1de468f82b10a3e0e140e385871ece2c2a106c259169e2d4c0cf8b510b162cd403e8b1b00c61ad436688250eee1924325882f075a228c4538339242e176c2748da30ef2178c3a493d5041a0e620cfc07d16362d4c12c8b4f057a067a2c7c07d16361abc2c58b350aba2ca42c78af90d9a207441287d50eee45848e685db08f2347c0df8ca91261163e2c58b3504b22d3c271858e841b0df4106458f8b162cd403e8b1b0af315749e0407d9d4201f45a8453d8d7621da27fc3210ce913762db89cc885f06e476542a58d7e3f647078ec505f22922098c4f70d5e158c36892f5103a206c41287c50f9a1ddca0291a90a7e13fc2ec804b03ce04c40818731054901f65a986ab00f90a562ae855b16a2067e9558ae480fb162c03e85390b922cd45a988a3114e0a545a7842f15ca13745a8855d12f23b94031881b104a1924323864b0f9a1ddc28f8587161613dc90e92f5033e176228fc58b166a157477288250eee17642c58b350aba3b9440d87cd00c6192c323864912f2228c45384e315f2) (q (ReplayFast.packedGroup 6 0x12c812912b2276422428d83b30202068c61f404b8a76052c39b873f0e6a1ea445a804b224a42141d981011892068e3118f2e80970f2c02590290b46411a068c121067608fc0ab934b1b0e244c029828104ca0b4c06f833926d2109c15b8145002a07c4129826900ea01b429c826105620d4c21286db05aa4d64572822902fe179c58d8113029a052c39b8e890346456484991332202175c1d980d0834716ac1b183470cca423c8a8912f21c6040426481a2868f0d1c5a487650d5a1d3c30b4363a1a643f487d90f10c6a0d8a1a9c6c90aa23b0c34b869f05b904861a9838f02ae244c029823f0502099413085391b0e037c19c9369084e0adc00a806d15ca044c0a592a522ae1314090438f82ae08fc9a5915a86a708fc0ab891300a60a040769369056e051400a81f105aa4d6434a88d708d90d1e1498a08867708fc0ab891326d2109c86b4305860a0c2c542430d8d5e221a053c4c1094213ac9bc80a685f3458c29a42dd91ee308a15bc015047e0adc0a3823f00a601b4489828102a6099406f89f526b10ade00a823f02ae244c9b482b702f20b5215bc15712261b6c11f934b26d2109c15b801504a609a403a82d502fe0d9c0c293590d3614cc82882dd206a410c1d9903c85bb411480182dd1876146c82742dd85f20b74635864118cd0be64e3864113890b763568b7485b316ac32582d905ba2d5c3268b4e85bb2dd4323864114210b665ba89a485ab1be49ac42b7802a08fc0a38229847e07ae213934b0ce507967619358832b16f429940d1820207a4186821505261d443b580d1104e0e6c9a9894a8097146c02583fa82cf065c286900882af005411f814780a609942f79358820f010c0e28944819f15642b189ec818b08fc3d782648117130c26284c1228d01c6509898d0612272200ac0c5002a41340b6911e802b014c11f82652756041c00a807101c23d1a038c3ff020e0be4524823f2696187400a808b08ce0314067805303e201b4454885f00e234e4093801116f901c642f83ff2696187430682f9098601ac2268e13209640f481d8f8f00e2024c1a3810505aa4b3496981e30233135c2e94107802a022c062846b00a607c411f806d0ce6041c6588d8705024da406f80ed277e099436d86030816217c7c78153209e412c81e9051207618d43328d2519ee15646704107802a08fc178827f1226037c07480ed08ce014c036826104ca180c1ff840910be42ec16686f51caa174a045c23f00a6121c083827f01da09941e9808a820f0f4c11f805319620a0407682650117102424a4015847e014c03689e327360bac1328cb107fe102400a819509a2504a00ac05308d603140a381572736022c11f8265081610241ff873b0562278c658861d0db60b1c175846703e201b400a86630f2204641de82310776059c3b789151f9e412c5be8daf094223c44754015889a01b40f281670ede400c7e7904b020e010c81981c1002907962268e6d202a3f7c84581070086416c00a4157a122059c8274147a736022c029823f04ca10241ff873b0562278c658860d058e1134233846b018a033c2618205020604643318655092a051c0e684f1209e17540ad81570ba1051e22687bd0f764b3497b8347204e23f47fc4119a7360bac3c883671e5634e41e140cfa09205b488c40c5811611ac233844d047e031406782f1273609fc902891305f20464843817f223104663068067028e130c0f281eb0a7610c49668229202e406408c901e84530cec840817f221507ae848817f22410796261873f254a1ea4090853b0861051e8159157225e456429d889a819f022c2358467089a014c0f8823f00da0ce4067902b22ae452c7a5853b15a6099439f83ff08121ea445a915101361a14454838f0f5e3a6c14040cf867211ac233844d047e014c03680cf084e361c14093692696037c076826507fe102442f84950226051c8a790f721ba44a42628105034707bc0d1414783ca052c0a3853b03de44c20f2c4c300ce1cfc95287a9024214ec45a90e121f60464896412180ce43fc8729131023304141ec40cf818a11ac226806d0c1a09f406784c302321cfc3d48121086214ec848810d0c210466658861d0672022c235805303e208fc036872b04ca0464569853b1ea2041c83641199bc6041c80740cf9962187413e860d06720314045846b08ce113402981f1047e01b47999087204604340bf826507fe1024067810720d206540f5872b0e7e1d0c3d49145098204620cac09b09a2124c454807082330454036914509ae04640fb896503ca03e47fb41198e124e0c7fb866327e5041e1ff809710be04a45be40cf8d8e051404c88a910620d7a062d3ab089a119c23580cf02320ce41028145011608fc02981071afe183465880c504ca062c1b383ff08124e943c886630caa12540ca902d0792408a0cac10303ce04540ca919b03c90316226846708d6033c08c81071afe32c430683390206079c10281450116014c036822907fe10240c593a505b204540ca873f0f52079406284d10dc2124a0f2c12121ba44a48a284c10345048626187b6820f1134233846b019e046419c810303ce08140a2808b00a601b407682d305f20bdc17593bf17860b640628107022a454c8a690e52262131c0d141198206079c033823f05e24e6c13f92051226036416982f90c1a2f0c083914d21ca) (ReplayFast.packedGroup 6 0xde4555401980321f6229bc5b50a0e153c2de84130a6d17d62fb85f4929b17440fe85a4929716dc34d83990a6117d634d85f50b7a14c2314c2cb17de0b322a4c69b0a9218a23b9c001189915ae3b9856b083a27321a9c15d06a5251636382ed05de35d247bc33517f1235e2c68c0291ab09ec01448cd873e03ba45ac55d00c51e56286879491530bfc64f489b87e24852443c56b13991ec697480c70f610cee05b85b903b90c7e18f80b7067522065538aeb151a0e449aa44298c8610a2249c5b90925217e6c182ac8a1303648c2433b8b6e2e8c298850917f50c7e2db8ba30a6214dc2848507083a0cec02d831e86770cec20e483d9a0208ba418d28715bd209e085832890431a6c34f8b7a901307ec93c47f78b6e24e409e82270b42076a123c92107062872071c0e3048d0be607182f886a7038c1a942dd81c60b720cac0e30329059e07181668eff038c3bf45e381c6178a2cbc0e30b2d16f607185bc8feb038c5c447f181c62a723e0c0e3159d0e6607183988f7b038c5bb440d81c610323dbc0e313ad1ea60718d368a8f038c2a3479581c64c223c4c0e32379072e07181ca8ecb038c5be475181c627d239fc0e328191cee07188cc8e6b038c97f473381c6431a395c0e320a51a1607186848e23038c641470981c629ba36dc0e316b519de071885e8c4f038c6b5461f81c6350230ec0e31add08ae071822a8c23038c4b2459d81c620c22c7c0e3237515a6071918e81df038c077403781c600da2a7c0e322c5149e23e913c8a2b489c3fb451392922afa278cc130f46305a275c29905fe2312266c3f1068a19dc33c87f10bf9132641192e3078912fe9048a06892702dc91c81df08f21672246caa706f62872243c0b7059d10a638193c90cd11006640931119310c3e250830e86830fc460a431f98de078218bc4011b29034607180b707a60c5c18f85b9045e077c0688ca9091a0d040188c6e85d3044417443c990121b32071c0e31101081e10391f0842f09b421440e38792038a108c30711b1030e10b80c3042110c62d48b9c884b41cc7bc828b20ed0fee35686410b7d0f6631f8bcc87a702dc16840e381c63ae42bd8e6e87931634979439b8bd24a621c7c6410ccd0d8e1478f88868f17a42fe433b80be4a9a16cd1a114510b5626f83ed09590b2634e86930d321a7c31792cb27e90ade15b8bc909c62f4215bc4df09ca2f62143c5b70a6d09fe320824b97d2199a124c5870f81091e35393410a4e178a119ca79117e28e2114c5f3047e181a0dbca6714e6156453441b58ac628820a5c4a10f2901b603686250cd9034604b8f4080e734c458383eb15e901b6068814b04fa01cc0878d73064e022400d8051036a134c0c0806d218e0e7c1e141b581a201b42698443218e056c10f818a8347169c2d7851480e7012c0d180731c661c0425b862501a206d42968a62836b38cc02582d08347012c039862501a238cc22081a305a214b20d1c2c9191a42cc53141699fe2071483f414b81a205440a583c101a2054417b827f003e022408683c6829705440a58e3300960bc403980d108860acc16481690e2201448748543203a444c5bf91210a36260c5284169809601cc068814b08861464312815102d238cc17882c90c4e092c28591a5096e298a0b4c23326ed052e07680db02d103460688549100904866898c9319a1034609080d1003e006c0a584cd0e024694a0985690b8e2ef20a5c12101a2007c941801d0022052c2b4415783c216b4629414b86920cda090c0d1003a38cc0bf8179009601cc94786e503c204840a582cf036a37849cc84af1d21052e71982f106ce14b402582d1000235ca090c6e5114a12f485940d1830a05e4036808901a6036c221853901a200c42878711250629bc9bb814a81a301cc0c281790112036c2218539021e035c0698e3302fe012c03680370492091c06881210dc2052e2b48de100463d3a090c2c90c4a4a3c8d281450ad21b9441e8120828b08cc008412183b237849cc8023095e3a3a068c549088501ce025805508ce0f44039808901b605e40c2844501a2110a039c3d108ce01540368073028a048413d808901a6054c01b41218096015423383d100e6051406293cf0242110c0b0816f01d6057c092937b028f14c437185688243119c0a88073028a0154025806d088204820a2c46700aa4f3c1e8804b00da4c84222854f0a960384076816102b60a1c69b824b0dc62082039c46707a20e94233807302a20154025806d036e04861e880c50c4e18949e784430a0615c406881370242092c01b86850132025416482b3109621b2090c233277d03460628ebf1d8a1072062cec5083d01ce02a846701120f44233878900aa01b40698a6f23fe0d7a025c06d00a608fc0f8801501121c4406980d901b635fc363804b0c3e051c1e880370886054c53b91ff00e5012e02980150112012c37f80db1e8d012e11f8053002a1c4404480d9018a35fa00ac04b02f20adc0a28015047e055c489936905a9012e15b8145002a08fc0ab891326d2012c0c282d48097012c068823f02ae4d2c489842704a609a403a86db0cde0b62025c0d102420cec11f81572696244c029828104ca17ec07680df06724da421382b7028a005422681f100da1b6c16a817f129a4d6434d869513ea14cc46b81130256012c80d90f321f2146c29d8b008097))) (q (ReplayFast.packedGroup 6 0xfac67b48178f8a13dc8d488171fc920ee0d98f8c902f179c67888168c4716cc11386cb0b1a20ec6374605857a2b0a278c3911ec50af62d98227027a160c15e81db050e048c20b92770c0912a635886cf103a1f543f5826f044e12a4311885d127213c411780ca89e32f143e284f111b924e613785b3044e188c42e81db02461b2c2c68b3e90bb1ac4367881d0f8a20ee09694051589188e13786b10d9e20743f587d5158612a62d98227127204f42c1885d09ea076c143819307c638742cc8c4a84df20ec254862315862b1435886cd103a1f148d483e3175613dc5668cf104dd20f63a887c0907712a441d883c91bb30e46228c1d24c230b2278c7c50fd6237467084f091bb309c4348c14907b1ac431186cd103a30dc6218c5709ee17ac6be8bbe90771ac4254883b0c46032c366881d244e150405b8c39188a13dc4e5483b8952188c64c86b10d9a20743e28d0289531ac4254915f1fb649941f183f50fd61f5470e88dc895304f435886cb0d9a20743ea883d17460a1c1f1922511ba20ec006841109522b2241dc6b10d9a20743ea813d107a2e8c14383e3244a237441d8c5691bb4b8453c8c2d188a2264625483d8b0e1ac4365883b183620f446e800d185631641e4864318b923762db84111d6e47ea41ecc1b1a82315a41dc5b70d4e1b2c41d800d0952104446e8e2a90771ac436688250eee04f441d88811a8220f496c483b8d621b344128777103a1f542db813d107635049178c2c9077305c60e8c13184a20ec44c8c189a873adc06544a98d621b344128777103a1e0c6a184a923d230ba254c5b7027a4d1c954820503c2027425684a907c611f42188ac69a87308464d8c129a831ac4366881d0fd616dc90a886907c6032c75b8ac09a730e0449547db889a1f6a69bd059001934c658284e515b10ba61e982e9090d34961c089088273050409c875084b73e9412d911e9a4717b46be4d1fa4862d1268ecaab097e2aa268ccadf10d22bca26ece1d07c61ac468c84dd15922b041a28ac29a3338645604d0f932a095c50d4d03958a2b043d18ac299ef13842564c49989241545ab4cf1865a2a92534c641176d25f643490de867b13dc358833c92eb2c1c5348ad88a8345d42f5922509d7094c1f1863c867b17b4137842b0c2e0cf42a043fb92fa13ac1fd44db8856136a217c42f12e933ae2c18c0293db17bc4f6494585d625122a4c6c50a9113362b184cc89b7157426d42f58d160bd2414c6b310511ea601687a89637113480944f38bee13ca0fdc1fb248129760198e5481cb1b8c07247198be22c6a027c04f25ad03261688719059d013e00e80c90dc61b84027805117f50d0e16d83428f53007c3d4400785ae001a13ac28b04e9046e1ea811a92db25b452e4a698bd638746e6886927760f8c1298aed0c7b121c31e923894b7357c03e4a5995f62b045478bcd15fd25b652c8a5b0ace29a24b5c96d0ac615744b54ce1a77619e447040b5816a017c25e4cd1a6a610a441141218d960482666c58d044e16cc6374cb1a71a46a4589494b94420dec5554691912e49944a5869108ce18ba249c3e30925327e1bc8ab89933278c5654c8d8c8614425e6c6431799320e5b09293065d320603e8acd25422d32637cb3f0246076a624cf0300f90cae163832a8c9308c43244b89971231244854c679342158c4cd4b0388fa2c0a624c37b123930fe2b18559162930ee4848c2386fa264a5fccceb0a392fde3218d1897d310f41ab85ef252a2d825f0cb310ac62c1a5efd0651599281e50387c685931a2c164498da2f226325eec37b156525464a8891706fa292a4a8c38306f625425ecccdf0ac6343a5e8d19516112f2648483831301284602c8a1097870e0c527439387262af25deca8906f6285a5d6cc3307122f725cfc159032d18b6339939b0c592e76559837b1451032e0658bf714352e261c1837d14312df62c38bc096c31b145b04b7b940e0b2a084c109059916962d28ba296ef17bc92a4a2f945e0dec55c4b67947e0dec5b34b759f4e0eaa5b8d38d16552d6e3658c84969f30e42b28c1c82ef05dc0be83c29637100c8d649839b0e260a57cc05900ba0782572c72b03c12b4e2f78e0f07a2495a504c50f14112b3e515837b15692ab6205860a954f03a454ec0d7064d298e06c894e9307298c14040cf819e260a00ac0150c1104862b381208033006423a45738ae64a42542c751235929e6205926494ef19dc2384a738af64f8a537cac514cf0de45564a6385d60b2a528cbdf0aba2f82524c13526ad195e363865704fa18aa51cc4670096383a311c6231886156461b4971a68206324b6c97112d9284605c92ed26b528263648e50940f445c16649f58d92140c29842298d3a08a21afc69d06bd08a63478228896f323485084b68db7182c20186da86bf2eb4303422986c208a41af476391b610443b191ad0be616f2415c571105527b62f88af8845308a49b4423581b603ac11a49e386f22aca1fec3fd0e21169e2d386e693c308ac33a49df89ae19b24ebc3671bfd12461188490914b29fc1bd8c048437086c1e1473d8b0608c439e45a58a0a16a4452811d0b4927364c9837b1301272606b92c48a631a9c35086e30a6109ae767826a938f1a9c2a78764802b005423849c5973e20ca4e1c3e3235105ae0c1816b06c126369868ccc9307277c2ae89e092cb) (q (ReplayFast.packedGroup 6 0x10c051911c8087028c1588043002e437c026838106f234e442285670ac625244268199125a1e1409b87f483331ac4367881d244e1fac42085fb0bd648546e683e907e60f9c15b404d8146437c02180170d962b242b385630a2621340268acb0a420dbc563847d257a446a026c0a300862b242b1884d0aa61ac4367881d1e6a48541f18bc121be0f9c3f58dcd009a0ac491387d5123e21f4563847d04b614040cc916e8147010c00b91cb01460de455585631561028e02180170662158c5644043819609fc1709165104a1ddc40e87c50f06005c15886cb070234e486f83d906de144c26f9347041644842b8884d07d63e14256851d0086028c27d881287d315c43588bc107c6485479342b7925211f497d825a84ff0fa4170916510461d6c00b86b10a6e09fc5798afb0a824a245f4897c84ff14dc17086b1056e14dc30282e107d2459440d916910461d6c40e87c5002e1ac45f4910f0d024e3413f8c488d032c9c4cf92e7165514de30282e106f20fa400b9165103a1f14365853707b22aa43408b230f4e2b7a340caaf094e3af2302c2e1002e472c4b243e985c2005c8e586cb06de18141f486810fba2bd2340c6b1097e278a302c6cb06de472c8b2881d244e1fac358897507d315ec89042e181961ac436688250eee0b8486f83e90a2648bc56443e987d2005a290c5a92801137601d863085c31ac4366881d0f8a206c1708017066233c48878ac709f24e3434085ed159a2fa475e83eb15810fa636583d98af6479219ec7f500190cc68e58ac285c3032c00b86b105c20cc4565884d097e437a198cc990d621b3440e87eb09b90b86158801723961ac486f86cd1e4e207491287eb07c618145be86b1244a0f9c8ba804d0d9a207491385eb1036247c1be887d158e11f412d850106621a0212dc97f263e25dc1708a5283c307842b2855f1601078656d855915b1005e12d801703c20cf41f483d9070221342ac892687b30cf449c85590aca23d456d433d91ba0cf44188a7910b90cf62b3855f16290a1e113858a84b7078476d825b002e07843658295050e49ec5e691e2850f078400b828704b60cf4365829507b2089c11788c3025a04d409d8751107a13dc7fd8520907b2c745e68b20902f1ac4367881b22d231241fd8c8087b32c345e68b10867b096c143801703c20f64365833d06de205a19ec83d0d621b3c40e87c5124a2bbc9fe833c924b0e044939261124120f61c0892487b3096c14386b103c21b3c40e87c507b220f494092b1190e49848d1483d8d621b2c666812d0d9e20743e29281280a321a1ecc1e1002e0a1c12d89cb0d621b3c40e87c50d96296441e83d9179a2c84575926116210f6658e83d9161920f64618ccd026a04ec41e49cb8d960a5647a800c84b7005c0f0825b052a272c35886cf10461d6c7ad8381125615042728921200224bc973890893970a54143801701961b2c1b7905921e918b65828d310a810f669308ae6852b096c14380170d620784367881d0f8a0a541ec91a907c62eac35882950d9e20743e283d923520de455c86b10d9e208c3ad897d04ff09fc2f6862c92fb2bdc973899884ff1b3c4118703103a489c13f862d92fa2cca1eccb1515de25f458e4295960a2bb44be8b0c84b70a1c36580cb2432005c14a81e10d960ac41ab836f2242096c4e58bab08ca3d641ec862c93971b2c1b782831a4a371c805425b889a17ec76290ab0c160a0c235825b21810a5600b86cb052a0f860068d99139e17cc66a8d3704c10cf635886cf10361f34411875b15da2bbc56b833d15ed0a5600b81e1050e14dc365837906de2aa435886cf103a1f145338253052a0f8c92489ca852b1ac4367882326d62eac88991ad07c2446c24f847d16462c9c4cf829522b9299e305843307c6272e88d8cb1160514de36585ad14ba0034065819d0fe90a1e0f08017050e0fa615e8eda850f005c35881e1050e0fa44e58381223a34e47ad85370a8213942c3892093970fa420885b51a850fa635883e91eb634e486f897d89c615021f4c6b114f20ade1bc8c9f15620adc2a04287802e0784365828707021ac4367881b22d2249c9218936850f29e4006401783c20a1c1f48017162e156458340178d621b3c40e92270fd617ac90a917712fe0f8c026825312fa15645b98aef002e18f4940497d8d6217ac8bb9215009a1b3c40e922712fe005c49ccb010abe2b6447a88dd987e2c042ae8b048fbb1ac444093bb12c90fa614381e107d23c9c35886cf103a489c2f5922522ea25fc02680178d621b3c40e87c510360e044268841002e249a1f4c7dd1931005e27b83e9280a005c34047dd850e1ac40f086cf103a45d4129922507c6489c2f58379019618f468e4541852a2362143c0cb03c2150476d85530d621b3c40d9169027a0a1c1f192150fb915060f085410fee3b6a2a0c1e11db61ac4367881b22d215043eecd1f162d150635886cf103645a440e92270fd6150491283e314ce49947158d1909ea490c3ee91b3089e2baa42ec3811a721574493426f84de2b4229bcf7b27ca14dc79c483b8c8637da40bc58d2241188e1f1860a83c3078476046058a2625f479344a9838e501a137c99525ce2b320f0c26f0d621b3c40e87c509521814311885d0b66089c0ed81e10d96003415e8bc50196048c04e87830d621b2c11780ab1076205c60b8c471852) (ReplayFast.packedGroup 6 0x11fc35886cf104a1ddc40e8783050e2b9c46381c9280d0a1e30583e30d9e20743c1828709be072223fc89b0cb22e247718adf12563b1418987c7063a2ccc71982f104da0d8c23f89fd0ae214a458a8609085613a4738492b95e62cdc46389119222249617f891f85a20b2c71982f114d9196644d86591342265c4cc84df242e26b2474ca1d0ace289a463c4e125122b7a461cb37144e2bcc27092b691371cf4771487d95d6138457f4877966e159c573485d95e6159c56b4851848e159c495884d8706289a422cae30ace2cca420cb230ace2b72333c383143d0f2633383c910ee13949c68caa907f20fc2b392868ff747843fd483f962a157c56f434f8d921a842a8834f002102ee40780bb01b20aba41ed00d14c60aba41bc817148120c62b2938c905720ac5e1895690570dec1be8918860b22fc51b4071860a01c2308d1890c22162a40cc57116fd0c161828c6b060a20622fcc2450bf10cae02c832a8c7717b4415419b833618ea196c32d12a520ae320847d09c63f5a40cc30714a91456463851525cd205e6f2919d25cd1f764df89b9137a26ec53489b4819f033c50289ef0aaa279a328c3070b7d14de7ca86510a6d10063ee840083a7074c2f244b3a71a32b21ebc3d709650e2652885590ac62faa040c389281e0202409d20b0c9a4abc419438b87160e441c68bb887172d741c58b6e87b70f6c8cb92d48dd7204c7dd8fbc87132ff462e83891751083635b86eb041a20d2409cce51ed6338a407d3e705951f763ee8cd707d60fbc65c47dd87da0fbc6574635996e18d22d3c6e10b4d1f3e9378fd11a16158c66d47978c822fda15ac2b5216d1e5602891828ee30f6c2a845fd8dc61b8400893bf0bf91d3e428871c8dd3035c1d542c9887e0b222a0d1530a82439236bc2eb1c711a067c18795006d194622e845721d9117e328868108be116c7e046819f6211848a0467d8066107a329c9ed0c1119468a1915708ba3f0a31acca518ea138c64a462da15e430c1458fa889d736547bd854e87d313ac1f4436386c639d47bf828d21450d8e85e83632131017e02f841e8c0b18946b345fd897a3a922a0c63522b50bee17d8b748a6f3e442278f9289d720fc27545338dae194422786528a3f447c7d2845d22250fce28f83f311d23e82293d15b21fe19948ab45238c86190467a450193ba11f44fd44fb8e9e1f0a275cc9d194d124e26f8cc087f7190496e43f39cfe113c7ce41c9839212b21f4c81919450f9e1e383c31a8a0bb454e43e1901e2eda090cc93024231fa1ecc7510e1238921a0c417028210c2198c7eb244e3874959931e85c334b42a38764857b06b401b42878ace4d1c8d7916684ff472c15e426f9ef63c145b6825b826e04fc3a84017802e2a2c111c3791511088604a8d9a8333161c20586090d3614ca051c7eb0f8a17f433e8522802f005c9c340439e0a10449f2825f05f1005e065801703321ac405186cf103645a412d40178146010c00b82211056066411185bb0d620de45558ab915620fec2b18ab50a8240042728ebc84471ac4367881d103645a43e28223044e08bc40b812d200209bc58892a1161909be13f92a115d609bc597427f965609bc57342238d621b3c40e87d50f8a1b2c111827f07f60a1c5918b3309f2400464291c9271a04b424942878d621b3c13f88230eb6158c833828720021a02143d0670a82139456e427f966e419c59542238d962c341fd8b0920023214316419984fe44740218199044509fe02180a304461b2c69b8eda8447032c110c04301463b6c35887971931028e05186b104421b3a055c223015508ae2b885031b290886996827f1ed9082e2f5921509d637320ccc6cb07c1028e06580a300861b2c1f08ec08147005c02186b11116066405185770b1608842e0822b0ce218fc5658f590dd217fc41b40a38146005c0218199002e1ac43658ac9159621342b193bb07b2144a051c017008606642b88503105a16d429783e3050e082c4d780a284171ac410542878b6a140c29783e3105a1ac42dd820b95922b2c28985672449066635891cb04160664367881d050e315c625906718710a1e3f587711c39082e2bb82868333171c44585c504560f4c12986b10d9e20743f58dcd1931010e0cc80430d62478c93d827f0d9d010e0cc911d0086066400b86b104161b3c40d91690f9e478a105c6cb11ea00348e586b11582082c96c42b78bda1934972425b9eb64a847ac41998332096c35886cf103645a47b692a12659096e12d819900861b2c14a8eda84df15948e4425b8332010c12d826f109a437c35886cf103a1fac9a48f2684df1ac4367881b22d2207491387eb11ea1f3c4ba826f1976388463b426f8d621b3c40e87eb26922d1212dc043002e472c44383e92492028a0ccc25b0332005c0218577109a437c15b8acb04de144c2b286cb23c909be5f4900b05c21ac436788230eb609ba170c6cb06de4f2c6e38994856f2134358889a84b7010c0cc80170d621b2c12d88f5001a1b3c40e87c50b760adc13f8c33188231546e58c24856f30f46108c2f1b96314213fc81b22d24a7a12dc04303321ac412d8c2d184e4eec47a8c1284b7010c0cc80170aee1ac447a8419041630e45a78c1d07d616ec95e85271895082e90a83ed068106660218017110e0f8c98d8acb080a16ec24c80a3918201361d180108087))))) (q (q (q (ReplayFast.packedGroup 6 0xbfc0fc839f06ba08c436688230e063c4c7658f090cd235445b48cbe86bb181c3058f1503d61a3c2f8840f11ee465c2e842ad8d361a5447f4287837e0d9c5c488c3059509fe0908aad1d8a07e40df82ad050e09fc17ec367192e47ac21342ad9d8a07e40df812106ce091c14382ff055a192c36688230e063b2c7848f1316d219a498c8cbe855b0d9c64b815b23d64a3437c8281066a182406f8676850f435c0df42478c0e3c540f5835c83f31cf4762885d05fe06fc09081f906c60724118c64b1e2616fc76586eb0ab2148a0fccb891d8a217418e82ff03f20eec11886ab198908c636688231d963c4c3818d510cd219041fd837d180907e64eb81be83930d9c1188b0a824307242a981bf0d96091c0fc8c0302420c6c30592df0cd6105c20282ad012a1c440188286824307242a981f90d96003460181bf03221b2c0908c7d17e608946a841f9848e0bf40fc43d9882e10141ec41f98392214439e81f8848f07242a981bf048e125c2db8787027a089408d81da83230d9c09e82250966240c0c84497907a06fc0e487dd10a10a763d5892121661692123c1c9037e1b2c12382d1053a1f747be80b1011219aa14ec247039206fc36582d10dea154c3ee8c790cb2056c3294247839206fc36581f90fba31f44b684970cd60d9c31c829d1206099c6fe41f9848e072626a81c9037e129c401831b0c164b7c3ca81f8855b0c5415641f986ce04f4112819f03f2061a3caca5d1b720a1e1438606828316dc00e814117f512ce2db9212894f1b2c26a800d03920bfc35288030c160f8c7688579201a027472c84b316a63f3457f8b3b165e129c57544b3a3b620743c187c50f2a12ca401c6cb09aa00340e482ff0fb328bc1c98795a63201f22a5c22d0b662eca296c80300f90a8e9a082a2871308c40ad83890aee1e540c744d583922e2417ec31b062a182c4a782ad849e0b3a0e4cec5039109461998250849b1b1c133852d055a0aac17e885f049a03b426a87d90a962082461d3ab0c0e0d5c188835c8393072429488c2839320f433a81c911ca23a2490c5030ae21b240ad92d0923f10cc00849118c961b3443bc8230e0621dc51748c383921b2c42e88c321e920f6165860b06ae20f2474cf131e1220ac4a8848d09ca38a2114c2290c0d230e0df81c911373c549b6869d0c0d21760df87dd86ce23923a2c6a50b4d0e26118857702b6062a0dbc38906f606da335c55318f20a2611282888cb3154c63c8ab706ce4eba144c367267109fe4b5837d071107261b381bf839206fc42e827f221e3b14144427f802e26cc5de81c9837e1b2c0e4885d04fe1d143ee89a884ff09fc00b865910ba0724358889b0c16269c36788230e0620743c183e30cd6027476289a5071e230c4cc466b8d9e208c38182d105fe3b1433585bf134a190447447dd8d621b3c41187030cc63b143ee48e99402138c4ec48c389c612ac500847d13e1226e4d9889a8967048425984ab095a230c23e8bc719f1230e6508d10913727945068a1513b627e44bd8a028fbb26943ee9317135921de03e84db108a29a4567485d8af206fa32cc1c9139914a629483dc89d3139490b44b3896632ca143c5f30ea202c4806427fa21e06fa108c6a518c5072635881bf00fa196448885790d9e208c38181c915e62bec57f88170c862bdc7e9924f15ad07263588659037e244410886cf10461c0c2bc807d04fe205c0e4924f11360a1a13fc6b10d9e20943bb88230eb62cdc461924f10ee48bc57342119222196435881bf04fe13a453c887710ba231c10888e889d31964488827f00fa13a450f8af315f64adc40b928928062bda274c6b10cb2244413f807d145e205c274840b251e0a1c95c8a2a89d31b344128777193613a213fc27f037d244603e8659037e1ac42bc910f12221b3440e88250eee247c762828719362c345958ab9169213e4691491f95f6205c7628af692233b141438563161a205c58448d996e22c32461cb57056e2d2244dd28b169921d62a98c02908b287c1bd8aa8908328941bd8aae90072c346a88b108f8f2cac6a88b2e8e8b2ab40064659802e26cc762863b80fa4cbc4118393159e1d6c15b45798d4a318c294c6950c0d13a64618ade89b71d14513447f84da337a0dfc1bf06c73b146d941bf9e260d8c0df8a8f00fa1a942d38a9508fa3b144018a9a837f0d8c0df8a9109b60d8c54b807d151e158c36988230e062074913847f260e3b1454d44db86c6250c49e893f0ac6138c36988230e060e3c7628940895308c46a8447f904a1ddc40e87c50ac612a47c2436380fa30ec40b83631d8a24ba1b1c37d1d8a2ad2123c2470aca4742189ca25070624a2144ca97153e2a3c54d807d0c762a52143cb37102e2cca0dfcaad037d07ee48f82ff09c223620dfc6591dc62e2444d81bf151e2a5c546856709be07ec18987c7063a38cc17883630af215c454941fb92222a7a0dfc89b0cb23b8c5c486b10d9e207491381bf10ba07ec76287c71d62211414c884100fa11f473341fb90ba21dc0e4c8c7124a23620dfc6591dc62e2423f81c91d8a0c4c3e3831d1d6238cc178836317ce15c40be8183051226dc0fd81bf15ae2bdc57884db15dd06fe0df8921124e137c2bc41bf837e071c43a9006839311fc35886cf104a1ddc0e489331936248a0e4c47f0d62072457d91e915ad072630583e31136) (q (ReplayFast.packedGroup 6 0x8b425f8efb00fa105c296440d85fa08b425f858b0aa63bec366881d0fd637142dc807d0f620cc470e89b10c7e0f8c0fe8671081a22e225fc0a304a63bec52d44a795f2099224bc0351f15120612986d308df20743f584339b9a01f2214c26301450bf677182fd0385105e9dd841685fb3b2c5c49353104610a478993531d960bf45c444178c922202206c4cf0b1d0fee1f7883080af015c064438981463b8a0e4c1c9071223921edc6f5129e11ba1e4c41109d50f160198a0884a317dc12843178a0e0c5a1e0c7b323cd0eee37091a50ede004426982790dc6080c24043638b0e1a421aec40d0f550c9e45e8ae4828f1a9c0a34313863a281a16ac6b51cc502f69ed80bc84973734765424786fa24220cfc6b11725028e05180bb168a2bfc123824b167613345888225033e472c0c98b2125863ac4597424b848e028c05d8aff168a1fdc58883f110ea0962123c0a3038724dc1be8abc8323036437483c481470644051824b03860c4c03e82d5064e4d4c40e87eb1c3a0f8c91385eb10461c0c4348247068b499457342d5a6a620743f588230e060b5419343138386028c0c8824b26a620743ea87eb045a0d14189807d1c3a21a46a883e315ce221c2bf8b1d178222643e3434581460644125822d038609dc57d4313845a4d4c40e87eb00fa4d2429641c3814606440e1824ba6a6208c381881d00fa0c4c1258327a60a2bea125c7eb00fa38742f5824a86274d4c17ec1fb10450bde55a837d125d0b6686a88fa85ab4d2416a928b160907ee18e81fa85ab2cdc2668b0c8497489c78982478c86092a0fdd0d50bfd064605181fb01762bd49a988230e0606441238b3102ca2d0414ed28b00f9059618e8164848f064405d822d048e0a1e5a082779aa201f2127c3671df9091e18e87dc83f702ec57a9353103645a405d8a9903f606448e58ab311462c5a0fdc0bb03f62cc40519353104a1ddc5f081910386326c5a041c3863a070c40f41fb81762bd405180bb0d5606441238c030b1a2d044d181fb15c1091e11689b703870e1c9aa419181763ba2051c3930386028c9a9881d0fd60b541278277032209fc4cc419197124d4c4128777050e26841238191132d0a1e9a9881d0fd609fe6e8807c84ef09dc0e1424fa6a620943bb8a1f04ee289c1238a1d171206462c381908387028c16a80bb26a620743f586ab049e070c13f8999053a266a13fd353103a0dec3f58df915560fc442241c3849e070c9a9881d050e095c46b827e849f070c9a9881d0fd61aac50f8a21049e235c14e41c397924d4c40e81c3143e288448582d9099a21320e1c7eb03850b669a9881d0f8a287c51087a3049e072451142d5817628a405d8bdc814727340518392855b0dec55e40a381762e7435580a3240601f2051ca1f0176028c1568b9d26a620743c18a27171216dc8e5813d0966089404e890303b6048c0c4858705aa2202156c0a301760ab45a28b1115fe133459d42ad8176028c5ce82ad108a1aac9a9881d06f61fac14e8aaa855b02ec9a9881d0fd61aac5108a1f053b0d141f887f90c01028e05180bb04ee26b4143d353103a2f244d1899b133221d490440a381460a742c18c03246e160c6018286853b028c05d82ad168a16cc16c829d1bf22c441f88afe85b329045328a710d6212fc2b2849114bd0ab605180bb168a0a1c1568b1107e20e0c4b442ad81762d145198601053b1d5c41182899df61b3a13fc7eb04fe1802143d23b1231028e051827799d62e22051c0bb26a620743f580a304ee2f746fc88d704ff09fc96d8aec84ff4c3c4e84277814628a49a9881d11ae28841278a570aca382a127cd271439028e0519353103a1fac16c81c39bf20e0c8e883f11245028e9a9881d0f8a1fac51491d10386199c05187a30b76288a0e1c4af0cb61802051d353103a1f54333831307e213e405181c30b31091e2b3922e846308c40dac1b518cd08c66478bd0836b1fe412b81b484530a1417b83c0837f3a44759828b1ad106de77e86e6833321dc36740bb9d8a02ea0a9d10f1dc504de3708db90a0a1d9205dc199036e02ec6da87f51e2a181c09b81bf0d1e1a7434d898302a621641b293970451003e0ae800e836f066429481370d9606dc0cc800d221e2d6c369881d10461f14381932d1eda3af431186ab07921bac3238643271a33f2114c3110595029e07c80a6836f15e40cc40bb826e032a02bc0570175065628185710329066677181379d8a04da0b2c3670c9d04de090816514f204da09cc69b02724eb20b2c1bf026e048446b816504620e1c0cc82ff221e091c30583e30452192c366881d1046206c3e2870322d2192c0db938d23522fe46768bd719d1091e1b3889a833306fc118839d0332093c1654231837e237c09b422999922e5c0fcd30500f906de3758669161906660b281bf026e048446b8199073a07e40db891083f308941b3857b0512021c19383c6833318e417e82ff036e1f620b2c137044a06fc1b3812111ae113419c86a50c0e26cc27f860b1e2a091c72c81eb045210cc34a869d0d1e17c44e9840f073e23dc0ad8c530cee465c1ed816502c223c49b2914d2836456c8669153079e09da09bcec5024208c40df827f073e07e41b38587053a161c8f9840b0d4a0664304813f026e1a7434785f3055a0f6c0b0846e846306fc13f8121050e0eec1db8b0b0c96) (ReplayFast.packedGroup 6 0x1bac23990cf13d211fc5c941018ac6199c5d8810121e2146c80c4667a106146c80a41018202079c3f28ed88cb7456c82791532286424487f915703ce024c24f8342892716ac231849322aa414484991590202024c0f38d4883cb00c40aa81e48cb303740fe85fd006d195606c82ef2009194e4a685c887ef018423a841a8027200438d873101f2146c3e9801307ed193e2a687008c9704043784631a59e19d218bd3d318ca18c2180c8dd062d08563a48301042910b6929927f085a004c0a446458cda135c6f68cce8977127420c403b9b1a00ea1fbc4a507ed100e9d0862085d31c2c41742cd9bc6378437342bd816e2402153c463224509ae2ab8e8c843318d40d6c6951ea646b420481ad03bf38cc24441ad89120224a0480d9054e0b3209ac01104d64e9415040918d4a02dc048917b0d2a03948d640d18b721f9c69b40918a6e02dc2dc821919aa3a9c44a8dd5080604d40ef80d104ba09ec0d6809120d603b426888c50cda16fa068c0d105d104d675384030b72375409a852c8123024425d82bc8a6f14dc04d8ca88a6f089429b45498a92003231dc36d2495185680090da8b47211c33a40a7a23e358c88d80a71fe1144672f85108933168c24c45fd8d361a74095439b8d5a0e6c71a45f58b2a17220dec1bd1fe1153e2508ff08a6b4fac748441580421224203ce330112036c90385fc859300bc164868087bf2eac71882a487ab094c0514363872214f218fc6c70bde1c645bb91ad082a495c99880c482a73fa40a9849885f31df455f427b84be097401b415382a61a9472c89b3171109464aa837912bd06de1218d9c82d7127c6d583cd148505066878aca815706ac3638eb10155046e030805b019102ae0d5811b027a09442fd80ab0aa61b4c40e87eb111605040db816b04cf0f8c126416b8b6e14d417c869f07aa09ec0b581da836f046c09e85b701d6202474f801107b902ae055888b0b6e2e8c18f85f5028206dc279865704f619541b180ef0e563452128c5fb04c6028c065424d9c3a01f208dceb1237209344fb85b70bf637540d582510236232424481851dfd094635380350c2a09ec128940b234a19543194251802232a41338250849b16dc35385fb0d2e1a7c91a8dd50356153c13d83df080e09321efc3df1415093691a85b71baa153c34b86a719520934128c26304a118e6720866c875f18e41da83af210118e683c83b121d50fc61f8880c8c6b1a948b946178bd2185a318c4c1093e1e7a30cc59118f517fe07480d7065117c607694188bc7007433e45bf82220ca22d2c66d0f2619d22ccc06500d63e7a2c7c4d70c89161e04c884b120915fe79591ac8af31b1c5d58ec50bde28e452487c08a53103c1ff85290ced15262058139235914de38c87530a5b0d5c01b825f0db5003e3648709001e00da294c15d073e1fc4140410982122dea291c6e11d31141e3d584350b790e7e364839e89d7373c29b425b989a126c2e941c98aee300c0e4419b965a24d45188afd157601f49a7819a84932d7c12d824889bb1b1c5d58ec515a6018499844d58bb231a47e844cfa35a181c03082dc8993100c20a8708897f1a1425c449388c616ac88041c98e7a072223cd17107a908767538ca907c611e410e4257933e095c512439f866a37a210dc39f0435105e1f78aec881b13dc2ab88e087fb1eb455d43d394620dec55d43ab89ca0b521bbc9c50a210cc626f91d2862f2ce476f8b0e85fb18d4689849319490b7e3658c85032e2f42155cfb900f90a26719808900aa12f2118ce33097908be0ad81970a1624544688548828302c40a040ab8b6e04f4055421381d203ac33041b787fa1cd2059c0b707a602cc6ad41b5883e017c97e40b38b7202cc7b041ab804a005a0d2c18302fa08ba099cc0106f629ea08dc3170e2103d63218bd7066220ca054c5b900f6077409a89608123425c8f7402585fa0894048802523960bf2048c091004a12fc17e88c91d6245f4008813d096612c4099409185fa12fc2dc8025027a076c404830d07aa046c29a855307c6489403e402585fa0894012403b892e178a012c2fd097e009405b85b903ba08bc01d8967131e06dc462403b85fa12fc01280b70562103424e83ad037217ec01d855311ba024483f8ff1221607a407a874f0151024605b85b903ba08bc0b1809106360c548be8bcf0aa207f4269873e812323141e98241128d00ee05b822f05620eb40dc8091224241fc8858ff102f607a4318803b1f4902460bc817d212244c47fe8fc303d21372012c2fd097e105c8dc802500fa28bc048838719960e4a048c40d004a28bc03e8091034a207414441a58bf61fac0da8dcc812317ac3698ef70992190c9144025804a0e1c336863f22da0e4a012c2fd097e16e45e7840d075603a415581e301d6127411884cf0bf6098c331881f034a06ac3178725006a4ddca0586e7004a39ac7878f491d9a3cfc79880c50206024416f84c100d61f6a0d5c2630b72469400880250dce1ed42328e6b1e923a447a785d70ff1069617e83c303c60eb40dc85951cb2171c30c81ab11ba058c0bc81771c7638347348d651e163b241bb81a526e2084a1d5c23110f613546a290b1075513569c28788846310341188baf0d9a20743f58433139a17ec31d938a836f0edc0db42318bf62ebc6ac8230899f04ec97e4417844a0bf2206c40d05fa))) (q (ReplayFast.packedGroup 6 0x6b44fe42938d4a17843de867501361dbc373427b8d4a363a138d20b24c6216a12cd38b1321090e9148b4484434fac73c42078ff208240a041f5897243bc16241ed8b720af209ccb8f09c62ed2097d25508223dec09c406396ae0884586812f03ea18fc15581ed07c648740318b1d0aca0cbc57341f588e62d5a0f6cb57025e2eac155406380c608848ed870511b1018e09786a500c6169c59b406395720884586812f03da02ec51788ad04be0de41be8f1314ba1d445ab8131163a088458685630da620943bb881b22d201f40f68afb2652018c9178b490c7e1d64573412fa65a07d45a08243163a088458685591dca20743e28259166e322c0d58339104a1ddc40d87cd0d5e13dc4558933025e2d5c45a89790bb621cc29f82e7099607bc10341f584422c341218b1d0ab22d04772881d0f8a431457d86af03e909665a08243163a088458685591dca20743e282591ed22b9a12cc243163a0884586855916823b9440e87c5218a192457d42439682090c59b932d004a07261b381c8848708845868563168213343698afb103a489c121825907c601f42f58a2f0c7a3c4a12cc221161a158c12c8b4084870884586856309022d02110cf1316ae4d4c412877704862d04138822103da2bec59b855d116a48bc155924f15cd090e1218271a3962c72121c1ed15f6090c1f183ed0689090e357921500f9088639e932c83db3c4c5ab9353103a489c3f586ab00fa08840f68b408443024451741f5a44e1fac03e81ed841628ba0f2c64324cd07462f791ad12b60a92066c061083a161406641a797563b142f7868d026a28e431841a197563b1415280610fdd066623282a4829f0c241838994825749c46b8410782b6041c09586c90f6e0d82095c09b223602547f893ff223e12844424107811601a429c844d047e041c306843d19060ce42cc812b012e026404a809b1fe23e9486c911b2232418c079937f098e1e949669199029e41041ac910b02e707b40fa412b8d4a041c2f7808b047e320c03482a11f1e10f453b41078116244c6bf80df047e14a48d6808b1226480434e8b6a8117022c0348ec5199e040e21c90d082031d9471c408b939e02ec14d83d30536273c05d808b00d20d5c305860707c6103c33b85e70bde2d2c4c18101013a040c4078a5d020e16ac2318b8a820f283c50989dd0a02190421186368207027414c82c314da283c50989dd250a201c3b684ab095a140427185bb140904061ab80c88117026404a82cf012a02646cb82b310dd01a6034860b0c0e119c207846b1d86022c0aa8750811701a4305846b0c0e119c76189cf01760a6c04c8095059e21bc0b6872680d3012c5b0808b00d2021e06f80e10cc101a6045808700962d8403484ff042615a2034c08700d2043c33a4069810e01a402987510f82168c045c66d010f012c5b080530af604042338087013236b411083750cba4f0c0ad8458810f04041ff840900d2012c5b0829b0cee09ec095844d010e119c121810300962b3c083804b174205e44e9808b011a2e22083c10711da0e1c9aa91e28207274c2d5810302fe448a081c5ab0096040c0bc9122820716ac5a58539020643249248e47109104ae0258b6108c50476056910a820f0c9400b836f00e243a2080c04b16c20404029804b005a02646d6822126b20dd434e8ce70cb9040602980691509022e356819880d31a9414d804b16c201a4080808b023a11ac2338053020e118c1b78ba0823b014c233846b020e005c5a5408b8d4a01a4080840b0812012c5b0829b0115041e015803106a5040e61a8103229e40bc0838ffe811711ac233850f009605549e1808b02f205cc2318ba1169604ac472811c8257031c19f8a9a823b118c1df8387023a149c9aa8bd8823b4d54690408b88ce11ac0aa875f0d521a4c346850f010e012c12980750256064c231811d02fe1f440d0808b16961b3c40e882310361f549b59169034e17144d2829705fe074466e8d5d19fd074629387cf17b1069e0fe802b0b9e1ccc52e8f131e123c1c2b185268343300c2cf86e6811700cc287875f0d2604ac24c86a90d1a044c1298539011607441ed408b88c643240d386cf186a208c9b5808b0207432c8ac860f2295022e86480930116040c0d081e51fc6433414984a10bae27520f2c2e50c1e425482441a1a29e433c817905103423ffa0d3c4630b56424c8a790cf205e41448ac8fff098e06861e7830e823b0554233850f08d6367c23190c1023a2d2c16f9120823b27048914101820226cc3e8410180d211ac233850f00962d8414d93c3002e2d2c1b7804b21822704694912280d3012c2268069073e15ec0aa811d002e04040d381130a72448488f904120fe175c0f381a0834f00ac3de41018536012c5b08069073e047400b8100834306840a4411d82aa00cc018802b032a15ec025806916c214e43e889b308c643048919121223e410488982e50dd6131428d901d02e6047483f9063020635ea080c5ab054d01a62bd817f0a1e044c019802b00962d84029829b0a72079421c80690d9205743848365070e080c6a3808702f20d9c0d380ef04e20b4c176867309264d547b6406982aa079421c804b16c2333c0f2843902fe044c019802b0062012c5b08053053614e422684630fa20dbc9ac83ad032a021c0bc85fd0cb203bc138873305a6124c034865b0202) (q (ReplayFast.packedGroup 6 0x36d402b803b0d92140c295855107a2134c1d2841d001e1b841dd93770f1e0b2c179827904061842007c5030d4e38941708399001d015e01d80571c4a02fc0ad857113d902fe05f803b00ae38942f985030d921e14205856d1bea14840b192d101ba141a05fc03b00ae38942f985030659015e2b886e328021a547a681ad0dc200ec28186a713ea14bc924801100ae022c1a78441077602e613c81d324b1022e15091ff0111015e3718b7880771a7404591ad2396022c19a83330d321b2428186a70456206401d805681171a6446080b906660cd405f808b006d02fe06e8db9124102e6199811a815f0ccc19a8839006d022e1e887aa8063227c708400f806600ac01885bd001e022c8d385e3015e02e40be80c48173143c19a80311cf60cb2057c01d005600c416e81ad0fa1022e287815d066a007401580310d9215ec539808b015e0e7c476867b11c605d430182c90d72173413c40af82ba00ac018801d02ce0cd40579369251902be045815d0d9215ec3af8467015e1a943018f8f057a0a82057c031003a0994045c15d0d9215ec3af84670a1e29cc0158031003a059c00780330b7a0c4c1b38175011602fc05c849d011611340ae8335022600c429c88ed04060cc406582b1206e41cc7c080af03ce03ec27682ed104e038c210400f801e0d9c77140af85a218a4057861e8663080c1d340b98502361c06c82eb01720b4406540c58066007406283c4801f094c0078312865b09ec9b64313866a0574019801d006200ac2de86c90ebe4db421e80c4801f0cd4018802b0066143c00e857b1b2205ec35282a104f6003a16ec6a50992180c16e431181223b8a187c57b27850c2620783ff0e121a9421e85ef04b61a02183c23f17dd0b961788959059502e616580b8809f013c20342d38ab60eaa149c29305a61cf416fc29305a61fdc77142d385a613f416985591e0d0b4e149855317750a4e46e82d30092159c56d829314f20b92149c29303562c5a149c55305be0d9c18382e50b6e0a4c44b4307827a0b96784855d09f90b7e53782d38aba0122082c26d170d03de49d810501ee3d72167c719092d0b268d686a51f1e1b2426780370d3e229a162c55506ed0b0e1858b68857b1b8493991fc85670c2c95a41db872233ca091c5b903b601ec71993670c3215f409141e983d2192a07cc0f91aa90a661f5833084c3047c427425b8bee2352021cf7b008506867bd87628333018c5aa41378a1a1dc207ac6a7026d01268308049166e26cc26d404980fa01248308e771672198c159404993422a5c07a8b391bca208c38180491662205c5998199249e2ddc56f8af310762cea0ccc049166203d459c8a97102e2ccc2f784db235a0f8c08c83571bca20743e286a520c206645f481a10a6e3c220d0caf3118e106c7a582c883332c1458a88dd235103d60248b3101ea096c4d082610d7e2eac0d0819923810986599864100922cc426d8357152e198c136828308c6433a12dc0f5160a41842918b2309f2268454b8fd5166617b432086bb065a2ac207ac4db00922cc407a825b15e503d60248b311d622c8c1e08adf09c211f413083e30ade03d2130c04916622a5c5d58b330a2a268207aceb11646214c58a4049952e41840128b39057a2c541618b3b0d7a03d457985eb0c86381c0248adf16461c8c14c8261166503d62da8b3b15620e4407a42c3962a2c142068adf20c218ec4d08b3310522cea15ed061004a3a8459c42b5856a1da2159cb3b26a6206c8b48b37053749bc03e429987c60fb49808bc0852b1c642964293844a11e40ed40438b6a010a130c3470fd245a47e8425b8b6a0a62128c36d03fe1b62114c26d2182084e4ac822884034bc433440f38b062ca201ec0f31a9a00f20facb6d017507461168276837b0bc490282ca80331a942d38018834f0c445bd4135801a3b8a08cc77b0c0d045e83181bd20fd038e7f08fe305163d7a00cc0e3022e069c09a811901c6045c0fa92bd05261a9406b80eb03fa080c10089b70022318c33a866d199e3b145d5832b04261b9c46086c70bbe074451c87b70031084e00b836f015a362412841d183662adc0c441358232038c08b81f5257a069c0758203002204d40cdc2130cd904d60fa86a51d8a2eac38786bf22fe37b40e8825f15a616041a488668233038c09a866d01c64c5412d910903ea04640fe82130a963b1413081b322fe066a130c0e30232084c0fa92bd022e4c542ce801104c23b145d586a513fa177ca0887d123ee068c30d83f684c31a945f8425b84b616cc88484731055096e0fa80e3022e4af40d38203002227f20d3d3150ad104d612d86748243351c33840e38b8207d495e81170242333c3628bab0bde3b142e181f50ad219d4085810f034e15cc8fa8ddd11b6038a090c5c10b86278208bd10903ea4af4352802d0132006c015802f012a034c14a857504c2022409082cf026a1b9c46085df08362eac4598e4308e6045c473412183ea0a542ba826102424b2447c80870cdd048600680d301320c4c09042618cda01a42b980868243006c0168261024222ca14ac0e101ba174a0fac2930b16369c2d886a503ea15d490d866d0c8a1c648c884d70daa110c3308e0f1d8a2eac0e893a506920a643e893bf0de507d614a85b10d4a0a6c76285a70dce1a540d68609135e07d214dc6a50b4e122c97686748533) (ReplayFast.packedGroup 6 0x23c1a8804b1a020622089caa913260b0c552410d991a4a2c57740ff8126028446e8049103a1f1407f810d00c62eac1f185ef0232195c363807d022622d431f81530f5e13cc3f78465055e1502089c6a5012620743e286cb11222c0428e938d09ea2c4c37086a10f6e003427e410d904a1ddc40d916910461c0c40e87c5021a0a74577410da676176c64d83b115da04c40e38c8a814302841c980a11712040600c806303a2032a050c0a10032018c049881b22d220743e280ff021a0404577410d812620743e2874501fe0064031881b22d204045808b13021a07843d38ada821b1d145898b011122024c40e87c517560f8c9c6855309fa089c2bc4101991a01f207fcb21172e4ff458840f980fa3db475e837901af20ec56040a18142033e3708634814340040f085b1012620743ea87c501422c845888b2f23524acc8b040a18032018c049881b22d20a6a049c0930142003c9a991cb105502f62b38b04814302f405040c386122eaa05ec36703921b4c36786ad26a61b2c5f9822f17b102869a98f6c811f1a941514071a34e3b4419b406b811e0d0a014c08f189d00560478d348013002477c40079d8a17bc00380290096446412d801500d611c2003d0012166446c88f844d0bf6001c232846922263e941e6849f01fe3a4a003c007002a4004859911b223e3bfc36385ef0d4a189436186dd00e21f0404a854f11d501c65d5860d08ce3e9422680150c4a430419c8007223e03fc13a90ab0816103c89086dd087a10dc21d8eff0bde01c400c8657019e0aa485c90d9017a08f47f8925f05d101c689086dd1dfe1b1c2f786a50d86028487490b900e22184067876503464d72050c9450cbd005600385ef0d8e18ac3d784f304fa10dc80090b31756119423385ef0c563bfc35286dd08ee103c2c381010cee049c4b84007800e0cbc0614007800e17bc08d825b0052446400a806b80963e9488f806b2236134430a406b81fe130c083806b089a18349bf83cf0f421e949668e8925ee466405087b705ea0d5404b90d9221605cc83140a188163bfc2f786a50d8e31b406b867707ae02542ca8ff10906052c05080f881af0ce40898127025241043949062800f041c061863f200210ec21b86252182447c149844d0bf60ce4890846508d2444c7d28495008203fc88d816b079a127c36983f910461e6c3a08703245a1c540038668818717bc3d78293224211948d640a7a5123d0a042c91305c9019e26b933680a3142c13d40478b1e1cca00dc1ad123d004e69783ed082d002e5cd8cfb1b8e27ca004c0231b9100167198ff10026035c06d80f1021e043488f90e900160214028817b02c2006c047907f2082079c03391210bae3fc400281b9022e06c40a685952236130425080090e961eec9d98ed9060613ba004ce8925ee120c0048930800b079c469820f000a011c3a69113254a172c29c814880a3004c042800b021a41fc08790e91c663fc480e805102d223f438e873903d2442c05390410316079c487814706720eb41d440a7a23e05bc89085d71196193c889845b014d002e88c8013223e130c086907f021e43a40788e33010a057489085d708aa265c0618161208214ec00581e7085a0852061d07f0bae43a47f8901d00a205a447e871d0e3e1ce43a180c3061607320aec08f0026021488f84c300d6043483f810f21d203c47198ff102de05ec820901d03ce01440a3890f11fa0eb41d983390e2e442c3bc87bf05b6448a028d0e91fe2006e15882bf1c0a4edc85540138112014496f8021003a006c00f8e3302c605740099119100a15342a18d93032a062c89082271909004e7198089003a01440098163a03a3fc40dc8169038207dc0d7906282bb023c0448051203a4b7c88981b3215600e4010801b003e05740099119088615342a183a5032a4104890928f00da019c08a851b0fa625bc86089630e5a08e41f286ee82bb134c88c8013a23e023c96f9113079601ac0448051203a06cc85580391c663fc42528801089e1c6c4cb80130f3244841fc816f2082095408a86f6828f38cc0bd8ff11ac61cbc80e413f804a3ba209bcd0913fe09b45d2411b9eca02ea071c22d0b6607740fe8e2e811b02dc046408f8236023c9a988b681270a4c369408f811e207409f889c811f1a9440e87d5011e024c07186a5103a1f5404780930b3604dc44940e38b36038c467413fa44e25fc03e411b823621fc1bc88788237046c458889324da16242c8836d1d4204fc3eb878b111e220c444826b1bda228209fc08f012625cc8b088ee826f39641be8842823722c435180e39cb242b2062cac106f22aa205fc2ad26a620741bd87eb04fe264a05cc39d1199016e00b8bda807734341368ba6801f003c02b803b0f5615c4269805b017210fc05f86e126ee09e4a0982030ad618443bf858a817f1eac21f86c90a061a9c1228d8d0cf6072c0ca40b98f56134c3538b79088a1b8c725405b8f56134c2b8815b001e015c01d86c90a061a9c4168197086a17e434a86e10dc60eec9bb80b90a61003e6bb91cb001e0e2405f805b1b6a0d741b38fdc817f003c2b891cb02b600ec36485030d4e2dfc297813f0dc636d440781371b0616f202dc00f0f56134c2b8815b00ae00ec28187ed26de2d1c1e885bd006e0e940a3805b00aa23b4168861d0311003e2b8815b0a0620b411587ff0826)))) (q (q (ReplayFast.packedGroup 6 0x1a1c176882705821efc991409580521a8c1b78ee7002e02b2033c0450d460dbc35282631cf2050412c931d04860e347734029805201163b985fe80531a2c01482ed05d623b2014c339005a14e435286890052000424d93a904c6470c19192c9047603c40ad847b032e013c0338d2b1a7e34ec6998d61008a1fe410381e709be241c0524067805200048e192c9093608ec23d8689005a056c0cb8067009e4ea419c86e5012a39942308e6902fa0c9c88e40958d1200b40cb804f0d4a098c9d485390d4e02547458d811bde118422e84a31d1e3a0439b817d08324bdc6dd849d11e50256344802d032e013c8e1847b2592126c35286830d461a9c9f5820700b612bc39d813b02fa3d142a8845d0f6a3c72033c04f0d4a098c3538e531dea353c73c845d08ae081c7758eed095e10641e881b4805316fc19c802d0a720ca4413879101e2019c04a804f1cd63d244468efd0c4a0d341a88f551e1e384426282e700510256344809480cf1a240338095887a0c3a033c6a501960ac4353804f1e9236a46b4845d16363c840df84bb0ff500b60168067010f1a8c23180858b563d52033c02d08c63d5417f806700fa1a9404287971a2d021635181ab0126208c38182010331019e03e864d0c822d5a016c6a5000200b404c80951b1a3a447668da90576021c436887110d619347aa402d805a066c4ef9191047500260b0816d001100b601680010d4a1a8c033808504c606fc74893eb004a268a047c6a504c61a8c29a408580ce00b400086a50d46098c1b79431218239e4145927c80cf1a2c01688ed05da339c1b3925a805b0004016806705d60a0400f80350af61a94353804f083e3c846b4863908a63cc2016c2eb0d061a24213810f003e00b404482850646056c8f58a730171019e175800100ce0a12038cdef113e36ea033c0a10d164ce44328b6a809f019c0278fd51d7901360268415270a504a027cae31d6a01c4027848d010a3af41128e84810b0dac0334071809e1834575806715ce0fa44cb82a706d2023a027c60d010a118c1f48071009e1bf2038c06720ae019c9a1809b010a2b9c57580a700e202f456b806724da154c30683e915ce2bac0608c9119421352060cae70bda202c64483e1132d02f660f8c191016304a038c07115d5029e9938066813702145738aeb00ce1a8c5c2809b1702202c72c8b82810b019c2469327014e2e0c575807d0c9a18340158ae10bd202143598e15102611f406090571701029e575807d132e09b4138409b95ce2bac246809103da2b8204bc60d0451023e55f82f9102101c61c68217132d019e5758eb500ce2ba40d58093103a1fac03e8e1d07c61aac913848d0416004c715869707b9019e03e8eb515d2019c2468ae101223af44d98ae715d64d4c41187031e7a01a6053804880cf2b84574807d00322b9c034899715d60acc0338abe80d32ba403e851309522baa033cae9045a3544575401b8432443c108933d0656006a02dc565017901460248c991eee13340624005830a0012025cfd31d6900be16380a2805730c4007802b005e1afc2d2402f8056003c8e083df0b4900ae1b68644801f0d5c4d9800f0056037407480eb040600bc2e390110022471402880170095014635284cf11da17bc140402f936600642e4802f264e3b8a017c0190b9200ac06e80d113663b8a015c0190056277c2e8402b801e006401585ef17a6173c37080508057003c1ab89b3005e26cc015805a80970dbc08e402b86ae00ac00789b31306012a015c9b3001e0d5c015802f8d82370436c81eb0a8a354c017836480570d5c0f5802b1366003c025c8ed005f4e44090402b936603ca007c69d023246b4303869f06ae26cc00c804b012e00ac017809b01a6037406f80e1022e0cdc2e7873f001e25742d6841b18e20984083806906962d42025c04b00ce00642e489c90d3a181c8d686930d3226cc03880f925be023c0db8bed01a23b8a047c019031e061c295808f264e164a07cc69d0fea047c092857e80e31a4c4d980711f321edc1b740718d3a46b434986990d4a4b7c07c836b238216248e3807081f31a7408c89b3003203441b7834b0e12236c07c404b93664714025836f0f6e04d2025d1c50d3a04648d686070d320d5c4d98019023600340938337052a0f640a1815b0df6012c1ad82032722044a025c04b030e08d42cb8108824f0cd400b83a30239046e2bd87f500d2055408f818c80cf0064033866c822f037407085d081e7244c1b78017218203cc5a54113a6c2069a07cc593166903ce550826d1355034637080d114ba0cf2050c3670195010e050924f0bde02840fa8117023603e40898043064a16bc208823100c6049c50d8a1d13020c2c27540439ef617bc7a6825d012206b402183c901e6271a093c0630562053c1bf832509d62afa089c11b00c6045c0898b2115d62b5443e89ad0abe4b02089c07d0236018c049881b22d249ba07cc0490236018c08b809310461c0c07f80f90225046e2f780a10032236c08c80f50b91045e08b80631366137208bc0a10e7a012408b9289107e46c404941178bde02847bd81171e9a4f9404881ad138e123c2e44117907e012404988250eee1764272848c81ff0c4406540a181421b2c07f90010b2631e489080ff20021b2c05080490b2631e42f786c7012620943bb8607063e0b3c7a8809124ae) (q (ReplayFast.packedGroup 6 0xfc112836d25f2048c05483e7039e0cea022c3f3009d010601f8027005649b4001803d044a0db497c8e851bda0e14131800b04ae2bc4091905702f6112a01fc0272556417a01ecc31004d00c6321807c804f00c40138ac680630de45574027804e00f45968031004a000c0b28b2a804f2cb40138030807b2cb40188b2f0006009c03e8025012620743f58dcd03da0f52013c5fb004d00c65928841000602440188b2d165e4d4c40d916910461c0c355800300fa2bc494592b517ae22a4024403193662caa016c4e1009d00a61f7804e804f289405f8b24804740040274015939e40042048719142212da001d031155d000677e8001030a000c7a780231dfa0004372817f0bca355a001cefd00021b940bc82cc8003000c000867480070004770802d0052005400180271ad23d2400080fd1636000435282630c5208dc30680830e16497c1398eb2805b000c0228d69051a3aca014c0010d4a00a4131824127720ac44718061005a3b746a58d8b00623b5a016c02d0052090447180610d4a098c15893b9000635a41468eab1b0a3a8c018c4a508ba13b2016c02927720904471806100ba00e435282630562000c000802d01ee35a437284bd0d4a1a9c0188eab1b423c6416b8721089a01fc01e87130f0207ca018cf2103521c3497b86211b5100b60008edd1a96362c76b8403035100a60008ee1004f35a40018eb3002a000c0df8e91007e18349ec875d24be4bdc3858485089a22347a4802d0352508a00ac0031ad23acc7a480011dc20a344d4866508c63d52001c0010d4a1a8c13480151b0e35a47708f49004e000c74882cb051e4fac4c58987130a19941cd400380021a9411f8002804f1a941588263005100566b48015111a009c02286a50196098c30691dd0c7e3d24798808f1d22130c051828f007e090c24e82e3116a1f2a00ac0450d4a18946b48f491eaa019433289a9051e3bf47488b1b00820c1c9d280151e4236a478780311c21009e6b480271e6100c625281ef00d5009e022860d00023d24446804f08e201041688e91004e00fc0188f3f0ec24f72022c0011dc1010603081f080630a3c457402d9d22000477086a50d460b446d480cb27d610a424e8eac802b0004352823f06a20bc4001c62904c50006000800300620104302802d00290106016800100061a1c341804124ae35a40109182808300c401680010006359c00acf311ad238cc37f8014806300b4000804f000600c46b4810f281202247908021088e3cc422894251e9d00c601680010d0e1a0c31591dd1ad2043c044802100d900b6001800100621c043728041005a184a020c003000200c43808075009e1a9435186a70832117c2c985d51e7e3d2418b8f2080633cc4000804f08ae3d22016d421096900a676682b91d21005602786e50d4a1a9c7a48d69089e3c8420c85e30f52015425f4001853e0002004c767052100062268029002a00040878111021611d4016851906720024158803080131a94351826327d6002469f8e4502fa05c403840318dca35a47358da91dfa1e740be81c50599000601880150052023c00083150082021c32f91dc808300540478315049e00a4020828509ae4772020c015011e000401486870d0618bc0434031802a011434386830d46023c00083290be20bbc32a8084802b113400186e500820ce41278efd002a06140c1817d02e235a47358031059901060148041002e1b942484041800601041f18471284a11b2020c0470d4e1a940d5898d061a1b4440e87c5008204ac58b40478d4e0c3435281ab131a1b4440d9169198e33645c888a317c5010635386a5160a46a46774029889a000c372868900520a4c77e8f4f03061634234846502fa05c47358d691e420b347088041113e079c19c8519075a039c0dd8e3f09a6053432940298d4600a400083d28053134c014802d011e0c5404380ef0d0e1a0c32f862b1eaa080c351821f07863c3c1b382f11d9a0dc46088c0d0c863022016c31b011d00a63518bda802b0b7c7a740038006093c01440098d4a1a8c1318220800700540168687053e0024553927500062fd411d82ef2645000e352800904c6019c014802d0a721a8c35380471d224fac12c8429004a1aac9a98b071036017c8b4844d087a19243fc91d711f6158c97a9217072a0e5c2628f2d0006359202fc04f0aca3d3a023c57b012a013a004c02d008e017c29c8689032e15ec004405f808e040c0238029053e00b43448b9f0e65011e023802906360c5414f8015005a1a8c04c873302b2170c7a482fd013610fc02f86e50511026e02786870d06026a04cc04f005a1a1c34180a0808f00a414f802d0d0e1a0c023804f01321ccc050c441013718bc0a8888c81333bf402786a70b86016c7a78185012b150c446404780520254051829f002a009403386a5008e0bc42438473085e190c031409580520094033802d0d4a1a1c9cd93230c7e45b454c83911565019e0148067004a1a945a24047805200b434386830d122e7c02340678d462d6200acefd000200a4190829f06321a1c0168bd301de05640f186a504c614e437286a70d120edc1de85c3173e013c033805b1d2238447a78e6b1e1e096412187f902ee06141ca84d9059a35a408a80fb0029019e000808e80bf013c01684410d4a1a9c313854308be017c0c44029812a00a40338001005a) (ReplayFast.packedGroup 6 0x3b2a003c00f06ce001a01bc09310461c0c365819900fa005c9828afe802f2edc94592ee800f001c149800b0032016c083804e800f0064006800f00160144003801708c6024c412877701220124031805505fe00dc57f9407040a0f1a02ac09310461c0c5b4866915fe191c57b40078016001c02780030032024c40e87c50016015402484e916220e4c6e5809115fd0156006806280a30064006800b004e16b40ce80510bde010c0038055009e01c4034806280e3002c048835e80d3010c04988250eee208c38180bb009213947e985dd0c7e081457c80ae80a301445178393159e4c1495f8a2c80a3024402480630126118c4128777006e326c57f40378556448a00bc39303f228ba006c00f001626cc00c86cb009201f41c9803706f6218c5108b8900020034001897b143d003600b800c806f01241d6803700d2000c0288aaa80d3000448e40518ac6024c40d9169103a1f543e2833923924d5447d87471ab900de4d983831431005e4e78d990e321f442f98cd5006d003e00b800b001e032a00bc0190016032c9968ee30122005c04988230e06012403e8f6d2516031200cc0510032070c00c801b1ed9014600c8392804b190432840198016009400c80631d9612a4771802580160064013802500a2006c47a804f265a006c9c3935310461c0c15980d680a304040054025804e00940288cd300f90146012800b012201441168d51145901469a9881b22d249bc8c6402580160064031400b80160094774400b80fa002c028807100ea4d4c4118703004a1b2c0cc8049251601a203ac025045a0a1a038c025168901460128b45004e002c028806305664e52028c00b002e024c40d9169004a317c9378c60801701c4005816500a101c60128b9c80a3009464c4027804e01c461d812f00e2009c3658855187615244d489ad26a6208c381805113324a2c4d34071804a268a013c025134601442ea8c67135a476c412877700e226640138c9b1351009e4d680510baa319c8ed881b22d2316c01389cc80e3308c4848091139901b64bd8002802b0054020405198b601244e689930036091a012c1ab012620743f5802500a201c41c4405180da1a5c1ee805080db06ac012806d0712014409e8051004a01b41c48093103a1fac13393ac80db01b4049881d0fd60144129860107c638ac771407184a6092a028c1ab012620743f5805104a63734036938680a301b4049881d0f8a0144027807100060fec7bb4071804a00041c44051804a0e2447a802500da17ec028406d804a028c129846f012500960d580931046009403e806d03f606ac03e802500c63344049807d004a20743f58e1d07c610cc12992270bd618f40e1406d8356024c40e87eb0866094c913807d004a17ac70e83e30c7a3b8a012c02500f900f60008002804b032c0128093103a1fac2fd8dcd048602fc029800301960094049881d0fd6373401e881b22d21f542fd8a1906fa12bc47d93551302462c1b980ab1aba4f82029c001171100f60658025012620743f5806300fa37349829228805f0ce41c58bac803708b42d98d3d19d6235c00d803d00da100400583670fba086c017805280db006c46b8ceb007a10642d98f2300c1006e46b804f19d608b42d989fd0122443c071801b016238cc0368415083617342998577100901b61b3808a80d7155c027406995ea2e74034930517fd01a61be892d01660bfc95a8b448003000472c406780021b5a032c00122f5017e00081d480ab000435c405380023e1a025c00104890046008805500a61bfc0258b630112019402f8ee280cb1b2c0c8836e80bf2d8c1d0405580160684027805f00aa159c024406180021b9a02ac00100aa017c244806101aa455a030c04100d1017e39e801680ab013c02a858308bd015602780550ae2117a02ac5c9009e2f04218817d0a3d012e00080170b6e12cc0ef86e68023002c05d826f001602ec02580910082013c008862300b61b4c40e894b0f8a147433c84db23d228ba008c001002e318c11685a70d1a1a54001860907c6039402a84b11806004442b8e3105f6031c37581450c6501769a9819f0d9d01562b28ef31061012e00580bb04de002c02780550aca010430583e300fa1b4c40e87c5271a000c412877700ba1494789804b038e41ec024404b8da6208c3818f090096190c49b405d819e02ea02ac99b1522013c00580bb00aa016c10c91d080ab010436581990016013c03e8b110176079466984f109ca2c1410c8a46808f246448b82b71219010600580410d9600345c4404180161b2c4d98134801706ac0058c98807f00043aa403d800216cc116808d22f602dc19d80b5013e0994064400b804a002c5a29353103645a45a28b9d004f0c7416c400b804a2d145a0813f044a09da001d05f008e0104013926d0aa600fc001804f0016341c75092f9160a330c1c384df05aa2cba005c03d0016009c75089eb008e010401f804f053227c201ec0470082009c01e803f009e2e6475082991729002e0058027007a3a841b68ded012e2c62005c041007e013c1f58517093a009c001803d24c21f24112836d0e060f1c17f80550832017418e8ded04c6084c0058257215101760238041007e013c88884df09c233e202ac041004e00f401f804f005637b410990c104da426c67f4047804e34f4001404180822bc40138003007a))) (q (ReplayFast.packedGroup 6 0x5ec0c0801d1c66000403d8419001a2c140dc81b30112007c01c8283218204dc639903f20fa3fbc85481e7243e234a006d11f008600b40448021088e01b4006402da23e010c06d92070892003200ece33003a0364142911f218201ec013400fa23e003c04088ba804f00b40178027001e041465a402f935232f41368b8c805b010c016803b1351007671981d903fa022400e8e3302ad00360178018800b008c038800500023c4c057911f0152003c7844005815e00940548055000a30ec0508f070046154c024800d007e3ba401485250f8645a43e684fd0046154c9218041011500365a68b21168a09b435d800d191613ec30b40a195220124549891b00fe08243f140058152009409680a11876430401180b715222a640148005222601bca0d40b784da0bda050c0af050a0a0c06c80a1003e3c6a054c0750045006688180192209009e013911e80b7010c017404780b62624041402f805e02a45c7402f808e00ba026c047009902d602380c48057011c07f400180560002059c04717bd02c6a0b8000815f346c00040ad819a0002055cbed0001020602380808153011c1c540a7808e3262052c0472659028e02380ca8143011c284409f854a000204ec0471aa5026e0238f6c813315d400040979f32000204ac1ff0001024e387800081234704000408f8d7e0002046c0471589022e0238acc810f011c4ca4085808e2b2a041c04715a901fe0238a8a80f3011c5524077a7f2000203ac591000101ce0238c5a80e3162400040698002011c88f8a7d00d101b602383a280d3000488f836b00b644ba031c04714da080c98e405d809200040238d051dc5016e0238ed32655015e618800080ab364c00040538afa0002028c0471dc5013e7bb804784a20002020c00d10e500fe35986b5163100de22280448063004c0394027801e00b44ea4017802e4462012cded0001006e7cd90a7051e439a003c01b000e16bc2fa40238dbe00060008030802f005c7d2401ba39615bc0134017802e447a00cc44f009d005e22b804e802b01dc027401180f2013a007c4e5009d0036215804e8017158402740038b5a000a003c5a90005000600080470331000600680010016000a000c001007e005a000c663093a008c0138037000e006c02484e3093a003400a800100a2013c1fa800f004a010400c850b0022326c3f087df0f8a5052008c43d001a154c9e180110d6e46d2020c5550a21008e00b800d0082009c01b801b0092138c9d3401580a6005c0068055008e009c01b8199003601242718015274e010200ac1990036012400a85ef0046003c28291cb068200647158057080a0e4407a80108047066400b801b0092138c37080230a2e016c3c187c500c601740278c8507d612b4292809d025a089472340638a2e006418093fc80b7145c02480230fc2016c02e8301193501760618be880b71f8428b8049190a326a02bc2d314f2013a02ac047000600340cc800b80fa202c00b800b00a70244013400b8002202c00b801506fa07b4005405189c200341f6880d00f9011e01b89b30061010e26f804e800300045a1404180022d2a01bc00117b500c600083d2804f00041fe402580020ee2011c001116500660008b1e802f000457e401580022aea008c0011541003e0008b0e801b00045ac400b800224d2003c00116b200c40cc400180160004003800d0bde010c0fa80570fa236c40078bab249e18c424483d8801f0064000800b001a001c02180570126206c8b48049072623ec31f832f009e159c2748a2e801b002c000800d001e1b2c0088df10a910046003800b0002003400c812f006e0122006c1c31712003c4d982ab08e5001e00580010022001c007865d0491001e0058001249e0042000c00b0032003c0038001001a01f436589b30332012400a85630da62074411881b0f8a1c0c8b4801715461ac401191e9009d008e5f48bab13862c8200bc6431fa6013c5f490010219005600c800b001a0124365800f13660664003800100fa3b1412e8b1100ba190c41188b50e062c047e98c83009d003603e8393001a000400c800b004e4d4c669864310461c0c00a8ab125163f4c0118a44802b190c0138cd3000e376450b400d872628bc00580190002001c020805326a6206c8b488fb0c7e0cbc2e44001800e002c0138001001a005c00a932f103604cc45291691692334c3218a4b03b628ea00bc00d0002002c04882f6801b0004003800f0016009c00689b301223c4c0128eca801b2ebc00a932f1046206c3ad91d5002e01440068047147e0d8c543405195022a0c51e93171499005e00b837b180e4afc6054017a65e208c3ad8baf001a2d9c1bd8050802b01043dc80148003001c00c800f0016009c05d82531226005c4d98bcb00aa4cbc40d916900b60004031837b26522af2031c37b16ca302c13682b4800300045418a3d117e2932000d32f10461d6c0238001060a2992023ca4f056e28d2000c5ed265e206c8ea88230eb62074913837d008e0004001847d1b7a44e41b8853d1481016e02d8a4b14d629ec5308a7f06fa25ec01e891680b70dec0998951114a2f945ea800100d90156558805506f629d202ac37b0465014615b8c0e802f1b2c99788230e0601240cc807d002e2bdc982881702720e3a012d305102e2a8a006c025260a20da003c007038600340038f13260a) (q (ReplayFast.packedGroup 5 0xb43764009800a273400280031876001c002899b004201240058001134600a401e821d255a010c4cc400580120034002802f00ee2cf2002c003001a00240008b3d0126023c02b80b122120014024400d801200940078001168a003402b8a98801f00ac0128b57001a015c54f400d803e09b41c6800c800b001c0048b45160e009400d8b1706fe3ba41628a29000a009a006d055041a20d433f8d788013000c04d8057000e442401280210012008c82a8833106a1fac3c68dbf161200a41264009811e025c051800904a6024c00c8057001a009400783af037a29b2007c02500ae024c00c800904a600340078011076200cc003802506f20134049855300fa023c03384f5003a46045554011800e003483c84250e4a1ea400e9082801f0a3c1da8f788013002417f86748013001c03e85fb0146222c6e687f30ed600941c08093002e003c0298031011e002414b8269002a004401a867b092e01bc92b854700b200dc009904520423fcc08a8814806f0014028403580ae024c00c800d004a41cc1d8803380c618b2018c37f004b020c01780850062022c0418003000e023c04980970aa6014c0124031810a021c00f805700fe36fc3fe870706c601e2017c001000500ae331800380ba014405180a50136015c0398047005602cc0068003067600c2015c811042e01fa001c02f001a000c01580328007015c023809500da026c01780071e22029c0c9804f04a61dd42d08d5d0096000c2534033800e097c02b8bab013e0f4403b841a805f00bc0524031816a138c034402f814600bc04d8051006207b403e4031800e00bc027809b016a025403e80b107e2138c024402f8136015c053806d1d8a118c03e8643008e44ca016c9ad2666021a013c00700610096046804f0052483c8d44023844601fa003c071000e2f3c0484021812a025a00fc64d00f90076014804e800b0694002401b813a001200cc1850009005e0be8004801f05c4002400d800a060c04940058156008c0298005004601d4012800d002e00140b78022801b111c224803301d6057a002c025004601d40068005015e0064007801b139a000415081b905620f7403084190e423e7400e81d709ce3fba00ecf9d054206e4273818700be3fba00dc0af001a006400780010036125c0118001015a008c00e8044803702bc0068019001e000400d941a803b014c223401b850a0a0c07680350fda00da007d11f004e43041c28959267e244c00789a90036016c0404019800a00341508064801b008c03880af000a01d4029817b030200740008e3300f6106488f800d003e036c90384490102006200fc02300e202bc002807500a6) (ReplayFast.packedGroup 1 0x3000a002404c899d000e00144cd80210002268c014806b23521f0c8b489ad0d6a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40403 : (runProg 6 (evenMask 217) (s40403,get4 s40403 0) p40403).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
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
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z311 := (m.upC 6 0 [2, 14] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1359 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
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
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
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
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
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
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4121 := (m.poolC true [19, 21] [2] 0 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4133 := (m.poolC true [19, 28] [2] 0 0 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4180 := (m.poolC true [19, 55] [4] 0 1 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4297 := (m.poolC true [25, 52] [2] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4397 := (m.poolC true [28, 49] [2] 0 0 (by decide))
  have Z4405 := (m.poolC true [28, 52] [2] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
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
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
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
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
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
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 43] [60] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6164 := (m.poolC false [9, 51] [60] 0 1 (by decide))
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
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6312 := (m.poolC false [15, 27] [60] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 51] [60] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 51] [60] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6616 := (m.poolC false [33, 43] [60] 0 1 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6624 := (m.poolC false [33, 51] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6676 := (m.poolC false [39, 43] [60] 0 1 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6684 := (m.poolC false [39, 51] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6696 := (m.poolC false [43, 51] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h26 h28 h30 h52 h64 h76 h84 h90 h93 h104 h111 h116 h117 h118 h127 h128
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u94 := (R u30 Z1500 30)
  have u47 := (R u111 Z2401 111)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have good : Claims4 f s40403 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,Z7037,(R u1 Z3 1)⟩,⟨(R u111 (R u71 Z749 71) 111),(R (R Z5174 u84 84) u117 117),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1743,(R (R Z5577 u93 93) u117 117),Z1743,Z1743⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6202,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R Z165 u12 12),(R (R Z4266 u26 26) u90 90),(R (R Z7459 u52 52) u116 116),(R Z165 u12 12)⟩,⟨(R Z966 u84 84),(R Z5307 u117 117),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1888,Z5670,Z1888,Z1888⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6370,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4696 u117 117),(R (R Z7732 u52 52) u116 116),(R u7 Z342 7)⟩,⟨Z1187,(R (R Z5373 u26 26) u90 90),Z1187,Z1187⟩,⟨(R u57 Z2102 57),(R Z5831 u127 127),(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨Z3328,(R Z6568 u28 28),Z3328,Z3328⟩⟩,⟨⟨(R u76 Z590 76),(R (R (R Z5057 u26 26) u84 84) u90 90),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5443,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2280,Z6046,Z2280,Z2280⟩,⟨Z3550,(R (R Z6804 u52 52) u116 116),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3861,(R (R Z7150 u52 52) u116 116),(R u65 Z23 65)⟩,⟨(R u76 Z791 76),(R (R Z5198 u26 26) u90 90),(R u76 Z791 76),(R u76 Z791 76)⟩,⟨Z1763,Z5595,Z1763,Z1763⟩,⟨Z2656,Z6244,Z2656,Z2656⟩⟩,⟨⟨Z267,(R (R Z4295 u26 26) u90 90),(R Z7512 u28 28),Z267⟩,⟨Z1044,(R (R Z5325 u26 26) u90 90),Z1044,Z1044⟩,⟨Z1928,(R Z5702 u117 117),Z1928,Z1928⟩,⟨(R u121 Z2964 121),Z6416,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4940 u26 26) u90 90),(R (R (R Z7764 u28 28) u52 52) u116 116),(R u65 Z422 65)⟩,⟨Z1228,(R (R (R Z5389 u26 26) u90 90) u127 127),Z1228,Z1228⟩,⟨(R Z2160 u58 58),(R Z5867 u127 127),(R Z2160 u58 58),(R Z2160 u58 58)⟩,⟨Z3382,(R (R Z6622 u52 52) u116 116),Z3382,Z3382⟩⟩,⟨⟨Z620,(R (R (R Z5081 u26 26) u84 84) u90 90),Z620,Z620⟩,⟨(R Z1600 u93 93),Z5485,(R Z1600 u93 93),(R Z1600 u93 93)⟩,⟨(R u111 Z2334 111),(R Z6082 u104 104),(R u111 Z2334 111),(R u111 Z2334 111)⟩,⟨Z3644,(R (R Z6843 u28 28) u104 104),Z3644,Z3644⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z4057 u26 26) u90 90),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u1 Z39 1)⟩,⟨(R u65 Z843 65),(R Z5221 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1808,(R Z5616 u127 127),Z1808,Z1808⟩,⟨Z2826,(R (R Z6288 u52 52) u116 116),Z2826,Z2826⟩⟩,⟨⟨Z298,Z4340,(R (R (R Z7595 u28 28) u52 52) u116 116),Z298⟩,⟨Z1103,(R (R Z5341 u26 26) u90 90),Z1103,Z1103⟩,⟨(R u7 Z1981 7),Z5750,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3047 121),Z6464,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z484,Z4961,(R (R (R Z7810 u52 52) u104 104) u116 116),Z484⟩,⟨Z1359,(R (R Z5405 u26 26) u90 90),Z1359,Z1359⟩,⟨Z2213,Z5976,Z2213,Z2213⟩,⟨Z3441,(R (R Z6668 u52 52) u116 116),Z3441,Z3441⟩⟩,⟨⟨Z657,(R (R (R Z5114 u84 84) u93 93) u127 127),Z657,Z657⟩,⟨(R (R Z1654 u94 94) u128 128),(R (R Z5517 u93 93) u117 117),(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u111 Z2432 111),Z6120,(R u111 Z2432 111),(R u111 Z2432 111)⟩,⟨Z3696,(R (R (R Z6876 u52 52) u104 104) u116 116),Z3696,Z3696⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4184 u84 84),(R Z7358 u28 28),(R u65 Z71 65)⟩,⟨(R (R Z911 u84 84) u90 90),Z5263,(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨Z1836,Z5640,Z1836,Z1836⟩,⟨(R (R Z2877 u117 117) u127 127),Z6326,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z326 71),Z4444,(R (R Z7676 u52 52) u116 116),(R u71 Z326 71)⟩,⟨(R u7 Z1145 7),(R (R Z5357 u26 26) u90 90),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2042,(R Z5783 u117 117),Z2042,Z2042⟩,⟨(R u126 (R u121 Z3156 121) 126),(R (R Z6526 u52 52) u116 116),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R u76 Z574 76),(R Z4990 u127 127),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1391,(R Z5424 u93 93),Z1391,Z1391⟩,⟨Z2253,(R Z6010 u104 104),Z2253,Z2253⟩,⟨Z3503,Z6741,Z3503,Z3503⟩⟩,⟨⟨(R Z704 u94 94),(R Z5150 u84 84),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨(R u65 Z1704 65),(R Z5544 u93 93),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u111 Z2484 111),(R (R Z6162 u52 52) u116 116),(R u111 Z2484 111),(R u111 Z2484 111)⟩,⟨Z3759,(R (R Z6957 u52 52) u116 116),Z3759,Z3759⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3823,Z7056,(R u1 Z7 1)⟩,⟨Z774,(R Z5184 u84 84),Z774,Z774⟩,⟨Z1750,(R (R Z5582 u93 93) u117 117),Z1750,Z1750⟩,⟨(R Z2611 u118 118),(R Z6214 u104 104),(R Z2611 u118 118),(R Z2611 u118 118)⟩⟩,⟨⟨(R Z190 u84 84),(R (R Z4275 u26 26) u90 90),Z7473,(R Z190 u84 84)⟩,⟨Z971,(R (R (R Z5313 u26 26) u90 90) u93 93),Z971,Z971⟩,⟨Z1897,Z5680,Z1897,Z1897⟩,⟨(R u121 Z2952 121),Z6380,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u71 Z362 71),(R (R (R Z4905 u26 26) u84 84) u90 90),(R Z7737 u28 28),(R u71 Z362 71)⟩,⟨Z1197,(R (R Z5377 u26 26) u90 90),Z1197,Z1197⟩,⟨(R u121 Z2119 121),Z5838,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3341,(R Z6584 u104 104),Z3341,Z3341⟩⟩,⟨⟨(R u76 Z594 76),(R (R Z5069 u84 84) u117 117),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨Z1554,Z5459,Z1554,Z1554⟩,⟨(R u76 Z2284 76),Z6056,(R u76 Z2284 76),(R u76 Z2284 76)⟩,⟨Z3598,Z6814,Z3598,Z3598⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,Z7162,(R u65 Z27 65)⟩,⟨Z798,(R (R Z5202 u26 26) u90 90),Z798,Z798⟩,⟨Z1770,Z5599,Z1770,Z1770⟩,⟨(R Z2660 u116 116),(R Z6256 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩⟩,⟨⟨Z271,(R (R (R Z4300 u26 26) u90 90) u117 117),(R Z7523 u28 28),Z271⟩,⟨(R Z1072 u117 117),(R (R (R Z5329 u26 26) u90 90) u93 93),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5707 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨Z3018,Z6428,Z3018,Z3018⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4944 u26 26) u90 90),(R (R Z7780 u52 52) u116 116),(R u65 Z431 65)⟩,⟨(R Z1233 u84 84),(R (R (R Z5393 u26 26) u90 90) u117 117),(R Z1233 u84 84),(R Z1233 u84 84)⟩,⟨Z2173,(R Z5872 u127 127),Z2173,Z2173⟩,⟨Z3388,(R Z6634 u104 104),Z3388,Z3388⟩⟩,⟨⟨Z626,(R (R (R Z5085 u26 26) u84 84) u90 90),Z626,Z626⟩,⟨(R Z1604 u127 127),(R Z5493 u127 127),(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R u126 Z2380 126),(R (R Z6094 u52 52) u116 116),(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3651,(R (R Z6854 u52 52) u116 116),Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4082,(R (R Z7276 u52 52) u116 116),(R u1 Z43 1)⟩,⟨(R u65 Z851 65),(R Z5227 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1816,Z5623,Z1816,Z1816⟩,⟨Z2833,Z6298,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z311 7),(R Z4372 u93 93),(R (R Z7621 u52 52) u116 116),(R u7 Z311 7)⟩,⟨(R Z1123 u94 94),(R (R Z5345 u26 26) u90 90),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u7 Z1993 7),Z5758,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z3060 121),Z6478,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R Z515 u12 12),(R Z4967 u93 93),(R Z7823 u104 104),(R Z515 u12 12)⟩,⟨Z1369,(R (R Z5409 u26 26) u90 90),Z1369,Z1369⟩,⟨(R u111 Z2226 111),Z5984,(R u111 Z2226 111),(R u111 Z2226 111)⟩,⟨Z3469,(R (R (R Z6682 u52 52) u104 104) u116 116),Z3469,Z3469⟩⟩,⟨⟨(R u30 Z666 30),(R Z5125 u84 84),(R u30 Z666 30),(R u30 Z666 30)⟩,⟨Z1659,(R Z5521 u93 93),Z1659,Z1659⟩,⟨(R (R u111 Z2448 111) u127 127),(R Z6130 u28 28),(R (R u111 Z2448 111) u127 127),(R (R u111 Z2448 111) u127 127)⟩,⟨Z3712,Z6892,Z3712,Z3712⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4206,(R (R Z7381 u52 52) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨Z917,Z5270,Z917,Z917⟩,⟨Z1853,(R (R Z5649 u117 117) u127 127),Z1853,Z1853⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z6334,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z330 71),Z4546,(R (R (R Z7695 u28 28) u52 52) u116 116),(R u71 Z330 71)⟩,⟨(R u71 Z1158 71),(R (R Z5361 u26 26) u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2050,(R Z5792 u117 117),Z2050,Z2050⟩,⟨(R (R (R Z3232 u47 47) u61 61) u64 64),(R Z6536 u28 28),(R (R (R Z3232 u47 47) u61 61) u64 64),(R (R (R Z3232 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z578 76),(R Z5011 u127 127),(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1427,(R Z5429 u93 93),Z1427,Z1427⟩,⟨(R Z2267 u12 12),(R (R Z6022 u52 52) u116 116),(R Z2267 u12 12),(R Z2267 u12 12)⟩,⟨Z3512,(R (R Z6762 u52 52) u116 116),Z3512,Z3512⟩⟩,⟨⟨(R u7 Z713 7),(R (R Z5156 u84 84) u127 127),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1720,(R (R Z5550 u93 93) u127 127),Z1720,Z1720⟩,⟨(R u57 Z2509 57),Z6172,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3775,(R Z6987 u104 104),Z3775,Z3775⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3829,Z7070,(R u1 Z15 1)⟩,⟨(R Z781 u12 12),(R (R (R Z5189 u84 84) u117 117) u127 127),(R Z781 u12 12),(R Z781 u12 12)⟩,⟨Z1755,(R (R Z5586 u93 93) u127 127),Z1755,Z1755⟩,⟨Z2633,(R (R Z6226 u52 52) u116 116),Z2633,Z2633⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4280 u26 26) u90 90),(R (R Z7484 u52 52) u116 116),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R Z992 u28 28) u52 52),(R (R Z5317 u26 26) u90 90),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,⟨(R Z1918 u117 117),(R Z5689 u117 117),(R Z1918 u117 117),(R Z1918 u117 117)⟩,⟨(R u121 Z2956 121),(R (R Z6394 u52 52) u116 116),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u71 Z368 71),Z4926,(R (R Z7743 u28 28) u104 104),(R u71 Z368 71)⟩,⟨Z1206,(R (R (R Z5381 u26 26) u90 90) u127 127),Z1206,Z1206⟩,⟨(R u121 Z2126 121),(R Z5847 u117 117),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3355,(R (R Z6596 u52 52) u116 116),Z3355,Z3355⟩⟩,⟨⟨(R u76 Z598 76),(R (R (R Z5073 u26 26) u84 84) u90 90),(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1566,Z5467,Z1566,Z1566⟩,⟨(R u76 Z2288 76),(R Z6064 u28 28),(R u76 Z2288 76),(R u76 Z2288 76)⟩,⟨Z3613,Z6831,Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,Z7173,(R u65 Z31 65)⟩,⟨(R u76 Z803 76),(R (R Z5206 u26 26) u90 90),(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1790,Z5606,Z1790,Z1790⟩,⟨(R Z2664 u116 116),Z6266,(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨Z290,(R (R Z4307 u26 26) u90 90),(R Z7547 u104 104),Z290⟩,⟨Z1076,(R (R (R Z5333 u26 26) u90 90) u93 93),Z1076,Z1076⟩,⟨Z1957,Z5725,Z1957,Z1957⟩,⟨(R u57 Z3022 57),Z6436,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z461 u12 12) u26 26),(R (R (R Z4948 u26 26) u90 90) u117 117),(R (R Z7792 u52 52) u116 116),(R (R Z461 u12 12) u26 26)⟩,⟨(R u57 Z1251 57),(R (R Z5397 u26 26) u90 90),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2185,Z5960,Z2185,Z2185⟩,⟨Z3415,(R (R Z6646 u52 52) u116 116),Z3415,Z3415⟩⟩,⟨⟨Z647,(R (R Z5101 u84 84) u127 127),Z647,Z647⟩,⟨(R u30 Z1609 30),(R Z5503 u117 117),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R u126 Z2388 126),Z6104,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3671,(R (R Z6861 u52 52) u116 116),Z3671,Z3671⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4121 u84 84),(R (R Z7292 u52 52) u116 116),(R u65 Z63 65)⟩,⟨Z859,Z5237,Z859,Z859⟩,⟨Z1820,Z5629,Z1820,Z1820⟩,⟨Z2839,Z6308,Z2839,Z2839⟩⟩,⟨⟨(R u7 Z317 7),(R Z4392 u93 93),(R Z7633 u28 28),(R u7 Z317 7)⟩,⟨(R (R Z1128 u94 94) u118 118),(R (R Z5349 u26 26) u90 90),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨(R u71 Z2019 71),Z5771,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),Z6492,(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z520 76),(R Z4974 u93 93),(R (R (R Z7835 u52 52) u104 104) u116 116),(R u76 Z520 76)⟩,⟨Z1375,(R (R (R Z5413 u26 26) u90 90) u117 117),Z1375,Z1375⟩,⟨Z2239,(R Z5992 u28 28),Z2239,Z2239⟩,⟨Z3473,(R (R Z6696 u52 52) u116 116),Z3473,Z3473⟩⟩,⟨⟨Z687,(R Z5132 u84 84),Z687,Z687⟩,⟨(R u65 Z1689 65),(R Z5529 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R u111 Z2452 111) u127 127),Z6140,(R (R u111 Z2452 111) u127 127),(R (R u111 Z2452 111) u127 127)⟩,⟨Z3722,Z6919,Z3722,Z3722⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4252 u127 127),Z7400,(R u71 (R u65 Z126 65) 71)⟩,⟨Z938,(R Z5276 u127 127),Z938,Z938⟩,⟨(R (R Z1867 u104 104) u116 116),Z5655,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,⟨(R (R (R Z2928 u104 104) u118 118) u128 128),Z6352,(R (R (R Z2928 u104 104) u118 118) u128 128),(R (R (R Z2928 u104 104) u118 118) u128 128)⟩⟩,⟨⟨Z334,Z4556,(R (R Z7710 u52 52) u116 116),Z334⟩,⟨(R u71 Z1167 71),(R (R Z5365 u26 26) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2055,Z5799,Z2055,Z2055⟩,⟨Z3318,(R Z6546 u28 28),Z3318,Z3318⟩⟩,⟨⟨(R u76 Z582 76),Z5022,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨(R u30 Z1449 30),Z5434,(R u30 Z1449 30),(R u30 Z1449 30)⟩,⟨(R u76 Z2272 76),Z6030,(R u76 Z2272 76),(R u76 Z2272 76)⟩,⟨Z3521,Z6780,Z3521,Z3521⟩⟩,⟨⟨(R u71 Z733 71),(R Z5165 u84 84),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1729,(R Z5563 u93 93),Z1729,Z1729⟩,⟨(R u121 Z2541 121),Z6180,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3782,(R (R (R Z6999 u28 28) u52 52) u116 116),Z3782,Z3782⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R (R Z7126 u52 52) u116 116),(R u65 Z19 65)⟩,⟨(R u76 Z785 76),(R (R (R Z5194 u26 26) u90 90) u93 93),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨Z1759,Z5590,Z1759,Z1759⟩,⟨(R Z2638 u52 52),Z6236,(R Z2638 u52 52),(R Z2638 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4288 u26 26) u90 90),Z7497,(R u71 (R u65 Z232 65) 71)⟩,⟨Z1023,(R (R Z5321 u26 26) u90 90),Z1023,Z1023⟩,⟨(R Z1922 u117 117),Z5696,(R Z1922 u117 117),(R Z1922 u117 117)⟩,⟨(R u121 Z2960 121),Z6404,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4936 u127 127),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u1 Z398 1)⟩,⟨Z1217,(R (R Z5385 u26 26) u90 90),Z1217,Z1217⟩,⟨Z2140,(R Z5856 u127 127),Z2140,Z2140⟩,⟨Z3373,(R Z6610 u104 104),Z3373,Z3373⟩⟩,⟨⟨Z606,(R (R (R Z5077 u26 26) u84 84) u90 90),Z606,Z606⟩,⟨Z1574,Z5481,Z1574,Z1574⟩,⟨(R (R (R Z2318 u46 46) u47 47) u61 61),Z6074,(R (R (R Z2318 u46 46) u47 47) u61 61),(R (R (R Z2318 u46 46) u47 47) u61 61)⟩,⟨Z3635,(R (R Z6837 u52 52) u116 116),Z3635,Z3635⟩⟩⟩,⟨⟨⟨Z35,Z3885,(R (R Z7225 u52 52) u116 116),Z35⟩,⟨(R u1 Z814 1),Z5215,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1796,Z5611,Z1796,Z1796⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z6276 u104 104),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z294,(R Z4313 u93 93),(R Z7578 u28 28),Z294⟩,⟨(R u30 Z1081 30),(R (R (R Z5337 u26 26) u90 90) u93 93),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R (R Z1974 u104 104) u118 118),Z5741,(R (R Z1974 u104 104) u118 118),(R (R Z1974 u104 104) u118 118)⟩,⟨(R u57 Z3032 57),Z6452,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z473,(R Z4952 u93 93),(R (R Z7801 u52 52) u116 116),Z473⟩,⟨Z1341,(R (R Z5401 u26 26) u90 90),Z1341,Z1341⟩,⟨Z2189,Z5968,Z2189,Z2189⟩,⟨Z3425,(R Z6656 u104 104),Z3425,Z3425⟩⟩,⟨⟨Z652,(R (R Z5108 u84 84) u93 93),Z652,Z652⟩,⟨Z1638,(R Z5510 u93 93),Z1638,Z1638⟩,⟨(R u126 Z2394 126),Z6112,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3689,(R (R Z6867 u52 52) u116 116),Z3689,Z3689⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4171 u84 84),Z7300,(R u65 Z67 65)⟩,⟨(R Z885 u26 26),Z5248,(R Z885 u26 26),(R Z885 u26 26)⟩,⟨Z1827,Z5635,Z1827,Z1827⟩,⟨(R (R Z2872 u117 117) u127 127),Z6316,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z321 71),(R (R Z4408 u93 93) u117 117),(R (R (R Z7650 u28 28) u52 52) u116 116),(R u71 Z321 71)⟩,⟨(R u7 Z1137 7),(R (R Z5353 u26 26) u90 90),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2035,(R Z5778 u127 127),Z2035,Z2035⟩,⟨(R (R Z3119 u116 116) u128 128),Z6508,(R (R Z3119 u116 116) u128 128),(R (R Z3119 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z526 76),Z4981,(R (R (R Z7848 u52 52) u104 104) u116 116),(R u76 Z526 76)⟩,⟨Z1384,(R (R (R Z5417 u26 26) u90 90) u127 127),Z1384,Z1384⟩,⟨Z2245,Z6000,Z2245,Z2245⟩,⟨Z3495,Z6716,Z3495,Z3495⟩⟩,⟨⟨(R Z699 u94 94),(R (R Z5144 u84 84) u117 117),(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R u65 Z1698 65),(R Z5539 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R (R (R Z2475 u46 46) u47 47) u64 64),Z6148,(R (R (R Z2475 u46 46) u47 47) u64 64),(R (R (R Z2475 u46 46) u47 47) u64 64)⟩,⟨Z3738,Z6934,Z3738,Z3738⟩⟩⟩,⟨⟨⟨Z160,(R (R (R Z4259 u26 26) u90 90) u93 93),(R (R Z7442 u52 52) u116 116),Z160⟩,⟨Z943,(R Z5297 u127 127),Z943,Z943⟩,⟨Z1871,Z5663,Z1871,Z1871⟩,⟨(R u57 Z2940 57),(R Z6362 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u7 Z338 7),Z4596,Z7717,(R u7 Z338 7)⟩,⟨(R u71 Z1174 71),(R (R (R Z5369 u26 26) u90 90) u117 117),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2089 57),Z5820,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3322,(R Z6554 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R u76 Z586 76),(R Z5050 u127 127),(R u76 Z586 76),(R u76 Z586 76)⟩,⟨(R u62 (R u30 Z1504 30) 62),(R Z5439 u117 117),(R u62 (R u30 Z1504 30) 62),(R u62 (R u30 Z1504 30) 62)⟩,⟨Z2276,Z6038,Z2276,Z2276⟩,⟨Z3545,(R (R Z6791 u52 52) u116 116),Z3545,Z3545⟩⟩,⟨⟨(R u71 Z742 71),(R Z5169 u84 84),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1735,(R (R Z5568 u93 93) u117 117),Z1735,Z1735⟩,⟨(R Z2556 u117 117),Z6192,(R Z2556 u117 117),(R Z2556 u117 117)⟩,⟨Z3787,(R (R Z7025 u52 52) u116 116),Z3787,Z3787⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R (R Z7051 u52 52) u116 116),(R u1 Z4 1)⟩,⟨(R u111 (R u71 Z751 71) 111),(R Z5175 u84 84),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1744,(R Z5578 u93 93),Z1744,Z1744⟩,⟨Z2596,Z6206,Z2596,Z2596⟩⟩,⟨⟨(R Z166 u12 12),(R (R Z4267 u26 26) u90 90),(R (R Z7466 u52 52) u116 116),(R Z166 u12 12)⟩,⟨(R Z967 u84 84),(R (R Z5309 u117 117) u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1893,(R Z5671 u127 127),Z1893,Z1893⟩,⟨(R u121 Z2949 121),Z6374,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u7 Z343 7),Z4700,(R Z7733 u28 28),(R u7 Z343 7)⟩,⟨Z1191,(R (R Z5374 u26 26) u90 90),Z1191,Z1191⟩,⟨(R u121 Z2112 121),(R Z5832 u117 117),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨Z3335,Z6572,Z3335,Z3335⟩⟩,⟨⟨(R u76 Z591 76),(R Z5063 u84 84),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5446,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u76 Z2281 76),Z6048,(R u76 Z2281 76),(R u76 Z2281 76)⟩,⟨Z3572,(R Z6808 u28 28),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3862,(R (R Z7156 u52 52) u116 116),(R u65 Z24 65)⟩,⟨(R u76 Z795 76),(R (R Z5199 u26 26) u90 90),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨Z1764,Z5596,Z1764,Z1764⟩,⟨Z2657,Z6248,Z2657,Z2657⟩⟩,⟨⟨Z268,(R (R (R Z4297 u26 26) u90 90) u117 117),Z7518,Z268⟩,⟨Z1046,(R (R (R Z5326 u26 26) u90 90) u127 127),Z1046,Z1046⟩,⟨Z1931,(R (R Z5704 u117 117) u127 127),Z1931,Z1931⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6418,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4941 u26 26) u90 90),(R (R (R Z7768 u28 28) u52 52) u116 116),(R u65 Z424 65)⟩,⟨(R Z1229 u84 84),(R (R Z5390 u26 26) u90 90),(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z5868 u127 127),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨Z3384,(R (R Z6624 u52 52) u116 116),Z3384,Z3384⟩⟩,⟨⟨Z621,(R (R (R Z5082 u26 26) u84 84) u90 90),Z621,Z621⟩,⟨(R (R Z1601 u93 93) u127 127),(R Z5487 u127 127),(R (R Z1601 u93 93) u127 127),(R (R Z1601 u93 93) u127 127)⟩,⟨(R u111 Z2336 111),(R Z6084 u104 104),(R u111 Z2336 111),(R u111 Z2336 111)⟩,⟨Z3645,(R Z6844 u28 28),Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4059 u26 26) u90 90),(R (R Z7263 u52 52) u116 116),(R u1 Z40 1)⟩,⟨(R u65 Z845 65),(R Z5222 u93 93),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1813,Z5618,Z1813,Z1813⟩,⟨Z2827,Z6292,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z304 7),Z4344,(R (R Z7603 u52 52) u116 116),(R u7 Z304 7)⟩,⟨Z1105,(R (R Z5342 u26 26) u90 90),Z1105,Z1105⟩,⟨(R u7 Z1984 7),Z5753,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u121 Z3048 121),Z6468,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4962 u117 117),(R (R Z7813 u52 52) u116 116),(R Z491 u90 90)⟩,⟨(R Z1362 u28 28),(R (R Z5406 u26 26) u90 90),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R u111 Z2220 111),Z5978,(R u111 Z2220 111),(R u111 Z2220 111)⟩,⟨Z3443,Z6672,Z3443,Z3443⟩⟩,⟨⟨(R u30 Z658 30),(R Z5118 u84 84),(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R (R Z1655 u94 94) u128 128),(R Z5518 u93 93),(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨(R u111 Z2434 111),Z6122,(R u111 Z2434 111),(R u111 Z2434 111)⟩,⟨Z3707,(R (R Z6879 u52 52) u116 116),Z3707,Z3707⟩⟩⟩,⟨⟨⟨Z88,(R (R Z4192 u26 26) u90 90),(R (R (R Z7360 u28 28) u52 52) u116 116),Z88⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5264 u117 117),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R Z1842 u52 52),Z5644,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2878,Z6328,Z2878,Z2878⟩⟩,⟨⟨(R u71 Z327 71),(R Z4453 u117 117),(R (R (R Z7680 u52 52) u104 104) u116 116),(R u71 Z327 71)⟩,⟨(R u7 Z1146 7),(R (R Z5358 u26 26) u90 90),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2044,(R (R Z5785 u117 117) u127 127),Z2044,Z2044⟩,⟨(R u126 Z3198 126),(R (R Z6528 u52 52) u116 116),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u76 Z575 76),Z4992,(R u76 Z575 76),(R u76 Z575 76)⟩,⟨Z1392,(R Z5426 u93 93),Z1392,Z1392⟩,⟨Z2254,(R Z6012 u104 104),Z2254,Z2254⟩,⟨Z3505,(R Z6743 u104 104),Z3505,Z3505⟩⟩,⟨⟨Z705,(R Z5151 u84 84),Z705,Z705⟩,⟨Z1712,(R Z5545 u93 93),Z1712,Z1712⟩,⟨(R u111 Z2487 111),(R (R Z6164 u52 52) u116 116),(R u111 Z2487 111),(R u111 Z2487 111)⟩,⟨Z3760,(R (R Z6969 u52 52) u116 116),Z3760,Z3760⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3826,Z7057,(R u1 Z12 1)⟩,⟨Z778,(R (R Z5186 u84 84) u127 127),Z778,Z778⟩,⟨Z1752,(R (R (R Z5583 u93 93) u117 117) u127 127),Z1752,Z1752⟩,⟨(R (R Z2612 u116 116) u118 118),(R Z6216 u104 104),(R (R Z2612 u116 116) u118 118),(R (R Z2612 u116 116) u118 118)⟩⟩,⟨⟨Z194,(R (R Z4276 u26 26) u90 90),(R (R Z7477 u52 52) u116 116),Z194⟩,⟨Z973,(R (R Z5314 u26 26) u90 90),Z973,Z973⟩,⟨Z1898,(R Z5683 u117 117),Z1898,Z1898⟩,⟨(R u121 Z2953 121),(R Z6382 u104 104),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4921 u26 26) u90 90),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u71 Z363 71)⟩,⟨Z1200,(R (R (R Z5378 u26 26) u90 90) u117 117),Z1200,Z1200⟩,⟨(R u121 Z2121 121),(R Z5843 u117 117),(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3351,Z6586,Z3351,Z3351⟩⟩,⟨⟨(R u76 Z595 76),(R Z5070 u84 84),(R u76 Z595 76),(R u76 Z595 76)⟩,⟨Z1557,(R Z5460 u117 117),Z1557,Z1557⟩,⟨Z2285,Z6058,Z2285,Z2285⟩,⟨Z3609,(R (R Z6816 u52 52) u116 116),Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R (R (R Z7165 u52 52) u104 104) u116 116),(R u65 Z28 65)⟩,⟨Z799,(R (R Z5203 u26 26) u90 90),Z799,Z799⟩,⟨Z1773,Z5601,Z1773,Z1773⟩,⟨(R Z2661 u116 116),Z6260,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨Z287,(R (R Z4303 u26 26) u90 90),(R (R (R Z7529 u28 28) u52 52) u116 116),Z287⟩,⟨(R (R Z1073 u93 93) u117 117),(R (R (R Z5330 u26 26) u90 90) u93 93),(R (R Z1073 u93 93) u117 117),(R (R Z1073 u93 93) u117 117)⟩,⟨(R (R Z1949 u46 46) u54 54),Z5710,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u57 Z3019 57),(R Z6430 u104 104),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z436,(R (R Z4945 u26 26) u90 90),Z7781,Z436⟩,⟨(R Z1234 u84 84),(R (R Z5394 u26 26) u90 90),(R Z1234 u84 84),(R Z1234 u84 84)⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨Z3390,(R Z6636 u104 104),Z3390,Z3390⟩⟩,⟨⟨Z629,(R (R (R Z5086 u26 26) u84 84) u90 90),Z629,Z629⟩,⟨(R (R Z1605 u93 93) u127 127),(R Z5499 u117 117),(R (R Z1605 u93 93) u127 127),(R (R Z1605 u93 93) u127 127)⟩,⟨(R u126 Z2382 126),Z6098,(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3658,Z6856,Z3658,Z3658⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4086,(R (R Z7281 u52 52) u116 116),(R u1 Z44 1)⟩,⟨(R u65 Z853 65),(R Z5230 u93 93),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1817,Z5626,Z1817,Z1817⟩,⟨Z2834,Z6300,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R Z4380 u93 93),(R (R (R Z7625 u52 52) u104 104) u116 116),(R u7 Z314 7)⟩,⟨(R (R Z1124 u94 94) u118 118),(R (R Z5346 u26 26) u90 90),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨(R u7 Z1996 7),Z5759,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z3071,Z6480,Z3071,Z3071⟩⟩,⟨⟨(R Z517 u12 12),(R Z4968 u93 93),(R (R (R Z7825 u52 52) u104 104) u116 116),(R Z517 u12 12)⟩,⟨Z1370,(R (R Z5410 u26 26) u90 90),Z1370,Z1370⟩,⟨Z2230,Z5986,Z2230,Z2230⟩,⟨Z3470,(R (R (R Z6684 u52 52) u104 104) u116 116),Z3470,Z3470⟩⟩,⟨⟨Z679,(R (R Z5126 u84 84) u127 127),Z679,Z679⟩,⟨(R u1 Z1663 1),(R Z5522 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u111 Z2449 111),Z6134,(R u111 Z2449 111),(R u111 Z2449 111)⟩,⟨Z3713,(R (R Z6899 u52 52) u116 116),Z3713,Z3713⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4236,Z7384,(R u7 (R u1 Z101 1) 7)⟩,⟨Z919,Z5272,Z919,Z919⟩,⟨Z1859,Z5650,Z1859,Z1859⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z6342 u52 52) u116 116),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z331 71),Z4548,(R (R Z7703 u52 52) u116 116),(R u71 Z331 71)⟩,⟨(R u71 Z1161 71),(R (R (R Z5362 u26 26) u90 90) u127 127),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2052,Z5793,Z2052,Z2052⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z6538 u28 28),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z579 76),Z5012,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨(R u76 Z1430 76),(R (R Z5430 u93 93) u127 127),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨Z2269,(R (R Z6024 u52 52) u116 116),Z2269,Z2269⟩,⟨Z3515,Z6772,Z3515,Z3515⟩⟩,⟨⟨(R u7 Z716 7),(R Z5157 u84 84),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1723,(R Z5552 u93 93),Z1723,Z1723⟩,⟨(R u57 Z2512 57),Z6174,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3776,(R (R Z6990 u52 52) u116 116),Z3776,Z3776⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3830,Z7073,(R u1 Z16 1)⟩,⟨Z782,(R Z5190 u84 84),Z782,Z782⟩,⟨Z1756,Z5587,Z1756,Z1756⟩,⟨(R Z2634 u52 52),(R (R Z6228 u52 52) u116 116),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z4283 u26 26) u90 90),(R (R Z7488 u52 52) u116 116),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z994 u28 28) u52 52),(R (R Z5318 u26 26) u90 90),(R (R Z994 u28 28) u52 52),(R (R Z994 u28 28) u52 52)⟩,⟨Z1919,Z5690,Z1919,Z1919⟩,⟨(R u121 Z2957 121),(R (R Z6396 u52 52) u116 116),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z387,Z4927,(R (R (R Z7746 u28 28) u52 52) u116 116),Z387⟩,⟨Z1207,(R (R Z5382 u26 26) u90 90),Z1207,Z1207⟩,⟨(R u121 Z2128 121),Z5850,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3357,Z6600,Z3357,Z3357⟩⟩,⟨⟨Z599,(R (R (R (R Z5074 u26 26) u84 84) u90 90) u93 93),Z599,Z599⟩,⟨Z1569,(R Z5472 u127 127),Z1569,Z1569⟩,⟨Z2289,Z6068,Z2289,Z2289⟩,⟨Z3620,Z6832,Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R (R Z7186 u52 52) u116 116),(R u65 Z32 65)⟩,⟨Z804,(R (R (R Z5207 u26 26) u90 90) u127 127),Z804,Z804⟩,⟨Z1791,(R Z5607 u127 127),Z1791,Z1791⟩,⟨Z2665,Z6268,Z2665,Z2665⟩⟩,⟨⟨Z291,(R (R Z4308 u26 26) u90 90),(R (R Z7550 u52 52) u116 116),Z291⟩,⟨Z1077,(R (R (R Z5334 u26 26) u90 90) u93 93),Z1077,Z1077⟩,⟨Z1968,Z5729,Z1968,Z1968⟩,⟨(R u57 Z3029 57),(R (R Z6442 u52 52) u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R Z462 u12 12),(R (R Z4949 u26 26) u90 90),(R (R Z7796 u52 52) u116 116),(R Z462 u12 12)⟩,⟨(R u121 Z1276 121),(R (R Z5398 u26 26) u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2186,Z5962,Z2186,Z2186⟩,⟨Z3417,(R (R Z6648 u52 52) u116 116),Z3417,Z3417⟩⟩,⟨⟨(R Z649 u93 93),(R (R Z5102 u84 84) u93 93),(R Z649 u93 93),(R Z649 u93 93)⟩,⟨Z1614,(R (R Z5505 u117 117) u127 127),Z1614,Z1614⟩,⟨(R u126 Z2390 126),Z6106,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3672,Z6863,Z3672,Z3672⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4123 u84 84),Z7294,(R u65 Z64 65)⟩,⟨Z864,(R Z5243 u117 117),Z864,Z864⟩,⟨Z1822,Z5630,Z1822,Z1822⟩,⟨Z2842,(R Z6310 u28 28),Z2842,Z2842⟩⟩,⟨⟨(R u71 Z318 71),(R Z4397 u93 93),(R (R Z7641 u52 52) u116 116),(R u71 Z318 71)⟩,⟨Z1129,(R (R Z5350 u26 26) u90 90),Z1129,Z1129⟩,⟨(R u111 (R u71 Z2021 71) 111),Z5772,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z6496 u28 28),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R u76 Z522 76),(R (R Z4975 u93 93) u117 117),(R (R Z7838 u52 52) u116 116),(R u76 Z522 76)⟩,⟨Z1376,(R (R (R (R Z5414 u26 26) u90 90) u117 117) u127 127),Z1376,Z1376⟩,⟨Z2242,Z5994,Z2242,Z2242⟩,⟨Z3475,Z6700,Z3475,Z3475⟩⟩,⟨⟨Z689,(R Z5138 u84 84),Z689,Z689⟩,⟨(R u65 Z1692 65),(R Z5530 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R u111 Z2453 111) u127 127),Z6142,(R (R u111 Z2453 111) u127 127),(R (R u111 Z2453 111) u127 127)⟩,⟨Z3732,Z6920,Z3732,Z3732⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z4254 u26 26) u90 90),(R (R Z7409 u52 52) u116 116),(R u71 (R u65 Z127 65) 71)⟩,⟨Z940,Z5278,Z940,Z940⟩,⟨(R Z1868 u116 116),Z5656,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R (R Z2929 u104 104) u116 116) u128 128),Z6354,(R (R (R Z2929 u104 104) u116 116) u128 128),(R (R (R Z2929 u104 104) u116 116) u128 128)⟩⟩,⟨⟨(R u7 Z335 7),Z4562,Z7711,(R u7 Z335 7)⟩,⟨(R u71 Z1169 71),(R (R Z5366 u26 26) u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2056,Z5800,Z2056,Z2056⟩,⟨Z3319,(R Z6548 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u76 Z583 76),Z5037,(R u76 Z583 76),(R u76 Z583 76)⟩,⟨(R u30 Z1450 30),Z5435,(R u30 Z1450 30),(R u30 Z1450 30)⟩,⟨Z2273,Z6032,Z2273,Z2273⟩,⟨Z3522,Z6782,Z3522,Z3522⟩⟩,⟨⟨(R u71 Z736 71),(R Z5166 u84 84),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1731,(R Z5564 u93 93),Z1731,Z1731⟩,⟨(R u121 Z2542 121),Z6182,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3783,(R (R Z7014 u52 52) u116 116),Z3783,Z3783⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3858,Z7127,(R u65 Z20 65)⟩,⟨Z787,(R (R Z5195 u26 26) u90 90),Z787,Z787⟩,⟨Z1760,Z5591,Z1760,Z1760⟩,⟨Z2651,Z6238,Z2651,Z2651⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4290 u26 26) u90 90),(R (R Z7499 u52 52) u116 116),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1027,(R (R Z5322 u26 26) u90 90),Z1027,Z1027⟩,⟨(R Z1923 u117 117),(R Z5698 u117 117),(R Z1923 u117 117),(R Z1923 u117 117)⟩,⟨(R u121 Z2961 121),Z6408,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4937 u26 26) u90 90),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u65 Z415 65)⟩,⟨Z1222,(R (R (R Z5386 u26 26) u90 90) u117 117),Z1222,Z1222⟩,⟨Z2151,(R Z5863 u117 117),Z2151,Z2151⟩,⟨Z3375,(R Z6612 u104 104),Z3375,Z3375⟩⟩,⟨⟨Z609,(R (R (R Z5078 u26 26) u84 84) u90 90),Z609,Z609⟩,⟨Z1578,Z5482,Z1578,Z1578⟩,⟨(R (R (R Z2319 u46 46) u47 47) u61 61),Z6076,(R (R (R Z2319 u46 46) u47 47) u61 61),(R (R (R Z2319 u46 46) u47 47) u61 61)⟩,⟨Z3639,(R Z6839 u28 28),Z3639,Z3639⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z3918 u93 93),(R (R Z7236 u52 52) u116 116),(R u1 Z36 1)⟩,⟨(R u1 Z817 1),Z5217,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1797,Z5612,Z1797,Z1797⟩,⟨(R (R Z2743 u54 54) u61 61),Z6278,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z295,(R Z4316 u93 93),Z7581,Z295⟩,⟨Z1082,(R (R (R Z5338 u26 26) u90 90) u93 93),Z1082,Z1082⟩,⟨(R Z1975 u118 118),(R Z5742 u127 127),(R Z1975 u118 118),(R Z1975 u118 118)⟩,⟨(R u57 Z3033 57),(R Z6454 u28 28),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u76 Z477 76),Z4953,Z7802,(R u76 Z477 76)⟩,⟨Z1352,(R (R (R Z5402 u26 26) u90 90) u127 127),Z1352,Z1352⟩,⟨Z2198,Z5970,Z2198,Z2198⟩,⟨Z3427,Z6658,Z3427,Z3427⟩⟩,⟨⟨Z653,(R (R Z5110 u84 84) u93 93),Z653,Z653⟩,⟨Z1640,(R Z5511 u93 93),Z1640,Z1640⟩,⟨(R u111 Z2428 111),Z6114,(R u111 Z2428 111),(R u111 Z2428 111)⟩,⟨Z3690,(R Z6869 u104 104),Z3690,Z3690⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4172 u84 84),(R (R Z7305 u52 52) u116 116),(R u65 Z68 65)⟩,⟨Z887,Z5251,Z887,Z887⟩,⟨Z1829,Z5636,Z1829,Z1829⟩,⟨(R (R Z2873 u117 117) u127 127),Z6318,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z322 71),(R (R Z4420 u93 93) u127 127),(R Z7668 u104 104),(R u71 Z322 71)⟩,⟨(R u7 Z1139 7),(R (R Z5354 u26 26) u90 90),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2036,(R Z5779 u117 117),Z2036,Z2036⟩,⟨(R Z3120 u128 128),Z6512,(R Z3120 u128 128),(R Z3120 u128 128)⟩⟩,⟨⟨(R u76 Z529 76),Z4983,(R (R Z7851 u52 52) u116 116),(R u76 Z529 76)⟩,⟨Z1388,(R Z5418 u93 93),Z1388,Z1388⟩,⟨Z2247,Z6002,Z2247,Z2247⟩,⟨Z3498,Z6724,Z3498,Z3498⟩⟩,⟨⟨(R Z701 u94 94),(R Z5145 u84 84),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R u65 Z1700 65),(R Z5540 u93 93),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R (R (R Z2477 u46 46) u47 47) u64 64),(R Z6150 u104 104),(R (R (R Z2477 u46 46) u47 47) u64 64),(R (R (R Z2477 u46 46) u47 47) u64 64)⟩,⟨Z3739,Z6937,Z3739,Z3739⟩⟩⟩,⟨⟨⟨(R Z162 u12 12),(R (R (R Z4260 u26 26) u90 90) u93 93),(R Z7444 u28 28),(R Z162 u12 12)⟩,⟨Z958,(R Z5303 u117 117),Z958,Z958⟩,⟨Z1876,Z5665,Z1876,Z1876⟩,⟨(R u57 Z2941 57),(R Z6364 u28 28),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨(R u7 Z339 7),Z4614,(R (R Z7721 u52 52) u116 116),(R u7 Z339 7)⟩,⟨(R u71 Z1175 71),(R (R Z5370 u26 26) u90 90),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2093 57),Z5823,(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z3323,(R Z6556 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u76 Z587 76),(R Z5051 u117 117),(R u76 Z587 76),(R u76 Z587 76)⟩,⟨(R u62 (R u30 Z1509 30) 62),Z5440,(R u62 (R u30 Z1509 30) 62),(R u62 (R u30 Z1509 30) 62)⟩,⟨(R u76 Z2277 76),Z6040,(R u76 Z2277 76),(R u76 Z2277 76)⟩,⟨Z3546,(R Z6796 u28 28),Z3546,Z3546⟩⟩,⟨⟨(R u71 Z745 71),(R Z5170 u84 84),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1736,(R Z5570 u93 93),Z1736,Z1736⟩,⟨Z2560,(R Z6194 u28 28),Z2560,Z2560⟩,⟨Z3789,(R (R (R Z7029 u52 52) u104 104) u116 116),Z3789,Z3789⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,Z7054,(R u1 Z5 1)⟩,⟨Z758,(R Z5176 u84 84),Z758,Z758⟩,⟨Z1746,(R (R Z5580 u93 93) u127 127),Z1746,Z1746⟩,⟨(R (R Z2607 u116 116) u118 118),Z6208,(R (R Z2607 u116 116) u118 118),(R (R Z2607 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z178 76),(R (R Z4272 u26 26) u90 90),Z7467,(R u76 Z178 76)⟩,⟨(R Z968 u84 84),Z5310,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1894,Z5673,Z1894,Z1894⟩,⟨(R u121 Z2950 121),Z6376,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R u7 Z344 7),(R Z4716 u117 117),(R Z7734 u28 28),(R u7 Z344 7)⟩,⟨Z1193,(R (R Z5375 u26 26) u90 90),Z1193,Z1193⟩,⟨(R u121 Z2115 121),(R (R Z5834 u117 117) u127 127),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3337,Z6576,Z3337,Z3337⟩⟩,⟨⟨(R u76 Z592 76),(R Z5067 u84 84),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨(R u30 (R Z1521 u26 26) 30),(R Z5450 u117 117),(R u30 (R Z1521 u26 26) 30),(R u30 (R Z1521 u26 26) 30)⟩,⟨Z2282,Z6050,Z2282,Z2282⟩,⟨Z3575,Z6811,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,Z7157,(R u65 Z25 65)⟩,⟨(R u76 Z796 76),(R (R Z5200 u26 26) u90 90),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨Z1765,(R Z5597 u127 127),Z1765,Z1765⟩,⟨Z2658,Z6252,Z2658,Z2658⟩⟩,⟨⟨Z269,(R (R (R Z4298 u26 26) u90 90) u117 117),(R (R Z7520 u52 52) u116 116),Z269⟩,⟨Z1047,(R (R (R Z5327 u26 26) u90 90) u93 93),Z1047,Z1047⟩,⟨Z1937,Z5705,Z1937,Z1937⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6420,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4942 u26 26) u90 90),Z7775,(R u65 Z427 65)⟩,⟨(R Z1230 u84 84),(R (R Z5391 u26 26) u90 90),(R Z1230 u84 84),(R Z1230 u84 84)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5869 u117 117),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨Z3385,Z6628,Z3385,Z3385⟩⟩,⟨⟨Z623,(R (R (R Z5083 u26 26) u84 84) u90 90),Z623,Z623⟩,⟨(R (R Z1602 u93 93) u127 127),Z5488,(R (R Z1602 u93 93) u127 127),(R (R Z1602 u93 93) u127 127)⟩,⟨Z2346,Z6086,Z2346,Z2346⟩,⟨Z3647,(R (R (R Z6846 u28 28) u52 52) u116 116),Z3647,Z3647⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z4060 u26 26) u90 90),(R (R Z7270 u52 52) u116 116),(R u1 Z41 1)⟩,⟨(R u65 Z847 65),(R Z5224 u93 93),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1814,Z5619,Z1814,Z1814⟩,⟨Z2828,Z6294,Z2828,Z2828⟩⟩,⟨⟨(R u7 Z305 7),(R Z4356 u117 117),(R Z7613 u104 104),(R u7 Z305 7)⟩,⟨Z1108,(R (R Z5343 u26 26) u90 90),Z1108,Z1108⟩,⟨(R u7 Z1987 7),Z5754,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z3058 121),Z6472,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z493,(R Z4965 u127 127),(R (R Z7821 u52 52) u116 116),Z493⟩,⟨(R Z1363 u28 28),(R (R (R Z5407 u26 26) u90 90) u127 127),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u111 Z2222 111),Z5980,(R u111 Z2222 111),(R u111 Z2222 111)⟩,⟨Z3445,(R Z6674 u104 104),Z3445,Z3445⟩⟩,⟨⟨Z663,(R (R Z5123 u84 84) u117 117),Z663,Z663⟩,⟨(R (R Z1656 u94 94) u128 128),(R Z5519 u93 93),(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨(R u111 Z2438 111),Z6124,(R u111 Z2438 111),(R u111 Z2438 111)⟩,⟨Z3708,(R (R Z6883 u52 52) u116 116),Z3708,Z3708⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4197 u93 93),Z7370,(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z914 u84 84) u90 90),(R Z5267 u127 127),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1846,(R Z5647 u117 117),Z1846,Z1846⟩,⟨Z2888,(R Z6330 u104 104),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z328 71),Z4464,(R (R Z7683 u52 52) u116 116),(R u71 Z328 71)⟩,⟨(R u7 Z1148 7),(R (R (R Z5359 u26 26) u90 90) u117 117),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2047,(R Z5787 u127 127),Z2047,Z2047⟩,⟨(R u126 Z3205 126),Z6532,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u76 Z576 76),Z5005,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1393,(R (R Z5427 u93 93) u117 117),Z1393,Z1393⟩,⟨Z2256,Z6014,Z2256,Z2256⟩,⟨Z3508,(R (R Z6746 u52 52) u116 116),Z3508,Z3508⟩⟩,⟨⟨(R u7 Z707 7),(R Z5154 u84 84),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1715,(R Z5546 u93 93),Z1715,Z1715⟩,⟨(R (R Z2506 u104 104) u128 128),Z6168,(R (R Z2506 u104 104) u128 128),(R (R Z2506 u104 104) u128 128)⟩,⟨Z3762,(R Z6972 u28 28),Z3762,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3827,Z7059,(R u1 Z13 1)⟩,⟨(R Z779 u12 12),(R (R Z5187 u84 84) u117 117),(R Z779 u12 12),(R Z779 u12 12)⟩,⟨Z1753,(R Z5584 u93 93),Z1753,Z1753⟩,⟨Z2613,Z6218,Z2613,Z2613⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z4278 u26 26) u90 90),(R Z7479 u104 104),(R u7 (R u1 Z195 1) 7)⟩,⟨Z976,(R (R Z5315 u26 26) u90 90),Z976,Z976⟩,⟨Z1899,Z5684,Z1899,Z1899⟩,⟨(R u121 Z2954 121),(R Z6384 u104 104),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u71 Z365 71),Z4922,(R Z7740 u28 28),(R u71 Z365 71)⟩,⟨Z1203,(R (R Z5379 u26 26) u90 90),Z1203,Z1203⟩,⟨(R u121 Z2123 121),Z5844,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨Z3352,Z6588,Z3352,Z3352⟩⟩,⟨⟨(R u76 Z596 76),(R Z5071 u84 84),(R u76 Z596 76),(R u76 Z596 76)⟩,⟨Z1560,Z5461,Z1560,Z1560⟩,⟨(R u76 Z2286 76),Z6060,(R u76 Z2286 76),(R u76 Z2286 76)⟩,⟨Z3610,Z6822,Z3610,Z3610⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R (R Z7168 u52 52) u116 116),(R u65 Z29 65)⟩,⟨Z800,(R (R (R Z5204 u26 26) u90 90) u117 117),Z800,Z800⟩,⟨Z1787,Z5602,Z1787,Z1787⟩,⟨(R Z2662 u116 116),Z6262,(R Z2662 u116 116),(R Z2662 u116 116)⟩⟩,⟨⟨Z288,(R (R Z4304 u26 26) u90 90),Z7532,Z288⟩,⟨(R (R Z1074 u93 93) u117 117),(R (R (R Z5331 u26 26) u90 90) u93 93),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5714,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u57 Z3020 57),(R Z6432 u104 104),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z440,(R (R Z4946 u26 26) u90 90),(R (R Z7785 u52 52) u116 116),Z440⟩,⟨(R u57 Z1248 57),(R (R Z5395 u26 26) u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2180,Z5956,Z2180,Z2180⟩,⟨Z3412,Z6638,Z3412,Z3412⟩⟩,⟨⟨Z632,(R (R (R (R Z5087 u26 26) u84 84) u90 90) u127 127),Z632,Z632⟩,⟨Z1606,Z5500,Z1606,Z1606⟩,⟨(R u126 Z2384 126),Z6100,(R u126 Z2384 126),(R u126 Z2384 126)⟩,⟨Z3663,(R Z6858 u104 104),Z3663,Z3663⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4094,(R (R (R Z7285 u52 52) u104 104) u116 116),(R u1 Z45 1)⟩,⟨(R u65 Z854 65),(R (R Z5231 u93 93) u117 117),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1818,Z5627,Z1818,Z1818⟩,⟨Z2836,Z6302,Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R Z4390 u93 93),(R (R Z7628 u52 52) u116 116),(R u7 Z315 7)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5347 u26 26) u90 90),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u71 Z2016 71),Z5768,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z6486 u52 52) u116 116),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z518 u12 12),(R Z4969 u93 93),(R (R Z7828 u52 52) u116 116),(R Z518 u12 12)⟩,⟨Z1372,(R (R (R Z5411 u26 26) u90 90) u127 127),Z1372,Z1372⟩,⟨(R u111 Z2233 111),Z5988,(R u111 Z2233 111),(R u111 Z2233 111)⟩,⟨Z3471,(R Z6688 u104 104),Z3471,Z3471⟩⟩,⟨⟨Z680,(R Z5127 u84 84),Z680,Z680⟩,⟨(R u1 Z1666 1),(R Z5525 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R u111 Z2450 111) u127 127),Z6136,(R (R u111 Z2450 111) u127 127),(R (R u111 Z2450 111) u127 127)⟩,⟨Z3716,Z6901,Z3716,Z3716⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4240 u117 117),(R (R Z7393 u52 52) u116 116),(R u71 (R u65 Z115 65) 71)⟩,⟨Z926,Z5274,Z926,Z926⟩,⟨(R (R Z1865 u104 104) u116 116),(R Z5651 u127 127),(R (R Z1865 u104 104) u116 116),(R (R Z1865 u104 104) u116 116)⟩,⟨(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R Z6344 u52 52) u116 116),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2925 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z4554,Z7705,(R u71 Z332 71)⟩,⟨(R u71 Z1163 71),(R (R Z5363 u26 26) u90 90),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2053,(R Z5795 u127 127),Z2053,Z2053⟩,⟨(R (R (R Z3234 u47 47) u61 61) u64 64),(R Z6542 u28 28),(R (R (R Z3234 u47 47) u61 61) u64 64),(R (R (R Z3234 u47 47) u61 61) u64 64)⟩⟩,⟨⟨(R u76 Z580 76),Z5014,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨(R u76 Z1439 76),Z5431,(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨Z2270,Z6026,Z2270,Z2270⟩,⟨Z3517,(R (R Z6777 u52 52) u116 116),Z3517,Z3517⟩⟩,⟨⟨(R u7 Z719 7),(R Z5158 u84 84),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1724,(R Z5561 u93 93),Z1724,Z1724⟩,⟨(R u57 Z2518 57),Z6176,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3778,(R Z6992 u28 28),Z3778,Z3778⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3833,(R (R Z7080 u52 52) u116 116),(R u1 Z17 1)⟩,⟨(R Z783 u12 12),(R (R Z5191 u84 84) u127 127),(R Z783 u12 12),(R Z783 u12 12)⟩,⟨Z1757,Z5588,Z1757,Z1757⟩,⟨(R Z2635 u52 52),Z6232,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4284 u26 26) u90 90),(R Z7491 u28 28),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z995 u28 28) u52 52),(R (R Z5319 u26 26) u90 90),(R (R Z995 u28 28) u52 52),(R (R Z995 u28 28) u52 52)⟩,⟨(R Z1920 u117 117),Z5691,(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u121 Z2958 121),Z6398,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R u1 Z389 1),Z4931,(R (R Z7749 u28 28) u104 104),(R u1 Z389 1)⟩,⟨Z1210,(R (R Z5383 u26 26) u90 90),Z1210,Z1210⟩,⟨Z2131,(R Z5852 u127 127),Z2131,Z2131⟩,⟨Z3359,Z6602,Z3359,Z3359⟩⟩,⟨⟨Z602,(R (R (R Z5075 u26 26) u84 84) u90 90),Z602,Z602⟩,⟨Z1571,Z5473,Z1571,Z1571⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3632,(R Z6834 u104 104),Z3632,Z3632⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R (R Z7200 u52 52) u116 116),(R u65 Z33 65)⟩,⟨Z808,(R Z5208 u93 93),Z808,Z808⟩,⟨Z1793,Z5608,Z1793,Z1793⟩,⟨Z2735,Z6272,Z2735,Z2735⟩⟩,⟨⟨Z292,(R (R (R Z4310 u26 26) u90 90) u127 127),(R (R Z7566 u52 52) u116 116),Z292⟩,⟨(R u30 Z1078 30),(R (R (R Z5335 u26 26) u90 90) u93 93),(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R (R Z1971 u104 104) u118 118),Z5733,(R (R Z1971 u104 104) u118 118),(R (R Z1971 u104 104) u118 118)⟩,⟨(R u57 Z3030 57),(R (R Z6444 u52 52) u116 116),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u76 Z467 76),(R (R Z4950 u26 26) u90 90),(R Z7798 u104 104),(R u76 Z467 76)⟩,⟨(R u121 Z1277 121),(R (R (R Z5399 u26 26) u90 90) u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,Z5964,Z2187,Z2187⟩,⟨Z3422,Z6652,Z3422,Z3422⟩⟩,⟨⟨(R Z650 u93 93),(R (R Z5104 u84 84) u93 93),(R Z650 u93 93),(R Z650 u93 93)⟩,⟨(R u30 Z1620 30),(R Z5507 u127 127),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u126 Z2391 126),Z6108,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3675,(R Z6864 u104 104),Z3675,Z3675⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R (R Z4128 u26 26) u84 84) u90 90),Z7295,(R u65 Z65 65)⟩,⟨Z868,Z5245,Z868,Z868⟩,⟨Z1823,(R Z5631 u127 127),Z1823,Z1823⟩,⟨Z2857,(R Z6312 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R u71 Z319 71),(R (R Z4405 u93 93) u117 117),(R Z7643 u28 28),(R u71 Z319 71)⟩,⟨(R u7 Z1132 7),(R (R (R Z5351 u26 26) u90 90) u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2022 71),(R Z5773 u127 127),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3107,Z6500,Z3107,Z3107⟩⟩,⟨⟨(R u76 Z523 76),(R Z4977 u93 93),(R (R Z7842 u52 52) u116 116),(R u76 Z523 76)⟩,⟨Z1378,(R (R Z5415 u26 26) u90 90),Z1378,Z1378⟩,⟨Z2243,Z5996,Z2243,Z2243⟩,⟨Z3488,(R (R Z6710 u52 52) u116 116),Z3488,Z3488⟩⟩,⟨⟨Z693,(R Z5141 u84 84),Z693,Z693⟩,⟨(R u65 Z1694 65),(R Z5537 u93 93),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2454,Z6144,Z2454,Z2454⟩,⟨Z3735,Z6923,Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z141,(R (R Z4256 u26 26) u90 90),Z7412,Z141⟩,⟨Z941,Z5293,Z941,Z941⟩,⟨(R (R Z1869 u104 104) u116 116),Z5661,(R (R Z1869 u104 104) u116 116),(R (R Z1869 u104 104) u116 116)⟩,⟨(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),Z6356,(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128),(R (R (R (R Z2930 u104 104) u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u7 Z336 7),Z4564,(R Z7713 u104 104),(R u7 Z336 7)⟩,⟨(R u71 Z1171 71),(R (R Z5367 u26 26) u90 90),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2083,(R Z5810 u127 127),Z2083,Z2083⟩,⟨Z3320,(R (R Z6550 u28 28) u104 104),Z3320,Z3320⟩⟩,⟨⟨(R u76 Z584 76),(R Z5043 u117 117),(R u76 Z584 76),(R u76 Z584 76)⟩,⟨(R u30 Z1455 30),Z5436,(R u30 Z1455 30),(R u30 Z1455 30)⟩,⟨Z2274,Z6034,Z2274,Z2274⟩,⟨Z3524,Z6786,Z3524,Z3524⟩⟩,⟨⟨(R u71 Z739 71),(R Z5167 u84 84),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1732,(R (R Z5565 u93 93) u127 127),Z1732,Z1732⟩,⟨(R u121 Z2547 121),Z6184,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3784,(R Z7017 u104 104),Z3784,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3859,(R (R (R Z7135 u28 28) u52 52) u116 116),(R u65 Z21 65)⟩,⟨Z788,(R (R Z5196 u26 26) u90 90),Z788,Z788⟩,⟨Z1761,Z5592,Z1761,Z1761⟩,⟨Z2652,Z6240,Z2652,Z2652⟩⟩,⟨⟨Z247,(R (R Z4291 u26 26) u90 90),(R Z7502 u28 28),Z247⟩,⟨Z1032,(R (R (R Z5323 u26 26) u90 90) u117 117),Z1032,Z1032⟩,⟨Z1924,Z5699,Z1924,Z1924⟩,⟨(R u121 Z2962 121),(R Z6410 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u65 Z418 65),(R (R (R Z4938 u26 26) u90 90) u93 93),(R (R Z7759 u28 28) u104 104),(R u65 Z418 65)⟩,⟨Z1223,(R (R Z5387 u26 26) u90 90),Z1223,Z1223⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z5864 u117 117),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨Z3376,Z6614,Z3376,Z3376⟩⟩,⟨⟨Z615,(R (R (R Z5079 u26 26) u84 84) u90 90),Z615,Z615⟩,⟨Z1584,Z5483,Z1584,Z1584⟩,⟨(R (R Z2320 u46 46) u61 61),Z6078,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3641,(R Z6840 u28 28),Z3641,Z3641⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3931,(R (R Z7246 u52 52) u116 116),(R u1 Z37 1)⟩,⟨(R u1 Z823 1),(R Z5218 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1799,Z5614,Z1799,Z1799⟩,⟨(R (R Z2744 u54 54) u61 61),Z6280,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z296,Z4328,Z7584,Z296⟩,⟨(R u30 Z1087 30),(R (R (R (R Z5339 u26 26) u90 90) u93 93) u127 127),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R (R Z1976 u104 104) u118 118),Z5744,(R (R Z1976 u104 104) u118 118),(R (R Z1976 u104 104) u118 118)⟩,⟨(R u57 Z3034 57),(R Z6456 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u76 Z479 76),Z4955,Z7804,(R u76 Z479 76)⟩,⟨Z1355,(R (R Z5403 u26 26) u90 90),Z1355,Z1355⟩,⟨(R Z2210 u47 47),Z5972,(R Z2210 u47 47),(R Z2210 u47 47)⟩,⟨Z3428,Z6660,Z3428,Z3428⟩⟩,⟨⟨Z654,(R (R (R Z5111 u84 84) u93 93) u117 117),Z654,Z654⟩,⟨Z1649,(R Z5513 u93 93),Z1649,Z1649⟩,⟨(R u111 Z2429 111),Z6116,(R u111 Z2429 111),(R u111 Z2429 111)⟩,⟨Z3691,(R (R Z6872 u52 52) u116 116),Z3691,Z3691⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4176 u84 84) u117 117),(R (R Z7341 u52 52) u116 116),(R u65 Z69 65)⟩,⟨Z897,Z5256,Z897,Z897⟩,⟨Z1831,(R Z5637 u127 127),Z1831,Z1831⟩,⟨(R Z2874 u117 117),Z6320,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨(R u71 Z324 71),Z4422,(R (R Z7671 u52 52) u116 116),(R u71 Z324 71)⟩,⟨(R u7 Z1141 7),(R (R Z5355 u26 26) u90 90),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2038,Z5780,Z2038,Z2038⟩,⟨(R Z3121 u116 116),(R Z6514 u104 104),(R Z3121 u116 116),(R Z3121 u116 116)⟩⟩,⟨⟨Z535,(R Z4987 u117 117),Z535,Z535⟩,⟨Z1389,(R Z5420 u93 93),Z1389,Z1389⟩,⟨Z2248,Z6004,Z2248,Z2248⟩,⟨Z3500,(R Z6726 u104 104),Z3500,Z3500⟩⟩,⟨⟨(R Z702 u94 94),(R Z5146 u84 84),(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u65 Z1701 65),(R (R Z5541 u93 93) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R (R Z2480 u46 46) u64 64),(R Z6152 u104 104),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3756,Z6939,Z3756,Z3756⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),(R (R Z4261 u26 26) u90 90),(R Z7445 u28 28),(R Z163 u12 12)⟩,⟨Z961,Z5304,Z961,Z961⟩,⟨Z1879,(R Z5668 u117 117),Z1879,Z1879⟩,⟨(R u57 Z2945 57),Z6366,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4636 u117 117),(R (R (R Z7725 u52 52) u104 104) u116 116),(R u7 Z340 7)⟩,⟨Z1177,(R (R Z5371 u26 26) u90 90),Z1177,Z1177⟩,⟨(R u57 Z2095 57),(R Z5828 u117 117),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3324,(R (R (R Z6562 u28 28) u52 52) u116 116),Z3324,Z3324⟩⟩,⟨⟨(R u76 Z588 76),(R (R Z5053 u117 117) u127 127),(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u62 (R u30 Z1510 30) 62),Z5441,(R u62 (R u30 Z1510 30) 62),(R u62 (R u30 Z1510 30) 62)⟩,⟨(R u76 Z2278 76),Z6042,(R u76 Z2278 76),(R u76 Z2278 76)⟩,⟨Z3547,Z6799,Z3547,Z3547⟩⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z5171 u84 84) u127 127),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1740,(R (R Z5571 u93 93) u127 127),Z1740,Z1740⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6196 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3792,(R (R Z7032 u52 52) u116 116),Z3792,Z3792⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3808,Z7055,(R u1 Z6 1)⟩,⟨Z773,(R (R Z5183 u84 84) u117 117),Z773,Z773⟩,⟨Z1749,(R (R Z5581 u93 93) u117 117),Z1749,Z1749⟩,⟨(R (R Z2608 u116 116) u118 118),Z6212,(R (R Z2608 u116 116) u118 118),(R (R Z2608 u116 116) u118 118)⟩⟩,⟨⟨(R u76 Z185 76),(R (R Z4274 u26 26) u90 90),(R (R Z7472 u52 52) u116 116),(R u76 Z185 76)⟩,⟨Z969,(R Z5311 u127 127),Z969,Z969⟩,⟨Z1895,Z5678,Z1895,Z1895⟩,⟨(R u121 Z2951 121),Z6378,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u71 Z361 71),(R (R Z4720 u117 117) u127 127),(R (R Z7736 u28 28) u104 104),(R u71 Z361 71)⟩,⟨Z1195,(R (R Z5376 u26 26) u90 90),Z1195,Z1195⟩,⟨(R u121 Z2117 121),(R Z5836 u127 127),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3339,Z6580,Z3339,Z3339⟩⟩,⟨⟨(R u76 Z593 76),(R Z5068 u84 84),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1553,Z5457,Z1553,Z1553⟩,⟨(R u76 Z2283 76),Z6052,(R u76 Z2283 76),(R u76 Z2283 76)⟩,⟨Z3579,(R Z6813 u104 104),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R (R Z7161 u52 52) u116 116),(R u65 Z26 65)⟩,⟨(R u76 Z797 76),(R (R Z5201 u26 26) u90 90),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨Z1767,Z5598,Z1767,Z1767⟩,⟨Z2659,(R Z6254 u28 28),Z2659,Z2659⟩⟩,⟨⟨Z270,(R (R (R Z4299 u26 26) u90 90) u117 117),(R Z7522 u28 28),Z270⟩,⟨Z1049,(R (R (R Z5328 u26 26) u90 90) u93 93),Z1049,Z1049⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5706 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6424,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u65 Z428 65),(R (R Z4943 u26 26) u90 90),(R Z7777 u104 104),(R u65 Z428 65)⟩,⟨(R Z1231 u84 84),(R (R Z5392 u26 26) u90 90),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2171,(R (R Z5871 u117 117) u127 127),Z2171,Z2171⟩,⟨Z3386,Z6632,Z3386,Z3386⟩⟩,⟨⟨Z625,(R (R (R (R Z5084 u26 26) u84 84) u90 90) u117 117),Z625,Z625⟩,⟨(R (R Z1603 u93 93) u127 127),Z5491,(R (R Z1603 u93 93) u127 127),(R (R Z1603 u93 93) u127 127)⟩,⟨(R u126 Z2377 126),Z6088,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3649,Z6849,Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4069,(R Z7273 u104 104),(R u1 Z42 1)⟩,⟨(R u65 Z849 65),(R Z5225 u93 93),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1815,Z5622,Z1815,Z1815⟩,⟨Z2830,Z6296,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z308 7),Z4360,(R (R Z7616 u52 52) u116 116),(R u7 Z308 7)⟩,⟨Z1114,(R (R Z5344 u26 26) u90 90),Z1114,Z1114⟩,⟨(R u7 Z1990 7),Z5755,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z3059 121),(R Z6476 u104 104),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z514 u12 12),(R Z4966 u93 93),Z7822,(R Z514 u12 12)⟩,⟨(R Z1366 u28 28),(R (R (R Z5408 u26 26) u90 90) u117 117),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨Z2224,Z5982,Z2224,Z2224⟩,⟨Z3447,(R Z6676 u104 104),Z3447,Z3447⟩⟩,⟨⟨(R u30 Z664 30),(R Z5124 u84 84),(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R (R Z1658 u94 94) u128 128),(R (R Z5520 u93 93) u127 127),(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨(R u111 Z2440 111),Z6128,(R u111 Z2440 111),(R u111 Z2440 111)⟩,⟨Z3710,Z6889,Z3710,Z3710⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4200 u93 93),(R Z7378 u104 104),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z916 u84 84) u90 90),Z5268,(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨Z1848,(R Z5648 u117 117),Z1848,Z1848⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6332 u104 104),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z329 71),(R Z4512 u127 127),(R Z7688 u28 28),(R u71 Z329 71)⟩,⟨(R u7 Z1149 7),(R (R Z5360 u26 26) u90 90),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2048,(R Z5788 u127 127),Z2048,Z2048⟩,⟨(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R Z6534 u28 28),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128),(R (R u126 (R (R Z3210 u94 94) u118 118) 126) u128 128)⟩⟩,⟨⟨(R u76 Z577 76),Z5007,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨(R u76 Z1426 76),(R Z5428 u93 93),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2259,Z6016,Z2259,Z2259⟩,⟨Z3509,Z6757,Z3509,Z3509⟩⟩,⟨⟨(R u7 Z710 7),(R Z5155 u84 84),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1718,(R Z5549 u93 93),Z1718,Z1718⟩,⟨Z2507,Z6170,Z2507,Z2507⟩,⟨Z3763,(R (R Z6980 u52 52) u116 116),Z3763,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3828,(R (R Z7066 u52 52) u116 116),(R u1 Z14 1)⟩,⟨(R Z780 u12 12),(R (R Z5188 u84 84) u117 117),(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1754,(R (R Z5585 u93 93) u127 127),Z1754,Z1754⟩,⟨Z2632,Z6220,Z2632,Z2632⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R (R Z4279 u26 26) u90 90),(R (R (R Z7481 u52 52) u104 104) u116 116),(R u7 (R u1 Z205 1) 7)⟩,⟨Z982,(R (R Z5316 u26 26) u90 90),Z982,Z982⟩,⟨Z1902,(R Z5686 u127 127),Z1902,Z1902⟩,⟨(R u121 Z2955 121),Z6386,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u71 Z366 71),Z4924,(R Z7741 u28 28),(R u71 Z366 71)⟩,⟨Z1205,(R (R Z5380 u26 26) u90 90),Z1205,Z1205⟩,⟨(R u121 Z2125 121),(R Z5846 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3353,(R (R Z6594 u52 52) u116 116),Z3353,Z3353⟩⟩,⟨⟨(R u76 Z597 76),(R (R Z5072 u84 84) u127 127),(R u76 Z597 76),(R u76 Z597 76)⟩,⟨Z1564,(R Z5463 u127 127),Z1564,Z1564⟩,⟨(R u76 Z2287 76),(R Z6062 u28 28),(R u76 Z2287 76),(R u76 Z2287 76)⟩,⟨Z3611,(R Z6829 u28 28),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R (R Z7172 u52 52) u116 116),(R u65 Z30 65)⟩,⟨(R u76 Z801 76),(R (R Z5205 u26 26) u90 90),(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1788,Z5605,Z1788,Z1788⟩,⟨(R Z2663 u116 116),Z6264,(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨Z289,(R (R Z4306 u26 26) u90 90),(R (R Z7537 u52 52) u116 116),Z289⟩,⟨(R (R Z1075 u93 93) u117 117),(R (R (R Z5332 u26 26) u90 90) u93 93),(R (R Z1075 u93 93) u117 117),(R (R Z1075 u93 93) u117 117)⟩,⟨Z1955,Z5715,Z1955,Z1955⟩,⟨(R u57 Z3021 57),Z6434,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z447,(R (R Z4947 u26 26) u90 90),(R (R (R Z7789 u52 52) u104 104) u116 116),Z447⟩,⟨(R u57 Z1250 57),(R (R (R Z5396 u26 26) u90 90) u127 127),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2183,Z5958,Z2183,Z2183⟩,⟨Z3413,Z6640,Z3413,Z3413⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z5088 u84 84) u93 93),(R Z646 u93 93),(R Z646 u93 93)⟩,⟨(R u30 Z1608 30),(R Z5502 u127 127),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨(R u126 Z2386 126),Z6102,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3665,Z6859,Z3665,Z3665⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4114,(R (R Z7288 u52 52) u116 116),(R u65 Z62 65)⟩,⟨(R u65 Z856 65),(R (R Z5234 u93 93) u127 127),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1819,(R Z5628 u117 117),Z1819,Z1819⟩,⟨Z2837,Z6304,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R Z4391 u93 93),(R (R Z7632 u52 52) u116 116),(R u7 Z316 7)⟩,⟨(R (R Z1127 u94 94) u118 118),(R (R (R Z5348 u26 26) u90 90) u117 117),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R u111 (R u71 Z2018 71) 111),(R Z5770 u117 117),(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R Z6488 u52 52) u116 116),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z519,(R Z4971 u93 93),(R (R Z7832 u52 52) u116 116),Z519⟩,⟨Z1373,(R (R (R Z5412 u26 26) u90 90) u117 117),Z1373,Z1373⟩,⟨Z2235,(R Z5990 u28 28),Z2235,Z2235⟩,⟨Z3472,(R (R Z6694 u52 52) u116 116),Z3472,Z3472⟩⟩,⟨⟨Z683,(R Z5128 u84 84),Z683,Z683⟩,⟨(R u1 Z1672 1),(R (R Z5528 u93 93) u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R u111 Z2451 111) u127 127),Z6138,(R (R u111 Z2451 111) u127 127),(R (R u111 Z2451 111) u127 127)⟩,⟨Z3719,(R (R Z6915 u52 52) u116 116),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4248,Z7398,(R u71 (R u65 Z125 65) 71)⟩,⟨Z928,Z5275,Z928,Z928⟩,⟨(R Z1866 u104 104),(R Z5652 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R (R (R Z2926 u116 116) u118 118) u128 128),Z6348,(R (R (R Z2926 u116 116) u118 118) u128 128),(R (R (R Z2926 u116 116) u118 118) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z4555,(R Z7707 u104 104),(R u71 Z333 71)⟩,⟨(R u71 Z1165 71),(R (R Z5364 u26 26) u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2054,Z5796,Z2054,Z2054⟩,⟨Z3317,(R Z6544 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u76 Z581 76),Z5015,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨(R (R Z1442 u84 84) u90 90),Z5432,(R (R Z1442 u84 84) u90 90),(R (R Z1442 u84 84) u90 90)⟩,⟨Z2271,Z6028,Z2271,Z2271⟩,⟨Z3519,Z6779,Z3519,Z3519⟩⟩,⟨⟨(R u7 Z722 7),(R Z5163 u84 84),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1726,(R (R Z5562 u93 93) u117 117),Z1726,Z1726⟩,⟨(R u121 Z2535 121),Z6178,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3780,(R Z6993 u28 28),Z3780,Z3780⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3835,(R (R Z7116 u52 52) u116 116),(R u1 Z18 1)⟩,⟨(R Z784 u12 12),(R (R Z5193 u26 26) u90 90),(R Z784 u12 12),(R Z784 u12 12)⟩,⟨Z1758,Z5589,Z1758,Z1758⟩,⟨(R Z2637 u52 52),Z6234,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4286 u26 26) u90 90),Z7494,(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R Z996 u28 28) u52 52),(R (R Z5320 u26 26) u90 90),(R (R Z996 u28 28) u52 52),(R (R Z996 u28 28) u52 52)⟩,⟨(R Z1921 u117 117),(R Z5692 u127 127),(R Z1921 u117 117),(R Z1921 u117 117)⟩,⟨(R u121 Z2959 121),Z6400,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u1 Z392 1),Z4932,(R Z7750 u28 28),(R u1 Z392 1)⟩,⟨Z1212,(R (R Z5384 u26 26) u90 90),Z1212,Z1212⟩,⟨Z2136,Z5854,Z2136,Z2136⟩,⟨Z3372,Z6604,Z3372,Z3372⟩⟩,⟨⟨Z605,(R (R (R Z5076 u26 26) u84 84) u90 90),Z605,Z605⟩,⟨Z1572,(R Z5480 u127 127),Z1572,Z1572⟩,⟨(R (R (R Z2316 u46 46) u47 47) u61 61),Z6072,(R (R (R Z2316 u46 46) u47 47) u61 61),(R (R (R Z2316 u46 46) u47 47) u61 61)⟩,⟨Z3633,Z6835,Z3633,Z3633⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R (R Z7213 u52 52) u116 116),(R u65 Z34 65)⟩,⟨Z811,Z5211,Z811,Z811⟩,⟨Z1794,Z5610,Z1794,Z1794⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z6274 u104 104),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z293,(R (R (R Z4311 u26 26) u90 90) u127 127),(R (R Z7576 u52 52) u116 116),Z293⟩,⟨Z1079,(R (R (R (R Z5336 u26 26) u90 90) u93 93) u117 117),Z1079,Z1079⟩,⟨(R (R Z1973 u104 104) u118 118),Z5736,(R (R Z1973 u104 104) u118 118),(R (R Z1973 u104 104) u118 118)⟩,⟨(R u57 Z3031 57),Z6448,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u76 Z470 76),(R (R (R Z4951 u26 26) u90 90) u127 127),Z7799,(R u76 Z470 76)⟩,⟨(R (R Z1282 u90 90) u93 93),(R (R Z5400 u26 26) u90 90),(R (R Z1282 u90 90) u93 93),(R (R Z1282 u90 90) u93 93)⟩,⟨Z2188,Z5966,Z2188,Z2188⟩,⟨Z3424,(R Z6654 u104 104),Z3424,Z3424⟩⟩,⟨⟨(R Z651 u93 93),(R (R Z5107 u84 84) u93 93),(R Z651 u93 93),(R Z651 u93 93)⟩,⟨Z1637,(R Z5508 u127 127),Z1637,Z1637⟩,⟨(R u126 Z2393 126),Z6110,(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3677,Z6865,Z3677,Z3677⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4133 u84 84) u93 93),Z7298,(R u65 Z66 65)⟩,⟨Z877,Z5247,Z877,Z877⟩,⟨Z1825,Z5632,Z1825,Z1825⟩,⟨Z2858,Z6314,Z2858,Z2858⟩⟩,⟨⟨(R u71 Z320 71),(R (R Z4406 u93 93) u117 117),(R Z7648 u28 28),(R u71 Z320 71)⟩,⟨(R u7 Z1135 7),(R (R Z5352 u26 26) u90 90),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u111 (R u71 Z2023 71) 111),Z5777,(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R (R Z3118 u116 116) u128 128),Z6502,(R (R Z3118 u116 116) u128 128),(R (R Z3118 u116 116) u128 128)⟩⟩,⟨⟨(R u76 Z525 76),(R (R Z4978 u93 93) u127 127),(R (R (R Z7844 u52 52) u104 104) u116 116),(R u76 Z525 76)⟩,⟨Z1381,(R (R (R Z5416 u26 26) u90 90) u127 127),Z1381,Z1381⟩,⟨Z2244,Z5998,Z2244,Z2244⟩,⟨Z3489,(R (R Z6712 u52 52) u116 116),Z3489,Z3489⟩⟩,⟨⟨Z696,(R Z5142 u84 84),Z696,Z696⟩,⟨(R u65 Z1695 65),(R (R Z5538 u93 93) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2472,Z6146,Z2472,Z2472⟩,⟨Z3737,Z6925,Z3737,Z3737⟩⟩⟩,⟨⟨⟨Z157,(R (R (R Z4258 u26 26) u90 90) u93 93),(R (R Z7421 u52 52) u116 116),Z157⟩,⟨Z942,Z5296,Z942,Z942⟩,⟨(R (R Z1870 u104 104) u116 116),(R Z5662 u127 127),(R (R Z1870 u104 104) u116 116),(R (R Z1870 u104 104) u116 116)⟩,⟨(R u57 Z2939 57),Z6360,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u7 Z337 7),Z4582,(R (R Z7716 u52 52) u116 116),(R u7 Z337 7)⟩,⟨(R u71 Z1172 71),(R (R Z5368 u26 26) u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2086 57),(R Z5811 u117 117),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z3321,(R (R Z6552 u28 28) u104 104),Z3321,Z3321⟩⟩,⟨⟨(R u76 Z585 76),(R Z5047 u117 117),(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1461,Z5438,Z1461,Z1461⟩,⟨(R u76 Z2275 76),Z6036,(R u76 Z2275 76),(R u76 Z2275 76)⟩,⟨Z3525,(R Z6788 u104 104),Z3525,Z3525⟩⟩,⟨⟨(R u111 (R u71 Z740 71) 111),(R (R Z5168 u84 84) u117 117),(R u111 (R u71 Z740 71) 111),(R u111 (R u71 Z740 71) 111)⟩,⟨Z1734,(R Z5567 u93 93),Z1734,Z1734⟩,⟨(R u121 Z2548 121),Z6188,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3786,(R (R Z7020 u52 52) u116 116),Z3786,Z3786⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3860,(R (R Z7143 u52 52) u116 116),(R u65 Z22 65)⟩,⟨(R u76 Z790 76),(R (R Z5197 u26 26) u90 90),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨Z1762,(R Z5594 u117 117),Z1762,Z1762⟩,⟨Z2655,Z6242,Z2655,Z2655⟩⟩,⟨⟨Z259,(R (R Z4294 u26 26) u90 90),(R (R Z7510 u52 52) u116 116),Z259⟩,⟨Z1038,(R (R Z5324 u26 26) u90 90),Z1038,Z1038⟩,⟨Z1925,(R Z5701 u127 127),Z1925,Z1925⟩,⟨(R u121 Z2963 121),(R Z6412 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4939 u26 26) u90 90),(R (R (R (R Z7761 u28 28) u52 52) u104 104) u116 116),(R u65 Z421 65)⟩,⟨Z1224,(R (R Z5388 u26 26) u90 90),Z1224,Z1224⟩,⟨(R (R Z2159 u46 46) u58 58),Z5866,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨Z3380,Z6616,Z3380,Z3380⟩⟩,⟨⟨Z618,(R (R (R Z5080 u26 26) u84 84) u90 90),Z618,Z618⟩,⟨Z1585,(R Z5484 u117 117),Z1585,Z1585⟩,⟨(R u111 Z2325 111),Z6080,(R u111 Z2325 111),(R u111 Z2325 111)⟩,⟨Z3642,(R Z6841 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3947,(R Z7249 u28 28),(R u1 Z38 1)⟩,⟨(R u65 Z840 65),Z5219,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1805,Z5615,Z1805,Z1805⟩,⟨Z2825,(R (R Z6286 u52 52) u116 116),Z2825,Z2825⟩⟩,⟨⟨Z297,Z4332,(R (R Z7586 u52 52) u116 116),Z297⟩,⟨Z1088,(R (R Z5340 u26 26) u90 90),Z1088,Z1088⟩,⟨Z1977,(R Z5746 u127 127),Z1977,Z1977⟩,⟨(R u121 Z3046 121),Z6460,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u76 Z481 76),Z4959,(R Z7808 u104 104),(R u76 Z481 76)⟩,⟨Z1358,(R (R (R Z5404 u26 26) u90 90) u117 117),Z1358,Z1358⟩,⟨(R Z2212 u47 47),Z5974,(R Z2212 u47 47),(R Z2212 u47 47)⟩,⟨Z3430,(R (R Z6666 u52 52) u116 116),Z3430,Z3430⟩⟩,⟨⟨(R u30 Z655 30),(R (R Z5112 u84 84) u93 93),(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R Z1653 u94 94),(R Z5514 u93 93),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u111 Z2431 111),Z6118,(R u111 Z2431 111),(R u111 Z2431 111)⟩,⟨Z3692,(R Z6874 u104 104),Z3692,Z3692⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4180 u84 84),(R Z7353 u28 28),(R u65 Z70 65)⟩,⟨Z909,(R Z5257 u127 127),Z909,Z909⟩,⟨Z1833,(R Z5639 u117 117),Z1833,Z1833⟩,⟨(R (R Z2875 u117 117) u127 127),Z6324,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨(R u71 Z325 71),Z4432,Z7674,(R u71 Z325 71)⟩,⟨(R u7 Z1143 7),(R (R Z5356 u26 26) u90 90),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2041,(R Z5782 u127 127),Z2041,Z2041⟩,⟨(R (R Z3123 u116 116) u128 128),(R Z6516 u104 104),(R (R Z3123 u116 116) u128 128),(R (R Z3123 u116 116) u128 128)⟩⟩,⟨⟨Z545,Z4989,Z545,Z545⟩,⟨Z1390,(R Z5423 u93 93),Z1390,Z1390⟩,⟨Z2250,Z6008,Z2250,Z2250⟩,⟨Z3501,(R (R Z6729 u52 52) u116 116),Z3501,Z3501⟩⟩,⟨⟨(R Z703 u94 94),(R Z5148 u84 84),(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u65 Z1703 65),(R Z5542 u93 93),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u111 Z2481 111),Z6154,(R u111 Z2481 111),(R u111 Z2481 111)⟩,⟨Z3758,(R (R Z6944 u52 52) u116 116),Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z164,(R (R Z4263 u26 26) u90 90),(R (R (R Z7451 u28 28) u52 52) u116 116),Z164⟩,⟨(R Z964 u84 84),(R Z5306 u127 127),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1885,Z5669,Z1885,Z1885⟩,⟨(R u57 Z2946 57),Z6368,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u7 Z341 7),Z4666,(R (R Z7728 u52 52) u116 116),(R u7 Z341 7)⟩,⟨Z1182,(R (R (R Z5372 u26 26) u90 90) u127 127),Z1182,Z1182⟩,⟨(R u57 Z2099 57),Z5829,(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨Z3326,(R (R (R Z6564 u28 28) u52 52) u116 116),Z3326,Z3326⟩⟩,⟨⟨(R u76 Z589 76),(R Z5055 u127 127),(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u62 (R u30 Z1515 30) 62),(R Z5442 u127 127),(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2279,Z6044,Z2279,Z2279⟩,⟨Z3548,Z6802,Z3548,Z3548⟩⟩,⟨⟨(R u71 Z748 71),(R Z5172 u84 84),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1741,(R (R Z5576 u93 93) u127 127),Z1741,Z1741⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6200,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3801,(R (R Z7036 u52 52) u116 116),Z3801,Z3801⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40403 ok40403)
