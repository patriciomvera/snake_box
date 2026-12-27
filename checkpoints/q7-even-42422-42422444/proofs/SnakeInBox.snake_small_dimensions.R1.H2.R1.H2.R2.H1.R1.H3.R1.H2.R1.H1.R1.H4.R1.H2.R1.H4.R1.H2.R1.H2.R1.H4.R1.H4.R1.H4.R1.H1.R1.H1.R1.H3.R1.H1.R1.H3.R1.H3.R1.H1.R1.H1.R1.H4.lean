import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s17257 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8265096220299510841420) (lf 155653) (lf 155653)) (lf 101716973740181) (lf 13208400242012121219142) (lf 3482023)) (node (node (lf 112161730035853) (lf 9150639029324633423974) (lf 112161730035853) (lf 112161730035853)) (lf 97926090784102505085681668) (lf 141303419363537) (lf 8264952076524132401176)) (node (node (lf 156132597514252) (lf 936849887495585812) (lf 156132597514252) (lf 156132597514252)) (lf 44535388921925) (lf 1157561459784024256) (lf 100067101294636)) (node (node (lf 1400875) (lf 1071967774337515594) (lf 1400875) (lf 1400875)) (lf 12544308436063486623764) (lf 3391797) (lf 8486511180285328752694))) (node (node (node (lf 1409359877) (lf 9150639015030982262860) (lf 1409359877) (lf 1409359877)) (lf 12953526455) (lf 2040037) (lf 3473789)) (node (node (lf 1220629) (lf 138004682096702) (lf 1220629) (lf 1220629)) (lf 7822338331541218279556) (lf 2023669) (lf 9150485864056349065240)) (node (node (lf 2886000675) (lf 101166076330020) (lf 2886000675) (lf 2886000675)) (lf 1062963875027697804) (lf 3326217) (lf 119858310889516)) (node (node (lf 1351106279510458404) (lf 891820484265033796) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 53332287332377) (lf 3178821) (lf 7822338323837052616762))) (node (node (node (lf 11074183301) (lf 126458065109076) (lf 11074183301) (lf 11074183301)) (lf 16778748082) (lf 9224444023324234301610) (lf 12482723851)) (node (node (lf 117108525703317) (lf 891787497708175368) (lf 117108525703317) (lf 117108525703317)) (lf 40136939708425) (lf 958517) (lf 9150611964845915668504)) (node (node (lf 15369281699) (lf 882796790993633318) (lf 15369281699) (lf 15369281699)) (lf 62128917192781) (lf 3277079) (lf 8265096207105371308084)) (node (lf 1450033) (lf 16779010258) (lf 3391829) (lf 7822338327135587500096))) (node (node (node (lf 109961364447364) (lf 9150612004428334268512) (lf 109961364447364) (lf 109961364447364)) (lf 13356277955) (lf 62129856897071) (lf 15301640203)) (node (node (lf 1252030384766599174) (lf 6493920523659648335884) (lf 1252030384766599174) (lf 1252030384766599174)) (lf 13490495625) (lf 1693419988264583256) (lf 109961632350236)) (node (node (lf 10847144907794593103878) (lf 891809487940730928) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 6107603027) (lf 3162407) (lf 105565330604086)) (node (lf 12282405043) (lf 15369789635) (lf 3375461) (lf 8265096218100487585864)))) (node (node (node (node (lf 286739) (lf 9150539935839179931724) (lf 286739) (lf 286739)) (lf 1098977826827436180) (lf 16577781959) (lf 3375481)) (node (node (lf 3288473613) (lf 909804098395127820) (lf 3288473613) (lf 3288473613)) (lf 117111478853827) (lf 132507057660081) (lf 8264961083723387158552)) (node (node (lf 1286297) (lf 12348538902) (lf 1286297) (lf 1286297)) (lf 1495239061920104516) (lf 3252619) (lf 8265042159511796252716)) (node (node (lf 129204227498147) (lf 891820483057057854) (lf 129204227498147) (lf 129204227498147)) (lf 134154714497220) (lf 3359035) (lf 8634103147273783115830))) (node (node (node (lf 2483134469) (lf 8412724220483030745172) (lf 2483134469) (lf 2483134469)) (lf 136901614297241) (lf 2040009) (lf 810733698323546123)) (node (node (lf 46732801155093) (lf 828753600028393480) (lf 46732801155093) (lf 46732801155093)) (lf 8412670172896167501956) (lf 2023651) (lf 8265096191712208519192)) (node (node (lf 11476983971) (lf 1071946878650138660) (lf 11476983971) (lf 11476983971)) (lf 5436465223) (lf 3293453) (lf 9150611975841031946284)) (node (node (lf 130303739125901) (lf 1071965570348023878) (lf 130303739125901) (lf 130303739125901)) (lf 66526963769417) (lf 3162439) (lf 9150539925943575281722))) (node (node (node (lf 73735) (lf 131955623329876) (lf 73735) (lf 73735)) (lf 1581121) (lf 15906726117) (lf 1053954470104891403)) (node (node (lf 99516339626117) (lf 7305793433487435923464) (lf 99516339626117) (lf 99516339626117)) (lf 48933703852101) (lf 2007221) (lf 9150666008041444212760)) (node (node (lf 12148121765) (lf 882796792335859750) (lf 12148121765) (lf 12148121765)) (lf 101553901283135817486237712) (lf 3162395) (lf 116560312827956)) (node (lf 11215908654132681342992) (lf 1843297) (lf 3539285) (lf 123158187999296))) (node (node (node (lf 614411) (lf 126458870415456) (lf 614411) (lf 614411)) (lf 13624729795) (lf 16108085482) (lf 16107044875)) (node (node (lf 48929945346057) (lf 765688905285713932) (lf 48929945346057) (lf 48929945346057)) (lf 58829979623499) (lf 2056427) (lf 116558702215196)) (node (node (lf 126456052375714) (lf 108863999754302) (lf 126456052375714) (lf 126456052375714)) (lf 14295916691) (lf 3309863) (lf 9150485880549023481910)) (node (lf 12550856883) (lf 15772442819) (lf 3506533) (lf 116561655005256)))) (node (node (node (node (lf 1204357) (lf 8486511192379956658252) (lf 1204357) (lf 1204357)) (lf 101167352135846) (lf 16175128805) (lf 3506553)) (node (node (lf 5436219409) (lf 134702523793446) (lf 5436219409) (lf 5436219409)) (lf 117111747322053) (lf 974965) (lf 9150422813661565763608)) (node (node (lf 1843353) (lf 12348751894) (lf 1843353) (lf 1843353)) (lf 114912724082829) (lf 3449251) (lf 8265060173910305767468)) (node (node (lf 128654404575394) (lf 1071964470836232254) (lf 128654404575394) (lf 128654404575394)) (lf 16510501062) (lf 3522875) (lf 126456051843126))) (node (node (node (lf 4630814725) (lf 123159530176596) (lf 4630814725) (lf 4630814725)) (lf 16711622837) (lf 1630363545429098570) (lf 1008900880973791243)) (node (node (lf 83418980840614172431630340) (lf 747672310840082440) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 12027736546106405347334) (lf 2056371) (lf 9150539907251877609496)) (node (node (lf 1351717) (lf 101166210334758) (lf 1351717) (lf 1351717)) (lf 6375989323) (lf 3178773) (lf 136350985551916)) (node (lf 1062944631225090188) (lf 12691900407449987481672) (lf 3293511) (lf 9150611983537613340730))) (node (node (node (lf 9739988966106397196292) (lf 125358956118106) (lf 9739988966106397196292) (lf 9739988966106397196292)) (lf 21475369008) (lf 16175177933) (lf 14227767307)) (node (node (lf 6641530511650192507012) (lf 891787498916200456) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 114912455614661) (lf 2040055) (lf 8412526031313100505116)) (node (node (lf 15369412773) (lf 936842186350641194) (lf 15369412773) (lf 15369412773)) (lf 132505178579145) (lf 3440925) (lf 9150611980239078457396)) (node (lf 16174817457) (lf 17181712592) (lf 3359067) (lf 128655746220096))) (node (node (node (lf 81000833945388945089052676) (lf 8634112179761805312100) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 15235375299) (lf 62129856716849) (lf 9150287705672744402968)) (node (node (lf 101165338624136) (lf 882782497342472204) (lf 101165338624136) (lf 101165338624136)) (lf 129207314784459) (lf 2105581) (lf 126454307012636)) (node (node (lf 1368201) (lf 130854232637502) (lf 1368201) (lf 1368201)) (lf 14698569923) (lf 3440941) (lf 9150503894947532996662)) (node (lf 12550824083) (lf 1603345245797105700) (lf 3359083) (lf 123158724870216)))) (node (node (node (node (lf 1597587) (lf 125358016593996) (lf 1597587) (lf 1597587)) (lf 135252279746726) (lf 2040039) (lf 3375485)) (node (node (lf 1812127763) (lf 16845832280) (lf 1812127763) (lf 1812127763)) (lf 117111747289221) (lf 811091) (lf 105563317338136)) (node (node (lf 15101075609) (lf 12348751898) (lf 15101075609) (lf 15101075609)) (lf 130306155323533) (lf 3211529) (lf 8412670155297269645356)) (node (node (lf 26941055131685) (lf 114355115524158) (lf 26941055131685) (lf 26941055131685)) (lf 2015430) (lf 3440961) (lf 7379562422871689527354))) (node (node (node (lf 13221568645) (lf 9150611997831264501844) (lf 13221568645) (lf 13221568645)) (lf 9150449853405433594008) (lf 131407411962059) (lf 864790088797028363)) (node (node (lf 99516339626131) (lf 891813890416492552) (lf 99516339626131) (lf 99516339626131)) (lf 126457260597442) (lf 9224480056518695862450) (lf 8486511163792654336024)) (node (node (lf 10773132750418740527108) (lf 936849888703545382) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 7449862223) (lf 3326229) (lf 8265042163909842763828)) (node (lf 3154468903) (lf 1794139) (lf 3457357) (lf 128655343566906))) (node (node (node (lf 9740205143287027277830) (lf 9150666044325327929434) (lf 9740205143287027277830) (lf 9740205143287027277830)) (lf 4765294659) (lf 15906480301) (lf 1053965465221333003)) (node (node (lf 7822230220957683957892) (lf 666609712141336588) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 114912455614601) (lf 2023607) (lf 9150422815860589019164)) (node (node (lf 125906229436549) (lf 891813893100847152) (lf 125906229436549) (lf 125906229436549)) (lf 131955422757064) (lf 3178789) (lf 136351522422836)) (node (lf 3959857203) (lf 6778806339) (lf 3408225) (lf 8633995070778330677320))) (node (node (node (lf 112711552966797) (lf 9150639028225121796196) (lf 112711552966797) (lf 112711552966797)) (lf 46734412161093) (lf 16175194349) (lf 8264916047727113371672)) (node (node (lf 1286173) (lf 101165002047508) (lf 1286173) (lf 1286173)) (lf 128657491853515) (lf 17249018049) (lf 9150395803058917769260)) (node (node (lf 1515697) (lf 936857586492899398) (lf 1515697) (lf 1515697)) (lf 48933972369429) (lf 3211569) (lf 8634031089679745056822)) (node (lf 1387172460461703204) (lf 15369543845) (lf 3539307) (lf 128656283091016))))) (node (node (node (node (node (lf 286725) (lf 8412670172889455689804) (lf 286725) (lf 286725)) (lf 99517816152213) (lf 13208400242012121219110) (lf 3539313)) (node (node (lf 918828892453707908) (lf 136354877866086) (lf 918828892453707908) (lf 918828892453707908)) (lf 97926681115941660810297348) (lf 141303419363505) (lf 8412526029114077249560)) (node (node (lf 1279038238836817932) (lf 101165002588180) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 44535388921869) (lf 3162371) (lf 9150422824656682041388)) (node (node (lf 58827831877675) (lf 114361558040656) (lf 58827831877675) (lf 58827831877675)) (lf 12544308434414017740820) (lf 3424565) (lf 9150593966940080570422))) (node (node (node (lf 2483101701) (lf 9150666036628746534988) (lf 2483101701) (lf 2483101701)) (lf 106115288719513) (lf 1876169) (lf 3506557)) (node (node (lf 29139004465171) (lf 5460866824533992112136) (lf 29139004465171) (lf 29139004465171)) (lf 8412634141899923931268) (lf 2007251) (lf 109961363914776)) (node (node (lf 11476967587) (lf 882795691482005540) (lf 11476967587) (lf 11476967587)) (lf 1062962225558880396) (lf 3195149) (lf 8486511174787770613804)) (node (node (lf 1351106279510458380) (lf 936856480538820676) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 66526426865737) (lf 3195205) (lf 9150503897146556252218))) (node (node (node (lf 13221666949) (lf 9150639019429028773972) (lf 13221666949) (lf 13221666949)) (lf 16778748074) (lf 9224435015574619766954) (lf 954868679756480523)) (node (node (lf 99516071190661) (lf 936823494652968968) (lf 99516071190661) (lf 99516071190661)) (lf 48933703852103) (lf 2040053) (lf 125354526933016)) (node (node (lf 99517413499043) (lf 91265371193382) (lf 99517413499043) (lf 99517413499043)) (lf 62128917192777) (lf 3293463) (lf 8412670159695316156468)) (node (lf 62126769446959) (lf 16779010250) (lf 3424597) (lf 8412670166292385923136))) (node (node (node (lf 106507) (lf 125359358771296) (lf 106507) (lf 106507)) (lf 13624713411) (lf 132507192090855) (lf 15435874315)) (node (node (lf 1253401) (lf 828743704692031500) (lf 1253401) (lf 1253401)) (lf 14027399305) (lf 206716307144792) (lf 7822338307344378200092)) (node (node (lf 12282290339) (lf 96762929332272) (lf 12282290339) (lf 12282290339)) (lf 1745107) (lf 3211559) (lf 7822320307239519846454)) (node (lf 12550840499) (lf 15772475619) (lf 3391845) (lf 8634031099575349706824)))) (node (node (node (node (lf 548883) (lf 116561923440716) (lf 548883) (lf 548883)) (lf 1098979476296204436) (lf 15503777959) (lf 3408249)) (node (node (lf 5435957261) (lf 138000118136858) (lf 5435957261) (lf 5435957261)) (lf 117111747289283) (lf 17248952529) (lf 8633895965198249279512)) (node (node (lf 1581213) (lf 107764488110102) (lf 1581213) (lf 1581213)) (lf 1495239061920104460) (lf 3293443) (lf 9150485875051465343020)) (node (node (lf 129205167038635) (lf 909834881834975294) (lf 129205167038635) (lf 129205167038635)) (lf 134154714497172) (lf 3391803) (lf 9150611981338590085174))) (node (node (node (lf 4630618117) (lf 8486511196778003169364) (lf 4630618117) (lf 4630618117)) (lf 12953526453) (lf 1117024664420122824) (lf 864776894657298443)) (node (node (lf 46732801187861) (lf 7231871349203642138632) (lf 46732801187861) (lf 46732801187861)) (lf 1630279) (lf 2023635) (lf 8412670144302153367576)) (node (node (lf 12013887651) (lf 828755801064947750) (lf 12013887651) (lf 12013887651)) (lf 6376005711) (lf 3326221) (lf 125355869110316)) (node (node (lf 97318390243469) (lf 936859779073704010) (lf 97318390243469) (lf 97318390243469)) (lf 53332287234073) (lf 3211591) (lf 116560715481146))) (node (node (node (lf 188423) (lf 136353669906516) (lf 188423) (lf 188423)) (lf 175926223028272) (lf 15906726093) (lf 13690830859)) (node (node (lf 117108525670533) (lf 7674728314962298044424) (lf 117108525670533) (lf 117108525670533)) (lf 44535120437257) (lf 8121147495) (lf 136349643374616)) (node (node (lf 11611185285) (lf 7674737338654227218470) (lf 11611185285) (lf 11611185285)) (lf 101553901350691461298487312) (lf 3195163) (lf 119858847760436)) (node (lf 11216124826914795126800) (lf 53332690018385) (lf 3178841) (lf 9150611986836148224064))) (node (node (node (lf 1155085) (lf 9150666047623862812768) (lf 1155085) (lf 1155085)) (lf 14161600707) (lf 16108085478) (lf 16643981319)) (node (node (lf 48929945329673) (lf 936825693675929612) (lf 48929945329673) (lf 48929945329673)) (lf 99740291179273090748661770) (lf 2056411) (lf 119857237147676)) (node (node (lf 1368229) (lf 111063023042622) (lf 1368229) (lf 1368229)) (lf 1794259) (lf 3326247) (lf 109963377180726)) (node (lf 12282388643) (lf 15772442787) (lf 3539301) (lf 119860189937736)))) (node (node (node (node (lf 1335429) (lf 9150593979034708475980) (lf 1335429) (lf 1335429)) (lf 1107986675685277862) (lf 16711999717) (lf 3539321)) (node (node (lf 1204243) (lf 138001058676774) (lf 1204243) (lf 1204243)) (lf 125908377215173) (lf 974947) (lf 102264782405656)) (node (node (lf 1843393) (lf 101166210138138) (lf 1843393) (lf 1843393)) (lf 112713566560397) (lf 3482023) (lf 8486421102795223040044)) (node (node (lf 1053944578930204834) (lf 936857579513495614) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 1720518) (lf 3350935) (lf 128655075131446))) (node (node (node (lf 9463472261) (lf 8486529211176512684116) (lf 9463472261) (lf 9463472261)) (lf 12953526425) (lf 1630363545429098538) (lf 1053936877918584843)) (node (node (lf 83418980840616371454885892) (lf 792708305369038856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 13490512067) (lf 1859795) (lf 116558433779736)) (node (node (lf 29140078338083) (lf 882806693175001126) (lf 29140078338083) (lf 29140078338083)) (lf 7449731147) (lf 3195157) (lf 8412535051706494795828)) (node (lf 1062946280693858444) (lf 12691792317210304249880) (lf 3342663) (lf 125356808634426))) (node (node (node (lf 79791760533807327459983364) (lf 9150621008329054142554) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 17248559289) (lf 16175177901) (lf 1008926169741606923)) (node (node (lf 7822122132367603810436) (lf 8781541966586139164680) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 13490512069) (lf 16712130743) (lf 9150395794262824747036)) (node (node (lf 15369281669) (lf 93464394448938) (lf 15369281669) (lf 15369281669)) (lf 132506252353741) (lf 3473693) (lf 125356405981236)) (node (lf 131954281685164) (lf 1859683) (lf 3162463) (lf 136352327729216))) (node (node (node (lf 81000834017446539126980612) (lf 8855473108646722584676) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 8338874188302428700867) (lf 202317723713616) (lf 85772107743256)) (node (node (lf 50031738724379) (lf 936825693676224524) (lf 50031738724379) (lf 50031738724379)) (lf 129207314768067) (lf 140754267570412) (lf 9150666010240467468316)) (node (node (lf 1450149) (lf 891820490707484740) (lf 1450149) (lf 1450149)) (lf 14698569875) (lf 3457325) (lf 8265096208204882935862)) (node (lf 6863008549520194945170) (lf 13134604253569890156580) (lf 3391851) (lf 9150611991234194735176)))) (node (node (node (node (lf 1597603) (lf 8634112166567665778764) (lf 1597603) (lf 1597603)) (lf 106115288719541) (lf 1892553) (lf 3391869)) (node (node (lf 12013707411) (lf 138001863180350) (lf 12013707411) (lf 12013707411)) (lf 125907840311429) (lf 811059) (lf 7822320290746845429784)) (node (node (lf 123158188490904) (lf 828753601907441700) (lf 123158188490904) (lf 123158188490904)) (lf 130305886822541) (lf 3227913) (lf 8486457131592242069548)) (node (node (lf 26941055131661) (lf 1071971067906097214) (lf 26941055131661) (lf 26941055131661)) (lf 16510501062) (lf 3473729) (lf 7527172404258653405242))) (node (node (node (lf 10000375941) (lf 125358553464916) (lf 10000375941) (lf 10000375941)) (lf 1531963) (lf 131407411765419) (lf 1080962874132037643)) (node (node (lf 117108525670547) (lf 936849886690279432) (lf 117108525670547) (lf 117108525670547)) (lf 1646665) (lf 991349) (lf 8855446045267516456984)) (node (node (lf 10773348923200854310916) (lf 101166210547750) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 1712209) (lf 3162391) (lf 9150485879449511854132)) (node (lf 4228243495) (lf 52232909840411) (lf 3490125) (lf 9150666026733141884986))) (node (node (node (lf 10268778629) (lf 131956025983066) (lf 10268778629) (lf 10268778629)) (lf 5033730115) (lf 8855504637150434525356) (lf 15033171979)) (node (node (lf 7822230220957885309060) (lf 666609712409772044) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 13490512009) (lf 2039929) (lf 102265050841116)) (node (node (lf 8412526040113556504708) (lf 936849889374634032) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 131956429430988) (lf 3195173) (lf 9150422830154240180278)) (node (lf 3557187619) (lf 7181492323) (lf 3440993) (lf 8855355999663247949896))) (node (node (node (lf 94568470126724) (lf 128658162139236) (lf 94568470126724) (lf 94568470126724)) (lf 55530505183301) (lf 132507192107185) (lf 9150359763266782461976)) (node (node (lf 15944730714125) (lf 828753600833699860) (lf 15944730714125) (lf 15944730714125)) (lf 1053962173263995074) (lf 17248952545) (lf 7527091331768779194412)) (node (node (lf 1450121) (lf 108863999901766) (lf 1450121) (lf 1450121)) (lf 46734814781461) (lf 3244337) (lf 9150539923744552026166)) (node (lf 1387172460461703188) (lf 9003074083391570215076) (lf 3285391) (lf 9150666034429723279432))))) (node (node (node (node (node (lf 548869) (lf 8634031101774372962380) (lf 548869) (lf 548869)) (lf 1098979476296319140) (lf 15504007367) (lf 3359091)) (node (node (lf 9961593105863934033926) (lf 136355146301546) (lf 9961593105863934033926) (lf 9961593105863934033926)) (lf 97926681115943859833552900) (lf 132507191877809) (lf 9150395792063801491480)) (node (node (lf 10537312397) (lf 882786895388983316) (lf 10537312397) (lf 10537312397)) (lf 42336231399437) (lf 3187075) (lf 7527172396562072010796)) (node (node (lf 90068884478223274941366282) (lf 1071971072872398928) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12544308436063486509076) (lf 3473717) (lf 123157516910646))) (node (node (node (lf 4630585349) (lf 136353133035596) (lf 4630585349) (lf 4630585349)) (lf 12416639129) (lf 2040049) (lf 3539325)) (node (node (lf 29139004497941) (lf 828743704423596040) (lf 29139004497941) (lf 29139004497941)) (lf 8412670170696942895236) (lf 2007219) (lf 8265060162915189489688)) (node (node (lf 12013838499) (lf 936838887815757860) (lf 12013838499) (lf 12013838499)) (lf 1062963875027648652) (lf 3244301) (lf 9150593961442522431532)) (node (node (lf 1351104630041640972) (lf 936857580050448454) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 48933972287513) (lf 3260741) (lf 8412670162993851039802))) (node (node (node (lf 13221798021) (lf 128657088397396) (lf 13221798021) (lf 13221798021)) (lf 137451504287914) (lf 9224444022773874507946) (lf 12885426187)) (node (node (lf 117108257235077) (lf 74772696776712) (lf 117108257235077) (lf 117108257235077)) (lf 44535120453641) (lf 2007269) (lf 126454038577176)) (node (node (lf 125905692565667) (lf 1071947978161766438) (lf 125905692565667) (lf 125905692565667)) (lf 53331750363153) (lf 3326231) (lf 8486457135990288580660)) (node (lf 62126769446957) (lf 1576312652513886286) (lf 3473749) (lf 116561118134336))) (node (node (node (lf 221195) (lf 8634112177562782056544) (lf 221195) (lf 221195)) (lf 14161584323) (lf 131957436268774) (lf 1080992560946429963)) (node (node (lf 13745439023113) (lf 666609714825691148) (lf 13745439023113) (lf 13745439023113)) (lf 936859236700815496) (lf 17249018041) (lf 8412670146501176623132)) (node (node (lf 15503646887) (lf 1071953475719905328) (lf 15503646887) (lf 15503646887)) (lf 14698586323) (lf 3227943) (lf 8265042165009354391606)) (node (lf 12148170915) (lf 15504007363) (lf 3424613) (lf 8855392028460266979400)))) (node (node (node (node (lf 548899) (lf 119860458373196) (lf 548899) (lf 548899)) (lf 1499191) (lf 135805726941383) (lf 3424633)) (node (node (lf 3288473609) (lf 138002265882650) (lf 3288473609) (lf 3288473609)) (lf 125907840311491) (lf 16174948529) (lf 100065759117336)) (node (node (lf 1843357) (lf 108863999754262) (lf 1843357) (lf 1843357)) (lf 1495237412451287052) (lf 3318163) (lf 109962706092076)) (node (node (lf 129205167022243) (lf 936856480001851454) (lf 129205167022243) (lf 129205167022243)) (lf 1098995421161226388) (lf 3440955) (lf 125356540198966))) (node (node (node (lf 2483200005) (lf 8634085149367948017748) (lf 2483200005) (lf 2483200005)) (lf 106115288703129) (lf 1925227) (lf 10469212171)) (node (node (lf 83417800140907063963435012) (lf 7305658325498614562824) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 12027628456416746422278) (lf 2023603) (lf 8486457120597125791768)) (node (node (lf 15235113123) (lf 828759099599880230) (lf 15235113123) (lf 15235113123)) (lf 7449747535) (lf 3244303) (lf 9150638997438796218412)) (node (node (lf 1062946280693907620) (lf 8781587038866296668234) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 66526963769369) (lf 3227975) (lf 9150566947541339553850))) (node (node (node (lf 319495) (lf 123159932829786) (lf 319495) (lf 319495)) (lf 21475369022) (lf 15906726061) (lf 1008922871206674443)) (node (node (lf 117110136348821) (lf 882780299661443080) (lf 117110136348821) (lf 117110136348821)) (lf 48933166948361) (lf 8121147447) (lf 9150359765465805717532)) (node (node (lf 15369347237) (lf 936839987864404006) (lf 15369347237) (lf 15369347237)) (lf 101553901350691461298454544) (lf 3244315) (lf 8486511179185817124916)) (node (lf 12953460909) (lf 193520556769360) (lf 3277145) (lf 125357211287616))) (node (node (node (lf 42334217805837) (lf 131956428636256) (lf 42334217805837) (lf 42334217805837)) (lf 15235342531) (lf 16040935654) (lf 16643981323)) (node (node (lf 1261056275853262868) (lf 828753600296828940) (lf 1261056275853262868) (lf 1261056275853262868)) (lf 120410282221763) (lf 2056379) (lf 9150611967044938924060)) (node (node (lf 1450151) (lf 114361557975102) (lf 1450151) (lf 1450151)) (lf 1728707) (lf 3195179) (lf 7822338321638029361206)) (node (lf 12282388627) (lf 1876069) (lf 3408231) (lf 8412724213885960978504)))) (node (node (node (node (lf 1597573) (lf 8855464088253328293964) (lf 1597573) (lf 1597573)) (lf 135252279746738) (lf 1892581) (lf 3187075)) (node (node (lf 1543675923) (lf 93466340605994) (lf 1543675923) (lf 1543675923)) (lf 117111478853765) (lf 974931) (lf 8265006119719660945432)) (node (node (lf 12953297049) (lf 936842186350477338) (lf 12953297049) (lf 12953297049)) (lf 130306155323589) (lf 3383707) (lf 112161729380396)) (node (node (lf 128655344099490) (lf 108857557303358) (lf 128655344099490) (lf 128655344099490)) (lf 2015442) (lf 3375425) (lf 131953610063926))) (node (node (node (lf 10000343173) (lf 8634103163766457532500) (lf 10000343173) (lf 10000343173)) (lf 16711688377) (lf 1630363545428901930) (lf 1080958476085461003)) (node (node (lf 99516071190675) (lf 101164197068808) (lf 99516071190675) (lf 99516071190675)) (lf 15503794375) (lf 1859763) (lf 119856968712216)) (node (node (lf 55528894275619) (lf 891813892429758502) (lf 55528894275619) (lf 55528894275619)) (lf 6375989319) (lf 3227925) (lf 100067638165556)) (node (lf 3288719399) (lf 12691900403601361141784) (lf 3244363) (lf 126456320278586))) (node (node (node (lf 9740205138888510980100) (lf 126458467762266) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 140750441873584) (lf 15906676941) (lf 14630469643)) (node (node (lf 7822230220957885309074) (lf 936823495189987336) (lf 7822230220957885309074) (lf 7822230220957885309074)) (lf 110514274869385) (lf 2023655) (lf 98966515908636)) (node (node (lf 125906229502117) (lf 1071950177185021994) (lf 125906229502117) (lf 125906229502117)) (lf 1080987069898653896) (lf 3490077) (lf 126455917625396)) (node (lf 1466419) (lf 6913040483) (lf 3211615) (lf 7822338331533634011208))) (node (node (node (lf 95118293049477) (lf 9150621013826612281444) (lf 95118293049477) (lf 95118293049477)) (lf 1613893) (lf 202317723713584) (lf 7379472332187444281368)) (node (node (lf 10404224881745549475850) (lf 76971720032268) (lf 10404224881745549475850) (lf 10404224881745549475850)) (lf 119860459299010) (lf 17249018097) (lf 136349911810076)) (node (node (lf 1515685) (lf 936856486981271620) (lf 1515685) (lf 1515685)) (lf 1744981) (lf 3506477) (lf 8412670160794827784246)) (node (lf 1482805) (lf 1603345245796859940) (lf 3441003) (lf 125357748158536)))) (node (node (node (node (lf 106663500726404) (lf 9150621000632472748108) (lf 106663500726404) (lf 106663500726404)) (lf 12416639157) (lf 1974501) (lf 3416479)) (node (node (lf 14161191059) (lf 114357061681214) (lf 14161191059) (lf 14161191059)) (lf 125908377182341) (lf 679987) (lf 8265042148516679974936)) (node (node (lf 2617548835) (lf 882806693040783396) (lf 2617548835) (lf 2617548835)) (lf 1062963875027697860) (lf 3260681) (lf 9150539918246993887276)) (node (node (lf 24741897609229) (lf 130849266401342) (lf 24741897609229) (lf 24741897609229)) (lf 53332287332425) (lf 3522881) (lf 8043681238323460374586))) (node (node (node (lf 11074117765) (lf 8634112170965712289876) (lf 11074117765) (lf 11074117765)) (lf 1414164371814629418) (lf 9224444023324234498250) (lf 12080021515)) (node (node (lf 117110136283283) (lf 101164197281800) (lf 117110136283283) (lf 117110136283283)) (lf 44535120453701) (lf 958565) (lf 9150593950447406153752)) (node (node (lf 11611185315) (lf 101166210596902) (lf 11611185315) (lf 11611185315)) (lf 53331750395977) (lf 3211543) (lf 109963242962996)) (node (lf 7449468967) (lf 1558295504352788506) (lf 3244369) (lf 136351925076026))) (node (node (node (lf 13490004101) (lf 136354072559706) (lf 13490004101) (lf 13490004101)) (lf 5033746499) (lf 1957999) (lf 1053967664244621323)) (node (node (lf 10256632912558071889926) (lf 6051198665889813790732) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 14027399365) (lf 1693419988264583256) (lf 105563585773596)) (node (node (lf 1368103) (lf 101166881636400) (lf 1368103) (lf 1368103)) (lf 131956429430984) (lf 3227941) (lf 102266795671606)) (node (lf 3557187603) (lf 15504023779) (lf 3490145) (lf 9150503904843137646664))) (node (node (node (lf 112160656171140) (lf 131956697071716) (lf 112160656171140) (lf 112160656171140)) (lf 55531042054213) (lf 17248952559) (lf 7379508360984463310872)) (node (node (lf 1279038238836817932) (lf 882806691967041556) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 128657491845314) (lf 17248952513) (lf 8264961094718503436332)) (node (node (lf 1515657) (lf 1071965575314260038) (lf 1515657) (lf 1515657)) (lf 48933972254741) (lf 3309873) (lf 116560447045686)) (node (lf 11363716796102272647188) (lf 1892455) (lf 3408241) (lf 131954818023496))))) (node (node (node (node (node (lf 548875) (lf 8855392030659290234956) (lf 548875) (lf 548875)) (lf 1098979476296319124) (lf 16040911047) (lf 3252619)) (node (node (lf 1140957193) (lf 136355548954736) (lf 1140957193) (lf 1140957193)) (lf 112713432342723) (lf 16175177937) (lf 98966247473176)) (node (node (lf 10537304204) (lf 101166210138134) (lf 10537304204) (lf 10537304204)) (lf 44535388872717) (lf 3195139) (lf 7822320301741961707564)) (node (node (lf 102815948431523) (lf 130854232637528) (lf 102815948431523) (lf 102815948431523)) (lf 117112149942421) (lf 3522869) (lf 8486529194683838267446))) (node (node (node (lf 1409392645) (lf 119860995244116) (lf 1409392645) (lf 1409392645)) (lf 16711622839) (lf 1974473) (lf 3383707)) (node (node (lf 46731190542357) (lf 101164196741128) (lf 46731190542357) (lf 46731190542357)) (lf 8412670172895966150788) (lf 2056439) (lf 8855355973274968883224)) (node (node (lf 15235063971) (lf 90165859565604) (lf 15235063971) (lf 15235063971)) (lf 5436465227) (lf 3260685) (lf 123156845821996)) (node (node (lf 97318390292621) (lf 8781587036667273412678) (lf 97318390292621) (lf 97318390292621)) (lf 66526426865689) (lf 3342661) (lf 8486457139288823463994))) (node (node (node (lf 7231862348606289805445) (lf 9150666041026793046100) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 35738356244535) (lf 16175177963) (lf 13422362635)) (node (node (lf 117110136316053) (lf 1071931485487349768) (lf 117110136316053) (lf 117110136316053)) (lf 48933166964745) (lf 2007253) (lf 9150638986443679940632)) (node (node (lf 125906229436579) (lf 7674728331454972461094) (lf 125906229436579) (lf 125906229436579)) (lf 101553310987325458780586000) (lf 3424537) (lf 9150539922645040398388)) (node (lf 62126769446929) (lf 1576312652513886286) (lf 3490133) (lf 119859653066816))) (node (node (node (lf 352267) (lf 9150621011627589025888) (lf 352267) (lf 352267)) (lf 15235326147) (lf 131957436268774) (lf 15704342539)) (node (node (lf 48929945346069) (lf 666609716570521612) (lf 48929945346069) (lf 48929945346069)) (lf 1663051) (lf 1153058410315284664) (lf 9150539909450900865052)) (node (node (lf 127005875298467) (lf 107764488110142) (lf 127005875298467) (lf 127005875298467)) (lf 14295916739) (lf 3260711) (lf 8633977046484216512566)) (node (lf 12148170899) (lf 15504007331) (lf 3457381) (lf 9150539933640156676168)))) (node (node (node (node (lf 77978150488493595035746308) (lf 8412724216084984234060) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 34638307581975) (lf 9076870067985174806694) (lf 3449251)) (node (node (lf 5435957257) (lf 101166210785318) (lf 5435957257) (lf 5435957257)) (lf 125908377182403) (lf 141303419117745) (lf 8264979098121896673304)) (node (node (lf 1581209) (lf 114361557975062) (lf 1581209) (lf 1581209)) (lf 114912724082885) (lf 3416479) (lf 7822338316140471222316)) (node (node (lf 102266125508770) (lf 107758045659198) (lf 102266125508770) (lf 102266125508770)) (lf 134154714382484) (lf 3473723) (lf 8634112154473037873206))) (node (node (node (lf 4630683653) (lf 9150593983432754987092) (lf 4630683653) (lf 4630683653)) (lf 12416622745) (lf 61030076604459) (lf 918828887084204043)) (node (node (lf 83418980732527781374738436) (lf 7674593206973476683784) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 98531217785703672605851654) (lf 2056403) (lf 8855392002071987912728)) (node (node (lf 8338730055520019054755) (lf 792724798043455526) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 5302214727) (lf 3260687) (lf 128654404042796)) (node (node (lf 1062946280693907596) (lf 1071971067906162768) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 66526426767385) (lf 3260743) (lf 123157785346106))) (node (node (node (lf 581639) (lf 9150612001129799385178) (lf 581639) (lf 581639)) (lf 175926223028272) (lf 16175177957) (lf 1053958868151468043)) (node (node (lf 117110136283269) (lf 7674737322161552801800) (lf 117110136283269) (lf 117110136283269)) (lf 48933703852041) (lf 7986798647) (lf 7527082315773431414812)) (node (node (lf 12148056197) (lf 882798990016888874) (lf 12148056197) (lf 12148056197)) (lf 123709085556937) (lf 3375389) (lf 9150593965840568942644)) (node (lf 16174686381) (lf 17248821457) (lf 3342681) (lf 126456722931776))) (node (node (node (lf 80999653353768227677749252) (lf 136354475212896) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 14161633475) (lf 1974385) (lf 8412417942723020161048)) (node (node (lf 10268876937) (lf 101164465717260) (lf 10268876937) (lf 10268876937)) (lf 129206375243971) (lf 3113076) (lf 125354795368476)) (node (node (lf 1515687) (lf 12348751934) (lf 1515687) (lf 1515687)) (lf 1728659) (lf 3375405) (lf 8486421108292781178934)) (node (lf 12550824099) (lf 1603345245797105732) (lf 3424615) (lf 9150593976835685220424)))) (node (node (node (node (lf 1335443) (lf 9150611993433217990732) (lf 1335443) (lf 1335443)) (lf 1107986675685277862) (lf 1974503) (lf 3219847)) (node (node (lf 1812111379) (lf 12348989528) (lf 1812111379) (lf 1812111379)) (lf 125908377247941) (lf 974899) (lf 9150449835259330035736)) (node (node (lf 15100780697) (lf 114361557975066) (lf 15100780697) (lf 15100780697)) (lf 114912724033677) (lf 3178761) (lf 8265096202707324796972)) (node (node (lf 1417261) (lf 1071965570347876414) (lf 1417261) (lf 1417261)) (lf 16510501062) (lf 3408193) (lf 136351656640566))) (node (node (node (lf 11074084997) (lf 8855464092651374805076) (lf 11074084997) (lf 11074084997)) (lf 16711622809) (lf 1630361895557480490) (lf 11543085067)) (node (node (lf 117108257235091) (lf 882806691161735176) (lf 117108257235091) (lf 117108257235091)) (lf 15503777987) (lf 1728691) (lf 8412724187497681911832)) (node (node (lf 55528894341157) (lf 909828290939273254) (lf 55528894341157) (lf 55528894341157)) (lf 7449731143) (lf 3277077) (lf 7822320306140008218676)) (node (lf 7449485359) (lf 12691900407449987383320) (lf 3375437) (lf 9150639005135377612858))) (node (node (node (lf 9740205143286557491204) (lf 128657491050586) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 1597507) (lf 15906676909) (lf 1026943867054456843)) (node (node (lf 7822230218758660702340) (lf 8781587002582412951560) (lf 7822230218758660702340) (lf 7822230218758660702340)) (lf 14027399367) (lf 16577781943) (lf 100066027552796)) (node (node (lf 125905692565637) (lf 936842186887659562) (lf 125905692565637) (lf 125905692565637)) (lf 123159329734856) (lf 3522845) (lf 9150666023434607001652)) (node (lf 3691421747) (lf 7181475939) (lf 3318163) (lf 8265060189303468556360))) (node (node (node (lf 112711552835717) (lf 126459138850916) (lf 112711552835717) (lf 112711552835717)) (lf 55530505150531) (lf 202317723467824) (lf 7822194189957278826520)) (node (node (lf 10404368996933625331722) (lf 1071933684510605324) (lf 10404368996933625331722) (lf 10404368996933625331722)) (lf 128656552321218) (lf 17249018081) (lf 8486313016404165951532)) (node (node (lf 1351817) (lf 107764488273988) (lf 1351817) (lf 1351817)) (lf 48933972369477) (lf 3522861) (lf 8486457137089800208438)) (node (lf 29140480991253) (lf 15369789637) (lf 3457387) (lf 126457259802696)))) (node (node (node (node (lf 872488965) (lf 126457528238156) (lf 872488965) (lf 872488965)) (lf 101717107974297) (lf 16711983305) (lf 3441021)) (node (node (lf 115460667506835) (lf 16845045822) (lf 115460667506835) (lf 115460667506835)) (lf 8412670172896167502018) (lf 13651122103079349665842) (lf 8412616101106624823320)) (node (node (lf 2885984291) (lf 936849888569327652) (lf 2885984291) (lf 2885984291)) (lf 936861435992506508) (lf 3293449) (lf 116559775957036)) (node (node (lf 26941055082509) (lf 7674737355146901635140) (lf 26941055082509) (lf 26941055082509)) (lf 66526963769429) (lf 3547567) (lf 109963645616186))) (node (node (node (lf 13221601413) (lf 9150621005030519259220) (lf 13221601413) (lf 13221601413)) (lf 1414162721943142426) (lf 9224444023324234498218) (lf 12214255627)) (node (node (lf 99516339658901) (lf 882780298319216648) (lf 99516339658901) (lf 99516339658901)) (lf 48933166964805) (lf 958549) (lf 123155503644696)) (node (node (lf 12148056227) (lf 1071957877524906022) (lf 12148056227) (lf 12148056227)) (lf 62127843418185) (lf 3227927) (lf 112162266251316)) (node (lf 7449600047) (lf 137453652033738) (lf 3342673) (lf 109964048269376))) (node (node (node (lf 13490135177) (lf 8486529217773582450784) (lf 13490135177) (lf 13490135177)) (lf 6644359235) (lf 62129856929895) (lf 1080989262411497483)) (node (node (lf 1252013892092182534) (lf 6124985642184786214924) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 114912455598217) (lf 206716307161204) (lf 8265042150715703230492)) (node (node (lf 10846928735012479320070) (lf 882802288551772208) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1728595) (lf 3309861) (lf 7379562420672666271798)) (node (lf 3959873587) (lf 15772459235) (lf 3514795) (lf 112163608428616))) (node (node (node (lf 112161729912964) (lf 136354743648356) (lf 112161729912964) (lf 112161729912964)) (lf 55531042086981) (lf 16175194321) (lf 7822230218754297856024)) (node (node (lf 156132597514260) (lf 891813891221798932) (lf 156132597514260) (lf 156132597514260)) (lf 1679437) (lf 17248821441) (lf 8486322023603420708908)) (node (node (lf 828759099600830600) (lf 111063023157322) (lf 828759099600830600) (lf 828759099600830600)) (lf 12544308436063486623812) (lf 3375413) (lf 119858981978166)) (node (lf 1387172460461588500) (lf 61029808136231) (lf 3457393) (lf 136352864600136))))))
set_option maxRecDepth 524288 in
private def p17257 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x28fa52fc26d04d612e252ec3630711296e0f0820494b30b4c15c4a578c3601c2247c44b08851226247848909e52956043801f00a1294e06980db01360812528c3631429293e12c82ac949b016425783469497076411e4a49860e01c2523c2a1054a11541904a458a2e180629d862489171804243c48b090e13ca521c37d015d28f606f854d01ed28ae09381f8945304940ad4a278a360152512c259055d189e22681ac8c4b026406f462384c20b4c1524621889613ca30ec9d707e5185e13082a48c2b099c13284b88c1f14ec06f41c9811200a40cf81c88c0f16ec302460186ba28f41ac421989b2084a108c211095a08622fdca2b055d038604c80e08393018c0e44505809e14122fbc08f145117c6031861c8bdf0ca451241b980c6289a090c1b902410156024805480a3012402840578092015a029c04900a50fce25e83f281eb019407a415f809a057a039c06300e503de03280f6855f013c157406f80c601ba175c06905d50ab602782ac8563013c15840e18096038206fc04b01bd01c603180708bcb0d0418441fd898207f20fdc4c103f507fe26081fe870b12fc1c24383897e0e0a1c0c4bf0701138e25d84e286ff12fc1bf43f5897a0fd21f7c4bd07dd0fc625e83f08bbf183c2f745478c1e151a2cfc60f0bc91576303855c8a6b181c29a45038c2a140a2cec59f0b3916462cf85908b0f167c2c345778b3e15da2abc59f0aad17762ef85dc8b8f177c2e345bb8bbe16ea2aac5df0aa9179e30085f68b7318042dc45d78c02179a24fc627093d173e31385f08b27164c2e745bf8b2616fa2d3c5930b4d157e2eb855e8b9b17ec2e6400f8c2e003a2d1c6170b45156e30b855a89df189427746058c4613ba283c62109dd127e302849e801f141c00745038a06003a520c09901bb012c06e459589821652104c4c9041110fe274843e848313b4120438b898e0e2a1e0c4eb0781110e2748442878713ac1e143bf89d60efa1fdc4c507f50e3e263838e8713131c1c4438d898e0e32220c4e9088111162748444887b13a421e42078992081a105c4c904150816264820489cf130c273424389da090a4edc4c913b528fe1f4801c8ae716143008572947b0c644ea4a3b88b206b251cc459063928de22681ae8a9318542a4456980c602240cf802900dd142e007850b0ad128d600d82a694670ad41cb4161809a058229bc5fb0a6d26d623883488c0716a428b424f849e16742cf8603136928c63018a2f8b3e16741284a2985960d1a000c20f0001289e00f8072943b0c9c024825d143928960248a1d858a0aba4f1c4ed09d2065400d84eb05f912be28d85bc894f129c257839480130124004405980920162004c02300a1000602480010bae15a40af800900062872000c0490a3e150c000454d944e15322d9c5930b651876024808700de014c30dc51b0a49162e30e858a835716fc2c9852a830b06ac0c245998c1a1662285c5d70a15137e26f85c389de182c30e861a8b13170c2c4460d8c1e18322e0c61d0b8116560ec81fa8acb092c2ca85888a7f07640fcc4c103f114b630385648a37181c28d408580960212284c6270b110216042852d0a1214fc07049c3806a278a291c6170a4516c624f84ef138618122b6c9d707e1061601e807a8243019c0268121145206142b186170ad91586044819f03951436019807a8a0b15842b485050a1a145c2d88a24945b14b40424a25944a01522d6c6070b5928ae2b485d70b6128a609081608af30b8c030400180a2000406e41c980de072429186170af114be2978084944f181c29f452f8a5e150406e457d8a1a15f2512c005055d14ee30a853a94470b441514a218c2a15822a5c6170a9516a630a85a8943f021429685090a7e037a50ec0dd00a214ec30a85168a67185c2994a1b8a1a15a250cc3d70862145628a85f08be718742f94a17807601ea2ffc4750a27144c2ff49e982a227a250ac4c705220e22509c4cb09b9284607980fe938f182c287c50f0c36271a304c6090b11160630e85808a2b145430cc61909dd283e50085d8941b049400e45958a2a1652505c4c306c603341c545c38a2a165412645118b86144430fc61f09dd2826263836301820e2a2c1c583049a14442cc4a0783f6049e27781270b0528161268a038b2e2806287861b09dd27fe25d84de93fb131c0f180c7040d27ee2a889f98c1e170a2e8c5d10c4e153a4fbc6270ba11826313860893eb13b4120824303de06424f9c55113e3183c2c1447988f213ca4f7c01100320a824f6c26905e927ae13482fc93d31324115820493cf101425c424589da09124f2c4d50571278e077806093c316bc2a0c5fb0a81277e15c89dd880a102425c49db83c608124ecc4bd07ea275e27785e5024f183c30f4125824a049c25c45d3895212cc1ca44ab864e0d2a1ccc6150ba50e4e1cc84ab072527561e784f289ff13fc27949d3872a0e4c26a89d0939b098c4e649d185a2273e13082b8939b0c3c17a49c986da0dbc25b84a3139208124e5c4ef0496186c30e8596939305640a3801c938f12ec27749c589de17444e1c6270c31270625d84df07e226fe30585e38c3a178a4dec4ef0ae6180431049bb88b213ca4dcc165042d138625d84cd09c126de1b38369003926d60e284769367077c123823c825304a40b441a1838a068226ec4bb09b926c619f83431025) (ReplayFast.packedGroup 6 0x2af20d1c1a5088e068c224865f0c7a113431a813700c6019c5cb8634834b18f40d181a50c5e0bfc260830b089e116a28ac2f905ee09bc1e0444f8c7a068c227400387fe000a227c56f03490c361e084b704890c2e0d284c10a290696317806900c6019c332830b089e197409b81a50aea16ec186827504fe2974327457180ca019c53d456f898201a403384170cc60f6c551445b88b6141c03480670bce10dc1ed84150cc5145622b8453172a197a185c66508a618ca0d1c63d034615bc28a862f098213c403480630a0e16e4185833b07a115be3178a770b720aa228ac62f00d2018c0338659089a11243188657026e06942b8856f0aea27c44fb85bb061a09d413f864d0a2a0e3405081fe8a2b0194034835f06ca0ef432941a38c5e068c21a8a750c6e115c3304435898214520d1c4c100d2019c21a806900c6019c4de81a308e22a42317c62f08aa192a324c9bd034518be33084c1173218bc22684590c912e660338063026e2e5e0d28577098213ba317c4c10c5e112c5cb421383d2084a5cbcb950c6519263248b958a2a29d256ecadd087d14160f182408007000c2824b93808203625c8c7f708be1fe240ec83f04fe207256dc01f15b5057e08e81bb02bd2e3e1f3801c971b101c15c4adb810e2b6c0284b8b88960fa4177843c971300fc03d4b8785920c1c015808b065209645a785ab0b5a168c2de828107420d1a5c2c03905c201822e8c4cb07aa17444ff4b4b87fe2d2a5c1c56302bd2e060508aa0941f283c1e64b7f954a0d622aec09501bd092618789cd03932ac4150406f833e04740da81c900de0924292855d0a5a2bc40af81f5041a08e2037c19f00dd2df601380fb015d2dee23f846a80e7067c0394b79823a057a5bbc18313652dd6256839a96e70b144c14585859e25e21fac13703fe16141fa4af789b22bda57dc4cd15f62c825b8c49703f52dbe20a82a4895312cc2548396800306ec0004b6d882e0d725b5c2c112e92da6178843c96cf116403c832496cb114422382f68b072d8445c42af8b061652001c00d00060aba5b1c3d507dd2d8616282cb12e52d7e28b85a90559180e301807096bb115c2794b5b81520e125accab515a52d5e2d1828096ab115c0aa8ab3956608125a9c51d0b5e0b14156800500a51416282816096a307a41204b4f84b20afc1564b4d823a2d2e0de8160944f0d1c51385bc969300cc0304b47936e0e325a2c3130e87098c17a46e586da09c425c46d18b32138a341c07908b20c8221cc43904e20bda337c6830da219bc05486e48da3029405586aa8d071a0c36880a70e85174630585e307dd04062e88100968713b42794b4189b212e259fc4d3044e139a0fec49b03f92cf613e8b3b87ae0fba59cc27b07dd2cde1ce827d15592abe2fe84768c0f27c42cf8aaf03f517860f380bd041110c61eb85e10b9e10c22f2c6070bc92cd622f83db08612cce22c8079035d14fe260853e956b2ad42f54b3193e207e2597c14904152cb619f847296570f5425e85b0965309fc1f7437f8b8e0dfa593c4bb164b280430584e295eb137457a860a96470fc42c2c5d70b092c860eb81fa946713545194b1f897613ba29fc1270a7d2c76174843096370e8458cc36107012c5e1eb818305d210da2e4c1fb0b0e172258ac23715792c4e2f3858e9623141c587c5d707dd17fe2ff8506961b0f7425c4b0b899a2a7a584c51508652c1e1eb83f095f7161c57d4b0583b2281a581c4c909e52a6654c861e8a2314441bf4b01940217f257fc4bb14e52bf626884f909cd2bee30989fe95f300fc03f4af786c60e5257ac4c114012bce0c186190a1208f2096c12b025a12e252cc26114b12bc608e8138845b08b4577c0c304152bb64bb82cb13052bae091818e95d300dc0304ae7910e1cc44e587d295cb09f44ec49bf937e27fa535c36314d50fce1eb83f295c712ec570c5c309c1272e0e289ca95bf166427048e791ce03a446c4add888a112c17a40f5813203d256dc61b00dd290e0178a4295b327ac4f6844b087d2b5e1668ad586fa0eca50fc04b143d2b4e1ea83f095a302fc10340db8292081206ac0c7045a081a008c0db00220352567c4c10c312b361b28a149597111c2794ac984d20ae2563c4bf0a0d2b161eb8a7507de2b0e2cf85f4958313ac2794abf89ea13ca55ec4d109cd2aee28883849573155c53742a98982141a14fc29f002a0aa255bc03f0626098c1504ab58b0e07e2559c4b507f5271625f89c495630d941c54aaf89360fba556c5c10bc60fbc24c837e9557078c10444358c32173c21a4aa989b20e6a553c15104152a9627d84f29547141c2f3843695430d8c1c5458d8b1a27c42ca421589b2085254fc4bb09bd2a761ef843c953709d41c44a9993f20e0211fc49d047d2a5e30584dc952b124c1f74a93873e0dfc13a832506760f32548c60706152a3e1b583c08b3316641264a8d819a0822545c0c107152a260e281a2950f02ac0814a85831610fa2abc55709dd2a0e260861903b2142411f4a8193ee29a253fc4c709e529f60c5824494f7076411f4a798246064253bc06900c629c253ac06900ce29b2539c5c309b929c61a0830a94df019403181008c1b183426e4a6d87ae10da535c0cd071529a61b083bc94cf00fc03e46038a4616aa157c2af0c060152532c3e30879298e019807c94c311641914a3f87d6)) (q (ReplayFast.packedGroup 6 0x6040d64c618316113a542ca7503162f5253ac44d1509142e08e850b02bd18d6194863494c301e453044d388b229d2044c43b172d01ce04480728453134c27b822880df021c037452f809614ba2fdc3ff0bf62d2a62fc2cb004a014a55dc4bf157531760538a9898b700d40304a11815616524fdc043054116662cc89fe87030d84053838113f62842626c05f01e1039648188bd01ca24423b1cc0118991d3e3b1874e8fe30a743f847698ed21f4a62cc36d04e52ffe26c8bfe98af06540d84af189aa2bc2317c02b0c5d3156091819298a7078c1034c4f84c600723b9c26f05e91d8e3b983a90ec5283e2608a0e9683313c39847698f7a091c3cb476583c22d023b1c7630eca0e7c3b447b9848e1ee2628c261188d313e44281830f79313626c8af09897063c2214c4981720072383c709073e1c1a623c1e503ce00723f8c28f0fe129ce25d8be714e530060f58c008e171c2c392839d0e3930060f6801c8fc3300434d83ad0fc130061d3839f0d391fc60668c468d7b1fc435e8c01105d311e2f08209188b079400e4c43819a082a620c9b7003a02ec1c5478398821cee39d87828ef702fc105474f8e9e1dea620c7ff10960e744374c3f848e1a4a61ec09b013a12e24f1c33d187d1cde39b89fe861b062c1868c3d13c530fe13c839d134530f6226818b00f205340d849e383160f7c226844313c60bd261dc6b5074a1faa61cc173040930de3e98251110d19d661b83a3074e19d261bc707075e19da61acc3507460e9c3514c358fd230ce1d786b298630a8c617c261072d1e562668794985b09d452e4437830210da56dc19f15b510de17384368c1b183430f4c2b983e0812614c36d0dca09ca613c27f184d085e0b58216984f09f43ee4c2587161e2c0508bf2956b2ad41f84c2389aa12e45c7c3e5171d3086145838c83a313f40e84c1f827e053c00e4c1d897a2c92306c59f0c1a124c1f84ba5974a302a3edc27f04fa1f6a60dc1d71702281a60cc4bd1395305e11a8afc982b09f44054a9b897a2a6a609c4bf04a1197e1d080a90cbe187a608c0a91379303e214870c981b114454e4c0b87ae10ca604c2e70cb108a611484e68c9307143244c07898204dc602c61f13e2167c0fc849b07e128c65188476849f07141274c03897e2f065e0861e975312f45d44309867e0c22600c3ab0fcd2ffe1b684b897fb14cc2d545ff838a17fa5f8cbf117f700fc0834bf988be280a5fbc0a9140d09460e2825097eb02a458d4bf383ae281a5f8c07f020d2fbe009801b05412c362628b0c97db0a341fd47f18fe21af25f5c39f07460e9c34e4be9899a132c3bb47f187420e943f7478390620ea43f4474f8f060e743b4473b873e0e8c3f8473789961d52329c6530e761d3c1ce87468ca72fa432983a90e6d2fa639c83a30e811dce3b983a30ec91af635e86a1073a1ac25efcbdf04892f9e26684cb0f212f961ae831c97c30a745f0467d875219f25f1c3db08be10ca5f0c24117bf07bc0f8801c86470bf41914199833211d2598c49b16612f765de81a09407071423a42519406094217dc26305f52f6e266879297b312d41204bd789962bfa55ac49715692aa61b18aa88aaf13042ab4a078982281a5dac4bd176907f64f881fc95c312ec570878c95472a8c1214297852e2972551c18115452a6e30f859f07ae0d8c54d4bd5896a09125e9c04305452f460508b20903f132c40f4bcf89aa12e254dca9b07dd2cee13a80a1071926fe4df8b3a8bd309f459e837f86fe17a25e6c4bf14012f2e09b89d8979309fc13e87d8978f09fc28844a5894a2d0a5e2c3610a21084e0b282129457029c343471383ae130451546fb8e262ee437d45c98b920e125d7cbaf0bd12ec625f8bb093830f5426589c0893f075c267849e8e9b0e7c3a64bc38c1616040fc849b138107460e88254961b13645864bc18b3e2cf2288c4bf0a212efe25f8126977b06041224bbb815612fc5b84b2396462eda5dcc4cf09bf12f426f4af5873e2bd25dbc1d703f107fe09b81fe976b0f5c588421389ae084a5d9c1c1035906be1eb8b28807b06b40d7803d00f92ec6302812703f6171c24e8382975f171c1c24bad86e60f0232ec65d07050bde13482f6975705340d649e384c6278a5d4c3d70ad91a7e1d483ad0d3d2e9e09889d8974b17d42cf8b3a9747131c5604ba1852e0e2206bc019002a035a5cfc4c309ee13ca5cec36d00392e6e0e08250973313344ff4a938c1618442e085dd15252c162608b04972f065400d82fc972b13541c849eb951e27ac1c94b719402187c30589f116e227fa5bec3d51621222e0e6888a96a713441c84673815602a43394af186de12e2548c3d715222cf2576c27d15872ab43054abf96ea0902553caed11792a762618abe894b12941204a91958610da53dc45f108129d614d8a4982ae0fea513c6f30156211a507c4bb097e1d1a4f9c4bf015626f24f1c14d07f526f609381fe911b0e741cf87f287e709f41f9488b829a06ca368c9f303fd19961a18a0e8cb312f432c465f93e227e41c0865d893a07ea32cc3d71545195e26687348ca70e741cf873a8c9f023c513464d875a1b4231ac08f16a518ce04b8b7c80e700a4039463180462bc2317c08b149117c600f85f08adf08ac55341b9810e06e222dc06500d2223403389e31115113e0f182448617112454e41a589ee) (ReplayFast.packedGroup 6 0xd8c09d42b1888e312a13bc45318ad05762648764805301045064007846e0692002c11d169615ac2d983ff066e001c477800505760ac2003c11d1696288428b889700521f8445e800d02f62572002c11d169615ac2d983ff0a9a25dc296857b037a04c40ae800712fe0c4c002895d02fe024423888db04ed001e08e8b4b0ad616cc1ff80070ac6013c12e8a1d0bde22f2003c11d169615ac2d983ff00c601a4003866311de25fc2fd8415082e0aec64789830a9a25dc35ec03f04c60c4c15145ef9386240c488802d012a003a002c3ff169a288428b85ef000a1f8435e45ef87fe2d342b585b30bde1af60bd88bc887710ec53c45698ad21af416382c3057e232a2b4c56911920b3416488ce9193267c16788c88ad315a44d045838b0625e2511c26114452cee25d85071402175c30589ff0926125c1f78b3b140d2a5e13f839f152d32fe0638aa0958712ec30f8aff0b3e124c59c44619586138a0e1c1c308c211d262ec45314fd144628385110bae12641f74bab968627d20b3c295071904be0b3812e96bb116453f4b59897e31725a1c459168526962628b5c87a30d8c1e8838891a3131c552456991a22692291c457039a2eaa07fc0ab01fd077609b8b588147220c443845f1109003608e804d033e00a40318563001a148c2ad800f0ad204e40ee80a3140d32f6235843c87a3274c1e8418d831a04ba618c205095a139a54cc4bf153130461b18aa10712010c6184c0f88962d0a602c1e90429150e224854297872f0c60783c90e4d2f0e1ce871e8b4f00ac14085a700e12aee2608c04900f12cc5e147e5898230423edc27d1575197e260865e89071f6c3f2827b100d11ee241847b09e532ee02180d7054932e6009801701a51efe12387be996f0b5c1ab4cb582c60862659c18317c52e7604e8b9c962710cc589823c996300ec03e4caf89f629d25a2c443168a06c25b4c44b16d132b600d818e989b08bc3bd4beb889a062c0d84acb88a22a922ccc2470b3129d62748aca88c7118c53a4a59988e082214cc2990719087e0f0821f0429290624a8a9891f3052452d48a788b206ca356cc4d0d5922962788254869f0d3c19240e581ca229447c80eb114d229607480e71149234635e82cb11a128f6229845906b115ce2b981f8945b117c2394a2585220e3a50dc45707f5239e27e8b0291cb14d405748e3813228f2470c44d0316110a46fc2f1091d2376225845913e9142e04a820f0a15233601282cb119911e623e847891b7065c0e548d985ba228e18783588fc30b14466455f8abe147a2a6c329057a28922a1c3df07f5119e2038a59171a119c215826d08920fea0dfc2610fc1057e19681bf145903d615e8a4e800303d447288d911ce153446f820f1146150c50d854d11be083c000815f011a23740b988e0890b12141ae48a391b2290446d40f581ea228a175c32704b60baa46ac4710395233604780548a9b05bc47140f582fa238a070c0e10a9a03d23f0c2d317191af635e88cd058a268a35ec2bd05822352354c6bd0fc22fac1d783a90d512ab61d48aac995701040694ca9874e0eb441447cf88a6073c64a47b58f9e1ed41238790987f1e343e682470f651a663468c3f0d311ae62e886b88e4f1cc4393839f0e3d1c963cb80ab17e517562ea87248d6719cc359452f812a14ba653c03b01b128ae02180d8869b023c167834d095e014a0d5c1ab06911b5613182a48ce719cc51586d4994b1df43d582470f89328e009801b05492c761ed8b1c99430d8c5e7460986820f322b2c1c50ac9138627086091365222e22b888a993f0a4c52e4a19897a286264ec1490ef52a762298a9c99370dc41df4a49942a0a441b38322853b115c14e8a489933062c64bc07d036132560a481ac83f7077405181fa8c37186c0dc4c93881e10aa06ec09501b932462d485ca991f0c441ac4c8d87920d6a645c5a90b41322618b8a668c07022c63883030c05317e0b4817e911b023c62f4599899a1662415c839111a2182356c82b075a1ab2626c39f074e1ae2369c6e701521b4a251c2251899128625084a3072931be0178c6e990f08ac0e84bb3848e26cc125818117650fc60e083f093af12f44eb4c85826e28d2556cc850746321a54bcaad152d00260468008990f0e2435447638ec60072642c3a306c61aa21ecc2f10785076e0ed81fa84ef00cc03f413b9542010c1c4400d833e003400285630a46156c039813b07b209dc5884c83813a0f0252dc21d14b51e762318a6480070cdc001479b83061e6c174879c9903021c02a45659366091c2b24c7f8046014a63ec09901ed31ee096818e90eb007c029485f80ce01944744615803600640f986148b4f169c295483390be20cc1cf887498f313c40d64c77969205fa5e1c2f1077d2ad6063820a946b28d42498ab4946b2f0c4ff415b808a28d40ad4c75988e007405a82068c1b12f43064c7389d62a7233bc4b7095a0e522eac5d50cf20e7c33b47258e3a1c941d0867a8bab0eb41d38716878f0f1c07b854b0ba9318e4db83888437086c52d43f187ae175c2f38c6307e126b60228c4e86730c441ad433186620cac19c89ac936b02444da4b4f866a2d3a638c32f04ba0ab2637c259057e0df41404c6d9276083c4b74a7587c629d22fdc337023a17ea635c2e7087931a60558b2098cf02ac5034c6589962a7a631cc0b0262))) (q (q (ReplayFast.packedGroup 6 0x32fc585873506532e043f0415589a605545aa820501860ca224cc3ef09320e0a269c15508b2082426984b517d9134e0aa820914b212d4269443787ae26fc21b8b068ecf05445d54329851a311a0a1c38f1472050c194468b8532081a1cdcb2715222c2c34583af074e1d9c3bc8a5d0736327c13a878f0ba21e22548cb0b0d1a2c9c1d38b0b0efa2c9c58583af1522327c3b54a919616297413a8a49976a1e3233fc67f073e1a02520c18717bd200e401834110511a0e5b38c4f0d0528de20a814d08ae108c3ca47e3907a201444b87e2937311944c348f9895a31b41598c4691a313541b18c4a8fe3073c22987948fa3060464a47b9825205fa21bc13104ea10da3d0c4c91549051e0a881468f2b06b40d9812918ed1c5e5668a488e170ebc5564299896e0a62285c1e3172512e62568c6c86ff0e7c1bf41478fe2051a037c4bb09710136026850a803f007c037470989a23042248c491148106f62268c98800706f4001449f8982127a383c7070e1510de0d8843714c11c1e383870907521c5a3c9c04314a51afe22988d089af135c35f822f01b612b425b8b2f01861cac00b458b89aa12d42c58c468ebb06540d84701896e080461046bf89ae23e420d8799164e2a7c1d784cd0d19135e20a841709ad184e585874e8bd328e41c444e184fa09ec3d0413b89920d8c550813b017a308a26bc4d709c21e5454f44e189ae13822c5c2b7081d135e0f084d7043a26e2270c41b0f321afc2f487d1023232fc5e784e10f72162c13e87930eba1c045e286128fa30e8c3dcccbf179e1eac422871f0efa060c2b281190f8917a620d879917b617a2397cc33164d184e0c1877f146e2a422c5c4cd09ba182c309858b0b3a1cbc3dc87d08b17162c2f18b3d02b117a62f48c33874630ca5edc4d506c62a8409d8389017a0e5c25384c918a2308a35fc41b0f321afc65f873b0bd32bfc24a84cd17b61df42f4878c8d7f106c3cc8b2707520ebc35f4c9d829e010c1054c2198420a625accb47183e082a14cc1e5168e0a6462347b9838a1ee412546d795fe1254266868d0efa2d6436b4c9b97b62a7a00bc22f188e005a62cc22b096e0da45f4c367185528e614a8289168e26dc1c54159908a1eac3e28b770e3d005e63a80171855051e0668a39071a05640a34bc787ca31625c9c22f1726314a116c14f045929e61cf88649213242407488b48f870a2452e4787899a132c3c347818f022bfa3bac7750f491e0624a84cd09962fa43c0876e8eeb1dd441a871916ee1f0a3c0cbc70f0d1d3642083a70d891d163a687448eef1e041cf877689c313843c646ab99521aaa1cdc4d5056a0e6a064c0c9029e04fc53c4c938f0a0e7c3be40c9840a082c0648c4694f32d2c6238206848b078c4ed8a7904892fde0f28bf6828f051c4db4c4d82a23132640c28f03ca2d1a5fdc4c717f5312e625872b856e0e5a270c7cd10f61cac3d9818309c1205613c8814979f08bc26484ed03c6276c629813f029e02d45c78bce82a730f4069414182a6050400e46ab8d6e0e7c3554c41851231021cdc363073531b625b839a968f033c5a34c4b82760a8c52e4b47817a007236ac0bb168d01161a988a70d062d9c02286d4979f2e745e7436d86da308a4aec95d13052e5615b8b9498930f8c2f74bd197a22a82607c22b165d1efe3ff879996161daa3afcc0f0ebe303c3df8798981f1e7c123876a97ff04b40c94b11897a2c42080c10107792cee1b18b3a97f70d8c61147f3875a2c9a3f6c7f30d3e1fb25cdcb9b114d2fde65c820894eb078c11780da8fcf1fec3ee87e717ee1fba157c4c914e9029605282ae966701e40834a97849606040e08b3286ff09fc54b8493092a0dfc1f74bf78682268a5acc3a716b12f5626489ba979b0df450341b188b201e40d843f18a260fc423a4bab845e276a58fc59d163d1f9e3f38c270fe52e4e05a8c2a971311342794b7185160e225a5c0c918912ca60c58bd511c12c3e21182a6955327a42154a8d84b20a0251cc0cd14722a32473c45111cd0ca64d08208855b0ca41564a39896e0e3251bc2e70785229e03c88a6944329142b54a1d87aa2c3a50dcc6d12212836066838d096e081a4e9c04317f526d625e8b7c81ab031c06a89a1896e0e2a4cfc16b19251d8e63d84428a1b298c51c850c81e703cc54144b9897a12fc41c437397fe1d8a141c37d005e0a0a1b8c4eb09720dcc1b8801c92bb261c238895c869f11641a7497f972628ac1fd492184f60c22481c44d07d6062421f46db831628da358c6b10db51c261d1839f0e1123be09b853e8743212c1d0886e91b727843124005930e24844c1897b000a24ea467cbc30e2d232e13f8baf165123261908b890639225e1ea8b3890eb0d0c516438187420e0242fc22504291f8625d8b70816f0d8c5508aa9016e09841c446b385a629721eec3dd143519ce33986b30dd202943a4479d93da1dcc1cb47478dae02ac3be46dd808a0fe431146d3827a052c00e46b18f3a1b72342c36313a60e2207fc55701fd19c633886d3014e02943a346718d6219c405586848f3b091c36b4765979a176419e839d079903160ec8bf6816f02dc062801c8bf7303c5d545ef898e3282176c2ed193516ce19689b481eb0ca407a457b845e32722b5c08710e9158e00f8c808abb039c2ae454d820a32c2296c4470f390cde031885e8277) (ReplayFast.packedGroup 6 0x13dc618428b85160a664d082068517102c02084c9017a033c14c83890516232c1518261034a234434287bf085632bc1cd87690b0a15b64cc88c5058a265214cc4b717d10a2e145829889af06740f344a9896e12b46178c4688630e6c34c867b0d221b0436384bd15e5102e020811a85db2dac46242c18ebe25ba12ac4bd0ad9034e00c83e901a6081c62984ad056209a4636422d8f321f9a115c6c10d3e1ada10fc7ff0fea1fdc5dc876a8407231416089948083095408c8255045601041018a7504890356176801c8083095410f8255190e010421480d50846080c21881310292106c2c18be715fe08b403786190a0e173c2eb840b10661c9c43d8cb30f65102e5d4884515a629e2101c20304aa0104285836d85660e4a116c849073e21b2101cc87040608ac20542038862080c12a822d002e0064274822b09920db42548173114912a60a48255045a005c21fc3e9003610fa233c2b3072d10fe0c7843e84ab044c11582550817081c218814f081511160bb82e488830bbc247425584aa08ac218820304290956643825487030fa422242558a0a2a3c12a432388be21da12ac431029204fc12a8b4b00820acc066844109ae0544115842909520c8c1c089b902621a94050846686470954066843102a21104191446785de221c2b788250c1217642f185c108cd15be417881310c21e24433446788ce15bc56986c08adf119c569884f10c22c6c41c44418836010212ac50504a90e061d086ca864704c453986ab13821ab212ac431029e04fc26b822b0ade034c020814902a226fc641825501a613e427880190262285c575846b07020c8c169839286470c8c192843f05ae12a21c0c01900de0d6c17a84410702187c2cf85ef110a2c1c43f45ef8d562b4c356438192ba0e022c1c885175221fa2b7c22b008202f43e18b5889af05cc218446790a62c6441f43818dae1bcc42388590f761b241c0886a886308ac33b8204881723e4020c22b008205dc4a680418216010210dc815106d085e4148279101d079e13d827d0e1d061613d827d1001043e25684b7072e0adc21540418226129c1158afd0082078410d822b042d010602088e7021d01060c28583086208ac15b80410416081c0f38c1e808310c40c2822b0992102c0208203027e10145a6440b881605fa0c2c431021e08ac1ae84670416081c0c281e716e60c7c1348c1e88cf043c23384310ade2b240e68a1709ae05440a7861706ba0c7a26bc4d7057115be1ae822b039a285c61c8505021e10c426a822b099212dc25a8b7318f60c7c2038a8f15b110c6643843109722aa226bc22b08aa10aa218c417021e08ac2b7813f029e17bc10384b5188e0524098841509aa05cc4cf845d08620d7445288c88863105417382ef09ae21fc21888848bdf13545ce83968adf13541158c6d0409119e087822b1559043e11588b1021d0bde487896d041e24e2087c22b15fa15bc17b85ef08ce05cc115820b021e294c00a82b88bdf0bdc2b78c87045605cc215820513922dd2233c2f7190e08ac552842a85ef15bc643822b0d4e0adc2f7850509aa07341aa84c902e61054202816d08ce082c102829f0f7e162c25b80c318f61aa439584d705ee208c4d789a312ae26ac21788208e572a3c56e45ef8f4a17bc0f381e516b11a9e643872b06aa08ac20a829f0d4d1cae11587a50bde1354636456f990e15bc2c1c58302a210aa2c1c22b040a05fc0f281688adf1cac6438355045626b410582070ade053c14f87bf188e0adc2c149ad86aa13244d68041040604fc5ce89e6935b08ac0bf841508160a7c2b487be8e57321c115872b0ade10ac105814f027e303c0b5820703ce12d42568c5304160d8c264858b071e26b4452876308d11cae643822b13d20794101817f02d2321c4f480cf188e12b41b1872a93d302f406789e917f610aa5c7c4d5171e103a5b9cc9d18a122c610d81e1042d22ae45588b0842f136410b4b6b93320b2c4c749e789aa279c1cb4b6184c2279235dcb610d760b04165899296c3263445f82c513112d36578836d00392ba62748c488ceb19d438e83a50cf5251e574894c8d17033434547ef94d60a7a3f3c3550fcd1f763fd87dd06821fba461c00d16991aee46082bd11851a9657588a508850cfe2c28b60867b0cf435d833f0d491a9e2c187be867b0cf41a186a6915f0bbc00b40e9927603a448348ab915622bc166894691570b3c16488aa904726c4411884713c621aa5b0c97b16e622f22afc55f0c6110fe235843e968f28fc21f494d9386082a4a4c043054922c64588949059625324a5c91b11da067449548ad929622bc16188ac92970b1c167894a9043210c13c8820959b006400a80d29567294c105445588aa0a34559443188622c1a51ccb910ff9160e2c18a3916d622ea345c28b0d152ab662c838907160a2c05e8299853230aa2c2c58511760b0c45c4585858e1612552cc590ade232c1c44a91896a09ca3d2c4b507ca0f9c5a382068e331e940c1871894b3060c38e4a49867a208a51ccb61057a22da4dfc2b509aa31b41cb8205040e0dbc65549b9814626e2465c3f9190208123c9c79304151e3e13e8511897e14423c4c3d511951de630f8a9f0b3e2a521cdcc9b07361cd620a84d397ce2a7a13bc07d04ed0e6e1cd8a9f09ae2f9a1cdcb0b0736292459387350efa0df43f0439b8736)) (q (ReplayFast.packedGroup 6 0x170427340d588ce22bc1f1840b027e123a05ac05d0082119c26480d5084205441058205016a12dc25884ad096a0794218839b03261da420a860881ab030c0d280d510fe2c2c3c640d580ba030c08780d502b2085c1518429069f04c415ac4bd0c3e2ea44ec859f17921f8a10bc39b097a187c2cf8885109606bc412415981aa0174087815908520ad409884bd0c3e167c4ec825515a6124c24d881d15fe0ddc10b42b582b210a402e80d5097a119c087820b040a02840ea834f0c3e167c4fc8383056a12641bbc37704fe10fc595881d16161dba21fc81f103a133c3b842b588520ad21c1c78110962c6442e41598186069421580d580ba043c02080d50832106c25e839b0c3e27e42cf87690f7e19ec5d384bd0416081405081d50932139a06ac41b00ba043c20c87bf01aa05621a7c4b70bdd035609880d5056a0e8c61389d882b3010420c87bf00ba043c25e84670416081405084b70bde187c4fc8159056a0e8c613838306c2217215ac77d1616212a14cc7690746085e585877c82b30a7c3df834f0ed219ec4c740d5856a19ec4ec40c3842e109410b8429084205643fa8299042e108421f815910fa010461f805d08ce10a4061841908ca035462a818510c613bc2c88775073a267426bc32310f5035661f84c90416081405080b5096e12c425681e501aa2ffc0c288630c3e13bc4fc85910eea21441ce8b1882b310fc10b80410852106423284bd0a0e144c0ac875f1472183409884d68c1b228426482050e1a24a425b84ad17fe1ff40cc895482b30a640208217087e12f430f859f083205640988ad315ca21020acc4bd09de164430f89f90b3e082c05081590b8309f424c4467829e2bba0c2c4bf112a1c6441a415982b21df2061c217084210fc14c8041053e030c098842508320d54232858308ce21f40c2886309de16443ba881913c60d0451c899a88cf119c26bcba90ff1119e25e861f0b3e095456983d710ca1f8c3b2881a830b12fc401889c8187085c2108299053e10fc020805d0992082c10280c3096e12c40ea84ad01062ffc21283550832160c2dd818510fa218c1a18925133223cc4a8819d178506161aa84bd09ae0614233861f0a0e233c2cf85130fc6212457988750f4d16ee2328a390e1a24a44aa819d11ed119e26b839d030b12f430285bb0c3e167c436818508ce23c45b1898d176a0c0c40d44d7924e23d44a984d7131d160e3af8c3f0f6a275c1f7440b89d2082c10280c3096e12b425a840a887f085c21f805c88cf24840c28b63102110fe20c8425162a13c421f8467027e053c63a44678416081405a80c31889085e14c804108ce04c40a8806f042e0e6c3b484830c3e167c5838884842f085c02e869108cd120e3d8878b10f2077c2e0421788ce0a6410b81510262120c20d806f10fe187c2cf89d915a62072241c21707e7106c269421788ce054409882990f7e120c10b806f110a187c43f859f07e6212a10bc21708ce053c09f805d0b0622bc34282b08b07120c02087690532085c233814f027e017434285828907085c20b82990905160e0a8829f082e13a43df813f09920ac4564848702ee1aea10bc46702a204c410b85830082085c3b4846702a21efc14c805d0d220a7c10dc355104626644c6867b1055085e020846702a21efc098829900ba0e6c306869106aa0a7c309898f13320ad410d8343042d1a460a7813f115e123c342c3e918e9123e0c7848e8c1b30fc3c1860c8c13028c232847796822552233c47700ba081425684b70416030c233801688ef08140f284b5095a075425884b700ba082c0508041053211dc20e806f0f7e18243b4868509ce22142e087830fb509e613c827d102d1a1606182b1081617bc4f683968cf709ec13e88088c13105c241cbe70c262bfa23bc20503ca12d425681d5096212dc02e820b018602d4050829900821324304876908ee10c444381930ffe120c22a8c7488ef01043b4806f0f7e11dc310c4e70c3e167c4428b3d10fd120e1aa8083136224944cc88f312a20674383447780821efc037876908160a7c1aa808310fe208c5008925133223cc4c685fd0e0e067c23b84828c1313241cd840b08621efc309834e8bdf0efc17980168b831ec4579872889cf170438e449193621f72218c5430892313c3b1440b899222bc2258762869f12ec500860b056a1374248883a856b2b0c3c7880a85330174087c0c70531034e5eb87b480bb1414069840b0852043c21880db02922cbc213879315662b3401d805d0d960d3c15a405d81a6043c214843102922acc02e804109ce17a63b485d889cf034c205810f085210c40a48793165e2acc01d834f159a036c21382b58736113425a84ad18da0ad465e8a8f05e910c60698427021e034c21889bf09a61b2a218c10f08620544098804101a626fc27381770bb324244b744e7987e1da44e087b48863034c0878ab300ba2fdc02089bf03a6317a145c9b70bd1043e069810f027e0d8c2f4410f840a079425b85e901a7251c06940e5947225c2069c50501a619dc06d40d38816176410384ad01a613dc27340d3808217641058151040e053c62381d5027e0a2c08780e501a610c2087c151021d17661458acd094e132433b85d3072630ac57882b88b83210c57987a88b0b13a431043ef87aa0fbc44b827d09c21db412387c08adf1da405189708547) (ReplayFast.packedGroup 6 0x2fc159801700ba02fc03d8261141a0adc02080db028e10840ce8b2f0af602840f380e50af6251c2108355141a1fd4176883b074a1b0a072c041002e02fc1308a0d00ba01ec15b80db028e10840ce857b165e02840f38149128e065c00d8c3109e21e5462b816d034e03941aa8261025222ac25e85070bae065413e8bc1129e2d8c09041e7994a1d7c34c83a5040d067600b805d017e01ec13082b701b609ac00d81930082005c02e8147084228342c1811106aa0674098817709de0ad42c887f510c61dd41ce82ec833b28340888355040a1dec0ea81e7033a21f443184ef068616444cc839d0ee9079e1df821e833b06744c8898d131e262c4a7833d075610bc1d2882c833b09f4270827b03ce2bcc40240db84da0c2c21e842b09e22af205fc041033a0e6c02e80bf0852106c2b740bf833a017400b80bf028e10843f7819d002e017405f814708420d5406d8a0d045a081409881770ad2085a116c4b71521087e1aa8a39043e266c4c889550fd21fd45e483010f361c120a3c04107361da421580a3028e3134354899c817f10641f280bf082a0a7c116816b1885087e3af824481b7087c06d424594721fa43fa8a19132209fc3ec421786ee1fd206dc26304e2005c02e819d048a108c0208a0d01b60e6c3b4806f042e120a122c04107361da41aa80bf0146265c4cd8991057a1f720cec05d07d2067421e844d195a0e02116c01500322e3a0cec19d043f09bc5a94207987e32943af87b504fa2ebc1f7419d80ba06741ad8263017210ac00a844511f208120cec26307d2106c05fc3550f7e135420781710ad1017600b80c9002e017403d801b04da02fc0ce82b708d9067629682b102ff05242bd84270fe102fe02e82b708d502e60a8854280f709a4064405d80ba129c03d8451017101ee03d805d002e02fc0bf841908c905fe210817f193a1a2c0ce84290549067600d801904ce0a1c24781490d061214453417f94c203241f48cad088102fe020807b00ba1324280858508ca02fc00b80c9029f09945ca40bf802e2f1c064407b80ba01ec212801700ba01ec26480bf15a212c423c40bf802e010402e80c905de0e6c1318a0d0ed201ec21384510d52227c05cc47d160501ee00b80c905de11a202ec05d084a0174214807a816b1ebc3e482470f0901ee02e8421002e01ec505829e80f7017420c80b5094e005c264807b040a081c0a780b9017e05fc06440bf947e119203dc4b7096a01ea02ec01700ba1dec05f817701e101ee13980c880bb036c00b805d00f506161f482b080bb29ac213841d053e01743df407b80f6010400b8a6b094e1aa41aa82c1128e010426485690ada0a7c4f78c9d07ee0a845f782650ed205441cd8205095a10c206dc4b901b5044625e8184816b132421c8017019212e4088820504c602d426a846b08fe11143df81770ad1044600a801b0dca0dc427482f8816b098c0bf84e909d60be203dc41b08d5017602e847f06a901764a38568802f005c02e850b016a29d403d8b8b048901ee02e801714ea044405a850b07260984264846703c613b452f840d00f62dec18f4195909229ec422415582aa0b0c16788d282ab235c16389a6822302d400b805d14ea119c4578244816b02d4088805c816b02d421280b5084e005c02e8bcf0ece27f414f89db02ee087c1ab8783154d02d602e8017016a10a44ed87670a16078c27684c902ee05542688a5e82ab0d544fe829f13b604c40f184ed099215a40aa83d302ff1344614415584aa1fd205ac05d002e142c3b380b506da10aa08fcb0b192502d602e8bcf002d020e14f822c802f0174233808301b612d405a841d082a115c5aa801704c632f4233814902aa115c64b80db03ca065205ac05d0106052423380b5084a10a4151811f02fe067406d421b832a28ea0cec459095a12dc1c88c5115922f920bfc419016904fe20c846a823f01740418149016a036c0f28467023e30c42788195192d04a646389910596266a08fc05d08ce020c22680db095a12d405a801708321094235843d05e61e7205ac05d0222020c02e80db03ca02d408f87cf032a05240e7846701b6079459788af0a5a05a4077817e823f020c05a80db096201042808bd4821f30fc3b48ca5053209f41c285c50b8e175c3088a9509b902d602e808302922ad406d81e5032e010423380e303ea02d41cd82770ed2043c15d805f027e028c2328929118e008c02b85190ab604e4318811f128a04a44aa413f80ba01040418149156a02d41cd80db03ca119c13b87690836043e14f821b0f7d035633d8279107102d60418149089a02d40e787cf0366105c061ca630f7102d6041844d01b612c402085011605020e05a8425083a02d406184c90106129c565408380820174233810f016a04fc21387bf053e020c0378383073603543b4867b11e20d3c33d889b0992081449184b703aa12b45ff84e7129e06745e0872c8707030c05a8159899232ba09fc417016903561cd8769090502d602e8467016a03540a88455002d035602e80c3016a04fc08780d5034a05621bbcba913b209543fc827d07aa20f20acc041073601bc0518731110e17fc3e9413f88ce22bc2058017027e0fa424740d58832010402e80b501aa0e6c087806f0ed2106c241810f00de187c4fc859f07361da43df815902622ea4442415980de082c10280a103aa)))) (q (q (q (ReplayFast.packedGroup 6 0x11e25387a0803f000c006815907350036020801704621414006839b0ed2000c00f805503021f3c5a0401f8082005c118800d07361f4a006c01704620104282822f001a1da434c87f30169003600f8003001a1f3c0c080410a0a1f243d780470f09007e00b82310a0a007c001800d0f9e060402087d300ab1ef43cb80478b1226ca00fc0170462010411780470752007c3df4047808e2b7c326868c808f2b8c3b0400d8006109c0208505002e08bc11880470ed2000c223800d01ca1efc27484c9110601543548a7f08fa05bc0be848702aa22b41ff8993059e230202ac0410a0a005c11887bf008e00343b4800301ca13a402a40478082141400b82310f7e0034117804700ba1c2c1d483af04ea1ae202ec0030a0a0034072804109d2034c02ac003002e13240be84870ad9011e0238c3f0f1a2b7c3e640478fda0ebc115401f884e000a006c4170007005c11880030736221c02080170462000c1cd80470ed2003400f80a30f7a221404087971106077c1ed8457162605e43e84047801a108c0238017045e08c4001839b0d9622143cb800d02a22aac050801f0ffe028c44183db099e113c0c084330bea17e42f985470bbe16742fe840308020934516820f058603b2023c04100060e6c00b82310fa5007e20a800c8007005c1188055008214140068423082a02e44e7801702fa05bc0bc8231008e1da43de87d30f2e077c0018731003e06042c4823c80070714127824b125e22cc4b0859b011e0b1428980031405015644380478e6a003600b823100de0e6c4438041002e08c4037839b01061da402380a308ca003415d81f500ba065c0a489290fa605e40b7817d12ca251446381c70046157c02a405d87360172041c06f0736005c11888870082005c118800d008e01bc041844f0302065c1cd80a3057607d4442888310fe1e5c1ed8c0b174a133c2fa85f30b3e177c2fe8ad30802100c516803104b2047409c85590b520ab2041c39b110e01ec25e839b110a220c39887d316022fe2037c047001a010400b8231010601bc05e80bf00bb221c3b4887f00ba1cc205fc143017e11ac481406f8106010400b823100de033c0a4844d017a1ef43e98797140213bc2cb85911765033e00b823100de020c02080bd0ed22b9a05ec04709a5020e63081e3008e003400b8231008205d40b78aab010617840678a3f031a02fa041c06f09a630dc398408187361cc43de88870fa61e5c5a0856480f70e6c43f405d98321f4a023c41b001b005c118800d085500ee550829e803f113464a400d802e05f4006810d003d003600b816f02ea05e40208231045e00ec5508aab0f7e0174006829f00f6101c023839b01aa24144c788bf01d61b2a023caab0f7e017414f807b0412011c2268a6500ef2a3c4f64047853e162c0408046801b2aac10481d503ca003410d87bf00ba0e6c0378620801b12d425684b70f7e01741fe84c9089600340d98077188e12a45c5840700f5003622584a70ec61efc02e806f001a30cc05e400d9286258c49381b5023a058400688f506221af4176403b802e05bc0ba8179003e08bc1188041040200ec253813a807708041fe84c900de2fdc06d810f0f7e0174253807b080a101c20481530076044404180d5124626444a0895f118623c2041c7bf00de020c43f88851782212a041c7bf00ba129c06d807b080a112c4ea8082817b19d405e86c913961a5a088c72f0f7d043e1008240817b0e944254083864a00ec5a6401f802e08c4215801702fa005c1188041045e05e40ba816f010602f428286a9094e140426487bf023603e4581858507361da44a18963124e231400f88f506320c6c17640bd8e0208241b184c9040202f406784a71845020e00b8231045e0d5446886a9053e020c593882301aa268a072cac90572006c0c240db959a2522064c03900c102fe067828a814f0e6c398839b110a1ef43e98b770f2d01ee053807b0405029e4c488bf058e263a03dc2cd057e230202ec6b1194a043c0538698802f005c0868505002e032403d805d002e109420b841d01b603941cd8129017e09d4345806f10fe2df444140bf80f604a422880170036036c02e842701ca064c1cd80bf083a10943df84170992283443f8121109609f444d8487063a09a44c486bb02220ffc0b88940824326444aa827d024104a600b807b01b6017421380e5083a10943df841702520a7c0668bf082530e6c506806f10fe19ec5be8111976a2202072c0150032006c223818f168d036e20b817e817f010420e8427084a1efc20b87690f6a30fc1cd844707d210f41318a0d053232945768a1280f7017403d8b8b002e036c05f8287028e09941308b5281b7036c03d8017003601745c580e5017e0e6c08884291716028c65684768243210c52c87a88223005c50680db00f6006c02e8b8b01ca32b405f814708420444090887d10c6141c3fa85130686135c239412181b6259c06d805d00f62e2c00b801b01ca02fc5068cad024204a409883768253005c072820b020a16ea090cb8b141a09f40ca897081b701ec02e8b8b017e01041cd87690842048413a80da8243010400b805d00f62e2c1cd876908521d7c2108c3f017e2834652827d01b503960a4875c81b730fc25e8b7d0f6902fe15b804100ba01ec5c5839b08321da420d87bf029e106c00a801906ba1aec0b88b8e80f7) (ReplayFast.packedGroup 6 0x241a00ac023126a24ec4e188a9002a031c2a080e881fb057c1a340e98022244c3128906802b008c49a804f002227ec1318937002a03a2063c51d00220b1c31a856b12720c5c47640c1800628aa011c023009e010c30b83f71122224c5b08c3c8047013c021861704c20a844e18141037e246c49d82ff1152008c20e841506ba2b2449e893906620f2c100404f814200441ba804f127224ec0918907033e06ac454808f03721a7406380c10e721b7c1d985cb0b9a14ec28e86250ad631fc36880fc8373013c49c815f1275058e29d81628357048c4e1419f859e066e4e188a8832315040b1c6251225048e15d893b009e24e41ba801106c61acc49a8123151629745c281628247013c359893514a20aec49d893906ea004465888ed024624cc1708163915218d42e683b302bf0f2c49e412381ea00ac183816281d72234180825b16ae1462027ca5d05ba013a074c54d11d902ce64883b4809f02cc4488893009d02ce059893514ba0a445b689d081cf246c00888a9091a24b40cf8082816724ec0088a5d062e0a4418788ed126e270c4548015858e09741978b5f0ad5004607480111272038c00a88fb05c6316a00ac0151275013e2438354802b039c4834011809e0054071821101d22d24531842914a2108c00181e5002223ea027c015020a23ec07580e3002a2d2415d810511f6244c04b806501f2048c49a893b009e2e140bb893312360964017837d01ea16ac2d18533001e0a0c09a80b28247005407180e905b62d22074c0e91151005600a893301c603a45c288a881d703ac4544073811606ac0384061915200de167893a802b23b404580e3060e00dc15d82bd059624d4454817700c205ec48d8015125a067c0398b8d0a5224fc2be81b711a900de4768037024607044548049060e022c031888f04362334290851b0b7e0d2428385131262057c23a4123806e22a449688ed04120c1c29285b50b7a06e403985b3032e066c48d893f1256048c21d8191126e10b4175403791da087c00a803712360c1c10e817b125a01cc292852b0b5a16fc2d9893f171a03d449a421f91da038c030821d85b624ec5c3893484370cac49e420b8416168210bc3070b4d0856001801081d703ac49d40d980060362109c327126d082e2d480f48413146c2b14207900e2da2102c18100ab0f6c02a4203944e1d5a100c2cf0c9d064e086841d032613142108501094e26ea0fec2e70bc907be2608a0483db2ccc05085950afe16042848597152e292a0f5c4bf09dd079e2608b090936281a0f2c66f017e19c20e6c769017e30fa0a6c09707760f1a067c17f0df1030e0f482210429029e20a8523111607340a680cf0185020622b83df061a062c2a180a711be02020f1c36309a2297414782b9072d0786113821283bf297461a41c793fe132c3fb415782ae051400e41b5836a2de20dec45f07e106ce26089bc834f0c9c18085f6833b1fd407287de832707340a688a6830f24d419a893c81a7061c069409f851a0a6c04f801c831b12cc14e89b6813f07b404f414184c205020c2c28d053630020bfc71d01561b320b3c1370fc9052e0b3814a8197032c4e9838c82cf032c0b3417383d229f20b7c82504fe212a0b6c0e5182905ae248886b14921fea0b0c137097a05820b2c1eb196904460f4811082c7322c546409f86de027a06dc4e9171101d603a80da82ab0594108414b9882318a09ec4af00b102fe05c810d017d047e08b80b8817f000c0b180b902b202fc03c839b164e047c09e8799075e0ea434a816b0d121664347413d82420a4450a8a25027a032c0d88189136d04f609e814b0daa1b4a05fcc1d02aa058c05c8a5115421e6452e80a1075e0ea413a80bf07ea19e20aac16302a905ae36d817317d5058e05c8a09023e2c9a0b0c61f03fa09520acc10b0171055660e84db0baa321433f83a7075a1d020a9c4db09be1334593801708361d3a0a8c2750291053e1788b28825f07bc09741478006053c1948047028e1d4a0a7c047028e1bbc41d8bbb0ea5051e0018147029e2cec39f414f8006051c0a4814f0e7e1f84055880a829f1b3c37187e106fa2c9a0a3c003028e02e40a487e104ea02841c780a1029203942518672828f12ec50081490c1609ec39b841b0e7902e60a4827514ba02e40a3414989761de205cca9f099a02e20a3c0030cae137a0a1c3a9158504ee1ea813704a904e620d8744825f0fac0c640d387ce034a094c3e9088104861b38b70809b000c514402d805a013208ec18b0485039613f827b0fd1011e20a84230e6a2bdc023873b164d011e39a8af7164e011c08b80e4821f2cb4184845d18d50396072810e8223058c0c6410f80062a7c26586f10eaa2eec42040ed83d2217a072caf70e69036e065810681ab30f44bf40d383d604ba067c1cd022a28da05fca090cfa1a0205ecb0b0df902e63a387e0814f062c5a240838c362952040c1bd007e2faa037c4fb158101b60c48b4480bb1e8c17487ac802f005c593405588be2c22020c4bd0c39003638e880900da1b9a001c003001a01040f08218808305ac020404798ca1d32020ca5b0005007e3c38a9e802f2a7c26584cd0eed003610e8003800610740068003002e114c0234017803e000c00684fb0082141400b82310f7a21fc3988047055e11445a080a7110a20942c785e714da2c5c17383c310b9)) (q (ReplayFast.packedGroup 6 0x224c4548013004e023449c892d062200ec49a82c7008603e401584891919010e00a88fb002232240a3893306fa02cc5a74035841631ba013c8a9011e004a005c2e70016012449e400b9276005447d80110016009c499837d120e244c01a8632804f005416a80390105002e00a80271266010c0054027926a24ec483801511f624f42ae89e1169d002e00a88fb004e002a026c9d506b901264548087002500ee44882d7062227b41348c8f06ae2d940374013927624dc00a88fb11520084008801312720b3c1e580530a3a173401d8ad5126500ee49d801312720f2c45482cf0656004400a88fb0042014c29085bf068e0bfc3a183b9115224ec49c82cf002a23ec008802100a6145c1cc83cb06560f12009c93b002a23ec45480210022004c01d83570576014c28b85a905ba24ec4998b4f196e24d201dc01511f6008400882ff06220c3c4768933059a0504013c0fb1225004e1e4893b002a23ec45480210022014428e85cd00262b5c499401391b20026454801312360044237848d06a611fc496893f011a06dc004851f0afa15840e588ed032e2be2009c3f9002a0b7401d889111260c544ea400b802a23ec0058095120d002e005805f1272005447d802700d6018c008888f127601c4131804d011622a402481410ad617c417f85170a32065c29980af015a0dd41bc81f5012624d404e891b00b2252c0fb81370266140c0e9825f01820a7c153841b0852004c0c780c3018e1e1c2d840c78d82045437640c1808e1084211816b02321a8204ec3f902b5024e00a88fb004e004449c800b127601c4026808b115215ac28c8533015e0dd428e85cd0282017c16982ff0ffa0a7c1a08047076d022e0058071002a00e41c982d501072b24027caa1009d01de13181c913d901ce1e583b2809b0b0c026893480e324ec00589390116005447d8027002224dc18180710a4a14ac29a85bf015e01cc454807705860e7449a84ab02f606fc4968471127d01de0058011002a23ec0138939127624dc1818073115200e41ba806b0c0624d413082d5148d01ce1678140801724e4499800b059224ea005c9391266004400a88fb127618bc292853501160df4521800b042d017e49c808b002a23ec01380111276017c49982c906fa18bc10b85250016239202fc93b08de24e4045801511f6009c02f893706060c9c038852b0b7e057c1a5405f8726098449d846f1272005447d80270022013449e83cb065601cc1a682ff115227b401c82d503910166454891b00222b6c4964057802a2a8400a8057007e0c4c1318b0e80af2a8455b404d8576098c5648015009a015c49c88a3082200ea02bc33b0576005402f8aa100720a82026c2bb1592098c00a830f00be2a8401c8b6e8087098c01c82df049100d630085308057005447d8097066a00441e383b9139a24cc012cb4f17fa290a011c2ff06060a8401f88ec8033223425781a6802b241c0158933002200544898019004622a40128a4500ad008e00a802b013a0e240264019813a026c00c8059126a224444982bb13bd005601589331276008c00a82cd006a22a200ac9131276008c00a83c9002218942a285410b2614741d98375008600ac4998023002a0044449888d0ad624e447683cf142e32c45ea8ca6806b00d452e80d880b30aac4838187127600ac49982bf002203d45274043808622a2015c02b07250136011804381de0852015c02b012622a2015c02b11da0164130804300460044448889300ee24e44e884d501820e1c06382ff1742020c0cb804d12962774095801c818f0b444e88043144610441ac4077805623b406382ff060601dc49b40c7802224ec167856b0a4216fc04380150792086c1a3402b9276008c0088c891272024c454808f059e04f4015409385aa270a02cc023002a0f240088093120e031c4768cb1191224e402c80df0a8a16fc0cd802b8046322449c8cb1127600541e4808f059e00aa02cc01105760b54454808f00b1031e483891304c2004406382bb05aa288445440c7813a026c448889313bd0186166893a8047008c074404f882a185a015c2ff0626084c1a340238056008c49980f91226013c483405f80c224e2027c011009e24f4312853d0a9631f41dc83bb139a24da027c0990022183c49c88a90022145c01b856a8057008c4998015022e2e12011c0150046022c0438939115200d408b8578804724ec483802b01f2004401185af0a4e048c038893505fe0c1449b89ed0772238c48940238022064200ac011002a0aec01180c71266041402780f900be0bfc18888ed0056050417188a8828315ac0438a5680bf008c1ad80231122224c243404f820a008c02783111961013e00a804f028222a402f82148283031c499801500460b5c49a82bb11da00442b585170b5224ec091cb4f1279041649b8023002a0aec008890705ae24d463880f5832216ba02bc8a90022015a074c10511d9031e01182dd0029016617f8313126e0c9c5264023920e24e400a80231152031c02c4023804624cc00a82d50725016615d801100b1031e008816280b3023c28b80588047244c49c8907002a004431280230a8224d428e888d05b622a2011c8db01e90056050804f002a24ec0018653140e2fcc0ea82190e9d005626d8abd09ea066c49e893b002a0f2c1ae8938802b004449d801512660b341db85cb02c6) (ReplayFast.packedGroup 6 0x194031834106b623aa014c45b005213d42298c5d18e601940348655009e1942014c07900b219a403280690cb619543258a77005216dc540865080b3196c02c866900f201741a0864a80bb130c0328067122a06a456084e5122d016619c83c280af195428489f700ca01a403383bd047e1902028c45b00060142029c4250c7501460d18b9e809f27145344049982e19b201ac58d0ae1009e0d18ba2803b01940338a8280270fb405f81530042009405e8013004a02fc38a8153017e0fb4010401786d20d941b3806b00ea0072009c1430f32106c0138013002d009e20d8027004a02fc37d40278836009c012800318ca1bdc01a837f0e3500d660d86fe804f02fc01287110e46174413a827f004d0096642814904ea297400184db153e2c9c26581390ca500865508a5d00260e4c1308bd280230d8c1c5802906c628240098af7098e033425389c307120094027805101b6004401082530069008602780cd094e0d8c1c4805101762a3c0104035802600a4012842b15ee013c2638013141200a406684a706c6270c1c4802500a2004414b80a680432bdc1b184c709aa2ba401a81f280232a3c0088049008e10ac0e684d50041012602480a10bb21a1c57d868c8023012422687690bd21a8c34386970d2600440f68053139d014602780131412270c0148af7021601241cd85e90d95013e1b183890176032c0308261157d00961b183890026282406589c3094e02ec0148af7098e107402f8c5d0d7e0124012839b0ffe013c030812104c20d5c19f404f8ed225bc45a82cf090e25b2012c04908a628fc01287bf009e2f4c00e805107b2279401a404f84c6098421e8481067d009651f802500c1010e1ae8b668053129c52e8aa115ee0d8c268839704c202ec50580cb0026131c00e8061005204b40d880210826010a01ac12507d600d2012c26311c1007e5ae8013134a1c22009c41b08522bdc009806d02b2013a009c42914ba0a4c57b8013003e009403d4013894e004c35f842900ba2bdc0248a5d14a20dd402c80250172013a012ca5d0512294402b802480b30f2415d839b1372028c23283b10b9616a402c82fb130231c4169897c80b314541e1401f9542000c02e8a5d052a034404d8af7052610a403d8a7d187e007c3a887cb0d821bb405287b0802710a402e801302362974149828914a22bdc012887f0736015e547805680272974001842900ba2bdc0248295051229441b1806f151e01c41c580250176028403582fb00c21da402c875912d60764009407180ba046a037ca5115ee02e41cd8025151e01aa027ca5d04ea013a036c42914ba0a4c0018af706c6007c612875080bb017452e406b8036015e22683eb0312015a02eca511412051c149827506c628cc02e84d100d501761b1805c80d7220c4da887e80c3290400e405f89fa317202ec2d3072d0166503875880af0bd4221405387c6101c4f6843c80a31efc0e68010809f26d4441404d81522ec2025c343166e2aba024c003047101161d184608087107c0f1402389ee008a01dc3eb022100e61128164806f088c6024035889a01b2019c193008900be3fa842109821ffc20a85c3038d00ae28985b90bae2ce413d83d3021d009e52e8830804b0d8c0a5402389f202d2010c61517a5006637c871d019e2ec200ac0ab1761004e02e87b6802325bc4b482c71169002e1f083fa801300241c9800b05a624ca005c01511f624ec1be8011004a22a400589370726002401082bb01d60b5c49c4009804a22a4004893300c200244998025002a23ec008893b071e0df4078869a8013009c00980091272002c49b8393037e24fc1998261004a22a4008893b059e24f41e587d70d3a00645048022804f009445480091272023c0058937072606fc49f8333002a23ec010801105fe24ec16780530a4216fc07e4013802a0f240048939001624dc1c981bf127e0ccc47d801301f2244c0a6893c80270f2401288a9006e0062004c02500260d5c00483588027224c4488393002623b400a82ff062a2a8436e804d004a039a009c317007e004a012c393004a241c00a88fb012a002c49b802712720c9c0348011037e05ec49f892d036e024450f402587260b6c00a88fb126600bc005893704b6009c49c830112760df416482810b4a14dc008802b0faa0c7c4838095004a290a015c015071d009e1c982d9002a009c4e88039009d009e483893b12660e4c16c8891112605dc48d8027091623b2013c01511f60254025800b126e096c0178069004e003c29e855c804f002c49b825b060a005447d837d005e00ac1428095002204d405880270a6100ae00a88fb0b42009e29d855c8033002c49b801511f60044010808f0032014c49985210b7e0d1c17f830314ce23b2012c0f90a19004e0098b7f06ad004e18c8a3d00fd002e00a800b11da004c0198025004e24cc18982d500ed009e01380f9004a09a4489893d002a23ec04b800b11da24ec008837d148614c429c85490b2603dc1dc82f5062224e41648072804f002c4768013006624f449d801511f6004403e8311062624e449982c907960df41d9801511f6172c29d855d120d009600588ed002600cc49d801511f624d4012807d05fe0c441898939006a24ca012c93d127624d400a88fb1226025c00588ed002203e401280571265004e49e8913001623b449d82e71122))) (q (q (ReplayFast.packedGroup 6 0x216110808481d32c8403d4085810a281a073c04d015601fa072c0c1003d005e15e801681bf0d1400b40db8586005a06cc2c5002d035e163801681ab0b2c00b40d3859a005a068c3a5002d033e1a18016819b0afc00b40cb859e005a063c39d002d007e1e0801e81870efc00f40c186d6007a05fc415002502f6001804c810b07640eb808481772ed403e404789fa114c25380468173107403e8a9b002502de20e8c070027004c43f4037802600da025c01300950036009800c8167004c365401980260062058c013040502be0098882815b004c0b740a7802605fa052c0130ce1028e00980a2813b004c3b4409b802619aa04bc0130e39025600987d28127004c443408f80262092046c0130f79022e009886e8113004c425408780261c0a042c0130eb5020e00987a88103004c36c407f80261bd203ec0131109010e30f89f1008501ee009879680ef004c398404d80261d62022cbad003d00be026802e802701141f9801280eb0f0c00f407382521b4a01cc03900d9013e13e804e809307a42768049161900de03a803700e61c94425407580061d62039c1150de9012e3ac837501520e8402540718ad20b9400b404380861652037c4a101b501b6250837280d712842fd4069894211ea033c4a109fd01962508a5e808f12842794013808e004a031c16d002d004e0328063002602fc14f84bb03be2c92009c01300c50196031815114b9018e585806300060ca43994063802e2b841d1883a80bf0eac00b4041897a187c598804080a309f4028405d84fa005a02cc4a11685014e164801680a3109c00b404f8836005a026c87b08be21f2017c871064621ca00bc0530fee000c39e802f00061cf426080170ff20164026804f0a0e10940de87fc802f016402e817300061cf402887f500b21e7c0ec89b5140e09d4050805f1666005c0ce405f80061cf43708c67071e1fa202ec76b00061cf40eb84cf00a21fd44da8b2b17e609d41bd835f01420e343f4405980a21fd402c813b0e190166001873c80af02a4025404d80061cf402b804d180e1c32026c3ed08b21f7c278804f0e122c5435187e901ca013202bc0510fe9014e20c804e80a31084027c7ff0f3201143ff404b940e127454c400b851e002a024c18d028a034a022c9c715ee27fc26584970926138c025884100920e8c3fb8045084621da025c4e3083630d411281548093000c39b4045979a2c42019c4c501a9003e0078b82803b0074297402d803a00b2007c01d001d00ae00e8084805304dc5914017802e0e32012c5730341007e012885d003e10a43f54025803e1fac20d8c6510a9007e015885b003e009442e80030e96130401480070cca2132015c025084a217200fc01f10ba00960148b26803f000c3a5842110a200ac27b81a5167e106411a877f10aa129c3e381d7004a0774413801f0e4100ae35a842110a2000c3a58029109a00ac212885b06862a8452e80a104ea181c2ed83cc8057108442880030e9600a4413827d16b610642e28a1d10a900a601488510056108442e402b8052011c4284029857600a435a8c3b075e0eac413885d109a13dc1e84029805600a43bf402b80562174114884d073a2bdc413402b8746209c01c80b68053083401480030e96305c3e38419004a2154413802b185a2d8a015c5eb0b0e2f42014c85d0027047c0094025805600a442e8025101a09fc02284270fd500a6212802a804b0dd426d802500060122012c02b08a200cc4268025073e1c842718079152612540148af50e9500a6015845100660094390884d00f202fc1cf84e31526125430585e30be610dc42b84e906be05741f583e9005100ce015837500061d2c6428721084e073c019402b800600ac42e83750e9601246428a350e4204c40a48b1f04fe2e6c406402b885200ac001874a8057216c3f5827d13b204c409b8721009e012c4068c0310ae11340158ac6809f0054375404b88b2229c0e0804b109a129c5cf4049904e1bac3a580ab0fc22172021c0a1166500a65a58b32803b0074014860b008627fc265866309c62bdc32883a30836191a021c0290c1600745cc863e806b020409881f903aa29f2014c50f003b000c00e80350052010c03280631702040a01ac049003a000c2ab8638803b00d400e8636806b010c0318067006a2a242ba855514dd00d6001866d00a6010c2608ab8805300a4024806500c618ac31c8a870c850076014862d003a19b4032806900c61954080835f004f13441ca401d806a00740218a6f0aa227c45908c6901422ac4328401d8086130400e866d00d2018c03386410c7e009c27a84f70cd2196c53785530b7229c4325814f03c2199c02a8662804f010c0fa8065004e03fc3284043805218b200ec0290086000c00e8628808729bc2a785090ae200d6001863c805319b4024805100061914014842500c6019c31b863d0cd21304324402980d200d4031802900b2010c44480570c3100d601a8029066d00d60218059011200a45cb8903009e2e2c08380a1169600d2027c0590ee627b45a9404380b200a402784ed181a017446e806500c6019c47481070316042417e850501ae098c38b804280bb064c53082751652199c5628660809f13b402740358c8200d431e405980b2064c02e84eb153a04fc103405d80d2019c33086590ccd0166275804f953a00a432d86690c96) (ReplayFast.packedGroup 6 0x2c2328017000a036c4b9401788ca005c029802f135100f601e89951332005c4c7403d807a264c066898c807b014c06d89888077004c65140018002031c01d40238076017401e400180460002007c00f016900f60078c3e8077003c6524039957a000201bc4d1000100ce11b80008063000421480010832260c0188033006e22ea019c00100622b240138033157a1094278805b0842188c2358975130a00bc2e9843c805f00bc02e81948063260c4bc80d7117605c40bb891f05ee260c06b88bb02f6256c0048033036a159c2a0803101de243c06e89008067260c019897901ae033445d80c912e900ce019803911762d244e18106807300344c1803781a6273c4ba4035834a0002019c00f0002069408d40318002004401381a51306007e068805f106100660138001084220c4431805d000210644da8868800f001c009883a800f000c000801f10620694113801f10621d243be8001000e0062012c2270001007e0078001003e1f141e484bd00061d240108b1508521064067884114622aec0e081c502621c7c63c818100aa21140c587ab01e60392010c00f0235007e0008425109100660eb8673140d005602e85c880271084000401188520002007cc170001003620c800080171094000c027017a002c046800103ea01d426084ef0b0e2d44074400b800207d403a8b0480030004008808d0016045405980c5011100060058113001a130400086050bba022c0678089018e0f32006c42300d600f400940018016024c023800d004202f40008097006a020a000c0bd0002003400580a9003d0036001800b001a003c000c003009a024c005804700020214006400f84660292006c09303a2002e0058089001a02f425f84ef0b0e01fc508808c801b00540078000801700cc0058095002a0224047800d182601da006c00d011a2b1c2eb8003009a031429f80b3026200640e0802500fa01bc08b8500804b12fc0d7801308ae105401881ac8033025451781ea8017000c026800b011203140598025006e006429f81310a86061414d83df09d200e201bc037002600ec01ec13700ed00ee29f800a806f000c5078037001500960018a0f0016009401bc0430099009603e8003001600cc03b8183009a076401b809500f6009201bc07d015e32cc2f985fd17f20252005c00b011900ce00a80928017012c00540198042025404e81ef0179005601980150112022c213841d018e144400940158112000c0268bbf0066006400a859500fe02a408b80b28033107400980330032016401d8037010d00ee20e801309f601bc05d4037883a00da00cc033000600540208081026e003400c40379796004a01ac41d006d00ce044841d00a2004a018c205015d0086010801113e9003600780310172000c5a8800c8063003c008818b150a29f40f8803100e6114c0e7803c8063062c27680690c4d003e08e80270126003c03e8013097a00c40578507136a06f422c80ac8063000c0078013097a004430f89f913e201340448075009e1972007c0bd001e0dd420e8034801f004403f841d006601f401d80890982280430c85cf0126187c4f885fd0bda08340558c6713e600540fd81db0936125c098803104ea0f7404a809b015e028c59a84030386096c007403b83ea00360068088806707d40b98032806b0224001804d006a024c03e81f5055200cc2f381e9009202bc5de8be2806b13040938034806700340138088801b0044026807f0156019a000c001004227d2000c001017a07d4013800d014e02dc058400d80ee000405e8093083a0182000c07903d202f40fa80a1008a02f40d9807700f207a426c80bd03ea13b40138131026e00ec009844907be150c019806d04ea027c01f8bb1001a0002022c07700f207a423780bd03ea130403e861f13e202840ff8013008a13040d98a010bfa06640f340a1804e217c052407b826e02fa03cc0bd0982187c4f880e9017a009c0fa807581ce0222035cabb0025009e550802715ee0284001804d00cf2fcc03d406182c2004a013c363004d00de477801280430164224800b89da002c01b8067004100de030800b011212fc01b809504a2024a030c41d00b1002e02c80610262002c5ec8be107f50186001810b00b2107401b804d012a024c260871309de01ec0f4857717b90166001804d0026301c01b404b8022112c4fa4037802201da010c0bd0006283c010808900221294280841d002601dc09b816709de02cc2c381ff176e0104050807b09460172010c0030112012c00fc11501650046086801f002612f40108059011e0044231807d07ae00dc1748aa280230164047808b003e004c25e809300c2030400880c3015a07f2030c0590126022c08e807d011e0ba400f8013011e12f42f280110159016602c806b02161402010c021006f007c0098243048206040c584b700fa302406140218042047403e4021815e022c00f80130042023c22c806b00b214040498003037a01342e28011011200dc5fa80b28043007c00982ff0042022c05783d501120d84001804d0cbe2b3c059849f01da01ea00fc415003e1074001804d061a01f40c980af014601e40474045882a028a00fc075008a007c259826f00c101e621a8b1c80c3115c030815713a60fea02cc505023a01644f5807903261164530832106a2041c0848cba80b3016427a811d0171)) (q (ReplayFast.packedGroup 4 0x1e4400286c4800f009c4204005815203440eb80148003006400780010022005c0028027002e004c41d8057003900160048005004e0f5400d80068033004400b801901a2001400ec01300161b0a00cc0270026002441d83d50032006e014877c8033009c009883b001e00040088007804e001c38f88a700c626d200bc0270022002c00986870ea61d24068805d004e14443a4400182f20002007c1750001002e0198000801300940004007800e1ba2002c05d13690006008800b000200d41ae400180220034018800f02ee05c40008899000a006c15c4005801a002c2358004800300c4006800b08d6004406d8053001a003c0b8800902ee05ec00080ef00b6038c0098017004e188c15c88fd12ce242c48e82570059005e00b81bb0031006e01b867700c9006600b890d12fa23fc4ac820f065a0072000c011001a002c01a835d006200041088171001f003c45e80d501b225dc4e7897a801f014c06580db116e273c45c40018022002c01a835d006200342358027003200040b4800e8003006c15c80008033007c00c80cf018e1aba007c02101f200244b78919130e244450d81bb01320cb4070802b0476037c007401d8122007200bc96901b625ba000c03b00e205dc009817d02e2005c097803d004600e40008976802f01c40be803102e2) (ReplayFast.packedGroup 0 0x22000c009800d000a000400340058012002c00b800110ee)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17257 : (runProg 6 (evenMask 217) (s17257,get4 s17257 0) p17257).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H4 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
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
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2263 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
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
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4419 := (m.poolC true [28, 62] [4] 0 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4647 := (m.poolC true [44, 62] [4] 0 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 36] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6553 := (m.poolC false [27, 43] [57] 0 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6581 := (m.poolC false [30, 39] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h54 h61 h63 h64 h79 h80 h84 h94 h107 h108 h110 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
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
  have u77 := (R u80 (R u79 (R u71 Z733 71) 79) 80)
  have u75 := (R u80 (R u79 (R u71 Z736 71) 79) 80)
  have u95 := (R u80 (R u79 (R u71 Z739 71) 79) 80)
  have u111 := (R u80 (R u79 (R u71 Z740 71) 79) 80)
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u43 := (R u107 Z2189 107)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s17257 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5710,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1317,(R Z2634 u52 52),Z3830⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z5864,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,Z1734,Z2912,Z4792⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),(R Z7132 u28 28),(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,Z1925,(R Z3315 u127 127),(R (R Z5221 u63 63) u127 127)⟩,⟨⟨Z1023,(R Z7758 u28 28),Z1023,Z1023⟩,(R Z2159 u46 46),Z3564,Z5489⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5748,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u84 Z1425 84),(R u116 (R u84 Z2707 84) 116),Z3877⟩,⟨⟨Z440,(R Z6600 u95 95),Z440,Z440⟩,Z1760,(R u121 Z2949 121),Z4847⟩,⟨⟨(R u1 Z823 1),(R (R Z7527 u28 28) u108 108),(R u1 Z823 1),(R u1 Z823 1)⟩,(R Z1974 u110 110),Z3359,(R (R Z5291 u63 63) u127 127)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),(R Z7799 u108 108),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2255,Z3632,Z5532⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5782 u63 63) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R (R Z1496 u77 77) u94 94) u95 95),Z2769,(R (R Z4419 u63 63) u127 127)⟩,⟨⟨Z479,(R Z6849 u95 95),Z479,Z479⟩,Z1822,(R u62 (R u57 Z2972 57) 62),Z4892⟩,⟨⟨(R u84 Z894 84),(R Z7597 u95 95),(R u84 Z894 84),(R u84 Z894 84)⟩,Z2044,Z3427,Z5375⟩,⟨Z1182,(R (R (R Z2344 u77 77) u110 110) u111 111),Z3708,Z5598⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u72 72),Z5841,(R (R Z189 u67 67) u72 72),(R (R Z189 u67 67) u72 72)⟩,(R u65 Z1689 65),Z2832,(R (R Z4691 u63 63) u127 127)⟩,⟨⟨(R (R Z519 u15 15) u43 43),Z6890,(R (R Z519 u15 15) u43 43),(R (R Z519 u15 15) u43 43)⟩,(R u116 Z1860 116),(R (R Z3094 u28 28) u64 64),(R (R Z5001 u63 63) u127 127)⟩,⟨⟨(R Z940 u20 20),(R Z7698 u95 95),(R Z940 u20 20),(R Z940 u20 20)⟩,(R u57 Z2089 57),Z3498,(R (R Z5442 u63 63) u127 127)⟩,⟨(R u121 Z1265 121),(R u121 Z2541 121),Z3775,Z5665⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5715,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1339 u94 94),(R u116 Z2647 116),Z3858⟩,⟨⟨(R u7 Z337 7),Z6077,(R u7 Z337 7),(R u7 Z337 7)⟩,Z1740,Z2920,Z4806⟩,⟨⟨(R u80 (R u79 Z785 79) 80),(R (R (R Z7248 u28 28) u75 75) u95 95),(R u80 (R u79 Z785 79) 80),(R u80 (R u79 Z785 79) 80)⟩,(R (R Z1945 u46 46) u54 54),Z3322,Z5251⟩,⟨⟨Z1056,(R Z7769 u95 95),Z1056,Z1056⟩,(R (R Z2183 u108 108) u110 110),Z3589,Z5495⟩⟩,⟨⟨⟨(R u1 Z41 1),Z5768,(R u1 Z41 1),(R u1 Z41 1)⟩,Z1430,(R u116 (R u84 Z2712 84) 116),Z4059⟩,⟨⟨Z456,(R Z6808 u28 28),Z456,Z456⟩,Z1764,(R u121 Z2955 121),Z4861⟩,⟨⟨(R u65 Z849 65),(R Z7538 u95 95),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1984 7),Z3378,Z5301⟩,⟨⟨Z1112,(R Z7829 u108 108),Z1112,Z1112⟩,Z2259,Z3642,Z5549⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5787 u63 63) u127 127),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1606,(R u126 Z2803 126),Z4539⟩,⟨⟨Z483,Z6856,Z483,Z483⟩,Z1829,(R u126 (R u121 Z2998 121) 126),Z4901⟩,⟨⟨(R u84 Z901 84),(R Z7608 u108 108),(R u84 Z901 84),(R u84 Z901 84)⟩,Z2053,Z3441,(R (R Z5381 u63 63) u127 127)⟩,⟨(R Z1203 u20 20),Z2454,Z3715,(R (R Z5637 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5846 u63 63) u127 127),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u65 Z1698 65),(R (R (R Z2875 u87 87) u103 103) u127 127),(R (R Z4727 u63 63) u127 127)⟩,⟨⟨Z555,(R Z6920 u77 77),Z555,Z555⟩,Z1879,(R u126 (R u121 Z3155 121) 126),(R (R Z5020 u63 63) u127 127)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R (R Z7734 u28 28) u95 95),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2119 121),Z3505,Z5452⟩,⟨(R u121 Z1274 121),(R u121 Z2550 121),Z3782,(R (R Z5671 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5733,(R u65 Z21 65),(R u65 Z21 65)⟩,(R (R Z1388 u75 75) u95 95),(R u116 Z2693 116),Z3863⟩,⟨⟨(R u7 Z344 7),(R Z6410 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,Z1749,(R u57 Z2933 57),Z4824⟩,⟨⟨(R u80 (R u79 Z791 79) 80),(R (R (R Z7253 u28 28) u75 75) u108 108),(R u80 (R u79 Z791 79) 80),(R u80 (R u79 Z791 79) 80)⟩,Z1954,Z3333,Z5261⟩,⟨⟨(R (R Z1072 u69 69) u87 87),(R Z7775 u95 95),(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,(R (R (R u107 Z2236 107) u108 108) u111 111),Z3596,(R (R Z5502 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5773 u63 63) u127 127),(R u1 Z45 1),(R u1 Z45 1)⟩,(R u84 Z1435 84),(R (R Z2740 u54 54) u61 61),Z4227⟩,⟨⟨Z464,(R Z6814 u108 108),Z464,Z464⟩,(R Z1790 u43 43),(R u121 Z2960 121),Z4866⟩,⟨⟨Z864,(R (R Z7588 u28 28) u95 95),Z864,Z864⟩,(R u7 Z1992 7),Z3412,(R (R Z5312 u63 63) u127 127)⟩,⟨(R Z1127 u94 94),(R Z2263 u43 43),Z3649,Z5575⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5827 u63 63) u127 127),(R Z162 u20 20),(R Z162 u20 20)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),(R u126 Z2812 126),(R (R Z4587 u63 63) u127 127)⟩,⟨⟨Z487,(R Z6865 u108 108),Z487,Z487⟩,Z1845,(R u121 (R u107 Z3047 107) 121),Z4946⟩,⟨⟨(R u84 Z905 84),(R Z7655 u95 95),(R u84 Z905 84),(R u84 Z905 84)⟩,Z2068,Z3454,Z5406⟩,⟨(R u84 Z1226 84),(R (R (R Z2501 u108 108) u110 110) u111 111),Z3733,(R (R Z5649 u63 63) u127 127)⟩⟩,⟨⟨⟨Z269,Z5853,Z269,Z269⟩,(R u65 Z1704 65),Z2888,Z4749⟩,⟨⟨(R (R Z596 u75 75) u108 108),(R Z7001 u95 95),(R (R Z596 u75 75) u108 108),(R (R Z596 u75 75) u108 108)⟩,Z1905,(R u126 Z3201 126),(R (R Z5050 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R Z7740 u28 28) u95 95),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,(R u121 Z2126 121),Z3530,Z5462⟩,⟨(R u121 Z1280 121),(R (R Z2582 u52 52) u54 54),Z3801,(R (R Z5692 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5742 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,(R (R Z1392 u75 75) u95 95),(R u116 (R u84 Z2701 84) 116),Z3873⟩,⟨⟨(R u1 Z398 1),(R (R Z6556 u28 28) u108 108),(R u1 Z398 1),(R u1 Z398 1)⟩,Z1756,(R u57 Z2945 57),(R (R Z4837 u63 63) u127 127)⟩,⟨⟨(R u80 Z803 80),(R (R (R Z7358 u28 28) u77 77) u108 108),(R u80 Z803 80),(R u80 Z803 80)⟩,Z1966,Z3352,Z5271⟩,⟨⟨Z1077,(R (R Z7787 u95 95) u108 108),Z1077,Z1077⟩,(R (R (R u107 (R Z2240 u75 75) 107) u108 108) u111 111),Z3616,Z5509⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5777,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1443,Z2757,Z4263⟩,⟨⟨Z472,(R Z6841 u28 28),Z472,Z472⟩,(R (R Z1814 u67 67) u103 103),(R u121 Z2964 121),Z4884⟩,⟨⟨(R Z885 u20 20),(R Z7592 u28 28),(R Z885 u20 20),(R Z885 u20 20)⟩,(R u7 Z1997 7),Z3420,Z5356⟩,⟨(R u7 Z1141 7),Z2295,Z3675,(R (R Z5583 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z166 u20 20),Z5835,(R Z166 u20 20),(R Z166 u20 20)⟩,(R u1 Z1663 1),(R u126 Z2818 126),Z4659⟩,⟨⟨Z491,(R Z6884 u75 75),Z491,Z491⟩,Z1851,(R u121 (R u107 Z3060 107) 121),Z4977⟩,⟨⟨Z910,(R Z7690 u28 28),Z910,Z910⟩,(R (R Z2079 u72 72) u103 103),Z3488,(R (R Z5417 u63 63) u127 127)⟩,⟨(R u57 Z1242 57),(R u57 Z2515 57),Z3759,Z5659⟩⟩,⟨⟨⟨Z293,Z5858,Z293,Z293⟩,Z1723,(R u116 Z2905 116),Z4777⟩,⟨⟨Z652,(R (R Z7043 u28 28) u75 75),Z652,Z652⟩,(R (R Z1921 u69 69) u103 103),(R u126 Z3303 126),Z5206⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R Z7749 u28 28),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,Z2140,Z3546,Z5469⟩,⟨(R (R Z1310 u28 28) u30 30),(R u116 Z2602 116),Z3809,(R (R Z5704 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5711,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1322,(R Z2635 u52 52),Z3832⟩,⟨⟨(R Z298 u69 69),(R (R Z5868 u63 63) u127 127),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1736,Z2913,Z4793⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z7133 u28 28) u108 108),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,Z1928,Z3317,Z5233⟩,⟨⟨Z1032,(R (R Z7759 u28 28) u108 108),Z1032,Z1032⟩,(R Z2161 u46 46),Z3566,Z5492⟩⟩,⟨⟨⟨(R u1 Z38 1),Z5750,(R u1 Z38 1),(R u1 Z38 1)⟩,Z1426,(R u116 (R u84 Z2708 84) 116),Z3878⟩,⟨⟨Z446,Z6713,Z446,Z446⟩,Z1761,(R u121 Z2952 121),(R (R Z4848 u63 63) u127 127)⟩,⟨⟨(R u65 Z843 65),(R Z7531 u95 95),(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1975 u110 110),Z3373,Z5293⟩,⟨⟨(R (R Z1100 u30 30) u54 54),(R Z7808 u108 108),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2256,Z3633,Z5540⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5784,(R u65 Z70 65),(R u65 Z70 65)⟩,(R (R (R Z1497 u77 77) u94 94) u95 95),Z2770,Z4431⟩,⟨⟨Z480,(R Z6851 u95 95),Z480,Z480⟩,Z1823,(R u126 (R u121 Z2992 121) 126),(R (R Z4893 u63 63) u127 127)⟩,⟨⟨Z895,(R (R Z7601 u95 95) u108 108),Z895,Z895⟩,Z2047,Z3428,Z5376⟩,⟨Z1191,(R (R (R Z2345 u77 77) u110 110) u111 111),Z3710,Z5611⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5842 u63 63) u127 127),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u65 Z1692 65),Z2852,(R (R Z4707 u63 63) u127 127)⟩,⟨⟨Z546,(R Z6891 u28 28),Z546,Z546⟩,(R u116 Z1863 116),(R (R (R Z3097 u28 28) u52 52) u64 64),Z5002⟩,⟨⟨(R u84 Z945 84),(R (R Z7701 u95 95) u108 108),(R u84 Z945 84),(R u84 Z945 84)⟩,(R u121 (R u107 Z2112 107) 121),Z3500,Z5444⟩,⟨(R u121 Z1268 121),(R u121 Z2544 121),Z3776,Z5668⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R Z5716 u63 63) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,(R Z1340 u94 94),(R u116 Z2649 116),Z3859⟩,⟨⟨(R u7 Z338 7),(R Z6248 u77 77),(R u7 Z338 7),(R u7 Z338 7)⟩,Z1743,(R u116 Z2921 116),Z4809⟩,⟨⟨(R u80 (R u79 Z787 79) 80),(R (R Z7249 u28 28) u75 75),(R u80 (R u79 Z787 79) 80),(R u80 (R u79 Z787 79) 80)⟩,(R (R Z1948 u46 46) u54 54),Z3325,Z5256⟩,⟨⟨Z1058,(R Z7770 u95 95),Z1058,Z1058⟩,(R (R Z2185 u108 108) u110 110),Z3591,Z5497⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5769,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u84 Z1431 84),(R u116 Z2713 116),Z4071⟩,⟨⟨Z459,Z6810,Z459,Z459⟩,Z1765,(R u121 Z2956 121),Z4862⟩,⟨⟨(R u65 Z854 65),(R Z7568 u28 28),(R u65 Z854 65),(R u65 Z854 65)⟩,(R u7 Z1986 7),Z3380,(R (R Z5302 u63 63) u127 127)⟩,⟨⟨Z1114,(R Z7833 u108 108),Z1114,Z1114⟩,Z2260,Z3644,(R (R Z5550 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5788 u63 63) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),(R u126 Z2806 126),(R (R Z4551 u63 63) u127 127)⟩,⟨⟨Z484,Z6858,Z484,Z484⟩,Z1831,(R u57 Z3020 57),(R (R Z4903 u63 63) u127 127)⟩,⟨⟨(R u84 Z902 84),Z7613,(R u84 Z902 84),(R u84 Z902 84)⟩,Z2054,Z3443,(R (R Z5396 u63 63) u127 127)⟩,⟨(R Z1205 u20 20),Z2459,Z3725,Z5641⟩⟩,⟨⟨⟨Z247,Z5850,Z247,Z247⟩,(R u65 Z1700 65),(R (R (R Z2876 u87 87) u103 103) u127 127),(R (R Z4729 u63 63) u127 127)⟩,⟨⟨Z561,(R Z6927 u77 77),Z561,Z561⟩,Z1894,(R u126 (R u121 Z3156 121) 126),(R (R Z5035 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R (R Z7735 u28 28) u95 95),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,(R u121 (R u107 Z2121 107) 121),Z3506,(R (R Z5453 u63 63) u127 127)⟩,⟨(R u121 Z1276 121),(R u121 Z2551 121),Z3783,(R (R Z5686 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5736,(R u65 Z22 65),(R u65 Z22 65)⟩,(R Z1389 u95 95),(R u116 Z2694 116),Z3864⟩,⟨⟨Z387,(R Z6412 u28 28),Z387,Z387⟩,Z1752,(R u57 Z2939 57),(R (R Z4825 u63 63) u127 127)⟩,⟨⟨(R u80 (R u79 Z794 79) 80),(R (R Z7322 u28 28) u77 77),(R u80 (R u79 Z794 79) 80),(R u80 (R u79 Z794 79) 80)⟩,Z1957,Z3335,Z5263⟩,⟨⟨(R Z1074 u69 69),(R Z7777 u95 95),(R Z1074 u69 69),(R Z1074 u69 69)⟩,(R (R (R u107 (R Z2237 u75 75) 107) u108 108) u111 111),Z3613,(R (R Z5505 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5774,(R u65 Z62 65),(R u65 Z62 65)⟩,(R u84 Z1437 84),(R (R Z2741 u54 54) u61 61),Z4239⟩,⟨⟨Z465,(R Z6830 u95 95),Z465,Z465⟩,(R u107 Z1793 107),(R u121 Z2961 121),(R (R Z4867 u63 63) u127 127)⟩,⟨⟨Z869,(R Z7589 u28 28),Z869,Z869⟩,(R u7 Z1993 7),Z3413,Z5321⟩,⟨(R Z1128 u94 94),(R Z2264 u43 43),Z3651,(R (R Z5576 u63 63) u127 127)⟩⟩,⟨⟨⟨Z163,Z5830,Z163,Z163⟩,(R u80 Z1651 80),(R u126 Z2813 126),Z4623⟩,⟨⟨Z488,Z6868,Z488,Z488⟩,(R u116 Z1847 116),(R u121 Z3048 121),Z4950⟩,⟨⟨(R u84 Z906 84),(R (R Z7656 u95 95) u108 108),(R u84 Z906 84),(R u84 Z906 84)⟩,Z2070,Z3455,(R (R Z5407 u63 63) u127 127)⟩,⟨(R (R Z1232 u72 72) u87 87),Z2507,Z3750,(R (R Z5652 u63 63) u127 127)⟩⟩,⟨⟨⟨Z270,Z5854,Z270,Z270⟩,Z1706,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z4750 u63 63) u127 127)⟩,⟨⟨Z609,(R Z7004 u95 95),Z609,Z609⟩,Z1914,(R u126 (R (R Z3210 u94 94) u110 110) 126),Z5054⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R Z7741 u28 28),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,(R u121 Z2128 121),Z3531,Z5466⟩,⟨Z1282,(R Z2585 u54 54),Z3803,Z5696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5743,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1421,(R u116 (R u84 Z2702 84) 116),Z3874⟩,⟨⟨(R u65 Z421 65),(R Z6572 u95 95),(R u65 Z421 65),(R u65 Z421 65)⟩,Z1757,(R u57 Z2946 57),Z4839⟩,⟨⟨(R u80 (R Z810 u72 72) 80),(R Z7491 u28 28),(R u80 (R Z810 u72 72) 80),(R u80 (R Z810 u72 72) 80)⟩,Z1969,Z3353,Z5272⟩,⟨⟨Z1079,(R Z7790 u95 95),Z1079,Z1079⟩,(R (R u107 (R Z2241 u75 75) 107) u111 111),Z3617,Z5521⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5778 u63 63) u127 127),(R u65 Z66 65),(R u65 Z66 65)⟩,Z1447,Z2761,Z4303⟩,⟨⟨Z473,(R Z6843 u28 28),Z473,Z473⟩,Z1818,(R u62 (R u57 Z2966 57) 62),Z4886⟩,⟨⟨(R Z887 u20 20),(R (R Z7593 u28 28) u108 108),(R Z887 u20 20),(R Z887 u20 20)⟩,Z2030,Z3422,Z5361⟩,⟨(R u7 Z1146 7),Z2310,Z3677,Z5584⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5836 u63 63) u127 127),(R u84 Z181 84),(R u84 Z181 84)⟩,(R u1 Z1666 1),Z2821,(R (R Z4671 u63 63) u127 127)⟩,⟨⟨Z492,(R Z6885 u77 77),Z492,Z492⟩,(R u116 Z1854 116),Z3071,(R (R Z4978 u63 63) u127 127)⟩,⟨⟨Z915,(R Z7692 u28 28),Z915,Z915⟩,(R (R Z2080 u72 72) u103 103),Z3489,Z5429⟩,⟨(R u57 Z1244 57),(R u57 Z2518 57),Z3760,Z5660⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),(R (R Z5859 u63 63) u127 127),(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,Z1724,Z2908,Z4782⟩,⟨⟨Z657,(R Z7097 u28 28),Z657,Z657⟩,(R Z1922 u69 69),(R u126 Z3304 126),Z5211⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R Z7750 u28 28) u108 108),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,Z2145,Z3547,Z5471⟩,⟨(R (R Z1311 u28 28) u30 30),Z2611,Z3823,Z5705⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z5713,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1336 u94 94),(R u116 Z2642 116),Z3833⟩,⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5871 u63 63) u127 127),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,Z1737,Z2914,Z4797⟩,⟨⟨(R u80 Z689 80),(R Z7137 u95 95),(R u80 Z689 80),(R u80 Z689 80)⟩,Z1931,Z3318,Z5247⟩,⟨⟨Z1046,(R Z7762 u28 28),Z1046,Z1046⟩,(R Z2162 u46 46),Z3568,(R (R Z5493 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5752 u63 63) u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,(R u84 Z1428 84),(R u116 (R u84 Z2710 84) 116),Z3879⟩,⟨⟨Z452,(R Z6738 u28 28),Z452,Z452⟩,Z1762,(R u121 Z2953 121),Z4852⟩,⟨⟨(R u65 Z845 65),(R Z7534 u95 95),(R u65 Z845 65),(R u65 Z845 65)⟩,(R Z1976 u110 110),Z3375,Z5296⟩,⟨⟨(R (R Z1101 u30 30) u54 54),(R Z7823 u108 108),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2257,Z3637,Z5545⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5785 u63 63) u127 127),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R Z1498 u77 77) u94 94),Z2771,(R (R Z4467 u63 63) u127 127)⟩,⟨⟨Z481,(R (R Z6852 u95 95) u108 108),Z481,Z481⟩,Z1825,(R u126 (R u121 Z2996 121) 126),(R (R Z4897 u63 63) u127 127)⟩,⟨⟨Z897,(R Z7604 u95 95),Z897,Z897⟩,Z2048,Z3430,Z5377⟩,⟨Z1197,(R (R Z2422 u43 43) u63 63),Z3712,(R (R Z5616 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5843,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u65 Z1694 65),(R (R Z2872 u103 103) u127 127),Z4711⟩,⟨⟨Z548,(R Z6892 u95 95),Z548,Z548⟩,(R Z1866 u108 108),(R u116 Z3115 116),Z5015⟩,⟨⟨(R u84 Z952 84),(R Z7704 u95 95),(R u84 Z952 84),(R u84 Z952 84)⟩,(R u121 Z2115 121),Z3501,Z5447⟩,⟨(R u121 Z1270 121),(R u121 Z2547 121),Z3778,Z5669⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R Z5731 u63 63) u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1341,Z2656,Z3860⟩,⟨⟨(R u7 Z340 7),(R Z6272 u77 77),(R u7 Z340 7),(R u7 Z340 7)⟩,Z1744,(R u116 Z2923 116),(R (R Z4812 u63 63) u127 127)⟩,⟨⟨(R u80 (R u79 Z788 79) 80),(R (R Z7250 u28 28) u75 75),(R u80 (R u79 Z788 79) 80),(R u80 (R u79 Z788 79) 80)⟩,(R (R Z1949 u46 46) u54 54),Z3326,(R (R Z5257 u63 63) u127 127)⟩,⟨⟨Z1067,(R Z7771 u95 95),Z1067,Z1067⟩,(R Z2187 u110 110),Z3593,(R (R Z5498 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z5770,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1432,Z2719,(R (R Z4119 u63 63) u127 127)⟩,⟨⟨Z461,Z6811,Z461,Z461⟩,(R Z1787 u43 43),(R u121 Z2957 121),Z4863⟩,⟨⟨(R u65 Z856 65),(R Z7578 u28 28),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1987 7),Z3385,Z5308⟩,⟨⟨(R Z1124 u94 94),Z7836,(R Z1124 u94 94),(R Z1124 u94 94)⟩,Z2261,Z3645,Z5564⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5822 u63 63) u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),(R u126 Z2807 126),Z4563⟩,⟨⟨Z485,(R Z6859 u108 108),Z485,Z485⟩,Z1833,(R u57 Z3022 57),Z4935⟩,⟨⟨(R u84 Z903 84),(R Z7623 u108 108),(R u84 Z903 84),(R u84 Z903 84)⟩,Z2055,Z3445,Z5398⟩,⟨(R u84 Z1219 84),(R (R (R Z2480 u16 16) u46 46) u64 64),Z3729,(R (R Z5642 u63 63) u127 127)⟩⟩,⟨⟨⟨Z267,(R (R Z5851 u63 63) u127 127),Z267,Z267⟩,(R u65 Z1701 65),(R (R (R Z2877 u87 87) u103 103) u127 127),(R (R Z4731 u63 63) u127 127)⟩,⟨⟨(R (R Z569 u16 16) u28 28),(R Z6961 u28 28),(R (R Z569 u16 16) u28 28),(R (R Z569 u16 16) u28 28)⟩,Z1902,(R u126 (R u121 Z3157 121) 126),Z5045⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),(R (R Z7736 u28 28) u95 95),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,(R u121 (R u107 Z2123 107) 121),Z3519,Z5454⟩,⟨(R u121 Z1277 121),Z2560,Z3786,Z5687⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5740,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1390 u75 75) u95 95),(R u116 (R u84 Z2696 84) 116),Z3866⟩,⟨⟨(R u1 Z389 1),(R Z6457 u95 95),(R u1 Z389 1),(R u1 Z389 1)⟩,Z1753,(R u57 Z2940 57),Z4831⟩,⟨⟨(R u80 Z796 80),(R Z7338 u77 77),(R u80 Z796 80),(R u80 Z796 80)⟩,Z1962,Z3341,(R (R Z5267 u63 63) u127 127)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),(R (R Z7778 u95 95) u108 108),(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,(R (R (R u107 (R Z2238 u75 75) 107) u108 108) u111 111),Z3614,(R (R Z5507 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5775,(R u65 Z63 65),(R u65 Z63 65)⟩,(R u84 Z1438 84),(R (R Z2743 u54 54) u61 61),Z4243⟩,⟨⟨Z469,(R (R Z6839 u28 28) u95 95),Z469,Z469⟩,(R u107 Z1799 107),(R u121 Z2962 121),(R (R Z4882 u63 63) u127 127)⟩,⟨⟨Z873,(R Z7590 u28 28),Z873,Z873⟩,(R u7 Z1995 7),Z3415,(R (R Z5326 u63 63) u127 127)⟩,⟨(R u7 Z1135 7),(R Z2266 u43 43),Z3665,(R (R Z5580 u63 63) u127 127)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5831 u63 63) u127 127),(R Z164 u20 20),(R Z164 u20 20)⟩,(R (R Z1654 u94 94) u95 95),(R u126 Z2815 126),(R (R Z4647 u63 63) u127 127)⟩,⟨⟨Z489,(R Z6874 u108 108),Z489,Z489⟩,Z1848,(R u121 (R u107 Z3058 107) 121),(R (R Z4951 u63 63) u127 127)⟩,⟨⟨Z908,(R Z7659 u95 95),Z908,Z908⟩,(R Z2077 u103 103),Z3456,(R (R Z5411 u63 63) u127 127)⟩,⟨Z1235,(R u57 Z2509 57),Z3752,Z5653⟩⟩,⟨⟨⟨Z290,Z5855,Z290,Z290⟩,Z1712,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4772⟩,⟨⟨(R Z620 u15 15),(R (R Z7005 u95 95) u108 108),(R Z620 u15 15),(R Z620 u15 15)⟩,(R (R Z1919 u69 69) u103 103),(R u126 Z3301 126),(R (R Z5056 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R Z7743 u28 28),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,Z2136,Z3533,Z5467⟩,⟨Z1288,(R (R Z2586 u52 52) u54 54),Z3805,(R (R Z5697 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z5745,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,(R u84 Z1422 84),(R u116 (R u84 Z2705 84) 116),Z3875⟩,⟨⟨(R u65 Z422 65),(R Z6581 u95 95),(R u65 Z422 65),(R u65 Z422 65)⟩,Z1758,(R u57 Z2947 57),Z4842⟩,⟨⟨(R u1 Z814 1),(R Z7523 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,(R Z1971 u110 110),Z3355,Z5275⟩,⟨⟨Z1082,(R (R Z7793 u95 95) u108 108),Z1082,Z1082⟩,Z2253,Z3619,Z5524⟩⟩,⟨⟨⟨(R u65 Z67 65),Z5779,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1469 u30 30) u61 61),Z2766,(R (R Z4311 u63 63) u127 127)⟩,⟨⟨Z476,(R (R Z6844 u28 28) u108 108),Z476,Z476⟩,Z1819,(R u62 (R u57 Z2970 57) 62),Z4887⟩,⟨⟨(R u84 Z891 84),(R (R Z7594 u28 28) u111 111),(R u84 Z891 84),(R u84 Z891 84)⟩,Z2041,Z3424,(R (R Z5362 u63 63) u127 127)⟩,⟨(R u7 Z1148 7),(R (R Z2320 u46 46) u61 61),Z3691,(R (R Z5586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z183 84),(R (R Z5837 u63 63) u127 127),(R u84 Z183 84),(R u84 Z183 84)⟩,(R u1 Z1672 1),Z2825,Z4679⟩,⟨⟨(R Z514 u15 15),Z6887,(R Z514 u15 15),(R Z514 u15 15)⟩,(R u116 Z1856 116),(R (R Z3092 u52 52) u64 64),(R (R Z4990 u63 63) u127 127)⟩,⟨⟨Z917,(R (R Z7693 u28 28) u108 108),Z917,Z917⟩,(R (R Z2081 u72 72) u103 103),Z3491,(R (R Z5430 u63 63) u127 127)⟩,⟨(R u57 Z1245 57),(R u121 Z2535 121),Z3762,Z5661⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5861 u63 63) u127 127),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,Z1726,(R u116 Z2909 116),Z4787⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z7129 u28 28),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,(R (R Z1923 u69 69) u103 103),(R u126 Z3305 126),Z5215⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z7753 u28 28),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,Z2151,Z3550,(R (R Z5472 u63 63) u127 127)⟩,⟨(R Z1312 u28 28),Z2613,Z3827,(R (R Z5706 u63 63) u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z5714,(R u1 Z14 1),(R u1 Z14 1)⟩,(R Z1337 u94 94),(R u116 Z2645 116),Z3854⟩,⟨⟨(R u7 Z335 7),(R (R Z5872 u63 63) u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,Z1739,(R u116 Z2916 116),(R (R Z4798 u63 63) u127 127)⟩,⟨⟨(R (R (R Z703 u77 77) u94 94) u110 110),(R (R Z7217 u28 28) u75 75),(R (R (R Z703 u77 77) u94 94) u110 110),(R (R (R Z703 u77 77) u94 94) u110 110)⟩,Z1937,Z3319,Z5248⟩,⟨⟨Z1054,(R (R Z7765 u28 28) u108 108),Z1054,Z1054⟩,Z2171,Z3570,Z5494⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5767 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,(R u84 Z1429 84),(R u116 (R u84 Z2711 84) 116),Z3881⟩,⟨⟨Z453,(R (R Z6754 u28 28) u75 75),Z453,Z453⟩,Z1763,(R u121 Z2954 121),Z4856⟩,⟨⟨(R u65 Z847 65),(R (R Z7535 u95 95) u108 108),(R u65 Z847 65),(R u65 Z847 65)⟩,(R u7 Z1981 7),Z3376,(R (R Z5297 u63 63) u127 127)⟩,⟨⟨Z1105,Z7826,Z1105,Z1105⟩,Z2258,Z3641,Z5546⟩⟩,⟨⟨⟨Z87,Z5786,Z87,Z87⟩,Z1554,(R u126 Z2800 126),(R (R Z4511 u63 63) u127 127)⟩,⟨⟨Z482,(R Z6855 u95 95),Z482,Z482⟩,Z1827,(R u126 (R u121 Z2997 121) 126),Z4899⟩,⟨⟨Z899,Z7607,Z899,Z899⟩,Z2052,Z3434,Z5380⟩,⟨Z1202,(R (R Z2423 u15 15) u43 43),Z3713,(R (R Z5631 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5845,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u65 Z1695 65),(R (R Z2874 u87 87) u103 103),(R (R Z4719 u63 63) u127 127)⟩,⟨⟨Z550,(R Z6897 u108 108),Z550,Z550⟩,Z1871,(R Z3120 u108 108),Z5019⟩,⟨⟨Z958,(R (R Z7733 u28 28) u95 95),Z958,Z958⟩,(R u121 Z2117 121),Z3503,Z5450⟩,⟨(R u121 Z1271 121),(R u121 Z2548 121),Z3780,Z5670⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z5732,(R u1 Z18 1),(R u1 Z18 1)⟩,Z1358,Z2665,Z3861⟩,⟨⟨(R u7 Z341 7),(R Z6409 u28 28),(R u7 Z341 7),(R u7 Z341 7)⟩,Z1746,Z2924,Z4819⟩,⟨⟨(R u80 (R u79 Z790 79) 80),(R (R Z7252 u28 28) u75 75),(R u80 (R u79 Z790 79) 80),(R u80 (R u79 Z790 79) 80)⟩,Z1951,Z3331,Z5258⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R (R Z7772 u95 95) u108 108),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,(R (R Z2188 u108 108) u110 110),Z3594,Z5499⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5772,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u84 Z1434 84),Z2735,Z4211⟩,⟨⟨Z462,Z6813,Z462,Z462⟩,Z1788,(R u121 Z2959 121),Z4865⟩,⟨⟨Z859,(R Z7579 u95 95),Z859,Z859⟩,(R u7 Z1990 7),Z3386,(R (R Z5309 u63 63) u127 127)⟩,⟨⟨(R Z1126 u94 94),(R Z7845 u108 108),(R Z1126 u94 94),(R Z1126 u94 94)⟩,Z2262,Z3647,(R (R Z5571 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5826,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R (R Z1630 u16 16) u30 30) u64 64),(R u126 Z2809 126),Z4575⟩,⟨⟨Z486,Z6864,Z486,Z486⟩,Z1836,(R u57 Z3033 57),Z4941⟩,⟨⟨(R u84 Z904 84),(R Z7652 u95 95),(R u84 Z904 84),(R u84 Z904 84)⟩,Z2067,Z3451,Z5401⟩,⟨(R u84 Z1221 84),(R u80 Z2500 80),Z3732,(R (R Z5646 u63 63) u127 127)⟩⟩,⟨⟨⟨Z268,(R (R Z5852 u63 63) u127 127),Z268,Z268⟩,(R u65 Z1703 65),Z2878,Z4745⟩,⟨⟨(R u80 Z583 80),(R (R Z6997 u28 28) u108 108),(R u80 Z583 80),(R u80 Z583 80)⟩,Z1903,(R (R u62 (R (R (R (R Z3194 u30 30) u46 46) u54 54) u61 61) 62) u64 64),(R (R Z5046 u63 63) u127 127)⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R (R Z7737 u28 28) u95 95) u108 108),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,(R u121 (R u107 Z2125 107) 121),Z3527,Z5459⟩,⟨(R u121 Z1279 121),(R (R Z2581 u52 52) u54 54),Z3787,Z5691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5741,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1391 u75 75),(R u116 (R u84 Z2699 84) 116),Z3868⟩,⟨⟨(R u1 Z392 1),(R (R Z6553 u28 28) u108 108),(R u1 Z392 1),(R u1 Z392 1)⟩,Z1755,(R u57 Z2941 57),Z4836⟩,⟨⟨(R u80 Z797 80),(R (R Z7357 u28 28) u77 77),(R u80 Z797 80),(R u80 Z797 80)⟩,Z1963,Z3351,Z5270⟩,⟨⟨Z1076,(R Z7781 u95 95),Z1076,Z1076⟩,(R (R u107 (R Z2239 u75 75) 107) u108 108),Z3615,(R (R Z5508 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z5776,(R u65 Z64 65),(R u65 Z64 65)⟩,(R u84 Z1440 84),(R (R Z2744 u54 54) u61 61),(R (R Z4251 u63 63) u127 127)⟩,⟨⟨Z470,(R Z6840 u28 28),Z470,Z470⟩,(R u107 Z1805 107),(R u121 Z2963 121),Z4883⟩,⟨⟨Z882,(R Z7591 u28 28),Z882,Z882⟩,(R u7 Z1996 7),Z3417,Z5353⟩,⟨(R u7 Z1139 7),(R Z2267 u43 43),Z3671,Z5582⟩⟩,⟨⟨⟨(R Z165 u20 20),(R (R Z5834 u63 63) u127 127),(R Z165 u20 20),(R Z165 u20 20)⟩,Z1659,(R u126 Z2816 126),Z4651⟩,⟨⟨Z490,Z6877,Z490,Z490⟩,(R u116 Z1850 116),(R u121 Z3059 121),(R (R Z4965 u63 63) u127 127)⟩,⟨⟨Z909,(R Z7678 u108 108),Z909,Z909⟩,(R (R Z2078 u72 72) u103 103),Z3458,Z5415⟩,⟨(R u57 Z1239 57),(R u57 Z2512 57),Z3756,Z5656⟩⟩,⟨⟨⟨Z292,(R (R Z5856 u63 63) u127 127),Z292,Z292⟩,Z1718,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4774⟩,⟨⟨(R Z621 u15 15),(R Z7008 u95 95),(R Z621 u15 15),(R Z621 u15 15)⟩,(R (R Z1920 u69 69) u103 103),(R u126 Z3302 126),Z5203⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z7744 u28 28) u108 108),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,Z2138,Z3534,Z5468⟩,⟨Z1296,(R u116 Z2589 116),Z3806,(R (R Z5701 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z5746 u63 63) u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,Z1423,(R u116 Z2706 116),Z3876⟩,⟨⟨(R (R Z436 u75 75) u77 77),(R (R Z6588 u95 95) u108 108),(R (R Z436 u75 75) u77 77),(R (R Z436 u75 75) u77 77)⟩,Z1759,(R (R u57 Z2948 57) u61 61),Z4843⟩,⟨⟨(R u1 Z817 1),(R Z7526 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,(R Z1972 u110 110),Z3357,(R (R Z5276 u63 63) u127 127)⟩,⟨⟨Z1088,Z7798,Z1088,Z1088⟩,Z2254,Z3620,(R (R Z5531 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5781,(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R Z1472 u30 30) u61 61),Z2767,(R (R Z4367 u63 63) u127 127)⟩,⟨⟨Z478,(R Z6848 u95 95),Z478,Z478⟩,Z1820,(R u62 (R u57 Z2971 57) 62),(R (R Z4888 u63 63) u127 127)⟩,⟨⟨(R u84 Z892 84),(R Z7596 u28 28),(R u84 Z892 84),(R u84 Z892 84)⟩,Z2042,Z3425,(R (R Z5372 u63 63) u127 127)⟩,⟨(R u7 Z1149 7),(R (R Z2342 u110 110) u111 111),Z3696,(R (R Z5597 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u84 Z187 84),Z5838,(R u84 Z187 84),(R u84 Z187 84)⟩,(R u1 Z1675 1),Z2826,Z4683⟩,⟨⟨(R (R Z515 u15 15) u43 43),Z6888,(R (R Z515 u15 15) u43 43),(R (R Z515 u15 15) u43 43)⟩,Z1857,(R (R (R Z3093 u28 28) u52 52) u64 64),Z4995⟩,⟨⟨(R Z938 u20 20),(R Z7697 u95 95),(R Z938 u20 20),(R Z938 u20 20)⟩,Z2083,Z3495,Z5431⟩,⟨(R u57 Z1248 57),(R u121 Z2538 121),Z3763,(R (R Z5662 u63 63) u127 127)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5862 u63 63) u127 127),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,Z1729,(R u116 Z2910 116),Z4789⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z7130 u28 28),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,Z1924,(R u126 Z3306 126),Z5217⟩,⟨⟨(R u84 Z1017 84),(R (R Z7755 u28 28) u108 108),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R Z2157 u46 46),Z3563,(R (R Z5487 u63 63) u127 127)⟩,⟨(R (R Z1314 u28 28) u30 30),Z2632,Z3829,(R (R Z5707 u63 63) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17257 ok17257)
