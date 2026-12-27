import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s31488 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1117010364392734806) (lf 155653) (lf 155653)) (node (lf 7181017131) (lf 1053962171115716652) (lf 7181017131) (lf 7181017131)) (node (lf 13893198023) (lf 16644784248) (lf 13893198023) (lf 13893198023)) (node (lf 2039929) (lf 828759097586614280) (lf 2039929) (lf 2039929))) (node (node (lf 17985536013) (lf 963853888912834584) (lf 17985536013) (lf 17985536013)) (node (lf 12148170899) (lf 1035947773143072820) (lf 12148170899) (lf 12148170899)) (node (lf 136354475983000) (lf 1080989263351119972) (lf 136354475983000) (lf 136354475983000)) (node (lf 3178785) (lf 855785094202769428) (lf 3178785) (lf 3178785))) (node (node (lf 1252047979033067543) (lf 1053941279321047092) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 11584834533905444192282) (lf 1053942376819408950) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 16577847527) (lf 1130494776270176282) (lf 16577847527) (lf 16577847527)) (node (lf 3408231) (lf 7674728328156437577760) (lf 3408231) (lf 3408231))) (node (node (lf 123708011454617) (lf 125354795581540) (lf 123708011454617) (lf 123708011454617)) (node (lf 125907571875973) (lf 128655746220096) (lf 125907571875973) (lf 125907571875973)) (node (lf 131957436235982) (lf 134702926594110) (lf 131957436235982) (lf 131957436235982)) (node (lf 131951865454704) (lf 936857586492899398) (lf 131951865454704) (lf 131951865454704)))) (node (node (node (lf 1335443) (lf 1117018061242564708) (lf 1335443) (lf 1335443)) (node (lf 130304007577771) (lf 1053936879261270060) (lf 130304007577771) (lf 130304007577771)) (node (lf 132506252353681) (lf 15436071014) (lf 132506252353681) (lf 132506252353681)) (node (lf 2007277) (lf 7674701293364533772296) (lf 2007277) (lf 2007277))) (node (node (lf 9731940489) (lf 8486403077401597247512) (lf 9731940489) (lf 9731940489)) (node (lf 9002857884217955877012) (lf 1053942375476838454) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 192422991355990) (lf 1130488177992351752) (lf 192422991355990) (lf 192422991355990)) (node (lf 3522871) (lf 7305631311597431685142) (lf 3522871) (lf 3522871))) (node (node (lf 1261021641035644936) (lf 105563585773626) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 8523341879) (lf 123158724673594) (lf 8523341879) (lf 8523341879)) (node (lf 1974501) (lf 1103473179177041956) (lf 1974501) (lf 1974501)) (node (lf 3539315) (lf 7674737337554715590692) (lf 3539315) (lf 3539315))) (node (node (lf 8338730055520019054755) (lf 810742499382820908) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127008023060679) (lf 8634103152771341254720) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507057660081) (lf 1103496270666399806) (lf 132507057660081) (lf 132507057660081)) (lf 1026919680147488820))) (node (node (node (lf 11074084997) (lf 10470227992) (lf 11074084997) (lf 11074084997)) (node (lf 909361) (lf 12080070708) (lf 909361) (lf 909361)) (node (lf 680005) (lf 128657894621290) (lf 680005) (lf 680005)) (node (lf 3162371) (lf 828755799320117260) (lf 3162371) (lf 3162371))) (node (node (lf 3422740499) (lf 963853891597418520) (lf 3422740499) (lf 3422740499)) (node (lf 105015642742935) (lf 8486403093894271664182) (lf 105015642742935) (lf 105015642742935)) (node (lf 1859683) (lf 1103512759717183496) (lf 1859683) (lf 1859683)) (node (lf 3260743) (lf 1071957876451164182) (lf 3260743) (lf 3260743))) (node (node (lf 6789122479188201341064) (lf 105563586281536) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115691323553) (lf 15034171450) (lf 106115691323553) (lf 106115691323553)) (node (lf 131407411962059) (lf 1103489671985922086) (lf 131407411962059) (lf 131407411962059)) (node (lf 3473791) (lf 8781505954281794551846) (lf 3473791) (lf 3473791))) (node (node (lf 15369412773) (lf 1026915279751823404) (lf 15369412773) (lf 15369412773)) (node (lf 13490512069) (lf 15034024008) (lf 13490512069) (lf 13490512069)) (node (lf 2056439) (lf 5534689829625983565832) (lf 2056439) (lf 2056439)) (lf 1105978))) (node (node (node (lf 145140366778372) (lf 9150359763266782461976) (lf 145140366778372) (lf 145140366778372)) (node (lf 106114751766673) (lf 9150449850652492824628) (lf 106114751766673) (lf 106114751766673)) (node (lf 14430036119) (lf 125359358984292) (lf 14430036119) (lf 14430036119)) (node (lf 3326217) (lf 7674566191972782178324) (lf 3326217) (lf 3326217))) (node (node (lf 99516339626131) (lf 900814493943660588) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622839) (lf 1026940574022533174) (lf 16711622839) (lf 16711622839)) (node (lf 195719848542244) (lf 138001058529300) (lf 195719848542244) (lf 195719848542244)) (node (lf 3490133) (lf 828753601639006240) (lf 3490133) (lf 3490133))) (node (node (lf 720662262378037388) (lf 1278078) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 13356277955) (lf 1080990361923141690) (lf 13356277955) (lf 13356277955)) (node (lf 62129856929895) (lf 1130525563669954602) (lf 62129856929895) (lf 62129856929895)) (node (lf 1080947482781679640) (lf 7305766433879904206896) (lf 1080947482781679640) (lf 1080947482781679640))) (node (node (lf 11879637129) (lf 1008916279237083180) (lf 11879637129) (lf 11879637129)) (node (lf 1663051) (lf 1035937873914544200) (lf 1663051) (lf 1663051)) (node (lf 8121147495) (lf 6493974564656153624584) (lf 8121147495) (lf 8121147495)) (lf 1080973870792310856)))) (node (node (node (node (lf 1106053) (lf 128657491320938) (lf 1106053) (lf 1106053)) (node (lf 94569476931722) (lf 1080987067414872108) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040714439) (lf 15705309290) (lf 16040714439) (lf 16040714439)) (node (lf 3080313) (lf 7453277314084833198088) (lf 3080313) (lf 3080313))) (node (node (lf 95118293049477) (lf 1080947480969297944) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482805) (lf 8855473082258443518004) (lf 1482805) (lf 1482805)) (node (lf 122610245066955) (lf 1053968765098475622) (lf 122610245066955) (lf 122610245066955)) (node (lf 3309861) (lf 936849887495585812) (lf 3309861) (lf 3309861))) (node (node (lf 118209782145171) (lf 100066027585590) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685058221) (lf 900825483422728250) (lf 12685058221) (lf 12685058221)) (node (lf 15503777959) (lf 138001058578458) (lf 15503777959) (lf 15503777959)) (node (lf 3391851) (lf 828753601907441700) (lf 3391851) (lf 3391851))) (node (node (lf 1008911880453062808) (lf 1117021360918298730) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1026930679425286276) (lf 8634040102376557953088) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 202317723713616) (lf 138001998348358) (lf 202317723713616) (lf 202317723713616)) (node (lf 94567328596012) (lf 7305793463174249873470) (lf 94567328596012) (lf 94567328596012)))) (node (node (node (lf 1089541) (lf 126452897923174) (lf 1089541) (lf 1089541)) (node (lf 97318390243469) (lf 819754092120686644) (lf 97318390243469) (lf 97318390243469)) (node (lf 1080987069898670224) (lf 136355548954736) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 69826438225983) (lf 8191237149027105013768) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 10805715081) (lf 14630977560) (lf 10805715081) (lf 10805715081)) (node (lf 65424633159703) (lf 7379562420672666271798) (lf 65424633159703) (lf 65424633159703)) (node (lf 122610245099727) (lf 1130496974085505032) (lf 122610245099727) (lf 122610245099727)) (node (lf 3473723) (lf 7231871356900223533078) (lf 3473723) (lf 3473723))) (node (node (lf 10268893333) (lf 14631010362) (lf 10268893333) (lf 10268893333)) (node (lf 12886466742) (lf 1785914) (lf 12886466742) (lf 12886466742)) (node (lf 1974473) (lf 1130500274499485732) (lf 1974473) (lf 1974473)) (node (lf 3424633) (lf 828759099599880230) (lf 3424633) (lf 3424633))) (node (node (lf 55528357404677) (lf 100067101294636) (lf 55528357404677) (lf 55528357404677)) (node (lf 7896134315035445444742) (lf 8634112159970596012096) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 9445818464107209818288) (lf 1103490773510832196) (lf 9445818464107209818288) (lf 9445818464107209818288)) (lf 100064618299446))) (node (node (node (lf 13221601413) (lf 1035913686403563544) (lf 13221601413) (lf 13221601413)) (node (lf 516135) (lf 1035926877187293236) (lf 516135) (lf 516135)) (node (lf 1761367) (lf 1080989269525135460) (lf 1761367) (lf 1761367)) (node (lf 3293443) (lf 1071957875780075532) (lf 3293443) (lf 3293443))) (node (node (lf 14161191059) (lf 8855464059666025971736) (lf 14161191059) (lf 14161191059)) (node (lf 9076653869361651925142) (lf 14631223350) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 15504023779) (lf 1103473177566429196) (lf 15504023779) (lf 15504023779)) (node (lf 3490121) (lf 8781532967083465801750) (lf 3490121) (lf 3490121))) (node (node (lf 120407060603027) (lf 123158725361736) (lf 120407060603027) (lf 120407060603027)) (node (lf 141300197630113) (lf 14630764602) (lf 141300197630113) (lf 141300197630113)) (node (lf 9224444023324234498218) (lf 1103496269055787046) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 774702707851493400) (lf 7674737338654227218470) (lf 774702707851493400) (lf 774702707851493400))) (node (node (lf 125906229436549) (lf 1116987273641410604) (lf 125906229436549) (lf 125906229436549)) (node (lf 14027399367) (lf 131954818023496) (lf 14027399367) (lf 14027399367)) (node (lf 2056419) (lf 7231790284410349322248) (lf 2056419) (lf 2056419)) (lf 136348770959418))) (node (node (node (lf 13490004101) (lf 8855247886883911794712) (lf 13490004101) (lf 13490004101)) (node (lf 16174686353) (lf 8486403092794760036404) (lf 16174686353) (lf 16174686353)) (node (lf 15101255881) (lf 1080992568462671978) (lf 15101255881) (lf 15101255881)) (node (lf 3260685) (lf 7674584206371291693076) (lf 3260685) (lf 3260685))) (node (node (lf 99516339626117) (lf 1080958479038808108) (lf 99516339626117) (lf 99516339626117)) (node (lf 12416622745) (lf 1080987068085960758) (lf 12416622745) (lf 12416622745)) (node (lf 15906676963) (lf 1130494776001740822) (lf 15906676963) (lf 15906676963)) (node (lf 3211615) (lf 7674593220167616217120) (lf 3211615) (lf 3211615))) (node (node (lf 846764701413179532) (lf 1080981568782991446) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 13624729795) (lf 1117021358502264890) (lf 13624729795) (lf 13624729795)) (node (lf 7584211047) (lf 1103486374122078256) (lf 7584211047) (lf 7584211047)) (node (lf 94568470110252) (lf 8191237171017337569328) (lf 94568470110252) (lf 94568470110252))) (node (node (lf 1368201) (lf 14631141420) (lf 1368201) (lf 1368201)) (node (lf 129206509461699) (lf 14631485526) (lf 129206509461699) (lf 129206509461699)) (node (lf 8523800663) (lf 7674566185375712411656) (lf 8523800663) (lf 8523800663)) (lf 1785995)))) (node (node (node (node (lf 1597573) (lf 125359359058020) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 8855464070661142249516) (lf 1417261) (lf 1417261)) (node (lf 22549241928) (lf 126459138850916) (lf 22549241928) (lf 22549241928)) (node (lf 2056427) (lf 882806691161735176) (lf 2056427) (lf 2056427))) (node (node (lf 774704907479523466) (lf 981890282084106264) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 169328347742228) (lf 1116991672091082804) (lf 169328347742228) (lf 169328347742228)) (node (lf 1126021967331868874) (lf 9150666053121420951658) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3375413) (lf 7305793440084505690132) (lf 3375413) (lf 3375413))) (node (node (lf 963870386017198214) (lf 963870386285101110) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 35738356244535) (lf 123158187737146) (lf 35738356244535) (lf 35738356244535)) (node (lf 16175128805) (lf 1130525562596212762) (lf 16175128805) (lf 16175128805)) (node (lf 3375473) (lf 7010555471708161441828) (lf 3375473) (lf 3375473))) (node (node (lf 2885984291) (lf 136349911859320) (lf 2885984291) (lf 2885984291)) (node (lf 47833655337027) (lf 1080983770222166080) (lf 47833655337027) (lf 47833655337027)) (node (lf 16175194349) (lf 134705074077790) (lf 16175194349) (lf 16175194349)) (node (lf 1026915282100977708) (lf 7674737351848366751806) (lf 1026915282100977708) (lf 1026915282100977708)))) (node (node (node (lf 4630585349) (lf 136348502573176) (lf 4630585349) (lf 4630585349)) (node (lf 8707709976289488486564) (lf 981884786404933684) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 712787) (lf 119861129756758) (lf 712787) (lf 712787)) (node (lf 1720444884026638398) (lf 6493920523659648335884) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 14027071633) (lf 128653061865496) (lf 14027071633) (lf 14027071633)) (node (lf 11437512784544503480342) (lf 1008911881861595190) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 15101321425) (lf 138001058430984) (lf 15101321425) (lf 15101321425)) (node (lf 3408193) (lf 828759098526138390) (lf 3408193) (lf 3408193))) (node (node (lf 10268893321) (lf 131951865233466) (lf 10268893321) (lf 10268893321)) (node (lf 175926223028272) (lf 15704342586) (lf 175926223028272) (lf 175926223028272)) (node (lf 61030076604459) (lf 1103490771363348516) (lf 61030076604459) (lf 61030076604459)) (node (lf 3539321) (lf 882806693175001126) (lf 3539321) (lf 3539321))) (node (node (lf 12148056227) (lf 9150404810258172526636) (lf 12148056227) (lf 12148056227)) (node (lf 8486466157489704943750) (lf 8855491103254022799424) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 811059) (lf 1103496271203270726) (lf 811059) (lf 811059)) (lf 119858982346806))) (node (node (node (lf 7231862348606289805445) (lf 85772108546072) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4362477613) (lf 7379562419573154644020) (lf 4362477613) (lf 4362477613)) (node (lf 12618104419007622332438) (lf 126458467958886) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 3514795) (lf 828744804740546580) (lf 3514795) (lf 3514795))) (node (node (lf 12013756563) (lf 9150620972045170425880) (lf 12013756563) (lf 12013756563)) (node (lf 106115288719541) (lf 128655075131446) (lf 106115288719541) (lf 106115288719541)) (node (lf 15772475619) (lf 1130500272888872972) (lf 15772475619) (lf 15772475619)) (node (lf 3342667) (lf 855785094605422618) (lf 3342667) (lf 3342667))) (node (node (lf 88521223397525) (lf 109961632792648) (lf 88521223397525) (lf 88521223397525)) (node (lf 9445602264933595480224) (lf 136354475212858) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16175177963) (lf 1103512761730449446) (lf 16175177963) (lf 16175177963)) (node (lf 900803497418096664) (lf 7231979454286396899370) (lf 900803497418096664) (lf 900803497418096664))) (node (node (lf 12282290339) (lf 981890283426283564) (lf 12282290339) (lf 12282290339)) (node (lf 14027399365) (lf 1026940575230492744) (lf 14027399365) (lf 14027399365)) (node (lf 1859763) (lf 8781316786604770230280) (lf 1859763) (lf 1859763)) (lf 13422878792))) (node (node (node (lf 1155211) (lf 7084369463003828371480) (lf 1155211) (lf 1155211)) (node (lf 3691421747) (lf 15033860148) (lf 3691421747) (lf 3691421747)) (node (lf 14430052505) (lf 136354475262072) (lf 14430052505) (lf 14430052505)) (node (lf 3227927) (lf 7674593213570546450452) (lf 3227927) (lf 3227927))) (node (node (lf 810731505810817156) (lf 98966515957812) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 16711688377) (lf 8855464076158700388406) (lf 16711688377) (lf 16711688377)) (node (lf 15369543845) (lf 134702523662358) (lf 15369543845) (lf 15369543845)) (node (lf 3514795) (lf 855785095008075808) (lf 3514795) (lf 3514795))) (node (node (lf 19327877153) (lf 136354072854648) (lf 19327877153) (lf 19327877153)) (node (lf 15235375299) (lf 136347898544186) (lf 15235375299) (lf 15235375299)) (node (lf 8523735147) (lf 1130512369932877872) (lf 8523735147) (lf 8523735147)) (node (lf 10470121530) (lf 909831590682116158) (lf 10470121530) (lf 10470121530))) (node (node (lf 1515685) (lf 128654404042796) (lf 1515685) (lf 1515685)) (node (lf 1053955576127045770) (lf 128657222615126) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 7986667575) (lf 828753600028393480) (lf 7986667575) (lf 7986667575)) (lf 15436144742)))) (node (node (node (node (lf 1597575) (lf 1035953267681312868) (lf 1597575) (lf 1597575)) (node (lf 26941055082509) (lf 9150620983040286703660) (lf 26941055082509) (lf 26941055082509)) (node (lf 123709085573321) (lf 15301853284) (lf 123709085573321) (lf 123709085573321)) (node (lf 2056381) (lf 999900281473581064) (lf 2056381) (lf 2056381))) (node (node (lf 1695889) (lf 8855301930079440338968) (lf 1695889) (lf 1695889)) (node (lf 103915996881045) (lf 963870381587251254) (lf 103915996881045) (lf 103915996881045)) (node (lf 9224371956382669815962) (lf 1130480481410842632) (lf 9224371956382669815962) (lf 9224371956382669815962)) (node (lf 3522869) (lf 8191246162823429537812) (lf 3522869) (lf 3522869))) (node (node (lf 13745439023113) (lf 1035927980323160118) (lf 13745439023113) (lf 13745439023113)) (node (lf 8523358271) (lf 1080969471201902650) (lf 8523358271) (lf 8523358271)) (node (lf 16175128777) (lf 1103478676466827296) (lf 16175128777) (lf 16175128777)) (node (lf 3482023) (lf 7231979450987862016036) (lf 3482023) (lf 3482023))) (node (node (lf 15235063971) (lf 98967589650476) (lf 15235063971) (lf 15235063971)) (node (lf 1468229559387750471) (lf 1080987068757049408) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 16175194321) (lf 1103489673596534846) (lf 16175194321) (lf 16175194321)) (lf 900818890580885556))) (node (node (node (lf 4630683653) (lf 819740904289386520) (lf 4630683653) (lf 4630683653)) (node (lf 8707709976289488437388) (lf 9150404814656219037748) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 14430134419) (lf 1026938371241181270) (lf 14430134419) (lf 14430134419)) (node (lf 17248952545) (lf 7010501415318493364236) (lf 17248952545) (lf 17248952545))) (node (node (lf 1543675923) (lf 8412679151501408124952) (lf 1543675923) (lf 1543675923)) (node (lf 135802505339063) (lf 8855301946572114755638) (lf 135802505339063) (lf 135802505339063)) (node (lf 17248821457) (lf 1103490769484300296) (lf 17248821457) (lf 17248821457)) (node (lf 3547567) (lf 891813891356016662) (lf 3547567) (lf 3547567))) (node (node (lf 10268876937) (lf 963875883843240000) (lf 10268876937) (lf 10268876937)) (node (lf 106115691421873) (lf 119861129429050) (lf 106115691421873) (lf 106115691421873)) (node (lf 131407546245347) (lf 134702523793446) (lf 131407546245347) (lf 131407546245347)) (node (lf 3359103) (lf 999900283486847014) (lf 3359103) (lf 3359103))) (node (node (lf 12148121765) (lf 11543199788) (lf 12148121765) (lf 12148121765)) (node (lf 44535120453641) (lf 1080969472141819968) (lf 44535120453641) (lf 44535120453641)) (node (lf 2056437) (lf 1130525566220091472) (lf 2056437) (lf 2056437)) (lf 1080963975187660854))) (node (node (node (lf 1630343) (lf 7895981166252251250712) (lf 1630343) (lf 1630343)) (node (lf 1369155863667154988) (lf 8412580087702768582708) (lf 1369155863667154988) (lf 1369155863667154988)) (node (lf 14967038151) (lf 131956026097776) (lf 14967038151) (lf 14967038151)) (node (lf 3211529) (lf 6125039689778361270292) (lf 3211529) (lf 3211529))) (node (node (lf 1677893637) (lf 1080947481909264408) (lf 1677893637) (lf 1677893637)) (node (lf 12953526455) (lf 8412679167994082541622) (lf 12953526455) (lf 12953526455)) (node (lf 15772442787) (lf 1103473178103300116) (lf 15772442787) (lf 15772442787)) (node (lf 3260753) (lf 828752502127362080) (lf 3260753) (lf 3260753))) (node (node (lf 88521223348365) (lf 15436316774) (lf 88521223348365) (lf 88521223348365)) (node (lf 4765294659) (lf 1080989262411497530) (lf 4765294659) (lf 4765294659)) (node (lf 16175177901) (lf 1130507971483648042) (lf 16175177901) (lf 16175177901)) (node (lf 1026904287253135384) (lf 891813893100847152) (lf 1026904287253135384) (lf 1026904287253135384))) (node (node (lf 12416508069) (lf 8855301941074556616748) (lf 12416508069) (lf 12416508069)) (node (lf 13490495625) (lf 8634103157169387765832) (lf 13490495625) (lf 13490495625)) (node (lf 2007269) (lf 7231799291609604079624) (lf 2007269) (lf 2007269)) (lf 123158725189704))) (node (node (node (lf 1155085) (lf 9150404799263056248856) (lf 1155085) (lf 1155085)) (node (lf 3691405347) (lf 131953475846196) (lf 3691405347) (lf 3691405347)) (node (lf 16711950489) (lf 8855491123045232099428) (lf 16711950489) (lf 16711950489)) (node (lf 3162395) (lf 828759098391920660) (lf 3162395) (lf 3162395))) (node (node (lf 30238247673875) (lf 963869286773473332) (lf 30238247673875) (lf 30238247673875)) (node (lf 1414164371814629418) (lf 9150620988537844842550) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 13208400242012121219142) (lf 1103496267982045206) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3457381) (lf 999900283084193824) (lf 3457381) (lf 3457381))) (node (node (lf 106113677893777) (lf 131956428996720) (lf 106113677893777) (lf 106113677893777)) (node (lf 6778560579) (lf 14631305280) (lf 6778560579) (lf 6778560579)) (node (lf 131407411994831) (lf 1103503966308384816) (lf 131407411994831) (lf 131407411994831)) (node (lf 117658214260822) (lf 891820490707484740) (lf 117658214260822) (lf 117658214260822))) (node (node (lf 1515657) (lf 8412679162496524402732) (lf 1515657) (lf 1515657)) (node (lf 14027448523) (lf 15302606948) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 7453232278088559411208) (lf 16577781975) (lf 16577781975)) (lf 16644104312))))) (node (node (node (node (node (lf 548869) (lf 117656804900950) (lf 548869) (lf 548869)) (node (lf 58827831877675) (lf 1080983768879988780) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966972619) (lf 1785982) (lf 14966972619) (lf 14966972619)) (node (lf 25233924214) (lf 7010555456314998652936) (lf 25233924214) (lf 25233924214))) (node (node (lf 86321394720901) (lf 119856968450072) (lf 86321394720901) (lf 86321394720901)) (node (lf 12282388643) (lf 1080983769416859700) (lf 12282388643) (lf 12282388643)) (node (lf 136353804779672) (lf 1117018060370149476) (lf 136353804779672) (lf 136353804779672)) (node (lf 3211553) (lf 882806691967041556) (lf 3211553) (lf 3211553))) (node (node (lf 1252047979033059346) (lf 1080962877085319220) (lf 1252047979033059346) (lf 1252047979033059346)) (node (lf 12953559221) (lf 9150666024534118629430) (lf 12953559221) (lf 12953559221)) (node (lf 16040911047) (lf 1130496975293464602) (lf 16040911047) (lf 16040911047)) (node (lf 3424615) (lf 8191237162221244547104) (lf 3424615) (lf 3424615))) (node (node (lf 123708011454609) (lf 1080990364876013670) (lf 123708011454609) (lf 123708011454609)) (node (lf 125357748953282) (lf 131954281152576) (lf 125357748953282) (lf 125357748953282)) (node (lf 131407344877774) (lf 138001461477438) (lf 131407344877774) (lf 131407344877774)) (node (lf 136349911933048) (lf 999907981276201030) (lf 136349911933048) (lf 136349911933048)))) (node (node (node (lf 1597587) (lf 125353386295396) (lf 1597587) (lf 1597587)) (node (lf 103915460059301) (lf 9150666019036560490540) (lf 103915460059301) (lf 103915460059301)) (node (lf 1080987069898670280) (lf 131957099724906) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 2007229) (lf 8781505937789120135176) (lf 2007229) (lf 2007229))) (node (node (lf 10805715085) (lf 8633977029991542095896) (lf 10805715085) (lf 10805715085)) (node (lf 9002857885867424645268) (lf 1080963973643714614) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 123710025195735) (lf 1130493675550572552) (lf 123710025195735) (lf 123710025195735)) (node (lf 3359035) (lf 6125057705276382412822) (lf 3359035) (lf 3359035))) (node (node (lf 88520954929301) (lf 109961632350266) (lf 88520954929301) (lf 88520954929301)) (node (lf 12886466742) (lf 1035937872303685690) (lf 12886466742) (lf 12886466742)) (node (lf 2040037) (lf 1130494776941264932) (lf 2040037) (lf 2040037)) (node (lf 3252619) (lf 8191246171619522560036) (lf 3252619) (lf 3252619))) (node (node (lf 1351717) (lf 819749694074175532) (lf 1351717) (lf 1351717)) (node (lf 118211393151171) (lf 8855464081656258527296) (lf 118211393151171) (lf 118211393151171)) (node (lf 17248952529) (lf 1130517868430622782) (lf 17248952529) (lf 17248952529)) (lf 1035926879402246196))) (node (node (node (lf 13221568645) (lf 963856092365504536) (lf 13221568645) (lf 13221568645)) (node (lf 352295) (lf 119858847498292) (lf 352295) (lf 352295)) (node (lf 679957) (lf 131956429504624) (lf 679957) (lf 679957)) (node (lf 3195139) (lf 828759097855049740) (lf 3195139) (lf 3195139))) (node (node (lf 10134659219) (lf 123159933288472) (lf 10134659219) (lf 10134659219)) (node (lf 135802505322647) (lf 8633977046484216512566) (lf 135802505322647) (lf 135802505322647)) (node (lf 6913040483) (lf 1130484879725854732) (lf 6913040483) (lf 6913040483)) (node (lf 3293511) (lf 7305793441184017317910) (lf 3293511) (lf 3293511))) (node (node (lf 1269787) (lf 13423050824) (lf 1269787) (lf 1269787)) (node (lf 141300197744801) (lf 125358956118074) (lf 141300197744801) (lf 141300197744801)) (node (lf 131407411962027) (lf 1103490771497566246) (lf 131407411962027) (lf 131407411962027)) (node (lf 3539327) (lf 7305793449980110340134) (lf 3539327) (lf 3539327))) (node (node (lf 15369281669) (lf 1035922479140782124) (lf 15369281669) (lf 15369281669)) (node (lf 13490512069) (lf 125357748158536) (lf 13490512069) (lf 13490512069)) (node (lf 2023651) (lf 6124985639985762959368) (lf 2023651) (lf 2023651)) (lf 117656804573242))) (node (node (node (lf 1188989885655097348) (lf 774702707247513624) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 132504104607917) (lf 864790092957876276) (lf 132504104607917) (lf 132504104607917)) (node (lf 16577650839) (lf 1053968771675144294) (lf 16577650839) (lf 16577650839)) (node (lf 3178765) (lf 6272631656766815633428) (lf 3178765) (lf 3178765))) (node (node (lf 86321931657349) (lf 11544002604) (lf 86321931657349) (lf 86321931657349)) (node (lf 12953526453) (lf 1053962171786805302) (lf 12953526453) (lf 12953526453)) (node (lf 1603336999258325028) (lf 1130488178931875862) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3539285) (lf 7231871362397781671968) (lf 3539285) (lf 3539285))) (node (node (lf 846764701413228692) (lf 123159664885846) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 13624713411) (lf 1117019159478976570) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574827) (lf 1130534359763107882) (lf 69826572574827) (lf 69826572574827)) (node (lf 1116976279532273688) (lf 8781505959779352690736) (lf 1116976279532273688) (lf 1116976279532273688))) (node (node (lf 1450151) (lf 8486403088396713525292) (lf 1450151) (lf 1450151)) (node (lf 22146539586) (lf 8855491107652069310536) (lf 22146539586) (lf 22146539586)) (node (lf 8121147479) (lf 828750301493461000) (lf 8121147479) (lf 8121147479)) (lf 1117002667811340360)))) (node (node (node (node (lf 1138821) (lf 136354072715384) (lf 1138821) (lf 1138821)) (node (lf 128654404575370) (lf 123156846067756) (lf 128654404575370) (lf 128654404575370)) (node (lf 16040845519) (lf 16107962480) (lf 16040845519) (lf 16040845519)) (node (lf 2040055) (lf 7674638242969750470664) (lf 2040055) (lf 2040055))) (node (node (lf 6346382602072256233604) (lf 1116976278525132824) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 169328347856932) (lf 1035926878798266420) (lf 169328347856932) (lf 169328347856932)) (node (lf 122610245066907) (lf 9150666050922397696102) (lf 122610245066907) (lf 122610245066907)) (node (lf 3391789) (lf 999900282278887444) (lf 3391789) (lf 3391789))) (node (node (lf 819738705199775878) (lf 864791194482769974) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685058205) (lf 12885426234) (lf 12685058205) (lf 12685058205)) (node (lf 131407143526599) (lf 1130507970409906202) (lf 131407143526599) (lf 131407143526599)) (node (lf 3441003) (lf 7305658340891777351716) (lf 3441003) (lf 3441003))) (node (node (lf 1008911880453030032) (lf 128653330464874) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 125357547602052) (lf 963875881829974080) (lf 125357547602052) (lf 125357547602052)) (node (lf 202317723713584) (lf 138002266783818) (lf 202317723713584) (lf 202317723713584)) (node (lf 900814492802809900) (lf 7453367415764194721854) (lf 900814492802809900) (lf 900814492802809900)))) (node (node (node (lf 872488965) (lf 1117021359777448042) (lf 872488965) (lf 872488965)) (node (lf 130304007577765) (lf 7084369478396991160372) (lf 130304007577765) (lf 130304007577765)) (node (lf 8855446076609906933904) (lf 16107159664) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1720444884563640414) (lf 8191246156226359771144) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 11879456905) (lf 15033630744) (lf 11879456905) (lf 11879456905)) (node (lf 11437260579116744491030) (lf 105565330604086) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 123160269373646) (lf 1103478674856214536) (lf 123160269373646) (lf 123160269373646)) (node (lf 3522875) (lf 7305658333195195957270) (lf 3522875) (lf 3522875))) (node (node (lf 88520954929289) (lf 15033663546) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564854) (lf 1835066) (lf 1564854) (lf 1564854)) (node (lf 2040009) (lf 134702523777060) (lf 2040009) (lf 2040009)) (node (lf 3449251) (lf 7010555472807673069606) (lf 3449251) (lf 3449251))) (node (node (lf 55528894275589) (lf 8486322023603420708908) (lf 55528894275589) (lf 55528894275589)) (node (lf 8486430125394151096454) (lf 8855473088855513284672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 974947) (lf 1103496271069052996) (lf 974947) (lf 974947)) (lf 900819990092513334))) (node (node (node (lf 11074183301) (lf 1053928084913078296) (lf 11074183301) (lf 11074183301)) (node (lf 909351) (lf 1080962874132086836) (lf 909351) (lf 909351)) (node (lf 52232641372183) (lf 125358956331108) (lf 52232641372183) (lf 52232641372183)) (node (lf 3326211) (lf 7231979437793722482700) (lf 3326211) (lf 3326211))) (node (node (lf 10403111059) (lf 9150611964845915668504) (lf 10403111059) (lf 10403111059)) (node (lf 9076626847213796245654) (lf 15033876534) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 15772459235) (lf 1130494775330652172) (lf 15772459235) (lf 15772459235)) (node (lf 3162443) (lf 7674737329858134196246) (lf 3162443) (lf 3162443))) (node (node (lf 85772310036618) (lf 1026930676673052744) (lf 85772310036618) (lf 85772310036618)) (node (lf 7121298999747529801888) (lf 125359358771258) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 9224444023324234301610) (lf 1130517866820010022) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 810731504870522904) (lf 8191291208715307974694) (lf 810731504870522904) (lf 810731504870522904))) (node (node (lf 8412526040113556504708) (lf 94566456180780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1646791) (lf 136352864600136) (lf 1646791) (lf 1646791)) (node (lf 2056403) (lf 7305577260705321746440) (lf 2056403) (lf 2056403)) (lf 9060728890))) (node (node (node (lf 10268844169) (lf 9150395792063801491480) (lf 10268844169) (lf 10268844169)) (node (lf 132504104607889) (lf 900818889976905780) (lf 132504104607889) (lf 132504104607889)) (node (lf 16711950551) (lf 128657893867626) (lf 16711950551) (lf 16711950551)) (node (lf 3326221) (lf 828753600833699860) (lf 3326221) (lf 3326221))) (node (node (lf 6641530511650192507012) (lf 1116987276057837612) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622837) (lf 1117015865104990262) (lf 16711622837) (lf 16711622837)) (node (lf 15369789637) (lf 1130496975025029142) (lf 15369789637) (lf 15369789637)) (node (lf 3244383) (lf 8191102054232423186464) (lf 3244383) (lf 3244383))) (node (node (lf 1318945) (lf 1117010365802020950) (lf 1318945) (lf 1318945)) (node (lf 14161600707) (lf 128651317035066) (lf 14161600707) (lf 14161600707)) (node (lf 8523751535) (lf 1130507971886301232) (lf 8523751535) (lf 8523751535)) (node (lf 98966516588596) (lf 7674737344151785357360) (lf 98966516588596) (lf 98966516588596))) (node (node (lf 12416589989) (lf 15033794604) (lf 12416589989) (lf 12416589989)) (node (lf 129207314800843) (lf 15034138710) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523800631) (lf 6493992579054663139336) (lf 8523800631) (lf 8523800631)) (lf 1835143)))) (node (node (node (node (lf 1138823) (lf 126458870685798) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 9150611975841031946284) (lf 26941055131685) (lf 26941055131685)) (node (lf 184725470322760) (lf 128658162139236) (lf 184725470322760) (lf 184725470322760)) (node (lf 2056411) (lf 891813890416492552) (lf 2056411) (lf 2056411))) (node (node (lf 774704907278172292) (lf 1008911879848329240) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 101716973740181) (lf 864791188308705334) (lf 101716973740181) (lf 101716973740181)) (node (lf 1126021967331868826) (lf 1080992561886003306) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3391797) (lf 7674728321559367811092) (lf 3391797) (lf 3391797))) (node (node (lf 963870385950048390) (lf 119858982518838) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362592315) (lf 1026926274868150330) (lf 4362592315) (lf 4362592315)) (node (lf 16711999717) (lf 1130534358689366042) (lf 16711999717) (lf 16711999717)) (node (lf 3408241) (lf 855785095276511268) (lf 3408241) (lf 3408241))) (node (node (lf 3422855203) (lf 810742494819418156) (lf 3422855203) (lf 3422855203)) (node (lf 56630687899719) (lf 1117012567241195584) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192107217) (lf 138003608961118) (lf 132507192107217) (lf 132507192107217)) (node (lf 1053936880133685292) (lf 8191246189211708604484) (lf 1053936880133685292) (lf 1053936880133685292)))) (node (node (node (lf 1409392645) (lf 136348771008632) (lf 1409392645) (lf 1409392645)) (node (lf 8707655931444491223180) (lf 8412535051706494795828) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 680003) (lf 123159664640086) (lf 680003) (lf 680003)) (node (lf 17249018097) (lf 828743704692031500) (lf 17249018097) (lf 17249018097))) (node (node (lf 14027202705) (lf 131951596797976) (lf 14027202705) (lf 14027202705)) (node (lf 105015777091763) (lf 8412580088802280210486) (lf 105015777091763) (lf 105015777091763)) (node (lf 17248821471) (lf 1130507969201946632) (lf 17248821471) (lf 17248821471)) (node (lf 3440961) (lf 7305703369191469744150) (lf 3440961) (lf 3440961))) (node (node (lf 12416393367) (lf 10470015034) (lf 12416393367) (lf 12416393367)) (node (lf 175926223028256) (lf 16107044922) (lf 175926223028256) (lf 175926223028256)) (node (lf 1630363545429098570) (lf 1130496976098770982) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3187075) (lf 891813892429758502) (lf 3187075) (lf 3187075))) (node (node (lf 15369281699) (lf 819749698637578284) (lf 15369281699) (lf 15369281699)) (node (lf 1646665) (lf 9150639008433912496192) (lf 1646665) (lf 1646665)) (node (lf 679987) (lf 1130517868967493702) (lf 679987) (lf 679987)) (lf 119858982379574))) (node (node (node (lf 1122439) (lf 6715389545532692463640) (lf 1122439) (lf 1122439)) (node (lf 7583703085) (lf 105565196386356) (lf 7583703085) (lf 7583703085)) (node (lf 14967038163) (lf 1080992568060018794) (lf 14967038163) (lf 14967038163)) (node (lf 3547567) (lf 7231799298206673846292) (lf 3547567) (lf 3547567))) (node (node (lf 14161240211) (lf 1035911485635477528) (lf 14161240211) (lf 14161240211)) (node (lf 12416639157) (lf 131953610063926) (lf 12416639157) (lf 12416639157)) (node (lf 15504007363) (lf 1130485979774369812) (lf 15504007363) (lf 15504007363)) (node (lf 3178833) (lf 882806692369694746) (lf 3178833) (lf 3178833))) (node (node (lf 88521223397517) (lf 1786012) (lf 88521223397517) (lf 88521223397517)) (node (lf 9445602264933327044768) (lf 15033417786) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 15906726117) (lf 1130534359494672422) (lf 15906726117) (lf 15906726117)) (node (lf 10201653272) (lf 8781505956480817807402) (lf 10201653272) (lf 10201653272))) (node (node (lf 15503646887) (lf 8412580083304722071596) (lf 15503646887) (lf 15503646887)) (node (lf 114912455598217) (lf 1117012567778066504) (lf 114912455598217) (lf 114912455598217)) (node (lf 1728691) (lf 6124994647185017716744) (lf 1728691) (lf 1728691)) (lf 13422911560))) (node (node (node (lf 1269899) (lf 7896026202248525037592) (lf 1269899) (lf 1269899)) (node (lf 3959857203) (lf 125356405981236) (lf 3959857203) (lf 3959857203)) (node (lf 16711868569) (lf 8634112179761805312100) (lf 16711868569) (lf 16711868569)) (node (lf 3277079) (lf 8191102047635353419796) (lf 3277079) (lf 3277079))) (node (node (lf 810733704834072708) (lf 864790094971142196) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 9150449853405433594008) (lf 9150611981338590085174) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 9003074083391570215076) (lf 138001058545686) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3375461) (lf 882806692772347936) (lf 3375461) (lf 3375461))) (node (node (lf 158333969637400) (lf 14631010430) (lf 158333969637400) (lf 158333969637400)) (node (lf 8338874188302428700867) (lf 109964048269376) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 8523735143) (lf 1130514568956166192) (lf 8523735143) (lf 8523735143)) (node (lf 109961632866376) (lf 936853188446388286) (lf 109961632866376) (lf 109961632866376))) (node (node (lf 1351817) (lf 131952938975276) (lf 1351817) (lf 1351817)) (node (lf 1053962173398212746) (lf 131955757547606) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 16712130791) (lf 7010510420318724866056) (lf 16712130791) (lf 16712130791)) (lf 15704580202)))) (node (node (node (node (lf 1204363) (lf 1080989263955099748) (lf 1204363) (lf 1204363)) (node (lf 1351106279510458404) (lf 1035922480751755308) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 132506252353743) (lf 128658296356966) (lf 132506252353743) (lf 132506252353743)) (node (lf 2105589) (lf 1071957875511640072) (lf 2105589) (lf 2105589))) (node (node (lf 1695883) (lf 864774699795087384) (lf 1695883) (lf 1695883)) (node (lf 9002857885867424759972) (lf 119858981716022) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1826911) (lf 1103463281693196296) (lf 1826911) (lf 1826911)) (node (lf 3359031) (lf 6125039690877872898070) (lf 3359031) (lf 3359031))) (node (node (lf 18143619768329) (lf 1053942378832674870) (lf 18143619768329) (lf 18143619768329)) (node (lf 4228341815) (lf 1116998268757737530) (lf 4228341815) (lf 4228341815)) (node (lf 1974503) (lf 134702523744288) (lf 1974503) (lf 1974503)) (node (lf 3359091) (lf 8781505953182282924068) (lf 3359091) (lf 3359091))) (node (node (lf 11476983971) (lf 981883686356418604) (lf 11476983971) (lf 11476983971)) (node (lf 1468229559387742274) (lf 1117015865776078912) (lf 1468229559387742274) (lf 1468229559387742274)) (node (lf 16175194289) (lf 1103490773108179006) (lf 16175194289) (lf 16175194289)) (lf 12080701492))) (node (node (node (lf 4630814725) (lf 85772107989016) (lf 4630814725) (lf 4630814725)) (node (lf 401451) (lf 819754096684089396) (lf 401451) (lf 401451)) (node (lf 14698569923) (lf 1035945570495938646) (lf 14698569923) (lf 14698569923)) (node (lf 17248952513) (lf 828753600296828940) (lf 17248952513) (lf 17248952513))) (node (node (lf 1812111379) (lf 8486466127796380549144) (lf 1812111379) (lf 1812111379)) (node (lf 101717107859607) (lf 9150449851752004452406) (lf 101717107859607) (lf 101717107859607)) (node (lf 15101206689) (lf 1130512367248523272) (lf 15101206689) (lf 15101206689)) (node (lf 3162439) (lf 909828289865531414) (lf 3162439) (lf 3162439))) (node (node (lf 12416393365) (lf 119859653607488) (lf 12416393365) (lf 12416393365)) (node (lf 106115691421857) (lf 123159664312378) (lf 106115691421857) (lf 106115691421857)) (node (lf 131407546245323) (lf 138001058676774) (lf 131407546245323) (lf 131407546245323)) (node (lf 3383707) (lf 1071957877524906022) (lf 3383707) (lf 3383707))) (node (node (lf 11611185285) (lf 963864884029112364) (lf 11611185285) (lf 11611185285)) (node (lf 44535120437257) (lf 1116998269160849472) (lf 44535120437257) (lf 44535120437257)) (node (lf 2007267) (lf 1130534362313244752) (lf 2007267) (lf 2007267)) (lf 1116992772206690358))) (node (node (node (lf 1122313) (lf 8412490000317058220056) (lf 1122313) (lf 1122313)) (node (lf 12953460909) (lf 8486367063997741006900) (lf 12953460909) (lf 12953460909)) (node (lf 16577716439) (lf 1053967672163516516) (lf 16577716439) (lf 16577716439)) (node (lf 3227913) (lf 828750302298767380) (lf 3227913) (lf 3227913))) (node (node (lf 3556974613) (lf 1116976278928293912) (lf 3556974613) (lf 3556974613)) (node (lf 106115288719513) (lf 8486466144289054965814) (lf 106115288719513) (lf 106115288719513)) (node (lf 8634112179769926238370) (lf 1103478675661520916) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3342673) (lf 7231862355198526914592) (lf 3342673) (lf 3342673))) (node (node (lf 103914654638229) (lf 15704752234) (lf 103914654638229) (lf 103914654638229)) (node (lf 5033730115) (lf 1117018059967332410) (lf 5033730115) (lf 5033730115)) (node (lf 15906676909) (lf 1130512369530224682) (lf 15906676909) (lf 15906676909)) (node (lf 1035911486239457304) (lf 936849889374634032) (lf 1035911486239457304) (lf 1035911486239457304))) (node (node (lf 11208532105) (lf 9150449846254446313516) (lf 11208532105) (lf 11208532105)) (node (lf 1712329) (lf 9150611991234194735176) (lf 1712329) (lf 1712329)) (node (lf 2007221) (lf 7305586267904576503816) (lf 2007221) (lf 2007221)) (lf 1026930675263766600))) (node (node (node (lf 147337511018500) (lf 819738703521300504) (lf 147337511018500) (lf 147337511018500)) (node (lf 3691405331) (lf 136351522422836) (lf 3691405331) (lf 3691405331)) (node (lf 16711753881) (lf 9150639028225121796196) (lf 16711753881) (lf 16711753881)) (node (lf 3195163) (lf 7231916391796985692180) (lf 3195163) (lf 3195163))) (node (node (lf 47832447000599) (lf 119858848301108) (lf 47832447000599) (lf 47832447000599)) (node (lf 1414164371814629402) (lf 1035927978309894198) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 13208400242012121219110) (lf 1130517865746268182) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3506533) (lf 1071957877122252832) (lf 3506533) (lf 3506533))) (node (node (lf 123705863938193) (lf 15033663614) (lf 123705863938193) (lf 123705863938193)) (node (lf 6778593349) (lf 15033958464) (lf 6778593349) (lf 6778593349)) (node (lf 131957436268774) (lf 1130525564072607792) (lf 131957436268774) (lf 131957436268774)) (node (lf 15033663623) (lf 936856486981271620) (lf 15033663623) (lf 15033663623))) (node (node (lf 828759099600830600) (lf 963864886713696300) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027448519) (lf 15436824678) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 7674593206973476683784) (lf 16577781943) (lf 16577781943)) (lf 16644137080))))) (node (node (node (node (node (lf 548883) (lf 15034171531) (lf 548883) (lf 548883)) (node (lf 7181131819) (lf 119858311184428) (lf 7181131819) (lf 7181131819)) (node (lf 16040714443) (lf 15302656100) (lf 16040714443) (lf 16040714443)) (node (lf 25233924214) (lf 7231916385199915925512) (lf 25233924214) (lf 25233924214))) (node (node (lf 95117487743109) (lf 1026904284635545624) (lf 95117487743109) (lf 95117487743109)) (node (lf 12282388627) (lf 8855464075059188760628) (lf 12282388627) (lf 12282388627)) (node (lf 1117015867253129368) (lf 8855491124144743727206) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 3244321) (lf 891813891221798932) (lf 3244321) (lf 3244321))) (node (node (lf 100615582834835) (lf 1116991674104348724) (lf 100615582834835) (lf 100615582834835)) (node (lf 12953559213) (lf 1080963974583681078) (lf 12953559213) (lf 12953559213)) (node (lf 16040911015) (lf 1103478676064174106) (lf 16040911015) (lf 16040911015)) (node (lf 3457383) (lf 8781532972581023940640) (lf 3457383) (lf 3457383))) (node (node (lf 864779649611399312) (lf 126454307209318) (lf 864779649611399312) (lf 864779649611399312)) (node (lf 109964384813188) (lf 136352327729216) (lf 109964384813188) (lf 109964384813188)) (node (lf 1974385) (lf 134703329247300) (lf 1974385) (lf 1974385)) (node (lf 136349911965816) (lf 1071965575314260038) (lf 136349911965816) (lf 136349911965816)))) (node (node (node (lf 1597603) (lf 1053968765970890854) (lf 1597603) (lf 1597603)) (node (lf 95119232770189) (lf 1080958477025542188) (lf 95119232770189) (lf 95119232770189)) (node (lf 1008921229322158224) (lf 136355146301546) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 1941693) (lf 7305793433487435923464) (lf 1941693) (lf 1941693))) (node (node (lf 11879456909) (lf 900803496814116888) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 1116992771199549494) (lf 1499191) (lf 1499191)) (node (lf 123710025195727) (lf 1103473177297993736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3391803) (lf 828752501456273430) (lf 3391803) (lf 3391803))) (node (node (lf 84122774184073) (lf 1278010) (lf 84122774184073) (lf 84122774184073)) (node (lf 12886466742) (lf 1117002666804314170) (lf 12886466742) (lf 12886466742)) (node (lf 1876169) (lf 1130496975964553252) (lf 1876169) (lf 1876169)) (node (lf 3375481) (lf 8191291207615796346916) (lf 3375481) (lf 3375481))) (node (node (lf 55528894275619) (lf 7084369473998944649260) (lf 55528894275619) (lf 55528894275619)) (node (lf 127008023044291) (lf 9150611986836148224064) (lf 127008023044291) (lf 127008023044291)) (node (lf 16174948529) (lf 1130525565012131902) (lf 16174948529) (lf 16174948529)) (lf 1116991672695062580))) (node (node (node (lf 10000375941) (lf 119857237655576) (lf 10000375941) (lf 10000375941)) (node (lf 516139) (lf 123157382381620) (lf 516139) (lf 516139)) (node (lf 565269) (lf 15034171518) (lf 565269) (lf 565269)) (node (lf 3227907) (lf 7010555458514021908492) (lf 3227907) (lf 3227907))) (node (node (lf 10403094675) (lf 8486529178191163850776) (lf 10403094675) (lf 10403094675)) (node (lf 7010591510958326464662) (lf 900819989488533558) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 7181475939) (lf 1103472078054785036) (lf 7181475939) (lf 7181475939)) (node (lf 3342663) (lf 7674728322658879438870) (lf 3342663) (lf 3342663))) (node (node (lf 155035032051730) (lf 963880281889751112) (lf 155035032051730) (lf 155035032051730)) (node (lf 106115557105825) (lf 128657491050554) (lf 106115557105825) (lf 106115557105825)) (node (lf 131407411765419) (lf 1130512369261789222) (lf 131407411765419) (lf 131407411765419)) (node (lf 85772108619800) (lf 7674728331454972461094) (lf 85772108619800) (lf 85772108619800))) (node (node (lf 99517413499013) (lf 1053936877918699564) (lf 99517413499013) (lf 99517413499013)) (node (lf 110514274869385) (lf 126457259802696) (lf 110514274869385) (lf 110514274869385)) (node (lf 2023635) (lf 6493920521460625080328) (lf 2023635) (lf 2023635)) (lf 14630871098))) (node (node (node (lf 145140366901257) (lf 98966247473176) (lf 145140366901257) (lf 145140366901257)) (node (lf 12953460881) (lf 109963242962996) (lf 12953460881) (lf 12953460881)) (node (lf 118211661586583) (lf 1080990369439416422) (lf 118211661586583) (lf 118211661586583)) (node (lf 3195149) (lf 6493992585651732906004) (lf 3195149) (lf 3195149))) (node (node (lf 99516339658901) (lf 963864888726962220) (lf 99516339658901) (lf 99516339658901)) (node (lf 106115288703129) (lf 1080983769551077430) (lf 106115288703129) (lf 106115288703129)) (node (lf 1603336999258325028) (lf 1130491477466808342) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3359063) (lf 7305658338692754096160) (lf 3359063) (lf 3359063))) (node (node (lf 846764701413228684) (lf 1026938373254447190) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 14161584323) (lf 126452293746746) (lf 14161584323) (lf 14161584323)) (node (lf 7584211051) (lf 134702523875376) (lf 7584211051) (lf 7584211051)) (node (lf 83571944439832) (lf 7305793455477668479024) (lf 83571944439832) (lf 83571944439832))) (node (node (lf 12416508041) (lf 900814491930394668) (lf 12416508041) (lf 12416508041)) (node (lf 181426532737090) (lf 1053952272424058952) (lf 181426532737090) (lf 181426532737090)) (node (lf 8121147447) (lf 7231844327605877866504) (lf 8121147447) (lf 8121147447)) (lf 109960223506504)))) (node (node (node (node (lf 1204357) (lf 14630838398) (lf 1204357) (lf 1204357)) (node (lf 1053936882281627786) (lf 8486529189186280128556) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8781650092566125297862) (lf 16644833400) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2105593) (lf 8191147077034557440008) (lf 2105593) (lf 2105593))) (node (node (lf 702640716170477700) (lf 83571339903000) (lf 702640716170477700) (lf 702640716170477700)) (node (lf 169328347856916) (lf 9150639001836842729524) (lf 169328347856916) (lf 169328347856916)) (node (lf 122610245001371) (lf 1080990362862747750) (lf 122610245001371) (lf 122610245001371)) (node (lf 3440941) (lf 1071957876316946452) (lf 3440941) (lf 3440941))) (node (node (lf 963853893275631750) (lf 900819991501799478) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12684992669) (lf 963875879145439290) (lf 12684992669) (lf 12684992669)) (node (lf 131407143297191) (lf 1130512368456482842) (lf 131407143297191) (lf 131407143297191)) (node (lf 3457387) (lf 828755800930730020) (lf 3457387) (lf 3457387))) (node (node (lf 1335331) (lf 1117024659453182064) (lf 1335331) (lf 1335331)) (node (lf 125357748953220) (lf 1026940574693621824) (lf 125357748953220) (lf 125357748953220)) (node (lf 1657386792661942320) (lf 134704134553680) (lf 1657386792661942320) (lf 1657386792661942320)) (node (lf 963864887317676076) (lf 7674728344649111994430) (lf 963864887317676076) (lf 963864887317676076)))) (node (node (node (lf 1409359877) (lf 128652189614186) (lf 1409359877) (lf 1409359877)) (node (lf 130304007577741) (lf 7379517383576880857140) (lf 130304007577741) (lf 130304007577741)) (node (lf 1080987069898621072) (lf 16644030584) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1720444884563640382) (lf 8191291192222633558024) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 14026940553) (lf 125354526933016) (lf 14026940553) (lf 14026940553)) (node (lf 11437512784544503578662) (lf 7896071254737473241142) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 123160269340878) (lf 1130500272620437512) (lf 123160269340878) (lf 123160269340878)) (node (lf 3350935) (lf 7674593214670058078230) (lf 3350935) (lf 3350935))) (node (node (lf 101715631349911) (lf 125354795368506) (lf 101715631349911) (lf 101715631349911)) (node (lf 1581121) (lf 15301640250) (lf 1581121) (lf 1581121)) (node (lf 1117024664420122824) (lf 1103486373316771876) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3473785) (lf 7305703377987562766374) (lf 3473785) (lf 3473785))) (node (node (lf 10773132750418740527108) (lf 8633895976193365557292) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 8486466154191170060422) (lf 9150620994035402981440) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 974899) (lf 1103503967650562116) (lf 974899) (lf 974899)) (lf 12214919222))) (node (node (node (lf 13221666949) (lf 1080949682677350424) (lf 13221666949) (lf 13221666949)) (node (lf 909375) (lf 1116991671687921716) (lf 909375) (lf 909375)) (node (lf 12618104422856248672326) (lf 1053968771272491110) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 3449251) (lf 5903633724897170210836) (lf 3449251) (lf 3449251))) (node (node (lf 12013723795) (lf 1026904286380720152) (lf 12013723795) (lf 12013723795)) (node (lf 9076653869361651826838) (lf 125356540198966) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 15369789635) (lf 1130496974353940492) (lf 15369789635) (lf 15369789635)) (node (lf 3195211) (lf 828753601236353050) (lf 3195211) (lf 3195211))) (node (node (lf 119857237680266) (lf 1035937875927810120) (lf 119857237680266) (lf 119857237680266)) (node (lf 9445602264933595545776) (lf 126458870415418) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 9224435015574619766954) (lf 1103503965637296166) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 819738704125280280) (lf 828759099868315690) (lf 819738704125280280) (lf 819738704125280280))) (node (node (lf 1368103) (lf 7379562415175108132908) (lf 1368103) (lf 1368103)) (node (lf 13490512009) (lf 13422805064) (lf 13490512009) (lf 13490512009)) (node (lf 2056371) (lf 7674512142180183867400) (lf 2056371) (lf 2056371)) (lf 12886007872))) (node (node (node (lf 13490135177) (lf 810731504266543128) (lf 13490135177) (lf 13490135177)) (node (lf 1080969475564863632) (lf 117659824472116) (lf 1080969475564863632) (lf 1080969475564863632)) (node (lf 15101255833) (lf 1117024664016584816) (lf 15101255833) (lf 15101255833)) (node (lf 3162391) (lf 7231871355800711905300) (lf 3162391) (lf 3162391))) (node (node (lf 702645114753925252) (lf 94568470003756) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 136901614280857) (lf 123157517156406) (lf 136901614280857) (lf 136901614280857)) (node (lf 125909316706469) (lf 1103478675795738646) (lf 125909316706469) (lf 125909316706469)) (node (lf 3318163) (lf 8781397864592202580000) (lf 3318163) (lf 3318163))) (node (node (lf 158333969637400) (lf 15034171548) (lf 158333969637400) (lf 158333969637400)) (node (lf 15235342531) (lf 1117024657037197370) (lf 15235342531) (lf 15235342531)) (node (lf 69826438324327) (lf 1103489672657010736) (lf 69826438324327) (lf 69826438324327)) (node (lf 98966516621364) (lf 882809992917844030) (lf 98966516621364) (lf 98966516621364))) (node (node (lf 11879620745) (lf 125355869110316) (lf 11879620745) (lf 11879620745)) (node (lf 129207314768067) (lf 125358687682646) (lf 129207314768067) (lf 129207314768067)) (node (lf 7986798679) (lf 828752500516749320) (lf 7986798679) (lf 7986798679)) (lf 1835147)))) (node (node (node (node (lf 1204359) (lf 136354475335800) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 1026915281496997932) (lf 26941055131661) (lf 26941055131661)) (node (lf 22549495889) (lf 131956697071716) (lf 22549495889) (lf 22549495889)) (node (lf 2105595) (lf 909828288926007304) (lf 2105595) (lf 2105595))) (node (node (lf 1187979) (lf 8412580072309605793816) (lf 1187979) (lf 1187979)) (node (lf 99517816152213) (lf 900819985864540214) (lf 99517816152213) (lf 99517816152213)) (node (lf 1126021967331803290) (lf 1117021358905032810) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3424565) (lf 8191237155624174780436) (lf 3424565) (lf 3424565))) (node (node (lf 1253401) (lf 123157517402166) (lf 1253401) (lf 1253401)) (node (lf 69823350956091) (lf 1035933474257109050) (lf 69823350956091) (lf 69823350956091)) (node (lf 1892581) (lf 1103473178908606496) (lf 1892581) (lf 1892581)) (node (lf 3441009) (lf 882806693040783396) (lf 3441009) (lf 3441009))) (node (node (lf 11476967587) (lf 7084360466799689891884) (lf 11476967587) (lf 11476967587)) (node (lf 1468220762355195970) (lf 119859653361728) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 132507192107185) (lf 134706147819630) (lf 132507192107185) (lf 132507192107185)) (node (lf 1116987274916986924) (lf 8191291225207982391364) (lf 1116987274916986924) (lf 1116987274916986924)))) (node (node (node (lf 2483134469) (lf 774704908015599640) (lf 2483134469) (lf 2483134469)) (node (lf 8707709976289488486540) (lf 8633895980591412068404) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14698602707) (lf 8486529212276024311894) (lf 14698602707) (lf 14698602707)) (node (lf 17249018081) (lf 828750301761896460) (lf 17249018081) (lf 17249018081))) (node (node (lf 7674638256168252833928) (lf 136349643374616) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 105015777091751) (lf 8486367065097252634678) (lf 105015777091751) (lf 105015777091751)) (node (lf 15101321377) (lf 1103489669972656136) (lf 15101321377) (lf 15101321377)) (node (lf 3473729) (lf 855785094336987158) (lf 3473729) (lf 3473729))) (node (node (lf 88520954912905) (lf 900825489059938368) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222913568) (lf 16643981370) (lf 175926222913568) (lf 175926222913568)) (node (lf 1630363545429098538) (lf 1103478676869480486) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3219847) (lf 909828290939273254) (lf 3219847) (lf 3219847))) (node (node (lf 99517413499043) (lf 864785690750566444) (lf 99517413499043) (lf 99517413499043)) (node (lf 44535120453701) (lf 1053947874377547840) (lf 44535120453701) (lf 44535120453701)) (node (lf 1666396739890462770) (lf 1103503967784779846) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 1026920779659116598))) (node (node (node (lf 1237127) (lf 774702702684110872) (lf 1237127) (lf 1237127)) (node (lf 7583834161) (lf 981890283963154484) (lf 7583834161) (lf 7583834161)) (node (lf 14430134471) (lf 128657491214442) (lf 14430134471) (lf 14430134471)) (node (lf 3383707) (lf 7305586274501646270484) (lf 3383707) (lf 3383707))) (node (node (lf 7748434236364146507923) (lf 9150638986443679940632) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101717107974297) (lf 136351656640566) (lf 101717107974297) (lf 101717107974297)) (node (lf 15504007331) (lf 1130491477332590612) (lf 15504007331) (lf 15504007331)) (node (lf 3211601) (lf 1071957876719599642) (lf 3211601) (lf 3211601))) (node (node (lf 86322065875085) (lf 1835164) (lf 86322065875085) (lf 86322065875085)) (node (lf 9445602263833815416992) (lf 1035953265466703930) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 15906726061) (lf 1130500274902138922) (lf 15906726061) (lf 15906726061)) (node (lf 963853892201398296) (lf 855785096081817648) (lf 963853892201398296) (lf 963853892201398296))) (node (node (lf 1035927981061849222) (lf 8486367059599694495788) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1646789) (lf 119860190232648) (lf 1646789) (lf 1646789)) (node (lf 9224480056518695862450) (lf 6493929528659879837704) (lf 9224480056518695862450) (lf 9224480056518695862450)) (lf 963880280480464968))) (node (node (node (lf 1400971) (lf 8412535036313332006936) (lf 1400971) (lf 1400971)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (node (lf 16711950537) (lf 8855473108646722584676) (lf 16711950537) (lf 16711950537)) (node (lf 3326231) (lf 6494019607249497178132) (lf 3326231) (lf 3326231))) (node (node (lf 810733705035423876) (lf 900818891990171700) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 34638576115755) (lf 1026920779055136822) (lf 34638576115755) (lf 34638576115755)) (node (lf 1892455) (lf 1103489670912180246) (lf 1892455) (lf 1892455)) (node (lf 3391845) (lf 891813892027105312) (lf 3391845) (lf 3391845))) (node (node (lf 106113677893785) (lf 125359359230052) (lf 106113677893785) (lf 106113677893785)) (node (lf 1613893) (lf 900825487046672448) (lf 1613893) (lf 1613893)) (node (lf 132507192090855) (lf 1103496269726875696) (lf 132507192090855) (lf 132507192090855)) (node (lf 1278087) (lf 999903583229689918) (lf 1278087) (lf 1278087))) (node (node (lf 1515697) (lf 136350985551916) (lf 1515697) (lf 1515697)) (node (lf 1053962173196812426) (lf 136353804124246) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 16712130775) (lf 7231871349203642138632) (lf 16712130775) (lf 16712130775)) (lf 15704612970)))) (node (node (node (node (lf 1335435) (lf 1080989264223535204) (lf 1335435) (lf 1335435)) (node (lf 97318390292645) (lf 8855491092258906521644) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353737) (lf 131956831289446) (lf 132506252353737) (lf 132506252353737)) (node (lf 2105581) (lf 7231979435594699227144) (lf 2105581) (lf 2105581))) (node (node (lf 1695879) (lf 109961363914776) (lf 1695879) (lf 1695879)) (node (lf 9002857885867424759956) (lf 1026920777309962294) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 23488880726) (lf 1103464381204840456) (lf 23488880726) (lf 23488880726)) (node (lf 3408183) (lf 6493974572352735019030) (lf 3408183) (lf 3408183))) (node (node (lf 18143619751945) (lf 1080963976596946998) (lf 18143619751945) (lf 18143619751945)) (node (lf 69823216705591) (lf 105561572507706) (lf 69823216705591) (lf 69823216705591)) (node (lf 2040039) (lf 1130507970812559392) (lf 2040039) (lf 2040039)) (node (lf 3391859) (lf 7305793448880598712356) (lf 3391859) (lf 3391859))) (node (node (lf 12013887651) (lf 8855247897879028072492) (lf 12013887651) (lf 12013887651)) (node (lf 118210990497987) (lf 123158188245056) (lf 118210990497987) (lf 118210990497987)) (node (lf 132507191877809) (lf 1130512370872401982) (lf 132507191877809) (lf 132507191877809)) (lf 963869285364187188))) (node (node (node (lf 9463472261) (lf 864776900563173400) (lf 9463472261) (lf 9463472261)) (node (lf 401447) (lf 864790088797077556) (lf 401447) (lf 401447)) (node (lf 14698569875) (lf 1080981566769725526) (lf 14698569875) (lf 14698569875)) (node (lf 17248821441) (lf 7305658327697637818380) (lf 17248821441) (lf 17248821441))) (node (node (lf 5570207763) (lf 8855401009271242670104) (lf 5570207763) (lf 5570207763)) (node (lf 105015642841255) (lf 864791192469504054) (lf 105015642841255) (lf 105015642841255)) (node (lf 17248821409) (lf 1103496267042521096) (lf 17248821409) (lf 17248821409)) (node (lf 3211591) (lf 936849887629803542) (lf 3211591) (lf 3211591))) (node (node (lf 10805780617) (lf 1080969474155085888) (lf 10805780617) (lf 10805780617)) (node (lf 106115691389105) (lf 1035945568885194810) (lf 106115691389105) (lf 106115691389105)) (node (lf 130307900334283) (lf 1103486373450989606) (lf 130307900334283) (lf 130307900334283)) (node (lf 3408255) (lf 7231979452087373643814) (lf 3408255) (lf 3408255))) (node (node (lf 15369347237) (lf 119858310627372) (lf 15369347237) (lf 15369347237)) (node (lf 1477224663142154308) (lf 117661166649416) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 2007251) (lf 1130534363252768862) (lf 2007251) (lf 2007251)) (lf 100064618856502))) (node (node (node (lf 145137145552900) (lf 8633850929201975492632) (lf 145137145552900) (lf 145137145552900)) (node (lf 11879686289) (lf 8633941016587685855284) (lf 11879686289) (lf 11879686289)) (node (lf 14967038103) (lf 1080989269927788644) (lf 14967038103) (lf 14967038103)) (node (lf 3260681) (lf 7231844334202947633172) (lf 3260681) (lf 3260681))) (node (node (lf 86321931657363) (lf 810742501396086828) (lf 86321931657363) (lf 86321931657363)) (node (lf 136902151184567) (lf 8855401025763917086774) (lf 136902151184567) (lf 136902151184567)) (node (lf 1876069) (lf 1130500273425743892) (lf 1876069) (lf 1876069)) (node (lf 3391829) (lf 7305649331493499338784) (lf 3391829) (lf 3391829))) (node (node (lf 103914654638221) (lf 16107405424) (lf 103914654638221) (lf 103914654638221)) (node (lf 5570601027) (lf 125352782102586) (lf 5570601027) (lf 5570601027)) (node (lf 1080994218402152620) (lf 1130514568553513002) (lf 1080994218402152620) (lf 1080994218402152620)) (node (lf 1035911486507892760) (lf 1071957878195994672) (lf 1035911486507892760) (lf 1035911486507892760))) (node (node (lf 1368229) (lf 864785694911365164) (lf 1368229) (lf 1368229)) (node (lf 14027399305) (lf 8634112164368642523208) (lf 14027399305) (lf 14027399305)) (node (lf 2023543) (lf 7674521149379438624776) (lf 2023543) (lf 2023543)) (lf 1035937874518523976))) (node (node (node (lf 17985282052) (lf 864774695634288664) (lf 17985282052) (lf 17985282052)) (node (lf 12282405043) (lf 12080627764) (lf 12282405043) (lf 12282405043)) (node (lf 136354475983048) (lf 1053967665586847844) (lf 136354475983048) (lf 136354475983048)) (node (lf 3277083) (lf 7305703368091958116372) (lf 3277083) (lf 3277083))) (node (node (lf 1252030384833749010) (lf 1026919681556774964) (lf 1252030384833749010) (lf 1252030384833749010)) (node (lf 1414164371814563866) (lf 8855491097756464660534) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 16040911075) (lf 1130493676758532122) (lf 16040911075) (lf 16040911075)) (node (lf 3539301) (lf 7231979448788838760480) (lf 3539301) (lf 3539301))) (node (node (lf 123708011454621) (lf 1035953269090599012) (lf 123708011454621) (lf 123708011454621)) (node (lf 6778560517) (lf 125357211287616) (lf 6778560517) (lf 6778560517)) (node (lf 1080995317913796814) (lf 1103512762401538096) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 125354795688036) (lf 999906881764573252) (lf 125354795688036) (lf 125354795688036))) (node (node (lf 1400875) (lf 123159933452332) (lf 1400875) (lf 1400875)) (node (lf 14966989007) (lf 15705260138) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 8191102041038283653128) (lf 16577650871) (lf 16577650871)) (lf 119861129830486))))) (node (node (node (node (node (lf 1161964990027153412) (lf 126458468065382) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 129204227498147) (lf 1026943871886327852) (lf 129204227498147) (lf 129204227498147)) (node (lf 14966972615) (lf 15436873830) (lf 14966972615) (lf 14966972615)) (node (lf 25233924214) (lf 7305703361494888349704) (lf 25233924214) (lf 25233924214))) (node (node (lf 95118293082253) (lf 1053925882802421784) (lf 95118293082253) (lf 95118293082253)) (node (lf 819754100241744018) (lf 1026919679543509044) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 136354475868312) (lf 9150639029324633423974) (lf 136354475868312) (lf 136354475868312)) (node (lf 3277089) (lf 909828289731313684) (lf 3277089) (lf 3277089))) (node (node (lf 118209782161559) (lf 98966516514868) (lf 118209782161559) (lf 118209782161559)) (node (lf 12953559197) (lf 1116992771602710582) (lf 12953559197) (lf 12953559197)) (node (lf 16577781959) (lf 1130500273828397082) (lf 16577781959) (lf 16577781959)) (node (lf 3359083) (lf 7674737335355692335136) (lf 3359083) (lf 3359083))) (node (node (lf 1008894837687255184) (lf 1080992563899269226) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 1026930679425286276) (lf 12885934144) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 62129856716849) (lf 134703463465030) (lf 62129856716849) (lf 62129856716849)) (node (lf 10470121598) (lf 1071971072872398928) (lf 10470121598) (lf 10470121598)))) (node (node (node (lf 7158066364012550996100) (lf 1080990363466727526) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 130303739125901) (lf 1116987274044571692) (lf 130303739125901) (lf 130303739125901)) (node (lf 1080978823360086160) (lf 15704506474) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 1153058959936815292) (lf 7674728314962298044424) (lf 1153058959936815292) (lf 1153058959936815292))) (node (node (lf 14026940557) (lf 117657945423896) (lf 14026940557) (lf 14026940557)) (node (lf 34638307581975) (lf 100064014319670) (lf 34638307581975) (lf 34638307581975)) (node (lf 123710025162959) (lf 1130494775062216712) (lf 123710025162959) (lf 123710025162959)) (node (lf 3440955) (lf 828753600967917590) (lf 3440955) (lf 3440955))) (node (node (lf 101715094462613) (lf 117658213859386) (lf 101715094462613) (lf 101715094462613)) (node (lf 1573055) (lf 109959619084346) (lf 1573055) (lf 1573055)) (node (lf 2040049) (lf 1103478676735262756) (lf 2040049) (lf 2040049)) (node (lf 3408249) (lf 828755801064947750) (lf 3408249) (lf 3408249))) (node (node (lf 55528894341157) (lf 7379517379178834346028) (lf 55528894341157) (lf 55528894341157)) (node (lf 127008023109831) (lf 1026926276613275712) (lf 127008023109831) (lf 127008023109831)) (node (lf 141303419117745) (lf 1130534361105285182) (lf 141303419117745) (lf 141303419117745)) (lf 1116991672963498036))) (node (node (node (lf 11074117765) (lf 1026906487148806168) (lf 11074117765) (lf 11074117765)) (node (lf 909355) (lf 1026919677798334516) (lf 909355) (lf 909355)) (node (lf 186922480205844) (lf 1053967671760863332) (lf 186922480205844) (lf 186922480205844)) (node (lf 3260675) (lf 855785093665898508) (lf 3260675) (lf 3260675))) (node (node (lf 12013707411) (lf 8634103130781108699160) (lf 12013707411) (lf 12013707411)) (node (lf 9076653869361651925158) (lf 117659958689846) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 7181492323) (lf 1130493675819008012) (lf 7181492323) (lf 7181492323)) (node (lf 3457353) (lf 8191237156723686408214) (lf 3457353) (lf 3457353))) (node (node (lf 18924920850) (lf 119860190478408) (lf 18924920850) (lf 18924920850)) (node (lf 106115288670369) (lf 131956025983034) (lf 106115288670369) (lf 106115288670369)) (node (lf 9224444023324234498250) (lf 1130514568285077542) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 85772108652568) (lf 8191237165519779430438) (lf 85772108652568) (lf 85772108652568))) (node (node (lf 125906229502117) (lf 1080958476085575724) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399367) (lf 128656283091016) (lf 14027399367) (lf 14027399367)) (node (lf 2023603) (lf 828743704423596040) (lf 2023603) (lf 2023603)) (lf 136348502523962))) (node (node (node (lf 9731907717) (lf 8486313005409049673752) (lf 9731907717) (lf 9731907717)) (node (lf 16174817457) (lf 981894682009731124) (lf 16174817457) (lf 16174817457)) (node (lf 9076798001593970114710) (lf 126458870612070) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3244301) (lf 828752501322055700) (lf 3244301) (lf 3244301))) (node (node (lf 99516071190661) (lf 1035922482765021228) (lf 99516071190661) (lf 99516071190661)) (node (lf 136902151184565) (lf 119858982273078) (lf 136902151184565) (lf 136902151184565)) (node (lf 195719848296484) (lf 1103473178237517846) (lf 195719848296484) (lf 195719848296484)) (node (lf 3162463) (lf 7453232291282698944544) (lf 3162463) (lf 3162463))) (node (node (lf 846763051944411276) (lf 1035945572509204566) (lf 846763051944411276) (lf 846763051944411276)) (node (lf 15235326147) (lf 1080992560946430010) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574823) (lf 138001058758704) (lf 69826572574823) (lf 69826572574823)) (node (lf 83572212875288) (lf 7674728336952530599984) (lf 83572212875288) (lf 83572212875288))) (node (node (lf 1515687) (lf 117659287601196) (lf 1515687) (lf 1515687)) (node (lf 120410416439491) (lf 1080973870188331080) (lf 120410416439491) (lf 120410416439491)) (node (lf 8523800679) (lf 7305631303900850290696) (lf 8523800679) (lf 8523800679)) (lf 14362402902)))) (node (node (node (node (lf 1335429) (lf 14630871166) (lf 1335429) (lf 1335429)) (node (lf 128654337392778) (lf 8634103141776224976940) (lf 128654337392778) (lf 128654337392778)) (node (lf 1712209) (lf 1835134) (lf 1712209) (lf 1712209)) (node (lf 2039993) (lf 855785093397463048) (lf 2039993) (lf 2039993))) (node (node (lf 774698310208405636) (lf 105563317338136) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 1387137825643986964) (lf 1080962875072053300) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 120410684874907) (lf 1117019159881777254) (lf 120410684874907) (lf 120410684874907)) (node (lf 3244337) (lf 7231979442191768993812) (lf 3244337) (lf 3244337))) (node (node (lf 7896026202252887867526) (lf 12215091254) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1564735) (lf 119859652853818) (lf 1564735) (lf 1564735)) (node (lf 9076870067985174806694) (lf 1130514567479771162) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3285391) (lf 828759099465662500) (lf 3285391) (lf 3285391))) (node (node (lf 2617548835) (lf 131951865348208) (lf 2617548835) (lf 2617548835)) (node (lf 1630279) (lf 1035947773948379200) (lf 1630279) (lf 1630279)) (node (lf 202317723467824) (lf 138002669437008) (lf 202317723467824) (lf 202317723467824)) (node (lf 119858311290924) (lf 8781532989073698357310) (lf 119858311290924) (lf 119858311290924)))) (node (node (node (lf 2483101701) (lf 1117024658312331376) (lf 2483101701) (lf 2483101701)) (node (lf 6936768500368374268044) (lf 100067638165556) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 1728595) (lf 1053962173934288982) (lf 1728595) (lf 1728595)) (node (lf 1720444884563509310) (lf 6124985642184786214924) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 11879587985) (lf 126454038577176) (lf 11879587985) (lf 11879587985)) (node (lf 11437512784544503578646) (lf 981890284097372214) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 122610177982670) (lf 134702523547656) (lf 122610177982670) (lf 122610177982670)) (node (lf 3375425) (lf 828755799991205910) (lf 3375425) (lf 3375425))) (node (node (lf 10805780631) (lf 128653330300986) (lf 10805780631) (lf 10805780631)) (node (lf 35738356162593) (lf 15435874362) (lf 35738356162593) (lf 35738356162593)) (node (lf 1925227) (lf 1103489671851704356) (lf 1925227) (lf 1925227)) (node (lf 3506553) (lf 855785095410728998) (lf 3506553) (lf 3506553))) (node (node (lf 11611185315) (lf 8855256905078282829868) (lf 11611185315) (lf 11611185315)) (node (lf 8486466157489772093574) (lf 1035933475868033088) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 811091) (lf 1103512763743715396) (lf 811091) (lf 811091)) (lf 963870384875814966))) (node (node (node (lf 13221798021) (lf 1116978479696379928) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 98964502691892) (lf 1450033) (lf 1450033)) (node (lf 12618104422856248672278) (lf 1080990369036763238) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3482023) (lf 6124994653782087483412) (lf 3482023) (lf 3482023))) (node (node (lf 14161207443) (lf 8855473066865280729112) (lf 14161207443) (lf 14161207443)) (node (lf 9076653868811560468630) (lf 126456051843126) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15369789603) (lf 1103478675124649996) (lf 15369789603) (lf 15369789603)) (node (lf 3244363) (lf 7305658335394219212826) (lf 3244363) (lf 3244363))) (node (node (lf 119857170497674) (lf 1117002669220626504) (lf 119857170497674) (lf 119857170497674)) (node (lf 9445602264933595545760) (lf 131956428636218) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 9224444022773874507946) (lf 1130525563401519142) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 83571943882776) (lf 1071957877793341482) (lf 83571943882776) (lf 83571943882776))) (node (node (lf 6912663591) (lf 105564659515436) (lf 6912663591) (lf 6912663591)) (node (lf 14027399365) (lf 8486466154184659615816) (lf 14027399365) (lf 14027399365)) (node (lf 1859795) (lf 8191020976244990836744) (lf 1859795) (lf 1859795)) (lf 963875882433953856))) (node (node (node (lf 7379382255801213173892) (lf 819738698957897752) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1466419) (lf 14631206964) (lf 1466419) (lf 1466419)) (node (lf 16711868617) (lf 131956428750960) (lf 16711868617) (lf 16711868617)) (node (lf 3211543) (lf 7305658332095684329492) (lf 3211543) (lf 3211543))) (node (node (lf 810733705035423890) (lf 819754098697355316) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 12953526425) (lf 8634103147273783115830) (lf 12953526425) (lf 12953526425)) (node (lf 15906676933) (lf 1130500273559961622) (lf 15906676933) (lf 15906676933)) (node (lf 3342687) (lf 7231916398394055458848) (lf 3342687) (lf 3342687))) (node (node (lf 19327623192) (lf 128657491460202) (lf 19327623192) (lf 19327623192)) (node (lf 14161633475) (lf 131949851967546) (lf 14161633475) (lf 14161633475)) (node (lf 7449960551) (lf 1103490772168654896) (lf 7449960551) (lf 7449960551)) (node (lf 100066028216374) (lf 891817192172601406) (lf 100066028216374) (lf 100066028216374))) (node (node (lf 1450149) (lf 126455380754476) (lf 1450149) (lf 1450149)) (node (lf 981897982089117834) (lf 126458199326806) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 7986798647) (lf 6494001586253917896712) (lf 7986798647) (lf 7986798647)) (lf 15301927012)))) (node (node (node (node (lf 1335431) (lf 15033491582) (lf 1335431) (lf 1335431)) (node (lf 24741897609229) (lf 8634112148975479734316) (lf 24741897609229) (lf 24741897609229)) (node (lf 184725470322760) (lf 136354743648356) (lf 184725470322760) (lf 184725470322760)) (node (lf 2056429) (lf 936849886690279432) (lf 2056429) (lf 2056429))) (node (node (lf 1187975) (lf 8633941001194523066392) (lf 1187975) (lf 1187975)) (node (lf 101716973625493) (lf 12214288438) (lf 101716973625493) (lf 101716973625493)) (node (lf 1126020317460381850) (lf 1117024657439916144) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3473717) (lf 7674737328758622568468) (lf 3473717) (lf 3473717))) (node (node (lf 18143619768341) (lf 1026920781068402742) (lf 18143619768341) (lf 18143619768341)) (node (lf 69823350956087) (lf 1053947873035026490) (lf 69823350956087) (lf 69823350956087)) (node (lf 16712081639) (lf 1130496975696117792) (lf 16712081639) (lf 16712081639)) (node (lf 3457393) (lf 891813892295540772) (lf 3457393) (lf 3457393))) (node (node (lf 12013838499) (lf 7379508371979579588652) (lf 12013838499) (lf 12013838499)) (node (lf 1468229558448218178) (lf 1026943873228505152) (lf 1468229558448218178) (lf 1468229558448218178)) (node (lf 17248952559) (lf 138004682702958) (lf 17248952559) (lf 17248952559)) (node (lf 819754097288069172) (lf 8191291226307494019142) (lf 819754097288069172) (lf 819754097288069172)))) (node (node (node (lf 4630618117) (lf 810733705034629144) (lf 4630618117) (lf 4630618117)) (node (lf 8707709974640019669132) (lf 8855256909476329340980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14430134467) (lf 8855464093750886432854) (lf 14430134467) (lf 14430134467)) (node (lf 17249018049) (lf 828752500785184780) (lf 17249018049) (lf 17249018049))) (node (node (lf 1204243) (lf 10201579544) (lf 1204243) (lf 1204243)) (node (lf 105015777091735) (lf 8633941017687197483062) (lf 105015777091735) (lf 105015777091735)) (node (lf 123710025113761) (lf 1130511267736879112) (lf 123710025113761) (lf 123710025113761)) (node (lf 3522881) (lf 882806692101259286) (lf 3522881) (lf 3522881))) (node (node (lf 10805780629) (lf 12886179904) (lf 10805780629) (lf 10805780629)) (node (lf 106115691421881) (lf 1032250) (lf 106115691421881) (lf 106115691421881)) (node (lf 1630361895557480490) (lf 1130500274633703462) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3416479) (lf 936849888703545382) (lf 3416479) (lf 3416479))) (node (node (lf 125906229436579) (lf 900814488306401324) (lf 125906229436579) (lf 125906229436579)) (node (lf 40136939708425) (lf 9150666030031676768320) (lf 40136939708425) (lf 40136939708425)) (node (lf 2023669) (lf 1130534361642156102) (lf 2023669) (lf 2023669)) (lf 1035927978913873974))) (node (node (node (lf 1368199) (lf 94568200896536) (lf 1368199) (lf 1368199)) (node (lf 62126769446957) (lf 1008911881727377460) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134423) (lf 1117024663613931632) (lf 14430134423) (lf 14430134423)) (node (lf 3178761) (lf 7674521155976508391444) (lf 3178761) (lf 3178761))) (node (node (lf 1220629) (lf 9150666008041444212760) (lf 1220629) (lf 1220629)) (node (lf 136901614297269) (lf 12214845494) (lf 136901614297269) (lf 136901614297269)) (node (lf 15772442819) (lf 1103472078591655956) (lf 15772442819) (lf 15772442819)) (node (lf 3244369) (lf 6125057710773940551712) (lf 3244369) (lf 3244369))) (node (node (lf 103914386186389) (lf 15302099044) (lf 103914386186389) (lf 103914386186389)) (node (lf 1597507) (lf 1053967664244621370) (lf 1597507) (lf 1597507)) (node (lf 16175177957) (lf 138001058709546) (lf 16175177957) (lf 16175177957)) (node (lf 1026904286984699928) (lf 882806693846089776) (lf 1026904286984699928) (lf 1026904286984699928))) (node (node (lf 11879637157) (lf 8633941012189639344172) (lf 11879637157) (lf 11879637157)) (node (lf 13490495625) (lf 123158725115976) (lf 13490495625) (lf 13490495625)) (node (lf 2040053) (lf 828744803935240200) (lf 2040053) (lf 2040053)) (lf 119860190306376))) (node (node (node (lf 1663115) (lf 8855256894083166552088) (lf 1663115) (lf 1663115)) (node (lf 3959873587) (lf 128654940913716) (lf 3959873587) (lf 3959873587)) (node (lf 15101141145) (lf 1035953267077333092) (lf 15101141145) (lf 15101141145)) (node (lf 3490073) (lf 828755799856988180) (lf 3490073) (lf 3490073))) (node (node (lf 1237015) (lf 12080873524) (lf 1237015) (lf 1237015)) (node (lf 34638576050203) (lf 8855473083357955145782) (lf 34638576050203) (lf 34638576050203)) (node (lf 61029808136231) (lf 1103490770423824406) (lf 61029808136231) (lf 61029808136231)) (node (lf 3424613) (lf 936849888300892192) (lf 3424613) (lf 3424613))) (node (node (lf 123705863938201) (lf 126458870857830) (lf 123705863938201) (lf 123705863938201)) (node (lf 4899512387) (lf 117660629778496) (lf 4899512387) (lf 4899512387)) (node (lf 132507192090831) (lf 1130517867491098672) (lf 132507192090831) (lf 132507192090831)) (node (lf 1278091) (lf 1071961177267748926) (lf 1278091) (lf 1278091))) (node (node (lf 1450121) (lf 11543756844) (lf 1450121) (lf 1450121)) (node (lf 8634058124478159274122) (lf 1835226) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16712130743) (lf 7305658325498614562824) (lf 16712130743) (lf 16712130743)) (lf 16107233392)))) (node (node (node (node (lf 1597579) (lf 1117018060974129252) (lf 1597579) (lf 1597579)) (node (lf 97318390292621) (lf 9150638997438796218412) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085524113) (lf 136354877866086) (lf 123709085524113) (lf 123709085524113)) (node (lf 2105533) (lf 7305766411889671651336) (lf 2105533) (lf 2105533))) (node (node (lf 113259362467974) (lf 981894680130682904) (lf 113259362467974) (lf 113259362467974)) (node (lf 9002839869819446395028) (lf 1035927976698921014) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 23489134687) (lf 1130485978969063432) (lf 23489134687) (lf 23489134687)) (node (lf 3424567) (lf 828750302432985110) (lf 3424567) (lf 3424567))) (node (node (lf 1261025489527685140) (lf 100066028142646) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 8523341883) (lf 13422362682) (lf 8523341883) (lf 8523341883)) (node (lf 1892553) (lf 1103490771094913056) (lf 1892553) (lf 1892553)) (node (lf 3473779) (lf 7674728330355460833316) (lf 3473779) (lf 3473779))) (node (node (lf 15235113123) (lf 9150395803058917769260) (lf 15235113123) (lf 15235113123)) (node (lf 127007083520195) (lf 8486529200181396406336) (lf 127007083520195) (lf 127007083520195)) (node (lf 16175177937) (lf 1130514569895690302) (lf 16175177937) (lf 16175177937)) (lf 123157383012404))) (node (node (node (lf 10000343173) (lf 900805697582202904) (lf 10000343173) (lf 10000343173)) (node (lf 516145) (lf 900818886352912436) (lf 516145) (lf 516145)) (node (lf 981902380672499858) (lf 125359359737956) (lf 981902380672499858) (lf 981902380672499858)) (node (lf 1157561459784024256) (lf 8191102043237306908684) (lf 1157561459784024256) (lf 1157561459784024256))) (node (node (lf 1812127763) (lf 9150548914451132366872) (lf 1812127763) (lf 1812127763)) (node (lf 105015642841239) (lf 109963377180726) (lf 105015642841239) (lf 105015642841239)) (node (lf 1153045214564843680) (lf 1130517864806744072) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 3227975) (lf 999900282413105174) (lf 3227975) (lf 3227975))) (node (node (lf 12416458905) (lf 1116998271174115392) (lf 12416458905) (lf 12416458905)) (node (lf 106115691389089) (lf 117656200593466) (lf 106115691389089) (lf 106115691389089)) (node (lf 130307900137643) (lf 1130507971215212582) (lf 130307900137643) (lf 130307900137643)) (node (lf 3441023) (lf 7305766428382346068006) (lf 3441023) (lf 3441023))) (node (node (lf 12148056197) (lf 123156845510700) (lf 12148056197) (lf 12148056197)) (node (lf 114912455614661) (lf 14631370824) (lf 114912455614661) (lf 114912455614661)) (node (lf 2007219) (lf 6493884492663606050824) (lf 2007219) (lf 2007219)) (lf 109960223064122))) (node (node (node (lf 1188989885655097348) (lf 8855211858086892765208) (lf 1188989885655097348) (lf 1188989885655097348)) (node (lf 16174686381) (lf 8855301945472603127860) (lf 16174686381) (lf 16174686381)) (node (lf 16577650887) (lf 1117018066946818148) (lf 16577650887) (lf 16577650887)) (node (lf 3293449) (lf 7305631310497920057364) (lf 3293449) (lf 3293449))) (node (node (lf 99516071190675) (lf 819749700650844204) (lf 99516071190675) (lf 99516071190675)) (node (lf 12416639129) (lf 963870384271835190) (lf 12416639129) (lf 12416639129)) (node (lf 195719848542276) (lf 134702523645972) (lf 195719848542276) (lf 195719848542276)) (node (lf 3473749) (lf 6494001599448057430048) (lf 3473749) (lf 3473749))) (node (node (lf 103914386137229) (lf 16644276344) (lf 103914386137229) (lf 103914386137229)) (node (lf 5033746499) (lf 1053968763756265530) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 1130517867088445482) (lf 1957999) (lf 1957999)) (node (lf 1080947482513244184) (lf 7231979457584931782704) (lf 1080947482513244184) (lf 1080947482513244184))) (node (node (lf 12416589991) (lf 109962706092076) (lf 12416589991) (lf 12416589991)) (node (lf 1646729) (lf 8855473093253559795784) (lf 1646729) (lf 1646729)) (node (lf 8523817079) (lf 6125039683181291503624) (lf 8523817079) (lf 8523817079)) (lf 1053952273028038728))) (node (node (node (lf 147337511018500) (lf 10201022488) (lf 147337511018500) (lf 147337511018500)) (node (lf 12148170915) (lf 1026940573888315444) (lf 12148170915) (lf 12148170915)) (node (lf 123159665246360) (lf 9150666049822886068324) (lf 123159665246360) (lf 123159665246360)) (node (lf 3326235) (lf 7674638249566820237332) (lf 3326235) (lf 3326235))) (node (node (lf 1252047977019793426) (lf 1035926880811532340) (lf 1252047977019793426) (lf 1252047977019793426)) (node (lf 1414162721943142426) (lf 9150639002936354357302) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15504007367) (lf 1103473178505953306) (lf 15504007367) (lf 15504007367)) (node (lf 3359079) (lf 7305793446681575456800) (lf 3359079) (lf 3359079))) (node (node (lf 106113677861009) (lf 1053967667600113764) (lf 106113677861009) (lf 106113677861009)) (node (lf 125907571876035) (lf 126456722931776) (lf 125907571876035) (lf 125907571876035)) (node (lf 131957436268750) (lf 1130534360165761072) (lf 131957436268750) (lf 131957436268750)) (node (lf 126454307315814) (lf 1071964475802632260) (lf 126454307315814) (lf 126454307315814))) (node (node (lf 3959791659) (lf 1026940573351444524) (lf 3959791659) (lf 3959791659)) (node (lf 16040730831) (lf 16107913328) (lf 16040730831) (lf 16040730831)) (node (lf 1117028512710705334) (lf 6494019600652427411464) (lf 1117028512710705334) (lf 1117028512710705334)) (lf 1035945571099918422))))))
set_option maxRecDepth 524288 in
private def p31488 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41e618e8d8295ff17342e082c9105a18446c1831506222c02416c5cd0b8218447de89c504b62c5c1939079202e07d4164882c83ff07fc57f4cfd862e2a8262ac1d7058d2bfe3088613168928d6801828a905b2a8418b8d8285fb16142bd41ff842217342e081ff204e0bf441690170656331c165832703c642746aa821703ba34a2416cd0905fb42140ffc2fd1a1608440ff45b984e60a2a0ffc5b903fe35622dcc0730c2228d217ec2110c22315417e831d105a16e41058d028b7318444168211202e16e451ac20d004240322dccceb054e412c69942fd98aa0bf4351873b0e4a08443088a35062a16e467e80730416355a51acc55061e429480b8cfc8b7318442dc82d905c22ed47fe8bb28b7318445808ab705e23ff457f42fd8b9a170430882fd061e315417f827704e633f480b90a5062a42a42dc81d921420b3c55b45b9a02e01cc30c85b90c2617342e08611059228d414e80c5029d42a62e685c10c2242a48508fdb059228d2854c6190b7217343088a5d156e0b4c14d4cfd842218448128d0298ab315467e81f11a11428e0f182c699fb33f41098d0720f307d46844c55a0f20c74309861118a941e680b82f5061e17342e08611214a0c5483c81a3214607641678ab721420bc457f828b214f177c83b50a3a02e184c2e685c10c22428a83cd0170c2617342e0861120f2428e1648ae2a0f31734308907905a63f6c55b5079a02e429430c86150c22428c51a8ab705e22bfc2ef90790426085c0fa835120823342851c5cd0b82428a852c5cd0b82184458082c92147079c16742fd83fe0bf266accd506a9428616c82e31469427e2b39022a13b186430a8cd1208242141aa4cc7a02e18642e685c10c2a093c842832b064e0b2c1aa904103ba331a809c277063a0bea66ac0a32025330e08d811919aa4104661509b8c220ffc2cc857e8e731cec39c862e9a1f340c2988d0ea133409c3389092a12f140c2c14d258c22349284ac3ff013d424e11d9091847a34ca82bc40b095519c6127905f0c220c9c196832b054a074c160857b0b061614204840b211e096434787230ce208ec081cd611ab6415c081508f847633aa833c0a120cd4236062900c9a4b160c28d857e999b015415b810a998f34946638ccc9a4b086410a8d24a1171a14844c7230cb5417e811824120bd421e39d86a2a10b0c9c841c2d906554206309907f8c2241a283ec2ef20f70b7c1925079851641de8018604998f084c6634135807e04d283ac02d00b940be2e685c1067e40ba332c7350cc9023e038808ea0e73e9c37950298b6a40a43795071808e022a837c17d06a941b60388047011f029c047506b8ac63142834c07707e5419e038803d0115419601e803f02cd418e03b83f907e5416e1fc905aa0c31c8c35f505fa022408c82ec24b1a6d416e03886130c220fca82cc0b10976062a80bc073202d40468119011067e09046b350118c32185480882b50655415e05b80bf201a340a82ac5311b15414e03b83f9013d41463918670a09f01c4047504d848e355a809c07102b2404a336c7330cd9040e2258102a097079c6ab467d8e1e19f2824c6110336083a823c33d056a0c92822c25b064d410e038808ca083054c81a467b8e6a19ea81fc6190c2e184411a8239207b01d40ca820ea0771ccc35d503986820c9a81bc68102dd40d6309903380e60532818c5cd0b82015402b902f85960caa19fc33f064d40b6061810aa05719b43998656a0531cec38d50278c22409603a820aa0470c9c19582d91b2d40860be84bea03f1cf4384c7370e11405e3099016a03b0adc80dc33f0649406603990178196053a80ac1ef06a9404e022808a8e2f1d042c5864f8c9e1c5a808c355064d403e0e08fdaa01b184c7d4c073029d1a862ef8fa88ca7194c3504ff19fe21a8a328c6510e5d195632a8738a017041c16550098bc2180a317c5df0c5d3fae7f586a2a00f09cc802c607051a400e39386938e6e1a4a7ffc5db1ffd1936394864d0d660cc2372c6e50cab19543928606a0030c2c3134fff84fa0a727fec5df0c0d3fee0cc80268d5f19543574ff98bd618ba7fbc6550d5e0cca7fac333055e3fce357869b8e761a6a7f8c73b0d213fbe138828c9fdb03ec15746778ca219da7f5c73b0e493fa6326869f055d3f9e39d86e49fcb3f8c2ea46958e561a52135c26b013d16462c886269fc7008401184da885b1ce439d87108847108c04c842c9fc317ac18b82ac9fbf003401183848447065411182089f6f0da47db4fdd80ee10041b483f69fb7176c171830305353f6618286269faf02640c34fd580b20eac2fc83a8826b014c054813500dd19ce38786729fa70eac7e8c4ff0a0e17527e7c09b013a009a0ccc197033217527e6c05908020ea27e5c3dd00dd3f26205809e9f8f032421f4fc58152014c09e83d700dd3f0e09b84868dcf1ccc3734fc1818603b27dfc4b707fa10aa7dec61116d53eee057826c9f731aec39986d29f6f01dc20083ee87a7014c05683d300dd3ed621b84390ba616f414d81b7839206dc0134fb3860e189a7d8c19b04113ebe30284e11f5b1c9c37ac7370de9107e2e985c505be074c16544198832107c04f4fab8bbe143c2af8fa98c0a18b43928fa78e761ce27d2c5e30c0d3e8e2f286069f43181c2d6828a9f3f095c2c74f9d84ee0c4417c4f9b833607527ccc2570435) (ReplayFast.packedGroup 6 0x428c309831f0f1e1afc81e9023100a439c2574805848e35823c7c31f0d8a332c6c586bf0f1e1f1612390228f1f411c3e28d928d7f0c7c6c586c5064e411c81c830f1996103c85186130c2a184424d904d097e369c699857f219a098c40482030f1d0c7e66586c52182332c36290a3063e42fc36290a30f8a1afc6d247c58772184c257844921b51afe1228d60863f1b1485190bf19961b1485180570c260c7c35f8d1d015e1fa404f46bf8936201a18fc6c5199618442c184f50afe161485180570c261afc057809f0f8a0c7c40746bf89360ee42078615097e184c20b88050d7d332e36290a31886411c6658d89209a408a6c4c4091b11332e6218ccb2046091c6c5c6c5208e430a6accdbd1ac1332e6658c429a67184c5a04ce9817e311622580fe9887310c62282451b05311636290a31886355a403c40f0c2a05ac25f88069887077c36248078c2618445a08c451882081418f8d588d8b1b14193833d2062184c3088ce91886201c6a580b3219620b404f8d47204601d440485311a65201e3628ce9188636748118327067a40c43098611100e36246c78fdd0166362c04f8075101214c46ab4d9d864e0cf45cac82d1b1d201e6218ce90d8a0c9c19e90310c2617242e0838f172a408c28784f71b1e201c059809e988733a436283272072184c30a8611081e439425f8c4518822014866857f1886158c8114ce999d21b148118327067a092c69d4ce98d8a0c9c19e83ff1b1e1b142048327067a36243628ccb880a0c9c19e90a91b160d7c66590ce8d8b1b146748da31b3a354c416c611105936763628ce91b4634fc30985c90b8218441fd83ff1b3a143c6d384f7189a31442b185a5189d33a66748d530d8a0ffc1248d4aa15318448744d9f8d7a1b3639a86cc8d8b33a4362840b1aa51b163628ce89a1702bc04f46c58d8a342c6ce84091aa5342e3628d53081209246a246c58d8a33a65ca8d528d8b1b146a98611080a367c1af8ccb21d2433a665c6bd0e6a1b341f146c59aa6027404d861121d61b1422482450492353c699844b041e33a4010812f02191b16202809b077218441228249219234cc1af90a904160e5466582110d8a342c86850eb881e184c30a84bf17ed43a627a859b0af5439e22c82471ab5439630984af0b9a1704193832b067a117416550e3847a3512870c2c10655434e851861321a612aa86dc6110afe160c2c284f521b5437e309861107ef01dc1fb50dda062027a86dc3991f72105a82ec24120b943665988b370ada2cba86bc3bb082140f6308903c87e701dc20183f2a1ab08fc1248d36a12f184484b50d38962357a6dec2471b79432e03b86130c220fe405990cb07ed369e8118da6a1a300ac03f5081880a4202867c35f07720e5a866c26b067a40c2865c019013d43266ae8075209209246a350c78c2215fc2868d710b3a36ca862c4bb0849430e8518d56a183430412282471b3a14346d350c1a14635646ad850d1ac542fe6b18d59048e369a689c11b01fd343e0ff8d0f1a25358e1228d628d7f184c30886d70e461afc1cb835706be09141fb8d5ca17b422436b450d8c22143285dc11b198542e685890a5847e35626a9cd530496093469f4d539aa609246d34b958c22429238ec7370e3a16d254dc61315360c4418b8b48955f184c5578b95063a2c3a85bc361070942d609d8162a16700bc02e50b1848a08ec6b54b3b88962cea286c50d0b05358e1268d62a07b14142c14a9b8c262b9c18a8a9a9a531844694903d1aa942be02a845d021942b60618ccca1571ab436250a980e2184410f820aa14b166c2bf50a380ea412219ac90106694276845816ca0f301ec02f9071a112199a822c0bf01f929763088b170b7229727fbd00d018a05a27dec3150661339680b908d0281334e39e86a58e6e1a92661c16d01fa4144342414d8c3201cc309814d201a03140b48079202e330c669811d19c9359e36d8d0b8d5a19aa57fc071014a08a483849018e521aca425c90101b6212a416c59d0afd194632886e08f270f2421346a39fee1a8a394c72b0e511b7639b86dc8ce309cc14641ff83fe20b4338879315fd33f60fc8cb28f271e4c67e86130c22053c010820f1ad608ec6ac4cfda02e186430a861719fa359c6859045069a0d4482081f10471359e3c986190b9a170430b82cf059241240ec82d90462427267ec7930c3217342e08617065a427467e82cf059241246b34cfd865a184483c8cfd1f79427e11f8d06a08b1844822509d8c222714510831513ad411683c8b169a17184484e89c48f27186430b861100ea01c411a879295ff20b46838671047e342a338c82d03fe2bfc6838671047a3402338d099207e01c482486709acf07641184aff8b9a17043088073202e0cac806908500420b2c10786711acd20b60ff85cd0b8218444168aff208a405c1959085064e0b2c12d826703a628742bd909f142d428619e8d08a08b411412d90271a06078c1218d00a08b07fc193882c95ff20b43089045144120b641685cd0b822bfc68590a104b641e40fa90a2a1432bfc685882d0b9a17043088a21062a0c744eb89ad05b2428a84eca21063a26b283cc61120f20c4418e8bb4a0f318445808315156d2bfe0fa8afe8d5f0cc435786a295ff405c41685cd0b8218441648aff04b6288483c89ac95ff17342e082c9105a184457f8ab7176a)) (q (ReplayFast.packedGroup 6 0x191e32380068c8b191400346438c86001a320c641000d088e03a8222996702c47df43ef80ee0fba049c07101250a7e2ed829e8543176c15043f180ee0fc21fac07707e91526308854883ab015c0ea420f80ea083a104c075041132c603a8fb0841b01d410644938c26124a2a6c6110a9912563098494892f184c24b44918c2612421d5c0590755044602a811082270154089406f80a601ba045c071011502460388090821f0154087410d80aa0432279c5d909e5152e308854a8a9f18442a745478c22151a14ec5db05390a8e2ed82a28537176c14d414b80e6052a24cc61309310eb602c83ac875f01641d743a980b20ea2093c127215932b61b48fcc9953010c7e24ca780ae3e6a651c103197d32860818cba993f040c65b4c99820632b262cc1031951313e0818ca69887040c64f4c3182063262617c103196502360ac808c97a7427402e4b9580aa048c8164b3b89ae009a59cc0c3021701540854aaf808a410a54dc3050461220e01e80a12085023603880a30119201e27883868f8b12ec2154789896a061a1d8c05907611b4625584ad086a125a1a9c0b1084d0d2e1a9861f069519e635686d0867b1a3c0a682fd867a0c9a0efc7330cf105363c48d83029a17342e090170f120b2430a81df0c320d3417e478983be1e223c7c219006a01ea3c4c1f9020632cc11f8cac8d8b02e408b80fc8d77008c1c5468f820632c215ad0551b2d07960298fca829b040c0a682b51942079468442b5829a040c347814d03d21aec17b81df029a428c08182b503b232c215ac103195a18643098617194608c415a46bf80ae0aec08546bb829a428c82541df829a078408181df19611a3e65981e51b05143608280d487a7010c1e9414d829a360c19fc10319f905360a690d4856b084c4de414f807a0284827414d8206053c0a6425981660fec04f414f83ee053a105c0b307fa027a0a7c1030492329a0a6c1f71965040e35f8103041605348409010829b1afc081820b06560b041528327065a428c03b8613207205340a7868f016e10143e286ba829b1afc3c7820a82071afc105832b05820ad419390a30c3218542868073206a42340a6901106aa41040bc903f067e1b140818cc72131040e08181ff19ba355466882591aee00b408c8201077241e2362d08f19dd0536309850d00e6053c05b86bf06560a94193832d020607fc02d9039029a339435d82051105143635f8327020607fc30886c51a0608ec10282011a0e40e428688070afe43341318788900f338c2e086150b96102c2048d1108ce12fc59d8d0c8f1f0cac15a81031a11082e35f86130b9a1704308832706560cb4152878f00e6405c0a7902f0596008405b833d041e082c35d478f8d7e0c9c0818d01047a428468346bf8f1e310c40386bf1a7d201e621878f100d1afe85186be905b161c209478f8f1e20b48518d62905b310c86a478f9a4a310c309861101361e3c0a78021041e1afe85886be8f1f040c84f468f8c32184c34746c58206343a35dcceb2176345a347c073206a053c00a80c5013e029405781688cb70e5428cd03b0cad14361ff882c867f0ffc19f90dc863f146c21342fd95362aba0c6c2df058d040e18f82fd20be063411d818d0206426c6af8075209208f46a542fd831a0c7c17e878e831b0c7c0c6850d20bd063618f8d6b031a143618f8103213635da081c31f0206417c081865b0206354a0c6c24d1afd040e081818d0656143481e82b51b11143618f82590a1a08f484b8d448a1b102487142599ae2102484b418d82060c7c12c818d05fb428c85c418d820609640c68103047e096618f8d6b1ae2102428690d48207103c18f86130b92170430a86170c220e3c08185a90a324044811850f04b20bf469b84f720d6313228cc1030a32196e85190be8a33040c6a942598b0e0bf2081c1030772184c308855f04b20c3c2bf85830a32145c5ea86a117a50966081903d0f1d063611e8d3e82070c7c0c690a30206404485f4103880a102c0c690a307720e3c18f86130b8218442e5825906560a941608467020608ec32d8c2f040a2ce232dcd7b089633ba081c38f1ac23574675835f0206112c33a90ab0729096618f90b1031a428c362418d863e063412c42fd8c26184462c8c530ada313a12ccd5320ba408a0c6c40b063e06346a7823d1af5063618f818d03fa082e84982431a6d06363c78327065a101404d83b9063e18445ca820f041600840c68195042230c411e8d471a4600bc03086570cb61ccc39186bb0d1e433c12c84f505f930c604e831f1ae634a41af802f00c2195c39986bb0c820e540038449089602ec6778cdd025204325cad0911aa91e3e18f878f1a7e201e11e8d6a8f1f0c7c86a46c5863e1afe8528d54863f0c7c36290a3049e1afc6219039064e0cac19682a505821e3c8639023048e345c675811b100b02fc661478f900a091c3c78dbb07f636da402cd5f07f6356a3c7c3ff081236ca35fc31f0d8a428c621832b208e0b0435f8b95204620143c78d59048e434a35fcc430d8a0cac1609039063e428c35f9023100a1e3c6ac83fd048e357a3c7c38f0b82172c24d84670f1d201662186c506560b04851824719d51e3e3098611089630bc2b88c308d7f0e3c30985c10c2a18442e5840b07fe1afc25f84671abe33ec699844b040a30ba35fc40b07fe36e218fcccb0d8a) (ReplayFast.packedGroup 6 0x1b8e31e8fd88dbf0dec147c28f088e16bc2d984e522620a32147c6df0dc61be434c828ea2cf0dec8b2c4c509bd458e16a90c2a2c310d4248909708cd457e308857b2045351e31281651a8e058a8aec4c50de61bbc29943818ac2131c299437f86fe0e0401346bb801a1aea8adc3170665343e03b80751a1d45661a69157849e162a8aacf7f1c360edc7c251539be23cc41db8f32a2a33c9c79a85311e75453e3658714a117131427086fda1161bf28a6c07100ea156c0e38236a29706e415151498ada3b028a3c3030535390610c8e40a28b01dc0398494a287166421547ed83020d523bbc7ed0eed45067d3862c8fdb44843f6513f8aae189a89ec1a70b7144660388073223144ee2a6854f0aa2160289cc55f0c5944de39386930ce144d606d9004a2671384898c6f90d2d4496182807100ea098c892512f80e201cc0b35121860e01c40399120a25b1a542dc512b863a1a82722c21704263912788c7270d2616e271cce39042a3c42894c32b029944860be81649fdb1d1c06d876c901717c47f644fd89fa17523d9c3090f651dc600d811302161dc4890880aa24f193c2c451258ab208d2891c7050d51448600d911d0225202e239880a901f131427047b3837208da3b8c01b022644743b880f70f6609dc40785e522413fa67f4873ea23f447c1575121855e181c88fc6530e6141062ed9040a23b01dc039911b886a125a407c31d101d4466183817502c940062ed9000a22f01c4039817702c93fd62f2827706223fd288ac07100e605923b8c01b02161dc40388073025204bc0b050a9860a42a20cec19d033e1752889c08f061a410a320c18f0c81352e1b08d4aa223063c0d6510f81ce0a8a886c0a5043e413a885c5e70c59442674483bb1d05441e20483aea20b1694881c3fb084d440610e90ff832a082287ecef51eb23dbc87dc34106453e863948fa0a1f3010403747398e721c9287bc4c51f5d43d62738fad9f5a1812879c4c509c943c63e890ef86f61fba876c58b21d7193c39650e99f963e8a873c3ef0a9d0ac628e83aa85570aac2d682b0a1cb00ac03e50e3809603c286ec67d0cd201f20a2c0bf0289199e390866680f741c403d50db80ea027a86ac3b30849434e3218658a19b02a409e806ea197032c08950c988b2431e20383aea12f100484b50c384fa0c2c14e50c188d20e1285fc0a5209d42ee34a86b2a173080c2b18f52a16f130c27050b189f642b637686f28e371c6c2c550a984b60d52176c2ed214b039414e50a383720a6a850c6370c4d427e21a849281eb03140a540ef81ea0034077509d8ac618b284dc5510c4d425e1b483aaa1271b2c38546338c66189a147c28f071b16c42724383870600441c650918092423e1b18384a1171a6414550818ba213ca83cc1c7054141ae17282a2a0bb041c826c5fd08cd412e2fe82c8a0930c0c0e082a2a08f18e431350418606189a81ec27d053d40de181829ca06317f408382c8a05f126c249502d8996151a815c17d069d405e31d826706a9404639386069fe718ec3134fd3899e13340134fcd8c0e3f2e480833282f705ec04f4fc584e60bfa7dfc19504193ec6394870a9f37096c1a64e15898a14da6dec0710146027a6ddc36107820ea26dcc049208536de33286bc9b6714640304da589a2151a6d1c031076e0e5c28c805e9b3b12a46c9c4350921362e065814a9b1302642c084d10afd1a0e03d868302dd0346068814a9b070a9c07e4d7f886a128c2484d7b88ba044a6bbc0c502a2052a03fc03700fd33ae2a98cea9ae7052c81980d3092135c632b80609ad701248274b3b89b22cea6b1c3df00dd35861b6836b0ba9357e0768d5d86160a6a324c6890c91356e1b383849ab30d241a286269aab0f1c1d74d5383ee38526a7c27d0535352e1e183aa9a8f01148274d4580560eec02f8d3fa0e201f269bcff3066134ce33690368b4f015404f45a18b4e16843134d2989861392692c02b00b9348e30784869a3b0c342ac82369a2f03b407a80c7053534462c0857f1a1f13442a64d0d86b20e52684c577013d341e06181128e37193c38d4d0380aa4252680c16f00fa1a0e332868299fb0d9c1c44cfb88161602677c2c3057e1752675c4cb0a9933962a8854c99c7422c0b7473589e21cd266ec4070751334613982f89997013485b4cc787f60ea2661c28b0d261ac4198464781fe19cc32345a38b46167c3134cbf8a9a132c26c81ca88cb119435f4cbb8332072a65bd08900c11cee204836107551cde2ed85d705e508ce2aa8230845f08cc312822e8e6b0d841e183888e67028c827472b8042033414e81ca8e4742240324721a112017238fc04501251c6605384268e1f155411a470da0560172383c6b706650d9e1b383650ba91c0e02e902b20890b3602582cc8def02c4212408d808a0232166c29701e10b1616285c705991afe02c8fd284b3016412c412d825a1afa378c72b0e051a7e395869e8d971cac37b468b8e6e1a2a322c7230c89190639986408d731ccc36546b78d721ada355c6b90d551a6635c86988dc31bc437046c98de21b22382c7190e191bfe38c87048d8f1c6436346f98e321be2325c73b0c951bbe39d87068ddb1cec37f46ad8d5a1bba36dc6ad0db51a2637686888d0f1c3c34346438e6a190a2dac7210b691c6e38f85b48c971c6c2da40078c96001a324c649000d))) (q (q (ReplayFast.packedGroup 6 0x383602c80550b9e170c2334dff8ace0c5c8854ca38b8e119a650c63d0651207e00a800906120c34075428f834e0a3a409d13109cd1ce639c8ffc90231564313408b812e0024045433d80a60cf464c48078bca1dee83b8fee887f085c6ff42a98ef6014c40382a909623864029843f03ea383221fc05300ae08f46fe42a9900e0ecc02982a9087e38b41da91e31c5110fe40382a9076610fc1da8053003200244098811070a3842409c05700a6006400483851be920468f1880d80a6470a3d8c0150012176c078433d80a60cf2317ce9f0c4d10fe3bd8811100e014c70b80530c1e04ec65e8ca309660ecc00a80091d3e03c424186270526116c22991e30baa389c27490f08553014c40380591c56006400a88130c5e0aa4229843e8c5f201c02980591c26183c408813b0766112424142a9900e014c02c8e130c1e1dec71584b3102204ec65c8ca10766005400482a91002116c74f80f10c4e0a4c8f185d51c4a13a41bd881e8553204c403805300b238ac40880571bee01546ed87b105520a9c30187251f4e18bc4064e718f3a39a633887c28f63014c02c8e130276005400487b11c3e03c416982e306511ec602980591c260c3c3d84db58a8a083a3d8c13b013a015c02a8015001212bc22d80f105260b3c3d8481380a6201c02c88111c2604ec3bd8e2b0c1e128c1d98482900f1dec4088813100d36b604e8097102f167c2134813876e0eec1ba81030766027404b8059102612c47c18db5102d204e02c8055002a00248e98f971d9604ec25a80f11e0e0a5c08d91eb1e41201e3bd88110766016440384b1102604ec8f18dac90271dec408880709620ecc02c80190012204c1c28dada3523dea409c8110ef6201c25884b51b5a204c1d98059002a0024078829723c639a41dc91eb1e3939a68f58f1e9b5b0ecc02c801900120e1477f83b91e01201e1d980190012201c6d683b9070a3e5425d8f029b5b016400c8009070a3e4a403c81300b2005400488071f0604ec078829723d63c8a403c81307660ee46d688069caf07d47b44dad8206027404b91e31b5a3df440bc13b102b3a7c8f348079f2a201c8f58f2490270ecc00c8009070a016402a881307723e4c76184b52395204e4098f951d8a12d408d8f00902712c425d8ec702363c0a3cfcf7b09623df23bdc8110766460c40a8e571cd2204c2f086030e4e1a4c36e8817076e121c22385b30ef60a34072879e902f460c40883b3237e460c40a8e691026178430187251f4e395c02b80531be213dc31588169cd3395c8c1881510220ecc02c8057003200247348e7123b611f41c485f909d6143c2af82490d42205a738c8111cae39a41d9809d012e014c7388e11076a476470b4e71a3060ecc8df88109cd30ecc00c800923ca0ee41d9809d012e016428d842b23ae474a72bc8111cc2460c1d9805900a6121c09d8e132352473a408ce5700b2204474b8e911cc30ecc8f1481180b2395c74c84b11cae103c1d9809d012e10ac290851b1022204c8c188150bc2180c39686c706f60ef272bd1df0766395c8cb83b91ce23a2272bc3b323be0edc1dc80551d2a12c474984b51cc2395c4038e6923d7338c85951e98d0e05ba8f3c5a3084d479628a83889d2b3a548f1c01900120e128f0c46b2305477e0298dc700a6015c6e1823d03ea37128eec6030c961c928edc05700a646fc6f85001802a0024078900101d9476628d842aa3af460c8df4e7f8d260a42738c0571ce207d411e8e7ea3ab3adc08d8ef2a3a73e048e8c3b71ef5201e00c8009100d022e0af808aa39f027404b8059084a3e028e6d1830909472e08d8efe8fef176431385570fed472602c80551d42046472f51c7898a47168b486089c0f177c31542fd849208f470f82fd1c0d470e0fa91c1847a38128dfc13b090d46f618a862ea30b027400c9184a3770d7c1f151b98d260a2a8dbc4c309bd44de89b8608a367069c27351af812e04540c5919ca30b15441f84e01849608f470d859b1c01460e8c1860f23660ecc02c8053003200248d78e13230a46a28d7c3b300a6006400483b9076a46ba8dad1a91c2546ce29587d8a3630c141318354a35f461470851ad80a63842748c059235a0ee41dd8e90a35b016402991ab9b960ed46e4519d80aa014c8ce51a987720eec7bc51a79b6e01f28d2c55b0c4d468e2fb82d72311330e1388cc29b470d646d151a18dfa42da8cece5b233a371c02a8053233f045c6eb519d80aa396c0298de29d3f005400480ed061603c272dce5b023604747284e5b9cb6046474f519b82323af277cc11b1df146660c58307030d465e04e80970849465604b818b030e0c1c04e85a30855464e19891918d6e1d0a8c1c60f230545ae349828c9caf046c08e8e568e8b45ac3a251838a56460a8c7c05900aa014c75c8e1302363bd28c6c75b0ea20e4c3aa518b8ab6071c840d0810535462602b805504fa0b2a8c3c05500a63af470b811b1ded460e04e809700320024293842b230646162918388a3073dec29190f0a287027404b9142a3031184098810ca2ff104465bccb70dad45f601e80a100dd45ee20483aaa2f313442a7517786c60fba8bac0bb028d122e2458fa8a2e710dc8b8c3710ba9048e091810c871701341c5516f880a15041b883f0a2db1bbc34848fd91fa036c423516b81b61daa8b4c7270dea137a7ecc5fd0ba9) (ReplayFast.packedGroup 6 0xd640c7464380ae014c321410381160ddc21f82a9022a005c02b80530206207c1af818f0c8747046fa418f807202e402b80531886380c6f78d830cde190c0c781f11bd5310e02b8053047a08fc6f9481f80ae014c6fc823d1c11040e1548103066e41ea3c6c0d702c21dd2081c2a906ee0e443c6881f0766040a40fc0530bb243bc65a478da0fa05321c8c08b06ee0c7e1c88053087e08f418f443f83ea0aa21c8c05700a610fc6fa43778722022c1db82a9027e0ecc02b837723c63b8a1bbce610722022c1db8017005a0aa409f811501720ddc0f88eda87230e4404583b7002e0aa41d9809d012e1e3411e8425022a006400484b1070a1e7e05c8d330f3d2056342816e8f3f311472b478d8722022c1db81150766465c25880170172022c02b8e611e8e34cc62243919d2a022a1bbc18f06ee42cc1c890d286ef42cc32b866d01fd0aa600b80d705524674029808b076601541bb8dd7077239b48cd4377802e0aa408c8e6100a632bc00b80d70552467408a868f01160ecc8d683b51c2e12ec8ca42a980a60ddc1d982a91c2e022c1da91e31c210aa6029837700ae37c40458e611c220d643c686750f3e12c41548e188f3f014c02b8df10766027404b8e0108551e361d9809d012e43140298377002e01546eb80b901ae0ecc0a080ff08924734029805506ee375c045801701ae05043aa844b096238621bbc017005a017473086570cda022c1dc83b7002e01547bd8eb701720ddc25d879f1de6112c689437781160edc1dc8f7b0766027404b805900a610ac8a185a522aa09047ab408b802e015402c878d1d72022c08c802d1d321e34045801700aa016475c811901720ddc40a830f02d619b407e82a521fa016402b823d1e65205602c80571e6609247b7478d802e022c0fa805900aa1e3408c8eb300aa016402b823d1d551e36045801706ee07d402c802d00aa017432b866d102a08f475980b91b061e347b0481580b207d4016805700aa3aac79680b900b2015c02e86570cda205411f8f3e902b015402c80571d561e3680d82a501f90dde00b80590f1a3bd4045805900aa3a8405c80d72392015c77290750cae00b41d991e31dfe0ddc0f886411db9203608e802d1b591b962f186e508991e360458017023a00b43c687210d091e360458017023a05ba17ec4b90c4d022e029805900ae37dc17e8e12802f0ecc04e8097002e10940458e6100b2014c3c68e131c220ed470b478d9cc2022c3c68017076604ec69145c19bca37a41da8de6887f0ed46fd431f9c0a0ed470540178116398402c8053063e005c21f82fd101a014c2e084bb047a07d46f045c1876a014c0fa823d1c1510fe00b808b1cc201640298e131c22378c1da84bb1c2d005e18f808b1cc20ecc02c8053002e384c70883b51c2e027404b80531c02109a154c05300b2384c02a8dd708960274855839b09ea13dc21f8e1a802f0c7c045801700a6016417e40178552126c0b58e610116005c30e84bf00a617043c88dc88b8304ec154849b02d6005c30e84bf0b820ecc40a47918766027404b84270aae43ba00bc2a90b823984045831f002e18bc31384b9102e112c3c8481780aa014c6ec87fd876a37723c8c2a909361f9c7068e61011618bc2e0831f002e189c25c878d002a04ec00480f1052e13cc87780531c4e0ed48e1478d80a63a446e645c18936016402a80530b9617043098c4308ce112c3fe462f80a6005400485db193604ec078443f8b32160200bc05500a6005c3c68dc0802f07c4225849b02d6187c25f80970012444c11e81f50c4a014c00b8dc51c0a37ac6df813b103e18bc104843e8f1b04ec74f462f8f1a3834279837b0f210c7e0458e610766016402b80531bee37c46e18df502760ed46fd8e9f00a6015c6528c4f0207027404b91e681170ecc04e809700b2015c02a8103063e38b41dd862f1e6639bc7558f491a8604ec69184bb1dca046c8f3813b00ae016440f81f1011607d43a48f0b1c7a0864796462f9c5a00c418f805900aa205c73d8e97097612e43178d1f1c553aa600a800901e538ae7498eb89a3f12e4715810302764002317c10300b2397c77a8d1f027618ba74bc09d1cf6025c86a4e7b9c5a0eec18f80591f0207d473d4e93823636b6671805c902f38b41dd831f0766205c74980591b5a3a5a40bce2d077639841d9809d012e016440b91d29d33195c02e4e938c1e04ec15483b3013a025c0fa8e93102e187424d84bf090d3a4e71683bb063e0ecc02c8e6d1cf708f47b54e6d8976465a716c31f1cc2016402b8f791e8607d411e8f648d5b1cb43044485893a1ab433a431f87720edc73082a90766027404b80551cf639b42428755231a112c18f8ec4890b0ecc73083b70772027404b805700aa12147628ea9084e16641258ec8890b39ec73683b31d26183c24283b9076e398402b811b03ea3a647168f449d33027404b8057084e166425d8ee304963c12736c3b31cc20edc1dc8e6d02763a4e1dc83b71cc20ecc04e809700b2015c8e98f31084e08f42d28f569cf70ee41db8e610766027404b80591cda3a6409d846d084a474a736c09d012e015c7498e6d084e169411e8e7a9d33040c1d988151d2b0ee41db8e611ef639f602b8f4503ea38b611e8f66902b1ec404e8097102938ae02b80591cde08f40fa8e7c9c53080c7ce4e258ace13e2328c6510c11)) (q (ReplayFast.packedGroup 6 0x39862b08e60a4230774165520f84ae444a906c2e7069d482e24d9020a413464431647078e0e3c12903c6cd0da9481604c84ae9f27126c7c9520386f62f2a7eec3f31fb943ce2fc85d509ab134c26a46ad8d5a1382816c63b20591bf637e90f2a40306c40df8026a3ff068c7ed51fd85de405a8fdc3a70a1d402e2fe900a9acf359c20851f98d72198a356c6f90d59472e0df82a08d971b2c8f950938bca424a619c5eb0be230ca8a0d1410e211b7e06d86dea327095c8c94c6598ca472c63751f784e2036c14651eb834e47aa37dc14302c51b2636486faa3eb068c14d4e279c4e47ce2628534a3e3069c8454f9f84ae3e7c8efd1df066147be85d828ca3db003c01080f0a3d709c48d051e78aba189a8f2c16302ca478e02280f0a3bf193c35a51dd886e06da8edc2e91bc147661728de0a3af10dc2ea51d38ac644428e7c5631e092f3e2f38bcea39b095c2c550b5827e42d28e5c56118cd472606d82909157036c45551c388060fc28e0c72d0dfe13ea805c2df201546fe2af849b1c0d1cce0b1873302cd46c60078025070946b6263856d0a690f662f583d88ca31944223519b84e217941565195880612b28c6c0170ea1462e2ef85e50bc22bea8c0c10d058945c626781b309e51f6600b87d8a29b100c8a65169898e158429a41eb869e07ac1a85115812a062c88a5163899e06827eecfdd21f9455612b8330a29b0d8c1f851438bbe4012899c1ef09e506362fd818ca227464c3165111a1da3ff2884c40907514416109858a9f5f069c2ef8fae9e7f3cfc1484faf9ffa3ebc39385b1237143f60858466a1df01341c350df8bbe17846105077898e41da86ac5f90ba943168998290a03f15b47ca901f22151e462ac87908c9b193430250b18abe093c2d44cc3862e330a853cfad22c938267048f94a14b3e5480f862aa1430dec5e3462b8ada179c315509384e2477283bc39320ee181a83ec6ed0e4941de39686ff09f141d626185e11f5d4126263856d1cc140b6133834ca03717ec16544c989924582801c0db107d28d651a8fa284d309a404f418d83a60632049c047012540060d38ff184e20a2a7cbc36f22e13e56263856d0a653e4e0b58e7c9f07005c3d54f6b808e410a7b4c24f04613d9e1b884da9ecb0fe420285a89eaf0fe41f84f4986d210041f847078e0e1d0a7a3c1bd046128d61388a348be717cc2874f458ce20a341388a9c9e8717e42874e45860a391274ece9d0c0d3cfe80186089c4b38943534f2d85b20b12792c3051cd91b2e38586cb22c93c8e18890e89e43005c3f24f1f802e1f8a78ec023002203c2785c5d70c6a189a783c437004d0cd619a86069e0b17ac18b862c9e07131c2f091dc9e033fc46684eff862a3ff47f58cd09ddf1b8437d4ee3a14e19c2689c5e11a260e0276eceb31db7389439f4ec98ace1a82763ca350c113ae639386089c03096c7004eb38bce159c3154eaba212371a5efc5630ada2f7a632c5630ada3192750c0db10a12a262b1856d15113a7673f87269d3310e42ea4537898a14dc8b34e97861e1ce274ac43902124132748c56d0d4118ce2eb86329cfb18e425f4e7b84c208e2736c5d7214114de84985369cc30e4c27c4e578ac60dda722c25b047138e64088be29c5b158c3504e278e0a1d043164e258e523ff2706c56722151e4613187909c17005c3cc4e099f624022702c37b21e938060de82389beb005c3b9494b8726252a0cdc19b041d334e669862c9bdf2a242b68a8e8e57030c3954deb8bce38923fbc33d0fed37a67228e38901b01c44064de7805e44426f2c0b32209378618590a49bbb00cc03e4dd58c7646c26e4c0cb23010bb618582ec9b8b0c5c7fc4c4f85c6412219ec053067a015c11e8c4e9b83154c8164dbf861245326d6c0e522c5360e02381ca9a87146c29483aa9a47101c22c8dba9a3f093c1a84d139f62181a680c58f21d6182264dc5d30595310e2f685e30bd2323a40fd0b709c2131460d481790222f842b08be49023159c2b18bdc80f700ac03d448b8eca1a843b140d381a6122a406c05301423f22092c03f0186049407644d589aa009a1bbc5df06ed1e7e1b08cc68f2318ec2d4478d86b60f8a32ac50322f5079605681e480f701ec02e448f8806123425544858196333221fc30923150fde186863910210f662b3862d0e7e1a7c37882ad0b6213ea18fc4c3216e159c85842a980860f640374103830e1b8c0c2408b8bc2130c8b48604802f1fac08182a9002e022c18f84bb00aa015c4068e9b03ea08f474e431f82060aa4029805500ae374c0fa823d1ba9022e1d9808b0206478c02a8817076e0ee476241038552022c18f83b70772398473e83b31cda040c15483b31a46005c18f811901160edc73082a900ae12c41fb843f1e8e08f43cf443f802e0c7c08c808b0172112c24243f780ae3b8c0fa823d1ddd0c7e08180170552014c21f8117091e0c7c25d81f51bc212ec1fb46438b7a16dc233431f8116398418f448f8766348a242c485188910fe081875287ef014c02b823d1bbd0e4624983f686ef1954315418f80663402081ce6106ee0aa400b808b0766027404b843f0722040c0c78424866f119c23e418f822a04fc0c78019013a437c32190ef066e17643c882fc866f025c0049113013a00641f883ef066e188c86f90ef0f1a132c191848f05720acc2ea418f8c86) (q (ReplayFast.packedGroup 6 0x1d489d4f9b860a3e6a9aac1b9248118ce2ac8632a6a7052c24b535180ea01dc675534f846e0294821534d861206e41185209862a4824934534b894a12fa9a4c5d90b7616dc2eb852d03c6143a9a3c0a921f14d1685b84fb034607340fd53438bb2175c9a0c1d30a5946e6287852c871b1bd41c691b8a67f16c414545198a324b1a99ec0a707f2109a814d02909bd4cee125823d1af94ce61c18d84a34f469c963533783aa07ea8fec18123f94cd62ec8382a66721ac0d388ca920b036c48253318bf60b3a997c27304060bfa996c555265713442a4532985e23e6a7b4c3111f3a0cc40fe8f68a64f093c956532581ea125a991c601090d495692a8026a64310d4937531f8c4a059298ec6130c4d4c6e7d69166a6330c7413b82f8a62f158c29a5315847647ca989c40b0afd4c4606280c909254c3e1698d4e8aeb15d46d2530d8c46058a985c5db053a18642ea523fa0e6236a58ac5c5247d2ad65d78b15063a2ad28c8c3fb075d1abe7ce83110d5d456e8c8915a8f4f20843ca81a70f4d4c2605f8146a60f0c1c0b2530580563a4a981c19d04111e7e0598426877f0efc3cf530186be0e5a97fc02b00bd4bf61f08490a5ef003497b52fb84ee0bea97cc99d0ce2271a15dc2c105760d2a97bc023070d4bd60128023050e0d9a979c30d0aaa3c2a978c52b22f94bbe065810ca5db00fc07843b188020da41d852bd8aa64af2975c78d0a654ba68be81fa9537156454d52e78186043a972c0db22d54b8e0ba830723f94b86927802701be0a7296fc5cf0926125c1b891c2a5bb100c1f746e9893a051c33d86e8a5b7159c89551598ace42dc83986f5061e1c4c8ac514f8b12453c26f52a78d424a9c88852d9a13a4a9e18792a6a5af3d942bb8546a5ab0c3c0e682c6a5a71bfc3a052c986064b22968c30303824b22967c3ed092141ce7069073216d4b3616d817506954b2e1688ffea5930b446a752ad898a1be438292ad09c13fa62f58fe91ff14a0e0a3928300bd4b1e1af839486874094104819f0a8d0cee1a1833b0c4d4b162589248a58715142bf52bd8996152277cd2bd0d610c4e18983309d7f073c27d47cf8f9e0c5c3d74e199d7e3be470c52c1802e1f5295fc54507e14af635292bb84e60bea95cc72f20114ade04e853b0af94ad62fe82d323114ace02b80550ba2170c16552b184e6192a6b8c02f0c8235c2869d0d300c1372e02c80530896046c6e552af84ee0c4415652ada3e6068c0fe8230a557410c11c52a98bf64622953c24f069938061828e00863f179c18f52a5822e03fa920c30b2481408631e90209bcb0f246f241238186048a951c3bb0062017a176d24f05d90986130809ea54301347ef80eca53f00fc03750a38612428a94ec0ad00da109a94dc3090c4d4a660268384a52f0a0414e51efa3de49a294ac20f046d39ee0438e7aa52702642bf52918a9232c42875113862a444a947c07300ee125a0ecc2c903b20b3a92ad24b24a91b4603980770da24512946c10505954a2e183817d202d4a2618a8a3ea50f17442e182c8a50b07440d052838cf61962940c30702fa05a2437c31510dd36766ce809ea3931a4c8e4527f864e0b22871c16902ca0314871526b809a03c2923d11d24c6009a916d26b1775475e21b8372a33f17f48eb450d81ba1432621cc43245907260e492469e9b0c2c0b4816501c23d328b6c2030435396e251909e9933396c6f1919f1b8d31668b685349863326462c8c30a4fb084c198527b8426334274cc5f91d313d3603980269e1b187c0b44e419e9a39047864a8d80ee2a3293bc61324ed49e618b8315134549de9258fd8a4eb0ff4256522f829248ba7ecc4351fb13fde7fb8626a1333d5472382191e2531668139099042a3162939c03700f949c6065810a9fef3fdc0b24a8d86c6009a07fc0b901fd267e546899ea4df0dbc1f7526d821a0b2a915c4cb245547762ec92670bb249548ee52478616491a8cad195092d495e92b8a26a4d72dc41888b06a4d30c54199526784fa3f62932c3ed1b81498e21e814924c6470c24b52638922124c1f881491f9d447e2ef911f1ff93c061018f00a48f06dc9279262954b2a94923526381c20a72930c3151529497e1888b6aa4bb00b402f4d7b9af6050292dc2cb24b3033c2ea4a8d949a080c5465257992a080c5b852558bfa3a62929c2090a9949460708026a49f09fc1408026a4970a0c925523180ae48c2926c4911f51118e23184570ba948ae9158548a4970a14013524987fa1092923cb1b063a2aea922c327058d490e2fe8439050a1752920c0e5054548fe2e982c6a0bb121c82e847c95330c5418b8a9896932b9c7ce8b488e070464381523d862a0be2446c311111948ee7078e81023a3bc2552c317062a2a9291cc5f72469031e06380c90ba948de04c818aa46b0a141634f018b720c547804f119e223ff2915c4cb0aaa1534202830d037a08c42cd922aa4670c54706523180aa0c9c162522f887a124a916c5e1187548ae28a8580a18b069c86252138ac63b1618b86a09d87006c909481390260a2a6eccec51bb20ee476152298bbe17945825227a196058a912c0a71ad5488e2ae8f0aa4430d841d64533898a14ca90fd18b0c05347e71691d3061e347a90ec1a71d8f3b1c2d886aca437178c3265219a4020a6a90bc3170661485621b917306e5484e00580f1225d) (ReplayFast.packedGroup 6 0x15147df4c9b8b8a326a8dad1b51f0117262e185d10b924f32a03d269120324047fe540584aa15a42c55403881e163aa00c311101505e6183826502f20d5289fc5d9227d4ffe1868632a7fb0b74815480b84ee202a876d0ed0c091bee06b86faa1c7438c11c52b982ee12fa8d2c5d923491b8637092b8a7f7156437153f98286396a9fbd2af04863e729fac55b060a096c7a353b3860a18ec9d94f5d834e4682724cf4f1c9208547ae53f1a7e2322c2b68c90a7e3158c2b38c86991f323c64b856119294d6e9ad8e0ea7df3bec760811b1c354f0e263856d09f54e666ce83eb013d45062c08546a08318f48204589a282162280fc567203d4d1625d86f6a67f02bc0c551dd809a3f7c07851839dc23a9c08d8df0a24f0b5c6a7508d81f63ad2180c5670601362613e91dc98db159c888417f82fe13f238bc55327311aa618793c28c6309dc38e459b89861cf439f86f50de24d122c9c1a70dea1a4c99f84e0895b13042d591390a910986130861b0b364fc4193830706560b6427e42618656166c9f893ef064e0c1c0b480c5211a01cc20580d304c212b431e85950c4e17ec2c985d5056613f6132835486031c5c3184261a7de0c9c1838169211a098431d859084c34fbc193830702d203147d484a3091a034c2cd93f1211a050c039830f0816157c24d8cfb2626362428184fd24ce09bc141918301c611cc2388139004e0dcc9fa81fd0412098405a840f18da449c1bb8b530d520c02893c6a906022d42354d1270d5131b6636837718dd4fd66758382a3074bb43d8826501691ec61ed84228b370c9c18791830b36157c60786a11819166e193830702d218f49fa8cfb0b2a166c3d8813b06a94fd61939183061e157c28f93f2a3070c1c2eb91830a3a16529f9c0171e3e1a843f24595881633ec9e585828b2713546c4803f0b26165405a53f19f9201cc9f7d307064d4fb608d8bd28b6b130c2f685b4902709cc409520d8c6e0c0c90653eb809a3c741c453e980f2085472053e79ac20ea29f2c00f004203b29f1c0e901c213529f0c04d19f94f7e0518090a7bb158c8f953db86220c745ba53d987f20fba32dc65b27394f5e0b2804502c54f5610191689e0f03247835385a70a3cb2891c53522460be29e9c5551e494f4607a911aa79f3f4c0e393aa9fff0b5c7ff53cd9ac20eb29e5c63921352ab654c8aaca2ef15342029176a79315442aa826ca1bb00dc86e8146a78f04e493053c585d2490284dc61121354b2e184924f054141ae181906a85ab0c0c964804b2595039e13e82d501ce0a7a818c27d05aa40c29e1c1fd05f14f061868162a38b177c2f08c510a3e177c9e08c4b0b562f541bd91c4a783177c2f0851518a1477e8ef858aa77f0c240dc930e98ab0c0c13e92c905a231541a6490381b6240a9dec0db11f54eee03b8403013d4ee630e862506994ede75e8e890232385a9dac5c50ba60b22815c63d060e40aa9d9c26306994ec626884cb0a594ebe30b84f2a29f156421350238c224c4c811501f8986453a17bc14305ee125c1f0901ea0f30c2414080e120f14a6e2ed929aa75b15842c453ab8ab613ca9d4c55f2579447e18e827701f6447a817d013063a050c8178738a44f080c98c51578aaa4cb4118855f22ad3fce9138140911b1314849487d84e24b943938fa490df17442e182c68cff04540778c988cfb0c1c7f9467990de223418b831d10f919a618383508007051c33f867d0cf219a41f1800300f94e9e18192ca9c6701245464e318af61604202854c9c5f38bc719823d03ea38c29d2c031077601829d1c503220d4e86230810ca73f00c41dd8cb6a73b0ee4030465f8d12197a9cdc2df06954e6626584f28afb140c6a586550afa14b41b6855309e51f16058859907fe1f129bec36126f94e06097810c865f0cbc0b9509581664252717d3811c5d018e339865d00c54e5e2a08390a72b140c8645393802201ba9c8c6db08214e3e1da8d0ca71b0674107538b88960e623e2c3db0f894e2636d8674a70f0d6c1f2538583c20d2a92cc0cd24b14e0e00690cc87a704c41e9538183ce38ca9bfc2292449140625a846689fb140427e537d878619529bdc30d010e05a29bcc29b1ffe012c0765377a13e2fda9bac55904be4d3255acab516ca0c4457d4ab395ea2e9c1888b5c953b2a74559831d16252a7618b8315153949e655a8317062a2a7a4d2c45f08aa175244dc89b134a26d418e89dc913749e44d9831113952236437888d113521be437887aa45b2a9491653739f462bd29b8c31d162120d641a80db11b947568ea8e10996f32dc2094101823604029b7c8ad26db036c539536b882614c436a86cd07c923fe02680f2800b00141ca48499092036c47f486f90de21c2750cea1120d17ce26885f2895712ac368809ea4c302b494f4b8b862e498259fcb3f15be0c445c54bcf8bd22f3a3e8c0170fa14da6072912e99cb01dc03a8ce4a6cf095c357536580e201cc0b08780a6c73e8c7f58f9c8f6701c403a87b29c03156c7004d1d80e201d468e53619cf24d7e11d8e76a2b705f40764dc5a2b63712009c01300e2007c005801d1e991c3e03880750e1d1b46309809b0da108de03880750c3a187c11b4e65842e0854732535d8aaa343a8bcc07700ea45e2688cd110a954d6e778811b1d694d6608c8e80a3df09cc8f75357827203b289dc09b00ee))))) (q (q (q (ReplayFast.packedGroup 6 0x36400b87df05d61f3c3ee830b0fc2005c3f1859b067a121c31c913f0f7a1f6a3f0c0d9002e1f3c3ee87df05d61f8c3e682d30f563e8c3928fa70fc237fc3f247df8f9e036400b87df0b360bcc02a8487090617f43eb8801894645823efc60f01b11f3e00b87cf10011f463f584750ff11f3e00b88290f9e13d428d882700b2015c3e888310abe158c7a184d10a3e1f7a418c51f106120a628f88289063180400b87cd0fa24fcc18a87be90531124300859b0905209e3f0851f104d200628e851f0fc51f4628f87e48f9f147c3ea47cb862249f47ce47bda1e2022a3ddc30d04611ee62f0856121d9166e2cd87ea8f4b11c43e8459b88ee1f4206cc0d90b2b1f443f584770ea503663e8859b0f9a016402a8053002a002408a859501e232648d79059096a11a406c87a51002036c10ece511d0a112c74540d98012045400a80f108d2015c06c87b901b6087473547b980a601540048115002a03c464c816b00ae1ee206cc05500a6002408a801501e24edc23483b31f461c9c34991f70f3a03ec6eb8e5101b245fa3dcc7970f3a0b147d2830f1f9516563dd805300aa1ee470c8eaf022a467474f918f00ae460c2ed859b0f9a0cf43de935b0e720ca464d92b32552499c414848109ee16549f747bd80ae015418782c50f7a505418b87a88f731f3408a87bb00aa014c2cd849b1d76120479184bf246232849ad87b90f7b1ef418887ca8f73015402987bb0f9a3aec08a859b0902126c7918e7d246212fc650935b230e1f441d987cf062e20c43dc4f2387b61f4275dc7d108d21faa757c59b0ff120c68c7805500ae014c8c1844b08221b5436691bb0ad6090c75d93ef256e3aba3ddc59b0f761fe23e3c639286d1eee3dd80d702d61f343e388310bca181c3978677023e03ec79187c29063025c08a818b08d21f423e3c16b0f9a015c02a8fcd0f591eee04b8115030a062c0b587d10b361f34861846906461eec3e387a9280e1ef23e3c7cd0b360c8c3dd80530f8e4d6407d8317167d1f1e02a8ff51d6a0c5c3e547bb80aa20043e387bb10620c548464fcd858a462418785dd1f990a9e15390e89f070154029814119324632790c4750fd5166e918859a8be7130c21885ed06f640a22cdc5270a463e0c29587cd00a63c842f580170fc21f6c2f98f050e82193c2c5824f0a3a166c3ee45f380b2015c2af85670ac61f742f987de9e4314ac7904f838a563e0aa1bc5592535470626191c082ff0bbc0bf543583ba46e2a19d3030a9950c69e0814ea85f186c3118354a85b04c40884e37842638da937c489080649baa15c56318592b7e2f18adea4ab467c92a54298c261754a12c43d2849509e0bb93c0a84b10ec0135023a0460532a11c5e10ac23ec411d90ec954b132c552541f8aaa13641038548a82312c42115359a6b2383a8a5c30922954afe6328c689b6f101495f407fa71e36dc03f5409847a39e29dec2491d01087674483b308221b5c36a90890d9a090c11e824b1cee39e474693bd1d0a087473393f107be371a10ec195043a0834a04852f1d0e0d7c1f253f1805e45fa9dec24b1d1a08f473c82431cee0ecc02c8409079a371c86d80a5258638ba9c1cbc506f630427d8d0091f6245a2942c4d707da153a8a1c3eb228545ae481884c8a7b173c29e84969ccb39947175143894a1252276c4ed070d4136295848080bb00b408e805c991f4fc46474d9fa376367c9634ef985a6430a552c1bd275525b60d185b89257081c26c9284920f13640d046a386221a8ca1049018b5a45aa41bcb8b164d132641b84c9061a25b247fcef9066523ee480833291e7008c00880f281ab042406a483788da20da39ac04f0e6921460d781bb004d21167ef88fe906f1324186830911f60c24235830d099225c44228929238a4ef480344c9861a0c24182941f099220dc4a0893f124223cc41e827301b6450a41bc46d12551326495846d1cb6050c1868309154a132441b80db10a113265528309061a1324428c90711e216ce7fe83150e621a8435b82411f791326186892b1cb6050c5528d8b08d2128c31189611ffa450ca0887270b6609bc13889230dba111c484837b0bfa3f64264892c906f214441b941110752a96186941f125611b418484691cb6362c2518d7f060a10d4311861913222a942fe904d22c24e0c2ea84d11e912416482884ea70724ac18680d11cb52a96077832505e62a944278e811b163ad4a0d811902964e0c707492b981e508c495830516f524ae21a892b0926126ca0a8b2a92570c34a0f895f061a0c241828143181e24ac5bd941114e1508ea0f830d12bd508618892faa83f11ac1868954a83b3dcc7aa85871eed3f960688fe5029550467129410a8373a0477881171d69066e0f1819b045d506612482451e4d505e12e84aaa82b0c5439c54138296396a559c45d1b16427a54eca9d1565504618a92baa7a703340894adf8bca177c56f53c38bce4f0a994c30526514b5e2a892d6a4c700849314e7b860e39ea2e4c5bb0b9140fe30893d2986340fc618535585d24d52979c61125e52a6e1318a9aa58700ac03052b7880a4b0a8c2d185256d310e3008c42a78f0f749e345758aa215d292dc28524b5503e1829294a4a715449295263801a498a395c00d0e55499e2ed92669fb3184c7ec4c438bbe310aa06c5470812027aa05c0a31b713fee0258ffaa813) (ReplayFast.packedGroup 6 0x7f49d440978aaa189a02bc1510309014e225807e803300240749250802f030c0864015a4b20432004c0530032005400b82e723460c0c15187eb001211e419e8d16802f1fac00a846b002a006417880170fd60054790847900ad014e00c801505e2025c029801523c24b0204bcf210029014e00a8f210b36025c079801700a600640be877281e7112423f40978b36005c2248057812e1d4202ac4c71cc1014e00c80150c6e0c0c80a401581e607d407982ab002a07bc00c80f300ae01540298ea51e1237b408d8ed9068209247894015843a005429280f303de0a9a155c7eb0346005400c92c905560cf6195902a854f006410e851f25920cf43b187570eb61d3c3a6844f0986402439386f50c62016622091b6802b0874079801904b60cf429280150e921d5c3a581a700b10056004833d002a03c41558019233a05f43f54059867a1d8c3a58a3500b1087619e8487067a08748c6405980b21d3210ec2ab1e3e127400c817d067a0054004919d01ae03c424182a70892005c8c787ab1f461c9c3eb86dd09460872155c2ab0fd611a46fa42ab8f0601543a98057003203cc0048015067a1b8407582ab233a0d0416287e70f3621f43d642ab8ea61e0c19e86e10e8a0166959801900ae0154796830f01e6099c19e8059055617ec287855f09151d163aa85e30e8a1d323a9c33d0ebe1d4a3a2c74b04e21d14802475f8f06006416c86e10ede1de443e876a8dc303cc00c830305c61b840f782a28dc30cf400a800901d90cf63f580f3003207bc19e92c90b2b0cac370433d8ff21e942ca876501e60cf406b84770ebe3aa23b2cffd0c06178c401475f8e4e1b743af844708621f9a3afc72d0c9e0dd400c830703de18f412790f10a2a1fdc38b87f10b1615843f946e185ca0c0c219c63d03020d3a079c0f300320f6c370843301e60f6c24e8f1e8dc303cc1ed8df48b2b0bbc00c4433866a465a079c7eb01e610ca0e3c1c7047103ce00c863d06060b8c1a680f3274e0caa227c5dd231217942f0851f0f6d10ce3fc84330032165437082d90f2e179430387251fce0bbc3a587eb003218f42f284690f3a10c407d876b2416113a370c05700a607ec292851f03461e8483a87a28b2b1fe421985950032015c02a80530dc20b6479681fb0a520c3c292851f03463b1c40d88231d922062370c05700a61b840fd85250a3e068c3da90750f6d1b8600c82ef0e9a036c89b87a88c5f18f40be832b0cd1165621987f90b2a179430387270a3e1bd42f2801900ae014c3f887ef216e068c0fd82ef0ea6036c80387c08b2b149421942a7a5660a9a079c019002a002431e833501e603b418187ec88673c7c219849d8032005c17782d905c646343d587990bca036c80387be88671f6400c83351be90cf600c805500a606040a043358c7a0c1c83742d181b6401a155c7630ebe1d94764875a854f006419e805700aa0b4464d9266843b006402a8053002a00242198e8b22b6386208fc2030d95025e08a80170faa006404b805900aa005400480f11c161fac7c180db02fa1e2410e40d98286508204ec561239900662ca87bd0fd611a43e782ab0ffe006406c87d1054e1c9c349809d023e045c73882d3039e1eba155c0d9023e03ec15587cf0f7a006408f809d022e046c2cd8053002a00240788dcb0496373c6e8852919f50aae16987ac813b1f343e88019066a1f3c3e887bd0fd611a415387270d2602743ce80db1cd10a9e3038fa50bc21ffa04ec019023e1f4406c87cd05a60a9c3d740198fd61ef41ed811f0f7a11a43e887cf002e016402b80530556045c08d8df70032112c3ff86e1086500660298057023e0aac08d859b01b2045c6e18e9f1bf618bc0b58775067a027404b80191bfa12cc313849d1bf20fc41f78555091a351a24ec05700b2014c6fb801708221b5436691ba859b09543dc42ab823e1dd43e887cf0b36036400b87cd067a015c00a82ab093a1f0c08c87db1dd239647758d151d3e0b3425986271dae00bc03086570cc240ec36d84170fbe1f7477347df813a025c02b8019230a0fc477693c90b0e3b7a3eed3010bc209542b490ec8fb7015c25a8f4b1ce6056471f802b22fd1f0e02b80531bbe12d46fe449d823e1ef423487cd0fa21f3c06c801708961ffc2f086070e4e1c9436e869b0866036c3ce82d30f5e4abc3e14433893a1bac8308d0d072a10cc22342ab80b2015c0298df71dca0464737815102b23b3c71e80bf2586195c0ef8146823f015c02a80530fbe374c06c80170f9a047c2cd80150f7a047472782cd1d4600bc03086610db61f4415585e10c0e1cb432783db0fb63ab208fc7d10f9a0aac2f086070e5e19dc396864f00ae015402987df1ba6166c00b8e9b023e416401687dd1d590aae02b805500a61f7c6e9859b002e0aac3f08e9b0e5e416433b8ead023e00b48bf42ab8f9e015c02a80530fbe374c3e687d10f7a166c06c8017002a002408e87eb1c9e11a416680f10ffe3a8c1698fa50bc610c401787b70e4a018434d8fe70cae0aac22786e7062e127a3f0c7cf0fa21ef42cd809700aa00540048fa51f461ffc3db8469256a062c07887a301b639323efc7df0fc10cd62f1823d06691f863e687d10f7a1f3c3f58469049208f490d87fe8fbf1f443e685e10c0e1cc435b8249047a0cc23eec0610cc21b6c3edd405082d1f463e887bd9bea)) (q (ReplayFast.packedGroup 6 0x465c496891b22ce245a496c6a5202624b449791a38dea459a8cbc6f50cfa459c4c5518f922624a441885e50cfa4c6c4c5476b8bf2147c30085db232e255418591db01ca4f142e685d1050244bc0df876b074a463c0ba8169209e4a4ca1a518f8c02463a8cecdad12a9465e28f93229bf7147c6fd518f8c7e479a55bcab7231b095c7de518984ae0cc490b925ea30f0c5471651858c26479a4fec9fd1882080c5a051618bca180c393870922b713148e9823b262d44fe2b187130e7a4b642c55135898217448ff84e0a1e7485c2c38ec4a1e3158c8e650ed921e256c49b921312c11e7617487730f39436e0be9281018a4c1a86ac8c7112a473c4664ff3860e0bbc0ba8ff2a18729dc52d91cf151542fe77288ae8f3b1e7401082a6a17731e463a8fb5190142562518feaa0830c2c171817d066a3f2c12d8265004600442ae904f208240340b2508d8292396a6f7cdef14ed08a611490be927b24744c388e9127a38a4498506f860a096c6854add8bc6179456e506d8ac631da82cc2711545414e4668875062e2252823c3ff0afd014e7b98f6f1d6a3db472380531ee93dc67b88ed10006391a042c1c5010a08e27fdc00f035e4aaa11ac3050ab208d454d4ab5a4f22ad256dc5e115b53bbe7148b528cfb3bbc57a40d181a203d414e45578aae176433e4ff995ae3fd65c38311166d3f2e7e981bf03623f2a7f5c435245e43f27e9c30b1aba0a8c07487729f9b00641504fcb861600643b9829c9f932c2c9138b808fbb09fc3ee4fb58ada3b123a8c2770ea12b6e2f185e515b53e9660d8acf13de2dfc7768b2e9f0708d41184af18d4a1adc3e54a1198f22bc45088b591dda2e8a7b5d205097d3d5e0e093c49e9b181c7f59318933b29dc4ce8a4b244e2a3a7a5c9d31742489c5894f2d8bbe18b2791d241090d2e666348b9915d228247768b4e9e4301249404f1f8d221a6c7f04f07862e389a496c83112592e2e17485db23b60c2c07293c50b9a2e2a777cba718fa28545ae8eed84064d8a772c5e51dc93bae57785710d413ba64188b569dcf19cc07f4ee584e244d276fc30d23493b660a781689daf023c98f4ecf818e03b275dc047009605a2757d38502811e6e2ec8fd9099e1e6a756c6a118053aa631e8fb29d4b0c3c8154ea383824c3a74fc25b06693a6e0e181b3004d3a4e24d92fc838f156c0e34e738616411a6accd59097d39c6210841b0b4d39be00c8ef88eeb176430884cb248508d67b58234836f06dc266877498273ff439886b70e4e1a9418a8f1124f63ef229acc1113da304c2b684c70a6a080c5964e699dde1392730c00d209d39669eb904f260d0d0e1a1854a9c9f38fc1654e4d809205a271fc27d056e0434061829c9c7b0d848844e339d7a046c70b4e0b8836027a6fec01902d137ee30084829bf30fec9f34df78c0211f26fac4a5013d377e0c182d904ca0d2a6e9c285251937462dc90bb1f79373e252849120420f9c1f58f569b970c543504d9d84fa4e9c6ce80c30595370e92d926c9b7b06fc0734d9d8ed64b226c4c7b521a935ee2ef83352056093c18786030e721cb424d864f280640826b9c4370f5d13f60c184fc9a6f0bbc2434d0b85de1fb25c5c2811715342621a902e99430f846bf4bdb87da151a5c5c17702d20fdc836814f1af639f259dc23b1f792aa62b88ec4951b080c713487da3a6084c9ee46698c7a05f4334485185c6452a414c829179520de0fe84ac8fdb18f43f64829963e20a455f8bcd063a3ff439387250d4a1a6c98c8a650486466a414cbcb1052250a418c31d04ee177c7d187270e4a1a9434d931904860ab2414cb1f177e20a45e68ffd0e4a3e9c39386a5157e0c748098ff90286126c84f84930ba647642414829963e2f347fe87270e4a1a9434d85df16e62afc98c8243255d1b862b186e0904715e404f481b9036208c5544827805e3a4a411c81b27b62c2240dc83706222e2c56247558eaa369240cc19d04191afe6b086be9027080c8f948038ebe08ba3ffcd3728011fe626080088fef097404f47f3813206123f8c27323e11fbe155854e82cf3ea40b347eb81a640823f3cfa9260d1f960d388128fc70ffc21347e183e63fca3efd07514d11f769f282a08fb7099404f47d9814a0242004c00928511f5e00494248fab002492a47d180123fea3e7c00910a11f3600494168f870024a0647c180124e62134c00904d11efe00492ca8f7b00249e747b780124eea3dac0091e0d135600484d48f5f002487947ad80124f8a3d5c0091a111ea600490528f4b002471947a3801242523d0c0091fa512ae00484aa85db0024176479d80124b823cdc009248d1e660048d9c8f2f00245464783801249da3bcc0091e99072600481c88eeb00246c447738012493a3b7c00924951dae004920086ff00241bf47658012436a3b1c0091a151d7e0048dbc82f700240bd475b80123f22105c009041509ae004826a836f00240db475780123ed204fc009013d10660048418804f002401347018e121c023aaccad0a1d1d4e0d1880e8ea3080c891474f9ae612523a6c0092042425419a4699888218c22dac6990b691d2e26892908e9307f42a4474584e6429c22290048dc3193c993858a8dbb0c141aa459b8e26473224ed20317b5122e0049425259e009a227c5d50557002459d42a78012486210ec0090362480426b942881e7) (ReplayFast.packedGroup 6 0x179436148678d12219c0b38b9f0bca180c3928fa7174e15b454e910a90cf179430187270d261cbe44a91f714b11a2634481670bca1cbc98d8b7290ab0bcc166c52905991b0e138891a8d131794529888f01b6401c585464988d225521bec98f1f6a260a166c25f0ab22462003c2cd000e2b42166c2cd0c020de62928482859b001c5f880071162001c166816715b6180c1bc87250d36500459843798e4e2b6c5d48b891742130c2188631162d0b360038ad1000e18243938a770d2647dc458427b8c0209e6294848284eb093c0fe934c832709c47f790bf08863c0a090d00311e9001e3008483000e14a45c5816702422b4c1668ace800f048456385250a5204841d9851f0862178c304872d0c9e1c9c56690f7098a429c1bc837d0e3a28bc5698acf032609d49d69391000d048609088a71716048413c81670a520ecc29282891f461cb432786ff0e4e17945f6870921ee1314853837d17e62fbc04e8fb10ac20e040c884f9258e06b60d686890d8509e60908fa30e4e1a4c8fb8a6c82432e2c4338167024214a42188525115e0a247d187270bca131c781863104f609e44428fa30e5a193c2f290f7214e0de41be86491112027442a4649842219240d6412190ce0ecc2928b8b1f461c9434d8167176a2c042188fa30e4e179426290a706fa1c74222827b04f20482433c431187a37ec29288cf10ce223446248cf898e30d2434c8cf10d209c47814c3d9bf63e8c393869323ee2ed453a4c35a12621925dacfa317631cb437f85e508a12e2e30084831bf61cbe2948b7f28462e0a33bc5db1ce51146263856f1d7d0486301872f0cee1c947f380fb08a204841ac90d29603231461a940116a924661188239194e4ba2488c91d1222015448c4afd990a095c50b4aef898e3ec42b087b903fa13ec127822f039a4ba2042c30901092ba66d68b8a95cf180441443718b9e0dc2572c63726512b8e011926295bb0afc9e94ab7a2ee15222bec4090af92a8613e93788cb70ee432d4a85849e4fa21b8c371272d28468139302935f155491547bd9b7e1ef202ac5ed00a907260e48fd2935b2a1c5198a85242629624c5ca7914a628bc9098a7c930f07bc19a497f809a345a17fd2e7021e0a0481b41678a360bfc0b3935512fe41bc4aa497f85fe4efc0b39355125d059e17f860102ce06e4171885104b625bc28f83091a2e0cd4243496f808a00fc0cd81fa90fb17e42e8887d0ee5059e6fd82ff0a2a147c1c1816721464efc14085d10b8e174c28f851b0c0224bc46c8fcb074a0dcc24387bf1fb9059e17f85150a364efc28f81b903ce37ec49783250612176c30487270e12059c15080e901c21dac6018b790fd22ffc3d6814d0bf236244d281a11f5607f454e831727ba2b8a0b3c92f070617e430085d30ba20a0414988d902ce121c3dfcd7f1e9242520b3c5f906123f740b380890f7e0e948eb493d82f6058a370cffd0dc21cb217fc51505fd24be876895c91b34a3c3f4480986ce4a6217fc51b05fd1cae7e489ce8743176c9f091cb19f90bfe39583a11b5a0bfc4ae472b87421cac2ca82ff18151cae1d082ff0e562b745cc86030e4e1bd43528a11127a0c2c07293c502ee068c0b1880f02862bf45b3942117611cae1d082ff08da2e621d0c601074217ec13e81d305a60b2c404830325921cac28f9379090e448482048098d8e0e8617f92290742180c39386a511b21ddc3d790411011236691486030e621adc50888d9157226bc5518b0504a23ef246cc6030e4a1a6c46c892f10622d9a497c6030e621adc392891b04ee2c64762892d8482485a48dc4c5214e23a6220864a91b323645dc8c3d28022dba1d0c2ff245218041d082e309aa180c39386a5067a202226ac51f090d0e8617f92290c0a1c9c35285f90c022e6449e8a1109aa10d484a83a110524c6c57e8c93205e2d9a404c931130e24744749227131d1ebe5048c6915d231bc9138b4e89ab314c5c88ae5168e3bb450142ff85fe17ec13e81d305a60b1c18784d51b5a2584716895a89ab0bfc13e85fb05a6074c16382cb061e176c3d786c706064b2416a8e3f0e561a84716855f0ed6202416a82d303a617ec6ce84d510fb0e9428747af84fa17ec16981d3058e0b2c2ed86c706064b2416a8e3f0e56300c3b5c613223a10d43d746c784fa17ec169853783a6491217fc51f0c0220a417f876b0a6e19f62ca8df68a6f19f456f85370d8e2b7c7748e0503464f14418892e8cfb2b7c33e86030e4e1bd42ca8c6112aa31ac3a9c753278919f656f867d176a4c6c580476b9bf60bfe3b5846d05fd1b1e48d8aef278a068c70245379ffa1c9c3848e2d0ac6474c98a8a9c85ff1dac2fc851f0c0220a4363830305c60bfc7fe8d7b0e4e1bd438485371236237c48b887d101d14de7fe87270d4a35ec31e853722c224bc684896e8a6f4a9c2b1897e85ff0bfc5808af5154e26cc1018ae7194214da17fc5e50c061c9c37a86a505fe459c19e898a85ff28545ae8c7d040609dc62593f905fd1b1e49691891ffa1c9c39886f50d6e1b1c775916715422adc4d64eeb953a3baa363d1891ffa1cc435b872d0d8e1c9c3528ee923460dec8c78e5b212a050c1c79013077a43cc58b518f90622d12774ca9d1c5a3ba28c4c67d176a2c041bd91c6976b179430187270e62468c35b8a2123122ed2496c6090e4e1bd48c78e5b0286))) (q (q (ReplayFast.packedGroup 6 0x3e7411d833081b309d426480d88acb093c7a344c988da001a06cc56501b213240b389591f6a25822b2c0d9061609d4003817701ca058c86581690aca053c174814086fb0c2c4aa427592aa09d41be80d884eb036426480070d86255413a872a8d8725542b2c00726aa036606c86c3125d036606c85650a42262a2b2c0d9099214843a987bd242627dc2f286050e5a193c2b291cc8f7b27cc7768b328ea7179430287270d263fbc51a81a304e21cc435b86a50ab60c347b4851508863c0c59746c38a42036606c88f70d86255a06cc0d914e603643a9800708ee179498d8a6481b31d4c2f286050e4e1a4c7f780d70d86001c2f284c90c0a1c9c35287bd284e036459647bd89922cb477689ec8ea730143618a708e572d2c7768a068e53131437a871d101e1c2e13791f4899324dc003870b1eae2dec00385e50c061c9c26487290d4a1caa394c6a5284e050c5c39013161513262f2860501ae1322385c00716f611dc2f286030e4e1bd45be916716e5132639386931fde294a1becf57000d09d62f286030e4e1bd43a941938c261f1a003c19315a2064c487800704ea059c0c9921f0e4a3e9c1be8ad3152e2b3c9198ad686fb2ae40d68abc800f14840c9800704ea0df426481670f7a1c2c3949009159d1ef64d48acd152e2b241018ca11c2913262ed83f7064a053213ac19304ea13243de87bf147628dc8c38a288f7f1824396864f0f7e215432d8853182621ea42ac9a321e22a9a3dfc8770cb62a8a3deca2b10e2036c89b8a928cb7036c89b44c98a42196a13ac60105e6064c00384c90c121cb437f82750cb606f42ad85150a4a24641278ad323162bbc8e98afa8cb70df400381930c121c9c349865b146621d4344c0db1e89196e30487270dea11a48b38ae686fb064c56542758c121c9c37a84c90c02148413a81a3101e2b320d6d1d3047e38b20c9c1ad0326256a0d6c65b02ce06b40c9837d0bca180c3928fa71846306c6ff8c268cb717940c986030e4e1a4c0d68a771fde0df400387251f4e1a944558bfd1cb61efc0a185f928422dac5b38dff16bd0e061ac865a86fb148400381930bca180c39386a506fa0e040b3868910aa1ef45ab94210286396c62347bd82ce1ef242acc5b0f7b179430187310d6e1c9c35286f513e2306c59887cb216d1a261c0816703262ea429085e50c061c9c37a8ba1098646dc34c8b1687030df42f281930c061cc435b87270d4a1a4c53b827105160e0434487cb0e5f47dc4434689a3ee21721c0ca7723ee225a1bec1ad000e13242ac85e50326180c39886b70e4e1a941be81b91ed22cc21bec007099217940c986030e4e1a4c3008a771fe2068c13ac51b10a906b65c081938bca064c1c081670e5e180c396864f035a1a241be9213130a027447641ad8e5e0e040b38193035a156c344837d242626147d882750f711ece6508d128d13064c49b4381832606b434483810e5e14542f286030e4a3e9c396864f0e4e1a4c3de9213130a219c04e88dc870318040c981ad000e06f428a84c910aa24ba0c9c1ad0bca001c39786030e4e1cb435287090c9e1ecc0c9816710d22234909888f112235fc72d83e102860e04a108b649123281404e8c50911f3bbc505488d835a1cbc3d9819302ce21a44468fb510622d82446cb6f1dda2892434c1c10616179430187310d6e1c9c352855b1ed221a49098b3690d32aa45b741938f661cbc0d681930a2a179430187251f4e1cb432787270d261ef49098867218602744d0486784e23fbc8fb84431e06234a3dec8671fde47dc22188688327180417987b30bca1cbc30187251f4e1cb437f87270d2606b40de85150a4a064c2f287bd10cf37bc7828a8e8f7b2bbc86147b38bca1cbc30187270d4a06b4003868902ce1ecc3de8bb1111d1ef64ec8bb9244e2c623d9c1c10616179430187270e1218042ad87b310ce1ef40fa908103920d8c6bf8b788f7b41e4292855b0616071c9a6808903fa1ef48488d7f172245a45c748678a4a121a344c72f035a001c34485150bca180c39387090d2622346bf83e110ce0e04447cbaf156a38b2344c5e50c061c9c3498688911b29548fb88908d131a2452b48679132297c1688b188e5f14840d64689a3ee224a0d6c1ad0e5e179434486030e4e1a94433888d02ce22c485d8e2924262d72446c5e50c061c9c34989ad111a47dc90988c890cf179430187270d4a229a344c1ad0e5e1794003868926362b9c7d1872d0c9e1c9c2f290a7098a219c0b38469173211043188b4d013a26fa433cfa30e4e179485386c3098a1104234863114891cbe0d685e50e5e059c43386030e4e1a9444788a6916328347da8a14914f3d2c5d34867800e06b439781670bca180c39386f522ce2b9c23485e50c061c9c352872b1f4a3ed4607472b8e562e1a397c5e50c061c9c34988670e5e2aa4446ca8723ee2332433c5e50c061c9c37a91670a522b9a0d6c88d02ce06b4433888f98323ed4608488d835a3e8c3928fa70e4e1a4c00384c9111e223460a488f8c02146c42a81a3146a29ca446c9ad23ee43520d6c867000e22340b386c30bca429c87b931b098a3e8c39684c9042211240d6825f0ab214a49568bcd0ada4e0a0d6c1ad1842484c60e41ad9f461cb432786ff0bca3ed4615803b0ac23ec49d684f9032206b49c7488d8d86179498d8a650a52262a361cfa30e4a) (ReplayFast.packedGroup 6 0x47c29182e7128a0b8c46e877705ce0b8c08f81c900220c0c24380e509fe49024b1cc5f0e7231824a2c175090d22ee2ed852d1ae63f2a08fc11f05ce0b8c45d891582ea2376195834a9177047c1718303090e18dc48a4891802217442e385d323ae119c2478732910322ec243411f83de047a40bd3591d6913fe1148168823f099c17182e702ce1ddc7e98265023e0da43cc8bf6823f0b8c1738d5d0b8e0c0c0b3877724823f4c151848704ca147413f82090ba2174c46e8b95013e119c25484030816153c1b98375023e30144fe8c0f1882158c365411f98ba4afc5a78a09023e31a2173c30305c60b9c2e6829b037213fa3a8cb950a0113fe18182e312aa18f417385cd05360a7440b883b05ce0c0c17185cd03de0a6a173c2e72592059c2fe82e304fa255427f921106061fb444044ff85ce2554171816708da17f413e92c9060621ec0eb82ca85cf0b8c4aa82e7060618f448a42e783de2554171816709fe096c17344ff8eee451c2e385d306060a8c31e835511222e5427f850085cf0b9c17183030546451c13f820912aa13f43bb85d10b8e174c31e8167069e2e54280809f074e425c1d1917b03aa153c4ad875122a124661bd8f6c89ff176c497804b052a06c427f8918925f14240fd4927858e075c1a548e59672119a2d0cb95252e042a135c5a104d640821facfdd00460fd2464c37b119109ae253826a911f13fc4d247c38996154c3e147fd8ffa23941db83bb1f211ff67c68e1d07723e2217fc2ff0ff9170630884d112310bfe17f85c1022e223a48cce991ae6009a2cfd09722f6370217fc11905fe167a447d1ab1b99167e72e83b71cbd0bfe08e811b1ca60edc72a42e58b3e0bf20b3c30305ca0b8c0b382ff10a607dc4494853a68e223a0b3c2e305ca059c23e833503da490424142e7a5920caa172c16710a60b9c1728335123207bc964491982ce214c17282e706790b960b388530c6e0b9423f485382ce11f431e82e5090506862ed80e101d20a4c429902503410b960ba80e505c9239670f83b51c41231628281fa8a770dcc29d850e916332b4462487187ce027a3dec7bd0c0520fe4588df08ffb376441f87fc90b7074c42d485d8aba0cea40bcaff19a91ff63fe8dda8b2b205c42e41678606176c0b3861105c6165443891470546171c2e8803f02723b3a438c1f30b2b23942ca82e30606120c31b8871122b0cac1a649118aaa3912472c2e30b2a059c181826704b607bc96487dd10ce451c15187170ba2082468b801111ca2444296847f122a17c44a1491589762372488c51d0905239665691090a9d22ee28e93368b2b22ec47292c90b2a11f2486c7170f2e33aa472c8bb20d604dc96488dd86564832467c63b21351fbe21383ff0f52026c3f748c5a20e153a45dc2e3060607bc3f689548cbf197c6f348b19e660ee479b48a79c62152244cc0992281225e2a4854b00ee0aaa449c30305ce18dc1aa488f826a0a8a0b3c88f02ce2136293848285cb0b94181884d069d22468a3827f266d223e0b383030a4e47f423e47518486092c1248f5285ff0b943a8416792b60bfc300816709052236011801101d9221e68b82a28f7b1cb437f87bc8cfb141c9f3416785fe0b9418181671a9e19f20b3c1c102ce0bfa442c55d05f9059e30081670a59220613e887a90b70c0c13e85fb058e09f42fd8e4e90a735847e793e690a34574407484d853a2b740a04817902e223241fc3bb076e3b2a41dcc3106991d4618181f302720a8a394c869093113f631e84fc8e03418c1b945f1a36a221c8e88e16874317441b942ff8e52120c28e83a1109a0b9c42982ff0af6205c760883f121a03ec4a243a1909a14742bd852305ce214c17f830310a218ac1d0885b12c90e8629183a10e02245a1d0c4310a4603ec2f88cf31d82182c2b08563074231da315c62b11821d44439831d110118ae218862b0e0217c441d485ba2ce1bcc377896711ca4f544934751917621644398881098e15843a84701a2ce1bcc3768910874313141bd8eb7205209bc1d0462b8c56216c4628701110920ee262837b205209dc41d47018e024f52426c96910a60b9c17f884d123a03ec28e898f0af645244c1488d97be2f9a394c72908f2257a394c95f0c6e0b941818729259222349d347298c6e0b94181888f0a26257448a896312f625d461984310e5244fa447c63705ca0c0c2ed857b129225dc4b1897918ca25ec26385ed08620e4c6cb913f0e3a3e14305826f2799223609b9014910f46a41da8e1090f70a6c14e804b1f8121de02690ef004603b2438c5f704fa4b2431b82e7060631540ee8e4e90d343241b9486792fe0a8a428c30304b621440dc896f1a2d217671c8be490ab3b0475e85871d61214e173830325924e9c13e85f71542030c90847c78c2646923dfd07d0c091ef68e287bd17d1015602a8bea8f7b300c5df904917f51d4e0bd93d68c57232402a88c486233e54749862a81b3178c83b4007800e036456840078622001c23680d9121e1d4c18880d915561ef42908ad31352095c8e98ad68f7b2b2430985d907ee2b7c302872d0dfe2b1c56985250a2a2afc02a8ace8ea71d4c06c8acc8ea7001c188846d062203640038ac70bc64c6c23b8abe8e57068c76343119596036606c8b8106222cc2361c23b0c99132618e8e0c8623179430287310d6e1c9c35282758622)) (q (ReplayFast.packedGroup 6 0x232a153c4b900320c942d0845f12be006456f86070e621adc0f982a702d60ccc49b47478af6259a35fc6bf11a912e625c88a9003219e414d85d301a2124c324c49b0c911afe44588d710c242e446d464992c21ce44af45a18c9208a225cc01904521f74443806905ce0a8c192895508d24b9c22ac45f26b50b9e7dd82e6854f4d6c43d8295247508a6114822b00ce07cc4434229803208a4005801b012a06140768746845300644aa85db054e428c0dc914b0ba617342e38d1710ce00440228455097612d425e8d770452189c249825d2792001c4af846b0a3a0eb45df832511261ff222ad14b0372345c00888672146174c00c832512aa1154235851d25ce0eb44a185f109620344249892688ab06e443390a30b9a00644aa85db08aa189c2aa889088ab0c9425c845508be4d6c420445f926e3fe418b890e88ab20a424184610be10a9e00c8955054e12d422a829d0ba60a040a584930b420c9444988171151115615384550a4621dc4aa851d08d612ec25a852700321fcc1d785f127ca07547dd81fb037e03b49888bbe88ab006415387f312aa120c22a81c10eae0a6c68b85c7002214541d5875088ab25541538d770906396c2ed84bd0976006422a909b112111561c180191052120c3f98325029a176c7dd889310d21ff414a845508be1afa153c01912aa0a9c151829d03820a04440846b0a4e043c28e8c990cf21ed2440c2a7053a0a0415181b1037e009c4aa848302160a742e385d3193222a42518d7f06d2119a153c9450a4621dc4a28527128a255431a846b25ce148c00c83250bb6250c153855d263a249a153c94512aa18d428e846b25ce0064192892727ca255444084b12622122c06880110926174c153497789860dec26f49758af6001c4b7d22d12cf323c7bb49459672120c4aa8019128a03d472d4945864a249e4498913a6b622a2449c9131ff20c744944891800e257a434c82903f614b428485f087e71c0425f83f310d11c068c88700910317c486484be8e8f1dc464c874690b707a443e483b864a206c9ad889c903f176c115917d015608a23eac45b0bfd1ebe3cb9252860709b499b406d841222c200cc01900da11dc08f42e39906158c63d41eb8ace318a036c06d233a0062036c019023e01b44aa80e508e23fca0dbc209114d006608f852906060b8c00c85db036e313c8a5829d0b9a07ac31e91e683d70b8c0db830300320a8c0df93a7053a0cf43bb87730502174c4a983ed26a506de171801903d6261c0f581c10032047c0db829503460c0c171863d08d221ec42d87af069a075c16241b785c6006419e81b68f6b068c39947af861e1cce4ab895d12b241cc4b041b783d606fc00c80ed0192031418182e3036e18f425a839d86560d3a0f5c303261e0cac1718303261e00647ed85d3067a18f41a78d77096a06de24989528033047c2948019209a047a00cc30305c6006414e8281036e06e49d38777037e1dcc0e081b1023e0e740f5810b07aa224227fcfa90e6507ae2e385d10ba60cac29581a303d6147c4af918b09fd07ae1ce851f0412229c30e93b903d609947eb87890b4e119a00cc11f0a52047c29580190901118e89d87d48033047c0db81b1037e00644aa80e10f5e147c2fe829503820b8c3da92110bb61174231881f1ece364c5fb481f85561b445fb47b58c2215ec0f7905e8f5f0b8c0db80190bfa0a544938d77059211749bb43a389ae225c7e785808033047c2948019036e1ddc0d883a3037e0b8c5fb87d710e235dc46e446f89ae153a00cc019023e11bc606401992aa2fdc0db8881074618040df81b90eee06c43da80e100320a540e081a305c6176c44987af223612446bb849b08b60d2c41d80088f5f487c39386a50c2645cc22d909f1aee0d2c18787af103e251460489638ac241b24a2c6a11831207e37a881e912706fc0d885db043a116c24548818a3e047a438d195092520ee18781c1243e1c9c37a913512c5185664690b7190113fe60290f7181111964388798874707bc0dbc11f07be047c1719147259209fc0db82e783f6147c0ea41b7823e14ac24082e32592047c8a3877712aa3f4c13285c70ba2174c1ce83d506e606dc04f826b87ce0fd20dbc3e9013d059e1e58466823f06dc08f816706060b8c27e846d045743e4037803f054506de17181b6845308bc11c8555271906de08f81b703e64b220dbc955023e0c0c0db817501ca4d5476c41b78eee3f2c008811f0606214c037826511b9047e0b383030bb60b8c173811f25920b541d1817d0c7a0cd40db861704523fda0dbc33522424e9c070827d25920c0c2ed8ea9036e09ac1158fcb09fa467c04f84d7094e221481043a3823e0b9c1718dad274e4b241d1848703de1854181883b02b2224a1d1c2e7023e0e8c6d684378a4e121a1d1c11f277e047c968811f02ce17f4171827d05aa4b242ed8cfd0746007c04a809b085610dc2f887d2886f17f40ee846505950e8e08f827d02ce17f417382e30bb64b246d68fcb233e135c243863718aa07bc42e889283932f645ee8be320e62f9208fc2e705c6047c0b3846d22420c0c7e584fd0392008c21b809f201e042c25383a31945072617382e3023e059c236912106063f2c27e8023086e027c08584a70746408423387a90b860e0c8eb411f8eee047c1739355023e0b9c1718fcb0372096c0128880823f) (q (ReplayFast.packedGroup 6 0x14c623a838325e600441928fa9073e11be3fe8bbe87d33d4478c82171c950e7e25d8ed6843f10241bc80690546174489d8fcb00220a0413f822908de155410f848b07da12948a0421f854614b41ef85d100d20a8c89d8fcb08de08a41408409003230042aa810f002244ec192859109fe157c2a3889707d2329c0fd817b043e0e7a27fc5911d5911be151852d00d2174489d8fcb04fe006423783df0932082494244998a720c0a237c2a304de0064600852d0b220f7c8c58325243e1c945648b790d3643a41578f13104e383a204c0690546174489d8fcb0022171c2e98229059a0a5492080690452174c2e3846b0546174489d8fcb050218442ed84690a5a1c5c2a983610c4e12cc87e4295852a06e414084fe87eb235444588cb11b62a34430439f9c1e3bc475a93051c8d0a8e15180690452147428f836d090509ae2bf826a86db039492081770fc10a8e03482a3053a03846ae81bf0362145485185f9045211ac00c851f03e60db403a801f00e2025404d877907120e7c2819179000e09aa1cfc46b105207cc3a885cf286a15fc3f785f086db0c942ed85c11176001c9168c2e859b4a3c6bf84a31f960da42368fea854708a423682cd003208a4235806905463f2c8bc80070ff50a8e166822908d6145428f85d10ba617e400f8011074a216ca1a82a308d620a41c185f109622392166c51f0a2a17e411480690a0614141b682cd08da4252166c46d0bb60b321b6c27f0ba63f2c00580710ee214043bc42cd870611ac41485d10b9a174c2fc801f07421014834853b02f60bf431384b308ce49c40b2917d0be108a6034801904521022135c075064a20ac3ca87c9106620bc91690b8845301a413582cd003208a41b68527110d0db60088023004a15441048896859b146c16641eba57e31940f58c6a86d73e3c7c48f511f163d7c79e853109ee2bf45d4426b84d60f2c034822904d6111c1cf801906da0fd4291836b071e11bc6078c0b180e30242638deb25a63832237ca9d10362ad44bb86f31f4e1bbc24c8c0e86db0db4012846e873f0e7c1d284d38a3a11f224ccc0906222fda1b7c5c50b860dca135c0190b2e001c114832504d614ac28f896e84d708a4034836f07ea148c1c1826b0742428c24c43a18ba60e8224cc0690452165c1b783f50c1a148c2ed855d0ded0fd62968f57090d0dbe28e84d3093109ae2ba852b00d20dbc2cb80190e52428c0dc914b26aa17342e3881f08fe108c1b7836307ea09ac7f58b390f9a07ec0cd81590be220ea394c5750a46165c2ae85db0c1a1bde98e8bf68aeb15d42cbc0250452135c3ce846f8a8e11bc2aa82088b232de459483151805126628a8499286a3c8a24cc5f908f908a60348019045210267e59369222908a60348229088e00941b684090932149c2bac019110d12662ba9253059b06e49aa82cc891f070438b4409845210242818580888f01dc1b48fca84531264293822885db2a7455a87570862130c734844684531264291848f00d208a43948de101ca174c2e8847b07060dcc89782ec8453126429582288a870e0c26a42298932148c1c184990a3a0064192848f029a08a4034453981321602114c57b0bb611fc26a8d5d053a06c40df80e1074644ec1148fca874715ec2a18539074513562e985d10b2d126600c8069093237842e89355091e09fc2c884d48beb053c09e816889ab01a424c8de10ba2174c24784d50a3e0f542bd859786e644ec7e544d580d212649208f57070617d224cc01900d244547e585db00320c940a684d509311646929888689ab165c2c84499891e13542bd84d7090e12041ea91d6891f123c034852700ee3f2c28e8876891f01a403b8fcb091e11f428f852910ed123e00c8069093249040d18de10b8e03949aa8f5700ee3f2c1b1836f0022101419284711052220428d8927091e1ff404786f702d1123e0a7813d026205842478466924f2a74916837b231643d2440c4710beb108c41481f30be1126603480771f9610148b785db093222042fa860b0901235e6078acb11270c5c9b847578eae2cfa2fac5db22de01a403b8fcb093200642fa879d110f001c60648818022009403b8f97001241fa2fac36f06c608a42fa86110c260fd243bc79d0af5126624c806900ee3f2c44085290a3e21da440c06900ee3f2c24384370a3a21de2bd83ed20ad126624c904d08fd1e761f68bf68eaf2ab418e8a99161912662e3806900ee3f2c1b7802321f910fe4ac907512bd08a62fa921481a30fb41b9406980d21ca400c8229214606e48a585d30ba21d5c29085150ab636fc21f84990f3a0d8c0fe88772282034404c8aaf0472093c49b890f0d5e24a243bc7290372156c24c90a304fe083a068c0d11b8121a623c895490cf387403d8e4a89334d3c11840d1a282102c0688498845301a400c87290bb61d5c29181c105460a6c06f85d30b9a171c2e8827f045222423abc75712ad1f764ae845f12c23b244ac475792aa0064192806908ee11e4414838308be2462394c1bf221d12e62e885d3195a1ca41d6445587da10ec1b942a786f6305a114c7170aa61e5ca194069908208a44aa847512be08a44aa8475054e452c85181b9110e01a400c80070aaa11a497385cd064a115425e929a854f00644488955054e176c9e542a7803208a425c81c1054e19e40d1851f0e65168646b88d1247e) (ReplayFast.packedGroup 6 0x120c22f8113000e140c1d383a522f21dcc00391790ba60c94414845f185e120c2fc85db070608a42aa8085013d08a622f832505363cf498182cc8227001c2688325185e17e42ed888f1f562582076c05305d60ba4243405381da14a402980ed0a420e0a029c0ed0a5203b429085270032014c089830b105208a4192829d1ed908a654e837b156a48b454e91b723163eb20f2c04300dd044e28d80ed80a603b4089830b08ea2552089c29f03ca0064029830b01da149414f81130346117c3994113853e044c07683df00a608a407683090616187c00c847727ca0b9c1ed845f0c9212fa14fc51f01d9044e02983090c4a0df2072c4d901c903b607680530616250a076c01900a603b4151830b08be07043da40ed86da03b4087c523070503b6114836d08d6148c151801900a60c94184830b0c32176c181857b01da0a7c2e985c70502117c40c8479022607a40fb810f015243343c4814b0fe600441d7839105360daa087d067053e0a04087845f064a0bb41d1941b0c56231a1d1d41b07cd0bb622f83251231044e076829f050208a41b6846b00a6171c23c810f00320c2c18482a30a46117c18183250ba6176c30c8113102e12c47f28493115103b6181822906da11ac029830b0c3e0e8c9e3813505da03b21d1c01900a60c2c18482a306da08a4235845f064a044c25d801900a60c2419282a304520db4235830b0a46117c18186190bb611e49f2888d25ce083426d935b0c163b3c022884706f60fa443343038546014c184862506060df614f85d104fe06da181c22906da11ac151801900a60c94184830b0c3e189422f837d06064f1c076c135007e12fc23c80ed00de0324992920486070e8c18181f7283a25721d1c03f0a7211e4037437d88d6117c192811306fa0d0c24c83ff09b245021bec32508d6117c089837d07f20e8c2e784b1097611e407a8d070926244a1f3c85f11920fa21d1c5491962109c05981fa86fb15041be436d85460064192836d12ea014c18486250706132c1d1829f04fe01a21d1c38309960a8c11480530612187c31280190746370467591410a7209b465883ff081607ec09a84be87470134847437da56e38c21b6c01900a60c2c44882a3091e14b2135c007013609aa181c3f9015a109a176c4bf027222348e142a38032014c185851508be0c941c182a31ed90b361218f5085470c2c28e8515053b20a414dc37b12ad0a5626890ff0a9909e613c831d062e2c2a13cca97062a2aaa115cb5b0406284a114c37d00a5044e3fe83af075a0264012830281cb0aac1d18075112d01a628a81b680a7014c294822900d2014c574884d045211a400c822908d603940e088290bb6014c9e58007245a0c941c182a71ed90396034822900a62ba4293827900d208a4029829b0b8e149c00c85db2796001c2e982cd180101b68639191097d014e151822900320c9403680070af6014c23a896e80a701a411480531f9644bc06b800b2252445c04d809500da0064003832505460eac11580e50a4611ac785838905da15748a787fd0fa5039691683250e8d014e00c806d000e08a40298475245a0c94151874680a701b411485db052a148c31a829d263a014c8a5855c80a70064151806d052a148c114846b053a035c03480e505da10ec1f980230226184c192836d0422428c0dc85c70706207c02983e687e7111c863849087cf10ec00f83a107c20f9c3fb81fb0336055499e8493093617c445188a1214a2292029d35b02b2054425a84bb0972014a1b6c06d052a148c11485db0c6a461414e42ed85da1c2c1f9429d852a08a423c8229052a148c036836d22960a742e6922286db08a414a863508d6148c0368019064a0a8c03480d709aa0db48518d5d03460bb4617922287e72a7455a87570be6206a1b6c229052a18d403485cd1e1617442e9846b0046043c291806d00320a8c1c183f30b221574380815902a212d4108838300320c9402984471d6a3b4405f8f70852b0a8c03681e58af60064003832512dd01b600c8325054608a4034861103ca35746f0829d034606c40e081bf01ae038414a8f0b08d611d4087838305da01b47e58fcf075601cc04a913b06da08ac29e840880db01a40f28229052a11d46ae81c1070611ac0d890a30546135c036845500320c9403481e5053a08a414a84751aba07043088f0b08d60a8c0d890a309ae01b46f081a301ae0bb40df80e1021e11ba26ac22b10a649847b5446f88ea0e0c0f98409113e1ff41cfcfa9073d10269ad84bb08dd0bb654e881b06f60bb214ac06903ca0a746ae8de100320a8c14a84d51f9644ec2e7928f081113560708de10bfe357400c81bf0bb6007c10e8409890607bc1ed85910812157c192941d17fd102627f8c00852b01a40f2829d01c235740df81b1054608a414a8fcb1f9e01cc038913b02ca173c2e1875108d20eaa1b6c7610ece1d748398758852b08a4234806903ca35740df829d01c2007c30881c11175087e251848a83cb08a4034840906da102403482a30ba244ec7e5801104fe08a40f281b903820a541f6821f08ea01b42a1421f80d20a8c2e8913b1f9600440f2829507da087c151806907960f5426a421f854607940e0852c83cb102403482a30ba244ec7e58011050209fc30882290032087c97985231e1618d423a806d070613541f685910a62079411588531ed5)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x73c51181c7034242440fe8dc1247a157c35587432215073e0e781fd1bd2424467541cf84a21aba0dcc1130032020c28a918b0c0a1c9c39886a50d6e06e45b78bb904ea2c120dcc01900a6020c28a918b0c0a1c9c3528113064a149424784cb0aa608a40fa935103720c0c350855f257a37040fe8363039e0c2c84888fb02d646c46fe41cf92623e7448e41b98c0a1c9434d8bab15722c64895831d04ee0ab427b82411ec1044e02982eb022630b400c805305d6044c04185250a2a123c0fc81e703ea2e1491683250996154c0dc830b039e071c8488089070a37048a08365052d073e13f8a191362073c1ec427f84ae0cc479586b50c9e092c8e641b9970a48b419284cb0aa608a40dc8309038e42446e0914108161d3c4b841b991d6095c7cf8e031ec20ee44a741138032020c2928515091e132c2a9805303ea0ba408981b904fe0c2c14081c7212202241c28dc122820d94205849118050a068c586050e621adc14082571ff20cc2140c6050e4a1a6c39386a51396218c4d9889b280209dc17d89fb0286282c72d8a0484ff06e4089801900a6020c28a918b0c0a1cc435b87270d4a07d426585530a4a123c13f8309038e068484881fd1b824504205874f169109fe22f82e28373044c00c8053010614548c586050e621adc3928fa70e5a193c39386a503ea149424781b9061609fc140889b053603cc350429b913638344e18f9d135509fe12b91cd1f7a485c2b38a9e8373132c2a9827f061206e40e3427fa316181439886b70e4a3e9c13f825708be0cc213fc89b1c1a239a089c11300322e1a089c01900a6020c28a81c10a4a123c0fa811305360c2c150827f04d60a060e390911b82157c1b5426b8996154c0db41b9a12222646dc41138032014c0418515091e1494174804d254203848d893510996154c3cb80271b8245041b2840b09222de2041c01900a60bac13582a3000e323c91680831922322c63f8bb71606325c5b684c70bce442c713873d0d4a18c4a10842f05ee315a041c26b00320a8c003805305d6323c192922d0af6020c08981b91e3608441d9828903ce07e47a08e23005e197c0304113800e48b4647811305020b9c16682ed1432321c1018af9190e17ac78343538476162a176cb631392159c706842d23990b9e5d68ba51576276c58d85671c1a41cc13b873d0e821a94327910505f10b8e198825711d90a8e135801900a60bac15181b905ce307c616922d0aaa0c2461485e71c1a1cf43a186a50d6e0b8c59a8f6915a90b8e37a8ba509860b8c8db42e78546155418481b904d600648c582ed0c0a1c9c39287310dea1a9435b835305ce2cdc7b48ad685cf2e9c17384c311d246da1a9cbaf16ca3da457d42ed84d6006417683530ace0dae13c86a086a7006413582ed156a0bfe2b586a085db00641768b8305fe0c0e18a831715450bfe2b986a085db2d844188af68547014c175826b00320a8c616922d183e30a4166c5e71c1a159c39e87410c9e1bd42c582cd098646dc171825713921a644d842e395761a6458d42cd942647345d242a384d600648c582a30c0a1c9c39287310dea1a9435b82cd05da3fe417142ed8c2a28945b78bb90f962c12171c2e30986022c220864b05ce0cc412b89b30c62272a173cb1d04ee2af2171cba722aa2852166cbaf1436323455a9154854709e48c586050e4a3e9c39382a31c1a3054261808b08822ccc3188ad28547307430287310d6e2dfc1988257135620c44e1429f8d4225642b3895c853b014c1758c00843f087c2ff429ba31618143928fa712b2257449b8dff121d0a5e205849118010a060038a2716e2325c5dd8b0724ae4d9a089c00702260a0463f8a1315e6320c5d291931e090a4e9a9895284d7147c041c05305d6020c2964229a12e1cec2a341a18aaa4d32076c5c91161023e1fd879e8107014c0fc8082810b50ac61240838706006402982eb010606e40478829064a021418582a1225e07d40f381a1000e03b20d0c1b900a607d40f3830b05d20bac2aa8239269a0224241877310fa0e9495b83a0811f021400c80530106023c00382eb03ea079c192882901db48b4114408fa6ba1554074829305d20bac2ed81f5269a081c2e084828107021418580ed011e0064041805305d20bac2ed81f10542173444285db06160a842e985cd0b8e2064003922d10520c943fe85030d7e48b441483250aba0a9c31384bd0535023e04280530032020c00382eb01da0c2c2ed81e7011e0c949168c2f1109023e1498297000e176c192882904d648b461787ad0ffa141c44781a081070a742688085061603b402982e905d600640f881e70542171c041808f0af20fec287408f86160a7c047835302d10a7e38c80508107120c192830b225e20a426880831e861ff42bc867902f624f493882fe81070c2c150912f09a2140c1d283a710fa0144041827f0f820824873429d853a021407080e900a60a4c175830b01da0ba42ed84830c221dac1cf82fc853b014c14980d700320bac17485db1052120c19284d10c2217e42ea842f053a1ff49168a9d06f6194214ec611111d0a065d28af3062e320a042c01900a60bac414832503ce07d407682e908be0214140429b9d1e387408e8efc85030e0c114c2a71e7a08f47af411385c631fa042c4830bf220a422f83250226174c140808507061ff425890fc810b) (ReplayFast.packedGroup 6 0x152c26b83ee81f7257c06fc0df277e020a06fc0fb0382020c169827b1d46189406f84f30b8609f46ae801912a64b7c1938d8b0591037e07d81c101060b4c81e8ea30c3209f46ae85db04ea037c292804d1ab646c42e28797052509d607d81c101060b4c81e827d04e909ee07d808303820b4c81e848f009a149413d80df23620824486427b84fa0704169903d091e09d62928d5d254109a6017939c8343399473140fb8342146c07d41bf864e053207dc5db010609f407d8269034606c40df82750bfa09ec13f829717f109fe7ec8f671afd09ee5fb8c05181e177c13f427584d2068c07d8c430c061c9c38482a10c061c9c37a90f7216e306a134c08301f240f413e8d5d01f600642ed82690bfa0a740e88275125224ec4b9831512e6256c7488bfa84eb3f647b393d084d3068429480fb010603e413e8d5d0c0209d4134848284eb310c3de895a84d3020c07c903d01be09f46ae80fb003204a409b83e126a60c9c9da413792b625647048960824b04a416540fb81f2020c07d812504fa00642fe9244824b068413d808302260492068c7d701a104960418dad034203e409280fb0a52157c2cc860108fa25841bb86a109360c3c73e812f058903ee0ee80fa824b020c07c80fb037e06842a881dd024a225c2a485c31ba5049607d81b1041103ee04182690bfa03ec987827d01f2357481e81a100324f944468209053a0b3409b85990aee2234193904b024a14a46a1888d071609d209bc5510a964f6409b42cd864e2acc82542758be2251a134c0fb04f6068209bc61f03c616a207dc083022603e42ed80190342020c13e903d1aba36f406f80fb0aa209a401284d9026e4f642cc8546826f154413a8547026e15dc2574275a5ba04da134c0f90342020c13e903d1aba36f406f8551041209a444b4137826e2552134c55f0b32255409b849b04d104de09b8e7c84d30ddc4b040fb81f60aac13a85c5264a0fb41f5802703a20c9c162812504d207ea07dc0fb19c90ab644b807505562f6c01342a3864e44ec0869286853b09f41638019064d0a6e83992d5063d0a06494893b12e60c5439942758012074492241a1810609f407c801904ea020c13e80f9034235740d182810032020c0d08ef904fa03e46ae81b101d20a6c14e82a31ffa402463b42a38e4e1cb439287090c9e3e9c15182ad17462c4c4e98b9f27aa2e82156c2ad18e62d548c38c74855b0ab440e8c790fae0c42156d2330ace47344e042a398ee32045ae8a1527aa31f2150c53518310a760d0808304fa03e46ae81b11df203a40708dad003207642e2928f0916126c60c8edb18322cb48de8b7c83b309f400c85db043a0c9c88e810d03b10a6e00c81a3053a0a6c30190f70e4e1cc437a86b7216e32246428b5f142e46345d4429d8362068c77c80e901c209f42ed829d0bba310c88e821c853b3be407480e104fa00642ed86030e4e1c9437a8fe709c2139c85b84c10b5e0dd489d8fd91cde122c3eb83ed09360dcc1c7844d18762ddca0a8b3c852f0a5c14dc5ab0d590a5e30190f70e4e1bd485b8c4c85032fec83a8bf884ff180c39386f521ee138485b88250ff10686041827d01f200640d082758bf614da0e7c4c309f5071e20591408373159c8e641a1803218240c9c7251f4e258449b895d12b248cc492411380320c9c81840fb8b9e4a3a07cc2d30107020c290801901f2020c089805305d648b400385510c2219dc22f40f982260064192808300a60bac0e380f90ab2064c13a897081f3071c02982eb185a014c17581c715aa020c0298019064a044c0d082750c2e0bac0e385db0616073c0dc827f04ee03e40b5829d0502126c2518fe901f62fd2140c2e51cf903e613b85eb06661a8c6e286b30d3e202c15780f90dd109fe02981c705d62cd213ac33f0ced068602981c70341073e0e381130106014c17482eb0bb621e42f581cf06164f2c46a857107e9073e02982e905d6213c0e3c083022618e400c80070c2250dc04181130032001c2a886110cee06e428d81c7123e24cc4c088ed130a402483a872715e21cc20e3c0830226006400385510c2219dc48780190106044c00385510c2219dc41889248373044c041805305d600640dc81c703262e4a0e3c1130106073c30885510cee071a0e7c01900a60bac0dc8ba513b62aec58d82771776020c5d984c50406448c2b6851b1759071e0dc801900a60bac49f41b98226020c00c80070c22154433b89410106044c00c80070c22154433b890b0032014c041811305d2001c30885510cee06e441e8e25223e4bec0a189391cb624ea0dcc6771241044e00c88d70106044c9ba81fd00a60bac00c81b918e22d445758b9b0bd63e7435386ab0d3e1d0c957824b1e0906e6041811326ea07f400c81b9038e2d4c9b18aec838f0064041811326ea07f40dc86a11ffa1cc435b8241066106e65ce8b111562177c7a641138032235c02982eb181a0064089918b0c0e1c9c39886a50d6e071c5bd81cf18ce2d4c50581b915d9073e00c918b0c0e2dec39886b70662090435041c7a316181c39886b7172e0cc41288a0683731f2c83a41a185d6257a089c51b01070064192805305d6044c003922d0106323c2bd81f503ce3d8c11e8f408107145404141138106070400c805305d61454247852503ea0c9408981b919162edc5818c97245a2db413b898d0616)) (q (ReplayFast.packedGroup 6 0x17640a080511b160afc8b1829d0c2e13a467789530fae01dc9b28495093625841808958853b176414e42d3869e189427982b983c621ba143c955057201541a282868573014c30082b900aa0b8c009884500a60a1c19c8eaf1b160154143833900a60b8c034895305a6078c58a42d3892e453424942878bb213bc14e40e784ce015628a805481bb114c25f405580d20b4c18380550ab6084c1184055850e01a429080dd0c121cb437f8c0b18122f0402a8c0681bb1804143805300d20b4c1718521090e17f418385d9259a05d4083857b20be0d5430e82e7028207ec07180dd057a039c6ad8fa909e64c1c03887a085cf04e42fa42e5a46a4602171c2d900a50b4e4aa828780a60a1c16c8334859705f486d87e6850f014c30082870c4a0aec15cc95309060ace2fe941302122002143c95300a60b64143860100d213cc2e885c3099a173c96f80fb1b160b2c0f482d31002120a143c053002617647ef8287060e0cd40be86690576479415982b924d640347908d5a85770b6c3f6428792a60a1c009884500a6180415d804309060b4e0c082a285773f7c8d883850f2e0d949a942a385b207ec15d8140850f3f7c140d41312a5087e0c0939a80d3087c1408bf726a21c5c2928fdf2362154c28a8521099601a4488808921220ab40e3848a8503255410fc5530c221764754863d0e2e014c034825b05b20c1411c940b06a9014e0298acb00a60a0410f8007060e18f40be852115a62b5c68f8ad0843f014c56580531592184414085d90e2e4d44009860100d23b7c10e85250a2a3f7c10f926b05c9084e107852501a346c48b8405381a22fdc292821305020b4c5718007061a1f1c11b82a3275617642ad80132362503c3d282870112014c3eb84910c0214543ea42d385c6084c06882d30c020a0418685210c7e1f1a169c6010502084c38b93510c22156c00985d905421494488851523623f7c169421385c6004c06880690502145400386130aae179430287270d2629c47f88c0b1812301c3dc82131f610b8e0688bf6859b132c1648716843f0a1c308817705c6038c10f880881a31764166855b01a2001c89486e2854f096c82f40d181a20b342ad85d905020c3429086110e2e132c55b8ea91dbe07f429282a7100e035c25e93c11fbe3ea2068c2cd05021484186855b0bb2034400389af03fa0a9c38b87c7046e08742f286030e4e1a4c00986011fde035c28a82e5897a0b8e309830d26f64f040b487c102920b4e04485ff25ea009a153c55b0bca180c39886b70e4a3e9c39386a500260b4c28a82a71ed2298c96d8a5a85a7297c9b18a4a859b0a04034800702fa18f429082cd17fe0c1c6018d1f17f90b3600985210bca180c0348281000e0c1c31e817d0e4e0b4c16691210d4a1a4c7f780d72502058c0a182e325760c3c334824f014a34042078df520410b8e140800702fa18f418387270d260cf4177872f1a3e2cda169c6a5133a1a943498fef01ae058c0a18b3320263f14649820314490b3653b8d1f14f90b268d881b6854f293c5248dff14790a8e2ad84cf0f420224a0742a19cf61f0214bc1830f550a064aa82970502156c2ec8305053b03444a942978a420a5a14cc01311ed0a5e4ae806912c2243c4ad83211c59084e10989ea80d314842a984cb0a4a1c5c8d880688503148428a87dc84ff47344f5422b93ce0e4c4ef421d840e26ba0ecc5031f6e3702043c0870112070641182ac836304cc19b40f98c4e05a40bb863e81d30f6c810409d813a27da073c5d91fb213343cd409d970e308404e8c2681c32c2c4dc90d92399037e31c931c81a318f498e40838c22113a029c7a10011006626887548027006400986c70105004e2ed80f901ce0c2c02993bf1d46004c06885270aba037c306931c81bf03e4029827d01ce36b4185930f1df2004c070828108d62fda009c0df181a039c2ed80df01a203e4029827d06163a8c6d6930f0362070429480e701f2014c77c80df06164c3c0d180d11d46176c9df81b11f7e03a42bd8c8f1802157498e84bd0966004c3eb849107c23d3c1158851184907062418c0104fe3032089c09500dd0346073830b01f200642ed861101a20704029811304fa3be498780e901c206c423191150555070606880e7061603e406f846b00a6044c77c930f0bfa03a407081d918010346073830b01f2037c00c85db00a609f47518dad1df24c3c07480e103620a8c7e582ab05023004245821d07da07041ea83cb01a10a062fb81dd24d907061c190c706dd03ee99291c301ea124a073c1c101f2014c13e8019059a176c0e0861301f2014c07d85f704fa039c140852300320a740e88297025249fa14bc88d09b61754193801527690a0602985f704fa006481e81dd05020b2c9858d8b25bd0a061938b148383070407d846b12a9070607380f900a603ec0e088690bee148c13e85db27ca22347e384db0baa18641509126838303e40298019207a068c0e080fb0a4e0a02092c2a70939039e073852b01f5039e14b80f900a6039c14c80fb054207742fb827d02490a862fb827d10f64842073c0f900a60a5c13e80190542039c24185f7002e49fa150c0f900a64c3c312829704fa4efc00c80fb0a4e17dc14e829301ca030c93f429781f2014c81e801901be09f44af85f703ba4912149c1d1036d08ae1158c7a84f7034401342758a92) (ReplayFast.packedGroup 6 0x106424143a183a6406a1cfc04b03950dae18384fd013e11b40ba90170c26373c25285bd0b8a173c21d9021046e0dac1fc88850a9e32c48dc4391951229da1bfcea122d641cc424437d840e0db206ac43901a9025e3088096855b15549e0882302920ab21bcc29b180d0dce010828303a249b21b8c6930d4a049a0e3c1c70a8d0dbe83892c281a7004c069436da45e08c21b5c3a9198e101c810427f9d0639e473b8e891d0e3a342c3827e86bb096c09b433f81864792156d41f055904de18382ef026d049e33886fb2575034e0698c0f067e049c12d80d306020d74177891486bb3ff43938693159622ac7f7433f81a629c2093c0d314e248744f540d38602034c074c25b0c5d038e093848502c5034e0698301067e03a2069c3010c020d7424d80e304ca0a1c06980e700a9038e18086691d2e038a1aed12120420cac815866905de099424180550f521e621a2d02b03ea19a219fc26500aa0a1c19bd12101ce10643f540e9860219a418780e30e72126c07440e381c629f2199c27312350c060098300862344943c882971ba90c2613990588603084c0d18ec711ed0bee0fe830084270bec10943038a3e006217dc01312c20bec47b895b0bbe1d1449242fb817a23dc49b921d11c615544b08ffd0e4a3e9c2ef892504e63b8c17d84430c950c062af932c85f73bfc18a8836853f177c77f83150d8506fe0fe923c817b02f44aa41ab86f6227205ec05312ae02f40df906f259206aa0dfc1bf0427014c4ab41bf842606fc05e82d9259218f40d58f9b061e147c14f8960842706fc05e92c900a618040d582d9060a096c27e821305ef4d040fd421384b6220c0378911045e003c10741ab835623da0dfc05312ae02f410981ab037d084e13382d90ab2449454d830509fa3fec3b2820f0f56106c3c841bf817a4b2447b40bd80a602f4837829912ae06ae90e88e2834b1d9440140bd80a606fc1098957002623dc76381a50356243c4ad85e504e21314302877b214e1c9c384871d017a0d7432286cf25d6158c4b0421380a6255c0df8299243a004c109890f0bca18143bd87270e5a20d4352864f060a455c0fe8925263225820dfc1bf12b9084e109906f1082004c8c586030e4e1a4c47b91f7121d084e10981bf08ee014c300852c85db09943bb809e837f146c0df42138026014c4b089570bbe07ac10942eb803e1192174d3510f850b8e2f7845085b710141b842d1a06a3f92165c63d1ab10b2630894328503004c65d427f86b64daa11ac263046908de890874c84634514245419b83ba066a10eccdb047a3362109c83511be1dec47b41eb9f5e23da0dfc52900a62b9c4ab895906f6022a0c9c4bb0b5104262c9872681cf44846e7809e81c748744fb40e1a26246ca06cc37b1809015602a8286813b0c1c98e40538a2a014a034c5631835014e292860100a601a40c98521013a18fc06c830d0f8e2fda06cc6090e5a302c0f5864f04fe2dea04ec60103261484308806900a618fc76f82ca80a714940c98601043a1484029809d01c22ffc5fd8c030ace0362070c30d15c61f1c11b80e301c2120a071c30d0ab60b42070c177061a1f1c11b8ae32362038c3cb87d70966124206cc6a1047e444204ec0690a42014c62186050e4a3e9c396864f0dfe087400980e7013a038414092330ace2ddc5c080d916e5039e5f98c2b18462f248248c1c81c7038c726405380a617f4290821d032601a400980e70ab60c340df93ab0ba2133c266846d252a3b0c04480270212084c193823103c60b3a0dfc2c91fbe11b49358fa9278212f40df8ede85930c342ad8ae3223a35fc3e3846d097a0b24168d3ab099e1e84044929485934774848816881cf039c5ff8b7918062ff48c38b2881cf437c30487251f4e1cb432787270e1210d423682c91666039c53c42c9813a0384140831124662e0210ec193043a0b4430884bd1dbd0876009805303261c5c16d86010a420de426585530eea49ac10e8469059108769a8821d06fe0b8a16dc1930e2e148400982db07aa154c265817708da08746218fdf05c6035c07192990f2e0d946e0914108161244537900716510b8e7ef830d0996154c0b48163011242441c28dc122820d94205924c85b7132c38b85530a4a0b22140c9ef165e29d46098b7e83270a0403485211886064c30242818a420b6c4aa80530eea0a0216dc95512b625744ac87b312a50b4e09784be85a31494165c4cb0e2e154c29082c8853b0c1c16d813782ea0d5207dc09f050e106481084a500a9039e16888b280d3149402840559f523984165405180aa096c28a80510a4201a402a824f00a6004c13280e72242027c143814301f6129c81083f907f61e6474a8fa881f70b64815830f0a42310c30187270e5a1a9432780fb026d0a1e0be83071cb104de60184a52042103c2c78c2a81f71ce4350849b2042103c86c858f257629e2073cc0b1812474c60740518a2a015412d895500a601a402a82e301f61804073857b00a20d0405784b50976120c15987e9050e169c230840d07c204da143c1e30589014631e801300a6015414382e301f603bc3ec860105a6120c15988a90fd207dc2ec80511932115c08487a1275e33ba07dc95500aa078c034801312a60154171805303ee0a744798129193603ea14ec06900aa0a1c17180e700a618f40c082d306720c3c81287d9049e))) (q (q (ReplayFast.packedGroup 6 0x11e41878e7107f24a740fd93b11d3650d42af89610d42257a07ac1d708ee060416c863d053a41bc009821f07f21ea403584210282504407a88f307de124c2e7841f0965087e25f8403013e01ac05a871f0281075e13287db0f520fac201902112a506de1528ed31de6201475b41938c7a0b646ef8f9b032606dc2198181043e18940eb87db05720d0c163c7a9099d0ae63d1840b097d075e03a8077057215320dbc2d90026184400a8075003601dc08684468327377c16c85fd08da0b2416382cb03264ed42808401013d064e16c846d0592064c2fe846b036e154c9dc846903c6114429641b785b218f47cd846d0592064c163902b0bfa06dc1a687db080210143a581d704260d2a0ebc1d7220221bc453434b85b20e8a0dbc2d90c7a377c7cd846d05920b1c0c986230bfa11ac2d38469080210143a5845703324ec40db42cb85b218f423682c9058e377c308834f0696189431187a9013e100c16542c98026007416c863d1f364d4400581cb003611ac8158fed01d6399c10987a6858f17f416c846b0c7a3e6c6ef8193058e174c2df85d105060b242a982090a9e11a4411852c858f0b6431e8f9b032617f423582c703a632c4675853188d214b2287c30f15c9141e2268a3489ff080c62c867089e706f402944dba05a1aa454d44ad8b26166a24ed227063a334a226c1a300a5103651681a7134d044e0058112881318147fe85e117c10fd69448a50874b0e94935416982d2059406292ec87e7034c00343b1802629c21bfc1950026072a0dfc5b1037e12b21b9c1a71a510d060d382730df90c7e18793b885cb435c903878c857b0ee47b740058cda40ec2258005188907ae9f38df909b507461d783ad01324e4a0e4c8a511a60e4c460410987fe160207dc5530971005600a8525002a148c241401585b2005429582590c7a03ec0778e9f03a205e402a40fb81f60f7c00a40fb85b203ec12c80150a5607ac1878419057a096c133834106720b940e89021093a126c64c851f0392310c39c86030212218a172c01504b203ec0f582bd0682096c16c852b05ca07bc05e42e5920a337c73581a9063e19fc28f82e4863f337c1619303048639da15ec01504b203ec0f58419061e0b6428f833503f6068c29482bd1b8e3a241d983d51d060b46018917e83d70b6431e852b20563e6c168890511fa3a840f5883485a34ef473540fb84b218f400a82d905a203bc74f817901f50b460f482d085cb2414468888b119621ac45f843104e616d433842d185a2106416c81d30a560c7c0f183350a520c3c1728ea109d21a82172cdc705ca3a2218fd0e1061e0c7c12d8267068232640e4431f88320cd44828e89120a371c172c3b303ba4fc473342d185a20b6481581dd04250b4616c902b0a5624140f182d90c7a3e6c73c8cb126bd07260e485a084b3413400a41c9a66621820d4c5c507e5066e12c850e82132334084886c81db008400681ca802b120c16c85f70c6e1474293837308fe102407681a9041e0b94182825b215213f425a84bb013e005497881f3045d00561c185f70bae005418785270af603bc0cd83f503f60b440d1849303920ec415e827f9d5609fa15ec37f11f907262bd85f1081a16540e48bd107c221420cdc57b054a0af40cd93cd208617c400680290b2a052c7608e1b1d1a1c0c76a42e581da17dc28e82d906e6083c293857b08fe102407782e525e207dc0f4831f067739e411e8e6a863f20d42748e4885cb03b42fb85d70a3a06a400a852705b211fc20480ef063e32641728846863f149c2eb885c83530b640d481e9089906a616c85f701da2b9423f85270a3a10242eb844d05b20dcc106857b01de0a940e681e306964ee425d801506760b449b088fd22d620d4750884909d20c7c42a8e1b1daa06a438140ed8a4e0b6423f840901de17dc1b9851d207e082407682e511fa25944be894b1d090b9616c82e489d345ac75085671091136e20384be885b10b424e44a9861a438a175c43505d612a49c6849302a6135e3e7822e86bb18dc1ae44d58ab60c1412d93f51c0213f47fd8db9154a083a267c403097d0cee2e5833b2769035614280d4899b07cc27943a388d611b41d144c788d618f40bc846d03a20152204c4090905110e30885531d5110262048442840308048b444b98996229a252cffd21d61292259c293193512962b38ec90b160c3c12792cc893b406400b81628933159c63e448f8aaa0fb40e3836c89171eb40da800888df38bc73282191ce9119622b8cee888f4a1c16284650a99110e2eb844283271544133863d1bbe0d2c3d581928887110c22344098c7a05f485486110811005600a8fe3021911960f193b888c716041a183ef004a135c0db445f8aa2027c3d58f650685115630e862506a90f6614183d888a3134413287db089f208c8fd444da4724602223c63d066a05e412d80548887184c19a902b060e096c44284398c7a0d049a587da885b4bbc43842e588d617dc293851d00261374204895912c2257447b88e3034e1ccc18f830f039a0b92204c46b0c7a0cd40bc81e300aa0fd407343a392be30040e8c33507461f6a0ccc611050607440cc819d120d0fd62fb85d707e7173c2e98dc287d317b48b390ad20910dae837863d02f20dac02a426d8a7209b21f3c4dd27050f660d7892a874b09f46af903c8747373c25284352042) (ReplayFast.packedGroup 6 0x158c17c91230d5616ac3a1909c820f45b4896868c80b3303400e81a700b21a5c37c90b70a3a301a02ccb2b227a0072025c51d0a4e2b942bd82a6803b01644f58c0f12aa2fdc309801d27fe302c81f8c090ac6012c56585eb060e18dc8d28c0515ca0c3c07a404b97ee184c4aa8307003a18dc8d28c0527fe302c81f8ae31812175c2fb82dd16561b440258a7104e6422c0d1825b06ba03440bc825905d6069200ec013181a041c0cc87270d4a1a4c5958955060e29c413985b903460b6426d8c0d020e06643938693165629c42dc81a305b2096c0298c050ce2035c5fb86d1181e1c947d3861312aa0c1c60581af1812155415089111cf60054044801d02ea0ab20d7c5df213a0c7c370410781a6041a02cc05913d606643938b7b181a25541868b2b181e0c54a03816b06e20ec20ccc6091819041e2798c0480b301644f540d98e7a05ac1b8405997ee041c02c404b8bee303c3688955061a449c13e82d70096068c1bc404b8bee0c342eb91271ffe09f4025848a80b3302c02c8c090a3a301c06c8acb181e066437f82e2833317ac3a088932139016606c85230a3a004c4aa8059033206840dd81af06d906862aa830d047208cc044837c83331b44009824f033210bc6028c0b159629c46078c070bd609c42b384c30e35066624883eb0fed016624d8c0518162b2c5388c0f180e17ac13884c31d661cf437a80590e39036600985f705c2148c06c81a30a3a30146058a71181e301c14d826f2341036628e8955061a03646078c0b0a46301436883d905c2301c2b384c30bce064c0cc8deb039e0e3c0e681a1049e09742c587c10e261c4437a8fa7236e38341bd830f17822c54162847b267e10b20d0c3d90aaa0b842fb830d047207ec04492f11ba6039413d41998ace155418686ff0de21d0438a8eb30b16126c127922f0462022411c419387aa0e0a06ccc0b01b2148c60240d99812303c2b1851d09ba0b842bd852b07062f0406c8f7e8297131471385ad2245041e4f5895527fe184c5fb410584ae330a07ad09d0e82193c1a98e2681bb176422140d58bd61272068c2d9215102f6278838281270d6c1f191f900f9020e2ac87ba80d7004c53240678bc24704804405188de0682023c25b008e0c1c173404784ca05d406880bd01260bbc133826500d60ecc02381ef0be2019c04183830a4614540288dc1191d0346133826505de01ac02380d1080e102c06a824d0105035606a80d1080e0bbc133826500d6011c15e8f7281ab0344177840b1c36092c12681e31be5034613282ef205612aa041cf871c360ee47c2404784164484023406b810601ac0ba82ef03ee378a041c06b05de020c0fb8e130127446404940b5901a0982041c08300d60bbc08a826504ce0cb405a80d103ee386c27b81e31be1034698086c10d0e05b205ac175016a02f63ad807104c102d667d8175060e0d3c989861d1a1e208a049c4070fb5020e035806705de354a035c115065a019432e868702da0454177817500ca196433290e500d6020c20587db00e238d2041c17505de3bea035c17505de092c0f18ee080cf01dc20187da808f026c214401d8016084c6058c07094a303a00dc01b154a132c2a985250a2a08a470080490a420f642919351001600743d28027038e0d9482e401d80362a942928fde8037149400d855301a1006e290851504d5002e0098611008e002c00a846b0036099c13287db00ce14c400580130c22011c00a801b04ca1f6c03382d904b6131c1338553074612e488080bc80370b6419a801d0036132c2a985250a2a135445390ff0599006e00e8013008e0b64308800b002a11ac00d830509fa027c29880678bfa01aa00dc0130c22011c00580150bfa006c04f806700d713440e9844e80cf011c00580130c22005400e846b0a61006e00e8013008e0b6419a8611001600542fe846b0c7a13f40c1862300d60374234819900ce03bc1c1801a80d702642fe846b0026106405682f70c461894308822300d632fc990828080d70034008814b1cb6118c9ec8294803b002c16c806b0a420072035c305062213f4705401d8026011c16c83350c22002c00a80ef0a52146c159903301aa17f4235863d065a117c27e84210306188c25f80dd215e066400e806783e6360c05a401d802603bc00e806704260e0c0928c99036d007607782ab0f5e006e1098125120a3a0a005c1930c7a004c00e800b22424d4404180930396006c293806a81270c14387401b8c7a064c89093510016004c0238083003a0b640e58213012645e400d84750f4e10fc410401b80ee01d4005801b01d64d4404d8095003e044c1c384271fda09fa049c09b05b2160428f81131189020e16c801304ce096c19c877d0f021db43b48787034e3ebc8ac87850a3a1dfa023c01308f241bc0239351003a002c0e5912100d7084c3c24047830241bc31e82d9008e020c14e8455068603d425f875b00d602d4049871f054503d61a183ff013e01ac2108539052a2312041c04708f20b6404187a3041610646e0836b0e9e254a041c19304ca41bc21c805512a5011e0c0863d05b2011c312845509fa0b1c3ed40478302064c31e82d903ae50bc07a82bf05860b04082810703d612fc0988403095e12240fd809f0106011c05a41eb81ea041c0c982c303ae11dc31e818105b250bc30882bf03d63e5c08282c1053a)) (q (ReplayFast.packedGroup 6 0x3cd4799883f234d02060208f31022a004c03dc0c324d501ce0208f31007e3b8465480411e6237c403980a51c7501ce207811500020aa441f873503f5010608a800100820ecc1da83bb1e6637c403781f700223ca432a8232808338ec0208df1006e45fa020ce3b00e6010403d8f0880ff4e04753407b83ee3ca46b3878e80e7045403f403f80e63a9c08a81171cd601ec6f8803f00ff00046b1407380f637c408a808100e63cdc00082a91e624bbc2248dc907be07cc0fb8f3322fa3c247948e3b043201fa039c08100e601ec6f8800103ee3ca46818232810301ec6f88115000202040498099801a358a04ac0010126003403783dd1e6e0ecc1548f3102d6013c71d94311105024e1ef90af1cd600041548f31007234e469d917d1c76024c79a81f71e5208fc797810b021a119416d8232810301ec6f881150186004c976407b82d6045402d811d230639ac06193a100f501f600980ee80f7016c0b58f33023a39ac8c180c3022a0434224801324d63cc48a980311b66343201acdb5049a3cea000c001033e38ea000c0011dc201ec79b819908221b5436c86650d0e05c403e803500563c246f881ed1e5209440404059819a11849c0404f9ace49ca000c0990ebe38ec0548df1012a1d8c794800100b2084410c82151e123c9c0cb82088003013c0ca8f33014238ec0db81471e6201ec79b80ab1e5206640008f3b105a1b5433281ce800301ec79b81990002481422484111f724e3a000c199016a3b342468f351b3e112400040b5815202ac79490dd047e02dc05d8f2f1cd602d401f9356828f06dc0558f29014238ec03d8f37032a3ccc0cc81471e121e3c33586db105a05b479d4147836e028471d81951e66013c69c8d3b0376000603d8f370332481420886d50cf61b34332807d2376000479a848d028e3b320ddc3d70086116c229836709da17520dbc0a104b238ea052d2c3014700ac69f40a1809e066405080a31be206dc032807b1e6e066432b86610db6105c81d804f032a028405181b703763cc40528f291be201ec79b8f330b0a161c79d83d519f613d486790911e6906ee0528f29014237c403d8f371e6606640188da300be13d433086db037616142c381c799f63cea0ddc07b1e6e066420941b79dc2071c6f84195809e026469c8d3b08b20f2c33e90c680b306641b790d0809f3ce40278f33033e38ec02c8ee10152096202cc1b700b237c40558f2904763c9c13586d50d9a199410f878f1e1206546da405980f63cdc0cc80590dae104202cc05b02d6066403d8f37012a34e469d906121124bfc08a9183023a016473580c3002e11242fe8457271e0e547988357009a1f441d241b79e76090479480ab1be202bc770819900f63cdc13084170dae1b4c84481b70dce4bfc2b984a1022a460c08e8449037509861208f29015e3b840558df10ad215ac0db86eb093d06de0cc906121120e649c592ff08923a9c08a811d0375067e0278f33014a3ca40cf8233014237c403d8f3703320b4479880a51e52075c0248f35014237c403d8f37036e098411284f106fd09866f882691e1106de03d8f370332195c330903b0db6433c20b84f50b0a14e20cfc0a51e520264120823b1e763c9c2a283f1004a36d2027c04f1e6a0da40db8e3b014a067a0dbc04f1e6a0da40db8df10156067e79482410476067c79d41b78332098479480af1dc206dc735811d04ff338c97f42618332098436b9089258506de03d8f37033206dc13dd3910cc106de02d8199036e4bfa027c19904d61b5c36a90890d9a19940278f29014a02bc0558e3b1be2377497f8e6b036f04548c18461002d013e0cc8d391a76090411d8f3b1e4e09ec71d878f1e1206543c68f31009e4b0c6f881b7013202541b083c5004e0eac7ea850b018d09ee0508df11e7601ec79b937d274a3cc2135c19900f6104479b4261833201ec79b8417105a161479d85030a7109666f8802b00f63cdc8bf819984b20ecc03d809904c24df42818f310332425c05580a11e6a3ca471d81cf0cc61ae49c3852f0b05098612c80991a7234ec79d826b1e62352c1b08dbb111e11242308ea704c208cc79480af1dc2460c1408e6b009a09fc13d42819a664a9213fc0950ede0caa13dc24d1e5d09ae03d8f37077637c4130c0ab035d096603d8f37107e3ccc05583b51e523cc40b6823384823cea10fd1bb1e69082e2c2841483d704c4753416d81563ca40508e3b00f63cdc0e7866b0db610542c2816c83af08ec79341cf8f1e07cc784416d82da3cd40558f2906c608ec0cfcdb71e4d05b60508e3b01563ca404c835f03e63c243c786630d720f94297857e80f7029c0568e3b1be2067c69280b11dc2067c32e868702da02cc794819f015a37c40538e3b04a201ea0e6c6651bb9072e0948016833f02b46f880a71c7600ac0588ee101663ca404a8d391a7604548c1811d00b239ac00b80c30892118479981cb00c2195c81d823f047634341ca8f2f1e4e3cc41ab8465033e013401341cb815a37c40588ee12306045408e8e6b002e11840619153002649aa0e3c1152306047422e81bb802e39aa0dbcddd1cd506be1208f28833337c479b883f0776352c79840599dc237c48c1811d167239aa00ec01d00b218040098a7103322cac90e8727180a1a4c0d2c96d00a505d6101817480b30ec402c85231819016602c8c0482eb) (q (ReplayFast.packedGroup 6 0x112c040405d87a637c401b8e6b00ba197434380a481030efc79940719e72020403880ab006603fc41f40ab828a3ce2038cf39027200cc71d804900e20004055809f1e52102c79d8157848e05468868f2681ff38ec07f840b1e76090409140ff80e203fa0a2c00101764b1209cc00102720ff405d8151084904e602c8f3501023ccc1af8f3102721b540a283971e6e104c2c284f50ad2071a0a8c00309623cdc0a3c41123d21b620a2c6bd0273016479a86cd0f1902ee1ea83db1e62016479a80031e6e0f7c6f892a30cae1ae43c640818002020422c80428103101c25883c70856146c864405980b23b8400180811e6e04e420180bb02dd04e603b80ff8002027a05dc0ff1e62000c3428681211204e49518df101763ccc1e68cac81771a0409c80bb000603fc798868521124a8c6f890611e7201647708037271e01f40398005012b025475340bb81fe3cc41d983b5195a3cca02cc0bb1e6e05140a380591e65051e0a280331c76051c7539381001a01dc000809f080a3cec12382411e4e44347944147828a01fc00180ff1e6200d46f892a30cae19b40008c450f6e3ce203fc0371cd602dc05c807e828b03fc79880030272195c9518df1006b04f401a4139889203fc798903b0cda4e3c05e8f32806b00cc01a8e3a824707dc79440ff81fe040e0198e3a8197032c9c040ff87aa4242066c51900bd00fe2d28599007d010627883d1070500ce01b8e6b0066000c0208df10cce4392020c041006e39ac0018ca9031e3b8205fc51708f902f601b8e6b0006112423080ff1d4d02ee1fc83db268902d601b8e6b254a073433740a5800605ba049c03700ba39aa040c0010f5101f6224844b00e64bbc753407980020ffc3b24073889607aa021c04106c201cc02183c5070901ce79b8df1006e39ac016800300e6105439086d680e7010439a8361078232b48848f3b244200041c182e900a6144c0424059879632b2020cf31006e1114735403780e6016401b8ccb1e6100de01b80411be201e471d800300fa3cd41ad809301021b3a049c3e31e6902068448d2480fb00740398059006e32b4236807c809f013c6f84079800200dc5574073806e01046f880731e6e20fc0278f31006e000c0008db91c7609ec97f407380b23ccc00e803709623ce40398f3100f204a423684791d4e112c05e821312d501e601b92a080e700742588f39006e01046f88f3300060edc018805f0cae40ec0028d0d1d4e11240e54059803a00dc23b807c809f000c026d2a3217a435a020c13900f900de0018001006e38ec0ac8ee100823cc40268f3702de1a1484492a31be20f7c052404d80823cc401b8e3b02b23b840af8003000234e469d93c71be200c40b786852112017c1d991530b46440a020c0371c7605647708001009a01cc001816f0d0a422402c922526fe0894020404d806e38ec0ac8ee1000605bc3429089009a013c6f8883f00c90136000804d00e702046f8404d806e38ec0ac8ee1000605bc343873500e500de01b8f31016a37c40268ee100f2024c1d98ccb107d024e001827e80f301e47668157006e3cc400e8d391a760f3c17e84ef070501e60268ee1016a37c401b8f3100f20074001814302de0594342861f0616422482892ff0766024c00e80030962477494c8f3902520d847538ce91e65024e25f8d23107d013605a80371e62013400e815102fa3b3405d8ea7024612ec79b8093218102ee05d8df10cc6439205dc0030cda077c822814506360a941918f2e816b00dc798804f8002020201fc1af1e7500de00e8001006e4f1c0528f370766013a01bc03706ea000c6f88d451e6e12ec770816f0d061a1484492ff22a6379401f8f2881570004120875b1e7502a66f880030e45029609c929e814309c478f8fee810304e415440738cba000c02cd0b31e11015e00188c2807f084410a82191e4e43fc7844021802600540884003807e3b840018f37022a0f6c25d84370845000e0108003007e3b849ef8d3b1a72000408a803f1dc2000c0108103044e08b4020c1d71e510086001803f1dc2056473580411be200b4010840f107e45fa020c003022a00d61ef917c8043000c08a8021079a45f2010c003007e3b84010808d1cd500866f880211e6204647538461079632b41728f348043000c01f8ee1022a34e469d808d1cd60464753846100b20f0408881a91fa24882001c0411e6201cc01080351d4e38ec01f8ee1022a000469c8d3b055237c408c8e6b21f63cbc0408185267e015c0ad84bd1d9a000c31340818002045401f8ee100823cc40398021006a3a9c1548df1023239ac87d8081205601f2040c073007e3b841a480211d4e34e4000811500823cc401a82a91be2046473590fb1e5e38ec69d818702a23ecc7668003817e000c1228f351e4e14fc1109024806b0b1401f90391dc100860208f31022a34e469d8021006a120c0868023001a0444305925b09d60e2201ac04107aa3cc2010c4611c7604540408b391cd600cc039810b001a112420780011e66008479a91a7076601bc41f4021807e3b8408a810b004243ec7978245006a3c9a040ce3b00823cc403980811cd600cc224840f022a000469c8d3b0552118422b83d51e6620fc8d38f3501420294a0c8f2e814b33bc2758382814317f401f8ee11a7234ec0ce9039006a3cba049cdf100561124207836306c2) (ReplayFast.packedGroup 6 0x3ca07ac98d1312158c4c840d981b24822052c44d1fe1024e2aa8149012600940e0848e81230c340d08ebb06d901de077805d01c9014613380770206007400580910a4e106c21080510eca08d2048c7770aa218ec2d4829711b9014600e85290a4204540818267084202940f9806f001e084c94f80910412017402889f4814b099c03b85510a36007429485990836029408181fb268a12c480b82230a9209d42e784931b1619fa052c00b194e152426c81d480ef0454293852901ea045429385290a3601dc07f812304ce029473c8115090e1a3c9fd823b204a39da052c51b0a5214842938115120a2124090884b11fa178430187270dea02948b241238c46337c243902d25160c3c482884910963a447504103822a149c29480f481ff14a407a80ee80ef149c08a852903e601dc07ad28b090d01de109895e80eb01d403b809b1a2103ce1458a7881d711a400e40e599be338431340e181c24002066c83901b623ba065c4d10a063edc2a340bfa4e22ce40858e6102c102f629c87e281770eb401281d4803317ec00c40b9802629e205ac80f14ed025e18680968157004c17940a980963c92052c37b11f9012e308804a81330a1428640878aaa021a04ac1b1090d024e26880e4810b0c540df407f97862afc291801d1796024c03f801b00a606f4042407f8a4213cc03f40939796024c02981a31e22248a049c52109e6024c042c5150a422f240428408812713cc5e483070c7a037416c807f0a2a165495340858e4e1a4c0d28b27161226dc12b8c6d0a2a2c8a040c44d1e2101fe5e48b2713ca2f9428a82031f622f8203ec3071cd901ee2f78567062e483a03cc6050e4e1cb4345864f00e73e6407991cc80e30c740ba40638c1e3a2202fd1b70de63e9c1908e0c80bb241418088fc80b3068c109405788d60072027c12110920e4c421404d80a63002024c12900f5011626887488087158c07a403f8896216201ed17d02d100e60058a76806f0114062815501d500d6101814a806711d400e401f86e21c9a002c5e10f7e13ea001c3c32441000605d80331be2007c0028ee1000200d4798800307763cdc1fd84bb007e10aa001c039006e39ac0198df1005a007c0018063017900e601e8f37003e00e41d780051dc2000425d80bf085500f601a8f310066013a01cc0351e6200cc6f8801f00060fec0268f36806b00dc73580331be200b400f8003006a1c3405e4035806a007c2699220806b00d479b801f0072161401e8415271202f201cc039006a007c9be8f3b00860d8423583a70e6a0e0c2cf8053191d00f6021801e8073007c9be8f3b06c201641d48d4b1afe11ac39a838300a607642888085185100d600f800107f600fc2134033803e001477083cd027a45f4081401f9a7634e40028ee10066007c09780010976466425d85a30f6100ce01a8039000a3b840198e3b02ba054c1d9883f20ca433201ac0591e6a00d46cf8f32807300e44418102807300f479b8df1107e00e201ec0051dc212ec0028ee1003e00040978186807300dc7358003005a09ec02f403588920014770801f006e39ac00180351be200b49c0812f00fe032c0678ecd007212ec41f9282807321c402b403588920014770801f000204ac04c810c803f001477080351d4e3ccc02c8f35006e39ac001803d003e00e4963401f807a00dc7358ea70172016479a8f3306be00147708003076620fc3e28f3b003e3ce4622866f0cea1b3485583e50ade0e6a00fc0051dc2000400f403d9be23a9c79980051dc211242258f39096a00f493a883e807b00dc735802d00b23cd4799800300be195c35c91ba80733b9c360401f896e4922002c03d1e62007c02e8ea7014a00140388f3b048201247944005803e00140198e3b1e6600e441f813122f900e602c8f3506be422483080371cd6000c1ca803924ba37c2038c36108c2442202ec00300ba3ca40248f3b1a6600dc73580b9007a3cc400f8071000601ca024c0331c7600f4798804902ad017601b8e6b017200f4798801f00e2001479b800304823cec02e84150dae4144039d2a5188a112471e8f3280bb00dc73580b9007a3cc4038800304aa05cc9be86851e664144622403d803e00140198e3b1e6e000c0268df122fa051c1da8f3303ee07cc79482411e764e8c05e84730cea1b6c105857c803f001479b8003007a3ccc00f8f31009a0f346f8403d876600f400f8f30807b016479a835f000a3cdc001804d082237c436b803920c20e5200fc3b300060f5c0548814800b00146f8803d07ba0004224801f007301c401b807d089601cc04a400587b6016c02e8001000a454c1fd803f0f25001602e803d08923cc40388001000a007e79983fb198e007c04f4005800600dc735803900be195c6d1800509ea3a9c03c8f290102167408440819e7615a401f8bc8807b00dc735805d1e6200e402c8f35000600f475380811be2024c0558f3322a60332055c00107f61184663801f0b4d024e01b8e6b00ba3cc401c80030766017c32b903b1a1a0f1c7994081807a3a9c0918079800208ec1208f271e7601d4681403d80b23cd402e8f3106b600dc7358039000602e49528647010237c405a8e3b007a01e4794403d807a07b4784819102a101e611d82411e4e01e479d40818ce61974049405d80ba3a9c01b8e6b00e202049529051014b1a1405240818892))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc0e9851f2016010c05981851d86027c1d381f503ee017a06cc07d03a6147c059801d0c36036425f40b38166055404d842682ab16ec2db87a30335036603e85bf08ba07d41d040a987b60f541e580a880fb01f42ec85d701d614b2054cd871b1a0e046c2409d995e046c68d407f80fe15b42b08c80810731cc4b18c7480ff126463c407d83ee07d42ec8caf0b4a14a46c6804307764ce2035c46d0039017e657804b9b1a0ee46c34043836e010c5e2401580260052021c04b00be020c31b80430bae300c04e895080bf012c02f8bd50086020c3098bd71e160c344a8405f80be012c593804b13ca004c5358273054a3d7403f405f80962b144f28bd70096004c5358b75010647ac5e1852108f22f24235889d04ae2ef440d87ff164d012e025806b0086020c00989970a4e06bc5e48bc3015229441fa81548097020c03e804b0252227402f831d10161a7432986a50e863344123910a809701ac4ef807d124606c45e48567054a13d4590830d0086020c2eb8635012e3c2c2bd804b1036369a03ec19f00d605844db89a702e2273447080430106036403e417180d605844db831502aa01fa06cc5670b0a13d4041861922be278406c93fd139905862b3858509ea010c04185d702c2250c18680970c4e15ec6d38d9705c2020c025881a82c3020c31a8949010618dc31a861f16422dcc06cc5670bce03620aac5672216477c0b8874080d701ac0d88bc902aa020c03f8f5d034e09bc1398a950bee0b8414d415f84ae444a0aac15f035e2f0c26180130bce020c0b08bc90ace47ac0aa8a3f00ae442c13b8bbd0e7a10c438e41618986004c2f38083025222740b98a51200209c434b86910c961be4220837282bf020c03d819c80bf015c5de404380d6020c0cc8083033a017c0af89e500862dd412b8593095a1ac4126833082bf010c5b9805f02be2f244ef81a70aa22f1c7808b1e82bf017c0af89de81b30c5406c923282bf12b42b380830a3a2f1202fc01d179a020c31286170c662f240218b7302c2017c39e851d178a48cc58f405f810611e4972889c8087189430b808302be010c0d486330aaa156c5618bc317ca017c28e8bdc80bf2f24850805e835306a4041851d178a06bc5e1862502be06c45e4808305e2047c30e81bb158a10348ac41bb835e2f0c1388f5d13bd06de28e80828087010c0cf41b18a4e020a021c043179906be29180828087020c0cc815f035e047c041851d158229a42f5827123e2010c28789e2835f13742c2852f010606bc1878ae50ab906be2f380428353047c532415f82be020c16e89431d3e00720afc083023e185c02b815f0f1604a400a415f82be020c28e82dd00ae2f3c2918bc3032e067c408811f0c4a18740d49159034e29dc51f913f0e12204a0d4c0830a462f0c28e811f032e2f7459187f114d1067e041819d8a4e2f220afc08302be06662918bc282bf047c0cb8a6b17ca2c9c3f889e481072f2c041801302be2f0c30487270dea066453b814722c906665e5808302be2f345e18bc70c12177c392891b02c309cc58f415f9796020c0af84dd0a0e01fa0afc5211792004c53b81ad14d5020e00e8bcb15ce002c5e580830c121cc435b8bc9002606640af8a6b14a20fd4350873922aa23ec198855f0936265c0b5824f283e0244533415f979a2f2c0b08bc3243a06640af8b73061a182439386a50d262c7c093d40702d6049a0cccbcb02c2020c0098bc9178606644a888f5126a248c0028eff1b960bec4a64199979605845e1801311c2487447a40839052020c4a14197801600720afc0131796265c4f2815f053e2732041cbcb02c200740cb86090e4a3e9c39380130aa22f0c041889d02ee277c186825f05762f345e18b1f0d4a1a4c37a8199024e2dca0ccc14714a20fd40df84de824f0c5409341978c121c9c0098bc30b2629920b0cbcb0026065c0ce81610a422f220b0c6090e5a193c393868b02c2014c0d18073033106760cb82a509ba01fc5e5801309e6265a0ccc01b14a1065e5e58013032e1c9c3498abf00a6068c7f88a64832f2f2c7d18abe832b070c029419189ee0002091ce41024638dc721418f8aa613320c6c553226504de815801c80b301642dc4047808e04da079c0f314f1061e18b82710d6e194c198823d1fc105ce178805082e3179c2b384c30dfe08f427d40058ace130c002823d18d905b6187812682cb074c0c692ef266105860ae805282bf26dc0098b2517862c9c7d78a3e82bb068c0ae868d02be07f4129821a82bf068c0ae8715257a157c129858a82bb1a547d0415594d60c7451f41219932050445a408382aa048431c815d0c22146c20487270d261a9403581a70426277c12f83f7061a347404185bb03fa4b5c58f86711f8a035c0a1893c82bb146c20487270e5a1bfc5e38bcd0dea45941f3856d2786092435041558026299406d8f3e8243004c0d1851b0242055439384088243146c0d1801302420574204872702be47244cb415fa43a1f7a0aec61107ee097c0f881dd1aca055e11e80008243146c08a80130242068c00984090e4e39fc53241558dea472405a4151a2fa1a3c9ff848682974cac60f414786f629920a2c4b1003904f630785f0827314845fc41319506280c90e8c488257004c537412988f20072091ce41150a085c78741038c36188c1a8873681ff140c29640f38612) (ReplayFast.packedGroup 6 0x36ac25f92f7025a33346a482491b41017600b802b0c3618842d4802f006e0104238846102660172025c461006101062db85bd19f2059c321804326fa0eec67a4037805614a4017802b002e186c31085a90bae4e8c01b8c9d09060b4c23e40378086186c2eb848308fa12fc0978cf9077233da017c02b002e186c31085a90bae14a4021802f2746010402584830c36175c01b4041805e00ac294861b0bae32bc241803788fa04fc25f40319b5236ac1dc8cb4805f00bc018802b0b0a005c6ba939f195500c60158529005e010c06c83bb00ee02a2017c0170056186c31085a901ee190c9be8d6d047a35040f38d84805b14a4021402b80fa010c04e802d008202bc032805f005600bc05480950b0e04742eb88b5047e1a8445b402f816207c4057807d00ca017c2ed823d0062348466c80610cae19640ef86650f1e33248f18037018633fc9848ce680570194020805f015201f4021851f00ca00b42c380b1015e01f402f81f10056018432c86650cae077c11e8d21005e1e3c046402f9a4200bc3c78cc902a645d467f402f8bb2175c2ed88fd120a019c424402d80ca017c0ab802f008202bc03e806500be08f46a48d15014602dc01680310276336205bc0610cae19b411f8d3d20f6175c2ed8a790e6e0a9415b8ce702361b1408088b501fa178c060900481470bbc65b80318bb2176c014802d006233646a086bb01e102362ed8cc901463362017c041015e01f4032805f016e00ac030823d0cc2352436d8416805700b4015802f19ae023466240b783e202c6032805f02ad01f603e80af80ca017c057407d80ca017c020807d015308f46a440a382b203ba03ec3b300be17641dd807d0706350203ec23d00cb017c02080171aea32ac69a806507760ee46b68d6f26fa4cea032c041002e35d465580650cb2199432b805f1a6a010c03e8d650276028c693802f002e176c1ea83cb1ada35bc9398359199e190405b91e28147005c0f88d6480fb010400b8d75195601f400b8ccf0146019203ec017008235d4655805f1a6a010c03e809d008501f600b8cdb00fa175c2ed88b5015245ac7508c6d0a3e2122054c01700ca1974343865703be02a4676801702de34640a993091a0902a600b8d650162005c6b280a9261901f603286590cca005c6b2807d19b6047408c8d1919da02a680e80a88163005c24280a9849235a203ec115002e17642ed8f1d00fa333c939838b1ad901f608a85db01de005c8f181590186346408d8cec80cb005c2ec85db274a35b403e806100ca00b408a8cdb1e3a0e2a03ec017274a35b42ec807c80bf010402f807783ce363202fc1e703ba02a402f85d90bae14b41d993f11a55017e05480410a12147c0f3805d8096010a020c3db00ba01dc0588041002e017ca1781fb26860c8a02fc01703ce017c99d8d34812b08f468a405f847a09046a8405d81fe01dc020801707fe160446283ff0b02126c05880170bb216dc31185d70bb616f402f8505012a040c07281331672038c02e821c81cb005c31180e51a160c92081c2df056e039207fc07701fe010400b85d7268607ec16f8487096205046bc40ff8162005c07f81031af2079c0a0c23d1a99040e2eb84b11a6e0ca207fc017285e0c8a058c5d7097602c4097848680ef01dc00b8cab01b302a4057c23d194902a60f38cae80ef0f6c05780a90082005c06c8077016203fc0a0892f01c903fe00b86230c360d442db85bf03ce0b3c39b811501fe42cc32e8687047a34541978d3c81ff005c6b482491a6902c62eb80b1196612ec215847d07f6190a03bc5d700ee12ec7e1407781ae005c2db85bf01fe142449782cf00ee040a07fc0170086039409d88c501fe0edc6c340ff802e03fc6b4824d1af903fe99a823f1b3103962eb8487090612c432140d98bae036424184610086005c07283b71ade08fc6cd40e5802e4cd46cc823f1ad9036602180a90082005c099892f118a4cd46c383b71ada02ce1208dae815f02a402085d91a5a0f6c02180af1a620edc1c18d2e815f14241248d20815317642eb83db0a5901f61d9838280ef005c09d821c808307c403b80411b0901de03b81dd0002092c6ca407780be32bc6c383b707b6010a02fc5d90bae0f2407f401782aa005c2ec838303ea361400b804300be37940fa83bb1b19017e0fa8d8703ea005c02183b91b1a005c02f85a50f464d2202fc5bd11b1005e04e801700be01f41a3807680fb02bc0c2405f802e02bc02f81f700fa07d40f181ef195e0004695818b005e0ecc1e583d5096a02a46c38d851b22112c1ac8cf11ae202dc9c0407d80be175c059401781b2017c2eb81f50a3e078c0fb81ef000232bc695802f00fa005c45a407d995e346c02f824f0c46186c3108c4302e2039403e816082e3346c02f824f0c46035c0b192ef02c333c49f682490c9905560fa81f7195d03662ed80ef0c46186c31080d903ea039206cc5d90bae176c02e407d8c46176c977833e802f346c311861b0c4232bc03e811d002e0392059c17d0901027e5b88b6d0ac62da204ec477003901f604e8cf080bf078c0fb807d0a3e010c04f809b074e05540fa805e813f0bb404f40778bb2188c30d85d70c42176c03b409f8166027c19440b38166027c03587368167027c6c085d9153a0074234804307060dec6c2409f813e146c03e409f80fa16fc31185db01b2)) (q (ReplayFast.packedGroup 6 0x3a44dc80310039022e510844522c900c6304872501fa03a400980ff0062022a07fc9dd136a26544eb85df066503a675c801d0b2603a207ec01d0c22154433b86091d72022c2c989cf137200c6139803113ed03a6009808b94a6290453e80e9028e022c28d8a7481d3107418a80e881f3182439886b7002629e4078c99914a629048c68a7c800f11dc00340e991f63e4c39c4093854a09e47fa40278292024c01340d182fa18f406880e881cb05dc31e839c81c718448128d5681bf11d4021801119ba04f206cc8fd019a21248f58834812f14545f74017802e025a065c017119d031e00b80de8183005c07c40b7802e4c72059c0171d5102c600b83f68013005c00440af802e2842055c0171fb102a600b87828147005c063409d802e0bf204ac0170dc5023600b86268103005c2ea407d81b623c2033cb711522320c51387f11929018650b8a1d141e0014510405f81b6240474e40078026019c021805f0c02001c1c1806106f60202030c0070c121c9c3498ad7116e47dc53e4007800e010c033808d01ae0254030809d00f90186030807c812b019c0218007011a035c05185df1ffa1c9c39286930d4a1a6c04a8fef27ee2902051c067000e025404ec5e50c0a1c9c3498fef14f9023600e830102ee02349e08143012a179430287270e621a94a108a41030e2cda04ac301061a182456b8727145e1a4c3528127152d0236046807d80fa3ae2046c5e50c0a1cc435b87270d4a1bd41bd84e7011a26643e58a40811b164c0c389f680c30c5c2f286050e621adc0c38061133101f651785931351001e021806700be0dec03e8301000e18041c186030e4e2aac5c386f50d4a02048db8b7f064a2c2c13c901300563db40a1862521690206055832504f23db203ec5df0bca2af2033c05f00262df40338a33150e0c5c7d186a10e621adc496406780ce1cc45668187183101de0098a7280e701dc03880670e621adc392869b10ea414c44a919b047a485a030c2510661017e02f806100e501de57a8ee5119901ce06988ad01a601c603387270d261a22033cffd26e50196177843280c3018400e82ef0679018602f80d30426068c51a891680bf047c0698a7280bb17c4021404d84ee01c200fc013003e29ba025c56314ed007e0258129003d012e025804d1152007c0d3801d08ea1b7c021404d803a27a400f804d0a3a300c0258017003e18d44a9809708d62fec0218bfd07d22fa2026c52b003d012e00f852317f100be7c28f1d0759007e6018c01003e00bc7d7812a805f04e4017401f8026254c00f830d165229bc60086090e4e1a94349804b12a5007e4de801f13a216cc600404b803e049c5bc402f980200bc2798bff00962ff45fc8c011806474c30487270e1208ec9ee402f9802007c025804d00be00bc02e89d11402300c2b18dcb13790176600801f243a2e3402e8c46805f0184601804b009a300430487270d26017c2dc8b4523a6300430487270d26017c2dc8289009a26f412b802e80c31134600405f809a300400f804b0026295453b899b00bb095c8e98c02809b01340098a82809b30041448131089a300430487270d2616e45a3404b8026012c541801f172230043048b4704e600c4601404b803e2de4600804b009a4874601805d053e26f202ecc01180601347fe87270d4a1a4c4a9830d024e2ca2026cc0118063ff439886b70e4e1a940268013003e254c52a805d061a155402f8a311ed2290a02fc04b180601742aa8013003e2954600800514862a0418a84d103a617ec0658faa80bb007c0098a5518023ff439886b71336095c7de8a428097300c025801f171a30045a18055862a0bfa026c1a30096004c6008a6f1d8e2fe2025c01f16f22ffc02681a31802012c60185df00f230042798f111379012e279801313361824393872d0d16193c2268072805f007c52a85b9161d007e017804b180a015412d802f00962d0c0098a7f1802300c4a9830702fa19a4187801f1ff90156017804b1686004c53f8c011806254c18389ff187e05f402a804b005e01740058ae080bb254c0be802f00962d0c0098a7f1802300c2ef8307063a0dc4808402b9ffa1c9c352912b00564c6202ac05f188d012e6008953060e034c16c801d1d3e13f402a402f92a600bc06e801c805f0174600895309e613740098c03060e012c290817d1506280c629802f00bf3ff439386a51dc61bec997405d803a3004601895300260c1c31e817d1a3e29dc0408b4480973004601805303460ec47888b40808b157c2b3814a80830dec3f2403786f6010a018c7310d6e1c9c3528fbd047648f2017cb430a422d1a015c55f0089005e00b81f90055005e00b8d65005607a40ab402b805e14a4015402f806200bc65c8043266a32d41da8037197900c6018802f805e175c0208459096211f2020c02f0056005c30d8621272a16a2018c043005e00c41dd83b7028a36c2018c0430bb20e0c0158017009600c2017c02f008200ac2cc805d047a09040f38d5080bb166400b933b03ce34d2025cd6d0b3202ca020c02f0056005c6b285990482365201bc017195600ac2cc8241198100be0208037005e32742308cb9197a00ac0258cb5076a00b2025c5d90325010601b802f0056005c30d86210b521764020805d00be00b41d983bb0706012a02fc4611b6200b46c685d90c36175c1d983b7090e) (q (ReplayFast.packedGroup 6 0x2a440258a788013124c00f400780fe020a002c00709e60012003c01d000a001c004801b01ba00b44874009804e00140158ffd0e4e1a4c052801f00be009c7fe87270d26001400381950056018424d80590046015402981a30011008e01280230461015600380050a42009c265819526a200ac0548b7700a62fcc0ae80551375018602f80271ffa1c9c3498005000e132c0ca93510a4200ac39c83770abe49940298e9b03463c4414880db00c201c448e80a912d101c61bb855f00a6068c93285df1dba01c446f8079121501c6265819526a202a404b4061887a42340a48757013221fa02fc027000a001c015805f00c2145400f805909363b74029815d13aa01544e1406180be00ac002800700a60574471405f800a14844ae8027000a0184002844d000a145421880271ffa1c9c0038553099614840158f1100be007c02c849b06ee1b944448b6105260b7c0c840619ffa1c9c34985210026014c0d180f2800f009c0028521000e2cc40d68b3280631a94349830702fa05b4815402d800a141c0154027966e001e00286090e4e1a4c0d2802a800b009c0158005005a01cc00e8027000d00b6013802d003a0cf41778005005601c44564027805a007401580050c121c9c013830700160b64815833502fa4a2c187824f06e22d745ab91d316b1009e0188027000a2cb2013c02b053e009a018c00516f900b6002895680570a640098a7d003e00740168013005629e4018849b1dba004c016851514e900c60098a7900b200c453b4059832a0db40d9805280633ff439886b70e4a3e9c2ef84f30026474c84e824f061e19a4078402d80260014539402b800a148403b4027800a3062004cff10b722422002c005060200c41f9801d0c2202c4069800924522b4c5c186050e4e1c94352869b27ee2cca004c00501a600245558b8700620fcc2aa8b0b25b600ac5bf4009800a002456b85e50c0a1c9c39286a50d364fdc59b40099ffa1cc435b87250d363e9c39386a5000a0c0401883f301a609e479687390abe126ca0f8009152e49a47de816b049e024456440098bbe061c9fb8026800b016401680310aaa01d4308860100c2002430487270d26022c5998005165e249418680ab04de09f4141828514820a3406d801f01ae21fc04380c08157249400f86111666001459784d10bf60204018830d0aaa01d430487251f4e180421e80b7087618fc0559143016a49bc05c855f283e1d4c3eb40b98062444412787cf034102d66d291bf092902ae26880ab064e0592045c009166d018607c8059801200b45988b33035a2cda013c0131481002601880590c22155400480950039002602c802d0c121c9c349803100122584601801d004e22dc32d80b4804f0c3400b855500ea36b40bb8a7d0ce2035c9bd81631e1a0f640448026801300b402c80310aaa01d430487251f4e1cb432787270d4a1a4c00e801f011624dc5c1830d000a2dfc2fd84d10012455c03081fd040e381c2af8da507da0fac0bd80b914a619c437d8fc4817309f47e64009834616e4529827d036a07140044061893600c403081a0811700c42aa86090e621adc3928fa70e4e1a9437a91bd24d23ef46e58085093605ac127855f09c2507c0d18091042501660168031011602e402c86090e4e177c3928fa70e12246c2d98b83213a0bd49ee405992b60c3400980588173309c30487270dea1a4c8b284450ce202d60098a7c8117022c30487270dea00c405c8c26811700b430487270d261bd401880c70116068c2dc80b5006206d416a827d0c121c9c37a81a309c2130461187f5000a306c2fd8009003d031e30487270dea00c405cc80f0346022e01c821280c300c42aa81d30bf61824396864f049e09742c587c10abe0c0a01cc0d1003900b60098061005a1cac53e402d8c121c9c016806103461bd4407801d011618e401885590e4a3e9c352872b14ee2904042803909c610740a3408b8d2600c452e80b1126d018600f803104260c342ac80c70039016630487270d4a1a4c5988a771702049c613402d805a00c418283b300b2068c06580130c121c9c37a80b506f60e3202cc263060a1564109823905b24b8c06881508073182439886b71f7a42c46e5403180c200c4069808b0072007400982d90c121c9c349800b251629dc02c89c48073004c045803101a61824393801d0b2600e2045c01d00c200c413380d305b2182439386f5101e068c19a821280c302e430487270d261bd400980610116459422292f8811702e4018806101a628740058a0880c303fc07480b90c121c9c34986f5020619c404580e90062034c3048727017203fc16c86a509ba046c08080608237177c30487270e121c9426285631cae4ac4299849b085e0f8408cc491003d040e07f80b90c121c9c38489cb22b62712080c1d30002090c1248cd081ff00c407cc19701a503a601880d3002602e44d0899301d2065c53b40e98c121c9c384820527b902e601880d30c121c9c00e859301d202e400982d9001629dc2b185611516074c1258000817318243938593017103a630487270b2602e4018801301a61824396864f0b161c9c2c9801d0e12002c98a8a76806303a490e803101f103a64e7803101f200c430487310d6e03a44e58a2501fb095418940e98bbe03a418c864c81d300c430487310d6e03a412a89c681d32cec77f40318602) (ReplayFast.packedGroup 6 0xd4030861100be00940428045004201c4016807700e60c541868555002e18fc026816b06e21ac439e8fbd2466093c04c85fb09a2006423680c7018212a408c80810112032c3b74019811600642f49138809b0c54026403580be01142b18035000a1314038802d04e60c541029122809b23fc8f7814301ae036ca1380a4806b01142b1805f004a01c40168073006a09cc18a830d0ab648f40fe856523bd009602f804504ae02a4016918d1ba21ad40d3864f004a0012022c08500b100860428059010a02a4016807900ea017c14480410bd601cc010804d26ce057c002806103fa154c022407980be01e4042802d0152016403a830d003a010404780db014a05dc1b886b101f9023e2f586710d221a6c84393f6810b0074009807100be023c04886970d221be47d39087005a14840028087017202c40208073034e0d0427280610aa20212048c02d010e148400285b9034e02e40588072811f14a42908090806b017c35587430069010e06a804280ff01fc70880e91ef101fe07980e71c25019e06991c30011012e1778014804f3dec70b80f11f01009628a81b90131008602c805f00e202740828074802b00f400a802105b218bc0434021802a00f419a8086802b00f400a81f504ce099404380b52056050c080832a802b00f407c807f002a17e401e82670c7a009401080f708d2030425f808f08cd009612d8267002600a4005851500e601840118027000a13140534021802600f4038802103ea00f403a80290bd609c47f786910d3602dc1574021807a010200ac015007a03e200ac1f500fe099412d8267002600f4052863d004a12fc21383f90136012c0fb868f002a0084195839d26b64fbc70c86250c52369428a8066804b147c03f401b803600940d3809e814f13fc01640979c363dfc0788f8480ff029c01e809904ce004c014807f01ba002c2a984cb012e03ec07781f5194e000429281f70452371c74280e909ee3a240848e8c80ff099c01e807f013202ac3898267049e00f406840ab807a018405f80aa81a3162c02c40bf807a00a4349867104b6099c06880bf00b1034601e802a817f1c2410040ab807a02a60098070814f00f412d8013013200a4038800500e6130c8624053835622b201ec52308d611d4178801300a605f41839121007a40ac34780150655018e0788e2b1de9014e23584750a3a0bc4009802901de014c741808300c6464474280f11b8e07dc0f4833a810703cc0738e8503a2371a029c475070500a60148013014e02a40c0808305e202fc06680ab0a42014402988fd10ca20d401b80e0815700a400980a90302020c05f80cd1d4202ac03ec31d00f902ae014801301520604041851d1092029c8b58ea109d2179c316873d0e7e1bd437885890a4623f426191b701e637aa054c013005202a428e846b08f2212475080bf019a01f4068831d10ca02ac48184c90e7e1a7c40588f881a300a405484790c7a0bc4854851d017e004c29180d8817f00a400984791fda11ac28e82f10a4e002c00a84e901e902a60148086814f004c014847508ee020a03ec07d10fd00a606b928101a218f40be80df097e029c07f830702c6038c014846908d611b40a7933d020602fc05481f50c5d040e16c80a908ae0462071c1430c2207fc82d814d210a038c82382b48053035c940863d02fa037c25f80a701a24484196814f209e00a408182d90016005419a8237022a11e40118efb17a6386a081c32b0689040631e804701a2448416c83350fb6100c253801503fe408c82a80e281bf18f4023801301ae037c05280db00e1037e31e804701a24a04178847508d605e4258917d209e35ac06f409f80c2006c0128107013d03fe0be83070c7a099c1aa90830cd103e60be808681eb15ec6cb40278036009a021c3bd008503ce1da804281e30edc02140e98772010a073c3bb008503561c98042803f125400f40d3892e007a065c3ed003d031e251801e818310d400f40b98c26007a05ac0d1050d02ae0098172812f132c0c6409587f6355202ac4cb031d0146009805080a7149c04a404b81360ae201ad2330155009e04b806114f2014c01380d5009600d405a809900aa46b4382874122160c3c16c8137010d00d60298061004e007453c80b500aa145416c8005006a02de7528086816b057c18a85ad02e900660e9851f0031027603881a700e5025600e85290a4215640488383013a4ecc04a81f9193d027600e82630c7602740c190830db90276131863b0ab202742d4855f0a4214a4048801d01a2001418291251f0607f436587ab00c1027600e80d1060a098c2ac84211f0602747fd820e813b0c142ac801d0c220272055c515013100160028c1680cf00140334045800a011204fc005013d02a60028120814b001445a4099800a307a04bc005133d02460028124811700145fa4087800a257a041c005120901fe0028c8e80f300149164077800a1fea03ac00515a901ce00289f480e3001453d4061800a309202fc005170901660028c2880ab00145304053800a2932025c005147101060028c2c805b001459a402b800a2722013c0051521008e1338265003a008c002801304ce006c12d8025004e305c00e84770086010404f4027800a099c28a8c8e804b00145118a1f0ac6289a011c0050026007c07a830701ce05f421a843d23ca0cdc241401b800a)))) (q (q (ReplayFast.packedGroup 5 0x3adc7bc8f7d089607245f788b9203e22f2008c00d002a00e402c803d002612ec0088f1d00350046008803d001a0164015832b102e014c7b6401f807a0172008c4bb001a005401c803d00ba02ec007c24900010036006803d004d00360fb804900b200f48be805b0072004c00684b109764f1c056816900de43e4186800f0022331c00f807300be048c106805500ca016401e8eb71efa112c03b401f8072016475a909928363dd401f8f6e801b012402c803d22fa00e4009800d002a4a7c976813523da3c741d680c5019205a418680670412015400580ed0a72048c010805f04823d52006c059007a007c04093470019007e0248059007a018400f8f6c801b016401e917d02260204866800f001a004401484d7000a083a014c04900b200f48be801300523a0484c808581b62662040c0490052506a03ccc23185615b460e40779ef20794709407180720072014c02900e22b5a032c03700c900a6014809280eb00a4136407380521d5a038c02904f101960148a9c80c300a433c405f8052226a002d2f30009016623c800480af18d400240518bee0012026c02916ed012e0148b7c809300a4192404780522962019c60f000900260028033001101060948004801300140948008805b00dc0034009800a043c0048004803f007c0024027821e0012004cf7b0012007e29180528013004c08a8d8f008200b400493b7008e007c656802724d64fac002860b09d6028a00fc0491dee002402093b7009612d46bb801e8097011c016811508fd011e01480050026012477b802d001201049db8d8f022a11ac0238f1d246e056c306808d009613bc9f5404b85620172004c00500ae0454977810d019e012477b802d022a11fc25a8008809300b400980411c2e04747198e890092017423081ca808f00a400980411c2e04540c480ef1dee0474744404581864bb2020c1e903ee000411e8f5a807b11d4002403988d60012001c003012a3a0c0738e88806b3c5c78a80f11bd900c62f385e917dd00b629580048057148c0024029803a001423c803c804b371c0748e848047108c02e40219efe3e1c0798f8480370eb402e4019a44246447b680e71ee5005628e80048017149c002c0a9010e006401c8019060e00842c28005003a18f406e817d002a342c032804702fe4ae41278023061e103c8238da70166351c0a180210b1a1c4c35292bb0059001600d801d000a006418380290096005414880e50d2e002c37c880f00c1006e0028019060e0a240108585034e00ac00e804b002a342c0728031049e002c389801b0b15008600e802100960062010c01900b2014405292e3010d006604380410026) (ReplayFast.packedGroup 4 0xe402c803d0026001c1c18f7f00a6036c6088bed1d1a03540174003800a00f4009839107063dfc01b8a728003004c02c803d22fa07dc0f981e90246000400180452811000e0018051193602ba001c00b0056000c008806b08c203ac01c800f02164bdc011401180820444001400f80e250b4001400d80861b248db4003803a0054001803900b200f400681d106560064707400d80b2004c006800f000600e401e80110036013c00b401b8026016400680ef0656205a008c0590026003400780cd1d42000c01c803d0036000400b801106563ad200dd17d0026329c0ed81e1024608bc41a401786563dba008c849009e035427b81170e0e0132007c01300b20034077800306563a02001c013001a01640778039007a00440078dc70006004c02c800d002203bc01e80391ca2003c7428025001212c425d8e8b1932112c43281c9009a21cc12480a0801f07a400740119d4201f4066400d807a009c00a80390022003401e805700d90036005802b0022005401e800d00b2007c20784b1002e3264029801a802f005400680110056002c00f84b1081e00e401e805900ae004c8f6801b004238640148017073e00d401d80631c26375c2258bef006e01344fc8c39186e01ec56c4029807a15ec01693ee8043016401e8052803700e402c803d23aa)) (q (ReplayFast.packedGroup 3 0x36c0428a7d14ea29e4018800e8013014c01b936c800f007401e802b0706005401c80591d0600dc9c18007010630542b38009017a3a32007c039007a004c2b38005008e057c5234005a36e130c37986f50dda1c4c27c91cd01aa0132001c01d002a0044002857b000600ac01e8007001e30846158561184d0046001801d0056016401e801301de3a841c18e83000f00dc60c400380060074015803d000e00dc4ab4007803a00f4015838300260164077801500723a0c2748f7f27463de447b80db009d000e00e802b002a00f4002857b0006001c01b800f00f2159c034400f807a0e0c7bf4007803a0054002857b0056) (q (ReplayFast.packedGroup 2 0xe40098001051e01fc536800d14e9002600e8015007a00e40098059000a001c78e83ad00560e0c0018c1918222fb40258c1513da159c06a82570002025c03a8f58800b004c00e803d00b200ac0048003002a00e49b7800f115e215c45988b70bce159c002400f8026007401e80590056002400180150072) (ReplayFast.packedGroup 1 0x330016007401c8059007a004c00a802b00060e0c00280071e3a0eb400480371ef2000411589ee800300f40158383002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31488 : (runProg 6 (evenMask 217) (s31488,get4 s31488 0) p31488).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H4 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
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
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z455 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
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
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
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
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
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
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4032 := (m.poolC true [11, 50] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4230 := (m.poolC true [21, 49] [2] 1 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4378 := (m.poolC true [28, 37] [2] 1 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4418 := (m.poolC true [28, 62] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4538 := (m.poolC true [37, 52] [2] 1 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [2] 1 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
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
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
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
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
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
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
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
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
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
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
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
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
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
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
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
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6242 := (m.poolC false [12, 18] [57] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [10, 20, 27] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  intro h23 h28 h30 h42 h46 h64 h79 h84 h93 h102 h106 h108 h116 h127
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u8 := (R u23 (R u7 Z305 7) 23)
  have u5 := (R u23 (R u7 Z309 7) 23)
  have u3 := (R u23 (R u7 Z312 7) 23)
  have u15 := (R u23 (R u7 Z314 7) 23)
  have u39 := (R u23 (R u7 Z316 7) 23)
  have u20 := (R u84 Z970 84)
  have u87 := (R u23 Z1129 23)
  have u44 := (R u108 Z2242 108)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u48 := (R u62 (R u46 (R u42 Z2360 42) 46) 62)
  have u38 := (R u62 (R u46 (R u42 Z2365 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s31488 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4614,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u23 Z1027 23),(R Z5288 u45 45),(R u23 Z1027 23),(R u23 Z1027 23)⟩,⟨(R u71 Z2016 71),(R (R (R Z5730 u38 38) u45 45) u102 102),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3071,(R Z6829 u28 28),Z3071,Z3071⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R Z4817 u93 93),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z271 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u121 Z1271 121),(R Z5392 u45 45),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u108 (R Z2291 u106 106) 108),(R Z5861 u127 127),(R u108 (R Z2291 u106 106) 108),(R u108 (R Z2291 u106 106) 108)⟩,⟨Z3469,(R Z7128 u28 28),Z3469,Z3469⟩⟩,⟨⟨(R (R Z518 u3 3) u15 15),(R Z4948 u14 14),(R (R Z518 u3 3) u15 15),(R (R Z518 u3 3) u15 15)⟩,⟨(R Z1473 u61 61),(R Z5505 u127 127),(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u116 Z2644 116),Z6244,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3786,Z7463,Z3786,Z3786⟩⟩,⟨⟨Z803,(R (R Z5046 u14 14) u127 127),Z803,Z803⟩,⟨Z1754,(R (R Z5604 u38 38) u102 102),Z1754,Z1754⟩,⟨(R (R Z2876 u87 87) u127 127),(R Z6534 u28 28),(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩,⟨(R Z4112 u14 14),(R Z7749 u28 28),(R Z4112 u14 14),(R Z4112 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4688,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1106,(R Z5309 u127 127),Z1106,Z1106⟩,⟨Z2076,(R (R (R Z5746 u38 38) u102 102) u127 127),Z2076,Z2076⟩,⟨(R u126 Z3204 126),Z6851,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u71 Z361 71),Z4844,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1339,(R Z5427 u93 93),Z1339,Z1339⟩,⟨(R (R (R Z2426 u15 15) u39 39) u48 48),Z5968,(R (R (R Z2426 u15 15) u39 39) u48 48),(R (R (R Z2426 u15 15) u39 39) u48 48)⟩,⟨Z3579,Z7195,Z3579,Z3579⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R (R Z4966 u14 14) u93 93),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R u23 Z1571 23),(R (R Z5525 u48 48) u93 93),(R u23 Z1571 23),(R u23 Z1571 23)⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6350,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3841,Z7547,Z3841,Z3841⟩⟩,⟨⟨Z859,(R Z5207 u127 127),Z859,Z859⟩,⟨Z1799,Z5639,Z1799,Z1799⟩,⟨Z2920,Z6582,Z2920,Z2920⟩,Z4290⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4740 u14 14) u38 38) u102 102),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u23 (R u7 Z1139 7) 23),(R (R (R Z5329 u38 38) u93 93) u102 102),(R u23 (R u7 Z1139 7) 23),(R u23 (R u7 Z1139 7) 23)⟩,⟨(R u46 (R u42 Z2141 42) 46),(R (R Z5819 u45 45) u48 48),(R u46 (R u42 Z2141 42) 46),(R u46 (R u42 Z2141 42) 46)⟩,⟨Z3317,(R Z6972 u28 28),Z3317,Z3317⟩⟩,⟨⟨(R u1 Z401 1),(R Z4875 u127 127),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1384,Z5449,Z1384,Z1384⟩,⟨Z2507,Z6026,Z2507,Z2507⟩,⟨Z3647,(R Z7256 u28 28),Z3647,Z3647⟩⟩,⟨⟨Z593,(R (R Z4990 u14 14) u127 127),Z593,Z593⟩,⟨Z1640,(R (R (R Z5559 u45 45) u48 48) u93 93),Z1640,Z1640⟩,⟨Z2757,Z6418,Z2757,Z2757⟩,⟨Z3884,Z7604,Z3884,Z3884⟩⟩,⟨⟨(R u84 Z905 84),(R Z5229 u93 93),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u108 Z1846 108),(R (R (R Z5656 u38 38) u48 48) u102 102),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u121 Z2954 121),Z6731,(R u121 Z2954 121),(R u121 Z2954 121)⟩,(R (R (R Z4378 u38 38) u93 93) u102 102)⟩⟩,⟨⟨⟨(R (R (R Z164 u3 3) u8 8) u20 20),Z4782,(R (R (R Z164 u3 3) u8 8) u20 20),(R (R (R Z164 u3 3) u8 8) u20 20)⟩,⟨Z1222,Z5350,Z1222,Z1222⟩,⟨(R u108 Z2224 108),(R (R Z5842 u48 48) u127 127),(R u108 Z2224 108),(R u108 Z2224 108)⟩,⟨Z3359,Z7077,Z3359,Z3359⟩⟩,⟨⟨Z472,(R Z4925 u14 14),Z472,Z472⟩,⟨(R u84 Z1429 84),(R Z5482 u45 45),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z6132 u28 28),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3713,(R Z7413 u28 28),Z3713,Z3713⟩⟩,⟨⟨(R Z700 u110 110),(R (R (R (R Z5011 u14 14) u38 38) u102 102) u127 127),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R u65 Z1689 65),(R Z5578 u93 93),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2826,Z6484,Z2826,Z2826⟩,⟨Z4040,Z7698,Z4040,Z4040⟩⟩,⟨⟨(R u84 Z1002 84),(R Z5251 u48 48),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1871,(R Z5701 u127 127),Z1871,Z1871⟩,⟨(R u57 Z3020 57),Z6782,(R u57 Z3020 57),(R u57 Z3020 57)⟩,Z4502⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4636 u45 45),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1070 u87 87) u93 93),(R Z5295 u48 48),(R (R Z1070 u87 87) u93 93),(R (R Z1070 u87 87) u93 93)⟩,⟨(R u71 Z2022 71),(R (R (R Z5734 u38 38) u48 48) u102 102),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),Z6833,(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z290,(R Z4823 u93 93),Z290,Z290⟩,⟨Z1288,Z5409,Z1288,Z1288⟩,⟨Z2332,(R Z5865 u127 127),Z2332,Z2332⟩,⟨Z3495,(R Z7132 u28 28),Z3495,Z3495⟩⟩,⟨⟨Z535,(R (R Z4952 u14 14) u93 93),Z535,Z535⟩,⟨(R u126 Z1544 126),(R Z5509 u93 93),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u116 Z2649 116),(R Z6256 u28 28),(R u116 Z2649 116),(R u116 Z2649 116)⟩,⟨Z3803,(R Z7491 u28 28),Z3803,Z3803⟩⟩,⟨⟨(R Z807 u79 79),(R Z5052 u14 14),(R Z807 u79 79),(R Z807 u79 79)⟩,⟨(R Z1762 u106 106),Z5621,(R Z1762 u106 106),(R Z1762 u106 106)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6544 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩,⟨(R Z4200 u93 93),Z7769,(R Z4200 u93 93),(R Z4200 u93 93)⟩⟩⟩,⟨⟨⟨Z35,(R Z4706 u127 127),Z35,Z35⟩,⟨Z1114,(R Z5313 u93 93),Z1114,Z1114⟩,⟨(R Z2080 u102 102),(R (R Z5750 u38 38) u102 102),(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨Z3231,Z6860,Z3231,Z3231⟩⟩,⟨⟨(R u71 Z365 71),(R (R (R Z4851 u38 38) u45 45) u102 102),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1361,Z5431,Z1361,Z1361⟩,⟨Z2438,Z5984,Z2438,Z2438⟩,⟨Z3594,Z7219,Z3594,Z3594⟩⟩,⟨⟨(R u108 Z576 108),(R (R (R Z4971 u14 14) u45 45) u93 93),(R u108 Z576 108),(R u108 Z576 108)⟩,⟨(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R (R Z5534 u38 38) u45 45) u93 93) u102 102),(R (R (R Z1604 u79 79) u87 87) u127 127),(R (R (R Z1604 u79 79) u87 87) u127 127)⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6360,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3860,(R Z7578 u28 28),Z3860,Z3860⟩⟩,⟨⟨Z883,(R (R Z5211 u38 38) u102 102),Z883,Z883⟩,⟨Z1813,Z5643,Z1813,Z1813⟩,⟨Z2928,Z6602,Z2928,Z2928⟩,(R Z4314 u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4746 u14 14),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 (R u7 Z1146 7) 23),(R Z5335 u93 93),(R u23 (R u7 Z1146 7) 23),(R u23 (R u7 Z1146 7) 23)⟩,⟨Z2189,(R Z5825 u45 45),Z2189,Z2189⟩,⟨Z3325,(R Z7000 u28 28),Z3325,Z3325⟩⟩,⟨⟨(R u65 Z422 65),Z4891,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1390,(R (R (R Z5456 u38 38) u45 45) u102 102),Z1390,Z1390⟩,⟨(R u121 Z2535 121),Z6050,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3658,Z7271,Z3658,Z3658⟩⟩,⟨⟨Z632,(R (R Z4995 u14 14) u48 48),Z632,Z632⟩,⟨Z1652,(R (R (R Z5565 u45 45) u93 93) u127 127),Z1652,Z1652⟩,⟨Z2767,Z6430,Z2767,Z2767⟩,⟨Z3982,Z7613,Z3982,Z3982⟩⟩,⟨⟨Z910,(R Z5233 u93 93),Z910,Z910⟩,⟨(R u116 Z1850 116),(R (R Z5660 u38 38) u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u121 Z2958 121),Z6740,(R u121 Z2958 121),(R u121 Z2958 121)⟩,(R Z4416 u93 93)⟩⟩,⟨⟨⟨(R u84 Z183 84),Z4796,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨(R u84 Z1227 84),Z5358,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u108 Z2273 108),(R Z5847 u48 48),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3376,Z7090,Z3376,Z3376⟩⟩,⟨⟨Z483,(R Z4934 u14 14),Z483,Z483⟩,⟨(R u84 Z1434 84),(R Z5491 u48 48),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u116 Z2587 116),Z6184,(R u116 Z2587 116),(R u116 Z2587 116)⟩,⟨Z3752,Z7418,Z3752,Z3752⟩⟩,⟨⟨(R Z704 u110 110),(R Z5026 u14 14),(R Z704 u110 110),(R Z704 u110 110)⟩,⟨(R u65 Z1698 65),(R Z5582 u93 93),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u23 Z2832 23),Z6498,(R u23 Z2832 23),(R u23 Z2832 23)⟩,⟨(R Z4056 u14 14),Z7709,(R Z4056 u14 14),(R Z4056 u14 14)⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),(R (R (R Z5260 u38 38) u45 45) u102 102),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1909,(R (R (R Z5717 u38 38) u45 45) u102 102),Z1909,Z1909⟩,⟨(R u57 Z3030 57),Z6788,(R u57 Z3030 57),(R u57 Z3030 57)⟩,(R (R (R Z4524 u38 38) u45 45) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4650 u48 48),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1076,Z5300,Z1076,Z1076⟩,⟨(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R Z5738 u38 38) u102 102),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2052 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6840 u28 28),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R Z297 u102 102),(R Z4830 u45 45),(R Z297 u102 102),(R Z297 u102 102)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5417 u127 127),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2342 u110 110),Z5869,(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3563,Z7145,Z3563,Z3563⟩⟩,⟨⟨(R Z544 u79 79),(R Z4957 u14 14),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨Z1554,(R (R Z5514 u48 48) u93 93),Z1554,Z1554⟩,⟨(R u116 Z2693 116),Z6284,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3826,Z7513,Z3826,Z3826⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z5056 u14 14) u127 127),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1767,(R Z5629 u45 45),Z1767,Z1767⟩,⟨(R u116 Z2905 116),(R Z6558 u28 28),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4230,Z7777,Z4230,Z4230⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4730 u127 127),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1124,(R Z5319 u45 45),Z1124,Z1124⟩,⟨(R u57 (R u42 Z2086 42) 57),(R (R Z5795 u45 45) u127 127),(R u57 (R u42 Z2086 42) 57),(R u57 (R u42 Z2086 42) 57)⟩,⟨(R (R Z3235 u61 61) u64 64),Z6890,(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z369 71),(R (R Z4855 u38 38) u102 102),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R Z1366 u28 28),(R Z5436 u48 48),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u108 Z2485 108),(R Z5992 u28 28),(R u108 Z2485 108),(R u108 Z2485 108)⟩,⟨Z3615,(R Z7238 u28 28),Z3615,Z3615⟩⟩,⟨⟨(R u108 Z581 108),(R (R Z4976 u14 14) u93 93),(R u108 Z581 108),(R u108 Z581 108)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z5538 u38 38) u93 93) u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2735,Z6374,Z2735,Z2735⟩,⟨Z3864,(R Z7589 u28 28),Z3864,Z3864⟩⟩,⟨⟨(R u84 Z892 84),Z5220,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1817,Z5647,Z1817,Z1817⟩,⟨(R u57 Z2946 57),Z6634,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4338 u45 45)⟩⟩,⟨⟨⟨Z87,(R (R Z4750 u14 14) u127 127),Z87,Z87⟩,⟨(R u23 Z1184 23),Z5340,(R u23 Z1184 23),(R u23 Z1184 23)⟩,⟨(R Z2213 u44 44),(R (R Z5831 u45 45) u127 127),(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨Z3337,(R Z7043 u28 28),Z3337,Z3337⟩⟩,⟨⟨(R u65 Z430 65),Z4896,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1421,(R (R Z5460 u38 38) u102 102),Z1421,Z1421⟩,⟨(R u121 Z2544 121),Z6060,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3670,(R Z7353 u28 28),Z3670,Z3670⟩⟩,⟨⟨Z679,(R (R Z5001 u14 14) u127 127),Z679,Z679⟩,⟨Z1656,(R (R Z5570 u48 48) u93 93),Z1656,Z1656⟩,⟨(R u126 Z2800 126),Z6446,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z4002,Z7652,Z4002,Z4002⟩⟩,⟨⟨(R u84 Z945 84),(R Z5239 u45 45),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u116 Z1856 116),(R Z5681 u45 45),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u121 Z2962 121),Z6747,(R u121 Z2962 121),(R u121 Z2962 121)⟩,(R (R Z4470 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4800,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u57 Z1239 57),(R (R (R Z5366 u38 38) u48 48) u102 102),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u108 Z2277 108),(R (R Z5852 u48 48) u127 127),(R u108 Z2277 108),(R u108 Z2277 108)⟩,⟨Z3425,Z7102,Z3425,Z3425⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4938 u14 14) u93 93),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u84 Z1438 84),Z5496,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u116 Z2602 116),(R Z6194 u28 28),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3763,(R Z7444 u28 28),Z3763,Z3763⟩⟩,⟨⟨(R (R (R (R Z782 u8 8) u14 14) u15 15) u48 48),(R (R Z5034 u14 14) u45 45),(R (R (R (R Z782 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z782 u8 8) u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1704 65),(R (R Z5586 u93 93) u127 127),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u23 Z2840 23),Z6508,(R u23 Z2840 23),(R u23 Z2840 23)⟩,⟨(R (R Z4068 u14 14) u93 93),(R Z7735 u28 28),(R (R Z4068 u14 14) u93 93),(R (R Z4068 u14 14) u93 93)⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),(R (R Z5264 u38 38) u102 102),(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R Z1920 u102 102),(R (R Z5721 u38 38) u102 102),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨(R u57 Z3034 57),(R Z6808 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩,(R (R Z4534 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4674,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1088,Z5305,Z1088,Z1088⟩,⟨Z2061,(R (R (R Z5742 u38 38) u102 102) u127 127),Z2061,Z2061⟩,⟨(R u126 Z3199 126),(R Z6845 u28 28),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u71 Z322 71),Z4835,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1331,(R Z5422 u93 93),Z1331,Z1331⟩,⟨Z2347,Z5956,Z2347,Z2347⟩,⟨Z3570,Z7155,Z3570,Z3570⟩⟩,⟨⟨Z548,(R Z4961 u14 14),Z548,Z548⟩,⟨(R u23 Z1562 23),(R Z5518 u93 93),(R u23 Z1562 23),(R u23 Z1562 23)⟩,⟨(R u116 Z2698 116),Z6306,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3830,Z7531,Z3830,Z3830⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z5197 u38 38) u102 102),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R (R Z1790 u3 3) u39 39),(R Z5635 u48 48),(R (R Z1790 u3 3) u39 39),(R (R Z1790 u3 3) u39 39)⟩,⟨(R u116 Z2910 116),Z6570,(R u116 Z2910 116),(R u116 Z2910 116)⟩,Z4266⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z4736 u14 14),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1128,Z5325,Z1128,Z1128⟩,⟨(R u121 Z2125 121),(R Z5806 u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u126 Z3304 126),Z6950,(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩,⟨⟨(R u1 Z389 1),Z4870,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1374,Z5440,Z1374,Z1374⟩,⟨(R u108 Z2497 108),Z6002,(R u108 Z2497 108),(R u108 Z2497 108)⟩,⟨Z3620,(R Z7250 u28 28),Z3620,Z3620⟩⟩,⟨⟨(R u108 Z587 108),(R Z4982 u14 14),(R u108 Z587 108),(R u108 Z587 108)⟩,⟨Z1634,(R (R Z5551 u45 45) u93 93),Z1634,Z1634⟩,⟨Z2746,(R Z6410 u28 28),Z2746,Z2746⟩,⟨Z3880,(R Z7594 u28 28),Z3880,Z3880⟩⟩,⟨⟨(R u84 Z901 84),(R (R (R Z5224 u38 38) u93 93) u102 102),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1825,(R Z5651 u127 127),Z1825,Z1825⟩,⟨(R u121 Z2950 121),Z6680,(R u121 Z2950 121),(R u121 Z2950 121)⟩,Z4358⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4775,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R Z1208 u8 8) u20 20),Z5346,(R (R Z1208 u8 8) u20 20),(R (R Z1208 u8 8) u20 20)⟩,⟨(R u108 Z2220 108),(R (R Z5836 u45 45) u127 127),(R u108 Z2220 108),(R u108 Z2220 108)⟩,⟨Z3352,Z7069,Z3352,Z3352⟩⟩,⟨⟨(R u42 Z455 42),(R Z4902 u127 127),(R u42 Z455 42),(R u42 Z455 42)⟩,⟨(R u84 Z1425 84),Z5475,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R u121 Z2551 121),Z6118,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3692,(R Z7401 u28 28),Z3692,Z3692⟩⟩,⟨⟨Z689,(R (R (R Z5007 u14 14) u38 38) u102 102),Z689,Z689⟩,⟨(R u1 Z1663 1),(R Z5574 u93 93),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2813 126),Z6460,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨Z4028,(R Z7690 u28 28),Z4028,Z4028⟩⟩,⟨⟨(R u84 Z998 84),Z5244,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u116 Z1860 116),Z5694,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6756,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩,(R Z4486 u48 48)⟩⟩,⟨⟨⟨Z247,Z4811,Z247,Z247⟩,⟨(R u57 Z1250 57),(R (R Z5370 u38 38) u102 102),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R u108 Z2287 108),Z5857,(R u108 Z2287 108),(R u108 Z2287 108)⟩,⟨Z3441,(R Z7118 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z496,(R Z4943 u14 14),Z496,Z496⟩,⟨(R (R Z1469 u30 30) u61 61),Z5501,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2634 u52 52),Z6214,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3780,(R Z7450 u28 28),Z3780,Z3780⟩⟩,⟨⟨Z798,(R (R Z5039 u14 14) u48 48),Z798,Z798⟩,⟨(R u42 Z1720 42),(R (R (R Z5600 u38 38) u45 45) u102 102),(R u42 Z1720 42),(R u42 Z1720 42)⟩,⟨Z2863,Z6522,Z2863,Z2863⟩,⟨(R Z4086 u14 14),(R Z7741 u28 28),(R Z4086 u14 14),(R Z4086 u14 14)⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),Z5279,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨(R u71 Z2007 71),(R (R (R Z5726 u38 38) u45 45) u102 102),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),Z6812,(R u121 Z3058 121),(R u121 Z3058 121)⟩,(R (R Z4546 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z4618 u127 127),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1032,(R Z5289 u45 45),Z1032,Z1032⟩,⟨(R u71 Z2018 71),(R (R (R (R Z5731 u38 38) u45 45) u102 102) u127 127),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z6830,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z284,(R (R Z4818 u45 45) u93 93),Z284,Z284⟩,⟨(R u121 Z1276 121),(R Z5394 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u108 (R Z2292 u106 106) 108),(R Z5862 u127 127),(R u108 (R Z2292 u106 106) 108),(R u108 (R Z2292 u106 106) 108)⟩,⟨Z3470,(R Z7129 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R (R Z519 u3 3) u15 15),(R Z4949 u14 14),(R (R Z519 u3 3) u15 15),(R (R Z519 u3 3) u15 15)⟩,⟨(R u126 Z1539 126),Z5506,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u116 Z2645 116),Z6248,(R u116 Z2645 116),(R u116 Z2645 116)⟩,⟨Z3787,Z7465,Z3787,Z3787⟩⟩,⟨⟨Z804,(R Z5048 u14 14),Z804,Z804⟩,⟨(R (R Z1759 u102 102) u106 106),(R (R Z5605 u38 38) u102 102),(R (R Z1759 u102 102) u106 106),(R (R Z1759 u102 102) u106 106)⟩,⟨(R (R Z2877 u87 87) u127 127),(R Z6536 u28 28),(R (R Z2877 u87 87) u127 127),(R (R Z2877 u87 87) u127 127)⟩,⟨(R Z4114 u14 14),(R Z7751 u28 28),(R Z4114 u14 14),(R Z4114 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4690 u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1107,Z5310,Z1107,Z1107⟩,⟨(R Z2077 u102 102),(R (R Z5747 u38 38) u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R u126 Z3206 126),Z6855,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u71 Z362 71),Z4845,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1340,(R Z5428 u93 93),Z1340,Z1340⟩,⟨Z2428,Z5976,Z2428,Z2428⟩,⟨Z3589,Z7202,Z3589,Z3589⟩⟩,⟨⟨Z573,(R (R Z4967 u14 14) u93 93),Z573,Z573⟩,⟨(R (R (R Z1600 u79 79) u87 87) u93 93),(R Z5527 u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93),(R (R (R Z1600 u79 79) u87 87) u93 93)⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6352,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3854,Z7549,Z3854,Z3854⟩⟩,⟨⟨Z864,(R Z5208 u93 93),Z864,Z864⟩,⟨Z1802,Z5640,Z1802,Z1802⟩,⟨(R u116 Z2921 116),Z6584,(R u116 Z2921 116),(R u116 Z2921 116)⟩,Z4294⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4742 u14 14),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u23 (R u7 Z1141 7) 23),(R (R Z5332 u45 45) u93 93),(R u23 (R u7 Z1141 7) 23),(R u23 (R u7 Z1141 7) 23)⟩,⟨(R u46 (R u42 Z2143 42) 46),(R (R Z5820 u45 45) u48 48),(R u46 (R u42 Z2143 42) 46),(R u46 (R u42 Z2143 42) 46)⟩,⟨Z3319,(R Z6982 u28 28),Z3319,Z3319⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4876 u45 45) u48 48),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1386,Z5450,Z1386,Z1386⟩,⟨(R u57 Z2509 57),Z6032,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3649,Z7265,Z3649,Z3649⟩⟩,⟨⟨Z599,(R (R (R Z4991 u14 14) u38 38) u102 102),Z599,Z599⟩,⟨Z1642,(R (R Z5560 u45 45) u93 93),Z1642,Z1642⟩,⟨Z2758,Z6422,Z2758,Z2758⟩,⟨Z3886,Z7605,Z3886,Z3886⟩⟩,⟨⟨(R u84 Z906 84),(R Z5230 u93 93),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u116 Z1847 116),(R (R Z5657 u38 38) u102 102),(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u121 Z2955 121),Z6735,(R u121 Z2955 121),(R u121 Z2955 121)⟩,(R Z4386 u93 93)⟩⟩,⟨⟨⟨(R (R Z165 u3 3) u20 20),(R Z4783 u127 127),(R (R Z165 u3 3) u20 20),(R (R Z165 u3 3) u20 20)⟩,⟨Z1223,(R Z5351 u127 127),Z1223,Z1223⟩,⟨(R u108 Z2225 108),(R Z5843 u48 48),(R u108 Z2225 108),(R u108 Z2225 108)⟩,⟨Z3372,Z7083,Z3372,Z3372⟩⟩,⟨⟨Z477,(R (R (R Z4926 u14 14) u38 38) u102 102),Z477,Z477⟩,⟨(R u84 Z1431 84),(R Z5484 u45 45),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6172,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3715,Z7415,Z3715,Z3715⟩⟩,⟨⟨(R Z701 u110 110),(R (R Z5022 u14 14) u48 48),(R Z701 u110 110),(R Z701 u110 110)⟩,⟨(R u65 Z1692 65),(R Z5579 u93 93),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2827,Z6492,Z2827,Z2827⟩,⟨Z4042,Z7704,Z4042,Z4042⟩⟩,⟨⟨(R u116 (R u84 Z1003 84) 116),Z5253,(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),Z5702,(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45),(R (R (R (R Z1893 u5 5) u38 38) u39 39) u45 45)⟩,⟨(R u57 Z3021 57),(R Z6783 u28 28),(R u57 Z3021 57),(R u57 Z3021 57)⟩,Z4506⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4644 u45 45),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1073 u87 87) u93 93),(R (R Z5297 u48 48) u127 127),(R (R Z1073 u87 87) u93 93),(R (R Z1073 u87 87) u93 93)⟩,⟨(R u71 Z2023 71),(R (R (R Z5735 u38 38) u48 48) u102 102),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u116 (R u108 Z3105 108) 116),Z6834,(R u116 (R u108 Z3105 108) 116),(R u116 (R u108 Z3105 108) 116)⟩⟩,⟨⟨Z294,(R Z4824 u93 93),Z294,Z294⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R Z5411 u127 127),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2334,Z5866,Z2334,Z2334⟩,⟨Z3528,(R Z7134 u28 28),Z3528,Z3528⟩⟩,⟨⟨(R Z540 u79 79),(R Z4953 u14 14),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 Z1545 126),(R (R (R Z5510 u38 38) u93 93) u102 102),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨Z2651,Z6260,Z2651,Z2651⟩,⟨Z3805,Z7494,Z3805,Z3805⟩⟩,⟨⟨(R Z809 u79 79),(R (R Z5053 u14 14) u127 127),(R Z809 u79 79),(R Z809 u79 79)⟩,⟨(R (R Z1763 u102 102) u106 106),(R Z5624 u127 127),(R (R Z1763 u102 102) u106 106),(R (R Z1763 u102 102) u106 106)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6548 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩,⟨Z4208,Z7770,Z4208,Z4208⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4716,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1115,Z5314,Z1115,Z1115⟩,⟨Z2081,(R (R (R Z5751 u38 38) u102 102) u127 127),Z2081,Z2081⟩,⟨(R (R Z3232 u61 61) u64 64),Z6866,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z366 71),(R (R (R Z4852 u38 38) u48 48) u102 102),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1362 u28 28),(R (R Z5432 u38 38) u102 102),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2451 u79 79) u127 127),Z5986,(R (R Z2451 u79 79) u127 127),(R (R Z2451 u79 79) u127 127)⟩,⟨Z3596,Z7220,Z3596,Z3596⟩⟩,⟨⟨Z577,(R (R (R Z4972 u14 14) u48 48) u93 93),Z577,Z577⟩,⟨(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z5535 u38 38) u48 48) u93 93) u102 102),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1605 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z6362 u28 28),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3861,Z7579,Z3861,Z3861⟩⟩,⟨⟨Z884,Z5217,Z884,Z884⟩,⟨Z1814,Z5644,Z1814,Z1814⟩,⟨(R u57 Z2939 57),Z6610,(R u57 Z2939 57),(R u57 Z2939 57)⟩,Z4322⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4747 u14 14),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 (R u7 Z1148 7) 23),(R Z5337 u93 93),(R u23 (R u7 Z1148 7) 23),(R u23 (R u7 Z1148 7) 23)⟩,⟨Z2207,(R (R Z5827 u45 45) u127 127),Z2207,Z2207⟩,⟨Z3327,Z7001,Z3327,Z3327⟩⟩,⟨⟨(R u65 Z424 65),Z4892,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1391,(R (R (R Z5457 u38 38) u48 48) u102 102),Z1391,Z1391⟩,⟨(R u121 Z2538 121),Z6052,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3661,Z7273,Z3661,Z3661⟩⟩,⟨⟨(R (R Z646 u79 79) u93 93),(R Z4996 u14 14),(R (R Z646 u79 79) u93 93),(R (R Z646 u79 79) u93 93)⟩,⟨Z1653,(R (R Z5566 u48 48) u93 93),Z1653,Z1653⟩,⟨Z2769,Z6432,Z2769,Z2769⟩,⟨Z3986,Z7624,Z3986,Z3986⟩⟩,⟨⟨Z915,(R (R Z5234 u93 93) u127 127),Z915,Z915⟩,⟨(R u116 (R u108 Z1852 108) 116),(R (R Z5661 u38 38) u102 102),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u121 Z2959 121),Z6741,(R u121 Z2959 121),(R u121 Z2959 121)⟩,(R (R Z4418 u93 93) u127 127)⟩⟩,⟨⟨⟨(R u84 Z184 84),Z4797,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1228,(R Z5362 u127 127),Z1228,Z1228⟩,⟨(R u108 Z2274 108),(R (R Z5849 u48 48) u127 127),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3380,(R Z7097 u28 28),Z3380,Z3380⟩⟩,⟨⟨Z487,(R Z4935 u14 14),Z487,Z487⟩,⟨(R u84 Z1435 84),(R Z5492 u48 48),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u116 Z2589 116),Z6188,(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3753,Z7420,Z3753,Z3753⟩⟩,⟨⟨Z758,(R Z5027 u14 14),Z758,Z758⟩,⟨(R u65 Z1700 65),(R (R Z5583 u93 93) u127 127),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u23 Z2834 23),Z6500,(R u23 Z2834 23),(R u23 Z2834 23)⟩,⟨(R Z4058 u14 14),Z7713,(R Z4058 u14 14),(R Z4058 u14 14)⟩⟩,⟨⟨(R u84 Z1007 84),(R (R (R Z5261 u38 38) u48 48) u102 102),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1911,(R (R (R Z5718 u38 38) u48 48) u102 102),Z1911,Z1911⟩,⟨(R u57 Z3031 57),Z6795,(R u57 Z3031 57),(R u57 Z3031 57)⟩,(R (R (R Z4526 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z4654 u48 48),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1077,Z5301,Z1077,Z1077⟩,⟨(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R Z5739 u38 38) u102 102),(R (R (R Z2053 u8 8) u38 38) u39 39),(R (R (R Z2053 u8 8) u38 38) u39 39)⟩,⟨(R u126 (R u121 Z3156 121) 126),(R Z6841 u28 28),(R u126 (R u121 Z3156 121) 126),(R u126 (R u121 Z3156 121) 126)⟩⟩,⟨⟨(R Z298 u102 102),(R Z4831 u48 48),(R Z298 u102 102),(R Z298 u102 102)⟩,⟨Z1317,(R Z5418 u93 93),Z1317,Z1317⟩,⟨(R Z2344 u110 110),(R Z5870 u127 127),(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3564,Z7147,Z3564,Z3564⟩⟩,⟨⟨(R Z545 u79 79),(R (R Z4958 u14 14) u45 45),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u23 Z1555 23),(R Z5515 u93 93),(R u23 Z1555 23),(R u23 Z1555 23)⟩,⟨(R u116 Z2694 116),Z6292,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3827,(R Z7522 u28 28),Z3827,Z3827⟩⟩,⟨⟨(R u1 Z819 1),(R Z5194 u93 93),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1773,(R Z5630 u45 45),Z1773,Z1773⟩,⟨Z2907,(R Z6560 u28 28),Z2907,Z2907⟩,⟨Z4240,Z7800,Z4240,Z4240⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4732 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1125,Z5321,Z1125,Z1125⟩,⟨(R u57 (R u42 Z2091 42) 57),(R (R Z5801 u48 48) u127 127),(R u57 (R u42 Z2091 42) 57),(R u57 (R u42 Z2091 42) 57)⟩,⟨(R u126 Z3301 126),(R Z6891 u28 28),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨(R u71 Z370 71),(R (R Z4856 u38 38) u102 102),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1368,Z5437,Z1368,Z1368⟩,⟨(R u108 Z2486 108),Z5996,(R u108 Z2486 108),(R u108 Z2486 108)⟩,⟨Z3616,Z7241,Z3616,Z3616⟩⟩,⟨⟨(R u108 Z582 108),(R (R (R Z4978 u14 14) u93 93) u127 127),(R u108 Z582 108),(R u108 Z582 108)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z5539 u38 38) u93 93) u102 102),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6404,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3866,(R Z7590 u28 28),Z3866,Z3866⟩⟩,⟨⟨(R u84 Z894 84),(R Z5221 u127 127),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1818,Z5648,Z1818,Z1818⟩,⟨(R u57 Z2947 57),Z6636,(R u57 Z2947 57),(R u57 Z2947 57)⟩,(R Z4340 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4769,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u23 Z1186 23),(R (R Z5341 u38 38) u102 102),(R u23 Z1186 23),(R u23 Z1186 23)⟩,⟨(R u108 Z2216 108),(R Z5832 u45 45),(R u108 Z2216 108),(R u108 Z2216 108)⟩,⟨Z3339,Z7045,Z3339,Z3339⟩⟩,⟨⟨(R u65 Z431 65),(R Z4897 u127 127),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1422 84),(R (R Z5461 u38 38) u102 102),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u121 Z2547 121),Z6104,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3689,(R Z7354 u28 28),Z3689,Z3689⟩⟩,⟨⟨Z680,(R (R (R (R Z5004 u14 14) u38 38) u45 45) u102 102),Z680,Z680⟩,⟨Z1657,(R (R (R Z5571 u48 48) u93 93) u127 127),Z1657,Z1657⟩,⟨(R u126 Z2803 126),Z6448,(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨(R (R Z4006 u38 38) u102 102),Z7659,(R (R Z4006 u38 38) u102 102),(R (R Z4006 u38 38) u102 102)⟩⟩,⟨⟨(R u84 Z952 84),Z5241,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1857,(R Z5685 u45 45),Z1857,Z1857⟩,⟨(R u121 Z2963 121),Z6751,(R u121 Z2963 121),(R u121 Z2963 121)⟩,(R (R Z4472 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4804,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u57 Z1242 57),(R (R Z5367 u38 38) u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u108 Z2278 108),Z5853,(R u108 Z2278 108),(R u108 Z2278 108)⟩,⟨Z3427,Z7104,Z3427,Z3427⟩⟩,⟨⟨(R Z491 u106 106),(R Z4939 u14 14),(R Z491 u106 106),(R Z491 u106 106)⟩,⟨Z1443,Z5497,Z1443,Z1443⟩,⟨Z2611,(R Z6196 u28 28),Z2611,Z2611⟩,⟨Z3775,(R Z7445 u28 28),Z3775,Z3775⟩⟩,⟨⟨(R (R (R Z783 u8 8) u15 15) u48 48),(R (R (R Z5035 u14 14) u45 45) u127 127),(R (R (R Z783 u8 8) u15 15) u48 48),(R (R (R Z783 u8 8) u15 15) u48 48)⟩,⟨Z1706,(R (R Z5587 u38 38) u102 102),Z1706,Z1706⟩,⟨(R u23 Z2843 23),Z6512,(R u23 Z2843 23),(R u23 Z2843 23)⟩,⟨(R Z4074 u14 14),(R Z7736 u28 28),(R Z4074 u14 14),(R Z4074 u14 14)⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),(R (R Z5265 u38 38) u102 102),(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R Z1921 u102 102),(R (R Z5722 u38 38) u102 102),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨(R u121 Z3046 121),Z6809,(R u121 Z3046 121),(R u121 Z3046 121)⟩,(R (R Z4538 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4682,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5306 u127 127),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2064,(R (R Z5743 u38 38) u102 102),Z2064,Z2064⟩,⟨(R u126 Z3200 126),(R Z6847 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4837 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1336,(R (R Z5423 u45 45) u93 93),Z1336,Z1336⟩,⟨Z2401,Z5958,Z2401,Z2401⟩,⟨Z3572,Z7189,Z3572,Z3572⟩⟩,⟨⟨Z551,(R Z4962 u14 14),Z551,Z551⟩,⟨(R u23 Z1564 23),(R Z5519 u93 93),(R u23 Z1564 23),(R u23 Z1564 23)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6310 u28 28),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3833,Z7538,Z3833,Z3833⟩⟩,⟨⟨(R u65 Z849 65),(R Z5200 u45 45),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R Z1791 u3 3) u39 39),(R Z5636 u48 48),(R (R Z1791 u3 3) u39 39),(R (R Z1791 u3 3) u39 39)⟩,⟨(R u116 Z2911 116),Z6574,(R u116 Z2911 116),(R u116 Z2911 116)⟩,(R (R Z4270 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4737 u14 14) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u23 (R u7 Z1132 7) 23),(R Z5326 u127 127),(R u23 (R u7 Z1132 7) 23),(R u23 (R u7 Z1132 7) 23)⟩,⟨(R u121 Z2126 121),(R Z5810 u127 127),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u126 Z3305 126),(R Z6961 u28 28),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4871,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1375,Z5441,Z1375,Z1375⟩,⟨(R u108 Z2498 108),Z6004,(R u108 Z2498 108),(R u108 Z2498 108)⟩,⟨Z3642,(R Z7251 u28 28),Z3642,Z3642⟩⟩,⟨⟨(R u108 Z588 108),(R (R Z4983 u14 14) u45 45),(R u108 Z588 108),(R u108 Z588 108)⟩,⟨Z1635,(R (R Z5552 u48 48) u93 93),Z1635,Z1635⟩,⟨Z2748,(R Z6412 u28 28),Z2748,Z2748⟩,⟨Z3881,(R Z7596 u28 28),Z3881,Z3881⟩⟩,⟨⟨(R u84 Z902 84),(R Z5226 u93 93),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1831,(R Z5652 u127 127),Z1831,Z1831⟩,⟨(R u121 Z2951 121),Z6688,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4362⟩⟩,⟨⟨⟨Z141,Z4778,Z141,Z141⟩,⟨(R u84 Z1219 84),Z5347,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u108 Z2221 108),(R Z5839 u48 48),(R u108 Z2221 108),(R u108 Z2221 108)⟩,⟨Z3353,(R Z7072 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u42 Z456 42),(R Z4903 u127 127),(R u42 Z456 42),(R u42 Z456 42)⟩,⟨Z1426,Z5476,Z1426,Z1426⟩,⟨Z2556,Z6126,Z2556,Z2556⟩,⟨Z3696,Z7403,Z3696,Z3696⟩⟩,⟨⟨Z690,(R (R (R Z5008 u14 14) u38 38) u102 102),Z690,Z690⟩,⟨(R u1 Z1666 1),(R Z5575 u93 93),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u126 Z2816 126),Z6468,(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨Z4030,(R Z7692 u28 28),Z4030,Z4030⟩⟩,⟨⟨(R u84 Z999 84),Z5245,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z5696,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6757,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩,Z4490⟩⟩,⟨⟨⟨(R (R (R Z268 u5 5) u8 8) u14 14),(R Z4812 u127 127),(R (R (R Z268 u5 5) u8 8) u14 14),(R (R (R Z268 u5 5) u8 8) u14 14)⟩,⟨(R u57 Z1251 57),(R (R Z5371 u38 38) u102 102),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R u108 Z2288 108),Z5858,(R u108 Z2288 108),(R u108 Z2288 108)⟩,⟨Z3443,Z7120,Z3443,Z3443⟩⟩,⟨⟨Z503,(R (R Z4944 u14 14) u45 45),Z503,Z503⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5502 u127 127),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R Z2635 u52 52),Z6216,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3782,(R Z7452 u28 28),Z3782,Z3782⟩⟩,⟨⟨Z799,(R (R (R Z5041 u14 14) u48 48) u127 127),Z799,Z799⟩,⟨(R u42 Z1726 42),(R (R (R Z5601 u38 38) u48 48) u102 102),(R u42 Z1726 42),(R u42 Z1726 42)⟩,⟨(R (R Z2873 u87 87) u127 127),Z6524,(R (R Z2873 u87 87) u127 127),(R (R Z2873 u87 87) u127 127)⟩,⟨(R (R Z4094 u14 14) u48 48),(R Z7743 u28 28),(R (R Z4094 u14 14) u48 48),(R (R Z4094 u14 14) u48 48)⟩⟩,⟨⟨(R u84 Z1017 84),(R Z5284 u127 127),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u71 Z2010 71),(R (R (R Z5727 u38 38) u45 45) u102 102),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z6813,(R u121 Z3059 121),(R u121 Z3059 121)⟩,(R (R Z4548 u38 38) u102 102)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R Z4624 u45 45) u48 48),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u23 Z1038 23),(R (R Z5291 u45 45) u127 127),(R u23 Z1038 23),(R u23 Z1038 23)⟩,⟨(R u71 Z2019 71),(R (R (R Z5732 u38 38) u48 48) u102 102),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),Z6831,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z285,(R Z4820 u93 93),Z285,Z285⟩,⟨(R u121 Z1277 121),Z5405,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u108 Z2293 108),Z5863,(R u108 Z2293 108),(R u108 Z2293 108)⟩,⟨Z3471,(R Z7130 u28 28),Z3471,Z3471⟩⟩,⟨⟨Z522,(R Z4950 u14 14),Z522,Z522⟩,⟨(R u126 Z1541 126),(R Z5507 u127 127),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u116 Z2646 116),Z6250,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3789,Z7467,Z3789,Z3789⟩⟩,⟨⟨(R Z805 u79 79),(R (R Z5050 u14 14) u127 127),(R Z805 u79 79),(R Z805 u79 79)⟩,⟨(R (R Z1760 u102 102) u106 106),(R (R Z5606 u38 38) u102 102),(R (R Z1760 u102 102) u106 106),(R (R Z1760 u102 102) u106 106)⟩,⟨Z2878,(R Z6538 u28 28),Z2878,Z2878⟩,⟨(R Z4116 u14 14),(R Z7753 u28 28),(R Z4116 u14 14),(R Z4116 u14 14)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4696,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1108,(R Z5311 u127 127),Z1108,Z1108⟩,⟨(R Z2078 u102 102),(R (R Z5748 u38 38) u102 102),(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R u126 Z3208 126),Z6856,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u71 Z363 71),(R Z4848 u127 127),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,(R Z5429 u93 93),Z1341,Z1341⟩,⟨Z2429,Z5978,Z2429,Z2429⟩,⟨Z3591,(R Z7205 u28 28),Z3591,Z3591⟩⟩,⟨⟨Z574,(R (R (R (R Z4968 u14 14) u38 38) u93 93) u102 102),Z574,Z574⟩,⟨(R (R (R Z1602 u79 79) u93 93) u127 127),(R Z5530 u93 93),(R (R (R Z1602 u79 79) u93 93) u127 127),(R (R (R Z1602 u79 79) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6356,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3858,Z7558,Z3858,Z3858⟩⟩,⟨⟨Z873,Z5209,Z873,Z873⟩,⟨Z1805,Z5641,Z1805,Z1805⟩,⟨(R u116 Z2923 116),Z6592,(R u116 Z2923 116),(R u116 Z2923 116)⟩,Z4306⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4743 u14 14) u45 45),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u23 (R u7 Z1143 7) 23),(R (R Z5333 u48 48) u93 93),(R u23 (R u7 Z1143 7) 23),(R u23 (R u7 Z1143 7) 23)⟩,⟨(R u46 (R u42 Z2154 42) 46),(R (R (R Z5822 u45 45) u48 48) u127 127),(R u46 (R u42 Z2154 42) 46),(R u46 (R u42 Z2154 42) 46)⟩,⟨Z3321,Z6983,Z3321,Z3321⟩⟩,⟨⟨(R u65 Z418 65),Z4889,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1388,(R Z5453 u127 127),Z1388,Z1388⟩,⟨(R u57 Z2512 57),Z6046,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3651,Z7267,Z3651,Z3651⟩⟩,⟨⟨(R (R (R Z620 u5 5) u14 14) u15 15),(R Z4993 u14 14),(R (R (R Z620 u5 5) u14 14) u15 15),(R (R (R Z620 u5 5) u14 14) u15 15)⟩,⟨Z1646,(R (R Z5562 u45 45) u93 93),Z1646,Z1646⟩,⟨Z2761,Z6424,Z2761,Z2761⟩,⟨(R Z3974 u14 14),Z7607,(R Z3974 u14 14),(R Z3974 u14 14)⟩⟩,⟨⟨Z907,(R Z5231 u93 93),Z907,Z907⟩,⟨Z1848,(R (R Z5658 u38 38) u102 102),Z1848,Z1848⟩,⟨(R u121 Z2956 121),Z6737,(R u121 Z2956 121),(R u121 Z2956 121)⟩,(R (R Z4392 u45 45) u93 93)⟩⟩,⟨⟨⟨(R (R (R Z166 u3 3) u8 8) u20 20),(R (R Z4788 u38 38) u102 102),(R (R (R Z166 u3 3) u8 8) u20 20),(R (R (R Z166 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1225 84),(R (R Z5352 u38 38) u102 102),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨Z2230,(R Z5844 u48 48),Z2230,Z2230⟩,⟨Z3373,Z7084,Z3373,Z3373⟩⟩,⟨⟨Z478,(R Z4928 u14 14),Z478,Z478⟩,⟨Z1432,(R Z5485 u45 45),Z1432,Z1432⟩,⟨(R (R Z2585 u54 54) u58 58),Z6176,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3716,Z7416,Z3716,Z3716⟩⟩,⟨⟨(R Z702 u110 110),(R Z5023 u14 14),(R Z702 u110 110),(R Z702 u110 110)⟩,⟨(R u65 Z1694 65),(R (R Z5580 u93 93) u127 127),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u23 Z2829 23),(R Z6494 u28 28),(R u23 Z2829 23),(R u23 Z2829 23)⟩,⟨(R Z4046 u127 127),Z7705,(R Z4046 u127 127),(R Z4046 u127 127)⟩⟩,⟨⟨(R u84 Z1004 84),(R Z5257 u127 127),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R (R Z1894 u5 5) u38 38) u39 39),(R Z5704 u127 127),(R (R (R Z1894 u5 5) u38 38) u39 39),(R (R (R Z1894 u5 5) u38 38) u39 39)⟩,⟨(R u57 Z3022 57),Z6785,(R u57 Z3022 57),(R u57 Z3022 57)⟩,(R Z4510 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4646 u45 45) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1074 u93 93),Z5298,(R Z1074 u93 93),(R Z1074 u93 93)⟩,⟨Z2024,(R (R (R Z5736 u38 38) u48 48) u102 102),Z2024,Z2024⟩,⟨(R u116 (R u108 Z3114 108) 116),Z6836,(R u116 (R u108 Z3114 108) 116),(R u116 (R u108 Z3114 108) 116)⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4825 u93 93) u127 127),(R Z295 u102 102),(R Z295 u102 102)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5413,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2336,(R Z5867 u127 127),Z2336,Z2336⟩,⟨Z3530,(R Z7136 u28 28),Z3530,Z3530⟩⟩,⟨⟨(R Z541 u79 79),(R Z4954 u14 14),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1546 126),(R Z5512 u93 93),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨Z2658,Z6268,Z2658,Z2658⟩,⟨Z3806,(R Z7502 u28 28),Z3806,Z3806⟩⟩,⟨⟨Z811,(R Z5054 u14 14),Z811,Z811⟩,⟨(R (R Z1764 u102 102) u106 106),(R Z5626 u45 45),(R (R Z1764 u102 102) u106 106),(R (R Z1764 u102 102) u106 106)⟩,⟨(R (R Z2902 u54 54) u64 64),(R Z6550 u28 28),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩,⟨Z4218,Z7771,Z4218,Z4218⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4720 u127 127),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1118,Z5315,Z1118,Z1118⟩,⟨(R Z2082 u102 102),(R (R (R Z5752 u38 38) u102 102) u127 127),(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R Z3233 u61 61) u64 64),Z6875,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4853 u38 38) u102 102),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1363 u28 28),Z5434,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2452 u79 79) u127 127),Z5988,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3613,Z7222,Z3613,Z3613⟩⟩,⟨⟨Z578,(R (R Z4973 u14 14) u93 93),Z578,Z578⟩,⟨Z1606,(R (R (R Z5536 u38 38) u93 93) u102 102),Z1606,Z1606⟩,⟨(R u116 Z2713 116),Z6366,(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3862,Z7581,Z3862,Z3862⟩⟩,⟨⟨(R Z885 u20 20),Z5218,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1815,Z5645,Z1815,Z1815⟩,⟨(R u57 Z2941 57),Z6618,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R (R Z4326 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4748 u14 14),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 (R u7 Z1149 7) 23),(R Z5338 u93 93),(R u23 (R u7 Z1149 7) 23),(R u23 (R u7 Z1149 7) 23)⟩,⟨(R Z2210 u44 44),(R Z5828 u45 45),(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨Z3333,Z7038,Z3333,Z3333⟩⟩,⟨⟨(R u65 Z427 65),(R Z4893 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1392,(R (R Z5458 u38 38) u102 102),Z1392,Z1392⟩,⟨(R u121 Z2541 121),Z6056,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3663,(R Z7322 u28 28),Z3663,Z3663⟩⟩,⟨⟨(R (R Z649 u79 79) u93 93),(R Z4997 u14 14),(R (R Z649 u79 79) u93 93),(R (R Z649 u79 79) u93 93)⟩,⟨Z1654,(R (R Z5567 u48 48) u93 93),Z1654,Z1654⟩,⟨Z2770,Z6438,Z2770,Z2770⟩,⟨Z3990,(R Z7633 u28 28),Z3990,Z3990⟩⟩,⟨⟨Z917,Z5235,Z917,Z917⟩,⟨(R u108 Z1853 108),(R (R (R Z5662 u38 38) u102 102) u127 127),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u121 Z2960 121),Z6743,(R u121 Z2960 121),(R u121 Z2960 121)⟩,(R (R Z4426 u38 38) u102 102)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4798 u127 127),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R Z1232 u87 87),(R (R Z5364 u38 38) u102 102),(R Z1232 u87 87),(R Z1232 u87 87)⟩,⟨(R u108 Z2275 108),(R Z5850 u48 48),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3422,Z7099,Z3422,Z3422⟩⟩,⟨⟨(R Z488 u106 106),(R (R Z4936 u14 14) u127 127),(R Z488 u106 106),(R Z488 u106 106)⟩,⟨Z1436,(R (R Z5493 u48 48) u127 127),Z1436,Z1436⟩,⟨Z2596,Z6190,Z2596,Z2596⟩,⟨Z3756,Z7422,Z3756,Z3756⟩⟩,⟨⟨(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z5029 u14 14) u45 45) u48 48),(R (R (R Z779 u8 8) u14 14) u15 15),(R (R (R Z779 u8 8) u14 14) u15 15)⟩,⟨(R u65 Z1701 65),(R Z5584 u93 93),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2836,Z6502,Z2836,Z2836⟩,⟨(R Z4060 u14 14),(R Z7733 u28 28),(R Z4060 u14 14),(R Z4060 u14 14)⟩⟩,⟨⟨(R u84 Z1008 84),(R (R Z5262 u38 38) u102 102),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1914,(R (R Z5719 u38 38) u102 102),Z1914,Z1914⟩,⟨(R u57 Z3032 57),(R Z6796 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩,(R (R (R Z4528 u38 38) u48 48) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4666 u48 48),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1079,(R Z5302 u127 127),Z1079,Z1079⟩,⟨(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48),(R (R Z5740 u38 38) u102 102),(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48),(R (R (R (R Z2054 u8 8) u38 38) u39 39) u48 48)⟩,⟨(R u126 Z3195 126),(R Z6842 u28 28),(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4832,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1322,(R Z5419 u93 93),Z1322,Z1322⟩,⟨(R Z2345 u110 110),(R Z5871 u127 127),(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3566,Z7149,Z3566,Z3566⟩⟩,⟨⟨Z546,(R (R Z4959 u14 14) u48 48),Z546,Z546⟩,⟨Z1557,(R Z5516 u93 93),Z1557,Z1557⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6298,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3828,(R Z7523 u28 28),Z3828,Z3828⟩⟩,⟨⟨(R u65 Z843 65),Z5195,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R Z1787 u3 3) u39 39),(R (R Z5631 u45 45) u127 127),(R (R Z1787 u3 3) u39 39),(R (R Z1787 u3 3) u39 39)⟩,⟨Z2908,(R Z6566 u28 28),Z2908,Z2908⟩,⟨Z4248,Z7809,Z4248,Z4248⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4734 u14 14),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1126,Z5323,Z1126,Z1126⟩,⟨(R u121 Z2121 121),Z5802,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u126 Z3302 126),(R Z6936 u28 28),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z386,(R (R Z4857 u38 38) u102 102),Z386,Z386⟩,⟨Z1372,Z5438,Z1372,Z1372⟩,⟨(R u108 Z2487 108),Z5998,(R u108 Z2487 108),(R u108 Z2487 108)⟩,⟨Z3617,(R Z7248 u28 28),Z3617,Z3617⟩⟩,⟨⟨Z583,(R Z4979 u14 14),Z583,Z583⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z5540 u38 38) u93 93) u102 102),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6406,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3868,(R Z7591 u28 28),Z3868,Z3868⟩⟩,⟨⟨Z895,(R Z5222 u93 93),Z895,Z895⟩,⟨Z1819,(R Z5649 u127 127),Z1819,Z1819⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z6642,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4346⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4770 u93 93),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u23 Z1191 23),(R Z5344 u45 45),(R u23 Z1191 23),(R u23 Z1191 23)⟩,⟨(R u108 Z2217 108),(R (R Z5834 u45 45) u127 127),(R u108 Z2217 108),(R u108 Z2217 108)⟩,⟨Z3341,Z7046,Z3341,Z3341⟩⟩,⟨⟨Z436,Z4899,Z436,Z436⟩,⟨Z1423,(R (R Z5462 u38 38) u102 102),Z1423,Z1423⟩,⟨(R u121 Z2548 121),Z6112,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3690,(R Z7361 u28 28),Z3690,Z3690⟩⟩,⟨⟨Z683,(R (R (R (R Z5005 u14 14) u38 38) u48 48) u102 102),Z683,Z683⟩,⟨Z1658,(R Z5572 u93 93),Z1658,Z1658⟩,⟨(R u126 Z2807 126),Z6452,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z4014,(R Z7688 u28 28),Z4014,Z4014⟩⟩,⟨⟨(R Z969 u87 87),Z5242,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨(R u116 (R u108 Z1858 108) 116),(R (R Z5686 u45 45) u127 127),(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u121 Z2964 121),Z6753,(R u121 Z2964 121),(R u121 Z2964 121)⟩,Z4478⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4807,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1245 57),(R (R Z5368 u38 38) u102 102),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u108 Z2285 108),Z5854,(R u108 Z2285 108),(R u108 Z2285 108)⟩,⟨Z3430,Z7107,Z3430,Z3430⟩⟩,⟨⟨(R Z492 u106 106),(R Z4940 u14 14),(R Z492 u106 106),(R Z492 u106 106)⟩,⟨Z1458,(R Z5498 u127 127),Z1458,Z1458⟩,⟨Z2613,Z6202,Z2613,Z2613⟩,⟨Z3776,(R Z7446 u28 28),Z3776,Z3776⟩⟩,⟨⟨Z796,(R (R Z5036 u14 14) u48 48),Z796,Z796⟩,⟨Z1712,(R Z5597 u127 127),Z1712,Z1712⟩,⟨Z2852,Z6514,Z2852,Z2852⟩,⟨(R (R (R Z4078 u14 14) u38 38) u102 102),(R Z7738 u28 28),(R (R (R Z4078 u14 14) u38 38) u102 102),(R (R (R Z4078 u14 14) u38 38) u102 102)⟩⟩,⟨⟨(R u116 (R u84 Z1014 84) 116),(R (R Z5266 u38 38) u102 102),(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨(R Z1922 u102 102),(R (R Z5723 u38 38) u102 102),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨(R u121 Z3047 121),Z6810,(R u121 Z3047 121),(R u121 Z3047 121)⟩,(R (R Z4540 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4684,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1103,Z5307,Z1103,Z1103⟩,⟨Z2073,(R (R Z5744 u38 38) u102 102),Z2073,Z2073⟩,⟨(R u126 Z3201 126),Z6848,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4838 u38 38) u102 102),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1337,(R Z5425 u93 93),Z1337,Z1337⟩,⟨(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),Z5962,(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2423 u15 15) u39 39) u45 45) u48 48)⟩,⟨Z3574,Z7191,Z3574,Z3574⟩⟩,⟨⟨Z557,(R Z4963 u14 14),Z557,Z557⟩,⟨Z1566,(R (R Z5520 u93 93) u127 127),Z1566,Z1566⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6316,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3835,Z7539,Z3835,Z3835⟩⟩,⟨⟨(R u65 Z854 65),Z5205,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1793,(R (R Z5637 u48 48) u127 127),Z1793,Z1793⟩,⟨Z2914,Z6576,Z2914,Z2914⟩,Z4278⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4738 u14 14),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u23 (R u7 Z1135 7) 23),(R Z5327 u93 93),(R u23 (R u7 Z1135 7) 23),(R u23 (R u7 Z1135 7) 23)⟩,⟨(R u121 Z2128 121),(R Z5815 u127 127),(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u126 Z3306 126),Z6964,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩,⟨⟨(R u1 Z396 1),Z4873,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1378,(R Z5442 u127 127),Z1378,Z1378⟩,⟨(R u108 Z2499 108),Z6010,(R u108 Z2499 108),(R u108 Z2499 108)⟩,⟨Z3644,(R Z7252 u28 28),Z3644,Z3644⟩⟩,⟨⟨(R u108 Z590 108),(R Z4988 u14 14),(R u108 Z590 108),(R u108 Z590 108)⟩,⟨Z1637,(R Z5554 u93 93),Z1637,Z1637⟩,⟨Z2751,Z6414,Z2751,Z2751⟩,⟨Z3882,Z7597,Z3882,Z3882⟩⟩,⟨⟨(R u84 Z903 84),(R (R Z5227 u45 45) u93 93),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z5654 u38 38) u102 102),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨(R u121 Z2952 121),Z6708,(R u121 Z2952 121),(R u121 Z2952 121)⟩,(R Z4366 u127 127)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u20 20),Z4780,(R (R (R Z162 u3 3) u8 8) u20 20),(R (R (R Z162 u3 3) u8 8) u20 20)⟩,⟨(R u84 Z1220 84),Z5348,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u108 Z2222 108),(R Z5840 u48 48),(R u108 Z2222 108),(R u108 Z2222 108)⟩,⟨Z3355,Z7074,Z3355,Z3355⟩⟩,⟨⟨Z467,(R Z4921 u14 14),Z467,Z467⟩,⟨Z1427,Z5478,Z1427,Z1427⟩,⟨Z2560,Z6128,Z2560,Z2560⟩,⟨Z3708,Z7404,Z3708,Z3708⟩⟩,⟨⟨Z692,(R (R (R Z5009 u14 14) u38 38) u102 102),Z692,Z692⟩,⟨(R u1 Z1668 1),(R (R Z5576 u93 93) u127 127),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2821 u102 102),Z6472,(R Z2821 u102 102),(R Z2821 u102 102)⟩,⟨Z4032,(R Z7696 u28 28),Z4032,Z4032⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z5246 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u108 Z1862 108),Z5698,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z3018,Z6759,Z3018,Z3018⟩,Z4494⟩⟩,⟨⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R Z4813 u93 93),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u121 Z1265 121),(R (R (R Z5372 u38 38) u102 102) u127 127),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u108 (R Z2289 u106 106) 108),(R Z5859 u127 127),(R u108 (R Z2289 u106 106) 108),(R u108 (R Z2289 u106 106) 108)⟩,⟨Z3446,Z7121,Z3446,Z3446⟩⟩,⟨⟨(R (R Z514 u3 3) u15 15),(R Z4946 u14 14),(R (R Z514 u3 3) u15 15),(R (R Z514 u3 3) u15 15)⟩,⟨(R (R Z1471 u30 30) u61 61),Z5503,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u116 Z2640 116),Z6240,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3783,Z7453,Z3783,Z3783⟩⟩,⟨⟨Z800,(R Z5042 u14 14),Z800,Z800⟩,⟨(R u42 Z1732 42),(R (R Z5602 u38 38) u102 102),(R u42 Z1732 42),(R u42 Z1732 42)⟩,⟨(R Z2874 u87 87),Z6530,(R Z2874 u87 87),(R Z2874 u87 87)⟩,⟨(R Z4100 u14 14),(R Z7745 u28 28),(R Z4100 u14 14),(R Z4100 u14 14)⟩⟩,⟨⟨Z1023,(R (R Z5285 u45 45) u48 48),Z1023,Z1023⟩,⟨(R u71 Z2012 71),(R (R (R Z5728 u38 38) u45 45) u102 102),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z6815,(R u121 Z3060 121),(R u121 Z3060 121)⟩,(R Z4590 u45 45)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),(R Z4632 u45 45),(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z1056,(R Z5292 u48 48),Z1056,Z1056⟩,⟨(R u71 Z2021 71),(R (R (R Z5733 u38 38) u48 48) u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z6832,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z287,(R Z4822 u93 93),Z287,Z287⟩,⟨(R Z1282 u93 93),(R Z5407 u127 127),(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨(R u108 (R Z2294 u106 106) 108),Z5864,(R u108 (R Z2294 u106 106) 108),(R u108 (R Z2294 u106 106) 108)⟩,⟨Z3472,(R Z7131 u28 28),Z3472,Z3472⟩⟩,⟨⟨Z529,(R (R Z4951 u14 14) u127 127),Z529,Z529⟩,⟨(R u126 Z1542 126),(R Z5508 u127 127),(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u116 Z2647 116),Z6252,(R u116 Z2647 116),(R u116 Z2647 116)⟩,⟨Z3801,Z7469,Z3801,Z3801⟩⟩,⟨⟨(R Z806 u79 79),(R Z5051 u14 14),(R Z806 u79 79),(R Z806 u79 79)⟩,⟨(R Z1761 u102 102),(R (R (R Z5607 u38 38) u102 102) u127 127),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨Z2888,(R Z6542 u28 28),Z2888,Z2888⟩,⟨(R (R Z4120 u14 14) u127 127),(R Z7762 u28 28),(R (R Z4120 u14 14) u127 127),(R (R Z4120 u14 14) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4698,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1112,(R Z5312 u127 127),Z1112,Z1112⟩,⟨(R Z2079 u102 102),(R (R (R Z5749 u38 38) u102 102) u127 127),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u126 (R Z3210 u110 110) 126),Z6858,(R u126 (R Z3210 u110 110) 126),(R u126 (R Z3210 u110 110) 126)⟩⟩,⟨⟨(R u71 Z364 71),(R (R Z4850 u38 38) u102 102),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1358,(R (R Z5430 u93 93) u127 127),Z1358,Z1358⟩,⟨Z2432,Z5980,Z2432,Z2432⟩,⟨Z3593,(R Z7217 u28 28),Z3593,Z3593⟩⟩,⟨⟨Z575,(R (R Z4970 u14 14) u93 93),Z575,Z575⟩,⟨(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R Z5531 u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127),(R (R (R (R Z1603 u79 79) u87 87) u93 93) u127 127)⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6358,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3859,(R Z7568 u28 28),Z3859,Z3859⟩⟩,⟨⟨Z882,Z5210,Z882,Z882⟩,⟨Z1808,(R Z5642 u127 127),Z1808,Z1808⟩,⟨Z2924,Z6600,Z2924,Z2924⟩,Z4308⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4745 u14 14),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u23 (R u7 Z1145 7) 23),(R Z5334 u93 93),(R u23 (R u7 Z1145 7) 23),(R u23 (R u7 Z1145 7) 23)⟩,⟨(R (R (R u42 Z2160 42) u44 44) u58 58),(R Z5824 u45 45),(R (R (R u42 Z2160 42) u44 44) u58 58),(R (R (R u42 Z2160 42) u44 44) u58 58)⟩,⟨Z3323,(R Z6992 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R u65 Z421 65),Z4890,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1389,(R (R Z5455 u38 38) u102 102),Z1389,Z1389⟩,⟨(R u57 Z2518 57),Z6048,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3656,Z7269,Z3656,Z3656⟩⟩,⟨⟨(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R Z4994 u14 14) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45),(R (R (R (R Z621 u5 5) u14 14) u15 15) u45 45)⟩,⟨Z1649,(R (R Z5563 u45 45) u93 93),Z1649,Z1649⟩,⟨Z2766,Z6428,Z2766,Z2766⟩,⟨(R Z3976 u14 14),Z7609,(R Z3976 u14 14),(R Z3976 u14 14)⟩⟩,⟨⟨Z908,(R Z5232 u93 93),Z908,Z908⟩,⟨(R u108 Z1849 108),(R (R Z5659 u38 38) u102 102),(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u121 Z2957 121),(R Z6738 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩,(R Z4414 u93 93)⟩⟩,⟨⟨⟨(R u84 Z179 84),Z4794,(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u84 Z1226 84),(R Z5355 u45 45),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨Z2241,(R (R Z5846 u48 48) u127 127),Z2241,Z2241⟩,⟨Z3375,(R Z7085 u28 28),Z3375,Z3375⟩⟩,⟨⟨Z480,(R Z4932 u14 14),Z480,Z480⟩,⟨Z1433,(R (R Z5487 u45 45) u127 127),Z1433,Z1433⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6182,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3750,Z7417,Z3750,Z3750⟩⟩,⟨⟨(R Z703 u110 110),(R Z5024 u14 14),(R Z703 u110 110),(R Z703 u110 110)⟩,⟨(R u65 Z1695 65),(R Z5581 u93 93),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2830,(R Z6496 u28 28),Z2830,Z2830⟩,⟨(R Z4048 u127 127),Z7707,(R Z4048 u127 127),(R Z4048 u127 127)⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5259 u38 38) u102 102),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1908,(R Z5706 u127 127),Z1908,Z1908⟩,⟨(R u57 Z3029 57),Z6786,(R u57 Z3029 57),(R u57 Z3029 57)⟩,(R (R Z4518 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4648 u45 45) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1075 u87 87) u93 93),Z5299,(R (R Z1075 u87 87) u93 93),(R (R Z1075 u87 87) u93 93)⟩,⟨Z2030,(R (R (R (R Z5737 u38 38) u48 48) u102 102) u127 127),Z2030,Z2030⟩,⟨(R u116 (R u108 Z3117 108) 116),(R Z6839 u28 28),(R u116 (R u108 Z3117 108) 116),(R u116 (R u108 Z3117 108) 116)⟩⟩,⟨⟨(R Z296 u102 102),(R (R Z4827 u38 38) u102 102),(R Z296 u102 102),(R Z296 u102 102)⟩,⟨(R (R Z1312 u28 28) u58 58),(R Z5416 u127 127),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2339,(R Z5868 u127 127),Z2339,Z2339⟩,⟨Z3547,Z7137,Z3547,Z3547⟩⟩,⟨⟨Z543,(R (R (R Z4955 u14 14) u38 38) u102 102),Z543,Z543⟩,⟨Z1553,(R (R Z5513 u45 45) u93 93),Z1553,Z1553⟩,⟨Z2665,Z6272,Z2665,Z2665⟩,⟨Z3823,(R Z7512 u28 28),Z3823,Z3823⟩⟩,⟨⟨(R u1 Z814 1),(R (R Z5055 u14 14) u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1765,(R Z5627 u45 45),Z1765,Z1765⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z6552 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩,⟨(R Z4224 u45 45),Z7775,(R Z4224 u45 45),(R Z4224 u45 45)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4724,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1123,(R (R Z5316 u38 38) u102 102),Z1123,Z1123⟩,⟨Z2083,(R Z5792 u45 45),Z2083,Z2083⟩,⟨(R (R Z3234 u61 61) u64 64),Z6888,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R (R Z4854 u38 38) u102 102),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1364 u28 28),(R Z5435 u45 45),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2453 u79 79) u127 127),(R Z5990 u28 28),(R (R Z2453 u79 79) u127 127),(R (R Z2453 u79 79) u127 127)⟩,⟨Z3614,(R Z7228 u28 28),Z3614,Z3614⟩⟩,⟨⟨(R u108 Z579 108),(R (R Z4975 u14 14) u93 93),(R u108 Z579 108),(R u108 Z579 108)⟩,⟨Z1614,(R (R (R Z5537 u38 38) u93 93) u102 102),Z1614,Z1614⟩,⟨Z2719,Z6370,Z2719,Z2719⟩,⟨Z3863,(R Z7588 u28 28),Z3863,Z3863⟩⟩,⟨⟨(R u84 Z891 84),Z5219,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1816,(R Z5646 u127 127),Z1816,Z1816⟩,⟨(R u57 Z2945 57),Z6626,(R u57 Z2945 57),(R u57 Z2945 57)⟩,Z4334⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4749 u14 14),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,(R (R Z5339 u93 93) u127 127),Z1182,Z1182⟩,⟨(R Z2212 u44 44),(R Z5829 u45 45),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨Z3335,Z7040,Z3335,Z3335⟩⟩,⟨⟨(R u65 Z428 65),Z4895,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1393,(R (R Z5459 u38 38) u102 102),Z1393,Z1393⟩,⟨(R u121 Z2542 121),Z6058,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3665,Z7325,Z3665,Z3665⟩⟩,⟨⟨(R (R Z651 u79 79) u93 93),(R Z5000 u14 14),(R (R Z651 u79 79) u93 93),(R (R Z651 u79 79) u93 93)⟩,⟨Z1655,(R (R Z5569 u48 48) u93 93),Z1655,Z1655⟩,⟨Z2771,Z6440,Z2771,Z2771⟩,⟨(R Z3994 u93 93),(R Z7651 u28 28),(R Z3994 u93 93),(R Z3994 u93 93)⟩⟩,⟨⟨(R u23 Z935 23),(R (R Z5236 u38 38) u102 102),(R u23 Z935 23),(R u23 Z935 23)⟩,⟨(R u108 Z1855 108),Z5675,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u121 Z2961 121),Z6745,(R u121 Z2961 121),(R u121 Z2961 121)⟩,Z4434⟩⟩,⟨⟨⟨Z189,(R Z4799 u93 93),Z189,Z189⟩,⟨Z1235,(R (R (R Z5365 u38 38) u45 45) u102 102),Z1235,Z1235⟩,⟨(R u108 Z2276 108),(R (R Z5851 u48 48) u127 127),(R u108 Z2276 108),(R u108 Z2276 108)⟩,⟨Z3424,Z7100,Z3424,Z3424⟩⟩,⟨⟨(R Z489 u106 106),(R Z4937 u14 14),(R Z489 u106 106),(R Z489 u106 106)⟩,⟨(R u84 Z1437 84),Z5495,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u116 Z2598 116),Z6192,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3757,Z7436,Z3757,Z3757⟩⟩,⟨⟨(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R Z5032 u14 14) u45 45),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48),(R (R (R (R Z780 u8 8) u14 14) u15 15) u48 48)⟩,⟨(R u65 Z1703 65),(R (R Z5585 u93 93) u127 127),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u23 Z2838 23),Z6506,(R u23 Z2838 23),(R u23 Z2838 23)⟩,⟨(R Z4062 u14 14),(R Z7734 u28 28),(R Z4062 u14 14),(R Z4062 u14 14)⟩⟩,⟨⟨(R u116 (R u84 Z1009 84) 116),(R (R Z5263 u38 38) u102 102),(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R Z1919 u102 102),(R (R Z5720 u38 38) u102 102),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨(R u57 Z3033 57),Z6807,(R u57 Z3033 57),(R u57 Z3033 57)⟩,(R (R Z4530 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z4670 u48 48) u127 127),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1082,Z5303,Z1082,Z1082⟩,⟨(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R Z5741 u38 38) u102 102),(R (R (R Z2055 u8 8) u39 39) u48 48),(R (R (R Z2055 u8 8) u39 39) u48 48)⟩,⟨(R u126 Z3197 126),(R Z6843 u28 28),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4834,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1328,(R (R (R Z5420 u38 38) u93 93) u102 102),Z1328,Z1328⟩,⟨(R Z2346 u110 110),(R Z5872 u127 127),(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3568,Z7153,Z3568,Z3568⟩⟩,⟨⟨Z547,(R Z4960 u14 14),Z547,Z547⟩,⟨Z1560,(R Z5517 u93 93),Z1560,Z1560⟩,⟨(R u116 Z2697 116),Z6304,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3829,(R Z7524 u28 28),Z3829,Z3829⟩⟩,⟨⟨(R u65 Z845 65),Z5196,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R (R Z1788 u3 3) u39 39),(R Z5632 u48 48),(R (R Z1788 u3 3) u39 39),(R (R Z1788 u3 3) u39 39)⟩,⟨(R u116 Z2909 116),(R Z6568 u28 28),(R u116 Z2909 116),(R u116 Z2909 116)⟩,⟨Z4254,Z7824,Z4254,Z4254⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4735 u14 14),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1127,Z5324,Z1127,Z1127⟩,⟨(R u121 Z2123 121),Z5804,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u126 Z3303 126),(R Z6949 u28 28),(R u126 Z3303 126),(R u126 Z3303 126)⟩⟩,⟨⟨Z387,(R (R (R Z4858 u38 38) u102 102) u127 127),Z387,Z387⟩,⟨Z1373,Z5439,Z1373,Z1373⟩,⟨Z2489,Z6000,Z2489,Z2489⟩,⟨Z3619,(R Z7249 u28 28),Z3619,Z3619⟩⟩,⟨⟨(R u108 Z585 108),(R (R (R Z4980 u14 14) u38 38) u102 102),(R u108 Z585 108),(R u108 Z585 108)⟩,⟨Z1633,(R (R (R (R Z5541 u38 38) u93 93) u102 102) u127 127),Z1633,Z1633⟩,⟨(R (R Z2744 u54 54) u61 61),Z6408,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3875,(R Z7592 u28 28),Z3875,Z3875⟩⟩,⟨⟨Z899,(R Z5223 u93 93),Z899,Z899⟩,⟨Z1822,Z5650,Z1822,Z1822⟩,⟨(R u121 Z2949 121),Z6652,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4350⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4773 u38 38) u102 102),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1197,(R Z5345 u48 48),Z1197,Z1197⟩,⟨(R u108 Z2219 108),(R Z5835 u45 45),(R u108 Z2219 108),(R u108 Z2219 108)⟩,⟨Z3351,Z7048,Z3351,Z3351⟩⟩,⟨⟨Z440,Z4901,Z440,Z440⟩,⟨Z1424,(R (R (R Z5463 u38 38) u102 102) u127 127),Z1424,Z1424⟩,⟨(R u121 Z2550 121),Z6114,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3691,Z7398,Z3691,Z3691⟩⟩,⟨⟨Z684,(R (R (R Z5006 u14 14) u38 38) u102 102),Z684,Z684⟩,⟨Z1659,(R Z5573 u93 93),Z1659,Z1659⟩,⟨(R u126 Z2809 126),(R Z6456 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z4026,(R Z7689 u28 28),Z4026,Z4026⟩⟩,⟨⟨(R u84 Z997 84),Z5243,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u108 Z1859 108),(R (R Z5692 u48 48) u127 127),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z6754 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩,(R Z4482 u45 45)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z4810,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1248 57),(R (R Z5369 u38 38) u102 102),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u108 Z2286 108),(R Z5856 u127 127),(R u108 Z2286 108),(R u108 Z2286 108)⟩,⟨Z3437,(R Z7108 u28 28),Z3437,Z3437⟩⟩,⟨⟨Z493,(R (R (R Z4941 u14 14) u38 38) u102 102),Z493,Z493⟩,⟨Z1461,Z5500,Z1461,Z1461⟩,⟨Z2632,Z6206,Z2632,Z2632⟩,⟨Z3778,(R Z7448 u28 28),Z3778,Z3778⟩⟩,⟨⟨Z797,(R (R Z5037 u14 14) u48 48),Z797,Z797⟩,⟨(R u42 Z1714 42),(R (R Z5599 u38 38) u102 102),(R u42 Z1714 42),(R u42 Z1714 42)⟩,⟨Z2854,Z6516,Z2854,Z2854⟩,⟨(R (R (R Z4080 u14 14) u38 38) u102 102),(R Z7740 u28 28),(R (R (R Z4080 u14 14) u38 38) u102 102),(R (R (R Z4080 u14 14) u38 38) u102 102)⟩⟩,⟨⟨(R u116 (R u84 Z1015 84) 116),(R (R (R Z5267 u38 38) u102 102) u127 127),(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1923,(R (R (R (R Z5725 u38 38) u45 45) u48 48) u102 102),Z1923,Z1923⟩,⟨(R u121 Z3048 121),Z6811,(R u121 Z3048 121),(R u121 Z3048 121)⟩,(R (R Z4542 u38 38) u102 102)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4686,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z5308,Z1105,Z1105⟩,⟨Z2074,(R (R Z5745 u38 38) u102 102),Z2074,Z2074⟩,⟨(R u126 Z3203 126),Z6849,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩,⟨⟨(R (R (R u71 Z333 71) u79 79) u87 87),(R Z4841 u45 45),(R (R (R u71 Z333 71) u79 79) u87 87),(R (R (R u71 Z333 71) u79 79) u87 87)⟩,⟨Z1338,(R Z5426 u93 93),Z1338,Z1338⟩,⟨(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48),Z5964,(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48),(R (R (R (R Z2425 u15 15) u39 39) u45 45) u48 48)⟩,⟨Z3575,(R Z7192 u28 28),Z3575,Z3575⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R (R Z4965 u14 14) u127 127),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R u23 Z1568 23),(R (R (R Z5521 u38 38) u93 93) u102 102),(R u23 Z1568 23),(R u23 Z1568 23)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6322,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3839,Z7541,Z3839,Z3839⟩⟩,⟨⟨(R u65 Z856 65),Z5206,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1794,Z5638,Z1794,Z1794⟩,⟨(R u116 Z2916 116),Z6580,(R u116 Z2916 116),(R u116 Z2916 116)⟩,(R Z4286 u48 48)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4739 u14 14),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u23 (R u7 Z1137 7) 23),(R Z5328 u93 93),(R u23 (R u7 Z1137 7) 23),(R u23 (R u7 Z1137 7) 23)⟩,⟨(R Z2131 u106 106),(R (R Z5817 u45 45) u48 48),(R Z2131 u106 106),(R Z2131 u106 106)⟩,⟨(R Z3315 u127 127),Z6968,(R Z3315 u127 127),(R Z3315 u127 127)⟩⟩,⟨⟨(R u1 Z398 1),Z4874,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1379,(R (R Z5443 u38 38) u102 102),Z1379,Z1379⟩,⟨(R Z2504 u110 110),Z6012,(R Z2504 u110 110),(R Z2504 u110 110)⟩,⟨Z3645,(R Z7254 u28 28),Z3645,Z3645⟩⟩,⟨⟨(R u108 Z591 108),(R Z4989 u14 14),(R u108 Z591 108),(R u108 Z591 108)⟩,⟨Z1638,(R (R Z5558 u93 93) u127 127),Z1638,Z1638⟩,⟨Z2755,Z6416,Z2755,Z2755⟩,⟨Z3883,Z7598,Z3883,Z3883⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z5228 u48 48) u93 93),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1845,(R (R (R Z5655 u38 38) u45 45) u102 102),Z1845,Z1845⟩,⟨(R u121 Z2953 121),Z6720,(R u121 Z2953 121),(R u121 Z2953 121)⟩,(R Z4374 u93 93)⟩⟩,⟨⟨⟨(R (R Z163 u3 3) u8 8),Z4781,(R (R Z163 u3 3) u8 8),(R (R Z163 u3 3) u8 8)⟩,⟨(R u84 Z1221 84),Z5349,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u108 Z2223 108),(R Z5841 u48 48),(R u108 Z2223 108),(R u108 Z2223 108)⟩,⟨Z3357,Z7075,Z3357,Z3357⟩⟩,⟨⟨Z469,(R Z4922 u14 14),Z469,Z469⟩,⟨(R u84 Z1428 84),(R Z5480 u127 127),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z6130 u28 28),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3712,Z7412,Z3712,Z3712⟩⟩,⟨⟨Z695,(R (R (R Z5010 u14 14) u38 38) u102 102),Z695,Z695⟩,⟨(R u1 Z1672 1),(R Z5577 u93 93),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,Z6476,Z2825,Z2825⟩,⟨Z4038,Z7697,Z4038,Z4038⟩⟩,⟨⟨(R u84 Z1001 84),(R (R Z5247 u38 38) u102 102),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z5699,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R u57 Z3019 57),Z6780,(R u57 Z3019 57),(R u57 Z3019 57)⟩,Z4498⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z4815 u38 38) u93 93) u102 102),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 Z1270 121),(R Z5391 u45 45),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u108 (R Z2290 u106 106) 108),Z5860,(R u108 (R Z2290 u106 106) 108),(R u108 (R Z2290 u106 106) 108)⟩,⟨Z3449,Z7123,Z3449,Z3449⟩⟩,⟨⟨(R (R Z515 u3 3) u15 15),(R Z4947 u14 14),(R (R Z515 u3 3) u15 15),(R (R Z515 u3 3) u15 15)⟩,⟨(R (R Z1472 u30 30) u61 61),Z5504,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u116 Z2642 116),Z6242,(R u116 Z2642 116),(R u116 Z2642 116)⟩,⟨Z3784,Z7461,Z3784,Z3784⟩⟩,⟨⟨Z801,(R Z5043 u14 14),Z801,Z801⟩,⟨Z1741,(R (R Z5603 u38 38) u102 102),Z1741,Z1741⟩,⟨(R (R Z2875 u87 87) u127 127),Z6532,(R (R Z2875 u87 87) u127 127),(R (R Z2875 u87 87) u127 127)⟩,⟨(R Z4104 u14 14),(R Z7747 u28 28),(R Z4104 u14 14),(R Z4104 u14 14)⟩⟩,⟨⟨(R u23 Z1025 23),(R Z5286 u45 45),(R u23 Z1025 23),(R u23 Z1025 23)⟩,⟨(R u71 Z2013 71),(R (R (R Z5729 u38 38) u45 45) u102 102),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R Z3069 u127 127),Z6818,(R Z3069 u127 127),(R Z3069 u127 127)⟩,Z4602⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31488 ok31488)
