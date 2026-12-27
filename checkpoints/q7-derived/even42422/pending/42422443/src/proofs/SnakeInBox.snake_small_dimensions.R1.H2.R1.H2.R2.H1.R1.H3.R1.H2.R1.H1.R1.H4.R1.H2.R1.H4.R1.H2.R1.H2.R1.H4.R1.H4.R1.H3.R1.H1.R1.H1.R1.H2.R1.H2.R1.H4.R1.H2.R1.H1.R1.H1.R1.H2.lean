import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1
import Mathlib
namespace Q7.Orbit012556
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
def fstPort (b : Bool) : Nat := if b then 0 else 26
def sndPort (b : Bool) : Nat := if b then 36 else 56
def common (b : Bool) : List Nat := if b then [4,32] else [24,58]
def exclL (b : Bool) : List Nat := if b then [1,2,8,16] else [10,18,27,30]
def exclR (b : Bool) : List Nat := if b then [37,38,44,52] else [40,48,57,60]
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
    (degree : ∀ p ∈ [0,26,36,56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit012556
namespace Q7.Orbit012556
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

end Q7.Orbit012556
namespace Cert012556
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
end Cert012556
namespace Cert012556
open Q7.Orbit012556
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,26,36,56]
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
  if b then [7,11,13,14,19,21,22,25,28,31,35,41,42,47,49,50,55,59,61,62]
  else [3,5,6,9,12,15,17,20,23,29,33,34,39,43,45,46,51,53,54,63]
def which (s t x : Nat) := if x = 4 ∨ x = 24 then s else t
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
end Cert012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 26 36 56 = [0,1,2,5,5,6] := by decide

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
end Q7.Orbit012556
namespace Q7.Orbit012556
open Cert012556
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,26,36,56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit012556
open Q7.Orbit012556 Cert012556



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
private def s9520 : Store4 := (node (node (node (node (node (lf 286739) (lf 3326217) (lf 286739) (lf 286739)) (node (lf 103914386137229) (lf 11543511084) (lf 103914386137229) (lf 103914386137229)) (node (lf 93091568025198314593337380) (lf 11006148622) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (lf 1098999269451923604)) (node (node (lf 148439304617999) (lf 3195163) (lf 148439304617999) (lf 148439304617999)) (node (lf 1351717) (lf 990890334647713818) (lf 1351717) (lf 1351717)) (node (lf 106115557073053) (lf 120956211920916) (lf 106115557073053) (lf 106115557073053)) (lf 17047437470)) (node (node (lf 102265185861787) (lf 3195211) (lf 102265185861787) (lf 102265185861787)) (node (lf 4094009381) (lf 720657306387382280) (lf 4094009381) (lf 4094009381)) (node (lf 15302492357) (lf 107762877497376) (lf 15302492357) (lf 15302492357)) (lf 13503584176538449985582)) (node (node (lf 33537319477261) (lf 3285391) (lf 33537319477261) (lf 33537319477261)) (node (lf 12752126127) (lf 84671790792716) (lf 12752126127) (lf 12752126127)) (node (lf 7449731087) (lf 120958896275516) (lf 7449731087) (lf 7449731087)) (lf 974935))) (node (node (node (lf 17717067785) (lf 3293453) (lf 17717067785) (lf 17717067785)) (node (lf 1302559) (lf 125356003328046) (lf 1302559) (lf 1302559)) (node (lf 1564851) (lf 990899676335603726) (lf 1564851) (lf 1564851)) (lf 1810651)) (node (node (lf 151734483853330) (lf 3326235) (lf 151734483853330) (lf 151734483853330)) (node (lf 1384489) (lf 990890335318802468) (lf 1384489) (lf 1384489)) (node (lf 17114325151) (lf 96767358402586) (lf 17114325151) (lf 17114325151)) (lf 1603345245797105700)) (node (node (lf 1286173) (lf 3211601) (lf 1286173) (lf 1286173)) (node (lf 97318390243469) (lf 10737680392) (lf 97318390243469) (lf 97318390243469)) (node (lf 876611) (lf 10738319392) (lf 876611) (lf 876611)) (lf 1974449)) (node (node (lf 51129237020685) (lf 3449251) (lf 51129237020685) (lf 51129237020685)) (node (lf 35737416622121) (lf 90169349013516) (lf 35737416622121) (lf 35737416622121)) (node (lf 16107839692) (lf 13154238532) (lf 16107839692) (lf 16107839692)) (lf 2072701))) (node (node (node (lf 17985404941) (lf 3260687) (lf 17985404941) (lf 17985404941)) (node (lf 12819112095) (lf 131954281152576) (lf 12819112095) (lf 12819112095)) (node (lf 1531963) (lf 901134) (lf 1531963) (lf 1531963)) (lf 1794203)) (node (node (lf 1515669) (lf 3195179) (lf 1515669) (lf 1515669)) (node (lf 12416589993) (lf 12617932860) (lf 12416589993) (lf 12416589993)) (node (lf 12953559217) (lf 114359544709146) (lf 12953559217) (lf 12953559217)) (lf 134155788124324)) (node (node (lf 51129505521691) (lf 3178845) (lf 51129505521691) (lf 51129505521691)) (node (lf 96768634421388) (lf 14764703752) (lf 96768634421388) (lf 96768634421388)) (node (lf 15705260236) (lf 120957285662756) (lf 15705260236) (lf 15705260236)) (lf 2056371)) (node (node (lf 88521223397517) (lf 10469769244) (lf 88521223397517) (lf 88521223397517)) (node (lf 8855301943827497320616) (lf 107761535320076) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 1794259) (lf 2089151))) (node (node (node (lf 13691617421) (lf 3195157) (lf 13691617421) (lf 13691617421)) (node (lf 1297089471455674396) (lf 12013633548) (lf 1297089471455674396) (lf 1297089471455674396)) (node (lf 1548349) (lf 8117414150532183326740) (lf 1548349) (lf 1548349)) (lf 12839492374438441861148)) (node (node (lf 10404224882845128286226) (lf 3178821) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1342130966965370914) (lf 14765416540) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 565315) (lf 7231970441589584003104) (lf 565315) (lf 565315)) (lf 7449960547)) (node (node (lf 51131384569883) (lf 3318163) (lf 51131384569883) (lf 51131384569883)) (node (lf 3288719375) (lf 6936642381429482881036) (lf 3288719375) (lf 3288719375)) (node (lf 13758931085) (lf 120958090969136) (lf 13758931085) (lf 13758931085)) (lf 8389566517)) (node (node (lf 121506572230797) (lf 95668786282536) (lf 121506572230797) (lf 121506572230797)) (node (lf 434227) (lf 9396142092) (lf 434227) (lf 434227)) (lf 1810581) (lf 3318163)))) (node (node (node (node (lf 548883) (lf 3178765) (lf 548883) (lf 548883)) (node (lf 121506572181645) (lf 98967723868206) (lf 121506572181645) (lf 121506572181645)) (node (lf 103916265447589) (lf 11811553294) (lf 103916265447589) (lf 103916265447589)) (lf 188024407908374)) (node (node (lf 1216014783430770703) (lf 3244315) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 10773348923201055662114) (lf 12013748250) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 9298023808194401632412) (lf 9933013012) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 53332555735073)) (node (node (lf 119857371906203) (lf 3260747) (lf 119857371906203) (lf 119857371906203)) (node (lf 3020201997) (lf 990873288056143880) (lf 3020201997) (lf 3020201997)) (node (lf 44535120437257) (lf 882793495277371424) (lf 44535120437257) (lf 44535120437257)) (lf 1974385)) (node (node (lf 51129505521677) (lf 3309935) (lf 51129505521677) (lf 51129505521677)) (node (lf 1441967) (lf 6936696424625011425292) (lf 1441967) (lf 1441967)) (node (lf 1513262256791076936) (lf 12617367612) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 206716307161204))) (node (node (node (lf 17717329929) (lf 3326221) (lf 17717329929) (lf 17717329929)) (node (lf 18144022454287) (lf 131953073193006) (lf 18144022454287) (lf 18144022454287)) (node (lf 12752191666) (lf 13153894414) (lf 12752191666) (lf 12752191666)) (lf 14832853147)) (node (node (lf 1243022086335799314) (lf 3178785) (lf 1243022086335799314) (lf 1243022086335799314)) (node (lf 26940786647049) (lf 12013830180) (lf 26940786647049) (lf 26940786647049)) (node (lf 1581121) (lf 7231970438291049119770) (lf 1581121) (lf 1581121)) (lf 1603336999258325028)) (node (node (lf 18143888236565) (lf 3244369) (lf 18143888236565) (lf 18143888236565)) (node (lf 103915728511117) (lf 11006148616) (lf 103915728511117) (lf 103915728511117)) (node (lf 876635) (lf 96768029491236) (lf 876635) (lf 876635)) (lf 16174948529)) (node (node (lf 51131384569877) (lf 3187075) (lf 51131384569877) (lf 51131384569877)) (node (lf 62125695688745) (lf 96766418878476) (lf 62125695688745) (lf 62125695688745)) (node (lf 1712332) (lf 120960238452816) (lf 1712332) (lf 1712332)) (lf 16980353213))) (node (node (node (lf 17985536013) (lf 3293455) (lf 17985536013) (lf 17985536013)) (node (lf 12819095707) (lf 864790090273521716) (lf 12819095707) (lf 12819095707)) (node (lf 4094124059) (lf 6936696429023057936404) (lf 4094124059) (lf 4094124059)) (lf 16846119067)) (node (node (lf 1515681) (lf 3309867) (lf 1515681) (lf 1515681)) (node (lf 101166882300068) (lf 990899682174271556) (lf 101166882300068) (lf 101166882300068)) (node (lf 12953526449) (lf 120956614574106) (lf 12953526449) (lf 12953526449)) (lf 1974501)) (node (node (lf 15944730714125) (lf 3195229) (lf 15944730714125) (lf 15944730714125)) (node (lf 103365905588364) (lf 901128) (lf 103365905588364) (lf 103365905588364)) (node (lf 14027432133) (lf 11006754852) (lf 14027432133) (lf 14027432133)) (lf 137455329755314)) (node (node (lf 86322065875085) (lf 98966650126366) (lf 86322065875085) (lf 86322065875085)) (node (lf 1080969475564880044) (lf 114358605185036) (lf 1080969475564880044) (lf 1080969475564880044)) (lf 1728709) (lf 17047617728))) (node (node (node (lf 112161730035853) (lf 3227925) (lf 112161730035853) (lf 112161730035853)) (node (lf 10625756967207516225564) (lf 1466382) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 35738222026805) (lf 103364025614356) (lf 35738222026805) (lf 35738222026805)) (lf 1567320846287716380)) (node (node (lf 10404368998033204142098) (lf 3195205) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1417261) (lf 720652908340805640) (lf 1417261) (lf 1417261)) (node (lf 1613893) (lf 8117414157129253093408) (lf 1613893) (lf 1613893)) (lf 909419)) (node (node (lf 18143888187405) (lf 3440993) (lf 18143888187405) (lf 18143888187405)) (node (lf 7449485359) (lf 8117234002149041668108) (lf 7449485359) (lf 7449485359)) (node (lf 14832738445) (lf 8117450201319434911804) (lf 14832738445) (lf 14832738445)) (lf 16980549861)) (node (node (lf 88521223348365) (lf 105564391079976) (lf 88521223348365) (lf 88521223348365)) (node (lf 1482931) (lf 9932275726) (lf 1482931) (lf 1482931)) (lf 2007237) (lf 3178761)))) (node (node (node (node (lf 548899) (lf 3195149) (lf 548899) (lf 548899)) (node (lf 121508719730829) (lf 102266258800686) (lf 121508719730829) (lf 121508719730829)) (node (lf 6936804533563976614036) (lf 96764405612558) (lf 6936804533563976614036) (lf 6936804533563976614036)) (lf 1794139)) (node (node (lf 1812111379) (lf 3277083) (lf 1812111379) (lf 1812111379)) (node (lf 98967590600869) (lf 98416626352154) (lf 98967590600869) (lf 98967590600869)) (node (lf 12819325087) (lf 7231844337501482516506) (lf 12819325087) (lf 12819325087)) (lf 193520556703776)) (node (node (lf 119859250954395) (lf 3293515) (lf 119859250954395) (lf 119859250954395)) (node (lf 4094009357) (lf 9932275720) (lf 4094009357) (lf 4094009357)) (node (lf 745551) (lf 114359947362336) (lf 745551) (lf 745551)) (lf 62129856716849)) (node (node (lf 51131384602653) (lf 3252619) (lf 51131384602653) (lf 51131384602653)) (node (lf 1556655) (lf 8117288045344570212364) (lf 1556655) (lf 1556655)) (node (lf 1513271052884099144) (lf 114362363281476) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 1693419988264583224))) (node (node (node (lf 145140367032329) (lf 3162383) (lf 145140367032329) (lf 145140367032329)) (node (lf 17044242358287) (lf 11677925422) (lf 17044242358287) (lf 17044242358287)) (node (lf 8120639541) (lf 13959299086) (lf 8120639541) (lf 8120639541)) (lf 1794259)) (node (node (lf 151736094523413) (lf 3277089) (lf 151736094523413) (lf 151736094523413)) (node (lf 11879653541) (lf 12013928496) (lf 11879653541) (lf 11879653541)) (node (lf 12953575601) (lf 8117450182627737239578) (lf 12953575601) (lf 12953575601)) (lf 1603345245796859940)) (node (node (lf 18143888236557) (lf 3342673) (lf 18143888236557) (lf 18143888236557)) (node (lf 103915460010125) (lf 11811553288) (lf 103915460010125) (lf 103915460010125)) (node (lf 1486246157188972610) (lf 107763145932836) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 958563)) (node (node (lf 51131384569869) (lf 3219847) (lf 51131384569869) (lf 51131384569869)) (node (lf 62126769446959) (lf 8117414146134136815628) (lf 62126769446959) (lf 62126769446959)) (node (lf 16107839692) (lf 13959544912) (lf 16107839692) (lf 16107839692)) (lf 1139548161054572732))) (node (node (node (lf 11544002701) (lf 3326223) (lf 11544002701) (lf 11544002701)) (node (lf 104464343359642) (lf 120958292295688) (lf 104464343359642) (lf 104464343359642)) (node (lf 105016045559963) (lf 8117288049742616723476) (lf 105016045559963) (lf 105016045559963)) (lf 1810525)) (node (node (lf 12349341844) (lf 3391797) (lf 12349341844) (lf 12349341844)) (node (lf 1342130966160048162) (lf 13154803780) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 12953460897) (lf 10335666202) (lf 12953460897) (lf 12953460897)) (lf 1876137)) (node (node (lf 51129237069845) (lf 3244381) (lf 51129237069845) (lf 51129237069845)) (node (lf 103365704188044) (lf 9395355660) (lf 103365704188044) (lf 103365704188044)) (node (lf 14832771277) (lf 107763951239216) (lf 14832771277) (lf 14832771277)) (lf 8121131109)) (node (node (lf 103914386186389) (lf 102265185058846) (lf 103914386186389) (lf 103914386186389)) (node (lf 1080969475564880040) (lf 936825695689637900) (lf 1080969475564880040) (lf 1080969475564880040)) (lf 14161584277) (lf 16913400000))) (node (node (node (lf 112161730035853) (lf 3326229) (lf 112161730035853) (lf 112161730035853)) (node (lf 105563922088092) (lf 990890334245060628) (lf 105563922088092) (lf 105563922088092)) (node (lf 68723839311931) (lf 107762072190996) (lf 68723839311931) (lf 68723839311931)) (lf 2080986)) (node (node (lf 10404369013426501156891) (lf 3227973) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 3288703013) (lf 9395339272) (lf 3288703013) (lf 3288703013)) (node (lf 178125716103234) (lf 103364830920736) (lf 178125716103234) (lf 178125716103234)) (lf 13503521126143666798638)) (node (node (lf 33537319477269) (lf 3391845) (lf 33537319477269) (lf 33537319477269)) (node (lf 61026184060943) (lf 81373255860236) (lf 61026184060943) (lf 61026184060943)) (node (lf 7449747535) (lf 107764756545596) (lf 7449747535) (lf 7449747535)) (lf 2072821)) (node (node (lf 103914654638221) (lf 131952670539816) (lf 103914654638221) (lf 103914654638221)) (node (lf 1532083) (lf 10334978062) (lf 1532083) (lf 1532083)) (lf 1613973) (lf 3211529)))) (node (node (node (node (lf 141841429446674) (lf 3244301) (lf 141841429446674) (lf 141841429446674)) (node (lf 8117414157133615890572) (lf 105564793733166) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 1515699) (lf 12616957966) (lf 1515699) (lf 1515699)) (lf 6241869851)) (node (node (lf 1220629) (lf 3293467) (lf 1220629) (lf 1220629)) (node (lf 125355869667493) (lf 12013797408) (lf 125355869667493) (lf 125355869667493)) (node (lf 17114325167) (lf 87971265249306) (lf 17114325167) (lf 17114325167)) (lf 1876069)) (node (node (lf 119859250970779) (lf 3178833) (lf 119859250970779) (lf 119859250970779)) (node (lf 103915728511141) (lf 10334978056) (lf 103915728511141) (lf 103915728511141)) (node (lf 745539) (lf 120957017227296) (lf 745539) (lf 745539)) (lf 1974481)) (node (node (lf 33537050976269) (lf 3408249) (lf 33537050976269) (lf 33537050976269)) (node (lf 1450033) (lf 87970325725196) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756686) (lf 120959433146436) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114816747))) (node (node (node (lf 1155085) (lf 3211535) (lf 1155085) (lf 1155085)) (node (lf 10805829787) (lf 102266661453876) (lf 10805829787) (lf 10805829787)) (node (lf 1515701) (lf 14764703758) (lf 1515701) (lf 1515701)) (lf 2056411)) (node (node (lf 1319061) (lf 3195173) (lf 1319061) (lf 1319061)) (node (lf 12416524453) (lf 990895284127760444) (lf 12416524453) (lf 12416524453)) (node (lf 106115557105825) (lf 107762474844186) (lf 106115557105825) (lf 106115557105825)) (lf 15369543845)) (node (node (lf 33537319477275) (lf 3424599) (lf 33537319477275) (lf 33537319477275)) (node (lf 103365905588388) (lf 12616957960) (lf 103365905588388) (lf 103365905588388)) (node (lf 1794253) (lf 114360215797796) (lf 1794253) (lf 1794253)) (lf 2007219)) (node (node (lf 88521223397525) (lf 3416479) (lf 88521223397525) (lf 88521223397525)) (node (lf 62126769446953) (lf 103363488743436) (lf 62126769446953) (lf 62126769446953)) (node (lf 1966289) (lf 14764851292) (lf 1966289) (lf 1966289)) (lf 2089087))) (node (node (node (lf 13691486349) (lf 3178773) (lf 13691486349) (lf 13691486349)) (node (lf 1318945) (lf 1466376) (lf 1318945) (lf 1318945)) (node (lf 138001394393243) (lf 87970862596116) (lf 138001394393243) (lf 138001394393243)) (lf 1567305453124927516)) (node (node (lf 1269787) (lf 3350935) (lf 1269787) (lf 1269787)) (node (lf 1342130966965354530) (lf 13960110160) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 7121298999747529801888) (lf 96767761055776) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 16107995304)) (node (node (lf 51129237069837) (lf 3342685) (lf 51129237069837) (lf 51129237069837)) (node (lf 1433647) (lf 5903624713299868942348) (lf 1433647) (lf 1433647)) (node (lf 14027432077) (lf 114361021104176) (lf 14027432077) (lf 14027432077)) (lf 8121131061)) (node (node (lf 103914386186381) (lf 138549069316126) (lf 103914386186381) (lf 103914386186381)) (node (lf 1080969475564863656) (lf 120955675049996) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 1810629) (lf 3260675))) (node (node (node (lf 148439304486927) (lf 3162395) (lf 148439304486927) (lf 148439304486927)) (node (lf 303139) (lf 12013699092) (lf 303139) (lf 303139)) (node (lf 68723570860085) (lf 114359142055956) (lf 68723570860085) (lf 68723570860085)) (lf 1786014)) (node (node (lf 10404369013426366930962) (lf 3342661) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 3288702989) (lf 114696) (lf 3288702989) (lf 3288702989)) (node (lf 178127595151426) (lf 8117450185926272122912) (lf 178127595151426) (lf 178127595151426)) (lf 110621361578709332567638062)) (node (node (lf 51129505521685) (lf 3424613) (lf 51129505521685) (lf 51129505521685)) (node (lf 7449468943) (lf 7674539165976971395084) (lf 7449468943) (lf 7449468943)) (node (lf 5436465167) (lf 114361826410556) (lf 5436465167) (lf 5436465167)) (lf 991351)) (node (node (lf 121506840682637) (lf 95669054717996) (lf 121506840682637) (lf 121506840682637)) (node (lf 33538661720085) (lf 10737680398) (lf 33538661720085) (lf 33538661720085)) (lf 16443285653) (lf 3227913)))))
set_option maxRecDepth 524288 in
private def p9520 : Prog := (q (q (ReplayFast.packedGroup 6 0xdc14d815f001601240388299002a004200fc29b02be03f4137804103160a6404482b9003e083c10281e3008f05f414f402d81fa03ec147400b8536002c06c802d0016011c05f8298808f002c073802d0212038407d828304fe034c08c80d1014203e414640358156028a016c297006a0aac01a800b020e039c05980ab01ce0424070802d053500d600580e70212038401a800b01ce04240838137008e036414d404781fa03ec1418285050e046c1584035810a00d418a82a7028a0ae201ac10702fa00d2016c0d904f1002e15682a70536002c016804d002200b4045820302be0e1200ac015040500b6151800b02be077c023802d0405011e0248010802b083400f808907720a8a005c00b02be0054016c20d01fa0eea00ac015001608340af8109020e008406f82a4801701e414c801503f6085c11582510016077c151400b8092011c150829500e601dc14e82af0016050c1598249055203fc01640478546068c02480fd032e0614023808901310516084810700720ad40a2829680f30a6400a8079054500561e18299021200dc04a808b05720f1414f81d1039e03f407d827504e6005415881ed023e09da1e2c15f03610f0e0848037012a022c07e829904ea044c00d82b0814b032405243b981fa0ee20efc19103bd0f0606f80c503a90efe062838a87770eec00f43bd811206140cf428f81fe044c147407980f2062a1ddc0890773064402341b1804a00ea0c5c18b03bd045e08b8074816302c40d8421f843e08a2052c0ad014906de05681c9035e06da1dbc1c90675092e0e481f4816f0304089809f049500560658014807b07bc0ce4039853e042a000c039007a00040a580b683330664030806d068d066619e806306c1048e0cc811103d2048a078c13301e103de06380f6814b03ec05240f7826203da19dc131067504a6094819c8587018c02d82c2873f06440cf40f7815a072407b4389811e067a152c2a5021507561c4801282cb07540b241db8112067a0d8c1b103b606da0d8c1b1036d07c60f881f2827f061c09f41e586f60794114437b830e01540cb4269837609a219dc1eb03e90c5606680158102005203ac0750089036e0e281bb01b506f60c38051032d056e0ad837a81b7036c0de4313862a01b40348312862b0cec033831484bf0e7c0b241df81fa01120a3c1df002100ee028803a807f061c01f4005800a051a00dc15b0035095e02a825e8107056c041408582b60212125c1bb016d082e12b820b03c508e61168156828b068c0a1805f028a080400541e180960e4a037c19100dd003611c823f03c20834100824b00420034075816482df072c0b743b580a6015417b43b382be0de20a4c161029106fe0e98010810b02140df437b80f20072081c09f06f502be08180af0149089e0d18166837f033400e415780be0262087c15702d504160878104829300841098259037d051e0a38003029200fc089822703f202da1d8c07d0196005201fc11300b200fa09ec143027905560aa816a875f071c0b743ad831206721d5c15d038a05921d4c08b00710e9e0a1800a874b057c01043a382be008a00dc0850196006a1c3c025030e097c015811f033508a60c3838683cb08a412b41df83be059a0f1c069002107560f2813c80af015c008417f83aa078a092c0c90039010e09280428107020c00e417582fe05d21d0c063002100ce019810a849b04d4047809c842b085412640a3813e028a1cfc1df00250e760c3824084d309a40fb439b831e054200bc15b00f2005a092c12500890e660de825904250e5e045801e800f058c003421d843a095a01dc18701160e0c01d40318062042a1cac089003d0e4e012802886f3007c1bc801084db06ec04f826c872306ec120438f817e004a037c08f00dd0e36061838b8026074e101820d04b905c60b8818f03a50e26101820d004109760b0825c86fb05841be417382e605ec0e9413f827e0e1e012805500750e16106801e8707058c108801e827f0e0c09f40b5813e02d21bfc20f004109be0ac801680df01bc021426d81be02d2135c187007905d60ba81d284d309640de425f830e0e1212ec0df0041091605e837e827b04e409e413f827204fa11bc26904bd08a611b8228843b08dc10e4215846e0852120c26d048108be136822e848709bc12e414d84860532120c241029907de122814c800f07dc00342658112098e0c4819e84b3096413141fd83fa002a03fc15b00fd080611b8200844309b4110420584da081210fc21f005209ac10b421984da086210dc26504350e16012803e8707087c1358238849f09a4127426181ce038c06c827e841708dc105422d84c208b2129c26d04a509260ac823b835e0502112c191008501fe03f80168203013411a80250201058e1308224828b093412b8163028a065a11ac05b002107fe0ac801c83cb043412441df841608dc12641d784ca07fa086c26d0475040601d8377040503e607c81d703be04340f28101046a099a1c0c129012908d6137823486970d2c1bfc0c305d5041607d810480f701ec00b423d826604b408541e184ca08f20c1c1e1030500660ac80188467032400c41f983f208ca118c26d04610df606e802086e70dcc118437b8376036c05a437984060836135820c86ef09ac10f437584420dce136820e86e305640a040b18162042a0f1c1df03c5) (ReplayFast.packedGroup 6 0xd60818094802305dc187817700320dbc0648019017603841a84007800e0014084801106d200d401f83b7061100fe01a8367007e070c19d403f8376037c0a481ef075900d6178830b006a028c1a0806104ca0eca01ac33f06b6018403283b280230424002800701220d9a003c005000e05dc1874007800a05dc008815f00a2001a008c36f002205dc17b4011871a0d42003c0a306de0bdc1e0830e800b00141aa800500220164003803505d60c0c0838203041a0cdc1cb8328806b01641758303066e018c09e83b2800f057c0754005807e001c0024009832a0b0c03482c0800b0b4c004815d000a03f4080811b05920afc16381b105890016004815902ba00d405182c70476001201ac0090212010a002c0050595002608482bd001201440ae82bf021a0b2a004c17d006a007c00482c9058a0b1c15f808b00d500d60be8195019a01740438047059100260be819500ba021c02382ba800f00fc0038009002304240ac80b9008a05ca004c0590012004401a80a305fe068c0db80c501aa0a0201ac00900b200440ca8199037d004616a80a301da06dc174400980b2002416a815d05ce004401a822705c2091c1068395073d00460db82e90262070c07080bb01e6039409381f2801301640ae801105fe068c0318147038604c40db83010742081c0eb820903f206ec06180b501ae03d4054800880230654052820f040a0044083804901f50166084801e80a306bc05680c7014d001e01f8007006704240194007800e0c441a4815f05f2018c1bc808901160e7c19a4047834609c2003c159008e0064038807b076202ec06480a3066a0c8c0038352808f016402f80510346011c0af8397041e094c0de405f8692068c0de821d03c101660848043066901460be8316808f05f417d404583ce045a021c19102b2011c0b981e70339010606f81bb0322089402280890222010402f403f86d201b401f8042800b061c0dd80b7018207e400281f6807f04b41d8830b065e00fc0514033839200ca021c043068100fe0c3815d0376029410782210482000c01f4043821201b41b4804300a2065402c81a302ba0c2c197808b026e0262028c04303460574065807301020c2c19780b3030e022c028820f026e026c07782530256048a039c04306160c740ae81b1065d019604480f6808705041a081330386010c039830b014a084411681a3032a0c740ab808900c9010e09981c3069a0324092814f015a010c078c0e501e2042a0a0c0a1032a02c2099c15d044e091c10680a5061502c60e48065047a024c05881f480db01b417840f783920196081819f0216063409981f500620192019c103006501b6036836906160e341a6406d81ee0504178806d06d205741d08203041a018c18583b3072e02241cf832e827b02241cf406d828a028c036813d00210516017834282830bc41b4831d03c604f6101820d04ba0c2a075c15d060903a61078022816705841cb402d805a03a405980ea81d30a44074828a81d703ac1434137870a08aa083c05707420c9a024c107009205d2038c07104dd04b6038824c8037006c051411b819602040ff4001844208c4000411984ce05fa081c12d03e1040603b826e81f3030413640ef870609aa076c0c101c3037c081826c80d7061c080406583ba060201ac1a30069017e06f83a280bb01ac02f806100ca017416d40bf8416066a059c12b038603bc016406b8626017c16b806b05c9017e05f80b300be0bb205fc31305c5017e02f806505b100d60af803502cd019e1be80dd02c20e62029c1ab039a06b2007c0ed048a0ba2006c053058e0034029833102aa01a4007405b817e0382006c069001a003e00780f8801b019c051817700b6014c1948053065e0bf4006813c80b7016c029832703d604bc0fa81c302320cbc19a815d02c904660a1832e81a7005c069400d82be050c0064117831e0672086c0df01860752083c107001504261d7800a820f054c0b481c70015040e1b983a481fb01f41374075832201d207dc0fb0642016c1a340fb80c601a418b40f9876a0cca076c0bf069503860a1825e80b3038402c833f009e0cb2070c35b0656014419c405980ca016419240918312067c048803281a706240cf8381075903360c88388817b054c0b540b9873605ca059c06300b60c62055c0bd0205002e00582b68147028c1d7835e81470c1c051835d02ee028c1ae80ab06c202cc0a7815905de06640ed83b28167028c1ae80ab067a068c1b182b102fa05cc18d818f02a2079c06f81a1074a022411c82108157028c1ae82b1003f05ec00f40a581be0e92051c2cf011f050c0fe810d027900d601a824680f304d4125404d83a60e82024c193022d011e0c8815080830dcc05c4039841a091c1134035841a0e5a016c27d04f603b413c401f806602440b8819e800f027c0898025000a001c12b401d82860eac10a837c802b02fc1c5400b852e002c15a8015047e08041d34015801604f415a400b808e0a5c0bb82b90536005415680d902be0084107820504a60864110822f03c60a640ac8141034e002c024806b003a0ac405d80cd006a0aaa005c00b01fa007c1c982a3011e010200fc07100fa0a8c1c382b0802b05dc15c8109020e007c01c800b002a0a8c016829903c6081c10d803780aa0e4a016c3b1014a0ac401682aa803f00bc0054015803e)) (q (ReplayFast.packedGroup 5 0x3c018804100aa00940138187012e007c014821704360ddc12a825704520dec0cd808d023a047c019825b049e067c0c1814f052608cc082401f8016003c018804100aa00940c3801f02c204e404b808903ca08a409f822302c60ddc10d814d04a200ac0dc819b03b203fc019825b046e06a2018c055004a01f4097809d0112087a00fc00f000900560078005001604e40b080dd06fa083c10982590722052c0c2803d0381003e087800d02de003c175800d06fa083c10c80cd05c200bc01b82dc801f003417c400b801e02f4007800b003d003e00682f1021e003a006c015001a00c40bc80188063055400ac03100960ebc00a4031801a012402683210572072c018814f02d9013600880498096013c0b78049009a0072024c04b00de0124004404f801a05bc00c4031833e04a4018404983a6015a006c3af0019011e12e8004801b0034002801d03a608d2006c04b075e0034023801103c6080c106837d0025011e006804b02c20ebc03c801103d201a41bc83bd0091005600a8012801b012c0b080cd04c60034023404b875e0012024c069017d011e04483788087009402583a880470dd40114001809e0002002c00506d90106002835e807f001417a4039800a0bca01ac00505bd00ce00281a4805b00141a7401d800a0d1200cc005063d004e0028356802300141b5400f800a0d92004c0050661001e18680058012003c0ac823b000e0014004800f06e2039c07181b3036a09bc00c802d0242033a007c007000a00240078011014206bc07380e301b20a24029824302320a32008c2d5071e082412c831102ba036a007c007000a039c00780d104c2039c00782d50602004c10481f901560c42004c00706d2001c1858005038a06ec0334007811e0b4c008800901a6004400382970121004600382d1000e004415f81c502ba007406682c900720df200ec00700220afc06e81c502ba04e4163818704d1004600880470011004600382bf007e002400880cb021200d403b839f0126042c02080af013e0b2a003c007028605740e281648013007415e8009003a005415f401d800e00740e2815d00b60b52004c03f00220edc019803f000e0424168804900860e7c04482bd00120ecc15f4049857a041c101820d05920afc0af8397058d010e03a8115006100fe01f8043008f00cc06940018226022c000820f072d00fe0848005002200fc021813b039202c408180c9015a03c2022c1910339010e051800705a60af41df82be807f001401ac0330022042409d81c9006a03da019c03300230b34003c08f000b00140038354800b05dc0028359000f001c002801100fe034a008c01106cd) (q (ReplayFast.packedGroup 3 0xe4000800300220014023820f046202ac07c801b00250006005800f002a00740068039000600440428041000a058406f80010106056c00c80090226022c01180428003003c0058005002a0074006803900060044042804102c202ec000801700110056007800d0072000c03f8010801f043c001800d02aa0bda005c00d05d2043c0164003875e002c00e800502c2037c010821304b206ec0e081ef008a00140b080090076000c045839d01d1002e006800f002a002c06680348017003c00a800b001a00fc0b0813901be06ec1ce837e802b005400f800f0025007e00f812d001e002200fc01f001e00bc00c401f826a) (ReplayFast.packedGroup 0 0xebc00383af001a))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9520 : (runProg 5 (evenMask 217) (s9520,get4 s9520 0) p9520).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  intro h2 h8 h21 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u35 := (R u99 Z1765 99)
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u97 := (R u101 (R u99 (R u65 Z1698 65) 99) 101)
  have u115 := (R (R (R (R u99 (R Z1812 u97 97) 99) u100 100) u103 103) u107 107)
  have u67 := (R (R (R (R u99 (R Z1813 u97 97) 99) u100 100) u103 103) u107 107)
  have u106 := (R (R (R u108 (R (R Z2270 u100 100) u107 107) 108) u112 112) u124 124)
  have u76 := (R (R (R u108 (R (R Z2274 u100 100) u107 107) 108) u112 112) u124 124)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u116 (R u115 (R u99 Z2623 99) 115) 116)
  have u119 := (R u116 (R u115 (R u99 Z2626 99) 115) 116)
  have u83 := (R u116 (R u115 (R u99 Z2630 99) 115) 116)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u66 := (R u67 (R u65 Z19 65) 67)
  have u69 := (R u67 (R u65 Z24 65) 67)
  have u73 := (R u67 (R u65 Z25 65) 67)
  have u81 := (R u67 (R u65 Z26 65) 67)
  have u3 := (R u67 Z88 67)
  have u68 := (R u99 (R u67 (R u65 Z118 65) 67) 99)
  have u71 := (R u99 (R u67 (R u65 Z127 65) 67) 99)
  have u75 := (R u99 (R u67 (R u65 Z129 65) 67) 99)
  have u12 := (R u76 Z565 76)
  have u42 := (R u106 Z2117 106)
  have good : Claims4 f s9520 := ⟨⟨⟨⟨⟨(R u1 Z15 1),Z3359,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z714,(R (R (R Z4806 u8 8) u72 72) u112 112),Z714,Z714⟩,⟨Z1329,(R (R (R Z7092 u54 54) u71 71) u118 118),Z1329,Z1329⟩,(R u106 Z2168 106)⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z3443,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨Z883,Z6270,Z883,Z883⟩,⟨Z1540,(R (R Z7280 u54 54) u118 118),Z1540,Z1540⟩,(R u111 (R (R Z2434 u103 103) u107 107) 111)⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z3663,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 Z1100 21),(R Z6749 u68 68),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R Z7450 u54 54) u118 118),(R (R (R Z1761 u66 66) u97 97) u100 100),(R (R (R Z1761 u66 66) u97 97) u100 100)⟩,(R Z2832 u51 51)⟩,⟨⟨Z685,Z3823,Z685,Z685⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R Z6929 u54 54) u118 118),(R (R (R Z1195 u71 71) u83 83) u85 85),(R (R (R Z1195 u71 71) u83 83) u85 85)⟩,⟨(R u37 Z1974 37),(R (R Z7720 u54 54) u118 118),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨⟨(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),Z3378,(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z162 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z724,(R (R Z4820 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1383 91),(R Z7131 u71 71),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u111 (R u101 Z2304 101) 111)⟩,⟨⟨(R (R (R Z481 u2 2) u12 12) u42 42),Z3449,(R (R (R Z481 u2 2) u12 12) u42 42),(R (R (R Z481 u2 2) u12 12) u42 42)⟩,⟨Z989,Z6378,Z989,Z989⟩,⟨(R u91 Z1598 91),(R (R Z7340 u54 54) u118 118),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R (R Z2563 u52 52) u54 54)⟩,⟨⟨Z671,Z3690,Z671,Z671⟩,⟨Z1133,(R (R (R Z6790 u54 54) u68 68) u118 118),Z1133,Z1133⟩,⟨(R u37 Z1883 37),(R (R (R Z7486 u54 54) u118 118) u119 119),(R u37 Z1883 37),(R u37 Z1883 37)⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z689,Z3861,Z689,Z689⟩,⟨Z1206,(R (R Z6956 u54 54) u118 118),Z1206,Z1206⟩,⟨(R (R (R Z2058 u100 100) u103 103) u112 112),(R (R (R Z7766 u54 54) u118 118) u119 119),(R (R (R Z2058 u100 100) u103 103) u112 112),(R (R (R Z2058 u100 100) u103 103) u112 112)⟩,Z3158⟩⟩,⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),Z3386,(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u111 Z760 111),(R (R Z4855 u8 8) u72 72),(R u111 Z760 111),(R u111 Z760 111)⟩,⟨Z1447,(R (R (R (R Z7170 u54 54) u71 71) u118 118) u119 119),Z1447,Z1447⟩,(R u111 (R u101 Z2317 101) 111)⟩,⟨⟨(R u108 (R u76 Z607 76) 108),Z3519,(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R u116 Z1033 116),(R (R Z6522 u54 54) u118 118),(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨(R u128 Z1647 128),(R (R Z7374 u54 54) u118 118),(R u128 Z1647 128),(R u128 Z1647 128)⟩,(R (R Z2592 u113 113) u118 118)⟩,⟨⟨Z675,Z3742,Z675,Z675⟩,⟨(R (R Z1144 u85 85) u118 118),(R (R (R Z6871 u54 54) u68 68) u118 118),(R (R Z1144 u85 85) u118 118),(R (R Z1144 u85 85) u118 118)⟩,⟨(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R Z7554 u54 54) u118 118),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103)⟩,(R u121 Z2941 121)⟩,⟨⟨Z699,(R (R (R Z4761 u8 8) u72 72) u112 112),Z699,Z699⟩,⟨Z1249,(R (R Z6998 u54 54) u118 118),Z1249,Z1249⟩,(R u121 (R u106 Z2096 106) 121),(R u128 (R u111 Z3247 111) 128)⟩⟩,⟨⟨⟨(R (R (R Z296 u66 66) u69 69) u72 72),Z3413,(R (R (R Z296 u66 66) u69 69) u72 72),(R (R (R Z296 u66 66) u69 69) u72 72)⟩,⟨(R (R Z799 u8 8) u12 12),(R (R Z6090 u54 54) u118 118),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,⟨Z1500,Z7242,Z1500,Z1500⟩,(R Z2353 u38 38)⟩,⟨⟨(R Z639 u5 5),Z3632,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z6662 u54 54) u118 118),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7434,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u37 Z2712 37)⟩,⟨⟨Z681,Z3756,Z681,Z681⟩,⟨(R u21 Z1151 21),Z6906,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1938 101),(R (R Z7675 u54 54) u118 118),(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z706,(R (R Z4785 u8 8) u72 72),Z706,Z706⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R (R Z7034 u54 54) u118 118) u119 119),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,(R u108 (R u106 Z2156 106) 108),Z3326⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3372,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z715,(R (R Z4813 u8 8) u72 72),Z715,Z715⟩,⟨Z1344,(R (R (R Z7115 u54 54) u71 71) u118 118),Z1344,Z1344⟩,(R (R (R Z2195 u35 35) u44 44) u47 47)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3445,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R Z906 u2 2),(R (R Z6282 u54 54) u118 118),(R Z906 u2 2),(R Z906 u2 2)⟩,⟨Z1550,(R (R (R Z7290 u54 54) u118 118) u119 119),Z1550,Z1550⟩,Z2450⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z3666,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u21 Z1101 21),(R Z6758 u68 68),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1831,(R Z7451 u119 119),Z1831,Z1831⟩,Z2859⟩,⟨⟨Z686,Z3824,Z686,Z686⟩,⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),Z6935,(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R (R Z7730 u54 54) u118 118) u119 119),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),Z3380,(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12),(R (R (R (R Z163 u2 2) u3 3) u8 8) u12 12)⟩,⟨Z726,(R (R Z4822 u8 8) u72 72),Z726,Z726⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R (R (R Z7134 u54 54) u71 71) u118 118),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123)⟩,(R u101 Z2311 101)⟩,⟨⟨(R (R Z484 u2 2) u42 42),Z3469,(R (R Z484 u2 2) u42 42),(R (R Z484 u2 2) u42 42)⟩,⟨Z1001,(R (R Z6390 u54 54) u118 118),Z1001,Z1001⟩,⟨Z1606,Z7343,Z1606,Z1606⟩,(R (R Z2564 u52 52) u54 54)⟩,⟨⟨Z672,Z3691,Z672,Z672⟩,⟨Z1135,(R (R (R Z6803 u54 54) u68 68) u118 118),Z1135,Z1135⟩,⟨(R u37 Z1885 37),(R (R Z7509 u54 54) u118 118),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u116 Z2904 116)⟩,⟨⟨Z690,Z3866,Z690,Z690⟩,⟨Z1208,(R (R Z6979 u54 54) u118 118),Z1208,Z1208⟩,⟨(R (R (R (R Z2059 u72 72) u100 100) u103 103) u112 112),(R (R Z7805 u54 54) u118 118),(R (R (R (R Z2059 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2059 u72 72) u100 100) u103 103) u112 112)⟩,(R u128 Z3200 128)⟩⟩,⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),Z3388,(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,⟨(R u111 Z766 111),(R Z5600 u107 107),(R u111 Z766 111),(R u111 Z766 111)⟩,⟨(R u21 Z1455 21),Z7191,(R u21 Z1455 21),(R u21 Z1455 21)⟩,(R u101 Z2322 101)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),Z3524,(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨(R (R Z1036 u68 68) u83 83),Z6546,(R (R Z1036 u68 68) u83 83),(R (R Z1036 u68 68) u83 83)⟩,⟨(R u128 Z1650 128),(R (R Z7385 u54 54) u118 118),(R u128 Z1650 128),(R u128 Z1650 128)⟩,(R u116 (R u115 Z2674 115) 116)⟩,⟨⟨Z676,Z3743,Z676,Z676⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R (R (R Z6881 u54 54) u68 68) u118 118) u119 119),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u101 Z1932 101),(R (R (R Z7564 u54 54) u118 118) u119 119),(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩,⟨⟨Z702,(R (R Z4771 u8 8) u72 72),Z702,Z702⟩,⟨(R Z1251 u72 72),(R (R Z7013 u54 54) u118 118),(R Z1251 u72 72),(R Z1251 u72 72)⟩,(R u108 (R u106 Z2145 106) 108),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),Z3415,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z801 u8 8),(R (R (R Z6158 u54 54) u71 71) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1501,(R (R Z7245 u54 54) u118 118),Z1501,Z1501⟩,(R (R Z2354 u38 38) u42 42)⟩,⟨⟨(R Z640 u5 5),Z3633,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1095,(R Z6716 u68 68),Z1095,Z1095⟩,⟨Z1712,Z7438,Z1712,Z1712⟩,(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨Z682,Z3760,Z682,Z682⟩,⟨(R u21 Z1152 21),Z6911,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1940 101),Z7691,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z708,(R (R Z4788 u8 8) u72 72),Z708,Z708⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R (R Z7050 u54 54) u71 71) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u108 (R u106 Z2157 106) 108),Z3351⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3373,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z717,(R (R Z4814 u8 8) u72 72),Z717,Z717⟩,⟨Z1354,(R (R Z7116 u71 71) u119 119),Z1354,Z1354⟩,Z2276⟩,⟨⟨(R u1 Z411 1),Z3446,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R (R Z930 u66 66) u81 81),(R Z6286 u119 119),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u91 Z1591 91),Z7297,(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R (R (R Z2460 u44 44) u47 47) u64 64)⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z3668,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u21 Z1103 21),(R (R (R Z6761 u54 54) u68 68) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u37 Z1879 37),(R (R Z7465 u54 54) u118 118),(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2869⟩,⟨⟨Z687,Z3854,Z687,Z687⟩,⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),Z6940,(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7745 u54 54) u118 118),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3382,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨Z735,(R (R (R Z4823 u8 8) u72 72) u124 124),Z735,Z735⟩,⟨(R u27 Z1398 27),(R (R (R Z7149 u54 54) u71 71) u118 118),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u111 (R u101 Z2313 101) 111)⟩,⟨⟨(R (R (R Z485 u2 2) u12 12) u42 42),Z3472,(R (R (R Z485 u2 2) u12 12) u42 42),(R (R (R Z485 u2 2) u12 12) u42 42)⟩,⟨(R u116 Z1028 116),(R (R Z6482 u54 54) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨(R u128 Z1641 128),Z7356,(R u128 Z1641 128),(R u128 Z1641 128)⟩,(R (R Z2567 u52 52) u54 54)⟩,⟨⟨Z673,Z3696,Z673,Z673⟩,⟨Z1138,(R (R (R Z6826 u54 54) u68 68) u118 118),Z1138,Z1138⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7528 u54 54) u118 118),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R u57 Z2916 57)⟩,⟨⟨Z691,Z3868,Z691,Z691⟩,⟨Z1210,Z6986,Z1210,Z1210⟩,⟨(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z7815 u54 54) u118 118) u119 119),(R (R (R Z2061 u72 72) u103 103) u112 112),(R (R (R Z2061 u72 72) u103 103) u112 112)⟩,(R Z3209 u118 118)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u69 69) u72 72),Z3390,(R (R (R Z294 u66 66) u69 69) u72 72),(R (R (R Z294 u66 66) u69 69) u72 72)⟩,⟨(R (R Z771 u71 71) u75 75),(R Z6006 u68 68),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,⟨Z1476,Z7196,Z1476,Z1476⟩,Z2329⟩,⟨⟨(R u76 (R (R Z612 u68 68) u75 75) 76),Z3564,(R u76 (R (R Z612 u68 68) u75 75) 76),(R u76 (R (R Z612 u68 68) u75 75) 76)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z6558 u54 54) u118 118),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u128 Z1652 128),(R (R (R Z7395 u54 54) u118 118) u119 119),(R u128 Z1652 128),(R u128 Z1652 128)⟩,(R u116 (R u115 Z2677 115) 116)⟩,⟨⟨Z678,Z3745,Z678,Z678⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R (R Z6898 u54 54) u71 71) u118 118),(R (R Z1146 u85 85) u118 118),(R (R Z1146 u85 85) u118 118)⟩,⟨(R u101 Z1933 101),(R (R Z7649 u54 54) u118 118),(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z703,(R (R Z4772 u8 8) u72 72),Z703,Z703⟩,⟨(R Z1252 u72 72),(R Z7014 u119 119),(R Z1252 u72 72),(R Z1252 u72 72)⟩,(R u106 Z2152 106),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z3420,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨(R (R Z827 u72 72) u112 112),Z6210,(R (R Z827 u72 72) u112 112),(R (R Z827 u72 72) u112 112)⟩,⟨Z1504,(R (R Z7254 u54 54) u118 118),Z1504,Z1504⟩,(R (R u111 (R (R Z2429 u103 103) u107 107) 111) u112 112)⟩,⟨⟨(R Z642 u5 5),Z3635,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u21 Z1096 21),(R (R (R Z6728 u54 54) u68 68) u118 118),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R Z7441 u54 54) u118 118),(R (R (R Z1734 u2 2) u38 38) u42 42),(R (R (R Z1734 u2 2) u38 38) u42 42)⟩,(R Z2829 u51 51)⟩,⟨⟨Z683,Z3776,Z683,Z683⟩,⟨Z1158,(R (R Z6914 u54 54) u118 118),Z1158,Z1158⟩,⟨(R u37 Z1961 37),(R (R Z7694 u54 54) u118 118),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨Z711,(R (R Z4795 u8 8) u72 72),Z711,Z711⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7065 u54 54) u71 71) u118 118),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,(R u108 (R u106 Z2158 106) 108),Z3352⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3375,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z723,(R (R Z4815 u8 8) u72 72),Z723,Z723⟩,⟨(R u91 Z1378 91),(R (R (R Z7125 u54 54) u71 71) u118 118),(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R u37 Z2285 37)⟩,⟨⟨Z459,Z3447,Z459,Z459⟩,⟨(R (R Z932 u66 66) u81 81),(R (R Z6338 u54 54) u118 118),(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,⟨(R u91 Z1597 91),(R (R Z7304 u54 54) u118 118),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z2541⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z3689,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨Z1132,(R (R (R Z6776 u54 54) u68 68) u118 118),Z1132,Z1132⟩,⟨(R u37 Z1882 37),(R (R Z7476 u54 54) u118 118),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨Z688,Z3859,Z688,Z688⟩,⟨Z1201,(R (R Z6943 u54 54) u118 118),Z1201,Z1201⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7756 u54 54) u118 118),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3142 121)⟩⟩,⟨⟨⟨Z247,Z3384,Z247,Z247⟩,⟨(R u111 Z754 111),(R (R Z4826 u8 8) u72 72),(R u111 Z754 111),(R u111 Z754 111)⟩,⟨(R u91 (R u76 Z1423 76) 91),(R (R (R Z7160 u54 54) u71 71) u118 118),(R u91 (R u76 Z1423 76) 91),(R u91 (R u76 Z1423 76) 91)⟩,(R u111 (R u101 Z2316 101) 111)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z3489,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R u116 Z1030 116),Z6510,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1646,(R (R Z7359 u54 54) u118 118),Z1646,Z1646⟩,(R u116 Z2583 116)⟩,⟨⟨Z674,Z3719,Z674,Z674⟩,⟨(R (R Z1143 u85 85) u118 118),(R (R (R Z6836 u54 54) u68 68) u118 118),(R (R Z1143 u85 85) u118 118),(R (R Z1143 u85 85) u118 118)⟩,⟨(R u101 Z1891 101),(R (R Z7543 u54 54) u118 118),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2934 121)⟩,⟨⟨Z698,Z3875,Z698,Z698⟩,⟨Z1219,(R (R Z6989 u54 54) u118 118),Z1219,Z1219⟩,⟨(R (R (R (R Z2062 u72 72) u100 100) u103 103) u112 112),(R (R (R Z7840 u54 54) u118 118) u119 119),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u112 112),(R (R (R (R Z2062 u72 72) u100 100) u103 103) u112 112)⟩,Z3211⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u69 69) u72 72),Z3412,(R (R (R Z295 u66 66) u69 69) u72 72),(R (R (R Z295 u66 66) u69 69) u72 72)⟩,⟨Z777,(R (R (R Z6018 u54 54) u68 68) u118 118),Z777,Z777⟩,⟨Z1483,(R (R Z7199 u54 54) u118 118),Z1483,Z1483⟩,(R (R Z2351 u38 38) u42 42)⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z6618 u54 54) u118 118),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨Z1653,(R (R Z7431 u54 54) u118 118),Z1653,Z1653⟩,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨Z680,Z3749,Z680,Z680⟩,⟨Z1148,Z6902,Z1148,Z1148⟩,⟨(R u101 Z1935 101),(R (R Z7664 u54 54) u118 118),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z705,(R (R Z4782 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1253 u72 72),(R (R Z7024 u54 54) u118 118),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u108 (R u106 Z2154 106) 108),Z3323⟩⟩,⟨⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z3441,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R Z6222 u54 54) u118 118),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1507,(R (R Z7269 u54 54) u118 118),Z1507,Z1507⟩,(R (R u111 (R (R Z2430 u103 103) u107 107) 111) u112 112)⟩,⟨⟨(R Z643 u5 5),Z3641,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u21 Z1098 21),(R (R (R (R Z6745 u54 54) u68 68) u71 71) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R (R (R Z1737 u2 2) u38 38) u42 42),Z7447,(R (R (R Z1737 u2 2) u38 38) u42 42),(R (R (R Z1737 u2 2) u38 38) u42 42)⟩,Z2830⟩,⟨⟨Z684,Z3778,Z684,Z684⟩,⟨(R u21 Z1164 21),Z6924,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1962 37),(R (R Z7709 u54 54) u118 118),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z712,(R (R Z4799 u8 8) u72 72),Z712,Z712⟩,⟨Z1324,(R (R (R Z7079 u54 54) u71 71) u118 118),Z1324,Z1324⟩,(R u106 Z2163 106),Z3353⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9520 ok9520)
