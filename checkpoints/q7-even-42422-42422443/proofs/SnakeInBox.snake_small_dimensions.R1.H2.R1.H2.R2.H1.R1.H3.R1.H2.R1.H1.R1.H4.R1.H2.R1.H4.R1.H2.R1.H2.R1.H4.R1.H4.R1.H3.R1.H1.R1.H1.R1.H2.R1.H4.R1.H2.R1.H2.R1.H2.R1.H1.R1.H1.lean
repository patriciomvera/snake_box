import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1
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
private def s42163 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3178801) (lf 1062934181703188506) (lf 57349)) (node (lf 1384489) (lf 1144024269602144328) (lf 1384489) (lf 1384489)) (node (lf 1794243) (lf 9150620980841263448104) (lf 1794243) (lf 1794243)) (node (lf 139104127393965) (lf 12013060156) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379382255801213173892) (lf 3293533) (lf 999895880608383024) (lf 7379382255801213173892)) (node (lf 97318524526737) (lf 98967590404148) (lf 97318524526737) (lf 97318524526737)) (node (lf 15101239497) (lf 8265042170506912530496) (lf 15101239497) (lf 15101239497)) (node (lf 8121131061) (lf 135805524607056) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838659603) (lf 117660831580246) (lf 999920069864292422) (lf 5838659603)) (node (lf 3825639465) (lf 1117024659184746520) (lf 3825639465) (lf 3825639465)) (node (lf 53332690001951) (lf 98415417982984) (lf 53332690001951) (lf 53332690001951)) (node (lf 114852675792889672658419772) (lf 74771488866312) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 14966841503) (lf 107214062059566) (lf 14966841503) (lf 14966841503)) (node (lf 12819226783) (lf 9371954881531346681884) (lf 12819226783) (lf 12819226783)) (node (lf 134156258156770) (lf 806241100657721370) (lf 134156258156770) (lf 134156258156770)) (node (lf 141303956250849) (lf 1152998479011217420) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 1597575) (lf 3522871) (lf 90164651589668) (lf 1597575)) (node (lf 101716168319113) (lf 1026943873429831776) (lf 101716168319113) (lf 101716168319113)) (node (lf 1827023) (lf 1008911881190768704) (lf 1827023) (lf 1827023)) (node (lf 132507192058063) (lf 140746078781491) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 918828891648401540) (lf 3260781) (lf 129749620391996) (lf 918828891648401540)) (node (lf 132503030800529) (lf 900822189719748666) (lf 132503030800529) (lf 132503030800529)) (node (lf 1794139) (lf 9371909869724328706120) (lf 1794139) (lf 1794139)) (node (lf 9298276040562678857908) (lf 1071986465699643500) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893321) (lf 963877532842246168) (lf 1153043558988234832) (lf 10268893321)) (node (lf 12416524441) (lf 8486258964412544385052) (lf 12416524441) (lf 12416524441)) (node (lf 140202699579551) (lf 1071931485487259656) (lf 140202699579551) (lf 140202699579551)) (node (lf 1139548161054703836) (lf 1071931485487497224) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 1335331) (lf 1008913530592428078) (lf 1335331) (lf 1335331)) (node (lf 1153027620231119024) (lf 1144008873956327454) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 135255434215590) (lf 1112519960179884058) (lf 135255434215590) (lf 135255434215590)) (node (lf 3514795) (lf 1062926485121794060) (lf 3514795) (lf 3514795)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 1153011673150832676) (lf 11074117765)) (node (lf 130304007577741) (lf 138554572824700) (lf 130304007577741) (lf 130304007577741)) (node (lf 1744981) (lf 1135030262943416416) (lf 1744981) (lf 1744981)) (node (lf 141303419347121) (lf 129750358917188) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 11879456909) (lf 3408249) (lf 1071977664975962172) (lf 11879456909)) (node (lf 1466515) (lf 131954818285640) (lf 1466515) (lf 1466515)) (node (lf 14698569883) (lf 9372062992111659581512) (lf 14698569883) (lf 14698569883)) (node (lf 1153058410315284664) (lf 693629113969360904) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 120407194837147) (lf 1026927927893983260) (lf 120407194837147) (lf 120407194837147)) (node (lf 35738222026781) (lf 8264952078723155656732) (lf 35738222026781) (lf 35738222026781)) (node (lf 8657838173) (lf 76969840893964) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 693631313797922828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 99517413499043) (lf 1135014320561684532) (lf 99517413499043) (lf 99517413499043)) (node (lf 56630687899719) (lf 6862972514117985091624) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843262521384) (lf 1071946878650048548) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3391763) (lf 738675006653104154) (lf 3391763) (lf 3391763)))) (node (node (node (lf 40134926082057) (lf 3293521) (lf 990888681219260464) (lf 40134926082057)) (node (lf 131403519221927) (lf 963856091828633628) (lf 131403519221927) (lf 131403519221927)) (node (lf 52232641470535) (lf 8264979113515059462196) (lf 52232641470535) (lf 52232641470535)) (node (lf 2007267) (lf 129750358917190) (lf 2007267) (lf 2007267))) (node (node (lf 14295474323) (lf 3506559) (lf 130849266335812) (lf 14295474323)) (node (lf 1564857) (lf 1144039659342381156) (lf 1564857) (lf 1564857)) (node (lf 139103053766813) (lf 1135043461646352504) (lf 139103053766813) (lf 139103053766813)) (node (lf 17114816699) (lf 792708305234821128) (lf 17114816699) (lf 17114816699))) (node (node (lf 6241361933) (lf 1116999920575774750) (lf 6241361933) (lf 6241361933)) (node (lf 4362592303) (lf 8486403079600620503068) (lf 4362592303) (lf 4362592303)) (node (lf 15504007331) (lf 1112510063635562508) (lf 15504007331) (lf 15504007331)) (node (lf 141304359002361) (lf 792710504258076684) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 8412526040113556504708) (lf 1008913531800387648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 5436416009) (lf 8265006128515753967656) (lf 5436416009) (lf 5436416009)) (node (lf 1639378441399517284) (lf 990890336124108848) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3293473) (lf 1153006175592611866) (lf 3293473) (lf 3293473))))) (node (node (node (node (lf 286727) (lf 3309873) (lf 8781650062872800903194) (lf 286727)) (node (lf 26940786647049) (lf 1035944475614822484) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906611405) (lf 131953073684526) (lf 15906611405) (lf 15906611405)) (node (lf 9298240007368015970476) (lf 16576544828) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 7379454317793767399556) (lf 3277151) (lf 8191345257408394657840) (lf 7379454317793767399556)) (node (lf 132503030849705) (lf 123156846215264) (lf 132503030849705) (lf 132503030849705)) (node (lf 14295834777) (lf 9371846814931498893376) (lf 14295834777) (lf 14295834777)) (node (lf 7852564565) (lf 140746078945331) (lf 7852564565) (lf 7852564565))) (node (node (lf 10268893319) (lf 126456924602470) (lf 1062971565098647622) (lf 10268893319)) (node (lf 4362543129) (lf 7895918118056491204636) (lf 4362543129) (lf 4362543129)) (node (lf 52232909938719) (lf 74772159815688) (lf 52232909938719) (lf 52232909938719)) (node (lf 114852675792886373586534460) (lf 1062924286098440200) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 4362330137) (lf 109964250415176) (lf 4362330137) (lf 4362330137)) (node (lf 4362592305) (lf 9298185919634883772444) (lf 4362592305) (lf 4362592305)) (node (lf 1099008066820260004) (lf 98416626008090) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 9482770506747171700960) (lf 999876089398984716) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 873787397950718084) (lf 3195197) (lf 1071946878650122276) (lf 873787397950718084)) (node (lf 792726454291169416) (lf 1135030264486920288) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 1513262256791076936) (lf 1135012670757371968) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203773485287) (lf 4698177587) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 11745239175) (lf 3211631) (lf 120952453644348) (lf 11745239175)) (node (lf 8855234388183685070992) (lf 1135009370343440442) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 6241869851) (lf 9371954905720602493000) (lf 6241869851) (lf 6241869851)) (node (lf 974935) (lf 630578718649188360) (lf 974935) (lf 974935))) (node (node (lf 1253513) (lf 131954482806808) (lf 8707863122861712195676) (lf 1253513)) (node (lf 4228358203) (lf 810742501396086812) (lf 4228358203) (lf 4228358203)) (node (lf 9371954918371161129118) (lf 1153057303420731400) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 70927023595583) (lf 8781641045777941495816) (lf 70927023595583) (lf 70927023595583))) (node (node (lf 11208532131) (lf 1135014320159031342) (lf 11208532131) (lf 11208532131)) (node (lf 140750441873584) (lf 9371846796239801221150) (lf 140750441873584) (lf 140750441873584)) (node (lf 6913040457) (lf 135800692441124) (lf 6913040457) (lf 6913040457)) (node (lf 3178761) (lf 8707854071681992327180) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764803079) (lf 3227975) (lf 1071946878650286116) (lf 4764803079)) (node (lf 1062946280693858444) (lf 1144052856904466556) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531274456545771588) (lf 131956831780966) (lf 1531274456545771588) (lf 1531274456545771588)) (node (lf 140753663541424) (lf 135805658841156) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 1204243) (lf 3539321) (lf 1071986461069115452) (lf 1204243)) (node (lf 11363716797751741530148) (lf 131955623592020) (lf 11363716797751741530148) (lf 11363716797751741530148)) (node (lf 68725718605909) (lf 9150621006130030886998) (lf 68725718605909) (lf 68725718605909)) (node (lf 8389615707) (lf 8191047997842755108872) (lf 8389615707) (lf 8389615707))) (node (node (lf 981871590655615122) (lf 1135014318951071772) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 68723570860061) (lf 7379535384781250838556) (lf 68723570860061) (lf 68723570860061)) (node (lf 141302345490653) (lf 98415686483980) (lf 141302345490653) (lf 141302345490653)) (node (lf 70927023841401) (lf 8781343810401557757964) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 95119098552453) (lf 954870335869190202) (lf 95119098552453) (lf 95119098552453)) (node (lf 98531217785703672605851654) (lf 8412499016312405999656) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7449960547) (lf 98418102337584) (lf 7449960547) (lf 7449960547)) (node (lf 3490073) (lf 792718201510559770) (lf 3490073) (lf 3490073)))) (node (node (node (lf 9740205152083657170948) (lf 3424597) (lf 990888681219326000) (lf 9740205152083657170948)) (node (lf 16040452263) (lf 1116978479159509020) (lf 16040452263) (lf 16040452263)) (node (lf 12618104422856248573974) (lf 9298023803242437673012) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2023651) (lf 135805658841158) (lf 2023651) (lf 2023651))) (node (node (lf 14295474329) (lf 107212585435160) (lf 1071977664975962180) (lf 14295474329)) (node (lf 1564851) (lf 136355549151352) (lf 1564851) (lf 1564851)) (node (lf 123709890863261) (lf 98416626425882) (lf 123709890863261) (lf 123709890863261)) (node (lf 2072701) (lf 8117360100739585015816) (lf 2072701) (lf 2072701))) (node (node (lf 14832345243) (lf 878300894658461736) (lf 14832345243) (lf 14832345243)) (node (lf 4228341791) (lf 9371846795140289593372) (lf 4228341791) (lf 4228341791)) (node (lf 59930162520133) (lf 1062947927746248716) (lf 59930162520133) (lf 59930162520133)) (node (lf 141304358969585) (lf 8117360102938608271372) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 6912548903) (lf 1116999922857476160) (lf 6912548903) (lf 6912548903)) (node (lf 876623) (lf 8486403086197690269736) (lf 876623) (lf 876623)) (node (lf 200119438647396) (lf 1112511165563125808) (lf 200119438647396) (lf 200119438647396)) (node (lf 3309861) (lf 999883785980379162) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 548899) (lf 3424565) (lf 792723699068698660) (lf 548899)) (node (lf 3288670217) (lf 1144030866671910996) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 1008905284121002036) (lf 1695823) (lf 1695823)) (node (lf 69826438324327) (lf 122052099407923) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 17985404941) (lf 3228003) (lf 8781650074967428808752) (lf 17985404941)) (node (lf 106114751766697) (lf 1035923581471342638) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711950489) (lf 9150593972437638709312) (lf 16711950489) (lf 16711950489)) (node (lf 16712114405) (lf 1062970470351863900) (lf 16712114405) (lf 16712114405))) (node (node (lf 10671546503) (lf 139651064135806) (lf 1153051255569743942) (lf 10671546503)) (node (lf 8120639513) (lf 9371657643955939688476) (lf 8120639513) (lf 8120639513)) (node (lf 105785658228184424664121374) (lf 990866690986631176) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 141304224719085) (lf 990866690986786824) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 6509797401) (lf 126456924831846) (lf 6509797401) (lf 6509797401)) (node (lf 8657575997) (lf 1135039057962696732) (lf 8657575997) (lf 8657575997)) (node (lf 6913024071) (lf 84667764465690) (lf 6913024071) (lf 6913024071)) (node (lf 9482770504547611443392) (lf 76971183226892) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 990882084149559332) (lf 4630585349)) (node (lf 7181131823) (lf 1117018065000661092) (lf 7181131823) (lf 7181131823)) (node (lf 5839167571) (lf 1035937877001551944) (lf 5839167571) (lf 5839167571)) (node (lf 9372026984762366017710) (lf 16576544836) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 11745353863) (lf 3482023) (lf 140746078863420) (lf 11745353863)) (node (lf 1466419) (lf 1035933477075992640) (lf 1466419) (lf 1466419)) (node (lf 8255135771) (lf 9298185943824139583560) (lf 8255135771) (lf 8255135771)) (node (lf 2023639) (lf 8117197971152999383048) (lf 2023639) (lf 2023639))) (node (node (lf 32437673631771) (lf 878288799225069596) (lf 32437673631771) (lf 32437673631771)) (node (lf 8254873627) (lf 954857689472204828) (lf 8254873627) (lf 8254873627)) (node (lf 53332690051153) (lf 738667308125552652) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358985951) (lf 8781713103371979554824) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 55528088969251) (lf 900827139937992756) (lf 55528088969251) (lf 55528088969251)) (node (lf 811075) (lf 783720904437121064) (lf 811075) (lf 811075)) (node (lf 6912811049) (lf 98417297195044) (lf 6912811049) (lf 6912811049)) (node (lf 3293449) (lf 8781650055176219508748) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1122439) (lf 3244363) (lf 8781641061171104284708) (lf 1122439)) (node (lf 1433647) (lf 131951597060120) (lf 1433647) (lf 1433647)) (node (lf 14832804051) (lf 1144050656337707128) (lf 14832804051) (lf 14832804051)) (node (lf 958547) (lf 12013142086) (lf 958547) (lf 958547))) (node (node (lf 1237139) (lf 3391869) (lf 120952453644356) (lf 1237139)) (node (lf 516153) (lf 1035951069262037088) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 1144046261780856928) (lf 68725718556701) (lf 68725718556701)) (node (lf 8255266875) (lf 738665109706276872) (lf 8255266875) (lf 8255266875))) (node (node (lf 1286173) (lf 878300893987373086) (lf 1286173) (lf 1286173)) (node (lf 68723570810909) (lf 8265006121918684200988) (lf 68723570810909) (lf 68723570810909)) (node (lf 6913040483) (lf 135799081844748) (lf 6913040483) (lf 6913040483)) (node (lf 70927023808577) (lf 738667309266403340) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 125905424130181) (lf 1035935129162006586) (lf 125905424130181) (lf 125905424130181)) (node (lf 4899528773) (lf 6862999535715749363752) (lf 4899528773) (lf 4899528773)) (node (lf 1007723) (lf 135801497747504) (lf 1007723) (lf 1007723)) (node (lf 3244315) (lf 8781442897289941483546) (lf 3244315) (lf 3244315)))) (node (node (node (lf 110511187370119) (lf 3408215) (lf 1153018270220582960) (lf 110511187370119)) (node (lf 35737416622121) (lf 94569275457576) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430150857) (lf 8412580091001303466042) (lf 14430150857) (lf 14430150857)) (node (lf 2056371) (lf 120954265763920) (lf 2056371) (lf 2056371))) (node (node (lf 810733705035399300) (lf 13087637648) (lf 1071986461069115460) (lf 810733705035399300)) (node (lf 1564823) (lf 6420223625954293252120) (lf 1564823) (lf 1564823)) (node (lf 8265136760400524181660) (lf 806221308240166920) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 68727731888189) (lf 74771354583048) (lf 68727731888189) (lf 68727731888189))) (node (node (lf 1302559) (lf 963877533915988008) (lf 1302559) (lf 1302559)) (node (lf 8523341855) (lf 8265105201110486532124) (lf 8523341855) (lf 8523341855)) (node (lf 7315693605) (lf 1071955127001006092) (lf 7315693605) (lf 7315693605)) (node (lf 141304358904001) (lf 9445525676248111906828) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 11342766215) (lf 963880284506996808) (lf 11342766215) (lf 11342766215)) (node (lf 1486246157188972610) (lf 9371846801737359360040) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057823949) (lf 1153018270220443696) (lf 132507057823949) (lf 132507057823949)) (node (lf 3162411) (lf 84667764621338) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1335429) (lf 3359031) (lf 8707655926492527198244) (lf 1335429)) (node (lf 92919941079177) (lf 131955758227542) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 1008908582655885370) (lf 6375989319) (lf 6375989319)) (node (lf 13503584176538449985582) (lf 129750358917180) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112711552868493) (lf 3309929) (lf 4698177596) (lf 112711552868493)) (node (lf 132504104607917) (lf 900818891184865332) (lf 132504104607917) (lf 132504104607917)) (node (lf 1117015867253227672) (lf 1117024661869101120) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980549845) (lf 1153042462899437660) (lf 16980549845) (lf 16980549845))) (node (node (lf 1253401) (lf 878300893584719896) (lf 1071977664975962192) (lf 1253401)) (node (lf 16711622837) (lf 7822176177757792567324) (lf 16711622837) (lf 16711622837)) (node (lf 123710025162911) (lf 999897532694511624) (lf 123710025162911) (lf 123710025162911)) (node (lf 9445872513900345131228) (lf 1152996279988043784) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 1297089471254331416) (lf 139651064365182) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 96718788228421268288241712) (lf 864785697058848798) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 61029808365639) (lf 999897533902471194) (lf 61029808365639) (lf 61029808365639)) (node (lf 3227907) (lf 1071933684510670860) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3178821) (lf 990882084149575716) (lf 9463472261)) (node (lf 163834346553378) (lf 1117019164512288870) (lf 163834346553378) (lf 163834346553378)) (node (lf 14698586323) (lf 1008923975818674262) (lf 14698586323) (lf 14698586323)) (node (lf 9372022478413690945710) (lf 122057803939908) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 113261375783046) (lf 3506547) (lf 130849266335804) (lf 113261375783046)) (node (lf 417811) (lf 954873081829687368) (lf 417811) (lf 417811)) (node (lf 14832853147) (lf 9371981927318366765128) (lf 14832853147) (lf 14832853147)) (node (lf 13872528070710259515448) (lf 9445363544462503018504) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10404369013426501156891) (lf 878307490923020316) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 137451705688242) (lf 1135001674567352348) (lf 137451705688242) (lf 137451705688242)) (node (lf 6510338129) (lf 792710503654096908) (lf 6510338129) (lf 6510338129)) (node (lf 140204578824415) (lf 6493947545257412608012) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 10773348927598900822020) (lf 1026927929504596020) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 11953940565910847266882) (lf 1026915284315570216) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 8120770601) (lf 1112510065246175268) (lf 8120770601) (lf 8120770601)) (node (lf 3244301) (lf 6493992588950267789338) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1368199) (lf 3178833) (lf 8781713118765142343716) (lf 1368199)) (node (lf 7449468967) (lf 810733704497758236) (lf 7449468967) (lf 7449468967)) (node (lf 1810645) (lf 1080973873409228846) (lf 1810645) (lf 1810645)) (node (lf 679987) (lf 122057803939910) (lf 679987) (lf 679987))) (node (node (lf 14161240211) (lf 3359103) (lf 140746078863428) (lf 14161240211)) (node (lf 417815) (lf 1035953268285292644) (lf 417815) (lf 417815)) (node (lf 12839492374438441811996) (lf 1080990369707769956) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 16980599003) (lf 8117306057544056471560) (lf 16980599003) (lf 16980599003))) (node (node (lf 33537051025421) (lf 963877533244899358) (lf 33537051025421) (lf 33537051025421)) (node (lf 11658900736126696767516) (lf 9371810766343270563868) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 15504023779) (lf 135799081926668) (lf 15504023779) (lf 15504023779)) (node (lf 70926889394241) (lf 8191093036038052151308) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 6641602578041397330052) (lf 1144021520219095098) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 4899528713) (lf 7084387486198430908456) (lf 4899528713) (lf 4899528713)) (node (lf 16040943843) (lf 96762392371248) (lf 16040943843) (lf 16040943843)) (node (lf 3178785) (lf 84667764539418) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110511187435657) (lf 3178845) (lf 1062946276331012144) (lf 110511187435657)) (node (lf 1369129474381430824) (lf 1026913083681701928) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101255833) (lf 9298059835337991585850) (lf 15101255833) (lf 15101255833)) (node (lf 2007157) (lf 135804584968272) (lf 2007157) (lf 2007157))) (node (node (lf 954862087519223940) (lf 107215269789760) (lf 122052099571782) (lf 954862087519223940)) (node (lf 2023575) (lf 1080973871932833816) (lf 2023575) (lf 2023575)) (node (lf 9298167940976408625308) (lf 738665113665699848) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 70926889492541) (lf 999873890375663624) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 10671579287) (lf 131954482937896) (lf 10671579287) (lf 10671579287)) (node (lf 17114341567) (lf 8412724189696705167388) (lf 17114341567) (lf 17114341567)) (node (lf 64328208785445) (lf 1152998479011700748) (lf 64328208785445) (lf 64328208785445)) (node (lf 141304224751809) (lf 990868890009960460) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 11745419399) (lf 131954818703432) (lf 11745419399) (lf 11745419399)) (node (lf 1925325) (lf 8486529186987256873000) (lf 1925325) (lf 1925325)) (node (lf 132507057627309) (lf 12013043772) (lf 132507057627309) (lf 132507057627309)) (node (lf 3309867) (lf 1071941381092065306) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 155653) (lf 3211569) (lf 1071941381092147226) (lf 155653)) (node (lf 22542605918217) (lf 963886881576763476) (lf 22542605918217) (lf 22542605918217)) (node (lf 1925315) (lf 1117024660258488360) (lf 1925315) (lf 1925315)) (node (lf 9298240007368016167116) (lf 5369200691) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 7379454313395251101828) (lf 3342685) (lf 1062946276331094064) (lf 7379454313395251101828)) (node (lf 132503030849709) (lf 102266125287482) (lf 132503030849709) (lf 132503030849709)) (node (lf 16711950549) (lf 1080973874617188416) (lf 16711950549) (lf 16711950549)) (node (lf 8389566565) (lf 130849266335795) (lf 8389566565) (lf 8389566565))) (node (node (lf 5838725143) (lf 123154966773827) (lf 1062970465587003462) (lf 5838725143)) (node (lf 3825639449) (lf 1144046256949018648) (lf 3825639449) (lf 3825639449)) (node (lf 69825498701903) (lf 98415418048520) (lf 69825498701903) (lf 69825498701903)) (node (lf 114852675792889672658288700) (lf 74772159954952) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 999903581552459926) (lf 107214464712756) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 17114325167) (lf 8486529180390187106332) (lf 17114325167) (lf 17114325167)) (node (lf 1099008066820260004) (lf 1112485875318915098) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 141303956250817) (lf 76970512121868) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 1335443) (lf 3440955) (lf 90165322678308) (lf 1335443)) (node (lf 101716705222793) (lf 1035951072684589152) (lf 101716705222793) (lf 101716705222793)) (node (lf 1958095) (lf 1035933478955040832) (lf 1958095) (lf 1958095)) (node (lf 132507192058031) (lf 140749501890620) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 918828892453732493) (lf 3309933) (lf 130849266237500) (lf 918828892453732493)) (node (lf 132504104607889) (lf 1008908580776837178) (lf 132504104607889) (lf 132504104607889)) (node (lf 6376104027) (lf 1080987069293789256) (lf 6376104027) (lf 6376104027)) (node (lf 991351) (lf 5682227753418909384712) (lf 991351) (lf 991351))) (node (node (lf 1253527) (lf 1008913529116033048) (lf 1071986461069115472) (lf 1253527)) (node (lf 16711622825) (lf 1080956280014962716) (lf 16711622825) (lf 16711622825)) (node (lf 9371954918371161194702) (lf 1071955126732570632) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 1153060609204256988) (lf 1152996279988125704) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 303139) (lf 1035935128356700206) (lf 303139) (lf 303139)) (node (lf 140750441922744) (lf 7379508364282998194206) (lf 140750441922744) (lf 140750441922744)) (node (lf 135255904018598) (lf 1153006175592538138) (lf 135255904018598) (lf 135255904018598)) (node (lf 3547567) (lf 1071933684510752780) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1351813) (lf 3342661) (lf 990882084149657636) (lf 1351813)) (node (lf 130303739076749) (lf 139654084452478) (lf 130303739076749) (lf 130303739076749)) (node (lf 51132995625029) (lf 1144037462198173792) (lf 51132995625029) (lf 51132995625029)) (node (lf 140753663541484) (lf 135805524607044) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 11879456905) (lf 3424633) (lf 1153042459476590652) (lf 11879456905)) (node (lf 1482805) (lf 1117002668415320136) (lf 1482805) (lf 1482805)) (node (lf 16846119067) (lf 9372081006510169096264) (lf 16846119067) (lf 16846119067)) (node (lf 2056315) (lf 693629114103578632) (lf 2056315) (lf 2056315))) (node (node (lf 120409073885339) (lf 1035935127148740636) (lf 120409073885339) (lf 120409073885339)) (node (lf 68723839311931) (lf 1080962877084827676) (lf 68723839311931) (lf 68723839311931)) (node (lf 8657838161) (lf 98415686418444) (lf 8657838161) (lf 8657838161)) (node (lf 9445881518900173848766) (lf 8117261023746805940236) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 125905692565667) (lf 1144021519816441908) (lf 125905692565667) (lf 125905692565667)) (node (lf 56630687883271) (lf 7084333443002902364200) (lf 56630687883271) (lf 56630687883271)) (node (lf 1925227) (lf 1071955128611618852) (lf 1925227) (lf 1925227)) (node (lf 3522835) (lf 8117306067439661121562) (lf 3522835) (lf 3522835)))) (node (node (node (lf 9740205143286557491204) (lf 3342673) (lf 999895880608219184) (lf 9740205143286557491204)) (node (lf 12819243183) (lf 1008892088102420508) (lf 12819243183) (lf 12819243183)) (node (lf 52232641372183) (lf 1080966177230372916) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007251) (lf 135805524607046) (lf 2007251) (lf 2007251))) (node (node (lf 14295670931) (lf 3539327) (lf 140746078945348) (lf 14295670931)) (node (lf 1515687) (lf 131956831551590) (lf 1515687) (lf 1515687)) (node (lf 139103322218709) (lf 1144050660901109880) (lf 139103322218709) (lf 139103322218709)) (node (lf 16846250171) (lf 792708305771692040) (lf 16846250171) (lf 16846250171))) (node (node (lf 6241624093) (lf 1135014319085289502) (lf 6241624093) (lf 6241624093)) (node (lf 4362592287) (lf 1080973872201269276) (lf 4362592287) (lf 4362592287)) (node (lf 8634112179769926238370) (lf 999897532962947084) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 141304359002353) (lf 792710504794947596) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 8412526040113757855876) (lf 1026927930309902400) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646728) (lf 1080969474959999016) (lf 1646728) (lf 1646728)) (node (lf 200118431989860) (lf 1112510066051481648) (lf 200118431989860) (lf 200118431989860)) (node (lf 3326241) (lf 84667093516314) (lf 3326241) (lf 3326241))))) (node (node (node (node (lf 548871) (lf 3326257) (lf 8781713113267584204826) (lf 548871)) (node (lf 3288670245) (lf 131955624009812) (lf 3288670245) (lf 3288670245)) (node (lf 14832738445) (lf 837768498280611892) (lf 14832738445) (lf 14832738445)) (node (lf 9298226494919463764140) (lf 120952453562419) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1155085) (lf 3318163) (lf 8707854091473201627184) (lf 1155085)) (node (lf 106114751783057) (lf 125355869470820) (lf 106114751783057) (lf 106114751783057)) (node (lf 16711852185) (lf 8412724209487914467392) (lf 16711852185) (lf 16711852185)) (node (lf 7852564533) (lf 140749501890640) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429659287) (lf 16107724944) (lf 1071978764487606342) (lf 14429659287)) (node (lf 8120705081) (lf 8264852999531353325596) (lf 8120705081) (lf 8120705081)) (node (lf 69825364418591) (lf 98415418146824) (lf 69825364418591) (lf 69825364418591)) (node (lf 141304224768237) (lf 1071931485487398920) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 6509813785) (lf 116561320181844) (lf 6509813785) (lf 6509813785)) (node (lf 8657575999) (lf 1080990364875931676) (lf 8657575999) (lf 8657575999)) (node (lf 134156258156708) (lf 135800021352474) (lf 134156258156708) (lf 134156258156708)) (node (lf 9482770506747171700928) (lf 1062926485121695756) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 1089541) (lf 3244349) (lf 1153011673150750756) (lf 1089541)) (node (lf 828755251310133384) (lf 1144037463741677664) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 184723389923400) (lf 1144019870012129344) (lf 184723389923400) (lf 184723389923400)) (node (lf 140203773485231) (lf 12013060164) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 13892722823) (lf 3285391) (lf 122052099489852) (lf 13892722823)) (node (lf 8855301943827497320592) (lf 900825488254632000) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 8255168603) (lf 8486529204579442917448) (lf 8255168603) (lf 8255168603)) (node (lf 2040055) (lf 630578719186059272) (lf 2040055) (lf 2040055))) (node (node (lf 1515673) (lf 1116999920173121560) (lf 8781650099156684619868) (lf 1515673)) (node (lf 4094124059) (lf 837764099160358940) (lf 4094124059) (lf 4094124059)) (node (lf 9371954918370892693662) (lf 693631311851765772) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 115457138711704186634747966) (lf 9445723832432693313544) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 15235063971) (lf 1144021519413788718) (lf 15235063971) (lf 15235063971)) (node (lf 1597507) (lf 1080987066475216926) (lf 1597507) (lf 1597507)) (node (lf 6913040425) (lf 98417297113124) (lf 6913040425) (lf 6913040425)) (node (lf 3211529) (lf 8781641047976964751372) (lf 3211529) (lf 3211529)))) (node (node (node (lf 4764917767) (lf 3342663) (lf 1153011673150914596) (lf 4764917767)) (node (lf 129754184654988) (lf 900803498022076440) (lf 129754184654988) (lf 129754184654988)) (node (lf 1531287651155091538) (lf 1117019162968784998) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 140753663525040) (lf 140749501890628) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 1812127763) (lf 3187075) (lf 1153051255569743932) (lf 1812127763)) (node (lf 12416622757) (lf 131955757809750) (lf 12416622757) (lf 12416622757)) (node (lf 68725718605853) (lf 9298185957018279116896) (lf 68725718605853) (lf 68725718605853)) (node (lf 8389615675) (lf 8707556831907562078216) (lf 8389615675) (lf 8389615675))) (node (node (lf 981886983952629915) (lf 1144021518205829148) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 35738221977629) (lf 8264979100320919928860) (lf 35738221977629) (lf 35738221977629)) (node (lf 17248821471) (lf 76973800456204) (lf 17248821471) (lf 17248821471)) (node (lf 70927023841377) (lf 9445426597056309575692) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 125905692598437) (lf 963877535123947578) (lf 125905692598437) (lf 125905692598437)) (node (lf 98531217821732469624815622) (lf 8486285992607378423848) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 8255299691) (lf 96765009690672) (lf 8255299691) (lf 8255299691)) (node (lf 3522841) (lf 792718202181648410) (lf 3522841) (lf 3522841)))) (node (node (node (lf 84122371432583) (lf 3490133) (lf 999895880608284720) (lf 84122371432583)) (node (lf 16040583343) (lf 1144000076923781148) (lf 16040583343) (lf 16040583343)) (node (lf 14967038163) (lf 9371846808334429126708) (lf 14967038163) (lf 14967038163)) (node (lf 2023603) (lf 140749501890630) (lf 2023603) (lf 2023603))) (node (node (lf 12147957893) (lf 107212853870620) (lf 1153042459476590660) (lf 12147957893)) (node (lf 1466535) (lf 139654084034686) (lf 1466535) (lf 1466535)) (node (lf 139103322218653) (lf 16576462899) (lf 139103322218653) (lf 139103322218653)) (node (lf 70926889607277) (lf 8191147077034557440008) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 121506572230797) (lf 878307491728326696) (lf 121506572230797) (lf 121506572230797)) (node (lf 8523341883) (lf 8412670146501176623132) (lf 8523341883) (lf 8523341883)) (node (lf 59930162520101) (lf 1062926485860220940) (lf 59930162520101) (lf 59930162520101)) (node (lf 141304358969569) (lf 8191147079233580695564) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 6912598055) (lf 1135014321366990912) (lf 6912598055) (lf 6912598055)) (node (lf 745539) (lf 1080973873006575656) (lf 745539) (lf 745539)) (node (lf 139104396091627) (lf 1062947930162167856) (lf 139104396091627) (lf 139104396091627)) (node (lf 3326245) (lf 1062934181703090202) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 9518817198302440767492) (lf 3473717) (lf 792723699739787300) (lf 9518817198302440767492)) (node (lf 3825541129) (lf 1008923977362178134) (lf 3825541129) (lf 3825541129)) (node (lf 5436465223) (lf 1135006073687605300) (lf 5436465223) (lf 5436465223)) (node (lf 69826438291503) (lf 122057803939900) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 147336437276676) (lf 3539301) (lf 9445732861622180626480) (lf 147336437276676)) (node (lf 97318390276241) (lf 1116988374764159022) (lf 97318390276241) (lf 97318390276241)) (node (lf 16711753881) (lf 9298167925027583557696) (lf 16711753881) (lf 16711753881)) (node (lf 16712114389) (lf 1112518865097424988) (lf 16712114389) (lf 16712114389))) (node (node (lf 14429708439) (lf 878287699444989976) (lf 1153052355081388102) (lf 14429708439)) (node (lf 12953526453) (lf 6862945485923151052828) (lf 12953526453) (lf 12953526453)) (node (lf 123710025195735) (lf 990890333439754248) (lf 123710025195735) (lf 123710025195735)) (node (lf 141304224719069) (lf 999873890375745544) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 6510092317) (lf 16107724972) (lf 6510092317) (lf 6510092317)) (node (lf 4362543153) (lf 9298275991627431346204) (lf 4362543153) (lf 4362543153)) (node (lf 7449927751) (lf 84670381948954) (lf 7449927751) (lf 7449927751)) (node (lf 9482761497348356702400) (lf 990868890010042380) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 2483134469) (lf 3440961) (lf 1062939679261229092) (lf 2483134469)) (node (lf 163831125229602) (lf 1135032463510175844) (lf 163831125229602) (lf 163831125229602)) (node (lf 6107603027) (lf 131954818515016) (lf 6107603027) (lf 6107603027)) (node (lf 8855513644349823500462) (lf 120952453627955) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13892968607) (lf 3359091) (lf 120952453726268) (lf 13892968607)) (node (lf 434227) (lf 131954281414720) (lf 434227) (lf 434227)) (node (lf 14967087323) (lf 9371972920119112007752) (lf 14967087323) (lf 14967087323)) (node (lf 2039929) (lf 8190984947447971807240) (lf 2039929) (lf 2039929))) (node (node (lf 50031738724379) (lf 107213927710748) (lf 50031738724379) (lf 50031738724379)) (node (lf 94905178124558541550665754) (lf 1008900885000749084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 70925010329693) (lf 806234502648332300) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358985919) (lf 9445795890026731372552) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 55528894308389) (lf 954870335466537012) (lf 55528894308389) (lf 55528894308389)) (node (lf 1728707) (lf 837764099965665320) (lf 1728707) (lf 1728707)) (node (lf 8121000009) (lf 90167940087844) (lf 8121000009) (lf 8121000009)) (node (lf 3326217) (lf 9445732841830971326476) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3260747) (lf 9445723847825856102436) (lf 10134560903)) (node (lf 3288719399) (lf 1116976280136253464) (lf 3288719399) (lf 3288719399)) (node (lf 1745107) (lf 1144052855360962684) (lf 1745107) (lf 1745107)) (node (lf 958515) (lf 16576544838) (lf 958515) (lf 958515))) (node (node (lf 1269907) (lf 3416479) (lf 122052099489860) (lf 1269907)) (node (lf 466967) (lf 131956428898400) (lf 466967) (lf 466967)) (node (lf 12839366271999406669852) (lf 9298276029010826690656) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 8255135803) (lf 738665110243147784) (lf 8255135803) (lf 8255135803))) (node (node (lf 1946378253) (lf 878307491057238046) (lf 1946378253) (lf 1946378253)) (node (lf 11658630518499585720348) (lf 1080969474154692636) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 7181475939) (lf 76971183071244) (lf 7181475939) (lf 7181475939)) (node (lf 70927023611969) (lf 738667309400621068) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 99517413499013) (lf 131954483085370) (lf 99517413499013) (lf 99517413499013)) (node (lf 40136939708425) (lf 7084360464600666636328) (lf 40136939708425) (lf 40136939708425)) (node (lf 16040960235) (lf 96761721282608) (lf 16040960235) (lf 16040960235)) (node (lf 3277083) (lf 9445525683944693301274) (lf 3277083) (lf 3277083)))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 96762392526896) (lf 110510650499205)) (node (lf 1369129474381430824) (lf 837761899331797032) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 16711868629) (lf 1080969476167958586) (lf 16711868629) (lf 16711868629)) (node (lf 1859795) (lf 122052099571763) (lf 1859795) (lf 1859795))) (node (node (lf 954848893111255172) (lf 107214061830190) (lf 1153051255569743940) (lf 954848893111255172)) (node (lf 2023615) (lf 1080956279746527256) (lf 2023615) (lf 2023615)) (node (lf 9298167940976811344028) (lf 806229004821676040) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 70926889558125) (lf 74771488800776) (lf 70926889558125) (lf 70926889558125))) (node (node (lf 4228112411) (lf 1008913530189774888) (lf 4228112411) (lf 4228112411)) (node (lf 12953575611) (lf 8412679153700431380508) (lf 12953575611) (lf 12953575611)) (node (lf 7852564549) (lf 1071933685114978316) (lf 7852564549) (lf 7852564549)) (node (lf 141304358772929) (lf 76970377838604) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 15503532199) (lf 1008916280780783688) (lf 15503532199) (lf 15503532199)) (node (lf 1695949) (lf 1080987067146305576) (lf 1695949) (lf 1695949)) (node (lf 132507057823917) (lf 1153019922709741616) (lf 132507057823917) (lf 132507057823917)) (node (lf 3195179) (lf 990876586591436826) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1597573) (lf 3408183) (lf 8781442902787499622436) (lf 1597573)) (node (lf 97318121824393) (lf 1117010368419266646) (lf 97318121824393) (lf 97318121824393)) (node (lf 7449731143) (lf 1116994973712973882) (lf 7449731143) (lf 7449731143)) (node (lf 140203907735787) (lf 135805524607036) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552966797) (lf 3178861) (lf 5369266236) (lf 112711552966797)) (node (lf 132503030833297) (lf 1008905282241953844) (lf 132503030833297) (lf 132503030833297)) (node (lf 1117010369560772760) (lf 1135039060378615872) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980549813) (lf 1062971569863491678) (lf 16980549813) (lf 16980549813))) (node (node (lf 1677910025) (lf 878307490654584856) (lf 1153042459476590672) (lf 1677910025)) (node (lf 12953526441) (lf 7895963154052764991516) (lf 12953526441) (lf 12953526441)) (node (lf 140202833862815) (lf 1062924286098300936) (lf 140202833862815) (lf 140202833862815)) (node (lf 1153060609606975724) (lf 990866690986868744) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 1297089473536049180) (lf 878300895061114926) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 141300197744817) (lf 963864888861179934) (lf 141300197744817) (lf 141300197744817)) (node (lf 131407143526567) (lf 1062947928685772826) (lf 131407143526567) (lf 131407143526567)) (node (lf 3252619) (lf 1152998479011299340) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1122437) (lf 3195205) (lf 999889283538534436) (lf 1122437)) (node (lf 1342130966965370914) (lf 1135033563021803622) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 14698602707) (lf 1144031964640034902) (lf 14698602707) (lf 14698602707)) (node (lf 141303419363565) (lf 135804584968260) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 113261375897744) (lf 3539315) (lf 140746078945340) (lf 113261375897744)) (node (lf 1482931) (lf 1008916277358231624) (lf 1482931) (lf 1482931)) (node (lf 14967070931) (lf 1117024662405972040) (lf 14967070931) (lf 14967070931)) (node (lf 17249018101) (lf 6051225685288554807304) (lf 17249018101) (lf 17249018101))) (node (node (lf 10404369013426366930962) (lf 900827138327379996) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1126004372998078618) (lf 1144008873822109724) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 8657838175) (lf 806241099718197260) (lf 8657838175) (lf 8657838175)) (node (lf 140203773386943) (lf 693631312455745548) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 95119098552483) (lf 1035935128759353396) (lf 95119098552483) (lf 95119098552483)) (node (lf 11953868501719538221060) (lf 1035922483570327592) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1621361843396968520) (lf 1112511164757819428) (lf 1621361843396968520) (lf 1621361843396968520)) (node (lf 3260685) (lf 738675005310926874) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122313) (lf 3211601) (lf 96761587138608) (lf 1122313)) (node (lf 7449600047) (lf 837755302262030364) (lf 7449600047) (lf 7449600047)) (node (lf 2007253) (lf 9371846805035894243374) (lf 2007253) (lf 2007253)) (node (lf 111830139851395718072385586) (lf 135804584968262) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10537345171) (lf 3383707) (lf 120952453726276) (lf 10537345171)) (node (lf 516119) (lf 131956697333860) (lf 516119) (lf 516119)) (node (lf 139103322218715) (lf 9150621013826612281444) (lf 139103322218715) (lf 139103322218715)) (node (lf 16980598971) (lf 8191093033839028895752) (lf 16980598971) (lf 16980598971))) (node (node (lf 51129237069837) (lf 1008913529518686238) (lf 51129237069837) (lf 51129237069837)) (node (lf 11658900734477227950108) (lf 7822320292945868685340) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 15772459235) (lf 990868890009886732) (lf 15772459235) (lf 15772459235)) (node (lf 70926620958785) (lf 8707601870102859120652) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 8412526040113757855906) (lf 900827140743299136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 5436416069) (lf 7379535391378320605224) (lf 5436416069) (lf 5436416069)) (node (lf 16846282987) (lf 98418102501424) (lf 16846282987) (lf 16846282987)) (node (lf 3211553) (lf 990876586591354906) (lf 3211553) (lf 3211553)))) (node (node (node (lf 110512261177481) (lf 3195229) (lf 1071953475719970864) (lf 110512261177481)) (node (lf 167130062790696) (lf 1035920282936459304) (lf 167130062790696) (lf 167130062790696)) (node (lf 16711868617) (lf 9371846811632964010042) (lf 16711868617) (lf 16711868617)) (node (lf 8389599349) (lf 129749620490291) (lf 8389599349) (lf 8389599349))) (node (node (lf 954862087519273092) (lf 109960827043907) (lf 129749620490310) (lf 954862087519273092)) (node (lf 9076653869361316282518) (lf 9371846792941266337816) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1826911) (lf 1112479277041090568) (lf 1826911) (lf 1826911)) (node (lf 70926889361469) (lf 1062924286098374664) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 12819095707) (lf 1116999921246863400) (lf 12819095707) (lf 12819095707)) (node (lf 12819325103) (lf 1080987066340999196) (lf 12819325103) (lf 12819325103)) (node (lf 107598678076771388835266596) (lf 806234503587856410) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (node (lf 141304224686305) (lf 999876089398919180) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 15503581351) (lf 1117002671837872200) (lf 15503581351) (lf 15503581351)) (node (lf 1695939) (lf 1080989266169593896) (lf 1695939) (lf 1695939)) (node (lf 139104127590605) (lf 7986511932) (lf 139104127590605) (lf 139104127590605)) (node (lf 3326251) (lf 1153006175592693786) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 286725) (lf 3244337) (lf 1153006175592775706) (lf 286725)) (node (lf 3288670247) (lf 1008922877850550356) (lf 3288670247) (lf 3288670247)) (node (lf 1925339) (lf 1135039058768003112) (lf 1925339) (lf 1925339)) (node (lf 9298240007368016167084) (lf 12013142076) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 7379454317793297612932) (lf 3162463) (lf 1071953475720052784) (lf 7379454317793297612932)) (node (lf 106114751783081) (lf 105564660170816) (lf 106114751783081) (lf 106114751783081)) (node (lf 15101239449) (lf 9150485886046581620800) (lf 15101239449) (lf 15101239449)) (node (lf 8389566549) (lf 130853897093200) (lf 8389566549) (lf 8389566549))) (node (node (lf 10268893331) (lf 123158389719136) (lf 1071977664975962182) (lf 10268893331)) (node (lf 8120639541) (lf 6198817663272125448220) (lf 8120639541) (lf 8120639541)) (node (lf 69825498701855) (lf 98415418064904) (lf 69825498701855) (lf 69825498701855)) (node (lf 114852675792889672121417788) (lf 990866690986770440) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 2080612377) (lf 107214867365946) (lf 2080612377) (lf 2080612377)) (node (lf 17114325151) (lf 1080989265364287516) (lf 17114325151) (lf 17114325151)) (node (lf 129757741858980) (lf 84666422288410) (lf 129757741858980) (lf 129757741858980)) (node (lf 141303956119745) (lf 76971183210508) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1597587) (lf 3522875) (lf 990882084149493796) (lf 1597587)) (node (lf 6789194545579406164104) (lf 131956429316192) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 53331750412361) (lf 131954281644096) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203907735759) (lf 140746079264828) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 918828892453707908) (lf 3342701) (lf 140746078847036) (lf 918828892453707908)) (node (lf 7084346957107568115856) (lf 1026922979286351930) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 6241869907) (lf 9150593976835685220424) (lf 6241869907) (lf 6241869907)) (node (lf 1040503) (lf 6051162634893771505672) (lf 1040503) (lf 1040503))) (node (node (lf 10268893321) (lf 1026927927625547800) (lf 1153051255569743952) (lf 10268893321)) (node (lf 16711622809) (lf 9150341751067296202780) (lf 16711622809) (lf 16711622809)) (node (lf 8265145767599913156766) (lf 1071931486091722760) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 2089087) (lf 8191345235418162102280) (lf 2089087) (lf 2089087))) (node (node (lf 319523) (lf 131954482987054) (lf 319523) (lf 319523)) (node (lf 140750441922736) (lf 8264979101420431556638) (lf 140750441922736) (lf 140750441922736)) (node (lf 1108016365720846502) (lf 98417297031204) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3383707) (lf 1152998479011381260) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1105927) (lf 3162439) (lf 999889283538616356) (lf 1105927)) (node (lf 96768634421388) (lf 1135043458626453624) (lf 96768634421388) (lf 96768634421388)) (node (lf 64327672045637) (lf 1035953270164340836) (lf 64327672045637) (lf 64327672045637)) (node (lf 132507124990128) (lf 130849266237491) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 97316510998665) (lf 3449251) (lf 1062971565098647612) (lf 97316510998665)) (node (lf 93091568025198314593337380) (lf 1135017066924834888) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 9224371956933029675162) (lf 1080987070099095636) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 8523849851) (lf 693629114774667272) (lf 8523849851) (lf 8523849851))) (node (node (lf 120409073901723) (lf 131954482839580) (lf 120409073901723) (lf 120409073901723)) (node (lf 33539064504349) (lf 9297969746852769595420) (lf 33539064504349) (lf 33539064504349)) (node (lf 12987084341976450695248) (lf 135799081762828) (lf 12987084341976450695248) (lf 12987084341976450695248)) (node (lf 9408965512754617893054) (lf 8191048000041778364428) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 125906229436579) (lf 878307492936286266) (lf 125906229436579) (lf 125906229436579)) (node (lf 98531217821735768226848834) (lf 7379481348182792060968) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 7449976939) (lf 1112519960850972708) (lf 7449976939) (lf 7449976939)) (node (lf 3375385) (lf 792718200839471130) (lf 3375385) (lf 3375385)))) (node (node (node (lf 9740205152082650513412) (lf 3375445) (lf 96761721421872) (lf 9740205152082650513412)) (node (lf 131404458762415) (lf 1026906486611935260) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104422856248672278) (lf 8265006135112823734324) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 2007219) (lf 130849266253875) (lf 2007219) (lf 2007219))) (node (node (lf 10537345157) (lf 3277185) (lf 999920069864292420) (lf 10537345157)) (node (lf 1515671) (lf 1117019161089736806) (lf 1515671) (lf 1515671)) (node (lf 123709890928797) (lf 1144052859924365436) (lf 123709890928797) (lf 123709890928797)) (node (lf 16846119099) (lf 792708305905909768) (lf 16846119099) (lf 16846119099))) (node (node (lf 51131384569869) (lf 1144021518340046878) (lf 51131384569869) (lf 51131384569869)) (node (lf 8523358271) (lf 9150485866255372320796) (lf 8523358271) (lf 8523358271)) (node (lf 1876069) (lf 1112511163147206668) (lf 1876069) (lf 1876069)) (node (lf 141304359002337) (lf 792710504929165324) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 1368103) (lf 1035935129564659776) (lf 1368103) (lf 1368103)) (node (lf 647235) (lf 8265042157312772997160) (lf 647235) (lf 647235)) (node (lf 200119438647402) (lf 999895880608145456) (lf 200119438647402) (lf 200119438647402)) (node (lf 3195173) (lf 84667764604954) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 286739) (lf 3375413) (lf 792723698397610020) (lf 286739)) (node (lf 2751766537) (lf 1117009268907638868) (lf 2751766537) (lf 2751766537)) (node (lf 15906480269) (lf 864790096044884020) (lf 15906480269) (lf 15906480269)) (node (lf 9298240007367613317292) (lf 120958292295740) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 147336437276676) (lf 3440993) (lf 9445723854422925869104) (lf 147336437276676)) (node (lf 132504104607919) (lf 126455381098598) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711950537) (lf 8486511185782886891584) (lf 16711950537) (lf 16711950537)) (node (lf 7852433461) (lf 140754065293392) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546515) (lf 136352529252472) (lf 1153043558988234822) (lf 10671546515)) (node (lf 3825541145) (lf 8412426952121298173980) (lf 3825541145) (lf 3825541145)) (node (lf 105785658228184424664186958) (lf 74774777298952) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 141304224768221) (lf 1152996279988027400) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 6510092319) (lf 117660831809622) (lf 6510092319) (lf 6510092319)) (node (lf 4362575921) (lf 9150620974244193681436) (lf 4362575921) (lf 4362575921)) (node (lf 1892455) (lf 98416626024474) (lf 1892455) (lf 1892455)) (node (lf 9482770506747171569856) (lf 1071933684510654476) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 872488965) (lf 3277117) (lf 90164651655204) (lf 872488965)) (node (lf 828759099802173576) (lf 1035953271707844708) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 184724396580942) (lf 1008916279237279816) (lf 184724396580942) (lf 184724396580942)) (node (lf 140203773452463) (lf 16576462916) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 11745353873) (lf 3309935) (lf 129749620408380) (lf 11745353873)) (node (lf 8855301943827497287824) (lf 1008911879311720512) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 6376087579) (lf 1080989268317077576) (lf 6376087579) (lf 6376087579)) (node (lf 2089207) (lf 630578719320277000) (lf 2089207) (lf 2089207))) (node (node (lf 12416393353) (lf 1135014318682636312) (lf 9445732885811436437596) (lf 12416393353)) (node (lf 67624059232283) (lf 864785696924631068) (lf 67624059232283) (lf 67624059232283)) (node (lf 9371950412022486253726) (lf 806229005090111500) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 115457138711704186634616894) (lf 8707863076682223829000) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1017911383462019235) (lf 878304193998700596) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 565315) (lf 1080989265498505246) (lf 565315) (lf 565315)) (node (lf 8121016393) (lf 135800692457508) (lf 8121016393) (lf 8121016393)) (node (lf 3227913) (lf 9445723834631716569100) (lf 3227913) (lf 3227913)))) (node (node (node (lf 4765048839) (lf 3162443) (lf 8191345250811324891172) (lf 4765048839)) (node (lf 129753983254668) (lf 1026904287588679704) (lf 129753983254668) (lf 129753983254668)) (node (lf 1531287650685304900) (lf 139654084264062) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 974965) (lf 140754065293380) (lf 974965) (lf 974965))) (node (node (lf 5570256915) (lf 3219847) (lf 1153052355081388092) (lf 5570256915)) (node (lf 16443154597) (lf 1117010364996714582) (lf 16443154597) (lf 16443154597)) (node (lf 68725987057749) (lf 1117024664016584800) (lf 68725987057749) (lf 68725987057749)) (node (lf 8523833451) (lf 8781343808202534502408) (lf 8523833451) (lf 8523833451))) (node (node (lf 981886983818403986) (lf 878294296917508126) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 68723839311925) (lf 9297996768450533867548) (lf 68723839311925) (lf 68723839311925)) (node (lf 17248821469) (lf 135799081828364) (lf 17248821469) (lf 17248821469)) (node (lf 70927023841345) (lf 6493992581253686394892) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 99517145063557) (lf 1008913531397734458) (lf 99517145063557) (lf 99517145063557)) (node (lf 1646665) (lf 9150368779262130241576) (lf 1646665) (lf 1646665)) (node (lf 909419) (lf 135801497681968) (lf 909419) (lf 909419)) (node (lf 3162395) (lf 8191147086930162090010) (lf 3162395) (lf 3162395)))) (node (node (node (lf 92918464454791) (lf 3539285) (lf 1062946276330995760) (lf 92918464454791)) (node (lf 1071961176731410598) (lf 810734804009386014) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038103) (lf 9298167918430513791028) (lf 14967038103) (lf 14967038103)) (node (lf 2056419) (lf 140754065293382) (lf 2056419) (lf 2056419))) (node (node (lf 14295670937) (lf 107212988088350) (lf 1062971565098647620) (lf 14295670937)) (node (lf 1466519) (lf 774704908015468568) (lf 1466519) (lf 1466519)) (node (lf 139103053717661) (lf 16576544819) (lf 139103053717661) (lf 139103053717661)) (node (lf 70926889607229) (lf 8707655911099364409352) (lf 70926889607229) (lf 70926889607229))) (node (node (lf 14832345229) (lf 900827139132686376) (lf 14832345229) (lf 14832345229)) (node (lf 4228243487) (lf 1080980469271134236) (lf 4228243487) (lf 4228243487)) (node (lf 55531981545509) (lf 1112518859728715788) (lf 55531981545509) (lf 55531981545509)) (node (lf 141304358969537) (lf 8707655913298387664908) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 11342766243) (lf 1144021520621748288) (lf 11342766243) (lf 11342766243)) (node (lf 876611) (lf 9150485872852442087464) (lf 876611) (lf 876611)) (node (lf 139104127639725) (lf 1112518862144634928) (lf 139104127639725) (lf 139104127639725)) (node (lf 3457321) (lf 1071941381092048922) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 1106053) (lf 3506485) (lf 8117360116132747804708) (lf 1106053)) (node (lf 89462576903014139050622984) (lf 1026938375871692886) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 6376005711) (lf 864793394579767354) (lf 6376005711) (lf 6376005711)) (node (lf 13503584176538450182222) (lf 129749620326451) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 95117487743109) (lf 3178857) (lf 8781713125362212110384) (lf 95117487743109)) (node (lf 132503030833321) (lf 837768496401563700) (lf 132503030833321) (lf 132503030833321)) (node (lf 1117015867253227720) (lf 9371954901322555981888) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 16712114357) (lf 1071977664975962163) (lf 16712114357) (lf 16712114357))) (node (node (lf 14429642887) (lf 878288798956634136) (lf 999920069864292432) (lf 14429642887)) (node (lf 12416622761) (lf 7084306414808068325404) (lf 12416622761) (lf 12416622761)) (node (lf 123710025195679) (lf 990866692798906376) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224653533) (lf 1062924286098456584) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 6510092313) (lf 136352529481848) (lf 6510092313) (lf 6510092313)) (node (lf 8657575993) (lf 9372062967922403770396) (lf 8657575993) (lf 8657575993)) (node (lf 7449927719) (lf 990876586591281178) (lf 7449927719) (lf 7449927719)) (node (lf 3162371) (lf 999876089399001100) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630618117) (lf 3522881) (lf 1071946878650187812) (lf 4630618117)) (node (lf 163834346455074) (lf 1144039662764933220) (lf 163834346455074) (lf 163834346455074)) (node (lf 6107619411) (lf 1117002670294368328) (lf 6107619411) (lf 6107619411)) (node (lf 9372026984762365821102) (lf 120958292295748) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 95668115996806) (lf 3391859) (lf 122052099571772) (lf 95668115996806)) (node (lf 483379) (lf 1116998270368809024) (lf 483379) (lf 483379)) (node (lf 14832853203) (lf 1080990367828721736) (lf 14832853203) (lf 14832853203)) (node (lf 8658034805) (lf 8707493781512778776584) (lf 8658034805) (lf 8658034805))) (node (node (lf 10404224882845128286226) (lf 878300893853155356) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 138001528610971) (lf 1035922482765021212) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510338141) (lf 738667312688955404) (lf 6510338141) (lf 6510338141)) (node (lf 141304358887647) (lf 9445804897225986129928) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 10773132748219717271556) (lf 963877534721294388) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1859779) (lf 864785697729937448) (lf 1859779) (lf 1859779)) (node (lf 8120999977) (lf 135800692539428) (lf 8120999977) (lf 8120999977)) (node (lf 3178765) (lf 8781713105571002810380) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3293515) (lf 8707863092075386617892) (lf 11208302727)) (node (lf 4228259887) (lf 756690508969213980) (lf 4228259887) (lf 4228259887)) (node (lf 14832804051) (lf 9150422825756193669166) (lf 14832804051) (lf 14832804051)) (node (lf 1007699) (lf 120958292295750) (lf 1007699) (lf 1007699))) (node (node (lf 1728659) (lf 3441021) (lf 129749620408388) (lf 1728659)) (node (lf 516147) (lf 1117015862554853472) (lf 516147) (lf 516147)) (node (lf 12839492374438441861148) (lf 9372063005305799114848) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 17114833147) (lf 738665110377365512) (lf 17114833147) (lf 17114833147))) (node (node (lf 4093878299) (lf 900827138461597726) (lf 4093878299) (lf 4093878299)) (node (lf 11658900736126696767540) (lf 9150449837458353291292) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 7181492323) (lf 98415686582284) (lf 7181492323) (lf 7181492323)) (node (lf 70926889590881) (lf 738667310071709708) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 125906229502117) (lf 1116999922454822970) (lf 125906229502117) (lf 125906229502117)) (node (lf 5436416071) (lf 7379508369780556333096) (lf 5436416071) (lf 5436416071)) (node (lf 15906726115) (lf 98418102419504) (lf 15906726115) (lf 15906726115)) (node (lf 3293467) (lf 84666959233050) (lf 3293467) (lf 3293467)))) (node (node (node (lf 92919001325701) (lf 3490135) (lf 990888681219342384) (lf 92919001325701)) (node (lf 167129056133160) (lf 864783497096069160) (lf 167129056133160) (lf 167129056133160)) (node (lf 15101255881) (lf 1080973874214535226) (lf 15101255881) (lf 15101255881)) (node (lf 1859763) (lf 122057803939920) (lf 1859763) (lf 1859763))) (node (node (lf 954862087519273106) (lf 107214464483380) (lf 1153052355081388100) (lf 954862087519273106)) (node (lf 1368215) (lf 6862999526919656341528) (lf 1368215) (lf 1368215)) (node (lf 9298167940976811278492) (lf 738665109102297096) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 70926889558109) (lf 74772159889416) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 6375596059) (lf 1026927928699289640) (lf 6375596059) (lf 6375596059)) (node (lf 12953575599) (lf 9150548916650155622428) (lf 12953575599) (lf 12953575599)) (node (lf 6778560549) (lf 1152998479011143692) (lf 6778560549) (lf 6778560549)) (node (lf 141304224751857) (lf 76970512056332) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 11745419427) (lf 1026930679290298440) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 9298167911833444024360) (lf 1679555) (lf 1679555)) (node (lf 139104396091597) (lf 1153018270221000752) (lf 139104396091597) (lf 139104396091597)) (node (lf 3244331) (lf 999883785980395546) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1204359) (lf 3424567) (lf 9445525689442251440164) (lf 1204359)) (node (lf 101716705222821) (lf 1135024766928781398) (lf 101716705222821) (lf 101716705222821)) (node (lf 7449862223) (lf 1135009372222488634) (lf 7449862223) (lf 7449862223)) (node (lf 132507192090799) (lf 130849266171955) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 774704907479523460) (lf 3195245) (lf 120952453627964) (lf 774704907479523460)) (node (lf 106114751733905) (lf 131953476108340) (lf 106114751733905) (lf 106114751733905)) (node (lf 1117015867253129368) (lf 1144046259633373248) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 16443547861) (lf 1071978764487606323) (lf 16443547861) (lf 16443547861))) (node (node (lf 3825410057) (lf 900827138058944536) (lf 1062971565098647632) (lf 3825410057)) (node (lf 12953526425) (lf 8264898035527627112476) (lf 12953526425) (lf 12953526425)) (node (lf 122610245099679) (lf 1062947927477813256) (lf 122610245099679) (lf 122610245099679)) (node (lf 1153060609606975708) (lf 999873890375827464) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 1297089473536049176) (lf 878307492130979886) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 141300197695665) (lf 1008900885134966814) (lf 141300197695665) (lf 141300197695665)) (node (lf 135255904018658) (lf 1071941381091909658) (lf 135255904018658) (lf 135255904018658)) (node (lf 3318163) (lf 990868890010124300) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074084997) (lf 3227973) (lf 1062939679261245476) (lf 11074084997)) (node (lf 97318390243469) (lf 1144040762276560998) (lf 97318390243469) (lf 97318390243469)) (node (lf 14698569875) (lf 131956429127776) (lf 14698569875) (lf 14698569875)) (node (lf 132507192107185) (lf 129749620391987) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 113261375897734) (lf 3252619) (lf 999920069864292412) (lf 113261375897734)) (node (lf 1532083) (lf 1026930675867746376) (lf 1532083) (lf 1532083)) (node (lf 16846151899) (lf 1135039060915486792) (lf 16846151899) (lf 16846151899)) (node (lf 16712114361) (lf 6493947543058389352456) (lf 16712114361) (lf 16712114361))) (node (node (lf 87421711769747) (lf 963877533110681628) (lf 87421711769747) (lf 87421711769747)) (node (lf 137451504287898) (lf 6862999529118679597084) (lf 137451504287898) (lf 137451504287898)) (node (lf 70925010313297) (lf 792710508217499660) (lf 70925010313297) (lf 70925010313297)) (node (lf 9445881521099734106334) (lf 693631312992616460) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 99517145063587) (lf 131954483036212) (lf 99517145063587) (lf 99517145063587)) (node (lf 11953940559313576148996) (lf 131952939434024) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1621351947657871400) (lf 1062947929356861476) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3293453) (lf 738675005847797786) (lf 3293453) (lf 3293453)))) (node (node (node (lf 22541666164743) (lf 3244369) (lf 96761721356336) (lf 22541666164743)) (node (lf 11142328850567662002214) (lf 864776900026302492) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 16443482325) (lf 1144046258425413678) (lf 16443482325) (lf 16443482325)) (node (lf 2023669) (lf 129749620408371) (lf 2023669) (lf 2023669))) (node (node (lf 12147957907) (lf 3408255) (lf 122052099571780) (lf 12147957907)) (node (lf 93696104730989123072213014) (lf 1117018061578109028) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 123709890977949) (lf 1117024664285020260) (lf 123709890977949) (lf 123709890977949)) (node (lf 17114816747) (lf 8707601867903835865096) (lf 17114816747) (lf 17114816747))) (node (node (lf 51131384569883) (lf 1026927928028200990) (lf 51131384569883) (lf 51131384569883)) (node (lf 11658900736126696718364) (lf 8265042150715703230492) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 15369789603) (lf 990890333708189708) (lf 15369789603) (lf 15369789603)) (node (lf 14167680482238152835136) (lf 8781388846397831544844) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 8412490009117514285188) (lf 954870336271843392) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 44535120437257) (lf 1080966176425066536) (lf 44535120437257) (lf 44535120437257)) (node (lf 1941613) (lf 135801497845808) (lf 1941613) (lf 1941613)) (node (lf 3244321) (lf 1062934181703024666) (lf 3244321) (lf 3244321)))) (node (node (node (lf 110512261243017) (lf 3244381) (lf 1153018270220599344) (lf 110512261243017)) (node (lf 97318524526761) (lf 131952670801960) (lf 97318524526761) (lf 97318524526761)) (node (lf 14430052505) (lf 1080987068354265146) (lf 14430052505) (lf 14430052505)) (node (lf 8121131109) (lf 129754385449040) (lf 8121131109) (lf 8121131109))) (node (node (lf 2080579607) (lf 109964250185800) (lf 130849266335814) (lf 2080579607)) (node (lf 1515577) (lf 1080987066072563736) (lf 1515577) (lf 1515577)) (node (lf 53332690001999) (lf 806241099449761800) (lf 53332690001999) (lf 53332690001999)) (node (lf 68726792364093) (lf 1071931485487333384) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 14966579355) (lf 1135014319756378152) (lf 14966579355) (lf 14966579355)) (node (lf 12819325087) (lf 9150593952646429409308) (lf 12819325087) (lf 12819325087)) (node (lf 130307497681061) (lf 1112479278249050138) (lf 130307497681061) (lf 130307497681061)) (node (lf 141304224686273) (lf 1062926485121630220) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 15503515783) (lf 1135017070347386952) (lf 15503515783) (lf 15503515783)) (node (lf 1794255) (lf 9150611973642008690728) (lf 1794255) (lf 1794255)) (node (lf 139104127590573) (lf 16576446524) (lf 139104127590573) (lf 139104127590573)) (node (lf 3408175) (lf 990876586591518746) (lf 3408175) (lf 3408175)))))) (node (node (node (node (node (lf 155655) (lf 3260721) (lf 8707854079378573721626) (lf 155655)) (node (lf 2751782921) (lf 1026937276360065108) (lf 2751782921) (lf 2751782921)) (node (lf 1053962173398220994) (lf 900815594529030190) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8855504637150434525356) (lf 7986610236) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 7379454317793767399558) (lf 3211615) (lf 1153018270220681264) (lf 7379454317793767399558)) (node (lf 97318524493969) (lf 109962706681928) (lf 97318524493969) (lf 97318524493969)) (node (lf 16711852233) (lf 9298059838636526469184) (lf 16711852233) (lf 16711852233)) (node (lf 8389566517) (lf 135805658841168) (lf 8389566517) (lf 8389566517))) (node (node (lf 10671562903) (lf 125357412974692) (lf 1153042459476590662) (lf 10671562903)) (node (lf 4362543145) (lf 774706007795548188) (lf 4362543145) (lf 4362543145)) (node (lf 69825364451415) (lf 135798813409288) (lf 69825364451415) (lf 69825364451415)) (node (lf 114852565098911132447113276) (lf 999873890375729160) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 6509813789) (lf 107215270019136) (lf 6509813789) (lf 6509813789)) (node (lf 1581121) (lf 9150611967044938924060) (lf 1581121) (lf 1581121)) (node (lf 134155788370084) (lf 98416625942554) (lf 134155788370084) (lf 134155788370084)) (node (lf 141303419248833) (lf 990868890010025996) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 1597603) (lf 3178813) (lf 999889283538452516) (lf 1597603)) (node (lf 828759099802173604) (lf 1117015865977405536) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 1513262256791076936) (lf 1116998272247857216) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 140203907735727) (lf 140754065293372) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 10671497351) (lf 3162479) (lf 5369282620) (lf 10671497351)) (node (lf 8855301943827497320616) (lf 131953878761530) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 8255152219) (lf 9298167929425630068808) (lf 8255152219) (lf 8255152219)) (node (lf 974951) (lf 6493884492663606050824) (lf 974951) (lf 974951))) (node (node (lf 12416393353) (lf 1035935126880305176) (lf 1153052355081388112) (lf 12416393353)) (node (lf 1531963) (lf 9297915703657241051164) (lf 1531963) (lf 1531963)) (node (lf 9371954918371161194654) (lf 1153019920025387016) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 70927023726687) (lf 8707854069482969071624) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 811043) (lf 1116999921649516590) (lf 811043) (lf 811043)) (node (lf 1153027620231119024) (lf 1080969474288910366) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 8121016421) (lf 98417297096740) (lf 8121016421) (lf 8121016421)) (node (lf 3424519) (lf 8191345237617185357836) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1543577607) (lf 3211591) (lf 1062939679261327396) (lf 1543577607)) (node (lf 129754184655012) (lf 1144050657881211000) (lf 129754184655012) (lf 129754184655012)) (node (lf 12544308438262509879364) (lf 1117018063457157220) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 1153054011731837104) (lf 130853897093188) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 96766755176584) (lf 3506553) (lf 1153043558988234812) (lf 96766755176584)) (node (lf 11363716799950966136882) (lf 1144024266179592264) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1810525) (lf 1080987070233313366) (lf 1810525) (lf 1810525)) (node (lf 8389615723) (lf 8117261021547782684680) (lf 8389615723) (lf 8389615723))) (node (node (lf 837756402579759250) (lf 1116999920441557020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 68723570860085) (lf 7084387479601361141788) (lf 68723570860085) (lf 68723570860085)) (node (lf 15101321437) (lf 76970377764876) (lf 15101321437) (lf 15101321437)) (node (lf 2105473) (lf 8707556834106585333772) (lf 2105473) (lf 2105473))) (node (node (lf 99517413531813) (lf 900827140340645946) (lf 99517413531813) (lf 99517413531813)) (node (lf 98530627489893313900199942) (lf 7822203205952626606120) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 893035) (lf 96761050193968) (lf 893035) (lf 893035)) (node (lf 3408153) (lf 792718201376342042) (lf 3408153) (lf 3408153)))) (node (node (node (lf 9740205152083657170950) (lf 3391829) (lf 96762392510512) (lf 9740205152083657170950)) (node (lf 16040468655) (lf 131951865495580) (lf 16040468655) (lf 16040468655)) (node (lf 12618104419007622332438) (lf 1080969475765305396) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2056439) (lf 130853897093190) (lf 2056439) (lf 2056439))) (node (node (lf 12147990681) (lf 3309953) (lf 1062970465587003460) (lf 12147990681)) (node (lf 2023609) (lf 1144040758854008934) (lf 2023609) (lf 2023609)) (node (lf 139103322218701) (lf 135798813253640) (lf 139103322218701) (lf 139103322218701)) (node (lf 9372081034554964132026) (lf 792708306576998408) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 10537361549) (lf 107213927809064) (lf 10537361549) (lf 10537361549)) (node (lf 4228341807) (lf 9298059818845317169180) (lf 4228341807) (lf 4228341807)) (node (lf 6778806341) (lf 1062926485121556492) (lf 6778806341) (lf 6778806341)) (node (lf 141304359002305) (lf 792710505600253964) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 3154452519) (lf 131954483134528) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 8412616109902717845544) (lf 745551) (lf 745551)) (node (lf 1639378441399517284) (lf 999897535378866224) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3227941) (lf 990876586591420442) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 548883) (lf 3391797) (lf 792723698934480932) (lf 548883)) (node (lf 3825606697) (lf 1135023667417153620) (lf 3825606697) (lf 3825606697)) (node (lf 129757137707148) (lf 900818893063913524) (lf 129757137707148) (lf 129757137707148)) (node (lf 1957999) (lf 135804450734140) (lf 1957999) (lf 1957999))) (node (node (lf 17985282052) (lf 3514795) (lf 8707863098672456384560) (lf 17985282052)) (node (lf 132503030849681) (lf 136350985748600) (lf 132503030849681) (lf 132503030849681)) (node (lf 15101141145) (lf 1080987068756918336) (lf 15101141145) (lf 15101141145)) (node (lf 16980582645) (lf 999920075568562268) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429642899) (lf 138551552508028) (lf 1071986461069115462) (lf 14429642899)) (node (lf 8120639529) (lf 9150296715071022415900) (lf 8120639529) (lf 8120639529)) (node (lf 105784551419033653416149022) (lf 135798813491208) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 139105067180253) (lf 74772159971336) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 4362313753) (lf 125357413204068) (lf 4362313753) (lf 4362313753)) (node (lf 70922862567473) (lf 1117024659453181980) (lf 70922862567473) (lf 70922862567473)) (node (lf 7449927779) (lf 135800021368858) (lf 7449927779) (lf 7449927779)) (node (lf 9482770506746634698944) (lf 1152998479011282956) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 2483101701) (lf 3309885) (lf 90165322743844) (lf 2483101701)) (node (lf 828759099802157192) (lf 131956697751652) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 184724396580936) (lf 1026930677746794568) (lf 184724396580936) (lf 184724396580936)) (node (lf 9372026984762366017742) (lf 12013142084) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13892837521) (lf 3342703) (lf 130849266253884) (lf 13892837521)) (node (lf 8855301943827363070096) (lf 1026926277821235264) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 6107586587) (lf 9150611991234194735176) (lf 6107586587) (lf 6107586587)) (node (lf 2023655) (lf 630578719991365640) (lf 2023655) (lf 2023655))) (node (node (lf 1269787) (lf 1144021517937393688) (lf 8781713150650979549278) (lf 1269787)) (node (lf 4228341787) (lf 900814493943660572) (lf 4228341787) (lf 4228341787)) (node (lf 1843297) (lf 1112473779751305228) (lf 1843297) (lf 1843297)) (node (lf 141304358985967) (lf 8781650052977196253192) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 1351717) (lf 878307492533633076) (lf 1351717) (lf 1351717)) (node (lf 581699) (lf 1135039058096914462) (lf 581699) (lf 581699)) (node (lf 8121016361) (lf 90165322604580) (lf 8121016361) (lf 8121016361)) (node (lf 3260681) (lf 8707863078881247084556) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9666409167489918369799) (lf 3195211) (lf 8707854084876131860516) (lf 9666409167489918369799)) (node (lf 1062946280693858444) (lf 1035911486843437080) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1531287651155091524) (lf 1135043457082949752) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 1007733) (lf 5369282611) (lf 1007733) (lf 1007733))) (node (node (lf 10109185075051814371347) (lf 3375485) (lf 5369282628) (lf 10109185075051814371347)) (node (lf 1098979476296319140) (lf 1026943870007279712) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 68725987057693) (lf 1135039062526099552) (lf 68725987057693) (lf 68725987057693)) (node (lf 8523833403) (lf 6493992579054663139336) (lf 8523833403) (lf 8523833403))) (node (node (lf 981886983952621714) (lf 107213927727134) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 68723839311901) (lf 7379562406379015110684) (lf 68723839311901) (lf 68723839311901)) (node (lf 140752589668572) (lf 98415686500364) (lf 140752589668572) (lf 140752589668572)) (node (lf 70927023808609) (lf 738667308729532428) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 125906229469349) (lf 1026927929907249210) (lf 125906229469349) (lf 125906229469349)) (node (lf 44535120453701) (lf 9297942731852075089960) (lf 44535120453701) (lf 44535120453701)) (node (lf 876643) (lf 98418102403120) (lf 876643) (lf 876643)) (node (lf 3195163) (lf 8707655920994969059354) (lf 3195163) (lf 3195163)))) (node (node (node (lf 92919001325703) (lf 3359063) (lf 1071953475719954480) (lf 92919001325703)) (node (lf 1450033) (lf 1026907586123563038) (lf 1450033) (lf 1450033)) (node (lf 1108007568553951382) (lf 8265006138411358617658) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2056403) (lf 120952453726259) (lf 2056403) (lf 2056403))) (node (node (lf 14295670941) (lf 107213659177000) (lf 1071978764487606340) (lf 14295670941)) (node (lf 1564839) (lf 9150296712871999160344) (lf 1564839) (lf 1564839)) (node (lf 9298167940976811344076) (lf 135805658841139) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 68727732019293) (lf 9445525674049088651272) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120956816408716) (lf 954870334661230632) (lf 120956816408716) (lf 120956816408716)) (node (lf 8523341871) (lf 9150539909450900865052) (lf 8523341871) (lf 8523341871)) (node (lf 7315693637) (lf 1071933684510515212) (lf 7315693637) (lf 7315693637)) (node (lf 141304358904033) (lf 8781442889593360089100) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 11745435815) (lf 954873085252239432) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 9298059825442386935848) (lf 876635) (lf 876635)) (node (lf 139104396091621) (lf 1112519961656279088) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522857) (lf 1153006175592677402) (lf 3522857) (lf 3522857))))) (node (node (node (node (lf 1204357) (lf 3522869) (lf 8191147092427720228900) (lf 1204357)) (node (lf 97318121824421) (lf 1035945575126450262) (lf 97318121824421) (lf 97318121824421)) (node (lf 7449747535) (lf 900822191598796858) (lf 7449747535) (lf 7449747535)) (node (lf 13503516619794991923246) (lf 129754385449020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 95118293082253) (lf 3228009) (lf 9445804919216218685488) (lf 95118293082253)) (node (lf 106114751766673) (lf 864790094165835828) (lf 106114751766673) (lf 106114751766673)) (node (lf 1008923978503880856) (lf 1080989267780206656) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980549861) (lf 1071977669606621276) (lf 16980549861) (lf 16980549861))) (node (node (lf 7895918115861830975622) (lf 878294296514854936) (lf 1062970465587003472) (lf 7895918115861830975622)) (node (lf 12416622745) (lf 7379454319987958022172) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862871) (lf 999873890375589896) (lf 140202833862871) (lf 140202833862871)) (node (lf 139104664527069) (lf 1071931485487415304) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1297071879068287000) (lf 138551552737404) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 8657575985) (lf 9372080982320913285148) (lf 8657575985) (lf 8657575985)) (node (lf 6912794663) (lf 990890334647713818) (lf 6912794663) (lf 6912794663)) (node (lf 3195139) (lf 1062926485121712140) (lf 3195139) (lf 3195139)))) (node (node (node (lf 4630814725) (lf 3547567) (lf 90165322760228) (lf 4630814725)) (node (lf 163834346553390) (lf 131956831969382) (lf 163834346553390) (lf 163834346553390)) (node (lf 14430150867) (lf 1135017068803883080) (lf 14430150867) (lf 14430150867)) (node (lf 9372026984762097385646) (lf 120954265763908) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 113260302041222) (lf 3424627) (lf 129749620490300) (lf 113260302041222)) (node (lf 417827) (lf 1135012668878323776) (lf 417827) (lf 417827)) (node (lf 16846135515) (lf 9150620998433449492552) (lf 16846135515) (lf 16846135515)) (node (lf 8658034745) (lf 8781280757807751200776) (lf 8658034745) (lf 8658034745))) (node (node (lf 10404368998033204142098) (lf 878304192388087836) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 104466155454618) (lf 1116987276057837596) (lf 104466155454618) (lf 104466155454618)) (node (lf 70925010329681) (lf 1112479277309526028) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304358887615) (lf 6051225687487578062860) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10773348921001831055364) (lf 1008913530995081268) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 55531042054213) (lf 900814494748966952) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778593321) (lf 990890335318802468) (lf 6778593321) (lf 6778593321)) (node (lf 3195149) (lf 9445804899425009385484) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1237127) (lf 3342667) (lf 8781650068370359042084) (lf 1237127)) (node (lf 7449485359) (lf 94568470151196) (lf 7449485359) (lf 7449485359)) (node (lf 16443482325) (lf 1080969475362652206) (lf 16443482325) (lf 16443482325)) (node (lf 1007667) (lf 135804450734150) (lf 1007667) (lf 1007667))) (node (node (lf 14161207443) (lf 3539325) (lf 130849266253892) (lf 14161207443)) (node (lf 417831) (lf 1135030261064368224) (lf 417831) (lf 417831)) (node (lf 12839492372788973043740) (lf 9372081019704308629600) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 16980599019) (lf 738665111048454152) (lf 16980599019) (lf 16980599019))) (node (node (lf 6241361947) (lf 954870333990141982) (lf 6241361947) (lf 6241361947)) (node (lf 95509714830349899919687708) (lf 9298023790048298139676) (lf 95509714830349899919687708) (lf 95509714830349899919687708)) (node (lf 106993846205060452603936802) (lf 76973800554508) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (node (lf 70926889590849) (lf 8117306059743079727116) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 125906229436549) (lf 1135014320964337722) (lf 125906229436549) (lf 125906229436549)) (node (lf 44535120453641) (lf 1080962877890134056) (lf 44535120453641) (lf 44535120453641)) (node (lf 16846266603) (lf 135801497763888) (lf 16846266603) (lf 16846266603)) (node (lf 3326235) (lf 84667093450778) (lf 3326235) (lf 3326235)))) (node (node (node (lf 92919001391241) (lf 3539287) (lf 999895880608301104) (lf 92919001391241)) (node (lf 167130062790702) (lf 900812294115098664) (lf 167130062790702) (lf 167130062790702)) (node (lf 16711950551) (lf 9150485882748046737466) (lf 16711950551) (lf 16711950551)) (node (lf 9224480056518695862450) (lf 122053777408080) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 954862087250788484) (lf 107214867136570) (lf 120952453726278) (lf 954862087250788484)) (node (lf 2023591) (lf 9150395792063801491480) (lf 2023591) (lf 2023591)) (node (lf 9298154428528259072156) (lf 806234502379896840) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 70926889492573) (lf 990866690986704904) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 6375858207) (lf 1035935127954047016) (lf 6375858207) (lf 6375858207)) (node (lf 12953575583) (lf 9371909845535072895004) (lf 12953575583) (lf 12953575583)) (node (lf 59930162274341) (lf 1153019920293822476) (lf 59930162274341) (lf 59930162274341)) (node (lf 141304224751841) (lf 76971183144972) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 15503515811) (lf 1035937878545055816) (lf 15503515811) (lf 15503515811)) (node (lf 1794253) (lf 9371954888128416448552) (lf 1794253) (lf 1794253)) (node (lf 139104396091565) (lf 1153057306105086000) (lf 139104396091565) (lf 139104396091565)) (node (lf 3260715) (lf 1062934181703106586) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1335431) (lf 3506487) (lf 90164517371940) (lf 1335431)) (node (lf 97318121808009) (lf 1144031966183538774) (lf 97318121808009) (lf 97318121808009)) (node (lf 16040845519) (lf 900825490133680192) (lf 16040845519) (lf 16040845519)) (node (lf 140203907735783) (lf 130853897093180) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 918820095555379332) (lf 3244397) (lf 122052099473468) (lf 918820095555379332)) (node (lf 132504104607913) (lf 864793392700719162) (lf 132504104607913) (lf 132504104607913)) (node (lf 1117015867118911640) (lf 9371900862525073948744) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 16443547829) (lf 1071978769118249054) (lf 16443547829) (lf 16443547829))) (node (node (lf 1261038683667218440) (lf 954870333587488792) (lf 1071978764487606352) (lf 1261038683667218440)) (node (lf 16711688377) (lf 8412471988117571960860) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612319) (lf 1062924286836965384) (lf 140202699612319) (lf 140202699612319)) (node (lf 1153060609606910172) (lf 1062924286098538504) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 1297089473536032792) (lf 900827139535339566) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 106115624272048) (lf 131952939352094) (lf 106115624272048) (lf 106115624272048)) (node (lf 1108016365720846502) (lf 1071955127940530202) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3416479) (lf 999876089399083020) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1155205) (lf 3260741) (lf 1071946878650204196) (lf 1155205)) (node (lf 130304007577765) (lf 136355549569144) (lf 130304007577765) (lf 130304007577765)) (node (lf 8043744303020015894674) (lf 1117015864433901664) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 141303419363505) (lf 129754385449028) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 9731940489) (lf 3375481) (lf 1062970465587003452) (lf 9731940489)) (node (lf 1466531) (lf 1035937875122503752) (lf 1466531) (lf 1466531)) (node (lf 14967070875) (lf 1144046260170244168) (lf 14967070875) (lf 14967070875)) (node (lf 17249018041) (lf 693629113432489992) (lf 17249018041) (lf 17249018041))) (node (node (lf 102815008792731) (lf 1008913529384468508) (lf 102815008792731) (lf 102815008792731)) (node (lf 35738222026805) (lf 7084360458003596869660) (lf 35738222026805) (lf 35738222026805)) (node (lf 6510321745) (lf 1112485874379390988) (lf 6510321745) (lf 6510321745)) (node (lf 9445881521099734106302) (lf 693631313126834188) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 125905424130211) (lf 1116999922052169780) (lf 125905424130211) (lf 125905424130211)) (node (lf 11953940565910645915652) (lf 6641611585233067819048) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1621361843396739112) (lf 1112518861339328548) (lf 1621361843396739112) (lf 1621361843396739112)) (node (lf 3326221) (lf 738675005982015514) (lf 3326221) (lf 3326221)))) (node (node (node (lf 40133852209159) (lf 3260753) (lf 96762392444976) (lf 40133852209159)) (node (lf 11879702695) (lf 900805697045331996) (lf 11879702695) (lf 11879702695)) (node (lf 1761367) (lf 7084387492795500675124) (lf 1761367) (lf 1761367)) (node (lf 2056437) (lf 129754385449030) (lf 2056437) (lf 2056437))) (node (node (lf 12147990675) (lf 3441023) (lf 129749620490308) (lf 12147990675)) (node (lf 1515699) (lf 1135032460087623780) (lf 1515699) (lf 1515699)) (node (lf 139103053766869) (lf 1117024664419237990) (lf 139103053766869) (lf 139103053766869)) (node (lf 17114816731) (lf 8781388844198808289288) (lf 17114816731) (lf 17114816731))) (node (node (lf 4093878285) (lf 1035935127282958366) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 8412616103305648078876) (lf 4362592315) (lf 4362592315)) (node (lf 15772475619) (lf 990868891822161932) (lf 15772475619) (lf 15772475619)) (node (lf 14167680481138641207360) (lf 9445471633052583362572) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 8412526037914533249156) (lf 963877535526600768) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 4899512329) (lf 7379562412976084877352) (lf 4899512329) (lf 4899512329)) (node (lf 68726792478821) (lf 990888681219186736) (lf 68726792478821) (lf 68726792478821)) (node (lf 3277089) (lf 1071941381091983386) (lf 3277089) (lf 3277089)))) (node (node (node (lf 6198790635083801870468) (lf 3277149) (lf 990888681219424304) (lf 6198790635083801870468)) (node (lf 106114751783085) (lf 1116985076229275688) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711868569) (lf 9298167921729048674362) (lf 16711868569) (lf 16711868569)) (node (lf 8121131093) (lf 129750358917200) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 116561319952468) (lf 140746078945350) (lf 5838675991)) (node (lf 4362543157) (lf 1080990364607496216) (lf 4362543157) (lf 4362543157)) (node (lf 69825498701911) (lf 74770817638408) (lf 69825498701911) (lf 69825498701911)) (node (lf 114852675792889672658419804) (lf 1152996279987961864) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 14966579351) (lf 1144021519011135528) (lf 14966579351) (lf 14966579351)) (node (lf 17114325179) (lf 9298167905236374257692) (lf 17114325179) (lf 17114325179)) (node (lf 134706081079461) (lf 792718200235491354) (lf 134706081079461) (lf 134706081079461)) (node (lf 141304224555201) (lf 1071933684510588940) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 8486285992611741450374) (lf 1144024264971190339) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925327) (lf 1080990365681238056) (lf 1925327) (lf 1925327)) (node (lf 130307497500845) (lf 4698112051) (lf 130307497500845) (lf 130307497500845)) (node (lf 3440943) (lf 999883785980477466) (lf 3440943) (lf 3440943)))))))
set_option maxRecDepth 524288 in
private def p42163 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4ae6856826f08223e5c95a88cd100609dc13d8251040202f400e8015003e014478a802d0412023c81e87bd111620bc95b815102ca05648818bd91fed4ade1ae82c30496076295acf970f6e4ac2959d0ad071e1054884852f255a151c88152b182be0242956d0ad082a4424956815102ba3fdc957c0d3097e0522956d0ad25563e5c20883e709aa220443f887b111622ac466880910be1f6c13b827b085e094405d80bf1e2a01840cf52ab87ce05948c452a99852025c55b52a787d2179488452a58a52323c951c61b0c8d4a863db889d07d2179478a8f97253f00b4047529d84f64a6e92d8860a533151c294529787d249c294ac42507ca14bc27a84f324be4a4e2209228a5230fdc1f9928f8d621ab4291528d8ade15d482c528b85d619d42cf5289806215d4106889991320ef2896c54322594a1e16181dea4bf497c209854321b14a160168064a507094411b52818c8a1e4a92fd25f0826105c1f3852f07ee0fcc86b87350a5205c40be8fe30a7e43442058f8302a649fc84c47d391561f4a93fcf8324fb02443da927b919649e63e69277865604e293ac63f0c6949ce39a8528a333082c8cc52339136228c465888b0f9a1ef49195271a4c6023a937c6fd02ca49b62f29151012149ae2f2852b110149a61fa926785820afc0145265811a498e8a885e4a4c308240da5197805a465a92fc413082a434a92ec6e90bc9465e1089196a4b7222c4045229806a48a292cc01724af103405252558a7e10ba929d1510bc514ae44588a28a4f14ac1fe8526a4a30ffc20285248c37189430d8406a3ab1ab41bf91d48e831ab43a043378db61c6a167c2bd059e0cdc02181c101a600a2927c3230459490e15e9242a49b1e2c241878e90af215c1f8524b9076216a924c035248f023c21492458f7e20c4431524386fa0cda920c379074148fe0329201917a1eb246cd20111b148f6466889ca4771a4c360523986f21dc41d3523785c60e9a199c2b50665236e46d88d8a46b489c0475233811a000c09b483b919a20ea918d1a5077948be3da808ca45b454c3da5229a4520232915c45909e148a61dd92278f7e20c44215225910a232c42c522382520202910c8c510211e7e3cf880f2411487e081843108cd487635685170e820bc423751cd8d56473290dc2950c9548662288676a42f1a5c2f78718a42b1aac19191cca4270e0c319521185de0b84116520f86360de414f83a08d831aac19186c0a41b1aac360520b81ce03b4278486fa40221ba40bd1ed03b90b1e1598877058e1e8e3d18816a4130acc16352078d5a1b5439e52059182480e4698866918f231c08f51d98d5e4762124c29b0491480646d88be916310c422547ed91621fb28ffc5f70e3d20ce41988c3918a230a8fec6970e39231e3d088c6a3cf0af48f351fb8daa1c6a8fcc5f303bd47de8eb88c0a3eb116407c51f38536192a8f8c7b723df23343ed51ed8d2e17bc2c0866d0e3147ae34d871c906b1e8c41a51e98ab216028f3c373066d479603f83e2a3c71aac34891d905c61b028f0c6ab0d2a0c6436051df91a61f1a459c48701ed1e963d288b30cb547768de87c4a3b7475c3e351d98ab216828ebc8d3101d4756370874090331e9440c82dca3a7120c07b51d1892203da8acc2dd22b21f128e7c1fb0c46168a8e6c68f0d81472e33882faa3931b5433b51c78daa1c723e4c11705f51e863d087c8a2870af48a151c5857a1ab43708676a3870aec16751c1825202128dfc5c70bc946f646d886ea3771b5439f51b9835207fa5ecc4b902911c8e15e83390cce0bea38fc7230cbe1c7a5e9cb1517a60d145ec51b7857a0cda2c5c6990e41161635781f70ac2167a1d4c5850cc2162a1d2c3a905c20e92671c2e105de08aa670cc9919c21d3467151b581a605228d9c69d0b0146c66108751188546be190822ca35b00fc04f51ab873a0e6c17d4899908216f43cec79d113146a6121840d008202828d3d18d231e469644f91a3917a20f2234c6a908d14686205803f02da027a8cfc25d05ba1ffc462881ca33b08f4050519b858204348a2422f83e6168a114c22905c608ba8ccc033232f023c13a91958f6e2334401519387b245b28c8c8cb0fe1463e1d6856f00620ef23cdc08f0f721e6c41e83bca31b15bc2f1518b86260e8a8c4c09109aa461e3dd9185915621fa8c1c3ad0aee0ef28c0c3ad0aee00dc1de517f805e083403247f98f3a1fe28bec5d3080d45ee4458840a2f300dc1d683bd037245de42087e991161fa28bac4bb0ced45ce46687f2a2e312fc203514f8066453c047516f806e08241e9916d809201928b5c5cd04ae08d28b4c037041615d40db51678642089a8b2c31d074d458e232865b10e2458646988b4908b232c422515f8fca23343d5515d8b8e178a8adc2dd101a456646d8818a2af087c04151558fe2232c3da40e5870a1b54072515391961f328a8c8a311161ef28a7c1b70f721f9e45e87e6a29b15c42f1514b899a1a14381514988621192072c6ad0a361d943a040db81b603940145147883e18da8a2c6af03e60bea8a1c37f0dc20cea8a0c423017944fe0df81d1005116960fd85a4a27b337c2d58c02a27716a465d513983e6167a89bc46f0216127a89ac1f30b4144ce1498097049d332635386a9199131561af836118a944c617f833f073107260dd81c900512bde17f830915ed) (ReplayFast.packedGroup 6 0xf9c1f2930521f63e5c86a838d01221ef43da87b71116232c46688090f9a1f6c13b827b04a202f40b8817d032e066c7fb830d084a04dc91480cb019a1a14225811f10cf477c433530582a209bc0639305260213a40a8805107d24c240b8817d06aa49fe93f918d1fc549fe1f483e7231a49fa984c3f704de104495e8529017a0e341d293078c4e092c6125305882e3e44048838d0f7a222c404930384ae09da980c3e91f32435c97fd2b125fb1ef444588a323194bee08c80f2a5f319843368720a5ef1cd431a52f58d1e1c82979c6db06714bc620392eb876a19da414c8cd10514ba618e839ea5cb0d6496fc7f11196209a969c53309a94b261f492d2a56f0b2c07b5299a322226a93dc12705f50d56451927b11163cfc3de809081330264853929901324adc1c6816302a20fa487d92db21ee179401f80d3097222840a688ab064e20b41aa82c323e94ade04c929925924adc0b8838d07d243e487d85e5113a49ec4668ff10fb6066c297853521ee102c0b584b924554ade1c6809925324bac20883e921f6179444e88a1256e23344558ff1100620b413b827b06ba0d64128820104120b0c19380bb017a40dc00e8015003e051c04b81d8a533026485383e925be05441c6929902be058c7cb8f930bca034c25c889d1142053446688ab064e200c416835504f60b0c8fa803b00863ab41048f52a5b3084478a52c98132429c964809925b205f496dc1551fe14b669648151013205540b18ff1257e43da964c099214e4b941f492e902e205f41c692d925924b6c7fb52d981320fa493d92d8a5df1df41d252ed8882135a974c38d013210441f492e925b2227445088cd1156200c416827706b2094419380bd003a3fc425f814ea5d710449658f0ea5d30fa495b92d8a5cf110407b52e5a5be05449708f7502a605847eb90a925c705f495f52e1a5c205f494c52e182a24abc94c52df81323e4404c83e901221ef444588a325b3179487d52d5915620b295bc8a1115620b4953c32b06b14a5e41887be903b00c41dd4099813205c420a83e9103a42ac856817d0bca3f5c44e88a1119a22ac3ed887f252e3bcc9198f75007202fc953815102ae027c20590a8a4670f9c0a99232a52f0fa42f288a1115621fc44e88cd10b6200c3ed841521564a5c7ba92a702ae42a493690b10a860e5c95b52a7882a42ac95390a924da42c42a1839703354a9e1f3853f09a949b6259840b02da1524915481d882a104440e92a7071a227445188cd1116200c3de827704a249b47898051017202fc9588f94a4db207420a92e1254d207640e926ca56f067413d8061085d1f7e45587dea4db02640b8817d071a49b49648155256d4b2620883e91fee3b0c2f28051017e227405c88cd04a24b1e4018276a56f0e3420883e924f6179478a8051017e02e4955c25125aa09dc950c7f111962002936c38d013205c41f4929924da4a842f2927b1e7e49bc7f952a19f2e440c29f92aaa533057c0aa8f3ea4db0fa494c8f3f24da3fda94cc3e907ce49ec2f28f971e2a02443de87b50f6e00ec44588cb119a20bc3e687db06ba04dc0cb82c30192046422c80f6a4f70f9c93d889a903b02640be881d253205540b18ff2a5330e341f492a10bca440c960929910064ad6466887aa5430e3445088ab105a21fc1ac929906563fca40ec09902fa4a840b883e907ce4b842f28ff7071a05549608803100e233445587cf10521f7c09b835d032e0324161811902da00fc0784811871a4b02326c81d10220b7432682c8a543016c13784112542031c4668803256a3e5c1c6815f04ee09ec0488251040208243de80b9207a222c00a801f105e4ada95ac05b25422334401826f08220fa42f292971136228479f88cb11560e340aa87f1105a09ec96a8201041202e47a98015003e4ada94cc3e72591026620b8099082a10441f49299215642c485690af0bca4af445090a9115621fc20a90ab07ce14fc26a815102ae4abc7eb52ad8422019294cc4170132105420883e907ce4ad496592991e2a4b1c2f292df1e214a6620a838d25324b649535299a5320fa41c692ad25c21792956d1030a7e4ab2970c38d25b14b2629f92c8a55b4ab488152df8a7e058c96ec8a1230a135294cc38d082e026495a826f08220fa420584b325ba444c88883a50bca2274466880304ee094405e801d0042101c2ed92991cd61cec30d833918e6053c1958ffaa5bb10441c683e9258a1cd488792db8bca4b6644e88cd10064b0296bc54b0a514b561f4825125a70cac11b52b584de10441c692b5119a200c13b825125a302ec967c0bd259b014406352b587d222742f292b4a58f3c4c78b8f19257b12cc39a92bca58b12cc95ec5490a51026695e83e90132179445088ab10fe2274466874704de104496292cb1de60e9496352cb80a202fc05b52c7900609bc20883e7071e09dc12880bb017a02fc00e80210a864b1c78892c982c61352963c543082a3c4c3a384112577151c95d52c587d202642f2889d119a216c2a192c387c210ba960c21104f54aee2058c21012e2d445ec92bb02aa3fd295ec3e90132179444e88cd1006104495e52bf81a62f6295ed2bd00a24ae695c80bca52f00b494b52bd84de031c05d92b984a24ace1cb8276813342b41c7841125724acc20a91090e8e09bc1d28543255a2ab44f08c212206026495dc4b32549)) (q (ReplayFast.packedGroup 6 0x26495d92ab8826106486e841308320e3420883e9246612e47ff92ab263e3c741e991a6a52305440aa84f509723ffa919c40b24fd1efe04c87bf0dd210642099233096610923dfc41908261efc919cf9f25c243723dfc41b082610441f483e707ca1efc7d18f85257a05c40be8f4102aa0f442b7918d1136227c46588bd0f9a20f409b800307791efe1fb841b0826104498e8735257a148c0b8817d08be104c1f483e707ca4a447f2838d02be4ac491987bd0f7e1ed42f1888b1062232c404884b0f9a09ec09b85ab0b6e001c1e5531d84de10441f3838d02be4ac43de87b51116232c40487cd04ee0944968817102fa49dc8015317806a15bc3cd4355a56a216a04cc355214e42b404c90a90a7e4c5c84c531982fa4aba98bc3e907b64634217930f913a233442d443784a209da04cc355214e10548558417215e02643748411261e151c21b5313888213da21bc40b096609bc27a816b086e42c41d283970a86308404b8aac886f4af40c08436a61f0d5485384152156151c1aa90a71eea10548558417215e42b498790b1214e09bc1d283970a86092c610530f88220fa495e817102fa3f5c919918d213101a61f483e5231a15bc44d889f119622f43f8883d046a00141de406780d2000403352e182be13f296dc2f1073d1eb63d688bd100948c68c6856f246145ee3c78789063e0e7a5cfc8cb10712e668c6856f114645ec1dc4873918a21ca3f0c1ef04d9140e15e833889fb02443de888b11460fa48c6435581321ba41aa87e121f64c3c37c90ff2626102c37484fd263205c420583e725b63fc40b6850325c113f62059319082243e41c68e5307ce4b6c7f88175263a02ec05e805709fa140e297931689fb102c281809709ea2c2c25a84fd08de2c22281cb99173a2e7c281877117414c769558ff0a62743fc2a492bb881612cc93f47e18132105495d87e122021bf488447e181324aec1aa8411263a05c40be931322063fdc1c6853f02c64aac986931f0fc23c54990c88b10124b02989c41107d21bf47f9838d25564c7c9898f10a63f014405f80b8a63b026495d835508224b2c98e91031e2a0e3410883e104f64a6c92a531d8dfa3c441f4931387c2469c86852d78e6a4b5a95dc355082a026495d931322114c6e0288039017e020a98cc16b0972153427a5313882a1be4886840b0dd205b42a692e08fc720c43f152bb882e0d5404c86e907ce4aec0b8818102fa4c4c37c8ff70a86055498bd30d0fb623343e79276a62712cc205826f08224c4c21b83a51cd639b47fd838d02aa05b427b893908ba115498a8406886f12cc2a4873509de148c358843708e6115c3c6839f05be4c5420383b50cee46dc37353158bb6176433b52bb89660d5420580990dd24aec0b5854709e94aee04c86e906aa4c5437c854304de1d1c1d2838f082a10447fb92ab017602f400e802125754c56259826f08224c5495e83a5071a4c5c0a88155236a3fea98bc40b08224c5c0b5814912722d4c00e84070c3a02f298bce6b08223fec95580bb017a008420385db067a0cac60a8097168d4c5620b93138966102c889854924ff05b427a435581320d5493f930fa1f61bf487b527f81320d54987826f08220f9c1c6815f25621ef43da87b71116232c46688090f9a1f6c13b825124fe4b440b8817d261a14fc93b8ff2a61f3e5c37e8f92a61b0e340cd52c9a5920cac3fb92fd8fa604e2970c45909f14a561a18236a52300d41f492fd011d49e600a801f23bf092c0ee435586aa4a52531c313073d0d561aa80990dd212cc53190fb0df249e487f4a6386aa09bc208841725c24a447cb910f071a4ac43db88cd0fb6477c0638a63261e150c97fc1710335477e7cb80990dd201448ef529186aa026437c92ff14c74b8425980990dd21044948838d25621ef43db888b119a20243ed827704a2298c05d52ff81321be41aa86e904de031c02891df252312cc7cd92798a9210928efc38d25c212cc20892b10f7a1edc44588cd10121f6c13b8251017a298e0b8819b0a5e109622c84ee86ab0fa41aa927f21f63e4497f90ce86ab477c137841107d24b841aa8e5321f63e448678091071a1ef444588a31012178c13b827b0aca15dc1288201206e02ec05c818102fe005400f8059262a077a1aad2e104de10441f3841706aa3e5c887838d01224c3c3da817102fa232c93c8ff686ab02641fb86e906aa299c1378411071a29741d287870ee213cc5318523084a11c452f435589d24a4420b826f08220e34986930f02e205f41aa9312a62b0aec17d83130596093c542531387d209bc1258a89231a497a987d2bd074a092c542530d88220fa47cc8e6721ae02443de888b114620242f1827704f615942bb8251040240fc05d80b9030205fc00a801f00b24c2e0ef82cb05f5477e8ef9295a4fe43ec7c8815f261d49fe20a8f952212057c98651df87d24b848ef930b21f5477e13792e123be031c02883f701321ba4208927f1f2e0e3404892950f7a1edc44588cd10121f6c988c27703364c061288171017949fe20b92e123be4c04988817102fa0d541f4927ea6234b841378411257a0e341d2824b1659477e0a891df261e43ec20a9108a61f0fa4986930b9f224c2c867530d87d210547ca90d326174bf40485309a60a43f420e90f8a60b105c20a910aa3bf054413780c700a2016c26380990822) (q (ReplayFast.packedGroup 6 0x9da27ec83110150ce63db88cd0f5615120c3c5472455026619c8099030e104c85b841109fa3bd498f825121360f44034480f8442049c03f44fd882613f23f9d2dd0bc91516108919289fb0fa41ec91a721350ce604c8413030e106485a8f77067205440a981611fb24b8c85943398132104c0c38f77067242da1b3c8b50cb50ce627e909a830f026420c841308220fa41f381870672151488a911d0dfa058c1c685e5113a228446688ab0fb6200c416887f06ba135c16184410fe605c432383668fe70e3496592c11e3918ae1f3862a8a8b02642098545030e0ce441e817d20020e3488b81630656104c208880f263e1fca41ec413071a445c0b1826f107a12fc44f83a50e3e449437d88a3a5522d5a44fc4130836448c20892d6907b104c800832b071a058c209900108224b2c3f9cf1f04220fa41f3827b100623343e787f3103b04ec0068238901f0fa41288277100645cc11b45458672061c2a280988c8f00fc0b380d301f11516323841302fa15143dfc15502c63ff22a2c64702fa05c41c6841307d20f9c3df85e5113a228446688ab0fb6200c416887f06b215141b384d68f9b0cac7624367871a0d7434683590826104413b827b032e094498f8367254e3b121b3c30106ce079c159811b04120b2440788d310360b741958d928f7f0e341f386fd1ffa151409c87cd11962004208827704f60944108931f1e35191e209864702a205540b192af1ff9191e1c6841b08260fa432384bf103a1efc2f2889d114223344558803105a0d64193814f003a10dc8a0481d871a10441f491190dfa179444e88a1119a22ac401882d04ee0d641288327017a202600e814e8c8f1044965838d08260fa432387bf88224b2c20986fd1e360fa41ec91a721b5191e2f2889d114223344558803105a191c1ac464d86564012323c38d06564b04762454586563ff2274c01f03b9137e00f81d88673061c04c841908260fa419c91151f3e49bc88e43398132104c1c6826f082249b404c8413030e13a41c683e907ce0ce40b8817d02de137c37e85e51136227445088a311962334455888b0f9a1f6c416887f0f7a4bb497044df9f3a15147fe43398132104c0c3838d04de092c19c854b074a1c7c61486f90dfa446a19cc26f0826106c19c841125a2092c13584e9071a137c0b784bf24e61932274c15f02c63e7226fcb2d160e2ccc1cf818b063a2bb219cc3e9223249bc7d1418781321064209841107d2061c29783390816137c2749121223a1be41c785e5113a228446688ab0fb6200c416881d02e2066c0a881551ffe12e4069803f08b2053427b80f9066f1a6c19b44e98a8e061a26fc54d030d0ce6297841304de10441c684df1f42057c19c92b089bf104c20d852f09be15241c684b304de10441f484e902e205f43df86f90bca227445188cd11161f6c3de92b1261a18760aa8f4089d30e9496884e902a2057c0aa92bf1e8113a6323824b184a261c596861d09d2101a323d1270c8e1be45a984eb1935137e20c841304de10447cf815f071a4aec19cc7bd0f6e222c46688090fb609dc0cd825102e24b420c3c0990672498c205826f074a1064209841107d2061c890911d0df20e3c2f2889b113a228446588cd11561f34401882d103a05c426f815102aa4a447ff84b901a613c40a68699066d137e20c841b0826447c20883e706b20d74161883d09723ffc09b80c9007e05b407c84df16ad20f61938e791cea102c1958fff02d62d5c49c814d09e2101c06c86992629207613b8251017a007440e815102aa2f647ff481d86b20d741619322830f498c13783a5103a0e34209841b224612cc205841107ce061c0b8817d2002055491986e9065618ae1ac813922a6209a0c3c529030e189c31589e7080d20762599263081609bc1d2841308220fa41f2838d24ee179444e889f119a22f4401883d24fe05f4951815102aa13c48d08441017e3f9440e8ec4a5470e34205826f08224a8c323816d16ae24e427884070d32176c38d52a3a4fa2aca93fc26f086e061e29480bb017a008495292a3030d49f698e8c24a4ef102c374927e903b0f4c40e5263a4ee106420983e92242447437c9263257549de209826f082212cc1c6864d24db3e8495887bd1116202413b825125a205c40be8545200119361c6841307d219340b8817d0f7e1be42f288a1114622ac445882d0f7a4ac47a0888d82aa4a9a3dfcfa50a8a4012326c38d04de106c209841107d24b4429482510c9a1be42f2889d119a4b1a326c3a5260e449a19cc0990836106420984110672447489192bd02e205f4800854524da3e822a2c15507ce49f219cc0990f7e49dc1f485e5114222ac416889d119a200c3ed87470832104c9368e7525561c342a2815102aa3ffc25c80d3029a2f641be83388a8b0e34263841106b20d74161932302e239cc13b827b032e066c12881e706ce0c0498f8f1d0412046c3268545118a2232991c38d25963c7413b827b04a2080410480bb017a411400e8015003e076404b8bd906563ffa0c3cba7184a061c98ec09716a549de1f487bf0bca228c44587bd013249dc95dc41908264ac47cf527781320fa43df85e51146222c3de92bb1136232c3e6841308220f9c95e817102fa4ac47a0815524ed4b861f392b11e82055409b835d032e0324161811901e94aee20d841325623e8a3dfc7bf0dd2) (ReplayFast.packedGroup 6 0x21dc21088b9017a4ef413390b8a7e7034c9e691b4895f12bc25893f188964fbe435884ea7db10c4232844b240621c29f5c8e70a594fa600f81dea7cf4c548b853e5a2aa02428e0c03b238144c60b49130a7c705440a98fd927c3034c9ed53df82420bea9eec0d300764f6e22c812901e54f660948ef4a7af0ed49ce53d588d610fa9e9c3d127891176204871708ba13da9e8c5d322e14f3e20385d321714f3627b814d27970df445353c9a73e19da9e3c20d23254f1601a856f27874edc0464331865e0cc48b053c1881a090c02080a4a77f45a43f4884126d531262c98c48a77b106c2c983c4a77700d49dcc575011e4ede91383bca76b175c9d9c5d50ced4ec692d8274a75f16cc59253a9a7523bd29d6c81b110d4eae2e6881aa7534e5c82f536988364da29d3d1d90c654e961008064a7470f7c94253a18b560f229cfc0d5087d03ee01181dc81eb03ec00b80f4a50b00b4106936b267e4a12260c4c10ced4e76204860324e71c5c38792e124e619da9cdc37b114d4e5e9cb926ca6f3174c11f9378a73345bc9cbd291253d4e560b8939388464b2a9c8c3d1270d4e3e00483c8a71b10249c5c7150c054e2601981a3012645548b553878aea0ef29c2c6e90c054e0e8c8922e8e8b0dfc37087448b3f15642cf53818ec21c7295ec41b25794dfe1f983ff0c0d4df61288274a6f71f9c3dc8092a6f318f430353778fa60fc29bac4a902754dce25184d2a6e3210c9b7d29701194da62ba83d126d14db64228838a6d715d41ef83bca6d30ef42c98839108a0f229b3c6990e394d9601f80f8a6c7010411e809ca6c31cd4291535f8dca0cea9aec2fb26b704340888028a6b3068c11a5171883e45c29abc5c710354d561f9809ea6a70f4c1dd53518f82226a9a7c4a909463f6444790b4a69b4d1411a534b90f2134a9a4d33100fd4d1e3e0889b23194d163fd8856a6571ed404848d3884242d485384a311a54c960d48028a63b12a409c53058bca0fbc26a52dda2a612a496e8136a5e7454c254813b25bb003c3e052bd8b260f22944c03d043e01fa919c02d0119487e2e387c0a293099c05d513b884602ea604c257181144de2e38236a263034c07949818a52239e370837f0a05239610d822305f5234e1d787c091330eb444c48d187be4a223cdc0350f35233635891369197104c99248c588264c72044c413011122f6211898091771aa490f43bb875a0eea1dfc3ad077d0ee61d683b8877b0eb41de44658d52119245cc6a922911ae635186b888cf1aa4233472d8d4a1cb2395c6a50e550f161d783c487970ebc1e543c9875e0f2245bc5a722750b1615982c485930acc16443c7875e0f1a455c35f2261229e15e92f2912f21a496e488f884248ca434c413260920de20f92bc819f20dc0674825906e20923f7c8370fdd1f2e41b87ca909b2314426404f918a013a418c8c510d11fee41887fa8fd720c43f547d790621f5a40dc8cd1035004e46680128fcb23343f24875911e21d2435c88f10d50d9e46983668f2f234c3cb489191a62342445c88b11cd20be445882e910b22ac4724557917a155a3ccc8bd0f31215645e8896909322f442447c191961f023cac8cb0f29214e46588a690a3232c442465b9176196a427c8b90cb5213645b865a8aaf22442ab43f190a60fc240fc85107e1206e42783f08f8721541f847c1909a0fc216ec81f05b91e9e40d82dc819f1f0c06747978f82033a027c7a7009d004e3cb80128f331e6400947958f2a004a97ac3ad07be15bc018932aa26b1abc89a51bb8d5a46ea8e7c6af239d483e3b8920e845f1abc117518f87be463a39ec6ad0e792bde1858af6867b0af419e47458d5a1d1239fc6ad0e7d10fe1d9843e8e871ab43a145a18d5e16822d2c6af0b491676357859ca2731abc89c459f8d5e167a2d1c6af0b45158e1da8562835b0afc0d6446f8d6211ba945c42325e919ae335928aa6871dd490a4cc98d4633229a0c44109e122264558888a67f20ec3d552e1896e4b8298bc3ad262d4cf61f983fd09e14cee12f91b8a673097c17d48ad911622b299bc423266b099c31947b7919a1eda999c04303b91ede3db808ea663014c02a82faa65f10ac42d932d919a1edc048532b877a4ca68d285e2a64f0f3c01a932308554c9601693248f6720c43d9532581124c8e42d927f01194c761ea842a81130f5c2154087810e005404453098dfa1352983c04925094b262a58790a2c30b7432d91611035078e1f392c883b7078c00c81daa5eb016413480b8a5db05e417d52e382ce03c2970c4b50ced4b7698484190836447a95dc16f14ad18760af861ca55f1fe43ea482185ba20dc41052ab86562a8a954c78f25ea1e423e7c8cd0f9d4a9e01180f6a54b0c6c1cf51ef833e21ee8f7887aa46712fc0be9232a5473f6c79d81571ef13f6e0a981611fb54a463d5927f919a1eda93bc1cb045149ce1d98406a4df427437b90a4a4db00b42a2433986720232931c9e113da1d3c4f4487f90fe22ac41f5233829248ae00e80b6a34f1b7c3a04e758dfa17926c9c02d04222e7e047919504f51fc65cf87f09733465413b4aed80a200ec03f49818e6e09ac31a433b857a0df419d48b582be05540b18f429143259c4c3827113011fce1f483e70dfa1fca44fc54109a9227615e833a907b0f34040482d82320b0c07b43e587d20f945cc480b871a)))) (q (q (ReplayFast.packedGroup 6 0x382441c88430f821ecc20d8065217208048a4928b04ce0a940c0817f05f602e4189801d01ed512e2ac8676a86b50d409b53fb875e05cc05d914927f642e43fc841b0f8551262e393510bc5511e41088c8a88b14ac8ae544390fe000c9a554419092207a97dc03107764bec031543f894e129401883d3078e018c07f943ea5f7110497d540d8f4a5032a1fc3bb077a0f1c1e484450aa2458a0c3c4b302da061aa1ec1d5238550ee9658381263d50e62108181259550de2e38234a79705349e5814890ff21fc1dd5435801a08d2a19c40b02d6027a43fc87f26e550c617a826ca85f4e448bb9168a85b05cc10682112046417c060919c86ff1b841bf873ea8570df40a65429884205f49655427818a509612080a0a82305f425f80b70176101c00e82632822053a8a4c0c12291508e8c283f09eef1ea4232c845257905ce7bb817308ca05440a981611fb24f7485953df80a2030c8ab88e527bd11968538f7708ca00cc04687b923464e4484d541d8a8e13baa07c2fb27bf049c57653db825a4f7a9e9c4b30812151c27884f508ae1144978c70f276a4bc29a5c4a927fe14d48a9934aa78b10743e053398b8e46328abc0b7267202e2469c43f0ced1196811846511a6034c853909b02e600f47bb915702a205849ed90b2a2af034c1e8817322ae417c7bb8035075e00f40288e051c12023491493c50f6a1ee43dd9297088242dc42891a30fbe46141de85650d12159c9e990b3088604a404280f704420b340e381bd281e00a41d983b507ea100420186770c161b6c0a753d381a605cc8ab905f097205a45ec893b14be02bc9e953e392da16d44fd53d38812101c2e9942291a7426c85383d12046119484d8f77006a3f640a9808d0f72468c1de8565214e0ebc914844111a64a5ca0e817322ae417c01e93e3024e04849e99425004e24ec07388fd00ee077aa12d0a702e600f40288e051c1200a40d581a9279e168417d90b90ba609ac05e83850c714f4e0b9803d004603749e981dea7c705cc8ab905f007a014404293d301ee071c0de898900514f4e0b9821904421ed48a98f771fb2054c0288e051c12032406893ff05f642d40c093cf017a09ac85c48d3a14e426c7bb8fd902a64f4c85b44659eee408c84d8035214e0ebc0b9803d079a11940b09229011a110422284430f7a1ed43dc87bb252e04a492d884510a2468c3ef9185283e0ef482f856727c6034c07b82cb11a6503ca129422a81f3ddc0b083af1c0a380c7038e0902e2503c0be817902f642d417d8535094610640f284d50336143c42b86c706120e242319160a84b05cc0288e051c1202f4128826904d60bec08b845f08da42d420c83c5283716ac13a53e382e6507c82f87b522a64a5c7bb8161098e0ebc01e80511c0a38247ec816f0952507407980f501920344165813702e202f49e790b9275309a413582fa88cb408c0b9803d1eee42cc9f1846488ab11549da4465a1660f347bb9023213600d485383af02e600f4914808d08821eec3ef941b0812119425c816901a646d427880f302e214bc9d45423a1724f3e3da88450f7a1fe495e800922d51196811941b21360f347bb8035011a4a5c85383af245205cc7ec941d2842417c8598f77006a02343da915308123f641e687b923460ef434485650f761f7c3de87f9088205cc01e8e051c06381c70481290ace12bc232802507660ed420080f7059a19dc38784ef0a5e15342a390bb216a0e5c0ba819a88cb3f642048173007a01447028e0908ca00a407b81a103560b348b592e1279d11960b980511c0a382406493ff026e42d40b884b3016e101c03d8464a84304a4a0fc05101864a22a0ec4110842108c85a90b9095a173442b541b9eee426c1e693c5216d50660bf818105f54ce61c09338a2af00f402880c322ad4dce29a9372a82f05a4a0ac0d30299504e203814d28231b8c2815285a4fe48ca232c4b30086008c06a81df059a037c9da84f109ee152436b871a82e705cc77a928508ca429aa07c17102fa066429a90b4a81b233c38053a982320662232cf77005a058404687b924024f1a0b9d09b1dea0f7c8539023250a426ca0690b71dea3ddc0168161011a1ee4900804900c6046c9838201075a010c8d183bd0aca0eec2218173025e1ed44228e03275216ac11f846503ba21c40d087970f2950367bb8ef5005a0584046940b8f7250268d1918ea80f07140144173a1363bd41ef83e321364a14263816f1eee3bd40168161011a1eec8c287b9234648043da884522a60eec52f8441018e010c8538049260e018c1038213023605caa02c0c925f5500e2e285e2a50b3bd494290a6a8030b840c153ff82ea12b409b528587b24a129fec54d09dd4a160248f7721364a148598f771c0a382481193fd1fb212e49ff815108b2010c06991b501e6053407c817b02f204ac16682fb00b206a401483b3076a0fd433b86db09ed4ffe02483af005a48a404684410f7248040318119008644c29fed0231eee42cc0a9802d011a1ee48d183bd0aca48043da884500924f1493692bd216e417c85c840926f14ade09592b688cb0f241e5841908c94fee128826721724fe62e6823491a7104421188d30b9a42e29fbc05700b20bea89bc327226d4fd60bd92ec82e704647bb8161098e380c7038fd902de12a4079801d019204dc0b8817302ea062c41090b509a6) (q (ReplayFast.packedGroup 6 0xd4046535580724d5498f54bb884602e2a13c40d284d476e211931e8c470b248ed811e8c1b47840ec46058c0a0fe430645a58c461692a5cc1ef044d52de014926703ea0bea36cc6d70db2101aa5ac36f0e5552ce00a801f03c152c612b8236a95f128c3e154ad879e10a2859c0330ae242caa55c6c50e5532de3428309069a4822657c7630706189c8dd4cab8c3e1d0a5f6c13f06752fa66558bed17d2169c5f34cab995e16d42d78caa995f32dc2d58caea44b105421392250a1952a68c792f523460fa442e842aa94f174c30454a58daa1d02969c4a325a5528e259841f080d5286019808ea93f4af4000808ca93b18f42118632a9370fa42f15499882e10aa8a7c571229d514e1d79452a92f00bca2c9435278d52562988426a28f1cd48a3549380924af4a48d2310111523e11e80a4a91b05849919458a91715349a254898b861ba4304548782d6028a8cec041233949469288523070a1cfa9ebc5d327ae101aa1fc049094650faa15d42b236952160248031075a1eac423885b00c60f1c214811b0a72064404692290f724fb48d18689077945462599150a90710143035481897213c2a3fc40509e151f602b91aaa8f700fc0b680a4a8f3114422b93b4a8ef12fca3ac167236951cea38924528b151c6016946f82c202329b0c41f26c151b68b9927f0b8e206c048808f026651ae0028238a767183430386d7276551a63cc87b8a8cf128ca11541188425042a32c2510175518e96e8858a8c30224a2fc85b247a178aa2ec4a928b71f0442c54598a7e10a2a2bc5c70ae2178c0db87eb8fd62292a29d2bd0b8a5102a1ec02f278e2314a1ac7b310c54efe2e393bea7b31cd429353bf8092104c462885b10b2217491e88452402178c704ce090791426e019909aa74f49fc42d88c4a69f08348a753458e2a13ba918c84910b9460e2e9863d04ce108c94593a70c0d45de1aa84d8a2a3108429250b790c210aa859c5e322a2023a853c02d2137231482fd245011d3f66462885b247a457277ac4a9103538262d591929c0b00e470247f1806e1fc48c14e05817e027a41ec1a30f5f00dc2ba916922ee0ef2186c7f50fce45a20b9c3ad2461004e85383af02e60c3477a8039002605447028e0900a202fc04f809d07e60fd4205840d25964c7ca1d90b3216e09440ab934f1fb220f4069905f005202640d085c7268a50da186c1730f5e103418690b6a04720ec1dd47afa136408c0b9801302a246b406087af20bd45be2e98634a13705cc009815121364f0485c90b6a2bf0ff405791b4a16b1a7ca1e41b7834606da416c20d22bd004e0b98e051c1200fc009882d1dea014405f91ad013a0fcc1fa840d25964c7ca1d883d216a01fc7038246a16b20b49ec4e07844208640e48e0381a20bea41ed3df04fa041c576482d861a42dc0b9803f0026103404f80c120be4f0481187afa136068c01893be8ddf0ef442088430fd21ecc0db800900c915a69bb813a865f03049b1430da172426a009c173007e429c84d8569216e10340098ef5017e509c8d4945720bd06d6374860a802715a485b909b214e05cc0098097065d004e84d8031061a42d40b9816d2166429c1e9887f088201242b490b7081a0ebc0b38fd902ea14d401f91a90142408c12081a320be08248b787ab0f5e1f9400987df036a032441681988ad305cc3778ef5017e01440b690b321360c3485a90a708320ebc0b38fd902ea14d4254803f1c06381c2e387c110ae21e43eb84d3026e110c2228003000e04a441e85688ddf05cc0b690b321360c3485a90a702ce3f640ba85351c06381c024803107a621fc22184450ad310641d784a90b8e1f0440f881b10ae20e443c8849110e1f5c1de84d50792144409c85690dde1bdc1b58367286a2374309872aa2bf00bc2b893c722be06da186ce091c0a0c340b9943908424b2c0bf93df20be02fc853909b28a642dc8d49457a046068ca17545582522bb2a17c037285d514e0b9816d2166429c1d78e091c0a0c34a1c8421259605fc9ef905f263e09440b881671fb212a42ee8099286b171c42b87d70ff650d2a26d177036d50b68d780f6a7f700a406f81e0a173463c42084df8a564ce2186d09b1dea429c1e98049006205cc0b690b3075a10840b38fd9095200fc7028e09061a42dc19780970482090c82f902322de068c10487ab00261f9441d93ab019206d41dd90b90586110494580f70256048c17d818104d602ea197c173081a05b485983ad02ce3f6425484df27f61eac95a93ab2172174c303860b0c760cba9d5c41b27554fee0b9840d007e0f4c0248031285a019226fc173081a0f4c0248031007e15941de8843285a1ecc032432f8dd2227c85d430da1363bd485383d3009200c40b9816d21660eb421081671fb212a47018e070b8e513482f80c109be08f4811857703460ef49fd88411072210c0b887e90ff2454c3e087950f6604e40db82350836032c031832f061a080c8cf544da136171c2ee817302da42cc1d681671fb212a404c934689bf171c2ee909b02e6030426f90230aee0ea454544df82e6030484d8ef507a60124018816d21660eb421081671fb212a401f918f1072210c3e087b30836018c03290b902320804133944d017203bc26f5451a2ae513e0bf80b6a89b05cc060909b1dea0f4c024803102da42cc1d6842102ce3f64254803f1c0a) (ReplayFast.packedGroup 6 0x23c048802b02a2054c9f08feaa963439c86f862120da560429f885b10c649fc3f1958b1f165624a58558b82c20242ac4ca9102e2544c9c98f08ab0f09d41838276ab0b068c8b540cb819603f409b558382ce46b298ac677262a0ed4a5155818a7e10b2abfc4a9065655dc0069464a6434c84430557d880618e2a89c62120da544c430925b10224282a89d0df01124352a58d57321412ac62e694b0949b01241eb8a4d01112a4e205818695231914310c62121be0f5486a46218c420f8c5484621a1422ac43108f8b21be2a4c0b3816d1fd6439c25492550a7e216c42c92b509aa1bec879863f21e2105ca5dc32b0b9a4bca9e3c119033d2a4e3108f8b018a2a4ca91828307e64c7a8c9c4a92aed0d561aa84d4952700fc5494f7789ee120427a4ab18c423e2c0a8803f15260a6c8d090a102c6439a549c0c10139188686f862101863c245498ab124fe105c42d90f1085e18fc2a190f28c43437c3108f7710b649fc54994551e113ddea7190d495c3516c2134a919522030454890df1f162b845588c8588264352558cab108552b860618f0895232a4486f8621157614fc2a190e721e618fc878841723423e2c215885b24fe2a4c7848129010d2ad638f8ac495232ad4784862100a2030c5488ad584ce52ea567c4e301f12b365a782a314bd2ad656683f30a5e437c3108ab514ee10bc106885b10b240cc93f88451522099c31f80b921aa005400f84132a9e2a4c2d78f8b158608f43064acda1be14bc55a862114ee10bc106885b206649fc8ce8f8b152700b45494ab5818210bc7c58ab190b600b493f8a93811a057c8504a918c861e0453b8ac30b6a16bc55e8a53157d2a36016951295131d4c64244e9802a13a2537c02f278d22be30b87fb115d294e2ac859c949f417c2154a4da86a0192310c29505120a8410090df0c423c245268f8b21aa0f5c0449435260d293601f80a1013a0fcc20580b90176439c022817121aa0f5c044885b10ba1f3c90080650006059caad8fea8c43087c1d490df053e0a5414482a104de390471e90d507aa104c546860f0c7e43cc2a1842f10c221643ce8845149a163431083c9008a02e2526ca87040201f452685bf0b2e293c2468a88949f2b545498ab514a611d41b08395159a03fc8cf4a4d8d6e293c2d38acf155e29343ab875103122b7c57080e514dd293e1e283c915222ac452780ff009a0d848cf4a8da1aa43c4117859315190fb602483d91eee464a1f5c3eb001e0fb4abb832b2af71f54abcc7f9047155de195815d027555d6205816b2a4555ce0b1930caae3034409080f6aa831734aa0556f8afe15f433b556d8d6647842df85bb040215940ed556b8a6255a620a842ca4bf10ac92f842ea90b104ca42548387ee520a1b4c2b506d22082ab3c0312acb216c42c885d107621149008e090779558e20b842caac315fc2be92e0a9b70f6ca6d94faaabf171c19583f10f861f4c3fc813b001a5312aaec38d04f5556e2548157026d4c260b1853509464c22a32d153232204e4119817128c9556601883dd0775555e98f9555a8765332aa9c0350775554620484050bd613daaa7c04907914d060a893408673058419c554da2b632da9b7c4d526de220aaa5d22d0119522e0b09187a30e0242328c4b3089f1024a454449889e19442245549820622e2aa3c4cd0d0a113aaa2c3050d7152060b59480aa870bd411655418e4e1852a9fc32b182954f62a1842ea2a305f48a8553b80920f4c03155398b6a309aa9bc023003203da953c043254e0782a9ac079018d54ce04b824aaa630a8c1d2552f86ee0c72a96c85f085154ae0bd8502aa53216c1ed8428aa4f15448b0552582a652f2534c04921f5299608193ec863b0c741d14a5594d229942da8a54aa4700e404f552187ba10a28fbd1f70591547e14b83a4aa3b1ee48d1951b806e4daaa8cc04301ee545e01181deaa2b0f6c215551382be0232a88c67f0d71543e27186990e31303628d83850e8501560d48401007a01540144c0b98163034594833f165930366058341068a30328fac23f294d307615d82c123e9302e5958c0b06963052609d50f1852304c19f8c1caa1f543c60a83471819543e1a1834d1815543628093ec820b04240828028aa17492c214550987ba00c40315507806a023aa82c3db07c2340a9b2c2bb05824d92a81c031005e369aa80d4ed29de3c0aa7fc7d310bd53f693f885b085553ee2b783db077953e631d94a6a78700d49e154f7821e00a2468c3ad11a153d635786ad0c7153ce3d1865aa9e313fc45c4be78ae22f9aa77c3df07b2433aa76c3db07aa0f8478054dba49610aaa6cd4db29b153ae20283f70c76180aa74c7a311ad539e2d78b8aa9cb00d491a83baa9c7104c21554e18d5e1ab431754df808603c23cdc3ad0f35537613b8099216f496c85b54a987ba52a2701c04301ea03cc15d8e02a9b7536c60185b719b9536e2dc85b317f553665f58cad0b6a32eaa6bc5c5082e1f0293ac73524e9461e8c384d2a9ab128c20a881a89f31ee493f91a310b60eec21484410a5e13ce27983f709f1534e0a98090a9a31b6c5f654cf806a51ba8b3c081010607bc8b354cd8102020c0f793daa82305f4a088021016d509e01c9426a7bf05ec0bc93dea99710348d654c9a48a10b2a63c3cf28b153162e38238a98701241e354c1a4960eeaa5fc15b297b))) (q (ReplayFast.packedGroup 6 0x102401a931308220ffc21086070c12159438787150e7a393c5688e891ce61c9c5754ad1806a2b44afb4e4f9c9e3992989c5330186014415a80b701720e041289313154f229c553531388120ad415b86090c0a170c2028565262608eaafec2b5056e00d4047915504652b4601a8ad09c9f3a0c568c8c5079e5792299d5fd2c0218f432094bf00a2030c9ef841107f61084b03960b1b223a247278e7301a600ec29985930a9e00a42c28ad0ac17574cb04c85b24fe533ab03ce831c3a39940b29326ac0357f4a5f9601006a18dc9ef83fb07fe181c30485650d2e581caf380510076034c014855d2842161ab03ce831c3a39941e78165278558161de9603a4965252b00c3f327be57f2affc035011a1ef441782b505664d041ad85650dd21812afec0350c6e57b474a53dfa97e0ad415b93deab4b4914ac053df80a2030c9ef80b90b9a094411d87f90f7a533a9efc0c300a202dc31b82b119de4f7c6ce5541818602e2a26c037289952ee0ae94ba8c470c0c31154ef883a5502a63c413298d524e1f09492a95f1054a575369806e4da29a5c15726950fae00883eaa93b0f84a77539184ce52722abc03727210ec61d88556819f0ae4067479785721e5aab8c03b2ae1567618295a4ab2b0d94ace436b86d656529aac0bf26a94f5625d93d4a293108c8a45329a6520ef2a3dc40b28f557ee1ff8608a62700d43fa87f923461ef41df94bd02a24c4aafcc5cd047157de72783db2beb57942154ddf9bbe57ce04790bb8f7a20bc85d55f18b9a577aaf7c3d1257957b615a82b72bd71734af4c08f22aa08e2af3d5d91b21579692583bcaaf31ef42e69578abc715d49a055e18b9a1fe4aef5341806a4d02aefc2b5056e08e2aeec16927b9576e3fc94c4a683023c3de87e9268157661ed83bd24965262ae9c3db2931572e26485e0ab53128c28755298b9a14c41d694d52a5155561db9372aa171a7c2c054bf82b652fc916946985720ad49ba539585720adc01a94692979484e909862ea6830adc159803303714afeaa99341297943361d69228a19714fc26950c782d24afa861c7f92b5142ee15a82b302be0e341a950b180925422852c41307ae553a7f0c4b328393e0620b950b2721061e0c390ba9dff3884ac04187830e0f548584e258b262262711c59315c5388642d87b7a4fe562a0c3c18710b6574a0c3c1871f0242942efc0350f6d061e85d95cb218e061c8d090c2830f555442d885910761f3c95a853f214a388c7f084a902ae134c26a8685108a432c1e681871dfe388471283ad0886177c1de90b10002000c95e955b272a4332aaad0cb079a10aa911c0510072027c9aa83f32aa9432e86381871dfe00e40289222a18f061c05f8efe9c4f0f3c8c04e23830e3bfc01c8e271c4602fc0289429218e5764965931f299a0f340b395230816004c8618539082a128c0c38eff017e42941d69523081a432c00985c715c157660c38eff007202fca1490c707e6108c04f8013216243340b583af2186128cab593ab10b51f9e3f387f4abaf4d5c42d55d581ba00a226dc4db080d525620a9494830f575485281871f0200c482f55d5a14a004c1ee95d3a9c642c2ae4c4a309a94d3e0d18575269d520620392eb87664baaa05c0312816023a815c5ab2a9d061e85d902b2186102cae4902b2186102c85295cb2a42216c41d955908824f347f09481030d4f36205816d01a612e49e69474a9034294ae595212056216c41d955907ba00c41de868910b221441d68e211c4a12b40ba881b0a1e4dae288855308621b349f8502b8a7e574c0a881571fc240ac20a9480a057574c0a890a50062548442d883b231e4dac86593c12055574e85283dd006210bc42d8859256a20ec1de85652ba65752a06c04525f5177e26a87c10bbe154c363940cabab429401883ad231e4dac865902b081a090c9e081671fc212a43e081b589aa170c0da55d3a14a0f7401883bd0aca0f9c20b84d5219a1ba48c7936b219640ac20685d32ba3090c30555cf81822b52ae6c1672631572e20990b0ab9314e40c3c187218d515e0179456a4db49b4948808eab8f0ebc25184190f8157163198631070a176cae1c51b0e8157061ec9452a8af0834a2b55bf8a7210baa96c4d3082a4614a965481a632431a9afc40b290105160a2935ea89b51341de55bd81a6053aaddc4a3278956e61ec92bc8c6f01440618ad48c6318dc1ff86308ad30cac2e68568ab6f034c0a355b588da1492ad9c6cb0e0556c63459208ab5f22d495155ad8a025522ad5c3112a21474e24891d2ab531ef404755a7891603c2ad2c6810589568e18995a18d36470aaa2c6812a89567e1c18742ab3b1d34acdc6c50e5956663439208ab2f46448a9823704660fbc006813aab2b1b3c39651f58c7a47d2ac9c3770745564618c86952385563e0ac832b01260d6c96ad2d50f75563638a824aab134c3c2f2557786f646daa89c9050051490618f876d248153361c094cca96300ec91153e18e4a117c291519584f64654048529b8d221b02879c4a9065655dc9578ab0990b0c8417d402ba1be3214a5895131e1200ac7c58621817e4682015d0d521be3214a58802b21da18840be8feb02a62a469d380908c43437c64294b12a263c2401590ed00a22a44310906d106e450487982510a860e5c216929b04ed00ae64295131e1214e4216885b24fe) (q (ReplayFast.packedGroup 6 0x15c0bf846d01a2048c08b4e4f8aea068ca264e1d83464fe2708c4090c0610142774e0b87e657ea6ffc417084d379620d94c29bbf104c6ecc0492acd374e320842104ce174c97b4dc1abca56fa6d1c4151b2312b43e04d17854233fe14480b899db3c747908ceb894617349e248318f7248043da8845083240ac98347ff809257ba3fec0c302522bb411186598842014406194508caf12b40ba81388ca7135426c83e7076e10a216cc2c1057a053216bc10d020e537a16ac53922590ae605b817922ad0ade1e7842a809f013c15c8035011e49fc42d8ced07d2545212ec3cf29c5017e29b8428809f00d404782b70f7a20bc3fc804f098e0b5c16a82b50bba08ccaf8825d0ffe1ff4448805f05b10d6e2a1818685b3195c32982b50566004c0af835b06a60e4437f405f9062131c32c865308960f6ca72404f809e017c15ccda30025017e1378cea809f0b6415c82d705aa0ad415b8035075a023c3de87b524fe1fe43ca885b00be3704a5f95df2be208cc6c883e904ba531c29f9521009e1ffa02fc035011e49fc42d87bd1b82017c6ec94c71ba5017e02f8035011e1ef46e09383075a0adc15c87b50f2a011493f885b0f7646143dc91a310a220bc3fc82b5056608fc67f835b0502345c7378e732bbe099c211863d0ba6450431a84a30a6a0fa40b887250a21345e9c18ddf1a2d0a06210817d016e0a0405e4d179a2e0f74aac84cd08520fa4aef4d1799ea345c9a095552929377e9ef841107b6516267fc035011e49fc42d87bd0ff20ad415b80131d0614fc11c863707d2548467f4dc1905e1fe432b82d705aa194c15a82b705661774705815f06b60d4caf882330722097437f88910ff9368e01a95f29b0b024c96a83529aff088403f4533806a4dec8b444c18986130209dc3db085d017e299805f006a04ec6ec95f3002504ee02f80351afe368caf982b9056a00d46c28153011a1ed48a9813b07ce4c9c6ff4da380be35fc01a8169263257cc01a8c5f1c2135fe15c82b5006a371c0af808d0f6a454c6d18d7f02760f9c9938dd29b4700d4046927f10b636546f28d9d82fa431a6cac5392ad114ce02f85331b2a376400990bb299d365602f8ceb99d614ca690c3bb19df492c2174ced856a0adc01a95e899d70ad415b94cf0f7a49fc3fc885b2b020fa411c4ce790b655aa62fc08f15d714e420a94c88a6700d46ef8e0a80bf14cc02f863d15d60eb470e815f1a424e525a1c7fb10c52bd6a64808c954f006c01381d88677108405e41cd87e60ffc30541118d3e470a02fc2b100be044429982b5056600d46e08aa72bfa094415482ab0402085c0e7821d039a2a541b9833b05f6015c05a4aa78c0a1ba4158805f0222370474a84090e2a181c1ff8aa705520aac05d821d2b252a9e15a8263154d044613384230ba64e4456a863505520aac05d8111070a0c6c8a2433b85620acc10b81cf05f623d4088810d227d07366738cef07da33aa02fc1cd00be159401a8aeb1c9d017e02f81cd075a520c30286e91d2a102430383ff0b8646d405e801d008a4e540a8815f02a6317a02fc1cd168614cc01a8171015a399419d82a7070e2bd42b2805f02be3874aec801295eb18140ed87152bc10cee29981cd1cca02b4053941f168600d410e8217053a0cec2b28d9502f605e4676433b84020ad401a86050e1e1c5457a833b1b0a368c1c88c1495eb0ac40bd8af499db0ac417d8ce719de33b4a498cea9b2b579c6ce4c638d62044c17d4af5abd64bb20e6cb43075a099c2e99391039a45040228059272a4764a419379081236520e6c5d30846099c31a94e1168614cc15882b502e20e140e682a7070e2bd42b2857f0afa017c9c1815f08124b8400994a7080e0f8c1ed88a7138d017e15a82b3006a0eb4046939527861ef43dd882f0fbe065c02f835319fd2bd630281db0ece57820e6c5d30846099c31a8385014e4e4415882b50566087414e9145233605e408391b7039a073c4d6913e839b18149bc8af507ea06f40e6802896873704af683ad0ba64e445a19141003a011402c939523b205440a9815f2906317e0a48d849687174c21195ed0c6a4e4415a82b3014e0e14aff82a7168615642c3865f0d3e317a5a1c2b5056618145a195a318c557fe1c28533056a0acc14e81f304560c541908af50c0a15642c3865f18bf140c6314af5870a0ad415988a701ca317c57a819518c157de32f866d0b0d57b61338dc1806a3702af5cce719da293467551b5856a0adc01a825104c6229c8da815102a6057c0a58d84abc302b41538e9d8626564a74ac2b5056600d49c1808d0f7a1fe441795f106b638726e0ce8302be023caff87bd2bc23702741c2b5056e00d4af58e1c9ccb05c415c82b5006a4e0c04687bd0f6a49fc3fc915310b604d4af88e829a4339940248d209d0734847418e951b3a0f740be94951d3946d604687bd0ff208ea6cacd9502a246d2af1c5752bb1507e15c82b5006a054c04687b524fe454c42d813527fe05c405e84211d3a574c7394bed85520aac18d822a96870acc303860507e6102436d95a3017a4e0c5f68b42a707057c0b08e0a9b2b05840a98d949cdf00d47418e6f2be205849c153138d2e161a744c12115d92b462b2815f278514ce2998ad115d700d4af64ad18c8218dc06180512bc63704a0f821f2bfa094405a952f054914ce31b80c30a66) (ReplayFast.packedGroup 6 0x8bc1108ae327ea3fdc9a5861122114d2e05f842128724d04b23512f817e5152847ce5f007202fc028842323b64a2ca1d825127b601fc11093f51fee57ac856500b806e4e1a5f9d34b2016155c80c90950b26191405f912f211e14e4adf8859108a57bc00083bd17e64a361178ae297e700e405f8051263601fc247849317e616d4666512f9bd602fc21094392682591ca2a500b8c8a104c05f82b71582218c3f1964d28aa08bc571900b07522b6c2c9928ca017014401c80bf1216499c0b8822104324fd480546119b2214e425686110a21402e2c9900b225e14e4b0d90c8ac9b014401c80bf1216499c210943926824c7cb2683a915b659440f78227064608bc57485a715c559461d48adb00fe29f4249964f8b6a2ba2b26d64700fe58dc53e849303f62ba4b24c5af15c54d2e01c80bf00a2108c945943b2c9237ac2ab90192c6e591c086817f02f2423c7e791a12116592cab884410776000c9a5564b837a071c01483f5014159268ed8251084650ec05f928b00720144b25842323b60944a1d80bf251600e402896492c6d555601c80bf00a2555447e9266ac97590cb24c201118a59169d88860ac8701fc9ed92671b7a082c477563780fe4f6c15d82bf0cca19d42c081de8d9b58dc7cb86cd1eb635ae462924b0aad1b36b1b8f6d24461b347da949910c222b47cb84131acf164cac946cdac6e1b34135826904a23db47cb805124462314430925b2c92592c1f785cf0ba235ac7d78f971eda14e44628859108a218492d885b1076104c6b48d6705f6045c22f83c5078e00041de8f7d0b5655726b3cf97118a216c95a803d2c8a0b2c0938d671f523d1c06980f729be11040a884d2a2e3590c3d3804d079135ae7cb826904d6592c2e885cf07de09446b48d6b0246591a6b5cd6902460bec1658d671e8e45c41258aa69acf3db4af58f97118a218492d885b256a359c6b596451f5214fc0ab84d309aa110c222884d11aa4acc380564b918a216442d917308260eb4b258faf29aa36447d490c71e8d592e7b682512c9a592c7a3564dabce0c9c11b564babd63df2b24c251007a35a402880ad27b64b9e03f820104e91b36028914102e2108c30796371eda3e5c2098d671ad6016c91188c510b62164431883b108a21443f1964907de170c9738faf0a72143c288846108c61c9436686350c72192c2c68747079200041de85670ae6213442788df0f421cac1688389023e0672973c051228205c46b4817f030205f47a392e72c8f088410c82faa5cf3e5c462885b0f9e4ad401e84131ad2591c17d82cb024e59147d4853f2ab6055c26980c925cd5926b1b8f97118a21640289141082635a41d69649044208649fa8f471b2250647d75649ac6e3e5c46280512282104c9118859007a35a47cb8051075a1f04b2396491f5e571c6c88fa91e8e5914b1756499ad205fc0c0817d05f63d1cb2284a91f51591e42c884510b620ec0d491b90b1a0f2400091df877a15948ef56458596049c12584592a6e57eab21c5970b561e9c1c4827884a7094c12a87a6ac53171c6c8561d815a58744079628ac830e34a6e563f820e0beab1ec2cb29bd58deb1b96391ec904866d18858822f04840688116ac4f0944b13563b82ea586ab1bd2232c6d58e6b1288c4ac6f4ce429588612c6b026421556338b8e4d62b13c56f0b8e589c0029328ac6322b4ac9562fa7ea431ab16c5c5265158ae254955eac533a240c15627a6724a64a1b5625a61e4ce2b11c37b04d9587601e805102fe02b4b0e517182fa431caf3840f0a06176c8b8480f807a0144056880f27e9564e2e69592abc3578499c56218a421e32afdc03d044257eab0fc02303b1587640782faac3705549865619872e1d7a911d2232c2f0f6c1e88e52a88b15dca22522b884205f4915814eaaaf0f6caab561189525842911d2232c2b0f6c1e88e508fd7171c0db87eb0bcd584e29684790a51186612b8618abdb153427945e9abda17a2b08c15709a5583e00e840b02d62f64053809ea847508c984560d88b24f32a33d4672611582e13581812281581e1cb853b03355806ae38879261157fe254958129ae2162afed4632b0157ee16581d8abe705541958ab1255e195aaf8c175095a143aaf6d5ed04f549ae98486fd24d557b691e8802aabf0554aaf55eb871a055419582772b2e2002af4c0d302ce03ca0a5c16b0972052aaf3c4bf2b79578694c916aab27095c30b557983420772911c3cd2af2104421083db2aae55a405f95932445577e0c1813d0051564e1d683d121f643e42b79449095a128c7f8816b21ed55e61e683db2aae5554ab4c3d107be3c3aaabc3d11f21555602880bf0072555aaa8c1672b6d55061cb827a90f7058c29a930910f64c32a5fc8531001513e0af819aa82f12e4a0b541f8a82501e1c8819aa7f3014401e92668557098c05d837705554f7e0eb940681f7005c07d53c585760afc0f053a5843a0b2c0ed5391808a4e94274538380a255027edc08b116a3f6a9bdd5bd02dd4d0602b944ea5db12a40ad84d4a5ab15d48245227a086387488c480982fa20248a051b587c623f28cdc3f7080a1822896c05922ad44ae13180baa17b102430295510c1542ee0a8815f1fb64c6485e502b8126489c1dd4e95806a0564195957901253a0e20b8415225539ce20b84131e2d39be20984151e25399601a8a4e8247))))) (q (q (q (ReplayFast.packedGroup 6 0x406621893ef11613cc642d883b201537b62e285e49bd7572c1dc4bf3840255721f2c4b30dd250720b9cbf31bd656fc215842f24aa104c2978f1107d24ce40b983e5113600142209191298a4d7c6f6832b15263b226f6ca931df137aeb128bf29bd31bf40b193049bc7067c1ae80fd0c45347e205816d09ed2fce5f98d1f1e61360e002917322d5347ea4c886124b63bec68dc38d26052fce78a8bf304b931de0be947497e72164422886124b63c54209842317e6170c2e785d11a3600041e4858d1df60e34aae827704a208c4319863911ce16bc1f1864b0ed231da68dc859108a218492d885b1076104c1de8de30096346c6c183c49a37216c41d83bd07761a24430925b1a3e346c21883671df60e34aae8277041e094a6f1c85b10760ef442c884510c2496c2098d8307912fce78a885b075a104c40d84a122e62fcc0028efb04720c9c1958ecb1b9b059ca0a4d838b56557477d4bf390b60eb4209881b10c2496c41d8d1f1a360ef41dd868908663bec1c6955d04ee2164422885b22e6159c10785ab07920024025823904a61b4c1b34a718062203e20994da8d9b10c48b042d78092078a09ec069027a42e4b1c8eac827b01a409e8eb51eb600c47b68209149a3e5a09ed223027a3ed420b949910c222b47da8f6d2b26164c7cb413d808604f20f1d567011104f60348eb5018e488c2118f6d027a09ac7be824b071a2a141cf831b042229c209ec0310172007c7cb8089149a216c100883b23bd01a69118069027a356474081e31d0e510c6ee41e3a0323a0209ec0692446078c09e8ded05ae37bc2e282f705e609b405f82f305f2014498f80b5084237a40c18dcd24d655d46f142d7875a37b46e685c723b609449c984231bae104c05f82d702fa55d46f4926b1bc50b5e35682f305f21ac46c1818302aa0cacaaf959709422164291852f084d04f616b90190d5619a4333865d05ee0bcc17382f9027a00e405f805104da06b49aa931f016a0fec21095de827b09b401c80bf00a24d5498f80b502a210441f983fb084205c421580a10306218cb219575027a1f8c39081c9263601fc08c8199091e14fc94082d485af02fc16b82f305ce386c1cf838d0c8a2aca16bd1db04a2590470d41e380d235b4b1c8d5080d3488c1d6806905ae3d9c84180bf03c642142e286cd2026460441c880f210210746c88fcb2aea56ec83f480fa30221043fc84212c8a4c7a366c1e3210a1b3484080bf002617148d0926b20fd1b3602880bf0072376c9a5812900fd078e8ed825103c61fc480941e3a3b64e4c0b8825108461b34840880f020e05e47e581e320fe15bc6f541e3895a0eb40ab801303c6557a366c423287602fc94580391bb601449a593db00fd0b5e91182d70d9a5114b1380bf263e0fcc5f95445a032589c3228039017e4c7c1f980a1288a5152a24c2f505de06a4aef5445839615bc56d4bf380722fca3f8c7f12c65049e093963c8d9b01a43668f5505ae488c8c0944510811b3603482d70d9a04a47c88f9f083200f41d6856f2a7e3e742519448aa7f11648988f911f3e10647a084ad28911b3603482d724461b347d19443a51a0014af0528d8ade58b2366c06905ae014491181290d9a3e74b13914102e205f47a085c7267205cc44d800322a6556a366c06905ae01449118013071a589c8a0817d08b20604366839f1e82004c12591b72a7d1b361659537049657ea16bc06924463e8416b8611907a411a16bd0fb017e0b5c89186450b264a34a2a42d7807202fc73e805108464e4c945943b2c6e08849a5964727ea447408690012c964684ab882d7222e11040a8944280d3488c36680690c21593625494d6ac8b0944b19543185e250c2b21c377073d4066b1391da901f02fc21191db27264a2c4079018a76312a49a653298aee58b2565c0370aee4ca2564c2bb057e077a034cac900d244bc0948acaa25f104c20a907695972b24034912f15964ec442d88591076460480b9011202a171cae3512fa25e58949d8555585820aec07b53b1884e56fc844c53f211144be2b7912ea59312b4aaf512f80a202fc01c807f081602840e58deb0846191456d4deb80a202fc01c807f081602840e5952302d64b2c80c810d120e0722034c12900d12b2e05f8dea80d3108498f825100d2014405f803900fe10849658171285210ac42d87cf107646045498acb1f724054a6d80032ab52b2e01c80bf00a24d2c565926901412b2e01c80bf00a24d2c0e592670ade241a564c0bf225e2b2c564807d2aaa2b04211864495971044b13931e959344bc1008051017e00e4040805b0856218492d92c908461914528827b032a0e4c1cb8ad30902123423a8ac915d22b2cad580ff118d4b26215886124b608049be931ea03350ec0c192ca8c231b349118610901f00e405f8051101e059c93491ac9c47105c209910e9bd700e42058bf3848e0282308c611234621745f995bf118a44225f9c61110822fcc10087e91c4637ac9a59019212b00dc847c575036d388e210931f04020944711503d8e6a4b22711d3b110812fce210931f287200e405f805126362fcc13486452c992fce03f963727b6590c6f546118c2202fc9658051016a09449c98645082244bc100822f17e641e4711909497e75914215461182e202fc1d68bf320f2397c805903d211e443c322841729322164428912f0432) (q (ReplayFast.packedGroup 6 0xd4936515182a6552c8a852e78ade0f443cd52d1872e067a8b8c3b5035600a2603c53b072e0672450c4df008d072602384df039114662a593d889bf00d404784df0f7912c61e890fc83930b5c0e4804721f6448c1e88035279e023a0e4c2d721f612c428c84190846011c16b8051006a022c1d683d12776411c04787bd0f6a1ee492d87f9108a468c1de85730ace45c496891c122a63a0473e8051043208849fa9001114245444cf8c070192072228cc423008e0b5c028803501160f3404787bd0f6a1ee492d87f9108a468c1de85730ace45c496880b900f214628b8ce7f1cf6094420c958704ee09d41c485ab078a0f242318461001245c411a82330da20d9a28cc3cd008e00d416b93bb208e023c3de925b007a014428c8251015a4b9a28cc3cd008e0b5c9dd9047007a108c02880b900f614628a8c15327fd1466023803505ae023c3dc91a3077a1ed442291530f7a496c20c83ad0a3240040a993ff1142001c9d082748a3305e40bd85189143454c0a98d910462195a28cc047006a0b5c9dd9047011e1ee48d183bd0aca539422084fb1d0239f404581832a32034c165839f01e64fd4a24824b114112c616b90fb09620f44023803505ae4eec823808f0f72468c1de94e508821ef43ce925b007a4474211808b22a204a40288085040216fc13a86b304a2127c24d851925a145462b2803d08463a0473e80510b1a16ac13d8275072e094489292d10a961cd40bf81810c72591c2028be9010a11fc9b044b185ae011c01a83ad079a023c3dc91a32aa60ef42b98567011e1ed43de925b079a43ec8a88099096145462d5827b071a004a258c845223a39fc73d83c50792117c218804b117221c41b384b10ba21f02258c4a70962445c800854722a10b5e1ed82d69f9f1a5c2c44eed8252116424f42d7808e3f3c16b8eeca8db105c7324eeda62e3bb216bc047262e0b5a96cc31305f50b5e7e782d7008e022c063864514970f8c56042d79f9e011c04580c725160f8ca368a4b235e29dc96c841305ae4c9c0af8efaa8db00d404787bd24fe496c42d94e3085e3c540ca92c0a89b15d4a2653dda346402a845d46d10b541e602891c09f9f011cabf93171f9d203e01a880e9f9f41e4209932702a2054c0b08fcf27ba422aaf0c45f0929577e20995bb806a023c9229514aaff011c01a808f24fe216c04c9514a8bb417ca715409883a36429f8c5cd04ae068c1869358a5e700349a652c99302053a956c45b059a03da943c5cd28b9488e16580f48fe309443f84895912a16f28f7c4171e5d46ee9ab8846a34b095c2e681a32699382637e815d09a921f602480311c1105ce3b391ba827b0dd41d0406986ea09b2023d22300d204f40238172836f08340db4047808e420c96491a5210247bc83f80132612502443e51efa10247bcb068fcaa3df004c0aa935f28121f428d2c04725922a4c83f908300261bf401885c70ade29a61de91a50bcd1f760d092868fb7034401447d582ea4ab2308c171218d0cb60aa87d4819b05549ff8657065a03349f841978a6a4c240b191ee808f4b2402390b9223a18440188041032e445c29a8013071a058c43f84410faa4004069816701e604640cf87db0fba20ec9008a6925f51f56b1d87db0f9e4d7a0cbc45902da58340099001071a05d40aa832b26be1f548a9882f0fb20d4c0cb82c3023203d2956c155032d477e1d68845287e1f02023d2c92172011a8b1c5c508361f02378c84f10ea5522023d2c91526011c88b405d888a110c8b14047ab9a40040188047208e0824a8d88430f66019400487ae808f00c400980471072210c8a987b32326001c956404780260cac0ab84fb00620ef41dd86890886011c04c92f2808f00c41dd844308820ef43448565071a39fc73d88010f521f64413835306b20b0c26686f12642067c023805d023a159c8ef8272a5e70cac73f8e7b22a621149799193263a173c2e88007109e43ec43a9549078d4d1e3c383a4a5933b9c04c8f1f268e3c741d685c725923c6c25187c110f255fa964c459279a004c9648ec4a68f2a4cae68f1b1d8a12a41d685c7268d55fe9848012aa7f0de43a14173827a488c7d081731f4601a4757803125194c86031806502320804a8c445388a64c820b9c069018e04f47b38eaf00623e8491181731082210c3fc87b3255a108c004804501720944a1b417380d204f4757918f1f4104f6034922302e604f2a3ac85b24a951162519356a62b1c343899314a83b0574abf519f8652467a0b9c1732952507263bc839231d0ade01894da82e705cca0e8ee508260adc772841318ed3bae371833c98ef0eb442d88590b8e31dc77594d51b223ba4b068ebc98ef0eb49ab84a115263ba42548c771d79510e0ba84ad0a2150760b98eed9dda0b5c83c541589de11cc3c453ef9bbe54829eac15526bf0cac32b534b81a6060a990c0d527a9497625993209a3f497468f53218a9213c28efc36704a5368e0d5856282e7368c85c817285af104c16b50c584ae57aa6d1c1731b46431492a808922054316430925b0422377caae90ac9b4705cc6d196349c330cac0aa8b469c2b05540cf4da38062216c41d83bd2ab221641d68da3071a4c826d1c689088221442638e151c324f347ee8da307d2173c2e88a9323be43126d1d3cd1fba368c54990c4a60b0c9c1ac528195263cb28efc5392be2) (ReplayFast.packedGroup 6 0x433c7c1902d0066293a6dec5cd1b7936fe01980928447053c1118051018636fc79e94b10ffa0f347c485cd1f0a14e46dec3af1b7a37fa6dfc0b32ce136b66d68c448447053c3fe96710166088c44c90dc8447173444c82229b7b49b442c4223875e40bc7f2803302a649b4917421bac4e3652059c21b044600ec02880c301a64fd415c80b507f602cc1318029035a19b42814dad845e0a5466c4d7d8a8610b26b6c5cd21864d62457c5cd115e387244cc3d5112b105c52780010fe3538c91892bc8cb3260c0d9898e84fb068cafc414fa842053a11ad30f2805053e0a780c30c6e08d48d0968b04fa1fc482c8dc51b8640fc82885c72ce2088c32c90572b8e21e4984902890ab094498f47f1ad164d7cb38427d8076053c02886370fe20ea4994827d112a36d442a48958cd636ac933856f1ad9215613e82350fe24ca406191a12ce208041118659075a15bc8219037208a164c675889484fb08d43f89329018646841d68051082e59c4100822310aa10849a0966d04fa000444c91571afa36b46dc84a928a522668d08d7b1b4a58ac6db485590aa105c2e283ad0ade14fc213885b247a20ec6f5935690ab40e4826856f0b2621523f8c235018646840a783ad2ce2088c3f88dbf1b7a413c82386590a7e595482a47f18c6e59c41178223029e0ea411a80c3234200ec1d680511c4a1fc474091170cb2402c44c911c8fe301440a7803b075218dcb38822f1c4a00dc061823523421fc4731962d1d25389672f92670aea35b62c98a2c8fe3088c06191a1029e0eb432c87f12212440c44c900a8fe3088c32c8037018646840a79695006e4b7211ad6930c6e08d46b680c300a23d740a78fb50fe202e42108fb11f4646048d1885d2b7d35b60a79693046a59c41008d6d1eaa3e842b78f91006e38926b6d67104460804b4982351ada3d6c69b8d331ea619642c9856f1eb221562de95bf10aa21727add693265135b6b388223029e5a4c11a8f5b1ad235b432c940ead330f6c1e89036913333ac41c427da63e00e402880c30402088c13e80a124d215bc8ab88990b2636b2258c3db09615a5e2109340ad2b58b4894540fa81e3eba994c037265159be6978d2d05f54c4e1da83f5080618249898606abc700f4b374c49806e578a12fc5751c49053ea1382350c6e053c9c1825f284259c42d1827d05125a547a98c491eb95a56b38969326bd053e028967104365a54131814ead2b08d4a13863700765a4c06194212ce2080402880b50436088c21083fb2d2a499c06993f5005219a40d65695ad2a0eb47278f551ea63d6479b85cd24da2164adf414f80760fec933821f044609f4144814ead2b393c7ae5693846a555ab2acceb10b237fab16c53f1f01503e29c8575006e58b41de538f882e10547d8535f8402393a96ec5391f012ee66228bb90b5e311a96ac41b25b94aee8a996549d131ac424c47db89c2182a2aece89281d08d6a10935f046a01440618421016e05f49a08263011659c413e855d1fb64aea2aec129007612cc2a38459251e55544724235a6be0944b458637112e399401a967301261ef43da87b90ff221148d183bd20164b542e68235206e164c9c7414f87f64dfc70586970b0e19a42ae87db05f502ce1fe80b3029d5826b0494c6a177058485d535fa842030cb38821b0446014405c83fb0076499c2108411016a5a2c01a8e650026057c04987b50f72454c8d1900b1b6a41149fa935f1f815a4622c844ead1f0ddc0838182ad1b0144a58568b879a014406194b0a2ab024c8aa8e1c85ab14fc16a51158a8244525bfcb5116fe1d345c051cb8cce472a594cb29236e302a1adc35b00252ca6594814d165a229c1a68b38a36346c461f4cbb997632d42d78bea826b04d409c800d07de08e2b44c15302be3f72b43c39106b1464e097919302de032400392faad0b087410b82faad07104ca5654b7a96e07e417d56818a9e30b2b3fc32b07cd4f26204845d09ee1c3c9e443e787ce0fa440e567d83463a52969c6fb25a559ee2049417218e0df428188a70bae180ab3cc40509ed0d5e161835689b31bec26c4cef99de0ef2132c2fb04ca0ab4b3bc3790c694c96992962eaceb0934154567382be004a132c26104c959c60619454acdf0aec15f81d8acdb10840be80b684cb099417d530b82be058477b4ac980862b2400f8057261556f60be95bca5b30aec96c5587ab0e3b12b35c8450f6959a624784f2accf236c396566581a64adab31c32b298a003409a566187be0f4478c565f99d60594917565d8df237b26d0c57714d1367e6cf8da105f5596e8f081deacb3461426b56578d5a18c2b2ac1710269594e42d923d1bd9594635586ad0f21592e195931ca46b00d491a803529f55916260814ea9835304215563d84ca1cdc318563986560564acb922ea433115c90c563782a605d4b03489f8dee227a815c03509de13d4220815120554fce0b484b927e558b69258dfeac4f054c9915625882e293aa06c01d2819572629a95c8ab0f0c9ca0b524f871a0d728c6c32b2b2d20260f7924e895f12fc40442d78b8a46320e4c4a9095d011e16b81c920e6420c9738046aaff0d7c8b0534b81a24d2aaa5c45909e54c1e16194b291430f4c9834329865245820e4c8a103914ade02192b6a4db10646c841c983920b5c023926d1e3d512625587a4a7b308441f6526da1f6))) (q (ReplayFast.packedGroup 6 0x530c42388291076206c1de83bb0aca1104264854b08f23e94953839106ad19a61d784a305034eac42387fe8187004c7ce816308360ebc11f8fa1081e1bf40618f9f2c563d042108f9d00263e8437e9411097e0a0414d82970a963e9438f839119350336a4980cc8adb0cac13e87f50ff2468c3e195590ada0ef22ccc4210966151c9478a6a819f0cac06740cd898e173401883d30092106c1d78013019a19a40af9395245252f49e187b50f721a2442287c12402553c6f2843300c61a9c2cc88b102362194a2493ec8cd319a47aa40cd8ffa004c0668a610c3a36bc712d4bd0f6a21143ff4daf94c2004c2e6841b075e3e846ac8d551e820cac0678f9f15a31084535c4b3081211642298fe10e2e4bc2530c04300260f4c1d790c7282e05a41be88a714c2057c9148b2f088259a48984a619c4a35546ac804301a6431c053845927e644c41fa812b26490336a4980cc839300c41e9808f24fe5212067c4ad26ee195a066c0130ffa131c2e683d308360ebc5308ad10c3a29ac11f80cd019e3d546d98daf03912b4614d801307a619a4721824d1eaa2b44b3d4a6180261ff426385cd0062298430e8a6b047e033419580cf1eaa39345468e952c7210843da800d04a24aec05d4e4d875e3d548228a8d24da1ed2066cf41019a3f02535c5cd07a6106c1d78fa11cf639fc80081c9951a3a5491493c30f6a069c34481c90f81298600987fd0b9a0f4c20d83af218e505c0b48d9d097205e41be82bd0a06199c337866d0cd211bc5308f55049a057c94993c894c3431c0bc8d9d282e0df4281866f08de239c0b48013075e08fc712911d2ce62a345358a610f6a141c3e04e438086034c863941702d2029c1be85030cbe11649f980f907ea0b2c1674e259aaa356402180d3218e05a40bc845927e603e41f982cb225a58ba708d4d510b652523cac85b10b21e5442e4dc58a7e1bf4b2984268f2b20ec90091de8af31e540a6456d8af215b40e44dc3819e40ba6dfc0b3019e3b5a6d6d56907b23c0a140c421050205f400e92c89b5305f405e43ff87fe151c23592509b171084a284d538c82354a6abc3cd28b1354e2a6871508123844a3c860299db1ed4422881f809256e21f6cdff10b6218442c88ad108a4ef422f841b075e17349d58ceb0c2a12842548eb30e4a3a8c210817d0a590ca62a58792819f18dc1f68329019d1e5e206942484b7106c1d791170b9a1e5c12d90008f2f173420d83af2b9a034c0b3911d235a128c1fb8857029a1fec3cac32704f90ca633480c101663c7c0d8c40d048200fc05040cf87da033c33481b08407004c7ce841b075e17343ca87a91072080c12dc4a90656215c3fd827c8407355c6a983d3006e0eec22183bd0ada15e40d185cd0092106c1d7806300ca047408d820304b61fd440f827d094e0ca212dc3d30776110c2e6804908360ebc4248799287e1e5c9a6825b0f4d1e562e680131f3a106c1d7919119d61f04a5d827d1f3e12847a0832702fa09669bd9318820339c402483d3006e106c1d7860f0b9a068ca72808f0f7a1ed43dc87f9108a1f043ca92012346489c13e954f1bca10cc0808063077a096c12c86d30b3204742bc9160836302cc7578f1b02c2004c6df87bd0f6a1fe420d83af0c1e33b42e6967d04fa1f047628327094256f2067c3ed0cd2362a066c04907a600dc20d83af009e057c91494bd27861ed43dc85790ada454c42292012a9e379403180650d4e10c4458811b036221b49f68795019a033a6c5c3ed01663abc00980b302be36fc3de87f92cfa561c13e43ed81660fb4781487982fa579a31bc8790c6e106c1d780b31dae0f4c98b8f550182468482180130dfa058c06190452b9a58ac7e046378c6e21e26b6c32b04f9227e2548157113d21e643c902e95cf12a4024841b2b810fb6017820d07d921e620d83af10f202cc781802f04463e12571c6f92d0d21e606091a121b6004c0b186fd01864374ae6962b1fc91ff602495ef26da463a334c04926d118de1e893288447023c0a7c7b9240229ba061cceb10f25722059d4210166030c31b814f1c91030e059814f1c5a106c6d480c31a9a088c71d8421270609442c988ae8447053c71894271c8638b420d853907aa1ff2061c0b3029e36a402880c30066088c71d84212cda4e0c6c5825102a64552111c0b3029e38b46d486ad0cd2197435780c30b0e164c56c8ae715c615c4393802b0c823932059c14f0c6e02cc72382230166053c31b90d68ffb171c2b8945f084d088e1d780b3029e030c31b90350ffa43bc20c82231f1a4684a1390e921e2428c25185c72845088e31b814f0ffa43bc87080332d16417cadf40b3829e02cc715814f00a2369c06183af083600ec933926907f64e0c12885cd0346088c6a491a1013e38d40b393b11b11088e1288da7006635b2059c14f01861ff411191a1284e02cc6d64dbd89520facaaf4dada1a6434486a90990b8a49aa059c223284e030c8d087fd029e014431b94b12ce20f340598dad1b7a3fa487290ed0a7e37126dec14f0186088c8d0942700a252c431b96711b5a02cc1e68dc31fd614e46de4dc38b8a38942568dc29c4b3f9c9358fd49b5b08bc1d4902f21be15c42c98dac9bd752ec42c4dc588360ebc213885b10b248f4b2694030ae241326e1c3af2b7e458c42c42238ffa053c02880c30c6e088ca5883cd112e) (q (ReplayFast.packedGroup 6 0x298444c8a95292a216c93f841501662a8c5a58d1d2b1633c45d1c0c103612d2e95a84a326124d5c1d68df8954701cc5308899152a525442c884510b64ad420a947315462d2c9848df896972d040608167299638fa5a0cd4f1ad2030c8528d710b1a2ab613384230ba618f43194aa380e6298444c8a95082a51cca4a885b10760aecaac84410c8e37646a74a95952a0f5c54dc3dd1c552a560598a6d87aa3412530c2bd282d297605983e119e12266039889914ba35740608167235a0fdc16c4a5d8166344c52cc539082a00b4923489981660f8468947fd82d61ff231bc3dd249101ce6ea8073079e373a039cdd50c6e379c15d82c100e633f401d88991bc25254535812910b6110407892b502a24dca44cc45914d501ce15e80731bc2505c6c08459113234ec0a988ca913305b49b240738c6e379c20a807305765254a39885b1a764ad43e78dc902c657249b983470882195c3238d808c6f01cc31b852f1132378452c8cfd1baa104c1eb947328b234ec42d8863256a1f8cae68dc91b02058c25484d309aa11041a693c714c1296e25f922a94b318dc2a588991bc218dc338866505d20b7c1d38df314d637542408dcf079e372438e83910df6321a44cc5470c6d15b65ab8347168d01ce0398df305d20b7c1d382bb0ada2a5c1c88dc88adb15b417482df00e60e9c31b88990a8e37846f986710cca0aec6e4871d07221bec6344899818e153c01f816d183915b62b68637090229aa039c6371132296c03980c719fa29642408a5d090a0aec160803f25c5297652e83d71ba929660398899018e296c31b8a59091e298601f955494b333f415d8dcf07ba191c52e407391322984039856d94b215b2535c03b0252555252cc2bb14b226c2039c07900e65552530ca5b113218dc2208a610a9a3782530c6370a5e379c25180bf291634ea52ecde705d20bb415d8d81030605d45d14a5b8a9618da44cc6370a9a152c6f082bb057a2a5431b852f05d20b7c6f388990946296c3238d3b02c20e7c6e48a970686462252dc2bb09022a6452ccdcf079e375244ccde705d20bb415d8d81030605d4536463785d20b7c1cf86368cd31a1cad946379b9219a431b82bd0576226454f8a97155a0d1c2a1853f150a2adc6f9958d1bc1226631b8669113214fc6f085391bce12cc1c88df3057a5a4452c824b15052966334863705760cfc1258a8091330af415d8aa3067e2a6a334c6370ce2199417482df057a0e7c6e491a11bc214fc33487212996059c9558d808fff0af415d8a5b14b20cfc52e47fd89720b6231bc6370a7e378429c8de70966150c6f99691008e373a334c2bd057619a43fe8c7f067e31b23fec2bd05760d0c1a68c608cd30af415d8c6518de0d1c64946379b920ba416f839f057a0aec3348c6518de27841a28b510c6e3082334c2bf057a0aec160866918c227341a58b4b1832025c3fac0c700760144014466985760cfc1a08c11168226dc31bc097018e15b6028803b24cd0b5e06180b305ae18dc2b68ead082e0adc7c1456d816619a420b856d295243446ce8fe302a648cc93f885b293a10aa31bc2d7018618dc7ca8f8301663ab46ca885b107648f495a88590b8a0eb4aac940908823cfc7ba93091f2637b4b2e81690dd257b47cd4637816618dc334d2351e0118dea5485bb805a317c869458587b63c1a2bcc1572bf9002e00594d685af030c05982d68adb5694a3845698f4a219422644c9a23614d48904465882e0ada16bd0cf2ad20b5a1abd3f505f6098c05e42d79f224c5c86740c386ae00fc06087972342030c20d83af0166119416b8efb1e4e058c2b442d787aa106c1d784c905ae3c122b4c03f01821e5c05985cd23423c9c77d856d1d9612a419588570ad21fec00695f88adb00fc0608797016617348d08f272b9a034c0b38f2d26c646b4a578edd07ee1fe42bc44c98a7e109c42c964d1b8a3afc67595cd1df111961ab803f01821e5c8d080c308360ebc0598dbf1e36004c78f832f2c56059c76243ed8b8a16121abc0b306ae0f546d6435786ae030c059846507da1324782949902c2216c42c927f108a527a264c41b26164c9a1f6c0b31d62164c29f83ec88cb02cc1f180c30c1e3abc6df8f03008613221abc0c3016615b41ea835708ca2264755446587aa0f8c44c8ea50aae00dc2c985751f02210441c852f0f3a21142dd93bd08b21accaf043578ada030c44c804301660f8c75585930c1e0b5c1ab8eb485af4a3416b800108ca226a2c2d253012115b6061860f01663abc6df8f03008655a41f184c9a62e164c78f8357847e30c4140c22f14a616140ee40c3a926030a080cdeb28b1030e080803f01821e5c8d080c308360ebc86d801321be370cb15832f02ce3f92080d4930201096e1fe84f68203030c7c280cd805a33b404740c3a926030c060803f0f2e033406091a1002618dc12d9046819b03048d4832f02ce03343fe83af200212a414040cd818246a48d087fd222d030e06680c329260402101c5cd006215b2080c5cd07a6012420d83af0026080c0af8a8d272a1ed43dc88450f8248048d1954f0d4e50fc08090428407080c7aa40c3a926004c061815f1c49030e0098043019a17341e9841b075e3e7406186691f3e0d5c7a084a929760fc43d488390fa6464a1abc4210026058c01883d3075e05f425f95e7064e239c294852d08be) (ReplayFast.packedGroup 6 0x29d442d927f253e340a53ac07304de1fd4023950529c638aa530c0950b8e42ca04ac09500e609bc3fa80471a911ffe21187ff228129762d086388fff4b3405d44f9806a4f0c047815109f11ff60a0816e8feb01cc3fe809504de1fd412282e905be0e7c3ff80730ffa0e3404a826f0fea0ba416f839f018e29842fb8ab28fff01cc1c682bd05764fe44d789c5068e27ac2fb89e68ffb02543fe8d428feb02543fa8d430fea1ff66fc8035011e49fc42d8e0104ba37e23fac073012a09bc17482df073e0afc160838d150a261c3fa409580e609bc04a87fd00720b7c15e82bb00a202fc93383fb11ee23d4965964311f20cfc3ff80471bf11ffe8d48da48ffb025401c807304de0ba416f82bd05761ff402880bf24ce23dc47a839f11f20cfc6b58e008ffb00e413782e905be014405f9267073e37e43dbc38d11f1025603987fd012a1edc3ff8df91b4a22661ee82091c9d1ffe039838d00e61ff404a87b704de0ba416f839f05d6089415e82bb152e2a7c53a8345065608243ff81671af51ede13782e905be0e7c17582250cea199415d8cf71a020e3454287b714c22abc2fe8588812b01cc13782e905be0af45518095012e2b5c44c8cf3073e2adc680489980e61ff41378aa3012e025456b8aeb05be0bac11282e904120e7c52e8d87071a226252ec0730ffa09bc5518097012a2b5c57582092a060b7c175822505d20e7c52e82bd05760cac44c8b1306962f42575c26f05d20b7c15e8d7b073e2adc6d24ad7857a0b040a382d9014e10049334aa380e61ff4551950315ae36ac526807295af1ff40398aa304120b7c175807304de1ff4112950507c62eda551d50519ee20f46814a71871a261a3fec07304de0bac16f82bf0576010455192670ffa029c538826f05d20b7c1cf82bd0582090c04b8047028e37e46c48ab7871a38623fec07304de0ba416f839f0ce2199415e91a9156e37e41c68a9f14c21c843fe832b1b112ade8d48073155309bc0234aa380e60fec01095051546090c554807304de011c05c8df904a25902554c40104de0ba416f839f012e0b640238d891bf20554552c38d12712a8e02082bf00e609bc17582df15370aec538c22d03b129361088a4c94c30af415d8a97153e0d1c55b4a5d949a380244cc2bd05762ed45e9809714e91ede53a81b3152d0bb61a394c4856308f410f95e280e70ac43db807301660af417694171132340c71c8d491b1212cc0a992330f6a49fc422885b1c5602cc68180c3082601241eb83c71c8e10a422f852f0a864d847254899857a0bb4a0b80b31132358c6788d4f0186104c6b88a711ad22d046e988491aee21742a194ac9133131c05988991a32396452e8d98913302cc2638899153610241d684b314c20f745518d8d02a648cc914927f0882216c21784090a5e150c27787151cd52a8e1ee84c70826521493f883b1bbe4afc29794ac94c302cc5308d051ba6104c1e78d270a86492254dce5f1a3a366c52ec3cf02a64a14a4242ed85da29746ae8d49016633c46a78b412462531a52ec0b314ba340c71a947124fe216c059950524a9297617680b314ba344cb048d0494bb0f7452e8a95a99e29b693f947494bb0f7415e8e8f1d2221e46cb8153246649fc42d8a6d1ba654f474c42ed81660bb471a94a91a250bb605982bd0a7e0bb46818e391a9251c443c87bb1b12461497686fd1bf11e5639a854b0f1d0bb629f80b305d60ba416f82ed057a0eb43ca887914ba59bc25485c71a9e104ca2d94ac94bb02cc44cd505262d1e56a548d1885631edc03980b30ce2199415e82bb0582030444c914915aa05c400a87970562296cb078e9b1d1e059c323853f1c261c8407884850dfa2b5a158c7970ce219948d08721152a0ac46c38e011bf2385c70684130b8e531c0ab946285630ac46cd8e911cbe38fc0aa832b298e53fc98e42b18562171c52e832b19d236346c48d9708261e54a634a5d8cea199415e8a83155208f437e85891c6a29746db4a9599e6341468e8d011a260ebc209962a94bb15dc552489981820af444c8a5b1d3e030c72c4899913205c40608a5d018636342e68417234215e472a4a5d9cce104c01f8a5c9133030444c8e671d3e104c21080b7002a2976060879705d20b7c17582ed1b3e468474b84a9152922660608417018636348d08e5509522a8a3dbc07305d20bb427d889903061edc52e80c122924684536ce970186395252ec7b705d20bb427d81830a7210540598a6d14ba33c45308153095a05d429c84150166099c2118d05075e2a6c57586350e4a1444996888695d70ebc2e1926d26552a6e31e842d2116347252ec4ad02ea14e420a84fb0ce20ba454d8d5d14ba353c1d780c31ae2099c2118aeb0e822d2c31e842f2bae35a25a5c3af0c6a18c42e9858d1ad246ec8524aeb857a15345d2832b1a852a6e0a98aeb246529b66cb80b319e634b417582e905be0bb45368d9f04ce108c05e8d8d002a0f5c2148c1d10b605449424a6d818636323dbc2e905da13ec0c184150166128c5518a9b082a0ba417684fb0306128c55180b3169633c43db885b14da56fa5a5c3af094610541eb949528e6216c42c881b108a171c5a04a9b882a34146a78a9b28e52a8e060803f22921e5c54a8d8d1cbe36f47004a9585d60ba416f82ed075e030c7508e1f2abe367a530c0b31a46030c682489980e6)))) (q (q (ReplayFast.packedGroup 6 0x14a624df5884645f2565c0c1159606c415c4acb9de63bc46fb91a310ba171c00983cf1bea2b2c7684df59bea03048ce840b28b23bda6fbc5c7075e03040098df51c4e37dc7689363233a102c77b84a902ce3afa6fbc7c1107203040098ef31c2e3b448ce840b1de23bdc1e78df69c2f3bcc70b82b90026389c7784e1781821e5c00a95cf01863bf26fbc53f15c137d62098ef29be71c542794df18a7e45dca2c4dc587f251fa6d0cda1202a084476c4da1841608347744d5786564f540d192af29892b9e15c8571204a3eec8148ed115ce40826a1d01f06563ef2636cc6d067e324a0dbc02f036d33962e381a30bce4a6411c4ce3806e3682631cce30559310e6218bfb0b4e2ffa621c5b50b5e3362568d1b70a06034c2619412844b0bbc170822491071f5c4524203a10e080c62190708407080c843487d8fae220a101d07120fa339410190932b9a3f4c568908d1bea37c4a63885b1a86318c05f887d1ddd350e6728ad1211a14fc10190932b9a3f4c0ab84a920fa531c42d92b509aa1ba41d684131036170c023840d030e350c04b80bf0c163bbc2b2803119dd350e42d87cf10b2339410190932b9a3f4c210941c99cb41f47b88ad1211a421cb04907095a341c410190931be637dc56880468bd71c3c2f587172901260625f89812bcd296629f92c28407080c83e421b806a086a101d071210e080c84683cf1a86339484b94951bce216a101c3cf19ca425c52c8f7108320ebc22c93cd1fa651ec8d08df51be202fc6c38eef0486061c101901c9a8729647b884a3095a4234b068fd299cb339442d8a591ee200fc20c8df31bee421c6a18eef272602fc8ed8051234253346ab908c9a870f5cadf4ce594b23dc420c8ce5017e421c777853907ae01242148dc520e1339652c8f710f9e318c0b3818727aa3f4a631d4cb008e41c252cd08718c63bbc1eb8a5898c741c4b048035211a086caee8fd2846b08d4ab14c43879e41f222bc4571fc130ee135914084674c7495782328ddf00c41ef8575041a1bba61cc3152b411c260f78c628e0b1c14327870897430aec18a82fa973b071cac84b9b973630e45ce850b18852e6e61d8b9b09fe2e8261dc5010a0a30ea670cd4319c2339464e4e13805e08248b64d438e4a350a69dc7511a7519a61a38668842f085c99d4e0d875e49b2700c043255937a61ed95689bcf0ebc9d54cfd863e33f2346c0d328550b2634682c8822f014c08b4de5802a583a6f0c0731cf937662ee94dc9bab10249eb4331856a0cc26e2c3df2acd370e1f093be9b7f5824a424db780864fea6d7c5cd2882207a15cc2b9002536b61068e4e9b4f1b7420342b9857242826d2c4bf02fa31a215ccaa31df60f7415c8f7d215a5824a4290bf1b4a49fc3d794bd1b3a5a2215ccaa31df6011c1ee8da705724324ae78045215a104cab394ac857336b45518efb05723f746d383dd075a105c2e6842910b6216440d940909521ebc2a390be9b5b2a8c77d8da71b0e0f746d5c3e31575369e29c853f0f5e2a4c85f42b982ce011c0608aa31df60f7415c95bf111e1eba15ccaa31df6011c1ee8e1b1c2e216c42e883b24025564220803f01a6191cac1940d01e60fcc18b82b89b4b004c1eb84190a724fbc8504d9f883e49d26cdc8e70c691ebe84f80130f5e3decaef90aa9b330f6c0094d81ac6221823d7d09f0f5e36046cbcaa31b2702fc8d447afa04e427c3d78aa31b0136361ed8f312a29321e01b83db0aea33ba3d7d09f00263604a13906303461eba0e4cc870391361e06080469b072b54945947c9b033be484f801303c642aa6bdc1d501ed35de12186069ae318bc90991a69ad30e5c6c94d63872e061a6aec3d31bb1185e2c985c50836185a6a7c62707061cfa6a4c01f0032020a6a1cce11a8633963a88ce49a871d2464d4ce58eae3392631c38118c534ee3a4874f192504f6142831b0279311e01a9371077d31166228c2f0b5a311a144c289297134b605f95749a4f11bc24c4d238d12216442884ad2be236440ba936a9a3b562c1cb8b9882b700d41d684a90f821ed40ad4d198b8a39d2235c54909664d8439a846b262a5052689c17d0a51341625d84bd080a107c39a863b29f2181c31787112895340e2a583a49a0314fcac0885b256a48f46f4487d882612a41d7881b10b22114852855507ae530c42e920110764ad429f815709aa134c36384310d0a1e94432844d006221f41de433b80a20cea2b0c1f70ac2168267ec78324190b2618182c88213041c08480b699ef45fc99f900a99e71d8431741e38092104c1ee81e299e302e41c080b699db00f49f4808499d3102438a94f88f5f0f6c3d7415b82b60232643c3d7082651ca634c41f25ad20762a092d08ff70104a4747d78fae1fec40e4c5f80e638ba60ed4912149304602882eb05d24fe413683fb01712b5e17582df045a2b5a5e9d49910b6360c5274bd1800a45aa07ac45901e92e9611f85869697107c97b4b4185d60b7c1164aeb857e0aec02181de95af0afc15d80410486076255bc5d30812528a557c22700fd2a8e05980469537082c67b4a9785d60b7c15f8a9a94eb0f848bf4a6184a246623fad16b04ae0256950827480e701cc13787f5008e38fc039826f0fea011c71593a714ea2984039826f0fea011c6d393f90802025404894d302a20b646c44a7580e6025413787f5008e) (q (ReplayFast.packedGroup 6 0x1ebc71c90a297371efc5cd90ed1a024392622c4e90179310e0a383a50efa1de418b90b50b422fea60dc151235a0fcc05d4c0387e60fdc2944c01862e051c1cf4bff828e0c5c1ba839e835b0c5c8e181f10cc206b25fec377030507e61ba81f925b12e5e3a78b9697171d545c84b81835207725b3c3f5080213c25adc78323c123961fc96788ab3187400943fd8a165522132c26524de0ae2132c6fb0df2439a0e2cb5b16ce13345ae41478cce03b418b82bb028e071435591e109261244073839b23561e0c3bc84f301ba5a1413293630ab256bc0a683fd225915665b18945164623942d88b8a84cb051c0e2869501d61aac15d91e1235606a41cd9685052e0774132855917021602132c28b2d0a099252bcde929da43720e2c147059a2ff40e282a314ae2ffc60091e929b1300657281c497ff0a8c5728b6497fb07141518a5715ca53645c08b6596ca32ec2d685b917fd2e060a380e701d6037433391d917022394200814c97030a2c14b828123b2174c17781fd063a367c0c1914096c32e3ca738b2295cb01e41f141c5838a04a41f1426580b246e20e2c2650532295c0e28ae4845f2d842d685b916410716117814703ae15645fe8c01028e08bc0e2826514ae2e0418e4c0185de2e325fec1fd0b412d8658b85af16c12fe621f86e70ced2fa62f78580845f0994117829915152eee356837925b10996132814714ae0aa411781d515b52e3606e91710b412dde89d85a284cb099452b828d16ee592453e4b7786ea1abc0fd92d896cb32ec66f85b1180509961328a8e964b2d9459285b117192cc62f8840e84cb295c1178147062e0aec0ea829914622fec35788e50b42168c2ec842304c9295e0a3829d039e0a7c56d822f94ae051c10f8317050a0a7c15d83e3116e4514117913506f217642118634916f22dc1158cb494af051c52b8565052e0a8c2748bfb166a15840f84a579662051c52b81c105322cd40f88b3980e20f8a59acc43147d295e0a380431662123c0a3856503ba06a452b952f063a0dd42b284e90169295e2b2814701da0aec8d586af17f6039c3be936309e62c4452b4b318aca53641518b310b6e16cc53f4b31958616d453b465d962e16d45b241ed96622fa20a3c3172386197433381ed028e4b62598cb310b5216dc2d98c0096632cc42d685b117f92cc65fc85b919b522d66568cd90b5a3372115c5b319bd051e18b91c30cc256440888147053e0a44115807d1866168462288b70b66312a0a3c0e701ba0ddc0a383172386198407595a32b22044407685a117f60a8c14c809d17722ce452b88b5057242f49514a57966e169c59a48b58ae23d3c7dd815314ad07b618b91c30cc2197407380dd01d6568cac881110cce03b415d82ef116a07b44728bfb05460a6404e8bb917f60a645988b399672169c2da8bba9673313c59b834918352cc614c831d0f0e190427982b90ae240947a7816116612b9e5c685ab164923960fb8b76916b0bbc1fd83f50802100c27b814d16720a7c14e82850522451447286030c6646b44c78ae7116a23aa59cc02700422ce40ff828d17f52ce617781fb0b3a2ce431f831c9673100c1fa860316720a5c51f898f188716d44bc4b39a35a59d2333c31706e6199c59c91c297f7310c89e8cdc96ef07f40f8466786e60c5c28191cb00b2199a572cb7715ca16c42d78c3495cb2afc2dc8ae496ef29fc53d85ad176d1c8e3918b7717fe16a45f54b778b5616dc65a472397f632b42d88cd88ccf2ddc18b83730a06472c1cf82bb0cce5a14371866d11ce0c7439181f103fe0fec5c086350b392e0614c863f14a64cca5bbc31706e6140c8e5865f05760e7c33396850dc619b4453872304fe07e4146933303e20fd45b8c6090b012c465888d6102c63512588c16102be383a585c3730a052c265848b0b16e2142c5c04b0b8a0a14045bb4b0996162c2427f8b109673197c2814b3196662ce42668b308e4706a43914dc9a7be04420f8c0eb2ba907b60f881ec8d9f1b3c46d82572969348e82e905b1a463724710968c9b93416c82e8d2300260f346e590611c42393c82e841320b6372c8308dc9006a536c15c8ddf0b321eba727d1a11ec1372e6e580129c9b176c2034dcba0b60f6c7268f61299e49fc42d8dca9c9b416c1ed80471c4246a4806900b234621746e5cdcb28b1390e1f08a6c9c43390c83080130a7e41742098e2107aa10a2710ce4b1c86418405f8e211ec1392e725905a9c87416c7218f61017e392e691905c9c87004c82e841320b60f3c7218fc502a64c9a721cd9d0116031c3d78ddfa0b656fc42d927f0c423d84a9295dd1f89372e209905c9b7f20c49e14d238026104c77083d30062012469190612aca531a691cee1002600c41e98d231ec236fc93f808d2a4a05447e293190f5e371e6ef95be9a47131c009803108260f4c1d78dcb1b8e2a4cb0687af1f8a14e46e095bf10b6348c8114e3f80624edc94f4e398026103415c840b213a14fcab1885b082e128c8b9935704ae0044a1b4e27807202fc0504c85884601449458081010633c40848c849c4b004c7128e271c723dcc85380b31de138e60098e25262e389c20985dd056e2a8c7544e27a1324c5c7ba4e2587aa0f6c84c4c39838e30e20f6c1ed00511b7636e873c9c3f102425987150ca213d422081512199386e1d68cea9c2f1bec1014df78656) (ReplayFast.packedGroup 6 0x1d444864a6784de00e417582df00a202fc533926723520afc11388ee95cf01cc6aa4a6595ce2c34532807315ce2c346f08d0b1aaa502c7174b0d8c7a2c260398dda95cf2b9c31d80731d1635545848a5700e635a46aa4b0980e638bc01a82bf160b0e5c5cf42bf80e60afc15d8201041636c401e91f903b12b9e137804718bd29fe4838a7b8b4e243253cca7f14f6169c53c4a658166299254dc5ad1461299e5518e2e94cb2a8c6e74a5780e6342a52ac21115352366987842c916b14841c28113116a1d0245bc36d01fa206245ac66f08dd1cfe319873e8daf0ed42c3467396f62e2c5c746678dce4baa32ec2a3074d167e5c78b230b722d8a2b1c375051a0e9a2adcb6d16f613345c84111807a044212dcde92a0108be3c3864a838b2a8c06340b586ee0dd405a4147880200a2088c219170101ae03580bc81d70bdc89640ab882a363203acea7041a3d32038c3f50806182a00cc317028e0064177839e80df14141b8959a8033051c00c81c501ce01bc5ad8129018e299a037c1c501ce037400c8147062e01bc07583f500ea01c46e4825a80e3300400c80dd038a039c0a3806f00ea0ddc5ff80ab03ae01c42b140ab862e03b400c80dd038a039c055814700de03ac03a8111216a2cbc24784f31662156a03ac3cd0cba4764117406f862e089c8d7807500de01f40e781bd0892149c2d989470051149e4a08028889324ec01440eb838a039c00c814701d6197412dc5632a6a2952038c071018e2dda0ebc1d715ce2e1a0ebc1d7163e169c59041d78b5e16d45c140eb8156037460082f31776199c0758b39062e1a7c08881d701da0aec6e491710802100c23e8bf8835b0fecabe40eb862e1a7c85a81470156039c00c822f23d2167ca7c83a48157039c00c8bff1776051c22488b516c202ac1f983f90c6a168a055cbff180200640d680e7062e56840a3825b0892156c45a94d916c20ddc5dd86d708fa16841d285270ce60ed4336855f0e2a13140758b8d080e02ac5bb48b5825246ba36bc01901ba071407383172b42051c224855b01d62d842d0927922e1156e0e791d916c111260a392ee816b014405a425b8efe0e920e2c0e7038a051c07683a504b61df49a384f284b7071400c8147074a096c2a68b7a84b70714263801901da0c5c29784f3234251ecad08c392a3e4f043a387790efa2c8c5b6825b171e0c3ca88425b9182480c6c38448838b071407383172b424f0438f877d0ef24be400c814704b6156c00c85a116c1156e18b80770459096e0738a66838b051c0e283a4844b1d543a58b94838b0c5c0768c0101ce00641bb8bff1776051c09491af044a5644249849108fe1e0c2938b09038a2e1485a8a57165d07169e0825b038a16dc591425b9e4a439485c9128844b03b412d85650cba158c247847d044a2c242ad8b6f161e2e4c5ba86890dad156e33e85b516322c1459386d71635096e075825b059a4f042ad822f23d219742b1422f845e2c922adc31701da123c23e8789161222d485a858123d202942ad83f30c72191245acb87161a2dac5c4822516e619ec36bc4cd14c9096e0768317022219745b58b89163e158c6d0848f04b5197632e85b7275d19765c385b9163d06b607381ac86d723641b545638cba2d7a12dc4cd044b2df45bc85b5163906b63338c0106ee56da00ccc0106ee199c0a895b70031027645b88b48033158c0a383a50efe1e1c0a88bff177603b418b825b013a100c1fc81ad014a005400c81f0835b03b42b18147074a1dfc0a8809d07f2100c18b8bbb17fe1e1c12d8c01216a30248d681ad074a1e143c3848f00d60894a6c409d862e03b40a38bbb17fe158c1d287870efe096c5cd809d216a306c2a686d698371034301409d8a9a0274206860897370c5c076814717762ffc2b183a50f0e1dfc12d85dd1736153404ec15116ce03ac6c3809c9737051c5cd8c09862e42d40a38563074a1e1c3c281c7091e53625cdc5dd048d096e0a895af11ca096c31a8b9b271a42d4204860884b70fcc12d456382a230041bb8bff1776051c33380ed074a56dc2b195af09e6371499e87150efa18d45cdc24b1736055460d8c0902be3ce260dc15f1e912e6e6918c091fbe054c7bf46d78dae058c15c46d78572055480345638cce30041bb81512b6e03b42b184f316ce03ac0a383a50dae2e6c04e92571b0d2e6e0a895b701da13cc18b8b67216a30ec0238021081a53ac6fa46d782520544076856309e6199c60083772b6e03ac5dd8147062e1b5c206804716cd1b5e0a884f3074a029485a8b67008e4f0411286d72b221e2236bc78307c61b5a5b3cb6702c605547f34b67a13a055c7ea46d78b4607b22b1c66718020ddc0a895b7028e0e941798bff177603b41c3831705761a6cad087790efa4f0436b91a128f637145b3840b267a4b1485a81c103e213c431a806b094212d497085630b1a361c2378897092a0f345cd8c43183605547e34c43a1e2435c7f683af2abd306eac994bf26052e6e72582b90026428c12b8dd88daf054418b95a12782051c1d2877d0d36199c60083772b6e03ac5ff8bbb0e4219bc36b8c1b188601dc0e380a507e6300c31a8b9a98872eec5ff8c0106ee199c0a895b7028e0e943be8c1b062e568434d93c10e421b5c33792f901ba03ac62180a507e60fd46018635188a4f7c0358b9b808e11bc44b8b9b1c96))) (q (ReplayFast.packedGroup 6 0x3c3446590d898b71aac24a4c538d562d92628c54126dd313e8d385a385de1684909455f8b42168c2af873b083e18d2621d59101ed2fc62c3823f0b012ea62fb87750e3d239619088e495f71b5434787610e350b6e27f88db237a566c16d94f093ff1df4189856291af1a442c048b793521d5c4d34087844200f40438d49062e0762433c4bf0842344a083c107070a146c0c191d5282e153a383c37706ea02ea382c0fd06c62062226c431164a219c22647038cf61d5435c466983ca310c5b0455386ea314a225c77916c10b16a7482c486fb04fc44e41e58d2a31ac3498c9f0d1e330c35d86bd06fa112c64481e5068e31ec1b983a288971a54635837d15f60c0c3498c9f05661a44659868f198606241a68cb7101a20543d191bd10d6154c23b8ca9099a1d64381437d8d26327c1be8ba90d1e330c2488ca9099a11fc650867918a254321bec6bb06fa54bc644437d8d26327c1be868f19861a54635869119660bfc1a695b086fb11fc65084310d1e330c2488ca9099a19e440a87a310d6235c223844b0d761a54635868f19860ddc1be8c8918f6313c334444b8d7a1aec3488cb30d2a31ac3478cc3074632241a68c4f0ade1c120f2cbf118b61a5463582b30d2232cc661868515f60c0c904880d102a1e8c8de886b11ae07942a9847719521334aa3844b0ade1c1a2a9cafb0d0a11044ff8ca1092e1aa421880ff1172119c458852f0aa6106425193ad0a21079634a8c6b06060acc3308bf9031632e4654847719421aa445b81e50b41314607e810315f611fc6504bf186ea0c7c5b086610d2231445f88c53850a0e9a628ccb30b5632fc2d28cb8989f0c9424891cd19521d646614b6989d61dec8ff479f989e1e7c6358c891952039c5b44c4f995232240ca8afa8f3f33046548c890eb65514644879f19512da60c98b688f3f33041858681189e1e7c4604c4f86960d3419f8b69198631eca68818d1751162e276858a988b0c6c148839e98871e0c65f4c3b8d2233f260dc7872a3d30463498b6098131aa416e887508d130069fb80bc97ff456cacc4bf98d4e07ac45b4bd1918655125e7c5b514592f363b8951e83f718bc0fd86349797320c65e834318e92f262b085a1076a00a226cc54109b12ec61c6815f23292e965d88ba49113125c91d849c90bf14c4251841504ce108c42f851102e202f402283c92462525242fc88910bd2ce62e984090846538497592e11be923960f78b3888ab11544724bc782be3afa5e2cccd199e1d5c6474bc3a992528212fc20b04bd2f0666a8cd70eae32525dfc63d294d2eee3aa84cd0cd12ec65d88c290e92309a5d8c7510e9a313a5d2cc5318561d5c6284b9b86260c6c0ef4b95abb2000422e4b9187c626225c6c3d127752e2e385871125d52e262da89e89657104c1eb9458960f2c1c9218b2a970f042c23745538d061b1c2a9865a970b4ad440d948909a92e0e1209256970314c42518ae0956b40840598ed1156a004a5adc0c123412ad61f183d7156a104c5c0947b048250f45ad4b818826078c84e9497203d2ad611e947b1596010420980c10f2e0ae415b82b915823bc4a4990a30c7e49bc55a4b7d8a62128ca96485f90be5252416c1a310591fc62e290b288bb0f543f84455880a117422a45498a92387a5bcccf1030522be2c98257115d2dde2b2938c812b0254ac24b758b8e39d25b9c3dd1b59088e019822296df157c2d04b6d8a7a10ba5b5cbd1011d21bea6680b689cf107c31d92f6855302e402b82a905565a121a8c4cf06a21c0a26dc4e709b50ff633f83fd10de1ae25b0c31f24192d7e1bc91a680d701ac0634b5b85723b4400982b7203d2d061c0935c96730e04b1f4b318d0e0d341624655a6665642327c4310899112e327865508952386285837107fa566c43a88e0965f04fc9214115822a53da593c29107492c9607f811e964303fc218846723ba047a381c685241220543d1886b11ae112c32a8702963f1b749038608961b0f84a4c4af18182467256ec16f01e52b66374936e95af2e94301415b8836056a533c3d32a9d215e2e6841b10ad19d653380731612378433a82eb0b42394455680c31d09299e039801300e6177456b8ad91b62299c68583df15152b6658486750cca010411e858127892b5e53380731a16502c6aa4a8b834615dc2e3918119c645e442083472bb5299e0598b08857f121c240879285632c6c15f80c3056129961d7841b1b5d0ac61588a5580e63a1246ac02d27b119ae29a95a88b0700b446a808e857f0ac415f866b0b060bac16f8227045a01ec60848d5a52222822c1c07305623a1415f8b4100a200ec71792671ca258542c989f6857f2c242c182b100e6084468582bf0c89160e5848073056219141588e850b060ac433585dd0e8e0bac17482bd0576095c1368bbf17822ec45e585f70be62f3c5e48683068e1b2c2d485a70e022f145e688d50f06124c243922117862bc465b8bc68b070ac417582e905be01cc7428ddb1d1609b412b83a114ce004a158ca650562160c31e863b00e6295c56b8ddb1d1629546d88e5114de1ec453cd25b2a81160e2c18de094cf0e3c5e14583856201cc68585c725ea38ba158c07314ce2c346f0867505d629942d0866505be376c062863f056248342c18db10ae22b645458add052a16bc53c4b1b80e63942533ca6500e6299a58cc911161f) (q (ReplayFast.packedGroup 6 0xc0434383e308f6124c02d8a15089a249271cc027003625d42d485a712da25ec24391e103be006c0128493188538866e78e1f931e16ac4b34e0f87c6378603c80f69bbf16bc2d889fa9b9f17cc2c68dcf253616342f988f11baa376e68589889bab01ec1f14d1793f627f43a48a0097e338b42c98e4895af22dc4ce428380420fec5f88d1717e20a0c2f983b515ae16746e7cdc919f9338e671897c8f6f1edc477428d80420fec151828d0171372e84c8593214537261da8027003618346d0c6910b0d0a0e5f883b515ae167408d8283145a368414c82950bee27944bb8cdf147616dc3ac89f7091a288a6d0c3b515ae16744c8828397e2100c1fa8da10506182a6d0cbf10bee36826e2c3e31b63124c03f4daf8b4e27ea6d0c98f0b52169c2d580b307c627ec9a1896c97e3100c1fa8bf10c06368451785a70b5628fc6d6d21512f1368656b83b50b3a28da6b4d29b03b12fc608d8ad713260ed42ce8bf10bfa1a4453682911a9328fc51b8d138b5e25e256bcd1307f6100c31e94e107ea0ed48f086651a520b8c19186bd0b424bac553862f0daa2b5a553c3f5076a0ecc5538587276534a620183f5239a483434886028ccb0b7c332920c9a270fec31e8d130b1a100c99a4d1398be0fec201863d29c2046c1da8a37226a168459a82e305de07ec5178d13074629b2689c40307ea0ed41fd92730daa47f266fccdf1475342e4ca85ad132133f64ca89910b5e259a671c96b0eae25ea66fca390eae279266eca3b19b729142d7897c99b34f6c9444cd792da33564fd8ccf8b5e27da65ac25b177f276c4fd875713f92e465218a3f0ea2279a538c5410a86436a536ca41147e1d5c4f348cb944a29043aa8a3e909726dc3a989c2908f290c3a68a4084ff0184496411b84fe046c7c7884b030e057c46590e28237211c08d8b91109659844fc411b9722212cb30811b14da0ed4538863d0b3a27dc2c9912703c63cd2538d12503c63cca08dc84b14e2046cb309316823729b4425811b1e1a0f644c48b9190960f8a538c27f1f1e29b44258eb907a6046c5c84a6d909609fc7cd90d92cc229b498b911094db211c42590d92cc209fc7cd80351cda39ac20183f5076a0fec5389273220e51bc53690fe94e309fc7cd90d9006a046c20183f50c162efc2b291132bb243fa425c0b3108d21261958134908f080c08d8a708f6f16bc48647b388020fecb094653996a256c0ca89528bd744d44b541c987b6436208dc5eb0236061c0af81c904060e941c689390ca6011c0c3838d02be024493f885b0f7a496c039827f00420fecaef8d9504ee443412880bd02fa16640b746538bd6046c0c3815f012249fc42d88c521b1072604887b5108a100c1fd80b30506072486c8f0d0186429487a858d2669072604887b9234600d4b3083bd262e0722141c02107f60a0c14d80b883931594048927f10b61eec8c2840307ea072429f96090ca64e1488841c980e61edc0e48d290f651ede20183b507f639b4888939d220d1ece20183b507f63ccc9ce8f2a823709fc2f5840300420fec7c78f9b08260f3c3db80b301863ae47db803115aa099ca8f829b017a4cd431a858d116a4294423884b109220ec3d9885d2ab20ef4858968328b256fc344811b032a4fb44ef47b784fe3e3c2f58f9b079e061c10183a5008e0e3447c89db018e01ec4b5827f1f363e3c013801b1ad6279c7af85f303be278c8f08b888bd7438c87f83d104fe3e948718035030e057c04987b92402468c2f583a504060e343de925b086e09fc7d290e3006a057c04987b92402468c2f58203071a0eec22080470f761f7c20083f500420fec05e8171289e279c29785f709de27ac266911a8bd7438c13f8fa5006a3a2c74690ff080610041fa801b00420fec01280b301863c8cb30912700920eec1de931700c62b5413384410aca449408c829b01ee180c6ea916f0d36471a13fc7b70bd6361c13f85eb224a43fc3db83f5199e4674825818707a22a2a667c5eb008e1eda2f5c01b19aa1e5c66785eb04053356060827f0406335404b8187074a0e3449c815502c64014b06911a99ab080c538c187074a29c2667c01b0f2e0e923dbc27f21c517ae3db818684ff006c2f5820304fe330e0608796998316ac4fb427f8bd609fc1014cbb930e0d0c4cb4cb9930e0cfc4c14cb5831606244f0427f87ea006c01083fb018202dc05c80a1013e09fc59788f911ee061c1a1890f02da1c7a2f5c26f0bd6061c1d2838d11f2261c0c38097127205540b18cb48bd732ec137864b04de061c1d2838d0bd632e466093c11272058c6b59052998309bc1d28187071a330447c4cb98bd632ec1e7826f074a061c1c688f919820e344ed840107ea006c05285f71eed17ae1378cbb074a061c1c688f900e610041fa83fb1cda330c2f58cc1278224e427b84f5208232e4220852f006e3482661c26f074a061c1c688f9220e058c49c8cc1812e261a65ec0bf07c532ee1378187074a0e344f34cb9830e05540b18cb5079e3fecb069106996b3fbcb0690ea9967080408c807e9943096c8da4c9f8d2e16025a6c421097a39320e9c1c103a600a2463c0ff0622231c35c456d8ada0cfc1a68b4c992b13bc07784f49913058c96942c180620f74b0240d985820364ab74c518942314202fc41500bd31ee0fd91d90c5d314e3578c5298d712ecab748cb9f1e) (ReplayFast.packedGroup 6 0x27b435e84338b4e279213fc26500e20ed464f8e4d00e2046c1da827f11ae29b213fce4d035e01c408d89eb00561bcc37c84c708020fd41da858123661a7c34889dd09de26bc4f4852f0e9256744f688150d7a21ac2a389e5088e1ebc00985ad086610c4912426584fe3934132893b13d5099608d807104c93a3672689e684ff01c408d826504fd3a2e1e08a36931f15c44c74e858eae265213fc93b04fe393408d8a6d132e310e621857a9cff28cc2d38cde9cfb01c41da802700360774a8581d88b131a7c2c44249812e0922657ca6d072e0e446918c438536243a13fc93b195e39d4ac88e7504fe1b04038894914661a4c62183b5092644d44fe8e7b8b5228ea13fc9c100e22524519868b12fa06cc818827f023612442a08a2884ff24b46218473143a03fc243827f0c45310e00d8025188525261da89489ceb01c41da88d7004e006c8f081df1482388614a8e20995f24ec4cb49498d22162249dc0710e3d24c61da85808a4f3934038811b127232bc293894712621d643a9894912961a3c36a87189263149c4a3893123c224d2498c93f0036009416180f10a4e12444a34527995e393449c811b004e006c01080250eae1d6c3a88949127e252c4a280e50daa485c49885270312244c24785b3127532be7268939023600841fd8e751cf6251c3ad8751127e252c4a28caf01ca02f273dce4d127239d4038811b1cf624fc3a98afb129539ee72689391cea006c01284e3092203ca73ac11b08020fd427a894909ee1d5c24189469ce328fc5218749148139ae3a78a3e9ccf100c1fd837586ea59da731c3f50036027c14b80a49cbf0fd400d80a105320e924b3c99512ce16d44c74e598a364752728c01b004a03c424280f89c9b39441d28e4d053223c235ec3b50d7939563db89089ca3242c726d51f1c9a01c432589929c9f25f44fe85b71465393615189929c9719644b34b35966a28ba724c3b505c60c6c2d08d489c4301c43254d298036009407b45a5876a1692689c01306563f9213fc27f13f92f365538a490ea628a2553c7590e9a28aa141c283148a1d6c51449ff948e1d34522489382360a0c3ab874d181a291a2bdc391072e416a226c9790636279a1d0c75513c10a0e3ab8759144d07964958757123501c62bd81e5089a17dc0388994835b27dc89a896c80e315ec22685f700e20a0c1da83a10b6a06b44c886bd8c3e16720d6c5ef0bee046c35e87510bd6224c4bb89ff035a19224ffc31b004e006c4ff81e10511224e1da86b50b411af61da8a3d226a25fa2f5c3b50bd627921d0c5ef02360ed4516859d0b42187c17182ef146a0e843a889e2889b07942bd80710506046c1da86bd089a16742d0861f11262a9c2da8a330e9228d2553c2ef05c6046c5228a470e9a0e9c4f44a718b6e16e45184893876a0a0c038857b03ca1af4226859d0be6168430f811b174a1ad61779236889b046c51c8a3b0d6e1ad42dc875513ee288c24783e3090211d4493805b1412113450b46bd83ca15ec038828302361af451c8cdf147625dc3a4831b247228f235ec3b50d7a167239fc3b5145a44d44ba46bd876a44d430f897b12fa1d244bf41e58af60a0c08d83b50d7a167489a85a10b4a187c8f182e305de473490681e5074e27ac4b589e313da16dc3a589db091a27820f2d1e10036009c0ef811b0e7e079451989a904e2403c0d989c083cb046c3ac874d145628d424685b703c91cfe4be874d12fd1af62bd80710d7a17dc4c846bda3c201c408d801b004a28ec39f8a3d0e961af239fc071147615ec20183f50e7e279461d860b179a242239fd1e10236006c01287590d7b474c511457b80e20a0c1da8a37226a168417182ef1a522cd42bd83a713cd01c603886bd112629c403886bd112629fc2c68283145e28fc4f3831b154e046c20183f507f6182452081cb0e9257dc1138a4305de07bc39f4aa78bfa264a53fcd13147d224e694831f13cd1af6038811b14fe1aac8f086651a52224c35e8aa71b9e28bc4bc85fd0b6229044fc8759091a28926e7c5ab12f129fe038857b14e3169c51f457b8af628fa449c3231a5115ee1c3811b07661acc3a88a6d145e290c2fe86ad0daa4c4c62f956e86031ab436a92ea827b27a42d389e280e3373c09e830100e2485453f413d8602373c2c68283023617dc09e85a714661d5c3248daf13c504f61808dcf027a2a6c6ea890c827b04f41808a71038e17dc6e7811b0af628cc4dc8759069a288484c8013091a0f544fa457b86021b0433c813d14e2071c2fb81af1b9e177408d80270036008401285a90aa215ec44987a31c423754246890f0eb2544a710ce2113622cc617f8b30827b16341808a71050619246d781c7035e373c4f489e30b52154414185dd08060fec36086790d2615ec44987a31c92490409e86389c9326bc4ed89dd0592124c48d4e21946616a44fe4a7f932a169c4c74a7185060c041148dcf14e22a6c03d8a7e9b5f100c1fd8563a41e0c6c2b18638953736bc54d89f49b5f16a46d74a7185060c046e78323044e0bbc14486c10d26197c9a1858d02360fd400d80250c9206b43a08fe11c423924621849114e22882724c5a91c9224742488a7113e5392600d80250232310a71cc9ef0b52281a710c6c10d2608a400d802500fa310a180cdcf1c4217dc71c85ab0b5e16c45198a3113ea478424389b9140e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61408d875704fe06cc0a88e4d00e229b414186bd19be169c519868b1ca1061613f8025036605442008149029a3934038811b076a27a414a8a6d13d600ac35e86f70eaa337c4f0818512a60e1428d87410cbe160409e42959c9a27a4099c1b302a2006c0128133086509fe726811b04fe27a44f6874913d60eac14a8e4d04fe0eac4f4811b13da1d244f583a10366054400d8025159d0eae08d8e4d04fe27a44f68749026627aa13fc11b03660524038802104fe1d444ec8a43068200ac3258e252b9e190a13fc11b04ca393413f83a0866f0544728427f83660544038801b004a1c7c13f8ace829306cc0a88e4d00e2046c00d802502920e841d5833704c90eae08d8e4d02920e840d9815100e2006c01289e913da1d244f583378db60cdca8780f887431c6c93141499c9a046c1da83b3238a05241d5828313d20e844f543ab83660544038801b004a0cdc34c80f8829306cc0a88149228506164e2815108020fd40988fe709ee0614242891a82931004012814d1cb20522132c9ff0eae1d44524413380e20cdc0d98e4d02361c7c15d869b060200940a88401029a1ba413289ed138a279c3a7802b1a2604cc7f1841311b246fa099c3ab0266055484c84130b8e4d448df426585761a6c180802502a210040a683f500361d4438d89d909c60d04079831704c910ce07c84590529109635686d505624baa14ac1b302a2006c01280f90d323934038811b0e32394436a871b0866278213fc11b036639344f4824909c601c419b81510036009407983170d36054420083f5004a05344ea834104cb470c7ea857b0ff6054c7b9424982a2006c012871b144e1ab436a884b05624bac34c869b01f106ce2128249036606bc13f8e4d00e2046c1da82650b02197c34b8a6d052a26fc52289ff05fe2cc435e8d4f1026337c45b87ed0a4e338c0e589948a4f07ac13882151bbe016c1f1429580e2046c1248e4d04ca0ed42c0869714da09fc3ab899723e6243a132c425049206cc13f82650a4e393408d83b5004e006c0ef9135052a1d5c73f875b076a44d427587a30de50a5621281b3004e006c0f081df049209fc1328527023615ac2758a27052a212a2b5c1b30036109401381df0492078472680710236486c5364425849209fc13285271c9a01c408d842514da15ac67186710eae27fc35e8cdf0d1616ac518468b876a542a338c11b04923934038852704ca09fc212856b14da06cc6218e7c8ad701c408d82490a4e099413f84250366071c7428996849306cc038802700360924b2d84e5876a235a124d1e1023615ac13f82011b5a4a6c0d981af04ca131c29382491cea1d64272456b836609fc08d91e1052a0922272c9bd144a28bc3458b3109ca11dc40a8a0b143221ac21884468493009c00d8d6903c106ce0d99591036609fc13285271c9a01c408d82490eae10946578996884b109408d4249836609fc132852700e2046c124842589d61a6c8fd871a8493046c0388e4d14da149c4868249132906ce13f8e4d00e2046c212856b0ce229b40158949148a26fc37c8995203e06cc14a8ce2929315ac21285650ce2149c132811b04fe0a0c27286a11c9a29b41da83b30eae1d444e08a49238a275c19f901f036625f414a89968ce315ac13f82650a4e046c275867112772894425c75b147d19c608d827f0ad6149c13284eb084a212c3ad89bf127606cc3388995052b0a542bd493b8722407a425ca27109621b62da897290970ed489a87a38b4e288a38dc71b14561d44513471b8eb61d4c523467192e61d6c4bd456b84fe09942938071023615ac275868f0ce22bec36089730ea625fa375ca430ea62892338c56b0d1e149c13284eb084a09fc038811b0dd619c438d46eb8d1e1aac9758afb0db6212c0d9901f067e27343a989d88ad710942b2856b0dd6393c37589fd076a44d473d46eb84ca10041fa8487091a13ba2b5c42504fe0994293811b08020fd42b586eb0f462a9c27785ab0b6e1af424389f68f4701c4293848d0f46262412488fc8f4716dc21246eb8d061d6426389bd144a11dc0d984e514322cc45058431127620522b5c4250d0609fc08d875904ca131c293856b137a289423b84e51432282c218844710da1e8c65b8491125115ae212868304fe046c3ac8265098e149c038802b0dd625244b489730566139423b896f12e21aa4218844710ca21b43d287a30ad62cc24a4c0710c960a5415088f0884b09fc132852700e2046c00d8025084a2e244a48a330eb2288427291d097130ea45198757146110961da84eb084a3f3c379ca210eb628c2212c94914421d4c57d8a3484ff01c413f83a91c9a0ed44f18e8d084a27ac379896b226a4d0c09e89e48de739344f18e4d171209fc726842513d6149c13284eb13c21bcc4d781b3203e01c4347871b0db6271465c801b049a350c04b94328de73934038811b0d36564438d89e90daa10ce3a789ec884b39344c3842513d21bcc13f85271c9a01c489988f8884b39340388e8d0056261c08d86f904fe1094710896a884b407cac881b3135d09fe726827f13c6261c21289e90866071c379c5b512d510ce4f183b5004e006c0ef913508651096379826508020fd421282650a4e006c01284e523c2474249dc86b088d1bce13f82650a4e393427589e113ce39344f1802700361bcc4f492152cb51bce726811b0e9e) (q (ReplayFast.packedGroup 6 0xa3c35e82dd12f625b42d6897685bb1af466a86bd0b7216c451c428f8506039408d8a471a2e16e44bf428d920e23f41db88fe85070a0c0f5831f01ca290c1bc83a2850707ac072801b004a0a0c14682c3051e19a4163c49311650a3e18f9239241e0a8c47e82a3003600846e2428d83d60c7c14680e523c2270a141c1eb063e0f34141828d052a0ac435581eb01ca01c420184010756270c349828e851b07ac146923885070f340f5829501ca01c41418441076e0eac90786bd0a4d0a0e0f580e516c20b0c1e68295063e01c4013801b0d260eac91c920f0532077c4b786592d3107ae072806b13da07ac4f382950d7a278c4f285a900d607ac4f3836106c6006c01288b313b507ae03589e9023603944f68363135e1a1c53683050eaa27840f591d5138a0d1c1638283177d0b1e23a854f13be131c24089dd241222c4435881483d701ac08d89e90eaa27841b189af060a1a1c15980e513da13ec28b851b13be254c08181eb138a0d1c16e8bbf058e22e419b42c780d627a418282c6866f12044ee42dd80d627a4159830503d6271408186a302360b7443b8369066e16b42f542dd820601c41e8846883d7040c03589e90d46046c53680e513da0ed41d986e1238a0dfc6a7861f15ae337c1b681eb05ba21d42d388b913c61a744ee4363a3c201ac08d8a6d01ca27b41b1869f0d7a04f466f43638d5a0aec9758a6d13d21af466f813d2bee073c2d78ce285071af41414361852a278c038848b13ba0edc24989da859324cc1a48984836717cc0e583a881cb0394035811b03661d244f487251ce20e94151890c84cb100c20082f306e6199a0d9c265036628ec0728cda84cb01ac4f5811b01ca1c94738829f074906ce072806b13d6046c3928e71076a168448782ef05c619720c2c5b514650396392818501ca0aec16440e5823603940d98483141601c44de8477091a124450c89f912520924181929b23c625e451b806107822c820d9ca410e962892072c01b004a0394249848723c203da072c295036603944fe41b3852a0ac40c2872502361d2c0d98a21059212442418d2883671b1408d874b0d4a01c4341826509261234243892308f647845028a13036626da132c11b0e960614132836106c63044502436389060ed42db896f226a16a4504436193e6120c4f742658d8a046c3a586a500e20edc13289f285931aac20184010d2a0a3e97586e706e6462a132c071076e1a0c24891e108ee24744d889f1036710c415985750ace53cc16441858e4a01ac038811b030a120c4f389dd052a12344f183b713b501ae038811b070e01ac392874d030a0994423848d09060a544fe80f9941e0edc519406b80d603e4522811b070e06cc5df828f0b72338a19bca6d03d2079c66f85a515ad0a3e522811b177e0ed489a82838b5a337a0d9c06b01f2291408d838714da292435e8cdf0b5e338c6ea890e81f301ac07c8295148103e60358a3300e203e4514848d13fa0edc2418a0e81f301ac07289fd0926065449640e5946601c41e683b7141e1a4c3608e4e80d7046c3ac80f900d60a0c0d98bcd01ca353c32f86c1066d06ce14180f900d601c42418361051e12342d283ab08ee0e0c3138d4f181a1d0c32f86c30dc213ec24886c1086606cc1b1856b12de282448f8a0309ee27222b5c3b712ea28b44928a15139e13de18381e901fe0f0415a8c08886725b44f789f5123a27c44e389f7060e07a434280ff0d5210c415a835f2a4d0a3e1b0807104920a3a1b0c11b076a0ecc94d869123c6124414a8847141625e44948a3708ee471434283070d4e07a450c89d301fe0ad41af83431032203490491e113790a0e07c806b023601c41418361090610cc27b8847091a0a541d544f780e2100c1fd8c0d091a13dc8f182950c6513de27b89f912da27d430f8cc089ef092430f84f7076e149e4ba85b1145913de71c8a08886701c494d848d075609fc32f86c08757280451a83b714210d8608d875900e20ed45e689a1116a0d8450986a907564a6c8f086c1226a28844db869314460acc17f8a0503d60edc4f98493124603fcaa643ab823603945e68337866e288414ac1e505290cde4b986bd0b56288a14ad29b1b910a3e24689f8850700841fd80bc83cb17cc27241b392ba0edc4ab41ad86120ed43828bf903ce242489a88ee820f0ed40d6406b82361d5c4a3810702360e1c3ab81b303ca046c141806b02360e1c536890d051e1922035c38714da0fec035428384ca0e1c53683fb0c4e01ae48689950536025c03541b382361d5c083818912c1041e08d826505060e1c53683851126146c655862719be2b5c0f583850a36046c3ab8e5913aa0d0c15a88930c4e315445a8cab1992286c0d9810702361d5c506868503d60ad4495830901fe1e9c90188b1098e153a0d9c0e901de24ac57b89bf01fe2ffa07cc1510036009407c81b323c2569a0d9c1b301f109fe1c295c281f3054408d83870036009407c80f323c20a0c094848f196906ce08d875703660a0a124ca2f076e282a0d9c485031e24aa0c2cbcd13da27ac3a589e082931bac4f3407180e2478403881b302a204ce00d80252b4e03e2098c665060103965208759144901c67268071023604cc0728a6d132a47cc48640e5830a06cc0a4813313aa09fc01281510802053408d824901ca25840988d8906021a6c19b41338266) (ReplayFast.packedGroup 6 0x1d6c03e9545119220d40c688ab11da23dca68819311d5235e1958fca8b1303a4aa286b90cfe26ca1b5c027003600840129513121a244447b858911ea0dacaa2485786ca0d7c4ec46eb86160ff2306c365117e236c2c4872c884b24ec4f34305860a1094271c3511209109608d842500fa242c3ba890c884b0c1427184250235138e359808100fa0e8430683010eb6138a212c42501021bac07480e7120a23e43a3807d0616063447f88f52a2223b433f88c129a2475c47b833f24110c1603e868f060a2434482811b01021d6c47c4305860a01f434d88f4860b01f4347890d00fa1c443a38679060a06bc12788f08cbb020447c460d810201f41d0830105622892271c2b113cd109604080270036008401288f911d6064ca894351810223e403e875312160a6621289108523009c012801b0042544c03e8401076a0ecc1fd83010cee244494785890f5d05ce4ef84ff13d905361a8897e810301f40b988ff0d320a44475829907ea006c04f83b507660e940a6829f0cee0b7c040429f85ce0bcc1cf429980fa197414c414d8802009436d870d029a56ba14cc26f00fa01c433a88570d320c0448884e312160a7c14c807d10ae046c00d8291004e00943a7890d09161834465d5a301e1138e2718904916739ac51248178d1e0c02271c8b3052201f4013801b05320a7c42b84e31ca2205cad148b380e205cc0108a0b090252c46f489f8852323c40b9829101d223fa148c07d11660a4400d802100fe3282148cb270522311417982e91716092a459c90b00fa1df472f485782e623fa3d9c6990601199e1da83b31a922cd435784890d2e4722244c3b5109616720b9c48900fa199c0b987b312151ede347890c8f6701f436a86ad04020ed41d982b10c3e19dc484868f0f6d199e488890b00fa0ed4333869717d1199e22086670f66241414a890d091216d4483429580e20a54246828c8f67046c03e874f08962432333c07d0cbb1df448545898b12215a244c8ef0912242c03e829f0efa1922244c8ef00fa0ed424491350efa36ba244c8ef1096399c244831b00fa1d9c1d3448988060ed41fd829f050a1eca1b9ca430c2628da1a8c8b30a0a2532141c2f705d62e2a040c2e9073d01f603e88ef121601f4650801b004201fc041848f09260a0c040878d0d7a3952040c07d00360084650807f010611f4092812d0926123c48782830e8e242c333877100320204244865d08020fec291830f0d7222fc460889106e60d444da82db13850dce5098a2b11c2590c4ad435186a22eec46589cb06e64ba2465d1bd2b5a0b6c4b289d9129604fcb47448980fa006c0108ca100fe020c24488fe917328c42d78a2c916f25cc2d58a20916b1e0c27289e2916713ec27f811312e122c64d485a5147521be1e9886e912725ec2d389748b1313ec27f8113120107560ea858890ef100c1fa8603216a1822437c3cf1dcd1a0634083048cbb1974486486b946626e41a689e290af1414476484b8806006c01083fb004a07ec5e4862e8cbb01f432e4589876a1622423c987069a260a418c6ab0d5a1e2a40cca3f1432231c4944815947e28dc2d38a2e90270ed42d0480d808e437a3f6c3b5227101f603e890a8f6744d4319407d80fa243a3d1c2e52a850c1618291f72a89044e1d9811308dd1c6e1da86790cf61a0c2c08a3086230c4435c470586220c244f440818d0e19ec4df407d810201f438286eb010201f447483e300b607ac3a3878108ea243448086a58cf6231a040c6a5076a44d415880808de721bc05c40818e4a100c00d802107f6242447e8ca101021bcc38d88e50c7223cc30984b10eb3435c1ea90e08e37242439283b311da1ecc5c389010782142c86983db21f11bce35586f28e0b07ac1da91350f061c6c382475595361cfc4fb85b314711c6e0f587870f060c6c3528667004e006c010802500fa2434a8988e906221c0c45f88db00de590c47647198c2652d2352c1eb0d4a07ac1da913512221da43b786eb00fa1c12375c0270036008401286ea80fb01f41f14705921223f4379c5ad12191bae47c9513032a23a2352c771122119c603583b3022611bc2a5962080d701ac0f589ea81cb07ac0728a488cdf100c1fa83b50b621a440e58b708ccf199c485866980420fec67f46678cce243432ecca10036008432e4667921e07ac48586658d660ed431f859d1ca919766d880828a03140450f465986be0d0c1cc45b1876a36821b6c4b506d909961bc82648af700c4a9d42db8e960b6a2b5c3af10ad154e15195348a4f1034ae8451781662b2a115c5a9045513de01a83bc80df1d2c0374469807e57a210bc059042d113633a8c5e88971a3c225417386f205ca0f5c6e903d510ce8a9941c87ff0fdc682436d8cde0ffa1b4c05915910d8e1ec883086c3105c6be42dd82c6507a147c3b522690a0e48781eb83d6046c141828f11960d8c151802700360084012890d0eaa544a147c28f091e0b7219bc4811a510b7616e81eb01ca0cdc1b08363874a07aa1b0c2a312210cde0f582dd051e0e94907801b00420a8c8f242dd81ca290c0f5837907460a0c72481ea851f0a0c1478a3f051e27e416e85b912f10b760f5806b13f20cdc16e802107f60a742a980b8866f07ac0728a4306f201ac1d382dd8b721132147c28303d6039408d83b5051e483c89a8a471a2e16b451e428f8506))) (q (ReplayFast.packedGroup 6 0x24643098189133602b44a843038d0e2cc4a748700858b26bc48d868706060b143804335908e265a099c01906d65854355842517160ed41d986bb0cee04cc03e840308020fd430586030536025c3b4863b0dce0ff419a969102dd0cd601083fb027e0cd43f080bc884b00645518de882671094099836a884b006412d8aa306d61aac15d83b507661a5433b831908060fd427191c3084a073c8f0870b0c15138e1b5849f80422e748e0447d8f7e004a224c07d05360a843208298884b00848e0436b86d60ff600c8021238237a21b5c01907560dac0d983b5226a342a179c999132e26344a788e113150ba617982e917150ede174826485331a2c013801b05310eae00c83a783fe28fa148c2df05d20a42159c69705650e664598a4286fb19f44634371884a1e4408d436b80320d461da8a7115361d5439f91350b6625ea17fc2ff145614044b242ff85fe256c27f895885ff14142858a1285a7096c00c409f876a0ecc04f41ff876a16e42d681ff12f10a660ec83a883ff44d451b40ed812e0712074c0971c9502060ff93da803302044f9801913b627e407480ed13f61d6c08d80e70ec627f44ed89fb06161d6c013801b004200940c9818d089225541c28703119220d432c89c70dc20df2073c9db13e603b44fd875b02360c2c013801b004200943c68193031a06542248955123a039ca6889b10b12271c41988aa81db276c14680ed14010a36158828c81d327e415880190102042c074828d8ed2205c03540e9810200644fc810b13b627cc4fd875b02361d8c1468299004e006c010802501d10a664ed89f3031a25543388494851b27cc14689da8217276c4f98a010ea6046c07689fb0f1a042c146c1951239042e4f98a01004e006c0108025021627bc074c0e903261122085c30b0ea601f4013801b00420094a888193117e11240c6895529a2271c36780ad133d03b63a9811b004e006c01080250eea27f4076834f069a0d0c22489b1138e039c48e818b165e2552076c75302361dd44fe80ed11ba2244362914b13de0654245891c81db565403784fb09fe255408989f08033020400c80ed02160de43b3916513f20ac418086990d1e127a085c019010227cc50089f90efa046c3a7844b13f503b603e8297131100664fe81eb00321dc44fc401993fa07ac040801912da041c07689f6820f041c4fe81eb021628044f989f109fe27f436281eb0e8e27ec3c4830f0b4a1c0c4cf88bf06de599a083c9fd14021b140f5874713e6041c4fb810b13f61e2418785a50e06267c45f836f11b61cb403784fb02262552085c7830911041e4fe81eb01db377c3c189f8803327f450086c503d61d1c04089f304020c6c4fc82b10f06041c4fd867b01da006445f88db0e3201bc4cf870912a90066aa2831113622474085801881db27ec33d81eb0e8e27c414688df118621cc381954506220b4c4d8891d29e203b44f7428d8d8a07ac3a3807d0e320a344cf80ad12a9020604089f8852b072c30442918cea09bc1d3428d86e2142cacd4081852a25b414c89fb061e02043a387870ef61dbc4ed89fd14020d9433d86b9119220d49f189f505220a32040c29512da0a644fd81eb13fa02042da89f4853301f43c082990536262214cc1eb13fa192c2fb8988852b0a544fd8781268607ac4fe42958402041c359829503d627f40408a9a852b0804083807d0e8e1e1c3bd876f13b627f4500830b0cf61b1435c88bf11b6565438c899f015a255428589f108f2062448e4291810227f40f5878713b609c44cf85a5199d0a361cc834d131226c42f981d4810301f4158877b0d2e046c1808a010ea254c44ed407d92160a440408295051a23fc48582b100fa1a64180865d05222c6408d429589060a52146c441052201c417f808106a2124414c828c86a30bfc040835108ee0dac14c84410cba0a44038811b120e0eac1db875113f50dae148808100fa0ecc36a921c85331974148811b161e242c03e869705310d4617f844112160a44040829509350bfe040848d091e01f41a882ff0d2e241a17fc65d12160a4408d807d076a0bfc3a88be914610bfe48582b100fa0c0417f8a3486a30ed400d802107c601fc89a8a7b121104f64f4813d13c616d42f542ff921601f4159c3b517d10a46040807d0ef6242a04fc2bb0d3619da040c08111f2009c00d8021004a544c04f807d06a21d6c3db409f813e01f41b584ed11fe0ed41d9811b0e261c3415988f505fe0a4419f88f7057a53448e2867711da244435886ab12020ff4486429180fa027c386871305210dae04f807d08020fd447584f10d32138c08d870d056623d41a5829185220ac448542b380fa027c3868713076a0ecc15d867705661164182c6ab1d110ace20083f5241506b636a868f2701028627f8a18813f01f400d83f5060a028404f80810802009c1d9802107f6009447c9513121617dc5d491ff121a1d1c3b186a30c1a23d41b582b32a8a1b6ca68939b117e162c476852911e646f447f95ad035a2404474847d11991836182890b00fa0fd400d809f014247fc3b18911010223e45d4890d0e8e17dc01380250042544c34d80e701de1c8447488ff0d861834ad5430580fa0c14332868f09c6046c3ba890a8ccb009c012801b0042544c04088f904de01f4486875b0236236447a82bb0d360c043c886690cc9236604088f9121a) (q (ReplayFast.packedGroup 6 0x4ff400d802515ba029420184010dce03940358747027e0bca076c0f909260294072806b0d7e1aec49880e907ea100c00d80250c1242d407b40e9876a46cc34e84410aca0294072806b00fa009c00d83b301f2375424084870f1a1e4c14886ad238a18ec2f992eb03b21cc444b80ef014a03e41e680e50772468c42e842b00260b2465d89d681cb029403e83b5004e006c07282f103d61414151878306d613b4074869d2366161c1db85f314c60762074c50500fa0bc40f5878306d613b41e68771049203942208401004e006c1fd84710a460c140a880ef219a077c0a680ed1f3e03a482240ed829a009c28282f103d61e0c1b584ed0036039418280ef03be11041e68151219a0924200877107f611c429180ed0b723d62076c14d01ca110417881eb0a0a1e0c1b583cd00fa0c140a890cd01de0924200877107f611c429184ed1c96312407680970c763ec20a6c50505e207ac3c1836b09da1dc4124814c860b0bc40f585050f060dac12484ed0ee20c140a6c14d05e207ac282807d05460ed42ce863b008d0c1618285b985e207ac282878306d632f403e430584920bc40f585050f061dc4072836b08e2100405283f509ea0fec29184ed079a1104a728fa71f3e14fc182450581f2141414f80e5049203e403e80a505e207ac282878906f216e414b8c45073e0b8c8ec8d488b73100c1fa83b50c1246ca282c48701c90bc607280a505e22914278c48701f10bc605280e50d660dac28284ed12fa061403e82a3076a009c8d985f30d3a161c1f183b72bf60e7a124c0e5090612041b540e581ca01f417882490ee213c2124c0e50b160bc403e8249053a0a5c2d6c299053d162e1bc831f0eda0e8a124c0e506f2006c010802524820e7c171831b049116260d786808a5307bc3194505814a2902278c2a30c950bc605282f107fb01f420183f505460a5c30442f181ca49041b584ed01ca490405282f10ee21af40f58cdc85e303949208379076a35242d082e3073d0396052807d01ca0bc43c2878706d637542448d4886e3006c0128a6301ed0bc607c807d15ca02941b8807d01ca1e24151840100360ecc1fd802501ee0c4c1cf82f106ee14a469343a185ca4b6a1ccc529286211ba1b8c0a505b303943c1831f00fa009c00d80252aaa03dc34a88772b2224c4132839f053a0a5c999429f876a205489a8b3483d30ed464f4131832a249a050c40107f6148c3d78a250142290a08dc07b053a08b2052c07d0036009407c813103d20a7c052811b0742121c1f191e11bc1029614f81e9026203e405283712ca20f8c16c8b8b090e29aa174c2bd0db6138a052c0f907c603e40f480a502a20ba455140ed853603b20a6c305029a0df645c85b50b5628e2182ca2110da289a174c4ed05620f3403e8401004e006c1fd8715171617dc2f783e305ce4a3c0ee80792b420c1472584411b7236ec5be8db4853f01f4174829f0efa54c2174c07d053a0c6c02383a505d20e7a14fc39904de0e9414f83fd05d20df45c543fd873209bc1d28779076a327c59a43998cea0e641d2829f1716011a1ccc14901f1063e49f8923031e2782052c0a505b303e403e8d8700fa07140a4c0b307c5029607c83f5076a006c0a482b109da17dc2f780a505b20e6438a863b1716167458881d687330b6407c814909da17dc00d80270bde07741fa80a503d204c403e802502360e842a988ca85b303e400d807d004a0f8c243807901e505260f4813107320b6408d844b02910b6635584010e2a1de45c5867505b201cc23e8aa500250e660f4813106e20e6408d871505d20df45c5829f1cc62c444a2437d85be19d4137839e866f100c1fa83b507f649cc975870d0236192c1cc42b59226251c49e837d128107a601282b509e20cdc0f482bb00fa025c28282e705960ff2282c0f9066e12340f484f10ef630e485a8b348a033e8c0618f9089e303e424681e90902123c098807d0036009408d80f316d2547c5c844ed9baa01f20f4c02503d20ad607c848f0036120407941e9866e07a43bd877701f20f8c15d80f900fa01ec33341e9866e13ac03e80f9091e04c42008027003600841fd8025023647ac2a7871f0db6123423a852d1d3a2e442f783e31baa016c0ee84ed2b420b8c17e8bc9199204f442b84f11256275450d8a39164a0ad407f81e889e31d442da8a3489db25fc4bd875112d50cde07c848f066d138e355868f25d5109665c8984869754cc03e42d385a624d41a089ac85a70d2c19f893682631ab436a809f01f201f400d802507c6375403c813105221ecc07b42918036008401282eb056209265e48d4882631a3c3b0813083d307a48ac413388020fec398852281f30dac03e813303d603e4072806b24820a8c52040f986d61a3c07c813300360084360808505a503e6099836b0032122c07c8291084a17f42fb8248884b01f4072806b052e4902148c0f906d6100c1fa84250d1e1a4430540f982660dac27180f900d61a3c21240f986d6122c0f586ab00320ed41d982910cee139434780f889c7197c212c36b064a04cc90643fd97160932099c01906d6585435583b5076600846f486bb0cee1b0c2128b8b026647041b585b1035e177400c8de90e8e01f41fa828f0396073c03b866f29f21da461d84b1066a0b145248a3b13d624b43098189135202b44b142c580fa0b1418189c31376) (ReplayFast.packedGroup 6 0x61600c808100fa042c150810707aa0ed489a820100e2100c1fd81130eea1e0c3c08323030a07a401586450c720a240ca81c7003210041fa9099192a265c37e90d083d3061400c80710102044c3ba8403020e0f543c1825b02160fd4305849f00320ed489a8201032b426443585a9147626ec1a685ea830b0064038808102261dd4158810707aa38b435d92eb0d861e0c03e810b04b601dc1da91350e8e13940d985b10bba18ec0c881af030a0cd4162899683231a7c0e786d6822702041da810b226a08043aa81b31bb5042e010810b03de020400c80710e8e25b44fd8ddf0b6a27dc4fa85a50d7a294c4cf8a010c1e18ec1b781e90d1627f44d894ab17a2237a085c081003201c43c1828d0f0207fc073c10b01cd041e040801900e200840c89067022607ac35e81070f061e040f7810a820f044c01081ef010207ac35e85a5022606542ee80190322419c4b689fb133e16d413889f513b607a4117810683d7044c0f58cd7022607fe01081efa382096a0f5c113032202040ca85dd0c8a00648338e31056201c4201801b00420fec3c1828d0f02042c31c825b010a1afc09293a88227064404081950bba1914089801920ce38c41588071080610041da83fb040244d40d987550eea1e0c146863904a21aec13a92eb10061b9c8b99136832b044c00c90cf010201c403e83b5005618ec2f990e10b3a164c4fb8a2d04b60d442db87830f0225dc4f28a2300ee04c2089c019219e020403883b5022600ac31d90e10b3a164c4c84113876a1774089829909ca44d46ed4113803206448338195010217743228e31219e0ac4038807d080610041da802700360fec0ee81e1040244d418a87550eea1e0c14687810d2a042c31c92eb04b607bc373807706f60bec08985a91321044e00c807101021e043c1828d0216177439f8925116a0f040c48a1512ba11b408941958bba00641d4898f205d064600c90cf010201c403e83b5004e006c14d863f0c82112415090e10b3a00ac0ee8593205e15c451640ef92f6269c13889e8810327e41d38195010227e400c807100fa100c200801b0042009435586bb0d7e124423b876b0eee4bac12d848910961b9c0428185031e07bc056837b0f9103b6aa48198810303b400c80710322065407783ab0d764bac040873304ca1e3a040c3b501da06441fd8195003201c41d586bb25d603e42ce89f9030a096c01081eb031e1cc40408497022602f2040c07d004e008403b808083d703b40c88195003201c41d586bb25d603e44fc825b00fa006c01081eb27b6021414387e083d727e412d802103de47020cac9f9003238ac1ea8e2e83231ac462d40ef93f203bc97584e30d2e0d42077c3b3003201c41da8b8b07f627e4076807d0802006c010865f0daa096c2c0884b091203bc24b8085030a063c05682870731063e1b989a4830b00643ac40ef84b601f403b813e81db27e40c2801901da38ac07783b500360084241848506a2096c042869d2366063c9754185803203b40ff8e2b01de01c48678a3f0d2611cc975813321a614e451240ed80fa0ed4076848b04b601dc0c280f90b3a2d920c2c0ef003203b462f848b030a4baa076c25b07aa03b20c7c01900e2100c1fa83b50e16182430181cb0b0d03b600d8021010a0fd4077801900e2100c1da8e2f08b64bac07691b30b0e1c2c14a40ed803238bc077845b25d6006c010808501f21fb40768a2f08e608aa07cc01901f201c20c2c69d06a103e6397884a81df006471689f907aa38c2076ce8b143103a662f801980fa0064074807b01f103a61f180f881cb0a1c40440a588265a0c035d2310791006607480ed01de0064035848d166901ae05280e500d603b441880e9076a1e4c3c786bb027e16842ce82eb0e5e4baa09fca2f1b9e28da077c3cd01f103b607684f101ca03bc09f81850322065449c4185814a039403580ed0f0204fc0778119031d04fe052840308020394076828d05621aac03580f90d764bac373878107c60fd427780ef00fa194c09f80bf02dd03be05280e500d603b43c0828d01d21d1c07c849308f6121c4968923125e2494490891f0d0a133416d86c5119e15bc37f40ed81d201f41b584ed07c601e407780e501d204f41b584ed01da0394052806b0f1a1af40748195116e288a076c36b00fa0f8c03c84ed01d203b4077c92b124a16d448b40ed86d6029427680e901da25f40c28a4481db0dac24084ed01d203b45038a0d0b6a25ba076c0e50e0a01f41b584ed07c6016c03c80a500d61dbc240847501da1d1c07789e9148e286c59286c506ca01f41da87c511b652ac307859d147202b438c89a681df0dac276847501d203bc4b885b5142903be1b583e30d0a0294072806b00b61d1c46340ed81d203b40778189014a0394035874713ba277c4f588e113d903be4ae89610b6a2532076c0a501ca01ac3a3891f1256246c49789210dd62452074c0e90b620dac1da85870d3e1a7403e801b004a383a074c0ef01da03e405280e500d603a403e801b004a1e4c2478dd51af6100c1fa8609053103be07c807d197a03e427680a501ca01ac07680ef0c7617cc5298cfc838b52540a6ce1b10b103be03e80a501ca01ac22481c481db03e4074801b004a124c07980a501ca03b414686ab00d61aec15892eb01f201f40f2847b07c6124c07480bf08020294072806b07ea)))) (q (q (ReplayFast.packedGroup 6 0x27843c789df086213348e286a9088e434471a8e33138a219497586cb0f4a03e42c8859d13c9027e0108081003201c420083f507f612343c1876913c227ac243847b09de27740b98523099a439203ec02109260202037c08100de0c1c18484ed00420204249891680df0e1c0108081003201c403e806f0ec21dd404f8489109602840728e46814301bc073801900e200843bb82e90eea1d84355808100fa2e2c23d80e918720a4c050953305a503a6010801900e21d843ba8489070e027c09f40e5827e063c03d80e481cf008400c80710eea264a04fc0210d1e0ba4355801900e224c4385810b0bfa027c212406f8042020400c807108020fec03780e7091a1da4243849308f6148c074802b0c76225c07781e5004b1004010808108f6121c249840305761aac34a92eb0dce006c01280f3003201c43a38b2f05e503be20083fb0a46100c15d80210d561a5497586e7063202041e68019003600948e180f30a4e0544597810681d3008400c80710102124c243807d09da006c01285dd09ca03a431f80ef2a6603ca083c2ff21ba4cbc7c440ef8042009c32a40e980421394040807d09da0ed4322859d0536387c4c840e780de0aec01086ab0d2a4bac36183870102006403883b50766123423d878f026603e48e280810042121c246847b01ce1aa41da859d08020fd4277801901d243a486b8e4521de11842318535144627342cb85912afd03a60408021090e123423d80e70d520ed42ce840107ea13bc2498019146e164c2c785951c52434c8688535139a248c502835f01fe1b32073c3b50b3a10041fa84ef003228745018a13142e1334868859321d101be04080210036009416340218102041c0738021003201c4089878b08ea03bc1fa840300de180c07486af14a61cbc9758679091e0f8c02d87471031044e077806f003201c41da863b0b39041e07780e70042006403887930d7a1e32077c021020e020403e89e501de288c1f18079026103be0838a3900422794185801900e21d1c0738a3b0cf6020423a8a170d722304901864f09022822073c02100de041c08580e713ca03bc15d82bd13760cfc4e840ef820e039c0778a2300de0064038871108020fec5c583010d624a3c51e8a1709fe38ea077c10701ce0064038877b146d039e037801900e20a0c409402180de006403880210efa0a0c073828f23b22cd2073c01900e200843be8107146d00860378081003201c403e840307ea0ff407387710c12180c01081b31a910086073806f003201c43b883790d5a0ff41da801b004200942ce8bc90e5e0bac975819525d20dc2073c08100fa2b940378107003201c43a383b501de044c31d87870b3a039c51c8a3b124e2824511867b06224814aa34113862621da077cd2901cf01bc0838081003201c43a383b507c6016c24084710f1218ec2ce8a391476249c3528a1680df020403e83b5003600941f1807901ce01bc0ea91b301ed01be0738113010201f400c806f07c601c41da859d0c7e01e400d802501de0d2c07840ef82260ac403786af003201c41da80ef0ef6039c040807d07c601e402d801b004a167431f86bd0e8e100434d83372a664f2c079847116ce0ad2077c10702260204276801900de0f8c03883b50b3a18fc0c881e701de061445840ef81de041c089808109da006403783e300e20ed42ce863f0322183c35e85a50e8e1c6c08d88df11861ae4185813c823700640388747023626ac4ce83652955046e00c80710e8e046c36294b481df041c089808109da006403783e300e20ed42ce863f0322169407741e7822601bc00d802500422f2417782e3003201c41da859d0c7e0e7a073c08109da039c4b3419181020f3400c807d20ca419c2098191085501be00c8113010201f408383cd13220a6c037906520ce104c60e842b1dc6064642c88450792000405f945d1ec501be0838a39032228ec33d8113010213b44bb830f0d4600641e680710e8e10041fa81e9070e1e1c3b88a23147a01bc4a184f5099e434486d8e33082610ac430885924b6211413b83c90d72079c1b7804b288d01be00c80710ee228f43c38a23147619ec03e8991053602042768977061e1d1c1da80270036025c2a9824f0d7222fc46d806f12be0ddcb21837123662e6a0f4c107032201f4089899105360204276897713ca09c44d181e90c4e19120f4c10713ca0064038878d0102123c493807d015a06244af41918226041c51c808109da25dc1598bce8227044c2d684ed0101044e04083e30226020403e807b003201c43a38b35075228fc2c489bc8227075414f4107820e00640c8802b022629fc1d481cb1325041e089858d0102041c27685f319f9041e089808100fa041c53f8293036701ec93b419588060fd434c869d0c05064608980810bba0ed48d980250d16006c707807c830b25f413889ea823725fc13889ec82271634040837d09da224a085c01900e237e46fe8b8a820f0064038840307ea0ed41d983fb14fe18249898697039e041ca70884b17161d9c8e284251bf1041e00c80710506020403e8bf11b962e2c15e82df02361092073c08100fa375414c40818102006403881070216044c3c1878101cd042e0838081076a042c89a8201003201c43b4875503662622083c081076a042c89a8201020e006403883d5030a1dc43b487630eaa06cc0c883352131) (q (ReplayFast.packedGroup 6 0x491e883b108a01ac1dc83c70b22171c9ab85e10d921a1480c4103849e040c0f18f26849f0df408183e308260ebca2c885b107612042b783b9247a093a240c41328b2216c41d85571aba13d476e437d8206011a1b8d2231c05093e2e395cb26ad040e01f81031986093a0d9c41f0365093e1f181e308263ba477b95151ad60e344308ed924b64f048d4824302a2346c1278c1f1e5218eca984103807e330c209945910b620ec2ab88630fc62164422886124b620a43e792b51aba14fc03983e30ad205440b3837d06e21204209945910b2211442d883b0f9e4ad46ae853f075e12a4a3496111dea120c26a86c70aca0ef4000800308ba02941e393ff026e34942c8810286e320ec2ab87cf256a0ebc67c8ed119ea3b3c75d8edf09520dc4b088ef5019658ec9de85cb0b9201721bec16702a210342e9837d04860bc425084d309aa110437494f90c160e941a5857d0afe32040cf854f0a260464182845309361aac33b437d9da23b3c75d838d09520dc4b0880cb088a0cac1be45698a7e00fc9e094cb24ae3b447678163071a2d745b18c1b169d12f625e82a28aab43a48288a8b2181079e0ae81e689b7136c4304553874a0d2c5554523884236a2282c63f228d13fe43c84bf02fa4faa15dc453057513e643187e310b23da47bc8f432b5e0cacb0d959702e207e612887fe80a7007c02981f903b113d611e80c1150d066643187e310c2496c2118198899b1334835410382060172278c04102ce034c6e681270d1a0c9c99894c5034200a21bec62306a508ae023906d1e120ae40248b2b07ae104c42c884507920f1c43187e310b638f4720853f075e058c1c69573033e05c408c84f11fd60df4115846889e320a495a8ef52c2205d444685550ba210c434286f089db011c87344e582ce3f42203c4071f15138e0188dc089b7496c68d44d98352588a267c3272c89133602395cd1f8d127e20983af1faa57fc85141e98bba011c83481e921d1122621884d50d0a15a2241d2b52782054477a84a90b861354374852689033b3475e8d1b1d7d11de0568ad288e70b7c551447185be3ad222bd3e10c2911562a185391f65101e2038fb4826b1f3c8b981348893174c9c544479bca573a212d219089d07f605f81fc880f030c02344058a720cb21a5c34b04060e44691440388161006259842105450ff60b684b30816108431082a319f60fee2f6845487eb1c5c22b43c185460db49da43bf8dee5624ac043b7956a348a1dac25123b50ece7f48421033300e405f8051263e4b2c128817104ea32cc0cc43ab875e51121d3c0b320d90e6602886f2870f476c18b8251079a58cc5a1842a86fb3faca3b90ec86f7099c0ea43798d4e1aa41e2437782ce0dce069868d058d0dc61c68e1486df095ca1b436b8ba2206a1afc11906bd0d9620682410182460a1afc44108d10ca6807832920690d460b184d886170c2c828434b871a358a19bc039017e01448b391da866b107ca709175054501f6595943500f90ca668d901e853f01cc091829e862f00e405f8c848623058c0ab8ebe861f11a432383172b410c2e68d902486130f6c9c3430780660f6c9dc4185830a367a14fd3a9053d074e31a80ad1805006600c81d2860b00645a643038032136a180c01926b50bfe00c8b4085e70064a5b411580320452082c019020907c600c81f085e300646fa42ed80322b42174c01927a10b7e00c8ab685b700649ef42d980324fe2169c01924cd0b3e00c86d885930064a5142c78032504a162c0191b6d0af600c8e06857700649f342b580320b3a159c0190c350ac600c913e8547006420340db8032036a014c01900510a7e03994190ffd0a66a4c829590b60a4693f917316d50a3e1958b06851b4df4319428990c222b46b34283815a4dea138c7e72989046e1ea811a84cb0e3c610425f825211a2127cc33012e2d8a124c5cd04ae43cc25483eb25e508ce00c80511c0e1572117c32b034608ca115c44116f907fe43088c483fb0064aba84232876014401c9393251646a455b818305ca0424557414180324e4c2068df50282548a0f7c6e5067907ae01b825e83d3095c2e294991bb2216c91e9173252a37b20f3c5cd09520cac3eb856a83cb1be4ac4808883ab1abcb2b41b98b1a1c9442f41b38e6a31ea0cad41918010646259846b083e4a3a0c7c23d04ce030421182a8830b10146344173871e09ea09fd435292904f62f382ed037104ce5b6838f253904c61849160823710ac089c85b247a2dd2085c85b1619025612b82090129041e0f991d881f31c54204902b09f210145bb40ef80620efa074c86f20e60f7477240e788124fca072d32306c1028600c81f703fa00a204fc74506520dfa040c019234e369c3a0407d87ae384a035c41300d62312038d64f15b501bea6c91d916c9009e0c18c00804b082c76f40218422083480b401b869a0c0a00cc01b004e00640388081004201f427687750ed2121c03781e50b6200940ec406f80de027c5198689141d027e03786850d06281a03ec06f0cf200843558081003201c462f92eb00fa28bc498870b090e29043428a0a80fb01bc01080810d12121c505406f80420064038806f00fa1de43ba89e680fb0084040801900e201f404f876d090e0b6204fc06f13d6027c01086ab01020064038840107ea0ed41d98487091a1aec23d84ef13ba) (ReplayFast.packedGroup 6 0x173c42d8329117a108c422883b0f9e34dc69983c9078a0004003804b08c20d540b885112ab61c9479b8c7b03f618d49fa80ad0d7e01c21aac45f1d4a02cc7a68205041e108c0288d311a6a34dc69980bd04d24f6c7a883bd0ae616d41b381170f8e1e9c9d48b2502ee1afc577428d86a618ec1ea949510b22114430879d24b6216c2e9802b04720c2c6988d3508260ebc05984231e9a0ca40ff85cf04f60e241c983550b1a0a321becaf300f62be21aac3c9078a16f42df804d0096118433e916086a70c2c11c83d50056104c7ae8593292652647528861115a02ccac98f4c86633ecc16f8fac861750f41854329894e0daa0dcc5d30846099c556863d037218d2185c239061600ac6b58eaa861702cc11c802b118a216c430883b24b6155c7b1820b2aba3dca12ac0b31d6d002e4628859108a218445683d50826164c2e2845d277a1854283800a8473429c20995bb0472426c2098eff206108e684d83d508264cbcaef81530471093e2a68df284733ef4aee8ed284571c948b741ffa9aa339a0f4c0d1275106662e984e6804b084401241318e7618d208ec4a30a620d54ab541038b8e4532065c38d2aba0554100915d06561594a6287dd06a50316137838d074a2f7a05ac5d30fb60bc2044c32b07c62a8203ec3e314ed00ae1ea802b2c1a00aca3d816d2342102c05a805b00fa078c04487fb05263074a1e85c728c216ac0654089818a022405a81e300562a4c83540c5811202d40f195bf10b61f3c7e393d51a4501f601591a1018202d40f1808900fa41b205ac02b0c4202d404480c5005646840608ee2818b01f4015947b02da468420580470ff60a6c2b783e3075232b205ac08900fa00ac8d080b51e12031483640898056583401581030262022442d923d023904c605a807d00560ae47f58405152643b2081c413020610ac42d923d0056047620983af0b8e4d5c25084591a3d040e015807d0c420ae40158ecb080a4a0205ac07d0056361c8d0407d805605b401f8b83278201f405a900f005601f405a811d287a040a08ec6210055040e0b6803f17063b8a05ac07d005605b401f93c12c1a2e0c081805b042208a405a8a6f01970f8c7de80cb203d02d63d8920124b62174aae953d085e02d40c34103805605b49e0807d08163814769816d278200fc5c182292c1a082c1f18ec11de2032e0aa8b1680fb078c03e40b58a5e1c54aa5407d805605b49e0960d00e651ec20584132a2a35ac42d87cf1c0a0ff475d8ed127aa3b6a033c4330f5100ae1ea80670166040c033802b007e0f8c78280c10f2e439c84e85c72926079456090e90c7e43aa015c0b307c613d45d183e3018200ac28b943d156900ae209811b00562b02033c07d020641a405a84ed118a218492d80671e0a4274405825123b607a2033c8c510ba480442c884510c2496c42d9173247a38cc71b8413075e08445268c1d2986019c00285970b2203fc2e39357237e4574a1b823904f610d4369868304aa04c205ac10300fa41a484e80b520624f048d4824302ce02fc7f383e31e0a0cac1088c17176e48448db40b582064274105955d24b607fa03ec10300fa104c1d780b50196231442d906d0b8e2e0477a84cc8197104c1d7840d278246a41218d2302a2059c05f8fc71dc614fca2c84a92926216c5c2906f256a18ec70b84d4816b104c1d788c510b62184431925b0fc6032c08e82d9017e02d46808dfd26ae12840cc40b580560ae41c68ab328aa02d495241998a7e45cc91e85c726ae46fc5c08ef509e2132c1d9411d8196104c1158d01118a216c8b98413075e3bc452680050b8e4d5ca628ef509420c9c6e68fd481974f048d48167017e14fc9e08151048646a4462885d24022164422885b0f9e4ad420983e303323bc46fd8fd504222934a6190a50952584403380030b2e164426a86850862032c08e833126e9066629f838d1866307c61687872a6101f6081832908260ea403e819916120e9c8078dd10ae202fc56d83870c89066620988c510c2496c127815102ce06648198d01203d066629f88c510c2496c105955d0572066424f424f817e4d5412882750402515203ec07d0616403a03ec3e304520ea429f807d1da6084460e8beb17ca1634325878103d901f6105807d049d0ca608184130a26059c29f945910c2216442e925b2402120c1948d231f8e02fc6f5906f084610ca194c86124b614fc206856906fa0ca22b4c86124b61034209820b2aba22bc1be90a2890708a41f185690906407c769838d04222f7c5f5934717c9144e2068e0508260f8ca2c885d2402144c2b4d00f14de3b8a289c41328b22174900886124b6120c2b48811203d120e537820b2aba3bc21dad25b2ab90c2ea1e8ee2849f0f8c78483a917cd040e0818aa3049e040c6cb8d6b081a509c2099015204a545405f88612b06496c7e195eb076a0c2a127c103049e2a8a240c4132a2a216c4308859298220ec92d884500020ee49d0827a849f040c6cb840d284e104ca2c885910b620ec2ab824f0b26120469180bf2b0652ec7dc448188263604a2c424fa84e104ca2c885910b620ec2ab8481049e348a240c41328b2216c41d855710c2496c2409029017e2fcca2a4481881a104ca2c853f06fb38140a88198849f509c80d8423017e05042198fb88207104c1d7824f02060adc462856f29b63454688885b10b2))) (q (ReplayFast.packedGroup 6 0x7e61cb881d033606e607e811e833b516442d923d2672171c77a83bf1f1a3cf46d28f8e800300ac0008eb3005602cc7b583d508263e9ca2c88630fc62184456925b0a7e359c7d887af022f55cc1c6807982e201360fc827680030f54adf802b10b600042ee804d1d6201ae5518f86809b104c1d5400190c61f8c42c8851108a2184445879d24b60ebc015805d10b620ec1e4853907aa01cc209804d1ac2356c6af8fa91d62174c05984231f0e3da410a8079000201ac1e3858d0b22165c22f846308c206742b983b9088219fc34285c1040258647d6863b022e22f431984a10a1209a4b0e82f1175e17ec5d641178846174c6b0863b117a18bc319872504d25874288811702ea4ea4b328f42800314e41ea80011a4206e4677421589560daa0dcc5670ae600ac6af8d5b10b22114430925b07aa104c80c83c50b5655747bc40798166083c7b4404d8056013475a8aa31f1501361e483d503720ebc42d94d5082600ac194885910a22114430888b24b620ec3e792b510c60f2429c83d5086a173c2e183d5005601e469f8d391a7a3d8c1d98129009a0854101417784060e5435b81770ebd08560bb95c902c6348a0bbc6fb1a4501361ea8423094614e403984130e8e18ec026806b078e16342cb846308c218bc426865b0e4a237c28882d102ee2082026c4a300ba06bc2098001009a012c6908443109a213c32d88df0f421fbc1688215023e0df452842d180a2108c30782fd05a21cac912851108be05c405e8117275101e62e785c30fc6083c03c820f0b9e14e41ea802b08260e4c03583c70d4e165c2318461070e0ecc0ce8d75072e09ec2d585af07fa0ee21c9c20f0b9e14e41ea802b082600041c38d2119de0e4c1cb827b0b5616d41fe83c4872700ac6bc8d7507250e1e7c7838705ba3dca1c3c051084605c495c40798c761f8c1ea80730826108c45e94e1070e01ac2c6862f0c6609a49ed80510846128c29c87250a2205c405b863b00f211243b5837d0b5e2c021c3c63b0846538445e805100ba00f4251853907aa01cc01584130002001c1e18cef08ba19ac288955b0d521c941c9862f070e34aa22ec051084605c405e80b704a209a49ed845d15fa2be41be848d0b6a2c0222ec18904ed0f0e31d842329c222f43a3853907aa00ac6a58d47078655cc7b943c38096013402884230946183c29c807302e205dc22480bd104209a447193db0e562c0c912862d07862bfa03cc051084618ec251853915a6328c03c8afd089214445d58725015a45ba224c171031210de21b80bc886b031c525863b0a9e36aa1e4c53907aa10bc01583c90863030c12a43c990c222b4015841307923eac6b38f68879300ac43187e310b22114430925b10b620ec29c83d508260ebc1948ceb29aa35bc6b98f6f0b9e3e34107839300d60f1c2cb846308c206741d9c573088a0ee21c9c539000201340258d21088a110c0cec65b0f96208408f817707120672107c20f072609ea1d3c4090c7611221a9c0471f150c2e2548e08851b005ca8b42798bae12f211cc02b03c63e3203ac5cd0c310176185802b0472017403a8ea480bb00ac185823900ba2a8c7a8405d80ba08e4015830b00eb078c7a8405d847200ac185835300ba01d47ac405d847200ac185805d05be3d5a03ac353047200ac1858ea500ba3d5c20483d50a7210bc43187e305e202cc25c8f4d1e6e58ec7a7405d805608e4185841300ba0ecc595405d87aa104c11c802b06163a94a2c88630fc6218492d853f06a601d47ac80b31e9a09e41468f5f1ea20e5c10783d50826516443187e310b22114430888b10b620ec29f802b04720c2c6988d3500ba16442d785ab0eba1d7c1de83b90d8a1bd4268800108860d9c40e83c70f8e2c9202ec3d50826516442c884510c2222c42d883b0a7e00ac11c830b1a6234d41e483c50002012c67783bb0b6a159c02e875d0d8a1d7a146c30b047200ac1ea841328b22164422853f06a601d47ac841f0ba618ec0cc87350c5e16341e2845f0a9611dc28c427981663d3413c83971ebe4df40cc427981663d3413c8251067605c40be819b02ae3cda03ac353005608e418583d50826525442c8845074e0a34752954f0422163403a428d861608e4015828d1ebe0f54a4a885901663d341cb83a710c61f8c42288611116216c41d8531082610c42d785ab0eba1d7c7a883bd0772000426883c70a16581a218c30b047200ac1468f5f07aa525442c80b31e9a0e5c1d388630fc62114430888b10b620ec298841307920f140008f51077a0eec2da83fd8eba1d7c28584d12c0d0e9e185823900560f54a4a8413074e3a941d9cd5d1ea10e9e185823900560a347af83d5292a218c3f1885910a2218492d84a30a620d4c2e98413016601442118f4d072e09e4128914102e2581c28881570e4a3cdc31c803b070f034c1aac0a117910a361ea949510b221141a9802b0472104c146805b2a9e16341aa821100eb2ab403a43558056104c1ea9495051a2164422954f0b1a016c1a9863b155a08a40638a7c851b0d4c31d85d3061608e40158ea5051a08e4015830b0a620f54a4a885910a23a9420984a3075e02cc7a681ff0b9e216c1948205041e108c41d8d311a6a0d542c685ab0c5e1c94286851108c611840bb8f510f4e0ee4222836686ab08e4015830b0a620f54a4a885910a2104c25183af03fe) (q (ReplayFast.packedGroup 6 0xf8c12d8c32801700ac0058001118a216c93f92b11de1046e0ac932e81e7177c42d405d85e63002005c00b0002017440780ed82c2057c0a9909d2bba3f52005c3d500162254000405d95220002005c00b07aa0004209804d0571002e015800b07aa0004209804d214601340358fd502a64cba026c15f265d00aeaef800080170f54005800107aa538c42d927f082600ac997815f213900aeac5800080170004a71885b24fe20ec02e9553297a11040a8803d025203cc0698fda800303b4015800102363e24015804d00163e3208dc5dd009a00ac209811e800303b401580011f1200ac0268f8d01863d8c29c841307aa0a242174001809a00ac07683cf0002030c2188dc71f610006026802b080e0f3c02680010056097442d811b030e06940ce96910942379a0cec4550c9206720d2c3cf009a000401583e3018e2b04324854d157614e40f18eb2833b0d2c1d28ab3191e320c64b807b091a2f8c2da8c98830f15945ca411b84ba216c3e7804d000200ac11c8fb11d6e57747bf93d51e9103b6000854701da00ac1ea800109660134462886110b222b442285dd0826108408d8f8d023f0adc21880468237164c2e28457277903b6015804d000201cc2a384b3080e108420483f5251e0a8c9da836d08a21942052d0c72a56505a026c0a501da02cc02680010056104c08d88c510b648f43e78e25023e35747c485c727aa17940f28f3d0dd23e3c0bbc45902d257b208fd3391d55046e1ea802b08263e2c7d78eb51aba56fa076c0a501660004015841301da2314712885b22e6367408d8eab1e7a37dc6e1411b856e536c6fb8ea281db0294059804d000200ac7c581e308e102960268047005602941ea805d06a63e247b195bf0a72216c4308863247a45cc92d87e31ee6202caae881104a2080475587ff007a05c4125930d1fb246fc1a485652af25312065c3a518490296026802b06a62314430925b10b620a48b9923d009a000402e802b008e3d8c0218d9d1e7a032c7b9404d80021024039805d009a18f49bc91f50afe15f43878b38809b0174000802b05be01ac02683d5082610ac42d87cf0056029469193d51e71029602e800108120bc425b84b5094214e420983d508562164422837910c61f8c428886124b6216c3e78073005602940ba95f127aa083c28884631a8a3504ab783a71ee6061c1a58d5d180e1ca413d811f040a4562052c00108120bc425083af08260f5421588590f82173c42d8215096a12dc02e8539108a0de4428886124b6131c039802b1a5634bcab783a71e7a3d2c6ae83971d46014419e83a5256612041288231228231c40b886892032143a035c40909720bc2026c409098e01cc7b58d6505e212dc25a84b92ade3d141d383310a860e5c3d7833d074a0cac0aa8b4709ba31ba025c5d30c7618ba000c001009600ac0f18f868097000401584131656524c6ae8f8d0002104c1ea8b2b10b22114aa7885b1aba14fc02d802b009601341d7841300563e2ca228f88809b163455684348097108c20983d516562164422954f0b1a0de4a618d5d10b6012c02682670a0a117c2c884ff0f9e4ad429f802b08260ebc19480a500d63d2a052c1572c2212a4a34848880d7104c0158f470b8e0efa026cb2b082635740158f630056016c063928b00960f5429f805d035e0844026864b0a9636aa026cac115a629f4246822d06360c545748ab3153a0e5c340404b88260f545958859108a553c2c68d5d0a7e016c0158aad018e0f8c7b18abb0422152c063928b07c635347c78a77053e0e5c18d8aaa800300ac000804b1d620f54209945910c222b4015804d1d6e164c06195931d4d01361ea841328b2216c91e802b075e013475a85c71dea3a8c6d28eb90dee46fa026c3d5084214fc015804d1d4e099c5568dd30c7a16348b783e31d56029439c8ca3008a09fc8a0404d84de031c525863b018e0f8c2a9404b8002012c059802b1ed2231443088ad0826359c7d5804d0a863eb46d28f4300d6066412895eb1ef10136015841301663da44628861115a359c7d5886124b63da427c8f7902fa0e34026404b8002012c1ea841328b221644228861115a216c21080b3005603b47b78593277a379c2e6861508be128425487250a5a05f479c40ed81660f54209945910b620ec0158d2302363d8c1d98f6d02c60ebc19492b50a7e03b486584d508821ba437d82030a96369431d816f0ab503b601584131a463d8c0b18d3907aa516442c884506f2218c3f188611116217429f83ef094a12a4076884f1e721e846d2834b02ee06e2025c41307aa516443187e310c222b492d853f00021084028802b1ace012c7bf9573071a05c421b404b87aa104ca2c88630fc6218492d853f016600ac08b83af082600ac00083d528b2216c430925b10c61f8c1078859108a0de44568d67033a0ca495a804b1036173c0d28d41034d06960a881570349069e29f90cb09aa1a140d384431ee5069e32d87a50f96233c0fc8700809700ac6a084a907de00ac1d7841307aa516443088ad1ace067442d83291076217427d8f73076603b40258151034b4c6479d40ed834e16442b383b0809712a425283ef0826516442c884506f2218c3f1885b22e614fc32d87a506ce1f2c41288cf10e207e43808df103720e24199804b04a620840d2823a8097012c1e380ff01d906e60cd81b9033d) (ReplayFast.packedGroup 6 0x1ef492d820b028a096c028842321b6174c13a828904a218d405e81990e4a05c486e8419094614d4288411780f2096c00083d100a2108c86d85dd00960f340a285d3007a0584ac587bd0f76496c3ef811721c6004c8e082010471045e2a0828280f3045c2ee804b00024e5c14f807920864eec86d4079800217740258145022e174c03c80010026059404887bd24b6014401d8276822f05142ee804b0ba6000408b90db006a023c9cb87bd0f723c6c92d91a3007a014427b82b5002609de1c6827704a208ea15ac5650002108c2e9911b072e550413b82010b6a094405c86330ac207740ef951f0569045e08b83e30bba012c0a2808b04de0ade0638ac0847722f421182b6847322f4211838d04e6094415b41178002177402581450ba608e4045823b2b161ef43dd925b0fbe004c1c6811704ee14d41288b4b21b908ee0a285d300a222f42ee804b000253943cd84410aca004c0b2812904750ade3198b4b017a4d2c1aa423b84de2ec41c682012a320b2c1cf823b16a6037e06f8018822f09bc08b42398bba012c0a2800104720b14871803529ca1e6c220812904de0adc1a58b9e858b108c2a0805102c2562c3de87bb24b61f7c14142b78aca08042da9519074a0d2c15ad1e119310a0e1cb9310828b05141e8828285130f4400090e3205e082c15a42838c761774025808b04de000486d90e3050615040b083972b1609443dd82890ffd0ad60198b04853f3c0c9dd8ed6828b18ec0a2823987c61774025808b04de031c2a94145856a18ec2ee804b000201e415b863b011609bc000842300a20bc414f82390bee004c1d2834b02be02443de925b04ee09ec12885b5017a05143fe856d16aa478459f4239884618ec13785d30c161ba41d2834b046101e611c808b04de412c821902f299e05842a083970f7a1eec92d87df00f2066a15bc5f907e60ad431d85dd009609bc00082b700a2004c1d2834b02be307c5968a8500f60b145da85610b56308a141c28321c50b4604787bd24b61e7413a85b50b5655b462542b58aca18ec2ee804b00020ad215bc051053d0ad60288423053f1e6c86d90e30a820a0c0b0958b072e09443dd80bd05131f7c97f42839a3a436a13fc4230c4e06e405c4239a776528410590e314f21ef2119c6270a3e0cea0f2c07b00ee22220c3c0d3005103863b294a4813706748d340678c7617ccb40404b8002108c02580e10166079406091171e3e0f6415c806702c6026a033c0c1057200040598f1f15e2560c823900100ce29ba04dc3e3150e026c52f40e180022032032c5350659012e02580b300ca08fc12080cb80023abc7aa820d14de1eac3f290951f09012e00080cb0466012c0f1822900261034178803f0ba6108c1f1825b030e29dc04b8b1708fa034c26180e10c7622f41769551014e089e05683550c6503861d280e126ce0c3a070cbdf17de0d3c58b404b881a0bc401f84231c4e476c19b92cb287602fc702825104d2560c0a28171079a01440008013084604a4a2a8201044e311417283230306147c28a851d093203841aa80290096068411c9067289a404a11cc2751006201c3f287df0472410c8b490da84730e3416e864d153d08ce06580011ece3d5400082059f0a555c41e40cb8ba6108c02180cb081a46a412182f1017e2a5c1f1825b040a538430394a70afe15f463d82cf0e3a19dc0d68765041f10e421d8494840b18eca98820481c706ac021836922e2077c0f880df01c60dc20a1c8bd08465384021836902860704165801903e2037c06a80d101c60dc433b93a90b3646e20a1c1df04a6158467940cb80023e14aab814301960f8c6198f671d5e084400985d3018e08e41c68aab14ee22f462240cb8002004c7ce8d551ece356402185d3084601440b1838d0196083c11c88bd057a097413f81df0ac206a4319862f17f6239c39a876b0ec23e7ca75853516a20a0c119427f859a0b2c00c82b501be034c70c8f4084bb298c1cf831f04a7077c2b08bfa84733d9c009838d1f3a058c7d283a50df615045a98c9b191e05bc30082e90a9d083e0008d551ab2174c21185ff18f6067411c81a70101032e0008f6700260e342e980cb047222f411d8221073e083a11dc1db05960e7c6124239800235646aa80510026010c2e984230afe15f463d819d11ce1cd43978f9f2ade14d419680d51e820d5401482b12c8a18cc0d480ad0ab9032e7b38013071a032a0a1c00100263e14aab8f670c763e941c781431d5e0844018827b0f5a15120a1cf67002618ec7d2838f1f3a1bec21183a502c6150411885f90bee0bc45ab8c9302de153c0a18878846330a460f8a8523da17d416791eb00f6076a10ac221037e0bfa107cc1f00f62a120f1c1e31dce082c76b42058696307a0fccc350b4e30c20c3c229176e078c0c38f03107a3b5a032c0b30002096c1b28f851d5e01240328cf71ea9019600083651f0a02cc757803100923e7412d83e304ce108c31e916f155a1584021801302c607e40ee81e10c0a080437486d523d601946e987ab1f3e4ad4ae441f98086158408391d9054e0764050858b01be167a0f2c0011f41078e108820d202506e6211862701020e1496741a785e20c1463541a58e72114cab7419d85de47649094187a1063b9c7b3800b881a389a000c00b07ae104ca7e8000823f108c6b882f08003002c94f80008057))))) (q (q (q (ReplayFast.packedGroup 6 0xbc52740ab80f202ac09f80071da904fe055813f000e40e209fc0ab027e001c7a9413f8156001c81680df87ba2a52055c079000e02ac7888b7321a102ae06f8079015604fc29f94a1248a4b0a09fc0071dca52843de925b041604fcaa08f18815702ac0cc8007269e0f848698dd321b24a7c922953c815702ac0ccc033000e06647898dd31e3251bc93f885b29da54f20ccc033000e09a478040df800e3e4c03c8ead01be3d9410483e104523e0c1f18c8717d614f431d8f9a81bf001c556858d11a23e0a055c4a30a621054133863d01560f84022949515aa450406f8858827f528493f885b2ad63c4c5308198815729d41f0813e80f3001c05980ab059e103403c81fd1c0a004c81b91db04a24e4c0b881511fe208bc87b42cf815602cc00390731f2240dc167806b1fe2068c0a98533219d0b3e0558007206e02cc8398f91006643dca3787bd0fd2433c105908e815702cc00380ab059e01e48ed825120223efcaf5902085b3105473242cf800e02ac164cf53205a0f6c54a903905be40ec162c4152b7502ae05980070156103403c81fd1c0a4e4c0a88171066e0f34162883d0166348c059900b1072454c83a964b1f910b16059840d03fa38140a88079058a476c12880b304160cdc13a83cd1002496c4309255215246347f9428996f202da055c0ab060e0b22055c2c9000e02ac23982891f2502ae0558f9485930b2400380b31f064194a5087bd24b6001c8cc820b2a8209440cc90d88593001c7c194a124fe216c6ca90d2858b02cc83242b5a7aa4f743e8429f87b600dc2ba83090416370442083b50f5d0a2629f8c86850700ec0c342778f5e09a61ed9603061108c62a185392219017e01b857507b6579402f422b87b64922029c21f007a014c66c42238ba6107c1ff82a2828b174c319916f0ac21cdc180914480974cc406b802880571804013c2cf23d5001e0038027048251ec0254027800e00ac025806b004d032e29d9406804f000400980271e823f0401980070c3a024c3dc9201016629bc76240278096174c20482c90002004c30e800704de113420480010c7a174c1338423155a02cc17894e122de450c06584e1004e180a065c01307c6096c1958b48800f032c003804b0273090ca3d411785e2558405a4007800e0b7c02540078096001c0008f9f019601ac7a084ad02ea35547b380130ab20cac09c91530fb2581c11c8fa48197012c03580070002032c7b3901303fa078c08b87ab20ce1f9484a40cb881200042e981450592032c76b90451f8240bc01885450f561f3c9ea801284270cac1148212819710240008145000e032c17884b700260cf4111802f041205b4114822b0a8a3f943d587e5211d08ae19581551625088e20482f1096e0cf40098ec5065608a40f1821384b608161f18bda828b001c0fe8001040a3d52003c0070426051402584090002174c17882c90972088c16c8239002643747f290e30a760cb2111c04b000e084c000840905e212e4045902f1fca00cc0a9809304161ef492d95410446438a003c1450096084c5c68001000e1024045805108460bc416c84b90456004c2ac94bd0f7a1ed43dd925b22a61f7c118823988120bc425b83a70c7615f42bf8b38846308c4802853b050508c632b96370c9908ae0a2804b08120bc425b84b9096a084c5c68001006a001c16c8473009e131c73c8e771ffe023c1e8956f02a653943de87b5074e4f0c92d87f9105e454c422834b2242004c2b985672a82223419585ab0dda0f9c80c83c4800f5a640008db3009e00d420484c705e211cc25c90451f821064a92815322a21ed486693c3000e454c4228e0d0ae6159c1e386570da24062111c24519d1084e00090670002012c2e98409059242040358fcb00265494103d22d27a9051600085d3028a3b9c83383d300961024164908100d63f2ca9281531b7d01f612d807c828b0514025808b00024e5c0638f031bd20f8c00085d308120b2478e8419006a342468683af00d611647628ab92a4a054c8a884ad0f6a4f0c00388450f8215cc2b383c70ba240620a2c4c70095037e42880de82830c1419a40df884605c4056822b0a2101e605f81408097012c06f8001028a3c6c024807920864e8c86d407980f2000406f802b20fd012e2ee804a828b000406f8079016641fa08bc00114de3b9a013c19d23b20bd4171802681bf177402580790c1e0004009816501be18f401584230166099c55683e304b645bc2c688e7022e02443dc91a324021ed44228001009e402c6d98ed70092160c2bd83cb0426081c62c8c7501fe467a015c63d047e02cc01540df8bba012c000801302ca01e42268ddd20ce0f4401a94bd219a4f0c3da87b9088215942ba88452402404c06f83e31dce01241b188a10af64c8484085ab02320b2c09183cb2752117c0cc91e10935037e000801300f2404c021816520ce52f43dd87df0f7a20bc9e18565219a111422080351bba11342e9805b00a204a40a28223046222f411d82bd04d2546406f83708463080c1a586fb05ba15046f1422382ca18ec2fc820305e21bec62841458252004c0b29067297a1eec8c287bd105e4f0c2b290cd0882108c01a92a70586051430286e906ba5724ac7834b210236947e541458c76080c1a583a50df608c208bd02f04463c0a03cc079022e1774025800107a240bca5087b510a2) (q (ReplayFast.packedGroup 6 0x31ea033c0810042006c01e842300a24a2c05c8cf1016e019c35693db042a01fa040c0210afa174c08f81b90bfe17cc21185a30101072e1c7830e8373047c8ea80210afe1594130800706a6153c16a81c903720e945e241b98be206e20e4c1c905e5047e2e981cb00cf047c03383cd04c2001c17983a517490a2e8398f6520ea2a54832411f8ba6047c0e5c5f3084631ea08fc0210afe2d848f080070aca019c1e6828b022e15f42e982ef023d019e08b80210036098400385d300ce072ca5384230a9e0b541a181c905820bb4083856286870d0c179d0ff220e3e6c54a90d8858341e400d41cb8be6072c1628ce10d6a01ba107cd99213107260e490fe822f174c1f985f118f5019e2bf803d2536483409680510109006e13085d304b6019c20483e3022e0b0430183450036187c31283e301024844107401b868a001c033826104b60f8c08b82c505e60d1413091e1074a00841f1801a868b019c130825b07c6045c06342c5a1fe3e6c86c82c52219045e2048021000e4f0412183a505e2045c26e86ab0d5a0d3c73642c18042019c12d80070afe15f42b2840905e24b846a88d071c7e38b2033c3e304b6019c1a641eda39e07b2159c0131eea1ebc1629098841f2af403e85ab157d006e12d81af0bba2b1454c8ac715561b143a6801a80cf00842e980670a4e0d12033c0070aca0f8c12d806705820d1c206854f041e0b541788b5f0685083e01083470a9e103412194a7000e1594160806704b60f8c1a786ad05661b7c107956e869f1e7c1a18d3b15110bbe17884c105dd0bce1798ac4868f0d1412d83e306990d1613080c6868732a4653874919490b0687f91071e324364160910c85df108c8ea86e5113a0bbc1358a5c851735447168e531cae0d0c72d411f98260d12033c25b07c6047c16a8066823f00842e9811f081a090c304411fa3c6174c14585ff023d0a2e010857f04b6159400385d31c1631ec8ea83470689098601080070ba618f411f91f51c161814206840929c215942bf819d18f647541a7854f05aa0d4c1b2805306ce18ca029c021047e0984145805286cf15f42d082e307450d965e290ff220e3e6c86c910d006a0f6cb024353868e004c7ba90a90f5e426401a8d992c090d3e010825b07c618f48fa84090a9e0b54651434d8a9e0b5455d4347a3c22d84609434580263dd485487af21320d0e01a960485ab0b542a1853b22290b5616a84c886832dec5c7875b16a50cfe8f086c103b50cde29c908880ef01dc9534335983e303c19f8c16863700f41cf92e91afd005e00b961e84ef484418d827686632cec59b874f1665009e2fb85f5004e076a187cc7318ce0d1c64d4309806a4dba183cb5916ae1d245aa4225844a2dfa17fc56d167a2d141a18b3e85fb310461f8757184108961128b9717250bce5618749158d0bb65e08d3b19a61d3464842dd85ba31b463f42dd85ba0d341a38c6e85bb31841a18c64859f0064302407180e229f2164c34b150909de3d1827704590a9e1c283810c6909de8a2852884d31eec3ef944e8427099c153420587c20f6c77840ab99a233343a88c8e80f354dcab8927a80430084003903700f23c3c1068013040a02ac206806b05e20d947f881ef04250816010800721ee00840098007206e01e4787820d015610341788365045209a47f881ef02ba0812134c0790042001c0558365045241cc20682f10846004c81b8f0f041a12fc87c8163071a14d420685d30332560c0b38b15163a0e9460d877f0ee631eca754205865609a204bca73012e2c4a062c24103310086003807900423b5405580c507c208bc808821104524084206806b05e23efc0f782048043031416f8079000e09dc03c8007015603141178229081a01ac17881ef0042105410683e11b1a0b2410290988593031403580071fc50086055840d05e2031403581ef00f208a416f80070f5e3fd401083e1040b0cac102422f848251ea099d5bf29fe4f52062c007018a40e403c80ab1daa0f84810840d0ba60bc41b290110452084409990410c7622f4117829f8dca140a0fec40d0ba6107c15183050c7a0904a7081fc818b02ac20682f1018a0ba40f7800706ca01e414f8f111de63b0c195815d1dca08a41058268853f001c14f82c911324342164c29f0412001c0558365059201e4114825b07c601f45db809702c62c5a14fc00701560d9406282c9081a0bc417481ef00f20a7c83a42c986ca426444c8d22853f3f240ae832b04520834134cb1314e6025c5d940c5800e02ac1b28079018a09a47898ee51de610147614269818a001c055836500f200bc114825b07c609a41048bb700fa025c58b829f16cd09a683a906504d241da062c00700f2031413bce6f1b1a3c02062c02f0156103417884c3000e0d9403c85d30452096c1f18277059208241c680c5176e29dc5ef863b117a025c5318b0b162e2f541a28bda85932dcc8324277a15209dc84c422f94fa2ef45ee809716460d141a0834917ae2f8cad18c048447174c31d88bd22f507f611181fc827f04fc5f041fd8c0e47f48cd4199807e059c92b40ab815606640039036833302ac03c80071f22001c787802f011e1ee48d1951b219d04fe5fa874d17ed02ae00382c900f2001c0558ead006652843dc91a306123c02055c00701562dcc7c140ab87c204fc055934f000e0b7c869413f882a) (ReplayFast.packedGroup 6 0x842e980850846538404d81fb22de18bc2d0826b01c5026ea52838507061ffa042c40d1aed020e010863d047e084a033c0071636006401085d30afa15fc2f785fb0282001c58d80190bf617bc0334081866a0aca025c04b2add019e2e9842305e2026c63d40299c5a394c72d8d51006a370200dc01b000e2c6c00c85ef0bfa084a00cc0210ba6006420f80290c761cd463d80670a96088a014c021010247d41d28028810300a4010808100ce0e92040c0210032045c35681a480cf18f411f860480530064014863b0f2900a600c808100a2582c16f80210052174c0338527000e0724041808505d2182c182889d038e05bcad782ff027d02161fb85f9010a1aac3568ba4810b086411080512c16107cb238195283211b4313852c8107001c04080190042174c033852700520b7c0e48051010a0ba4178823302de56bc8e0808303ae08948e785150675020e2498082810b001c04080190042174c0338527005218f416f81c900a2582c01e841f0bf204440ed91e1010a0f3401e805101f60d54145813f071e2ee4a9c8bb4810b02140f694f527b5020e8f084872a3100a601085d300ce020400c841f29c21814028960b057a001c00c80210ba6019c2938603081202040e483f70052020c67088e717f618b419d84af0a3605bcad786728107014401e841f23c211ec2468493051a1494113807e80530064028960b0042174c20f94e1007a02149ed81a903be03740144067803200840038083083e019a041c5f10be6069c35586ad174a39b2040c3e300320b7c010825b000e174c0408527010618f40e480c715560e5c14540838042174c040852704b6181411f82b68103008400c82df04b6001c2b280810be2069c6838e2d1ca6395c73680310a7a33ba040c0210afe15f400c825b0ba6050420685ff056e2ab4083821280f32af40ed91e10b6a2b0a033c5d329c2069463d40198042174c00c863b00ce08fc040803d0106180c1f9807906ea311412e4087822a127203cc0190c76174c041860307e653840408067004222f403c80872c8e01ec02a4087803218ec2e980830c0601e415f80210102019c02883f329c253ac01e823f01ae1e2c3c9872f08ea021c16782cb0159021e14686a1010d035e31d85d30c060fcca7094eb08f61aec35f848d04461cbc04380ad83d208ea03cc0210102006404180670c76174c45e80510c060fcca7082bd003218ec04194d901020144010803d010a019c03c81c103e101e60408051004200f4042848b003218ec2e980830c060fcca7088bd03be06a403c4087a2e2234a041c021010200f403380190c76174c2be857f038617fc211805104720bc401494e118f61b7c260843d09890206010825b00ce08fc12180190c7601b61f182b680cf006431d80210ba633a430294f92336382c206811729c20674397956f00ce020401e804b00da0e7c171831323b2005c0ec8633003e2c2c18d80ad26f6049a036c021003218ec30294f90ba6382ca70819d022e1cbcab780810096466c04182bf00da1e4c23a939e80db012c036847b002e10fa025c03d044206fc025964681070084040803d00ce006431d85d31c16538430294f9022e1cbcab7819d081a466c0418051010a035c3c9848508f204b404340d7804255bc192848b08fe021e21f812501b24ea40c192ce810700f404180872661020600c863b07c6096c03394f9081a0ada03bc0d506a901b618c80d526620b6a033c021003218ec2e98e0b29c21814a7c81170e5e55bc0ce840d233633a4473806704260e741338aad1b0630048ec80a705ea060c06c804306a9019e01081d1037e5a140e7830101ae04149bd94de8037041c55640198042019c09c8067004201dc035801b00a2108c00c828900ab014405b8cf1007a0b9417c8109060206ec9a4401984c201dc0338409004201b417884b5003601441d280f500aa14bc09484591dda126403d846f021e0064a8c406d88120bc425b857d0afe17cc59c4055800e098403b82c500ce008400d805101ea04ec297840905e212d425b8423007a174c35591e12ade020413f806d051a077c1aa917100aa18e490c826b00f104ee839853720ed03d600382c500d6102417881ef023e0acc1c7814709ba04ec13f80f5060e38640af8f3e81eb478424880f4828f323c16e827f23c20bb2036c03d00da06ec36081e50cc61a4c237810f028e13ba040c35b071e072c64d91d50e96327203bc0670812008400385d30c1615942be857f05e24b846a88e2d2c2e1e6a033c01b0042364c13083a504c201dc00d82d500ce001c01082c500a2047c2a7813f071e323c04085f904fe0bb2040d1e10102475416e413fa132004c7ba90a9041e2a5209dcc9b16a60d24639411fa0e63d94832912f045502061c786b3010208040b9880724b62214430875f0df643dc09d90d08103478401e81df0ac2020409f8c8d0b56322a040d1e109221234676407780ce008400d803d04c2001c2e98605022207340288077017233c405b8251239e189c040854f05aa07249ed807f0ac6591c176810d1c020cfa040cd511c5a375c7298e571cb6585c01a82d12c0901de13083a5000e019c00d81c905aa153c01080510c0a01dc3139141070a1d0432f833f05f901de0e482d50a9e0bb48f0833f03b61a4c03b40678042174c2be80670bfe17cc21182f1189e))) (q (ReplayFast.packedGroup 6 0x1d1c0618f8304820152040cc0d174d01ee7c6822f20dd01de03885370e8e001c2a7807d00ee01e61d2834b191d01de29b874700f614dc03c807704a901f629b874700fa41bc393834b009501f629b874700fa01ee3938cd100961d0c3a2953f0e7a481c1c8838b070a31f43618bc500f62eaa03ec0791f1901ee0ba81890666000457e882308fe122c4398cc71176331203bc537082a548442d92b500ee01e60608ad280ef3eac6448f7e80e3105429b822b00ce105429b8007016601c4061842d10b649fc84c8a8d1e0101c6785802d15ea057c851406f8002434a034d20705c2072c85a860280a709bc12b80532b3e327435a826f04ae01a462e406d87c6096c65f87452a7e481c5e5406b80023b92033c00120c9015658f8c4c80a73174a9f8c5680973344a9f8c8e80831bec037402b853e0a8a014c42304d604c2013c3dd09c500661758018804710241fa40218d52406200dc4172bfd006617a80ea800f008c0038b1b0032009c3b3801b0c7600842e98423117a31ec3178561005200f45cd839e8053008c0038b1b0032009c3b385d30c76108c63d844b0036019a013c0230c76012c81e802b004618ec2e9842329c200840148007163622f4b2380510032009c042804b007a1c54159804100f602dc02a817906020434a4195af02de06f4594404180a2010404e404b804200a4015803d000e2c6c00c80230c76174c3558761084622f4028862f2c8e010606883548057174c00d80230c760084013808504b601b2014c027005200ac01080230c76174c0038b1b00321c2c388803d17f615840a181dc8057008c2e980210c76009c042801b0052031c0384029804e001c58d8019004618ec01085d30d561d8421188bd03f618bc07185a0804f001c58d801900461c2c38a863b0dd200842e981b3004e4f040a8802b020e01048d4863b0ba6108c319802901520ac2015c0270ba6008c31d8007163600642fd8021008617f438587150846389c63d83e3035a00aa020ce531cb6047472b402981aa55ba013c5d3004618ec0d98007163600642fe80210e16009c0e78423117a5384453804b04b60f8c04040278ba6008c31d81b3000e2c6c00c85fb0bfa00842be870b0e221c540138423117a0bc402894e1114e1304ab782b302de10f416d8c0a804f174c011863b0042001c58d801900861c2c1f1842300561d8463d401b800e2c6c00c80230e1618ec01085d300360104042942707c6009c015844b0105009e010801b284e0f8c8d4800716360064011871503fa174c31d8085008206fc08382872c7a07543189685035a038403c401b804208fc0038b1b0032008c31d85d300361d9c013937f0c5e45bc2b082852665009e011801b000e2c6c00c876708960084385863b0ba6159402181b3004e01ac01583cd0052008c0038b1b00321d9c31d802100860e741cd870b2ade014c99880770c61006e010823f000e2c6c011863b0ba6006c9bf94e1117a099c109821d1802010c0a24079820a021a037c16526dd019e1f1806680d72c6c1f1802b98a601bc5b2956f01aa0282011c021000e2c6c00c802300560e92033c27729b100ae21185d30c7a08fc133837529c2462c1548635053a52940ed85d30afa15fc2f785fb0281009e08382850c61008e01080270082019c121806b05be001c58d8019081a107c13c91eb03c206a401181db26f24d9c713942c804f01ac16f806b083e019c0038b1b003200842e98079007a014404d960b004e00ac2fa82e9060a0bc425d807d2d2e02acb23407d913a17dc10c8221163601ec055807d0d36035c107816f181502ae7168e531cae585c54a8d5080fb065433b91cf1b4500ae028960b0136107c2e994e12c8e5a5c03d80ac804f107c0138bfb04a6158401581dc80f301f4035841f00ce001c58d80190042174c12d83e3013602ac2fb85f504f20a8c25d80790f46484405a80d70cee031c6d1859b239e2e84a5980b881af17dc330913503f230ba05ac2e705ee08b2055c25b056d026e8f092150d1e076c38e8601060901f6035841f0ba618f4a708021047e001c58d8267155a084c0f9855f043a0652035c02100d6019c2068243278202d4010806700d64f040a8840d26f2001c58d801900fa4854374854f013602ac12d83e32422529416a80f48157001c58d80190dd2008403591a927820544033809b081a4de406b854f048601f490a807b05aa30b4107838f191616cc648409ba1fe443408e910680d7001c58d801900fa485403380210ba603742049379084601ac1788303058a138406c85f70682026c2ac8231015503660038b1b0032174c21183030812174c303802126f2001c58d8019056603ec09d80d90d5a189430f8da324e503ee132811e81bb001c58d801900fa485406e81090bee0b142a780fa821303740038b1b003201f490a82c50a9e0b5404d91b081f70b5404d80aa81eb329464087510f3d037603e8021043e0f8c033863d000e2c6c00c9215015b027489a86610cda1c7203ec02100ce001c58d8019015a17dc2fa807d2782108c05a802681b30e3c613874f1855035e8399077023a41d203ec02100ce001c58d8019015a17dc0ed91e109d203ec2fa80830ba6108c13f8079007a45c401382c5056601ac05a830324e60cc46a881591b1d01e612d83e3018e01e403e40ad8106019c0038b1b0032) (q (ReplayFast.packedGroup 6 0x3124aec885b10b221747a985650086480411f939105024e9410b85cd1c363bd47ca8f3f0842048c1ab413f98923d4a09dc0011f2d04d62b28ad90c0904c6a54801a80cf463c9258a588037019c00d8106824f0c9c941411f80023c42081d23d0205006e00d811f16b6021a092d4572071047e04080010b76047c0408001089a006c868802d0a8e096c047927f10b654f492f90d90c7e064208fc11f005a000486b825b2c49047e7c680c31f0504761f4810e8037006c033410f82ae12a408741179d523a8c6de8eb48217000478b402b8a061b8c0154105897e0dda00dc1050036030c78040fb895217346b687f907d61f0a00dc10501f6042c06180c10362045c00d90d4822f3f547f58115882e340200dc53f082e171400d95630af2240c42d8175256a227c869854b21b1042e08580c3018a4352085c0c3021648f468c9098820b041407d411187ee3732087c30b065621f2082c10f1e16001c7848f01075e104c29f85c72292096c708810515c1043e087800128ae435c00390d4821f0004816810f018246a400090d515e20fe486b914904ce367c52c817d21b2216c7f192b5113d043e06091a90002435400080c121a60f8c12d85c711f607fa086d4a124fe216c3de852b0ae2526cac041098fe240b2083c0011e01041678384a902fa3b0207dc0011f0600047808e4328e103d6028817d10f20a0c26c833a81d71084028840d017e50e498f8e0504da1f8457681f501b503a625f825881cb082c2b885e881c7000483a40e180023e4a03fc03d2c8e01fa06ec7f922a60f9a06cc30d2b09035e1ed8bd281ab00046c6903881a3192c0038648816b0f440f540af97320242056c4a92cb102ae1d691a481530f541ed90648147106490f40a182be426204ed0df0137000486a408780024342041c25b07c632b2040c0011f0501ee25181610a6a461a03cc38d032d01d604c90b7102101365d883ed0b6e0132037c20b229d014e68c88a509fa346a025c52b237d00963a380250096014c03a9081072e01e41d2960d000e447c7ff87af04ae0cac037407985aa01ea03ac05300ea58342a18081004a1ebc03c84db2ac501e602980750e8e012c2a1807906960e9401287af081a001c7e6906b02aa0cac5a98c7309d60dfc775860319c2123494d8c83263603a2040c04b0e8e014c03a834b074a00943d7800715665834804815524f901d602587470a9e150c3a3807880df31ccabb8c5680a7012c012800700a6447c7cf9081072e01b612b8291258d014e0038025009601b4029836110b6218493f925b2a0e3dac12b92b280a70094037404b80a608bc012804b000e447c06190f88097014c01280070096150c3d7839100ea0204041815f2cf6159420b805f01663aca02fc03100bd020e012800700a6012c3d780750a860e44040836110c61f8c308819a81031ebc0418fb080eb0e442a18f8921de0d8443187e300e9012e01280070f5e012c036808102be05547a2408180fa00047ca407d806a0392036c0012215012e7c490ef02be012a02fc3dd2be90156a5e927f10b6574a029c7470a9e0b5401287af0722323c56982971879012e072802d01663c1a012c747004a017c02a804b074a5834029406982d612e420480a324b22f640bd80af058d014e3a3834b0026102429d800728f6014c393841d00d23f2c46b815502ea510c09a888680a742141969002809701b402a805f081200943a38007010e1c9c0258013074a0d2c029806900fa3d9a034c747193a1d0c3a286dd00d101f6009815f0e8e0d2c1d28409000e02043a187450dba481c03e40818e8e0e940b48b5880a710243a38007163e3272025c02500be015403680870e4e14ec3a38007074a0d2c0298f4102ea012c0408c9c80a7009402f805500da021c2ac874706961074393853b000e00d404987b510a2510c0298fca810f001c7d18007210a021c80183970a76541c3dd87df00ea004a043d63723e25492036c055004a1d1c00390e120ce1c9c1cb805280ab017c117802500be01b400983910a76001c02a8501010700d40af80930f761f7c03ac611289d0156003801300ea030c1c8853b0ab2015411f8083010e3d047aa93d5255e35b2043c03504d2024a041c1751fe10156003801300ea1d1c3938409000e015203ac3910a763e8c0af94bd0f761f7ca27817102ea431c801406d804a1d1c00390e10e4e004c059806c80bf14ec3a3854f00f22e8c03a802500260e443a3854f0a76001c02f853b000e44647d184a302c61bec1844075804a004c1c887470a9e14ec00390e100bf1c9c02540258e8e001c02f8397004a1c9c029402580be0e5c03a826f0e8e001c04183a5156602fc6ca886124b60e5ca3d8243004a09ea041c05f04de14dc3a3807b8a9e01e203ac05f082a01ec6ca8861115a020c39380748107365442d927f0002001ca838f9880f7017c003800100e23e0c03bc2951b2901c600090d680bf1d1c003807100ee102403d8083010a017c393808680bf001ca3d824300be406a043cd23074a0d2c64e87430e8a1b749038b1f00fb0b8430190b500f902160008f64810701dc11780710106030c7ba80070e4e02cc3a3806c8107001c0008f9880fb0e44187407b80ee01c43a3800700f61c9c0418f6300fa0e941a58c9d0e8a30345d3814b02ea3f1a041c00700e201dc03d87270812) (ReplayFast.packedGroup 6 0x3741e683d5205a38b42b88235062e435a06ec53f085e000442d81032059022654980270002011c7c140858816467203ad0b307d22f0a035c0270109017e21088550c2d01561058054804f02cc00dc027020e009c00d800100be177412d80752131019e68081630fe5017e013800121aa001c013800121ae096c013801b29320004430925b1a36426202ac1a30fe9009e0138aa900a9009e00380270216017c035960d00cd01ae00080271d86015400090c51de5017e02a8001004e3bcc78880071ce6017a033c001004e01aa02fc4db2b01009e06e8067004e017c0008007215e39a4204807301c6104444b84b3080609e42ea84250111038e00083dd000e10ac430925b2aba082409c903e81bf1944044405f804e019c206800104de001c02f9105215e14fc1c68c87207e4f0412181671ff21014195910b084209e419e8c191a063052033c067004e00041ee80071f325264430925b1eea001c0008d1b1f310376013805f87ba105ca4c805f10c2496c45682572836564a033c067253e49fc42d803107ba589400080072b7e442c2a4953d2225019e01380670002001c1ee80cf952a4412033c3dd0531015602a80cf2c1a019a067c001004e006c0718001004e006c085806b81e63ab2033c06700aa2d6c013801b01fe01aa03ecde9262d01ae013801b00fa01ac75f8ea904361eba035c0cf1d6e3b34797806b01bd033e1d684170b9a03740808ea302aa033a080c539082e00d40358af481bb105c7648eb30b0a046a03ec00100aa019c013844d0b32040202ac027023e015406e8067004e006c1d6800100fa001c28b91491e2a05f42e38e6f28ce3c4a03ec05501ba019c01380010a2e031478b81151e290156013801b00fa3ac401a930b297a1ee48d18055000e53ec79340559d623ca4985805480fb009c00d807d01ff0004071cead000e0f6c07f407d804e006c03e8ea91dfa00d420b8205291901f606e8067004e006c03e80e304aa4e3ca948eb281c7009c00d94cf24fe216c1ed80e280fb058c000817d01d2239c756810b006a219c20b807d291a152cb30410182160b5c78a40dd804e047c06e802700ce00040608517036214fc78a810f1d85037e10394bc81bb009c08f801b004e037400380df07b6040475193171d95040629f81011d52045c08e8eb4820300d4a5e9317291a1ef43da82b90ff2454cb3f40dd81be000478883db01ba3a8c7668035082e523206ec53f02023adc77e8035297a0caca4687bd01ba1ed2080c3ad082e4a1c21440ff80024c5c78a40e38a7e52548f7842881bf0c4477b81551d8d01ae0ac8bc680cf01ac013c0270036011c0338027000e038c10186490049019e07f8027000e038c03380df003600c41ee816d2982110412740ff804e001c07180670002006c7b290770a7218da071c0df01c6100c2eb85d5004e12cc2048007000211346eb8547011248649a240f982da0feca3d40e3800e0004013907b004e037c00d83dd000236747b28fc90a92054c03e820281bf009c00d8047004e038c00d802701be0cdc00380672a42216400080f881bf037c013801b000e000408080ff082e41ea080d5cd00023f2207fcd2302c610342108279000e113437780ff1bde406c29f8453048655bc0a040ff9a4614fc6f5952081bf009c00d80df004e021206fc0df01c503e683d8e1b20ed019e20b84152121009e0338b5b004d02262598403084203fa013c067003600c41ee844d0112001c20485990002225c01382312a42216c430927f107622b444583bb077a110407c94bd2a4a057c9f98fd681f3000411880071f2a3e647cd87271eea0e443ae85a729dd009e00388970002190407c8f951aa2009c2b28d5281f30f7407c852f0c6d03fe2a3802306da4a3c9da408980360f7404480012952442416c8f968113019c00d800129523e5c0008421006236747fb952502a61ef43da87b924fe1fe48a9920110b60ae4b1c8849065609440b883e7017a5484022818b2a11019e098801b00620f741d6800100ce040400391492b9e39747308171220601140449109082a14c4251949510b6216442e883b0652206c42892010776173c2879509088a110c42780ff10ea119a044d1490002001c06083dd02fa3fdc15c92430111040603381310182006c1ee8101022606c4000910f000207148844113820200040609103220246a401385752071040600080c107ba044cae681b10572443c71181011fed044e0608001220644148d48c492071019e098801b089a044c0338133229200041ee83ad220204942e3817b1fe60484adf4133a29200040c080670249043e2e3810e824b573c02b801f002a030413391491cae049411e818f2d0a18fc0ec8e9d0549044e00d8131028e0f74089832f08ca059c000910b1ff204cc8574113803604c40a3814507ba044c000910b207e15dc0134113a652526408983b6828f006c033813100360f74060844d028e08f40008e57220a00c41ee84172932017c42e856524024e949c88d8a828f00042aa9329207105160188e8329b5050e9218a8282830eb4a90885b256a12a40da8ef48263006c098814101be52a400380012205050600d81310002001c7cb806701c104ee7088f948263006c09883dd152a000488280f381e6574a098c0010262006c22680e102763e64000803107ba0eb420b8d5128b2)))) (q (q (ReplayFast.packedGroup 6 0x17e0f98d97017e46a404e81210b8a004c10c81331a3249ac44d81310272214c02f42198166365c0bd8013071a02fc8d4809d0242171401c82232866102c0a88205037a095c1f2821883e7365c0f98621026507ce0598d9702f6004c1c680bf235202742e3939302e2058c0f99429044f49ac0984225816604540be80e28447102c702413d8b8e068c09e41118222560a02ac0550235070608580c301e5035e16b80e0810f035c0438193027615bc023822300de096c98b81a5065e004c0a881670dfa03fc25481c08447064c009813b04b62a2a06bc223027e001c043820f000e04742e682252b9a03fc188801309520cac3eb80d6844b01fc0d280c72b161ef494b87f915620c9c52d80ff0952035e2b580d681e3007400a80f08447021c003811d083a128c09d83ad0b9a0fc43e98223034a103400993d501fe560c0cc80c1048601fc8d2806e844704ec01a83ad000e0474b2f80128443159412d84f68157107425180aa843f001c10741c9a516099c2828b6f1b3d012e37b804b113d015602a816b0166021a02ac08700aa01ac0998d97029a0a4445481c90151086e41c81ec80470db401141c78412071a10cd2e5046d085e68d80128047008c9da41b38366030c0c54215834e0b5c0d442138352030c067420f8166047406180d6841b047c06180dc801f454400794088417004c04e80530241081609895f3022507fe01f803c812b025403b4005842207fc00287f483ff095c10882750fea2014004923e8007095c87980032c7100be01780fe83fb001c04e41fb82be2b8a0fcc3a5059107be081806b0aee07ba072c38d0dfa03920f9c11300261bf40de862b1b7907a61a581e883e359fc6de41c181fe07042e387d7114a179a0f7c32b19c9075e2b781d683db463c0d341eb871a1bf41ac41e980261c7c1d281e31145075e2e381d683cb3bac0f782a2805f042408186fd005d078e37c86fd028d07762b7857100ed076e0b881ca8097012c44041d98b8e49c20ebc6f914d106de2b881b6821f043c08941d582ae05840ce41d382be1be493241d1acd651ba0e7c7d327a900be2b8802f041a1faa0e6c42303a503aea1380ea8397056442441c98836359a00cc2e3003106562108194838f0e3413941c5883622ba0e1c37f01d1000600081e2838300043e641bf800211f20dec0011a2506ee0008558837300043df41b5800219320d9c001224506c60008d0e835b000474040138002004a0d4c0011f45069e0008fa0834b0004757419d80023d020cdc0011f49065e0008e868327000478f41918002411a0c5c00121f50626000911c83070004892417b8002419a0b9c001210905ae000907e82cb00046ee414d80023e720a5c001222d051e000911a828b00047cf41418002448209fc0011e3904ee0008f028273000486741338002436a098c00121b904b600090e2824b000471841218002438208fc001223d04760008f208237000488c41178002449a08ac0012101044e0008fe4821b0004800410b8002400a084c0011f81041e0008ffe820700047fe41018002401207fc0011d8903ce0008ff081c700047e540e1800243f206ec00121f1035e0008f0e81ab000481b40cf80023e42054c00121ed02860009072813700047294089800243fa043c0011e3502060008f2280ff00047734077800240ba03ac001208901ce000901280e30004825406f80023b5a035c0012085019e0008f54809b0004824403d80023e12013c0011ecd006e6ac8001804e00f4003801b009a0f6c00080cf004e00f4003801b009a000473483db00ce21a4add4067807a102403980070842008c25985490781006e013804d00ce006c05983db007a001c7b7840d1b2e3814075901b2122348c15a84e480cf00041ed803d000e006c7cc8d97107a40fa026c027007a001c0384027809a105c01380d7009a009c20b80671dfe021a033c00100ce01dc8694067807a01cc2cc4027804e0f6ca36804d80de006c033826f00d6013420b803d000e365c07580011892574c06a814d207501be037804d07b6006c033826f00d60eb420b803d000e038429f842710b600042e68ef5027603d479f406780d6013401e80070036019ca138d9701d602a419b8dff10b6216441d900b202a386c80b406780d601341d68417007a001c00d80b31ed20f6c29f842710b6216441d900b1e9a173470d8ef500cd01ae026801b00d601d46cb8d2d0002312481090c51f7d01d6026806b0002574c430925b1a363dd2037c04d000204fa035c06b0c42006a026c0270002020402680552059019e79c80f51ed5013601e8d93003500f600d8aa3013600f491a806f007a009c0008e2d00360144039804d21ae019c93f885b1b2a434cb0581232c8e47041e69634809b00f40138001082e4264050804c80df00f4013801b00a20004816810921ae528403a810d2332082c03790b30f7a1ed429c8543010e094400683ef24b6454c86990d9106e148c13d81711fc6064c09b406780024ac484c403d80362a8c01e802701020004869807f010e019c84c407f8036365443187e30a72000484c963b1a5a3f8a013c001004e4192033c53f00cd00f601380470036037401e802700e6022400090d11f0638b429f8051084250ec05f931f2d2e0e6403f812d091e2b4c9d4864481bb009c023801b00e6022404080870a7e) (q (ReplayFast.packedGroup 6 0x2cc09d800d08822a3403d87bd0f6a1eec09887f922a646141a8812d016207f46d281f1022502c6048805d02f50256048817b016604ec00980b1007a2a343de87f90346037ca62827d0129037e1939417037902c60488b5b02f502460068091015f11640994091802602440b181bd034602bc04e81eb25be5312057c1130026001c05840918122059c00980af000e10340908e0502760366ac28257232220040e340af8026039404e4091802606bc0068441007a00cc0af80930f7a1eec417918508b204cc9b98131015e044c43c832703d60242057c13302be00cc04987bb230a003422081af0952135c37e809183fa0362008c40b290d003600880af01220034009407984ae05ea006c17b026201e40898175004604ec00681ff007a0e3443d813302da4b0405ac15502ea12b440188070f9e1f7c09b94050fa9024600880af00f205ec0fe8121040a004a03cc023027605ec006803d02ce0244006803d08d204649e6813302f604c403c8012815f00340ff8011026200f405787972342004c04e81330b8e580409c4011801a00f405a95cd002205ec05780b9037a050a068c17d0173452402e40b58842003401e95cd022600440bd8241015e08f404e8013037a468403b81b9026610cc0d184a90dfa043c41394c5111a1fdc0c692fc8023003401e95cd002102be060800d00790046008800d007a004c08980b10026044c00381fd02da04cc04cc0991b790046089801104de1084006803d00260e3405a800703fa06f405c80af0193171c5ba84a9110502e600981e9074a102c0f28e18816b004c058d0c5024102be099840b24b902560fe8120812307f404e812127820252008c15500250036006817b004604ec9cb8138801f054c2e68093001e1ed2006c03b004604ec016812104ce108c0fe929f0f7646142e380110026057c0068131261204cc048863f03a604b2008c113024207f42e3802302764a7c3da91530f7a1fe400981bd02b253141f380111b2200340984091a7e6505c1fc8d9a801b024404e800d02f6022c16b8121004604ec016808d0f7a20bc13380a7025a02bc08984af064e2b8c00940af804604ec006817b01220274053812d005a02343de882f00260cac0fd40a7805a022c04687b522a61ef43fc82d7024207246d281130026108c05e81f1014e20dc0994091801a05ec003805d824200ee0618138801b008c09d92330f7a496c006803b04ea07f412b81208077008c108813a801b008c09d800d008601dc10480399762004a006c08b004604ec91987b90f7a1fe43f487b504de031c01685c7007204e41d78049001a0dbc3cc812101924a2c3ff803b02564adc07b80770586498201dc12518be50649fa81311c1a044a006c023027648cc045826f018e00e43da91530f7a496c0928c5f001a068c03b803b08464a2c3ff80b9003a4adca0c93f502624ffc08940398b8e008c09d92330f7a1fe492d8251286e58cc11b81a100ee00e401dc217024100e60928c5f084609ac01c801d00ae02c495b805c8073061c0de40238072008c0038aa3007a03b401c8023000e2a8c01e809d01221ed48a987bd0ff2108c02885c70076044c00980bd065651aa01dc0390046001c551803d016605ec04e80910f7a20bc01d812901a6577407b813300260b0c37e924e80bf02d406740238166017c0118173015e02cc0bd8aa30072009c1d685cd022a00d4009815f01261ed420e87c10942113c0688202804702bc059805f02f62a8c2048165089a1084259865100460a8a05ed6392602072a02fc013015e037c0908aa3017a541c3da91530f7a1fe401a805f01ce042a068c0d10049037e05e806d071a004a06cc0772712048205ec0af007200f40d48aa3017a113c32884b9028a0674af98012817b00e4057803d154602cc573819b01a2166401240af8072016c02a80af034602f406f803d01b206a206fc0af0072016c02a80bd034605849c48533024102f602880b302f6009c0b98161006a173404987bd0f6a1fe470d8e1d022a094421080bd014205c496a8224815f016c02a80b3007202bc0bd802702e6037c07185cd0166056c05040df816602bc0b985cd0072009c0bd8035075a016c02a816100a204bc009965f0126045411287bd0a4603a43fc8126815f00e4009800380b601540288003032e2954090804d03520e340b1958b006a1ef43da87bb0ff2454c3ef805f021602bc08f853500f6067c9868445023203f40b8828301a6188c0d58e01099e3612057c0b301e9017e0e5963927aa05c4128833b023d000e02f825700b6015405780032b160a44079838d01be200c139820120f1037e1e693ce815f033c0f3819c80bf016c02a80b300a2017c057817d0a4603a4b1181f5050502be12b814521760e34057405f84ae0e340b1805f015e00f202fc41d0946095c2e68051075a4d340d08282807302cc02d805f043207145518013044601cc026803900aa03ac44b824904be042201cc05f0432088c02681c5154602cc0398013007202fca1980df021257cc03a42238c4202cc10c822302e60714551801300b60154075889701f6097c0714223838a086411181a3285e0382111d3f10389037e028803905a6037a0e2c21900be048403b8139016607140bd421980be02cc00391db1546094404e80772c66464444d8013048e389c2058b750265) (ReplayFast.packedGroup 6 0x256008823d001201dc005401182ce0042048c1e30752077456f4011801a002401980c100221c7c009800b26c6223c1d480770a9e0b540f181dd1995019e03381a68113022c037800c80ff00cc03f8116810301540be801301d20e4437d930480ff030c044407588461cbc2ed863480d3035c0d94033806601a438680a480df06cc16b92e701c101a60bb80338066190431f80690016003410a806f28160186030814a80df190431f807f036500ce037808100d200cc0d38053800e084a019c00d0102002c01980750296014c0c84075875a002c003809128e21ed43dc91a32a3601d4675804c8123002c9a7806a80670204019814b000e01ea019c0b300160034018808100c2001c11f820d04b600cc2518161026a4f0a030c00d00160624030818a810301a403f8080810f502c0064081801a002ca0583ad0bba002c0a6814503da128c41c80a3019d01fe2ee80b31b4a003403e821480cf033c416806680f7046c06180a880df10840be854b130101a6034863f00dd01de377819080df030400480b302ce4d8c1d481b307c6096c0ee8abc80d30304137844d00f201ec034806f2356016c03b82fb0256059cac180d308d21afc1fb93cb249a027c6e6405b8182467411e83f30556016a03dc079018209bc2268ad52516099c8a48d8327ea0ab4190831502ce03c203cc09b01860dec0cb40778166098c1cd8c6280df0304037801880d30304034806f87e6560a036c6fb0dee0ae2034c05702f202da032c1d1103d01861ef802d28de05846df405f8946010202ec17f2b69016eb4282ae806b00d404996390f7a1ed412887f922a6076c05d405582a24c640ea405382c200aa028c3e714cd00fe46a80d4806f0fe401b403b830244aa01bc735039900ce29a820c800b026c061819680070cac06440018002113400480070026000c8d0816d01824f040b2817301c601cc07c8d6d08061fdc0e781148007004c00180010012001c5d1816b02e6038c2548a6501410006009800d0012001c0018001000a042a000c0130006016c1c6826f02aa0cac019800d001208a40008037012e479c1f18de917bd00de5d991e7176900ce0098009000e10349e0824302da4314195800300b60e34137811b00ca084408f842103ca00ca004c009081a10840824009818a58340038013081a560c0b380bf2782021c004811b00d603640b54009881a059cac1960d017e021c9e080c5001a002437780728013001c006816727821034ac1960d017e021c00486ef0099002600683ad02ce4f0420680132b06457c1b984a1071a058cb0680bf010e034c01f803b00ea095c2e68535083a386c9a680370f521f6441c800904e6067c03092fa8077103400995832c1a02fc06c8086806f200c40392b50fbe134c1af819e806730545d99211254900161ef80048047052c0f181ee8017004c001c0030066021c005806f004601fc0288193007600dc37c808080a3102c578403b800600cc0c9800d034a00d40ec4037800600cc0c9802300fe0034005806f0362295c107863f031e01f40d240338006008c10f807e8047000c006826f008e001c08e8257071a002c03780870046090c03495eb01fd008e1378047000e047403681a48007000c22c80228007002c01980b300e6000c03580bf00a2059c084800d1546001c06a81e7009900ce01184410166002c0068d970076000c01390cd07a20282001c00d1546001c001400b806e087c00584590046014c0d2815f0066064c04987bd0ff21fa42958571027900de00584590046014c0d2803302be06bc03f8093071a1ef492d8459004600dc03f405380161164011816d23425834549803f018203fc09f807f071a02d422c802300fe06bc01bc00104f5002e043800b00aa001c55180908017021c05981af001600dc0458244806f008c0068aa3000e00dc0b1844100a606a407584b110fe047a029c00d1546001c0598053004e02fc02880eb112e059c07d80e280a70034551800700a6017407581a3285e0372029c0ab0019002e0068aa30016014c02ec0b3004e2a8c003805f0351014e011800d02c611042ba8c4680a3548c006840d154500ee0af8163029900aea8e94bc801b0034090803b012201dc006802b007a0254009813300a2048410590c50332044a028c013024208f4121817b00a60272015c02b00a205ea015c05d0056465c09d405d801a048403c8051801a017201dc03b02f500ae00680910026057c059817b0116048400180df27ca2ac2006c099012201dc00681f30079003604c80510846001c006844101160254099840f2b1601ec3dd8131230a582c05384a9022600ac43c40a783fa11040b084d70dfa004a04cc1fd0b8e024403b812518be004c05380af02f6025409980992b9a089a04cc01303fa001c04c8112815f004c003823d15e2063c205863f04b60f8c0f1871f186d029e0fe801302760034220803d02be2a343de87bb105e461405880a7025a0d4457180df0265029e00981fd0276057c0538131088201ec05740b18026108c0038091024a05ec063824b071a4a2c0fc8a850e8e0e8438392d9073e2a0418f8681151d025622c800c8123004c04a813302c602440bd80b1007a07fc0608797017202740d1817101ca53143fb87d3230a4c74984811301a204c2072c327022206f2058c013012a04cc0b1809102f6))) (q (ReplayFast.packedGroup 6 0x24002800f0216001c008810d020e171c04780f30f7a14ac001800b06c6178a007c00504de11340078007032e006400a811e801f003c00880170312006600980030016081c546400f8112000a002c60f000a000c005826f089a00b40228015001e083200ac00d00220114001808b00de002c0a9801508420064015804a803300743dc91a30f6a454c3de87f9047e006430286e90026002c001802d2b1e4c1c05e4019800602cc11040158022000c045800d0032005497380688033003400c801f0016000c015801a803f1084001808b0012054402a815327a6040a00dc01100950066001800d0036007c00c84f6803f000c0058843252e4a7a00ed5250005006e1ef800a803310842b28003011600240dd80130022002c016808d0f7a1ed43fc9153008a000c00d82a1006900560d980118842002c001802d001209bc003844d002200542a384b300ba4a3c00b810d02a6003404683df278600ac3de87b50aca06443fc91530032004c00dc00b000600b405e8035053613a200ac0030016021c00a401988420a8401d9684802b000c00380110c7e002c0168009021a060c0a5854109520104009401184ce00543188561002217642ed801900f209bc226800700060024005800d28160f7c0868153269e4f0c0c8856508a6010c33b82cd03be0a4c0f04015802218a439d807904de11340038003001202cc005800d002e0f8c12d810d02a600ac9e1819102461594b42872280234cdc008801b23b2005200dc561266d0056133807904de11340148011032a001c0058003005a022c004801b043a007400981bb002a024c8a0800d0f7a1ed40b887f922a6007c0e5810c803f137c001401d8596077a00dc0070006002c00b818b032201249d1809c802310840088739266e099c5a5802900f209bc226800701660b8c02c81f70b36300400e851b0a42114c33b801b239a1a4c1f180030116125c06d84f3081d006e03c826f089a4cdc2cd842100221ce413382e30052300422986770a42146c0a4845b09290066133807904de11342108019007606540e480bb0166006c00e85d90046168415695c50c620c7c18e801e804710841908323226a5714318801f8a420f8c24e401d88420a8c28f801080372b5400f80150842099c00c80070006022c05983f9266e476400d824d17d9006e10e8b9b0559005e00180b300fa0032008c2670c69000e00480b30022005c00d801d0182008c5ad8003002606fc012863f2292078c0b88033005e0cac01b4003801204240358003002500de1c88036804703048d081910346002408680c10296055c254801303660cac211863f28ca060c413806d2d0d000e0ae8002803b006c005801100cd006e00880170036069c2e3800b25ea00f200dc0c1001a0214004801300360074086832b0366004c00480b3001618fc8a4871f03060f7c1f192430df631e200ec00d2172002a00dc0c1010a003400590b90295005e008801b00a2005c03c826f089a002c00e818f001a225c0d9804500b631da00ec051002e01e4060826f089a002401181b3021a064421191492b9e4a2c0d1801d00ae0bec15385c300260cacabd93d48047014400b8023112e003402580450012002c02d883923020f4c029801280b70eb4b144023802e01e4060826f089a002405982672292008cae7405381e6355c06a4051802e01e4060826f089a0024059820d04ce4524ae7818f00474a2c00e805705f62ff463140178026008c0608421003201e4137844d00765a5c17d800900160144042823d2d0a016c16581bf001a4e9400b839d256e159422080ef0366011403d883f03c602b2028c02303660094025c04d01860352012c0450016068c1958024808b00240e0403786b2209c8a99191298a598c0d181088067060c0da8071020205540d194c50fee46843e9931d028d009613881b68047030403c826f089a063c00981c9001202cc005800d07520f8c12d91a100461c7c03b86fd03ba32c200dc0cf00360514004819d001600440d385c7007a383410d401b84de113400d8213006600dc0cd8011001206740058045060a10042ec92191fc21ba40098391111a00f4012882a808b00440d3826f089a006c1098033006e066c0678009033a0fe499b803d0b1a002400581bb00260e4437c832b111a209c8a99191108a014201bc547039200dc23540338426099c0088009033a05340ab8033033607240c280750e6a152c0b892a9002605bc14b828e806700440d3814d0012012c0ce4025a34607b200ec2e528010046000805280130024008805300160024008803d00620f7c019819b0026075c0d34011802600cc005802d0022001c006815f011a1eec3ef801d02e205f4a0581830196062200ec0130022001c004800d02be02cc005802d011a1ee4900826704de11348a0801d008a096c98b93c300c606b42ba8119218e0644700840f05760182008c07f00be05a4008800d02fa002400980b307c6096c037839102be2b34012405f802205f402f8011001a0eb40be800b005a004c0198147022e597c0a0401180fe431c004800b00be01eca3880110f79017e01980090102002c016801300f6017c10640818a5e0b54433817d0385004641780808013004411e80c10012004c019800d012a020c38f80908107004411e800d012a077400483a9006602cc22386430105) (q (ReplayFast.packedGroup 3 0x84401c40038012000c00280018002005a001c00d000600040018007001600c400493d9035100260058011001200340019399000e00fc026400980220024a5080110012053c005401180320034a838015001a000c027800b07a600442638043005a022c3de87b50f7220bc4229201234622842bd935309ee080408c84410aca1a2457591312a32004c2cc81bb05860e3444b835d1b0a530caa786cb0aa2008200ac015019a002a008c0190022002c016833911aa046a008c00b005a004403280148033001c00bc00d0007000c0234015800605ca008c00302d5003e00180a08013000c0394005804e000e0058003005a) (ReplayFast.packedGroup 0 0x3001e0004001800b019e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42163 : (runProg 6 (evenMask 217) (s42163,get4 s42163 0) p42163).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1382 := (m.upC 26 1 [27, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1389 := (m.upC 26 1 [30, 58] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1523 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4023 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5985 := (m.poolC false [3, 29] [24] 0 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6077 := (m.poolC false [5, 45] [24] 0 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6079 := (m.poolC false [5, 45] [58] 0 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6240 := (m.poolC false [12, 17] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 46] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6497 := (m.poolC false [29, 34] [24] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6521 := (m.poolC false [29, 53] [24] 0 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6523 := (m.poolC false [29, 53] [58] 0 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h16 h21 h22 h38 h52 h56 h71 h74 h80 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u10 := (R u74 Z459 74)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s42163 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3545,(R Z7374 u104 104),(R u1 Z3 1)⟩,⟨Z989,Z4588,Z989,Z989⟩,⟨(R u101 Z1898 101),Z5409,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2799,(R (R Z6498 u94 94) u99 99),Z2799,Z2799⟩⟩,⟨⟨Z189,Z3747,(R Z7662 u104 104),Z189⟩,⟨Z1230,(R (R Z4800 u8 8) u22 22),Z1230,Z1230⟩,⟨(R u108 Z2260 108),Z5710,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z2950 57),(R Z6620 u104 104),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4020 u8 8),(R Z7782 u99 99),(R u27 Z528 27)⟩,⟨(R u27 Z1396 27),(R Z5051 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2389,(R Z5986 u94 94),Z2389,Z2389⟩,⟨Z3180,(R (R Z6839 u98 98) u99 99),Z3180,Z3180⟩⟩,⟨⟨(R u71 Z770 71),(R Z4316 u22 22),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u91 Z1596 91),Z5177,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6246,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3307,(R Z6991 u94 94),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3579,(R (R Z7513 u94 94) u99 99),(R u65 Z27 65)⟩,⟨Z1029,Z4652,Z1029,Z1029⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z5457 u22 22),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,⟨Z2838,(R Z6529 u94 94),Z2838,Z2838⟩⟩,⟨⟨(R Z296 u69 69),Z3814,(R (R Z7694 u94 94) u98 98),(R Z296 u69 69)⟩,⟨Z1246,(R Z4839 u8 8),Z1246,Z1246⟩,⟨Z2276,Z5767,Z2276,Z2276⟩,⟨Z2998,Z6702,Z2998,Z2998⟩⟩,⟨⟨(R u74 Z593 74),Z4092,(R Z7811 u104 104),(R u74 Z593 74)⟩,⟨(R u91 Z1428 91),Z5083,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2427,Z6021,Z2427,Z2427⟩,⟨(R Z3209 u94 94),(R Z6861 u104 104),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z830,Z4396,Z830,Z830⟩,⟨(R Z1654 u94 94),(R Z5221 u22 22),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R (R Z2644 u99 99) u116 116),Z6288,(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3337,(R Z7013 u104 104),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R Z7538 u99 99),(R u65 Z67 65)⟩,⟨Z1137,(R Z4716 u56 56),Z1137,Z1137⟩,⟨Z2117,(R Z5492 u22 22),Z2117,Z2117⟩,⟨Z2900,(R Z6559 u98 98),Z2900,Z2900⟩⟩,⟨⟨(R u71 Z382 71),Z3859,(R Z7721 u94 94),(R u71 Z382 71)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z4864 u8 8) u56 56),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2320 101),Z5787,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R Z3100 u116 116),(R Z6769 u98 98),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨Z648,Z4168,Z648,Z648⟩,⟨Z1503,Z5120,Z1503,Z1503⟩,⟨(R u16 Z2451 16),(R Z6057 u94 94),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3260,(R Z6924 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z914,Z4464,Z914,Z914⟩,⟨Z1773,Z5328,Z1773,Z1773⟩,⟨(R (R u52 Z2673 52) u56 56),Z6393,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3403,(R Z7312 u104 104),Z3403,Z3403⟩⟩⟩,⟨⟨⟨Z161,Z3694,(R Z7637 u94 94),Z161⟩,⟨Z1181,(R Z4760 u8 8),Z1181,Z1181⟩,⟨Z2181,Z5591,Z2181,Z2181⟩,⟨(R u121 Z2932 121),(R Z6591 u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u74 Z492 74),Z3885,(R (R Z7746 u98 98) u104 104),(R u74 Z492 74)⟩,⟨(R u91 Z1379 91),(R Z4893 u8 8),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2365,(R Z5869 u56 56),Z2365,Z2365⟩,⟨(R u121 Z3144 121),(R Z6818 u94 94),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u16 Z686 16),Z4244,(R u16 Z686 16),(R u16 Z686 16)⟩,⟨(R u27 Z1558 27),Z5152,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u121 Z2529 121),Z6080,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3291,(R Z6971 u94 94),Z3291,Z3291⟩⟩,⟨⟨Z934,Z4528,Z934,Z934⟩,⟨(R u52 Z1837 52),Z5366,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R (R Z2774 u38 38) u56 56),Z6470,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3473,(R Z7352 u94 94),Z3473,Z3473⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3550,Z7390,(R u1 Z10 1)⟩,⟨Z1001,Z4604,Z1001,Z1001⟩,⟨(R u101 Z1939 101),(R (R Z5427 u22 22) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2803,(R (R Z6504 u94 94) u104 104),Z2803,Z2803⟩⟩,⟨⟨Z193,Z3754,Z7673,Z193⟩,⟨Z1234,(R (R Z4806 u8 8) u22 22),Z1234,Z1234⟩,⟨(R u108 Z2264 108),Z5716,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u57 Z2954 57),(R Z6625 u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z546 91),(R Z4032 u8 8),(R Z7788 u99 99),(R u91 Z546 91)⟩,⟨(R u27 Z1400 27),Z5065,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2395,(R Z5997 u104 104),Z2395,Z2395⟩,⟨Z3184,(R Z6845 u98 98),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z783 16),(R Z4332 u22 22),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u16 Z1614 16),Z5181,(R u16 Z1614 16),(R u16 Z1614 16)⟩,⟨(R Z2592 u98 98),(R Z6254 u98 98),(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3311,(R Z6996 u98 98),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3599,(R Z7520 u94 94),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z1038 u116 116),Z4668,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z5462 u22 22),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2843,(R (R Z6533 u98 98) u99 99),Z2843,Z2843⟩⟩,⟨⟨(R u71 Z332 71),Z3820,(R (R Z7699 u94 94) u99 99),(R u71 Z332 71)⟩,⟨Z1250,(R Z4847 u8 8),Z1250,Z1250⟩,⟨(R u37 Z2285 37),Z5773,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z6720 u94 94),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z606 74) 108),(R Z4108 u56 56),Z7834,(R u108 (R u74 Z606 74) 108)⟩,⟨(R u21 Z1449 21),(R Z5089 u22 22),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨Z2432,Z6028,Z2432,Z2432⟩,⟨Z3221,Z6872,Z3221,Z3221⟩⟩,⟨⟨(R u65 Z859 65),Z4416,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R Z1658 u80 80) u94 94),Z5276,(R (R Z1658 u80 80) u94 94),(R (R Z1658 u80 80) u94 94)⟩,⟨(R u52 Z2650 52),(R Z6364 u98 98),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3351,Z7024,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3645,(R Z7544 u104 104),(R u1 Z92 1)⟩,⟨(R Z1144 u85 85),Z4732,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R (R Z2139 u10 10) u44 44),(R (R Z5499 u22 22) u56 56),(R (R Z2139 u10 10) u44 44),(R (R Z2139 u10 10) u44 44)⟩,⟨(R (R Z2910 u104 104) u116 116),(R Z6564 u98 98),(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z406,Z3864,(R Z7730 u94 94),Z406⟩,⟨(R Z1331 u10 10),(R (R Z4872 u8 8) u56 56),(R Z1331 u10 10),(R Z1331 u10 10)⟩,⟨Z2335,Z5829,Z2335,Z2335⟩,⟨(R u57 Z3111 57),Z6774,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R Z666 u69 69),Z4184,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1510,Z5128,Z1510,Z1510⟩,⟨Z2464,(R Z6062 u98 98),Z2464,Z2464⟩,⟨Z3265,Z6930,Z3265,Z3265⟩⟩,⟨⟨Z921,Z4480,Z921,Z921⟩,⟨Z1788,Z5334,Z1788,Z1788⟩,⟨(R u37 Z2712 37),(R Z6450 u94 94),(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3437,(R Z7334 u99 99),Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3710,(R Z7646 u98 98),(R Z167 u8 8)⟩,⟨(R u71 Z1193 71),(R Z4765 u8 8),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R Z2195 u44 44),Z5606,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2936 121),(R Z6596 u99 99),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R u74 Z498 74),(R Z3976 u8 8),(R Z7757 u98 98),(R u74 Z498 74)⟩,⟨(R u91 Z1383 91),(R (R Z4898 u8 8) u56 56),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2370,Z5891,Z2370,Z2370⟩,⟨Z3158,Z6823,Z3158,Z3158⟩⟩,⟨⟨(R u74 Z704 74),Z4264,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u27 Z1565 27),Z5156,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2547,Z6090,Z2547,Z2547⟩,⟨Z3295,Z6976,Z3295,Z3295⟩⟩,⟨⟨(R u27 Z945 27),Z4544,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1880 37),Z5377,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R (R Z2779 u22 22) u38 38) u56 56),Z6476,(R (R (R Z2779 u22 22) u38 38) u56 56),(R (R (R Z2779 u22 22) u38 38) u56 56)⟩,⟨Z3495,(R Z7357 u98 98),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3566,(R Z7503 u99 99),(R u1 Z17 1)⟩,⟨(R u52 Z1008 52),Z4620,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1958,(R Z5436 u22 22),Z1958,Z1958⟩,⟨Z2817,(R Z6513 u94 94),Z2817,Z2817⟩⟩,⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),Z3769,Z7680,(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1238,(R Z4821 u8 8),Z1238,Z1238⟩,⟨(R u108 Z2268 108),Z5735,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2974 121),Z6662,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z4048 u8 8),(R Z7795 u99 99),(R u91 Z555 91)⟩,⟨(R u27 Z1404 27),Z5072,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2406,Z6005,Z2406,Z2406⟩,⟨Z3195,(R Z6850 u99 99),Z3195,Z3195⟩⟩,⟨⟨(R u16 Z790 16),(R Z4352 u22 22),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u16 Z1622 16),(R Z5188 u56 56),(R u16 Z1622 16),(R u16 Z1622 16)⟩,⟨(R u52 Z2597 52),(R Z6261 u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3315,(R (R Z7001 u99 99) u104 104),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R Z7525 u98 98),(R u1 Z39 1)⟩,⟨(R u21 Z1057 21),Z4684,(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u57 Z2067 57),(R Z5468 u22 22),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨Z2854,(R (R Z6540 u98 98) u104 104),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z343 71),Z3830,(R (R Z7704 u94 94) u99 99),(R u71 Z343 71)⟩,⟨Z1254,(R Z4854 u8 8),Z1254,Z1254⟩,⟨(R u37 Z2296 37),Z5777,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6725,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z621,Z4124,Z621,Z621⟩,⟨(R u21 Z1467 21),(R Z5093 u22 22),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2437,Z6045,Z2437,Z2437⟩,⟨Z3240,Z6881,Z3240,Z3240⟩⟩,⟨⟨Z887,Z4432,Z887,Z887⟩,⟨(R u37 (R u1 Z1678 1) 37),(R Z5313 u22 22),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u52 Z2657 52),(R Z6370 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3357,Z7029,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3665,Z7555,(R u71 (R u65 Z115 65) 71)⟩,⟨Z1148,(R (R Z4747 u8 8) u56 56),Z1148,Z1148⟩,⟨(R u108 Z2144 108),(R Z5507 u22 22),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2917 57),(R (R Z6570 u99 99) u104 104),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z3874,(R (R Z7735 u98 98) u99 99),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u27 Z1363 27),(R Z4884 u8 8),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,(R Z5849 u56 56),Z2348,Z2348⟩,⟨(R u57 Z3123 57),(R Z6795 u94 94),(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩,⟨⟨Z671,Z4204,Z671,Z671⟩,⟨Z1519,Z5141,Z1519,Z1519⟩,⟨(R u57 Z2490 57),(R Z6068 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3271,(R Z6949 u98 98),Z3271,Z3271⟩⟩,⟨⟨Z925,Z4496,Z925,Z925⟩,⟨(R u52 Z1821 52),Z5340,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z6456 u98 98),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩,⟨Z3445,Z7341,Z3445,Z3445⟩⟩⟩,⟨⟨⟨Z176,Z3718,(R Z7651 u98 98),Z176⟩,⟨Z1206,(R (R Z4784 u8 8) u22 22),Z1206,Z1206⟩,⟨(R u108 Z2251 108),Z5657,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 Z2941 121),(R Z6607 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u74 Z506 74),(R (R Z3992 u8 8) u22 22),(R Z7766 u98 98),(R u74 Z506 74)⟩,⟨(R u91 Z1388 91),Z4938,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2377,Z5954,Z2377,Z2377⟩,⟨Z3168,(R (R Z6829 u94 94) u98 98),Z3168,Z3168⟩⟩,⟨⟨Z724,Z4284,Z724,Z724⟩,⟨(R u27 Z1572 27),Z5165,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2554 52),Z6094,(R u52 Z2554 52),(R u52 Z2554 52)⟩,⟨Z3299,Z6981,Z3299,Z3299⟩⟩,⟨⟨(R u91 Z970 91),Z4560,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z5381,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2791,Z6489,Z2791,Z2791⟩,⟨Z3517,(R (R Z7362 u99 99) u104 104),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3572,Z7509,(R u65 Z22 65)⟩,⟨Z1018,(R Z4636 u56 56),Z1018,Z1018⟩,⟨(R u37 Z1969 37),(R Z5447 u22 22),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R Z2830 u56 56),(R Z6523 u94 94),(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨Z289,Z3799,(R (R (R Z7688 u94 94) u98 98) u99 99),Z289⟩,⟨Z1242,(R Z4828 u8 8),Z1242,Z1242⟩,⟨(R u108 Z2272 108),(R Z5747 u56 56),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2978 121),Z6670,(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z565,Z4072,(R Z7806 u104 104),Z565⟩,⟨(R u91 Z1424 91),Z5079,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2415,Z6010,Z2415,Z2415⟩,⟨Z3205,(R Z6855 u99 99),Z3205,Z3205⟩⟩,⟨⟨(R u16 (R Z799 u8 8) 16),(R Z4368 u22 22),(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨Z1628,(R Z5211 u22 22),Z1628,Z1628⟩,⟨Z2606,Z6274,Z2606,Z2606⟩,⟨Z3321,(R Z7007 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3632,(R Z7533 u99 99),(R u65 Z62 65)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z4700,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u121 Z2096 121),(R Z5481 u22 22),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨Z2858,(R Z6550 u98 98),Z2858,Z2858⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z3840,(R (R Z7710 u94 94) u104 104),(R u71 (R Z349 u69 69) 71)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z4859 u8 8),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2311 101),Z5782,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R Z3075 u44 44),Z6730,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R Z642 u5 5),Z4148,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R (R Z1495 u85 85) u94 94),(R Z5100 u22 22),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨(R u16 Z2444 16),Z6053,(R u16 Z2444 16),(R u16 Z2444 16)⟩,⟨Z3251,Z6920,Z3251,Z3251⟩⟩,⟨⟨(R Z908 u22 22),Z4448,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R Z1733 u38 38),(R Z5321 u22 22),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u52 Z2667 52),Z6380,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3375,Z7308,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3689,Z7564,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1161 21),(R Z4755 u8 8),(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u108 (R u74 Z2156 74) 108),(R Z5547 u56 56),(R u108 (R u74 Z2156 74) 108),(R u108 (R u74 Z2156 74) 108)⟩,⟨(R u57 Z2928 57),(R Z6582 u99 99),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R u65 Z450 65),Z3880,(R (R Z7740 u98 98) u99 99),(R u65 Z450 65)⟩,⟨(R u27 Z1369 27),(R Z4889 u8 8),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2355 u38 38),(R Z5853 u56 56),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R u121 Z3137 121),Z6800,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z679,Z4224,Z679,Z679⟩,⟨(R Z1524 u22 22),Z5147,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨(R u121 Z2516 121),(R Z6072 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3280,Z6954,Z3280,Z3280⟩⟩,⟨⟨Z930,Z4512,Z930,Z930⟩,⟨(R u52 Z1828 52),Z5352,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨(R u101 Z2738 101),(R Z6461 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3469,(R (R Z7345 u94 94) u104 104),Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z185,Z3742,(R Z7657 u99 99),Z185⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4793 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2256 108),Z5670,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z2946,(R Z6612 u104 104),Z2946,Z2946⟩⟩,⟨⟨(R u74 Z510 74),(R Z4008 u8 8),(R (R Z7771 u99 99) u104 104),(R u74 Z510 74)⟩,⟨(R u91 Z1392 91),(R Z5017 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2381,Z5975,Z2381,Z2381⟩,⟨Z3173,(R Z6834 u94 94),Z3173,Z3173⟩⟩,⟨⟨(R u71 Z761 71),(R Z4300 u56 56),(R u71 Z761 71),(R u71 Z761 71)⟩,⟨(R u91 Z1586 91),Z5172,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2561,Z6099,Z2561,Z2561⟩,⟨Z3303,(R Z6986 u94 94),Z3303,Z3303⟩⟩,⟨⟨(R u91 Z979 91),(R Z4576 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1892 101),Z5403,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2795,(R (R Z6494 u94 94) u98 98),Z2795,Z2795⟩,⟨Z3524,(R Z7368 u99 99),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3546,(R Z7375 u104 104),(R u1 Z5 1)⟩,⟨Z992,Z4592,Z992,Z992⟩,⟨(R u101 Z1899 101),(R Z5412 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2800,(R (R Z6501 u94 94) u104 104),Z2800,Z2800⟩⟩,⟨⟨Z190,Z3749,(R Z7664 u104 104),Z190⟩,⟨Z1231,(R (R Z4801 u8 8) u22 22),Z1231,Z1231⟩,⟨(R u108 Z2261 108),(R Z5713 u56 56),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z2951 57),(R Z6621 u104 104),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4023 u8 8),(R Z7784 u99 99),(R u27 Z531 27)⟩,⟨(R u27 Z1397 27),(R Z5053 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2390,(R Z5990 u98 98),Z2390,Z2390⟩,⟨Z3181,(R (R Z6840 u98 98) u104 104),Z3181,Z3181⟩⟩,⟨⟨(R Z773 u80 80),(R Z4320 u22 22),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u91 Z1597 91),Z5178,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2589 u116 116),Z6248,(R Z2589 u116 116),(R Z2589 u116 116)⟩,⟨Z3308,(R (R Z6992 u98 98) u99 99),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3593,(R (R Z7514 u94 94) u104 104),(R u65 Z31 65)⟩,⟨Z1032,Z4656,Z1032,Z1032⟩,⟨(R u101 (R u71 Z2000 71) 101),(R Z5459 u22 22),(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,⟨Z2839,(R Z6530 u94 94),Z2839,Z2839⟩⟩,⟨⟨(R Z297 u69 69),Z3816,(R (R Z7695 u94 94) u98 98),(R Z297 u69 69)⟩,⟨Z1247,(R Z4842 u8 8),Z1247,Z1247⟩,⟨(R u37 Z2278 37),(R Z5770 u56 56),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z6715,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 (R u74 Z595 74) 108),Z4096,(R Z7815 u104 104),(R u108 (R u74 Z595 74) 108)⟩,⟨(R u91 Z1429 91),(R Z5084 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2429,Z6022,Z2429,Z2429⟩,⟨(R Z3210 u94 94),(R Z6862 u104 104),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4404,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R (R Z1655 u80 80) u94 94),Z5237,(R (R Z1655 u80 80) u94 94),(R (R Z1655 u80 80) u94 94)⟩,⟨(R (R Z2645 u99 99) u116 116),Z6289,(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3339,(R Z7014 u104 104),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3641,(R Z7540 u104 104),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1140,(R Z4720 u56 56),Z1140,Z1140⟩,⟨Z2122,(R Z5493 u22 22),Z2122,Z2122⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z6560 u98 98),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u71 Z385 71),Z3860,(R Z7722 u94 94),(R u71 Z385 71)⟩,⟨Z1307,(R Z4865 u8 8),Z1307,Z1307⟩,⟨(R u101 Z2322 101),Z5788,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3105,(R Z6770 u99 99),Z3105,Z3105⟩⟩,⟨⟨Z654,Z4172,Z654,Z654⟩,⟨Z1504,(R Z5123 u56 56),Z1504,Z1504⟩,⟨(R u16 Z2455 16),(R Z6058 u94 94),(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3262,Z6926,Z3262,Z3262⟩⟩,⟨⟨Z916,Z4468,Z916,Z916⟩,⟨Z1785,Z5329,Z1785,Z1785⟩,⟨Z2700,Z6394,Z2700,Z2700⟩,⟨Z3410,Z7314,Z3410,Z3410⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3696,(R Z7638 u94 94),(R Z163 u8 8)⟩,⟨(R u71 Z1182 71),(R Z4761 u8 8),(R u71 Z1182 71),(R u71 Z1182 71)⟩,⟨Z2188,(R Z5594 u56 56),Z2188,Z2188⟩,⟨(R u121 Z2933 121),(R Z6592 u99 99),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u74 Z495 74),Z3886,(R (R Z7747 u98 98) u104 104),(R u74 Z495 74)⟩,⟨(R u91 Z1380 91),(R (R Z4894 u8 8) u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2367,(R Z5870 u56 56),Z2367,Z2367⟩,⟨(R u121 Z3149 121),(R Z6819 u98 98),(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u16 Z687 16),Z4248,(R u16 Z687 16),(R u16 Z687 16)⟩,⟨(R u27 Z1559 27),(R Z5153 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2537,Z6082,Z2537,Z2537⟩,⟨Z3292,(R Z6972 u98 98),Z3292,Z3292⟩⟩,⟨⟨Z935,Z4532,Z935,Z935⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z5369 u56 56),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨(R (R (R Z2776 u22 22) u38 38) u56 56),Z6472,(R (R (R Z2776 u22 22) u38 38) u56 56),(R (R (R Z2776 u22 22) u38 38) u56 56)⟩,⟨Z3475,(R (R Z7353 u98 98) u99 99),Z3475,Z3475⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3551,Z7395,(R u1 Z11 1)⟩,⟨(R u52 Z1002 52),(R Z4608 u56 56),(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨(R u101 Z1940 101),(R Z5431 u22 22),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2804,(R Z6509 u94 94),Z2804,Z2804⟩⟩,⟨⟨Z247,Z3756,Z7675,Z247⟩,⟨Z1235,(R (R Z4807 u8 8) u22 22),Z1235,Z1235⟩,⟨(R u108 Z2265 108),Z5732,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z2955 57),(R Z6626 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z4036 u8 8) u56 56),(R Z7789 u99 99),(R u91 Z548 91)⟩,⟨(R u27 Z1401 27),Z5066,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2401,(R Z5998 u104 104),Z2401,Z2401⟩,⟨Z3186,(R Z6846 u98 98),Z3186,Z3186⟩⟩,⟨⟨(R u16 Z784 16),(R Z4336 u22 22),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u16 Z1616 16),(R Z5183 u56 56),(R u16 Z1616 16),(R u16 Z1616 16)⟩,⟨(R (R Z2593 u98 98) u116 116),(R Z6256 u98 98),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3312,(R Z6998 u98 98),Z3312,Z3312⟩⟩⟩,⟨⟨⟨Z35,Z3601,(R Z7521 u94 94),Z35⟩,⟨(R Z1039 u116 116),Z4672,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z5463 u22 22),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨Z2847,(R (R Z6534 u98 98) u99 99),Z2847,Z2847⟩⟩,⟨⟨(R u71 Z333 71),Z3823,(R (R Z7700 u94 94) u99 99),(R u71 Z333 71)⟩,⟨Z1251,(R Z4849 u8 8),Z1251,Z1251⟩,⟨(R u37 Z2290 37),Z5774,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z6721 u98 98),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 (R u74 Z607 74) 108),Z4112,Z7835,(R u108 (R u74 Z607 74) 108)⟩,⟨(R u21 Z1455 21),(R Z5090 u22 22),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2433,Z6037,Z2433,Z2433⟩,⟨Z3233,Z6873,Z3233,Z3233⟩⟩,⟨⟨(R u65 Z866 65),Z4420,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1659,(R Z5294 u56 56),Z1659,Z1659⟩,⟨(R u52 Z2651 52),(R Z6366 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3352,Z7025,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3651,(R Z7545 u104 104),(R u1 Z103 1)⟩,⟨(R (R Z1145 u85 85) u94 94),(R Z4741 u8 8),(R (R Z1145 u85 85) u94 94),(R (R Z1145 u85 85) u94 94)⟩,⟨(R (R Z2140 u10 10) u44 44),(R Z5500 u22 22),(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R (R Z2911 u104 104) u116 116),(R Z6566 u98 98),(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u1 Z417 1),Z3866,(R Z7731 u94 94),(R u1 Z417 1)⟩,⟨(R u74 Z1347 74),(R (R Z4879 u8 8) u56 56),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨Z2339,Z5841,Z2339,Z2339⟩,⟨(R u57 Z3112 57),Z6776,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R Z668 u69 69),Z4188,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1512,Z5131,Z1512,Z1512⟩,⟨(R u108 Z2467 108),(R Z6063 u98 98),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3267,Z6931,Z3267,Z3267⟩⟩,⟨⟨Z922,Z4484,Z922,Z922⟩,⟨Z1789,Z5335,Z1789,Z1789⟩,⟨(R u37 Z2714 37),(R Z6451 u94 94),(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3439,(R Z7335 u104 104),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z172,Z3713,(R Z7647 u98 98),Z172⟩,⟨(R u71 Z1194 71),(R Z4767 u8 8),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R u108 Z2197 108),Z5616,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 Z2938 121),(R Z6598 u99 99),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u74 Z499 74),(R Z3980 u8 8),(R Z7758 u98 98),(R u74 Z499 74)⟩,⟨(R u91 Z1384 91),(R (R Z4900 u8 8) u56 56),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2371,(R Z5918 u99 99),Z2371,Z2371⟩,⟨Z3160,Z6824,Z3160,Z3160⟩⟩,⟨⟨Z706,Z4272,Z706,Z706⟩,⟨(R u27 Z1566 27),Z5159,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2548,Z6091,Z2548,Z2548⟩,⟨Z3296,Z6977,Z3296,Z3296⟩⟩,⟨⟨(R u27 Z954 27),Z4548,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1882 37),(R Z5378 u56 56),(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨Z2781,Z6482,Z2781,Z2781⟩,⟨Z3496,(R Z7359 u98 98),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3568,(R Z7504 u104 104),(R (R u1 Z18 1) u5 5)⟩,⟨(R u52 Z1009 52),Z4624,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u37 Z1959 37),(R Z5441 u22 22),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2824,(R Z6514 u94 94),Z2824,Z2824⟩⟩,⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),Z3783,Z7681,(R (R (R Z272 u5 5) u22 22) u38 38)⟩,⟨Z1239,(R Z4823 u8 8),Z1239,Z1239⟩,⟨(R u108 Z2269 108),Z5736,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2975 121),Z6664,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4052,(R Z7796 u99 99),(R u91 Z557 91)⟩,⟨(R u91 Z1421 91),Z5076,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2409,Z6006,Z2409,Z2409⟩,⟨Z3196,(R Z6851 u99 99),Z3196,Z3196⟩⟩,⟨⟨(R u16 Z793 16),(R (R Z4356 u22 22) u56 56),(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R u16 Z1623 16),Z5190,(R u16 Z1623 16),(R u16 Z1623 16)⟩,⟨(R u52 Z2600 52),(R Z6263 u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3316,(R Z7003 u99 99),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3616,(R Z7528 u98 98),(R u1 Z41 1)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),Z4688,(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R u57 Z2070 57),(R (R Z5469 u22 22) u56 56),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨Z2855,(R Z6545 u98 98),Z2855,Z2855⟩⟩,⟨⟨(R u71 Z346 71),Z3833,(R (R Z7706 u94 94) u104 104),(R u71 Z346 71)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4855 u8 8) u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2304 101),Z5778,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3052,Z6726,Z3052,Z3052⟩⟩,⟨⟨Z628,(R Z4132 u22 22),Z628,Z628⟩,⟨Z1470,(R Z5095 u22 22),Z1470,Z1470⟩,⟨Z2438,Z6046,Z2438,Z2438⟩,⟨Z3241,Z6882,Z3241,Z3241⟩⟩,⟨⟨Z898,Z4436,Z898,Z898⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5315 u22 22),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2661 52),(R Z6371 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3359,Z7030,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3666,Z7556,(R u65 Z116 65)⟩,⟨(R u21 Z1149 21),(R Z4748 u8 8),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 (R u74 Z2147 74) 108),(R Z5508 u22 22),(R u108 (R u74 Z2147 74) 108),(R u108 (R u74 Z2147 74) 108)⟩,⟨(R u57 Z2918 57),(R (R Z6572 u99 99) u104 104),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R u74 (R u65 Z437 65) 74),Z3875,(R (R Z7736 u98 98) u99 99),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u27 Z1365 27),(R (R Z4885 u8 8) u56 56),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2351 u38 38),Z5850,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u57 Z3124 57),(R Z6796 u98 98),(R u57 Z3124 57),(R u57 Z3124 57)⟩⟩,⟨⟨(R u16 Z673 16),Z4212,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨(R Z1521 u22 22),(R Z5144 u56 56),(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨(R u57 Z2493 57),(R Z6069 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3274,(R Z6950 u99 99),Z3274,Z3274⟩⟩,⟨⟨Z926,(R Z4500 u56 56),Z926,Z926⟩,⟨Z1822,Z5341,Z1822,Z1822⟩,⟨(R u101 Z2729 101),(R Z6457 u99 99),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3446,Z7342,Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z180,Z3719,(R (R Z7652 u99 99) u104 104),Z180⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z4787 u8 8),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R u108 Z2252 108),(R Z5659 u56 56),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 Z2942 121),(R Z6609 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R u74 Z507 74),(R Z3996 u8 8),(R Z7767 u98 98),(R u74 Z507 74)⟩,⟨(R u91 Z1389 91),(R Z4948 u56 56),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2378,Z5966,Z2378,Z2378⟩,⟨Z3169,(R (R Z6830 u94 94) u99 99),Z3169,Z3169⟩⟩,⟨⟨(R u16 Z727 16),Z4288,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u91 Z1580 91),Z5166,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2555 52),Z6095,(R u52 Z2555 52),(R u52 Z2555 52)⟩,⟨Z3300,(R (R Z6982 u94 94) u98 98),Z3300,Z3300⟩⟩,⟨⟨(R u91 Z971 91),Z4564,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1889 101),(R Z5399 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2792,Z6490,Z2792,Z2792⟩,⟨Z3519,(R Z7364 u99 99),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3574,Z7510,(R u65 Z23 65)⟩,⟨Z1021,Z4640,Z1021,Z1021⟩,⟨(R u37 Z1970 37),(R Z5451 u22 22),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2834,(R Z6524 u94 94),Z2834,Z2834⟩⟩,⟨⟨Z293,Z3810,(R (R (R Z7689 u94 94) u98 98) u104 104),Z293⟩,⟨Z1243,(R Z4831 u8 8),Z1243,Z1243⟩,⟨(R u108 Z2273 108),(R Z5748 u56 56),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2979 121),Z6678,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u16 Z570 16),Z4080,(R Z7807 u104 104),(R u16 Z570 16)⟩,⟨(R u91 Z1425 91),Z5080,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2418,Z6017,Z2418,Z2418⟩,⟨(R Z3206 u94 94),(R Z6857 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z4372,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨Z1641,(R Z5214 u22 22),Z1641,Z1641⟩,⟨Z2633,Z6282,Z2633,Z2633⟩,⟨Z3322,(R Z7008 u99 99),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3633,(R Z7534 u99 99),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u21 (R Z1068 u5 5) 21),Z4704,(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u121 Z2102 121),(R Z5487 u22 22),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2887,(R Z6552 u98 98),Z2887,Z2887⟩⟩,⟨⟨(R u71 (R Z350 u69 69) 71),Z3841,(R (R Z7711 u94 94) u104 104),(R u71 (R Z350 u69 69) 71)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z4861 u8 8),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2313 101),(R Z5783 u56 56),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u108 Z3090 108),Z6765,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R Z643 u5 5),Z4152,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1496 u94 94),(R Z5101 u22 22),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨(R u16 Z2445 16),Z6054,(R u16 Z2445 16),(R u16 Z2445 16)⟩,⟨Z3257,(R Z6921 u94 94),Z3257,Z3257⟩⟩,⟨⟨Z910,Z4452,Z910,Z910⟩,⟨(R Z1734 u38 38),(R Z5322 u22 22),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R u52 Z2668 52) u56 56),Z6384,(R (R u52 Z2668 52) u56 56),(R (R u52 Z2668 52) u56 56)⟩,⟨Z3376,(R Z7309 u94 94),Z3376,Z3376⟩⟩⟩,⟨⟨⟨Z141,Z3690,(R (R Z7633 u94 94) u98 98),Z141⟩,⟨(R u21 Z1163 21),(R Z4756 u8 8),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u108 (R u74 Z2159 74) 108),Z5550,(R u108 (R u74 Z2159 74) 108),(R u108 (R u74 Z2159 74) 108)⟩,⟨(R u57 Z2929 57),(R Z6584 u99 99),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u74 Z486 74),Z3881,(R (R Z7742 u98 98) u104 104),(R u74 Z486 74)⟩,⟨(R u27 Z1372 27),(R (R Z4890 u8 8) u56 56),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2358,Z5854,Z2358,Z2358⟩,⟨(R u121 Z3138 121),Z6801,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z680,Z4228,Z680,Z680⟩,⟨(R Z1525 u22 22),Z5148,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨(R u121 Z2519 121),Z6077,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3283,Z6956,Z3283,Z3283⟩⟩,⟨⟨Z931,Z4516,Z931,Z931⟩,⟨(R u52 Z1830 52),Z5353,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u101 Z2740 101),(R Z6462 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3470,(R Z7347 u94 94),Z3470,Z3470⟩⟩⟩,⟨⟨⟨Z186,Z3743,(R Z7658 u99 99),Z186⟩,⟨(R (R (R Z1227 u8 8) u22 22) u56 56),(R Z4794 u8 8),(R (R (R Z1227 u8 8) u22 22) u56 56),(R (R (R Z1227 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2257 108),Z5671,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2947 57),(R Z6617 u104 104),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u74 Z511 74),(R Z4011 u8 8),(R (R Z7773 u99 99) u104 104),(R u74 Z511 74)⟩,⟨(R u91 Z1393 91),Z5020,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2382,Z5976,Z2382,Z2382⟩,⟨Z3174,(R Z6836 u94 94),Z3174,Z3174⟩⟩,⟨⟨(R u71 Z764 71),Z4304,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R u91 Z1590 91),(R Z5174 u56 56),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2566,Z6238,Z2566,Z2566⟩,⟨Z3304,(R Z6987 u94 94),Z3304,Z3304⟩⟩,⟨⟨(R u91 Z980 91),Z4580,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1894 101),(R Z5404 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2796,(R (R Z6495 u94 94) u98 98),Z2796,Z2796⟩,⟨Z3525,(R Z7369 u99 99),Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3547,(R Z7376 u104 104),(R u1 Z6 1)⟩,⟨(R u52 Z996 52),Z4596,(R u52 Z996 52),(R u52 Z996 52)⟩,⟨(R u101 Z1901 101),(R Z5413 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2801,(R (R Z6502 u94 94) u104 104),Z2801,Z2801⟩⟩,⟨⟨Z191,Z3750,(R Z7665 u104 104),Z191⟩,⟨Z1232,(R (R Z4802 u8 8) u22 22),Z1232,Z1232⟩,⟨(R u108 Z2262 108),Z5714,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z2952 57),(R Z6622 u104 104),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z541 91),(R Z4024 u8 8),(R Z7785 u99 99),(R u91 Z541 91)⟩,⟨(R u27 Z1398 27),Z5057,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2392,(R Z5994 u99 99),Z2392,Z2392⟩,⟨Z3182,(R Z6842 u98 98),Z3182,Z3182⟩⟩,⟨⟨(R u16 Z778 16),(R Z4324 u22 22),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u91 Z1598 91),(R Z5179 u56 56),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2590 u98 98) u116 116),(R Z6249 u94 94),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3309,(R (R Z6993 u98 98) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3596,(R Z7516 u94 94),(R u65 Z32 65)⟩,⟨Z1036,(R Z4660 u56 56),Z1036,Z1036⟩,⟨Z2016,(R (R Z5460 u22 22) u56 56),Z2016,Z2016⟩,⟨Z2840,(R Z6531 u94 94),Z2840,Z2840⟩⟩,⟨⟨(R Z298 u69 69),Z3817,(R (R Z7696 u94 94) u98 98),(R Z298 u69 69)⟩,⟨Z1248,(R Z4843 u8 8),Z1248,Z1248⟩,⟨(R u37 Z2281 37),Z5771,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6717,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4100,(R Z7816 u104 104),(R u108 Z600 108)⟩,⟨(R u91 Z1430 91),Z5085,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2430,Z6023,Z2430,Z2430⟩,⟨Z3211,Z6869,Z3211,Z3211⟩⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4408 u56 56),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R (R Z1656 u80 80) u94 94),Z5251,(R (R Z1656 u80 80) u94 94),(R (R Z1656 u80 80) u94 94)⟩,⟨(R Z2646 u99 99),(R Z6358 u94 94),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3341,(R Z7015 u104 104),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z88,Z3642,(R Z7541 u104 104),Z88⟩,⟨(R (R Z1142 u85 85) u94 94),Z4724,(R (R Z1142 u85 85) u94 94),(R (R Z1142 u85 85) u94 94)⟩,⟨Z2134,(R Z5494 u22 22),Z2134,Z2134⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6561 u98 98),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z391,Z3861,(R Z7724 u94 94),Z391⟩,⟨Z1329,(R Z4866 u8 8),Z1329,Z1329⟩,⟨Z2325,(R Z5798 u56 56),Z2325,Z2325⟩,⟨(R u57 Z3106 57),(R Z6771 u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨Z660,(R Z4176 u56 56),Z660,Z660⟩,⟨Z1506,Z5125,Z1506,Z1506⟩,⟨(R Z2456 u44 44),(R Z6060 u94 94),(R Z2456 u44 44),(R Z2456 u44 44)⟩,⟨Z3263,Z6927,Z3263,Z3263⟩⟩,⟨⟨Z918,Z4472,Z918,Z918⟩,⟨Z1786,Z5330,Z1786,Z1786⟩,⟨(R u37 Z2703 37),Z6396,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3432,(R Z7332 u94 94),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3707,(R (R Z7643 u98 98) u99 99),(R Z164 u8 8)⟩,⟨Z1183,(R Z4762 u8 8),Z1183,Z1183⟩,⟨(R Z2193 u44 44),Z5601,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2934 121),(R Z6593 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u74 Z496 74),Z3890,(R Z7754 u98 98),(R u74 Z496 74)⟩,⟨(R u91 Z1381 91),(R Z4895 u8 8),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2368,(R Z5871 u56 56),Z2368,Z2368⟩,⟨(R u121 Z3150 121),(R Z6820 u99 99),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z691,Z4252,Z691,Z691⟩,⟨(R u27 Z1560 27),Z5154,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2541,Z6084,Z2541,Z2541⟩,⟨Z3293,(R Z6973 u99 99),Z3293,Z3293⟩⟩,⟨⟨Z936,Z4536,Z936,Z936⟩,⟨(R u37 Z1878 37),Z5375,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R (R Z2777 u22 22) u38 38) u56 56),Z6473,(R (R (R Z2777 u22 22) u38 38) u56 56),(R (R (R Z2777 u22 22) u38 38) u56 56)⟩,⟨Z3489,(R (R Z7354 u98 98) u104 104),Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3563,(R Z7501 u94 94),(R u1 Z15 1)⟩,⟨(R u52 Z1005 52),Z4612,(R u52 Z1005 52),(R u52 Z1005 52)⟩,⟨(R u101 Z1941 101),(R Z5432 u22 22),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2805,(R Z6510 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3760,Z7677,(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1236,(R (R Z4808 u8 8) u22 22),Z1236,Z1236⟩,⟨(R u108 Z2266 108),Z5733,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z2956 57),(R Z6628 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z550 91),(R Z4040 u8 8),(R Z7790 u99 99),(R u91 Z550 91)⟩,⟨(R u27 Z1402 27),Z5067,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2403,(R Z5999 u104 104),Z2403,Z2403⟩,⟨Z3187,(R Z6847 u98 98),Z3187,Z3187⟩⟩,⟨⟨(R u16 Z787 16),(R Z4340 u22 22),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u16 Z1620 16),Z5184,(R u16 Z1620 16),(R u16 Z1620 16)⟩,⟨Z2594,(R Z6258 u99 99),Z2594,Z2594⟩,⟨Z3313,(R Z6999 u98 98),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3602,(R (R Z7522 u98 98) u99 99),(R u1 Z36 1)⟩,⟨(R Z1040 u116 116),Z4676,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z5466 u22 22),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨Z2850,(R (R Z6536 u98 98) u99 99),Z2850,Z2850⟩⟩,⟨⟨(R u71 Z334 71),Z3824,(R (R Z7702 u94 94) u99 99),(R u71 Z334 71)⟩,⟨Z1252,(R Z4852 u8 8),Z1252,Z1252⟩,⟨(R u37 Z2291 37),(R Z5775 u56 56),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R Z6722 u99 99),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4116,Z7836,(R u108 Z611 108)⟩,⟨Z1457,(R Z5091 u22 22),Z1457,Z1457⟩,⟨Z2434,Z6038,Z2434,Z2434⟩,⟨Z3234,Z6875,Z3234,Z3234⟩⟩,⟨⟨(R Z878 u85 85),Z4424,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R Z5299 u56 56),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u52 Z2655 52),(R Z6368 u99 99),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3353,Z7026,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3661,Z7552,(R u1 Z104 1)⟩,⟨(R (R Z1146 u85 85) u94 94),(R Z4745 u8 8),(R (R Z1146 u85 85) u94 94),(R (R Z1146 u85 85) u94 94)⟩,⟨(R (R Z2141 u10 10) u44 44),(R (R Z5505 u22 22) u56 56),(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u57 Z2914 57),(R Z6568 u98 98),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨(R u1 Z424 1),Z3868,(R Z7732 u94 94),(R u1 Z424 1)⟩,⟨(R u74 Z1353 74),(R Z4880 u8 8),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2341,(R Z5847 u56 56),Z2341,Z2341⟩,⟨(R u57 Z3116 57),Z6777,(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R Z669 u69 69),Z4192,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1513,Z5136,Z1513,Z1513⟩,⟨(R u108 Z2473 108),(R Z6064 u98 98),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3268,Z6947,Z3268,Z3268⟩⟩,⟨⟨Z923,Z4488,Z923,Z923⟩,⟨Z1818,Z5337,Z1818,Z1818⟩,⟨(R u37 (R u21 Z2716 21) 37),(R Z6452 u94 94),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,⟨Z3441,Z7338,Z3441,Z3441⟩⟩⟩,⟨⟨⟨Z173,Z3715,(R Z7649 u98 98),Z173⟩,⟨(R Z1196 u85 85),(R Z4771 u8 8),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2203 108),Z5636,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 Z2939 121),(R Z6600 u99 99),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R u74 Z501 74),(R Z3984 u8 8),(R Z7760 u98 98),(R u74 Z501 74)⟩,⟨(R u91 Z1385 91),(R Z4906 u22 22),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2374,(R Z5922 u104 104),Z2374,Z2374⟩,⟨Z3162,Z6826,Z3162,Z3162⟩⟩,⟨⟨(R u74 Z715 74),Z4276,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u27 Z1570 27),(R Z5161 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2551,Z6092,Z2551,Z2551⟩,⟨Z3297,Z6979,Z3297,Z3297⟩⟩,⟨⟨(R u91 Z964 91),Z4552,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1883 37),Z5379,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2788,Z6484,Z2788,Z2788⟩,⟨Z3512,(R Z7360 u98 98),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3569,Z7506,(R u65 Z19 65)⟩,⟨Z1010,Z4628,Z1010,Z1010⟩,⟨(R u37 Z1960 37),(R Z5443 u22 22),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R Z2827 u56 56),(R Z6521 u94 94),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z285,Z3793,Z7685,Z285⟩,⟨Z1240,(R Z4826 u8 8),Z1240,Z1240⟩,⟨(R u108 Z2270 108),Z5737,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2976 121),Z6665,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4056,(R Z7803 u104 104),(R u91 Z558 91)⟩,⟨(R u91 Z1422 91),Z5077,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2412,Z6007,Z2412,Z2412⟩,⟨Z3198,(R Z6853 u99 99),Z3198,Z3198⟩⟩,⟨⟨(R u16 Z796 16),(R Z4360 u22 22),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R u16 Z1625 16),Z5191,(R u16 Z1625 16),(R u16 Z1625 16)⟩,⟨(R u52 Z2601 52),Z6269,(R u52 Z2601 52),(R u52 Z2601 52)⟩,⟨Z3317,(R Z7004 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3619,(R Z7529 u98 98),(R u1 Z42 1)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),Z4692,(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R u57 Z2076 57),(R Z5470 u22 22),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨Z2856,(R Z6546 u98 98),Z2856,Z2856⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3835,(R (R Z7707 u94 94) u104 104),(R u71 (R Z347 u69 69) 71)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z4856 u8 8),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2307 101),(R Z5779 u56 56),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u52 Z3063 52),Z6728,(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R Z639 u5 5),Z4140,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1489,(R Z5097 u22 22),Z1489,Z1489⟩,⟨(R u16 Z2439 16),Z6047,(R u16 Z2439 16),(R u16 Z2439 16)⟩,⟨Z3245,Z6883,Z3245,Z3245⟩⟩,⟨⟨(R Z904 u22 22),Z4440,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5316 u22 22),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2662 52),(R Z6372 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3372,Z7034,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3668,Z7558,(R u65 Z117 65)⟩,⟨(R u21 Z1150 21),(R Z4752 u8 8),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u74 Z2150 74),Z5529,(R u74 Z2150 74),(R u74 Z2150 74)⟩,⟨(R u57 Z2924 57),(R Z6578 u99 99),(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z3876,(R (R Z7738 u98 98) u99 99),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u27 Z1367 27),(R Z4886 u8 8),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2353 u38 38),Z5851,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 Z3132 121),(R Z6797 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u16 Z674 16),Z4216,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨(R Z1522 u22 22),Z5145,(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨(R u57 Z2499 57),(R Z6070 u104 104),(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3276,(R Z6951 u104 104),Z3276,Z3276⟩⟩,⟨⟨Z927,Z4504,Z927,Z927⟩,⟨(R u52 Z1824 52),Z5342,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨(R u101 Z2732 101),(R Z6458 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3447,(R (R Z7343 u94 94) u98 98),Z3447,Z3447⟩⟩⟩,⟨⟨⟨Z181,Z3722,(R Z7654 u99 99),Z181⟩,⟨(R (R (R Z1224 u8 8) u22 22) u56 56),(R Z4788 u8 8),(R (R (R Z1224 u8 8) u22 22) u56 56),(R (R (R Z1224 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2254 108),(R Z5668 u56 56),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 Z2943 121),(R Z6610 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u74 Z508 74),(R Z4000 u8 8),(R Z7768 u98 98),(R u74 Z508 74)⟩,⟨(R u91 Z1390 91),Z4979,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2379,Z5973,Z2379,Z2379⟩,⟨Z3170,(R (R Z6831 u94 94) u104 104),Z3170,Z3170⟩⟩,⟨⟨(R u16 Z728 16),Z4292,(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u91 Z1584 91),Z5169,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2557 52),Z6097,(R u52 Z2557 52),(R u52 Z2557 52)⟩,⟨Z3301,(R (R Z6983 u94 94) u99 99),Z3301,Z3301⟩⟩,⟨⟨(R u91 Z973 91),Z4568,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),Z5401,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2793,Z6491,Z2793,Z2793⟩,⟨Z3521,(R Z7365 u99 99),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3575,Z7511,(R u65 Z25 65)⟩,⟨Z1026,Z4644,Z1026,Z1026⟩,⟨(R u37 Z1972 37),(R Z5452 u22 22),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2836,(R Z6525 u94 94),Z2836,Z2836⟩⟩,⟨⟨(R Z294 u69 69),Z3811,(R (R Z7691 u94 94) u98 98),(R Z294 u69 69)⟩,⟨Z1244,(R (R Z4834 u8 8) u56 56),Z1244,Z1244⟩,⟨(R u108 Z2274 108),(R Z5749 u56 56),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z2980 121),Z6681,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R u16 Z582 16),Z4084,(R Z7809 u104 104),(R u16 Z582 16)⟩,⟨(R u91 Z1426 91),Z5081,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2421,Z6018,Z2421,Z2421⟩,⟨(R Z3207 u94 94),(R Z6858 u104 104),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z4380,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨Z1650,(R Z5215 u22 22),Z1650,Z1650⟩,⟨(R (R Z2641 u99 99) u116 116),Z6285,(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3326,(R Z7010 u104 104),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3635,(R Z7536 u99 99),(R u65 Z64 65)⟩,⟨Z1133,Z4708,Z1133,Z1133⟩,⟨(R u121 Z2109 121),(R (R Z5490 u22 22) u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨Z2889,(R Z6557 u98 98),Z2889,Z2889⟩⟩,⟨⟨(R u71 (R Z352 u69 69) 71),Z3854,(R Z7718 u94 94),(R u71 (R Z352 u69 69) 71)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z4862 u8 8),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2316 101),(R Z5784 u56 56),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u108 Z3094 108),Z6767,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z645,Z4160,Z645,Z645⟩,⟨(R (R Z1498 u85 85) u94 94),Z5115,(R (R Z1498 u85 85) u94 94),(R (R Z1498 u85 85) u94 94)⟩,⟨Z2449,Z6055,Z2449,Z2449⟩,⟨Z3258,(R Z6922 u98 98),Z3258,Z3258⟩⟩,⟨⟨Z911,(R Z4456 u56 56),Z911,Z911⟩,⟨(R Z1735 u38 38),(R (R Z5323 u22 22) u56 56),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6390,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3378,(R Z7310 u98 98),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z149,Z3691,(R (R Z7634 u94 94) u99 99),Z149⟩,⟨(R Z1173 u7 7),(R Z4757 u8 8),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u74 Z2162 74),(R Z5583 u56 56),(R u74 Z2162 74),(R u74 Z2162 74)⟩,⟨(R u121 Z2930 121),(R Z6589 u99 99),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u74 Z488 74),Z3882,(R (R Z7743 u98 98) u104 104),(R u74 Z488 74)⟩,⟨(R u27 Z1377 27),(R Z4891 u8 8),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2359,(R Z5857 u56 56),Z2359,Z2359⟩,⟨(R u121 Z3142 121),Z6803,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z681,Z4232,Z681,Z681⟩,⟨(R Z1526 u22 22),Z5150,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨(R u121 Z2523 121),Z6078,(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨(R Z3289 u56 56),Z6957,(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z932,Z4520,Z932,Z932⟩,⟨Z1831,(R Z5359 u56 56),Z1831,Z1831⟩,⟨Z2753,(R Z6464 u104 104),Z2753,Z2753⟩,⟨Z3471,(R Z7350 u94 94),Z3471,Z3471⟩⟩⟩,⟨⟨⟨Z187,Z3745,(R Z7659 u99 99),Z187⟩,⟨Z1228,(R (R Z4795 u8 8) u56 56),Z1228,Z1228⟩,⟨(R u108 Z2258 108),(R Z5689 u56 56),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2948 57),(R Z6618 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u27 Z518 27),(R Z4012 u8 8),(R (R Z7774 u99 99) u104 104),(R u27 Z518 27)⟩,⟨Z1394,(R Z5038 u56 56),Z1394,Z1394⟩,⟨Z2387,Z5982,Z2387,Z2387⟩,⟨Z3178,(R Z6837 u94 94),Z3178,Z3178⟩⟩,⟨⟨(R u71 Z765 71),Z4308,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u91 Z1591 91),Z5175,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2574,Z6240,Z2574,Z2574⟩,⟨Z3305,(R Z6989 u94 94),Z3305,Z3305⟩⟩,⟨⟨(R u91 Z982 91),Z4584,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1895 101),Z5405,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2797,(R (R Z6496 u94 94) u98 98),Z2797,Z2797⟩,⟨Z3538,(R Z7371 u104 104),Z3538,Z3538⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3548,Z7385,(R u1 Z9 1)⟩,⟨(R u52 Z999 52),Z4600,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5421 u22 22),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2802,(R (R Z6503 u94 94) u104 104),Z2802,Z2802⟩⟩,⟨⟨Z192,Z3752,(R Z7666 u104 104),Z192⟩,⟨Z1233,(R (R Z4803 u8 8) u22 22),Z1233,Z1233⟩,⟨(R u108 Z2263 108),Z5715,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z2953 57),(R Z6624 u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z544 91),(R Z4028 u8 8),(R Z7786 u99 99),(R u91 Z544 91)⟩,⟨(R u27 Z1399 27),(R Z5058 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2394,(R Z5996 u99 99),Z2394,Z2394⟩,⟨Z3183,(R Z6843 u98 98),Z3183,Z3183⟩⟩,⟨⟨(R u16 Z781 16),(R Z4328 u22 22),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1606,Z5180,Z1606,Z1606⟩,⟨(R (R Z2591 u98 98) u116 116),(R Z6250 u94 94),(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3310,(R Z6995 u98 98),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3598,(R Z7517 u94 94),(R u65 Z33 65)⟩,⟨(R Z1037 u116 116),Z4664,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5461 u22 22),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨Z2841,(R Z6532 u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u71 Z331 71),Z3818,(R (R (R Z7697 u94 94) u99 99) u104 104),(R u71 Z331 71)⟩,⟨Z1249,(R (R Z4845 u8 8) u56 56),Z1249,Z1249⟩,⟨(R u37 Z2284 37),Z5772,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6719,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u74 Z605 74),Z4104,(R Z7817 u104 104),(R u74 Z605 74)⟩,⟨Z1447,Z5086,Z1447,Z1447⟩,⟨Z2431,Z6026,Z2431,Z2431⟩,⟨Z3219,Z6871,Z3219,Z3219⟩⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4412,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1657 u80 80),(R Z5264 u56 56),(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u52 Z2649 52),(R Z6362 u98 98),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3343,Z7022,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3644,(R Z7543 u104 104),(R u1 Z90 1)⟩,⟨(R (R Z1143 u85 85) u94 94),Z4728,(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R Z2138 u44 44),(R Z5496 u22 22),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R Z2909 u104 104),(R Z6562 u98 98),(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z3863,(R Z7726 u94 94),(R (R Z405 u80 80) u104 104)⟩,⟨(R Z1330 u10 10),(R Z4867 u8 8),(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2329,(R Z5819 u56 56),Z2329,Z2329⟩,⟨(R u57 Z3110 57),Z6773,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z665 u69 69),Z4180,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1507,Z5127,Z1507,Z1507⟩,⟨(R u108 Z2462 108),(R Z6061 u98 98),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3264,Z6929,Z3264,Z3264⟩⟩,⟨⟨Z920,Z4476,Z920,Z920⟩,⟨Z1787,Z5331,Z1787,Z1787⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z6449 u94 94),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,⟨Z3433,(R Z7333 u98 98),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3708,(R (R Z7644 u98 98) u104 104),(R Z166 u8 8)⟩,⟨(R u71 Z1184 71),(R (R Z4764 u8 8) u56 56),(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R Z2194 u44 44),(R Z5604 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2935 121),(R Z6594 u99 99),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u74 Z497 74),Z3891,(R Z7756 u98 98),(R u74 Z497 74)⟩,⟨(R u91 Z1382 91),(R Z4897 u8 8),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2369,Z5874,Z2369,Z2369⟩,⟨Z3155,(R Z6821 u104 104),Z3155,Z3155⟩⟩,⟨⟨(R u74 Z702 74),(R Z4256 u22 22),(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u27 Z1564 27),Z5155,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u52 Z2544 52),Z6089,(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3294,(R Z6974 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u27 Z941 27),(R Z4540 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z5376,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z6474,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩,⟨Z3491,(R Z7356 u98 98),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3564,(R Z7502 u98 98),(R u1 Z16 1)⟩,⟨(R u52 Z1007 52),Z4616,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5433 u22 22),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2806,(R Z6512 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3763,Z7679,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨Z1237,(R (R Z4810 u8 8) u22 22),Z1237,Z1237⟩,⟨(R u108 Z2267 108),(R Z5734 u56 56),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2973 121),Z6654,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4044 u8 8),(R Z7794 u99 99),(R u91 Z554 91)⟩,⟨(R u27 Z1403 27),Z5070,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2404,(R Z6000 u104 104),Z2404,Z2404⟩,⟨Z3192,(R (R Z6848 u99 99) u104 104),Z3192,Z3192⟩⟩,⟨⟨(R u16 Z789 16),(R Z4348 u22 22),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1621,(R Z5187 u56 56),Z1621,Z1621⟩,⟨(R u52 Z2595 52),(R Z6260 u99 99),(R u52 Z2595 52),(R u52 Z2595 52)⟩,⟨Z3314,(R Z7000 u98 98),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3603,(R (R Z7523 u98 98) u104 104),(R u1 Z38 1)⟩,⟨(R Z1041 u116 116),(R Z4680 u56 56),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z5467 u22 22),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨Z2853,(R (R Z6538 u98 98) u104 104),Z2853,Z2853⟩⟩,⟨⟨(R u71 Z335 71),Z3825,(R (R Z7703 u94 94) u99 99),(R u71 Z335 71)⟩,⟨Z1253,(R Z4853 u8 8),Z1253,Z1253⟩,⟨(R u37 Z2294 37),Z5776,(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R Z6723 u104 104),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨Z618,Z4120,Z7846,Z618⟩,⟨(R u21 Z1461 21),(R Z5092 u22 22),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2435,Z6040,Z2435,Z2435⟩,⟨Z3239,Z6876,Z3239,Z3239⟩⟩,⟨⟨Z883,Z4428,Z883,Z883⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5308 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u52 Z2656 52),(R Z6369 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3355,Z7028,Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z113 u7 7),Z3663,Z7554,(R Z113 u7 7)⟩,⟨(R Z1147 u94 94),(R Z4746 u8 8),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R (R Z2143 u10 10) u44 44),(R Z5506 u22 22),(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u57 Z2915 57),(R (R Z6569 u99 99) u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z429 u10 10),Z3873,(R (R (R Z7733 u98 98) u99 99) u104 104),(R Z429 u10 10)⟩,⟨(R Z1355 u94 94),(R Z4883 u8 8),(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2345,(R Z5848 u56 56),Z2345,Z2345⟩,⟨(R u57 Z3118 57),Z6794,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4196 u22 22),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1516,Z5138,Z1516,Z1516⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z6066 u99 99),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩,⟨Z3270,(R Z6948 u94 94),Z3270,Z3270⟩⟩,⟨⟨Z924,Z4492,Z924,Z924⟩,⟨Z1819,Z5338,Z1819,Z1819⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z6454 u98 98),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,⟨Z3443,Z7340,Z3443,Z3443⟩⟩⟩,⟨⟨⟨Z175,Z3716,(R Z7650 u98 98),Z175⟩,⟨Z1201,(R Z4778 u8 8),Z1201,Z1201⟩,⟨(R Z2222 u99 99),Z5656,(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 Z2940 121),(R Z6605 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R u74 Z504 74),(R Z3988 u8 8),(R Z7761 u98 98),(R u74 Z504 74)⟩,⟨(R u91 Z1387 91),Z4934,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2376,Z5946,Z2376,Z2376⟩,⟨Z3166,Z6828,Z3166,Z3166⟩⟩,⟨⟨(R (R Z721 u80 80) u94 94),Z4280,(R (R Z721 u80 80) u94 94),(R (R Z721 u80 80) u94 94)⟩,⟨(R u27 Z1571 27),Z5162,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2553 52),Z6093,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3298,Z6980,Z3298,Z3298⟩⟩,⟨⟨(R u91 Z967 91),Z4556,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),Z5380,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2790,Z6488,Z2790,Z2790⟩,⟨Z3515,(R Z7361 u98 98),Z3515,Z3515⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3570,Z7507,(R u65 Z21 65)⟩,⟨Z1016,Z4632,Z1016,Z1016⟩,⟨(R u37 Z1961 37),(R Z5444 u22 22),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R Z2829 u56 56),(R Z6522 u94 94),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z287,Z3795,Z7687,Z287⟩,⟨Z1241,(R Z4827 u8 8),Z1241,Z1241⟩,⟨(R u108 Z2271 108),(R Z5739 u56 56),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2977 121),Z6666,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z560,Z4060,(R Z7805 u104 104),Z560⟩,⟨(R u91 Z1423 91),Z5078,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2414,Z6009,Z2414,Z2414⟩,⟨Z3201,(R Z6854 u99 99),Z3201,Z3201⟩⟩,⟨⟨(R u16 (R Z798 u8 8) 16),(R Z4364 u22 22),(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u16 Z1626 16),Z5192,(R u16 Z1626 16),(R u16 Z1626 16)⟩,⟨(R u52 Z2604 52),Z6270,(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3319,(R Z7006 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3620,(R (R Z7531 u99 99) u104 104),(R u1 Z45 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4696 u56 56),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u121 Z2093 121),(R Z5471 u22 22),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2857,(R Z6547 u98 98),Z2857,Z2857⟩⟩,⟨⟨(R u71 (R Z348 u69 69) 71),Z3837,(R (R Z7709 u94 94) u104 104),(R u71 (R Z348 u69 69) 71)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z4857 u8 8),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2310 101),Z5780,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u52 Z3070 52),Z6729,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R Z640 u5 5),Z4144,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R (R Z1494 u85 85) u94 94),(R Z5099 u22 22),(R (R Z1494 u85 85) u94 94),(R (R Z1494 u85 85) u94 94)⟩,⟨Z2443,Z6048,Z2443,Z2443⟩,⟨Z3246,Z6918,Z3246,Z3246⟩⟩,⟨⟨(R Z906 u22 22),Z4444,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1726,(R Z5317 u22 22),Z1726,Z1726⟩,⟨(R u52 Z2663 52),Z6378,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3373,Z7036,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3670,Z7559,(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1152 21),(R (R Z4753 u8 8) u22 22),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2155 108),(R Z5538 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u57 Z2925 57),(R Z6580 u99 99),(R u57 Z2925 57),(R u57 Z2925 57)⟩⟩,⟨⟨(R u65 Z447 65),Z3879,(R (R Z7739 u98 98) u99 99),(R u65 Z447 65)⟩,⟨(R u27 Z1368 27),(R Z4887 u8 8),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2354 u38 38),Z5852,(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨(R u121 Z3136 121),(R Z6798 u104 104),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u16 Z675 16),Z4220,(R u16 Z675 16),(R u16 Z675 16)⟩,⟨Z1523,Z5146,Z1523,Z1523⟩,⟨Z2511,(R Z6071 u104 104),Z2511,Z2511⟩,⟨Z3277,Z6953,Z3277,Z3277⟩⟩,⟨⟨Z929,Z4508,Z929,Z929⟩,⟨Z1825,(R Z5348 u56 56),Z1825,Z1825⟩,⟨(R u101 Z2734 101),(R Z6460 u99 99),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3449,(R (R Z7344 u94 94) u99 99),Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z184,Z3724,(R Z7655 u99 99),Z184⟩,⟨(R (R (R Z1225 u8 8) u22 22) u56 56),(R Z4789 u8 8),(R (R (R Z1225 u8 8) u22 22) u56 56),(R (R (R Z1225 u8 8) u22 22) u56 56)⟩,⟨(R u108 Z2255 108),Z5669,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u121 Z2945 121),(R Z6611 u104 104),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u74 Z509 74),(R Z4004 u8 8),(R (R Z7770 u99 99) u104 104),(R u74 Z509 74)⟩,⟨(R u91 Z1391 91),Z4988,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2380,Z5974,Z2380,Z2380⟩,⟨Z3172,(R Z6833 u94 94),Z3172,Z3172⟩⟩,⟨⟨(R u16 Z734 16),Z4296,(R u16 Z734 16),(R u16 Z734 16)⟩,⟨(R u91 Z1585 91),Z5171,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2560,Z6098,Z2560,Z2560⟩,⟨Z3302,(R (R Z6984 u94 94) u104 104),Z3302,Z3302⟩⟩,⟨⟨(R u91 Z977 91),Z4572,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1891 101),Z5402,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2794,Z6492,Z2794,Z2794⟩,⟨Z3522,(R Z7367 u99 99),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3578,(R (R Z7512 u94 94) u98 98),(R u65 Z26 65)⟩,⟨Z1027,Z4648,Z1027,Z1027⟩,⟨(R u101 Z1998 101),(R Z5454 u22 22),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2837,(R Z6526 u94 94),Z2837,Z2837⟩⟩,⟨⟨(R Z295 u69 69),Z3813,(R (R Z7692 u94 94) u98 98),(R Z295 u69 69)⟩,⟨Z1245,(R Z4838 u8 8),Z1245,Z1245⟩,⟨(R u108 Z2275 108),Z5760,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z2981 121),Z6682,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4088,(R Z7810 u104 104),(R (R Z589 u10 10) u44 44)⟩,⟨(R u91 Z1427 91),Z5082,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2424,Z6019,Z2424,Z2424⟩,⟨(R Z3208 u94 94),(R Z6860 u104 104),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z4384,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z5218 u22 22) u56 56),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,⟨(R Z2642 u116 116),Z6286,(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3331,(R Z7011 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3637,(R Z7537 u99 99),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1134,(R Z4712 u56 56),Z1134,Z1134⟩,⟨Z2112,(R Z5491 u22 22),Z2112,Z2112⟩,⟨Z2894,(R Z6558 u98 98),Z2894,Z2894⟩⟩,⟨⟨(R u71 Z380 71),Z3858,(R Z7720 u94 94),(R u71 Z380 71)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z4863 u8 8),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2317 101),(R Z5785 u56 56),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u108 Z3097 108),(R Z6768 u94 94),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨Z647,Z4164,Z647,Z647⟩,⟨Z1501,Z5116,Z1501,Z1501⟩,⟨(R u16 Z2450 16),Z6056,(R u16 Z2450 16),(R u16 Z2450 16)⟩,⟨Z3259,(R Z6923 u99 99),Z3259,Z3259⟩⟩,⟨⟨Z913,Z4460,Z913,Z913⟩,⟨(R Z1737 u38 38),Z5327,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R (R u52 Z2672 52) u56 56),Z6392,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,⟨Z3380,(R Z7311 u99 99),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z150,Z3692,(R (R Z7635 u94 94) u104 104),Z150⟩,⟨(R u71 Z1180 71),(R Z4758 u8 8),(R u71 Z1180 71),(R u71 Z1180 71)⟩,⟨Z2170,Z5587,Z2170,Z2170⟩,⟨(R u121 Z2931 121),(R Z6590 u99 99),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u74 Z491 74),Z3883,(R (R Z7745 u98 98) u104 104),(R u74 Z491 74)⟩,⟨(R u91 Z1378 91),(R Z4892 u8 8),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2361,(R Z5863 u56 56),Z2361,Z2361⟩,⟨(R u121 Z3143 121),Z6804,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u16 Z685 16),Z4236,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨(R u27 Z1554 27),Z5151,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u121 Z2525 121),Z6079,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨(R Z3290 u56 56),Z6958,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z933,Z4524,Z933,Z933⟩,⟨(R u52 Z1834 52),Z5363,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2758,Z6469,Z2758,Z2758⟩,⟨Z3472,(R Z7351 u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨Z188,Z3746,(R Z7661 u104 104),Z188⟩,⟨Z1229,(R Z4796 u8 8),Z1229,Z1229⟩,⟨(R u108 Z2259 108),Z5691,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z2949 57),(R Z6619 u104 104),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),(R Z4016 u8 8),(R (R Z7775 u99 99) u104 104),(R u27 Z522 27)⟩,⟨(R u27 Z1395 27),(R Z5047 u56 56),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2388,(R Z5985 u94 94),Z2388,Z2388⟩,⟨Z3179,(R Z6838 u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u71 Z768 71),Z4312,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R u91 Z1592 91),Z5176,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2585,Z6245,Z2585,Z2585⟩,⟨Z3306,(R Z6990 u94 94),Z3306,Z3306⟩⟩,⟨⟨Z985,Z4587,Z985,Z985⟩,⟨(R u101 Z1896 101),(R Z5408 u56 56),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2798,(R (R Z6497 u94 94) u99 99),Z2798,Z2798⟩,⟨Z3539,(R Z7372 u104 104),Z3539,Z3539⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42163 ok42163)
