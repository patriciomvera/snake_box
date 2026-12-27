import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s28734 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309929) (lf 57349) (lf 57349)) (node (lf 3288670217) (lf 1116991673299042356) (lf 3288670217) (lf 3288670217)) (node (lf 1053962173398220994) (lf 1144046261780856928) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 111830139851395718072385586) (lf 87970459942926) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 1206980094170578948) (lf 963877532842246168) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 1369129474381414440) (lf 9298122867041077215256) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950489) (lf 2023504) (lf 16711950489) (lf 16711950489)) (node (lf 17114816747) (lf 122057602613296) (lf 17114816747) (lf 17114816747))) (node (node (lf 12416458905) (lf 954870335063883822) (lf 12416458905) (lf 12416458905)) (node (lf 8120639513) (lf 9297969747952281223198) (lf 8120639513) (lf 8120639513)) (node (lf 70925010329693) (lf 135805658841168) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304358772929) (lf 999887084515360800) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 35736342749213) (lf 1135024766928781398) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325167) (lf 9150611975841031946284) (lf 17114325167) (lf 17114325167)) (node (lf 1621361843262521384) (lf 8707863076682223829000) (lf 1621361843262521384) (lf 1621361843262521384)) (node (lf 3211569) (lf 1071977664975962192) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1335443) (lf 3408249) (lf 1335443) (lf 1335443)) (node (lf 128654538801314) (lf 1117009265485086804) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972559) (lf 98415418048520) (lf 14966972559) (lf 14966972559)) (node (lf 9224480056518695862450) (lf 9445453619753585475598) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 9961593105864873598986) (lf 963877533110681628) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 132503030800529) (lf 9297933718055750565916) (lf 132503030800529) (lf 132503030800529)) (node (lf 16846135515) (lf 98416626106394) (lf 16846135515) (lf 16846135515)) (node (lf 16980599021) (lf 17180917830) (lf 16980599021) (lf 16980599021))) (node (node (lf 981886983818403986) (lf 1116999922052169780) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 1564859) (lf 6862999535715749363752) (lf 1564859) (lf 1564859)) (node (lf 15101321377) (lf 78074452492296) (lf 15101321377) (lf 15101321377)) (node (lf 9482761497348356702400) (lf 96762392526896) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 123705863954585) (lf 1144040762276560998) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953526433) (lf 8264979113515059462196) (lf 12953526433) (lf 12953526433)) (node (lf 1639378441399517284) (lf 96766418878476) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3506491))) (node (node (node (lf 4764852231) (lf 3506559) (lf 4764852231) (lf 4764852231)) (node (lf 15906250925) (lf 1144040758854008934) (lf 15906250925) (lf 15906250925)) (node (lf 12544308438262509879364) (lf 1112511163147206668) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16980549861) (lf 999877188910628878) (lf 16980549861) (lf 16980549861))) (node (node (lf 97317584773261) (lf 1026927928028200990) (lf 97317584773261) (lf 97317584773261)) (node (lf 1482805) (lf 9371846795140289593372) (lf 1482805) (lf 1482805)) (node (lf 139103322218653) (lf 98418102501424) (lf 139103322218653) (lf 139103322218653)) (node (lf 115457138711704186634616894) (lf 792718201376342042) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 121506840682637) (lf 963877535526600768) (lf 121506840682637) (lf 121506840682637)) (node (lf 16980123829) (lf 8412616109902717845544) (lf 16980123829) (lf 16980123829)) (node (lf 7315693667) (lf 140746616209416) (lf 7315693667) (lf 7315693667)) (node (lf 3260685) (lf 122052099489860) (lf 3260685) (lf 3260685))) (node (node (lf 8265006124671624773776) (lf 1116978479159509020) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 11953940565910645915652) (lf 8486511182484352008250) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 9298240007367613317292) (lf 8191075021639542636556) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3293511))) (node (node (node (lf 110511187370117) (lf 125357412974692) (lf 110511187370117) (lf 110511187370117)) (node (lf 131403519221903) (lf 1080950782188306456) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711868629) (lf 1062947927880466446) (lf 16711868629) (lf 16711868629)) (node (lf 8658034805) (lf 122056126218266) (lf 8658034805) (lf 8658034805))) (node (node (lf 14429642899) (lf 131954482937896) (lf 14429642899) (lf 14429642899)) (node (lf 1564823) (lf 9298275991627431346204) (lf 1564823) (lf 1564823)) (node (lf 140202833862871) (lf 5369282611) (lf 140202833862871) (lf 140202833862871)) (node (lf 70927023808609) (lf 990876586591518746) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 88521357582479) (lf 1144024264971190283) (lf 88521357582479) (lf 88521357582479)) (node (lf 4362592287) (lf 1144046258022760488) (lf 4362592287) (lf 4362592287)) (node (lf 135255904018658) (lf 1062924286098440200) (lf 135255904018658) (lf 135255904018658)) (node (lf 3277083) (lf 120952453726278) (lf 3277083) (lf 3277083))) (node (node (lf 10773348927599370633220) (lf 1008898685172187176) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1646728) (lf 9371972920119112007752) (lf 1646728) (lf 1646728)) (node (lf 9372026984762365821102) (lf 999876089399001100) (lf 9372026984762365821102) (lf 9372026984762365821102)) (lf 3424599)))) (node (node (node (node (lf 155655) (lf 3244397) (lf 155655) (lf 155655)) (node (lf 3288670217) (lf 1116994971833925690) (lf 3288670217) (lf 3288670217)) (node (lf 1695823) (lf 1117024664285020260) (lf 1695823) (lf 1695823)) (node (lf 2007251) (lf 9530114062) (lf 2007251) (lf 2007251))) (node (node (lf 95118293082253) (lf 131954482806808) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524493969) (lf 6862900449926877265948) (lf 97318524493969) (lf 97318524493969)) (node (lf 1117015867253227672) (lf 16577691740) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 2072701) (lf 573508) (lf 2072701) (lf 2072701))) (node (node (lf 32437673631771) (lf 131954482987054) (lf 32437673631771) (lf 32437673631771)) (node (lf 16711622837) (lf 8486340030305348829214) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329633) (lf 1112511168515915868) (lf 70925010329633) (lf 70925010329633)) (node (lf 141304224686305) (lf 8191345248612301635616) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 53330676293663) (lf 131956429316192) (lf 53330676293663) (lf 53330676293663)) (node (lf 11806208975238511067168) (lf 9298276000423524368428) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 7449960547) (lf 9445795890026731372552) (lf 7449960547) (lf 7449960547)) (node (lf 3424565) (lf 1071986461069115472) (lf 3424565) (lf 3424565)))) (node (node (node (lf 1089541) (lf 3539321) (lf 1089541) (lf 1089541)) (node (lf 1417261) (lf 1026938372449140822) (lf 1417261) (lf 1417261)) (node (lf 184723389923400) (lf 806222408020246540) (lf 184723389923400) (lf 184723389923400)) (node (lf 8121131093) (lf 8117360104038119899150) (lf 8121131093) (lf 8121131093))) (node (node (lf 927828394321764486) (lf 131954482839580) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 8855234388183685070992) (lf 6862999529118679597084) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 14967070875) (lf 1112511164086730778) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 15972810832) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 51129505521691) (lf 900827140340645946) (lf 51129505521691) (lf 51129505521691)) (node (lf 16845856923) (lf 8264979106917989695528) (lf 16845856923) (lf 16845856923)) (node (lf 141302345474209) (lf 8117206978352254140424) (lf 141302345474209) (lf 141302345474209)) (node (lf 3318163) (lf 990888681219424304) (lf 3318163) (lf 3318163))) (node (node (lf 88521223381137) (lf 1135043458626453624) (lf 88521223381137) (lf 88521223381137)) (node (lf 17248559265) (lf 9297996781644673400884) (lf 17248559265) (lf 17248559265)) (node (lf 139104127639781) (lf 120955675049996) (lf 139104127639781) (lf 139104127639781)) (lf 3440961))) (node (node (node (lf 11208302727) (lf 107212585435160) (lf 11208302727) (lf 11208302727)) (node (lf 26941189316623) (lf 1135043455203901560) (lf 26941189316623) (lf 26941189316623)) (node (lf 14832804051) (lf 9529876494) (lf 14832804051) (lf 14832804051)) (node (lf 16443547829) (lf 1071934784022380558) (lf 16443547829) (lf 16443547829))) (node (node (lf 792721505079378060) (lf 1135014319085289502) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 466967) (lf 8486511165991677591580) (lf 466967) (lf 466967)) (node (lf 8265136760400524181660) (lf 12013060164) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 141304358887647) (lf 8191147086930162090010) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1302559) (lf 131954483134528) (lf 1302559) (lf 1302559)) (node (lf 12148121757) (lf 9298059825442386935848) (lf 12148121757) (lf 12148121757)) (node (lf 827461) (lf 8117261021547782684680) (lf 827461) (lf 827461)) (node (lf 3211535) (lf 120952453726276) (lf 3211535) (lf 3211535))) (node (node (lf 1368227) (lf 774706006990356510) (lf 1368227) (lf 1368227)) (node (lf 98531217821735768159698950) (lf 9371846814931498893376) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13503516619794991923246) (lf 792710504929165324) (lf 13503516619794991923246) (lf 13503516619794991923246)) (lf 3178833))) (node (node (node (lf 110512261177481) (lf 16107724944) (lf 110512261177481) (lf 110512261177481)) (node (lf 16040583343) (lf 6862999526919656341528) (lf 16040583343) (lf 16040583343)) (node (lf 15101255833) (lf 16577151002) (lf 15101255833) (lf 15101255833)) (node (lf 16712114361) (lf 10737975328) (lf 16712114361) (lf 16712114361))) (node (node (lf 1253401) (lf 878300894926897196) (lf 1253401) (lf 1253401)) (node (lf 2023575) (lf 6862945487022662680606) (lf 2023575) (lf 2023575)) (node (lf 140202699612375) (lf 135804584968262) (lf 140202699612375) (lf 140202699612375)) (node (lf 70926889590849) (lf 9445723842328297963546) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 122608365609119) (lf 1008922877850550356) (lf 122608365609119) (lf 122608365609119)) (node (lf 8523341883) (lf 9150449846254446313516) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 990866690986786824) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440927) (lf 140746078945350) (lf 3440927) (lf 3440927))) (node (node (lf 6912598055) (lf 1144006673993547816) (lf 6912598055) (lf 6912598055)) (node (lf 876635) (lf 1117024662405972040) (lf 876635) (lf 876635)) (node (lf 132507192107185) (lf 990868890010124300) (lf 132507192107185) (lf 132507192107185)) (lf 3277149)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3309935) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 101166882300070) (lf 1026930675867746376) (lf 101166882300070) (lf 101166882300070)) (node (lf 5436465167) (lf 1144050660901109880) (lf 5436465167) (lf 5436465167)) (node (lf 2023635) (lf 130851414065166) (lf 2023635) (lf 2023635))) (node (node (lf 918820095555379332) (lf 878288799225069596) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 132503030849681) (lf 6862945485923151052828) (lf 132503030849681) (lf 132503030849681)) (node (lf 1794139) (lf 15972810803) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 15838576708) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 85232590957989897477251082) (lf 878307492533633076) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12416524441) (lf 9371846796239801221150) (lf 12416524441) (lf 12416524441)) (node (lf 70925010214945) (lf 1071978764487606323) (lf 70925010214945) (lf 70925010214945)) (node (lf 141303956250817) (lf 9445795903220870905888) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 53330676293657) (lf 1035953271707844708) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268019740704) (lf 8412553062806469427246) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 15906726115) (lf 639588117598289932) (lf 15906726115) (lf 15906726115)) (node (lf 3408183) (lf 8781650099156684619868) (lf 3408183) (lf 3408183)))) (node (node (node (lf 106501) (lf 3391869) (lf 106501) (lf 106501)) (node (lf 7315234829) (lf 1135030261064368224) (lf 7315234829) (lf 7315234829)) (node (lf 6107619411) (lf 806232303625043980) (lf 6107619411) (lf 6107619411)) (node (lf 8389566517) (lf 78070023749646) (lf 8389566517) (lf 8389566517))) (node (node (lf 79724190736521) (lf 878294296917508126) (lf 79724190736521) (lf 79724190736521)) (node (lf 434227) (lf 9150395794262824747036) (lf 434227) (lf 434227)) (node (lf 68725987057749) (lf 87966299349024) (lf 68725987057749) (lf 68725987057749)) (node (lf 16980549869) (lf 130856648556636) (lf 16980549869) (lf 16980549869))) (node (node (lf 1279072873855819788) (lf 1026927929907249210) (lf 1279072873855819788) (lf 1279072873855819788)) (node (lf 16980123835) (lf 9297996775047603634216) (lf 16980123835) (lf 16980123835)) (node (lf 7181475939) (lf 96766150443016) (lf 7181475939) (lf 7181475939)) (node (lf 3383707) (lf 8191345257408394657840) (lf 3383707) (lf 3383707))) (node (node (lf 123705863938193) (lf 756690508969213980) (lf 123705863938193) (lf 123705863938193)) (node (lf 1597507) (lf 1080987067951611956) (lf 1597507) (lf 1597507)) (node (lf 132507057627309) (lf 140746884644876) (lf 132507057627309) (lf 132507057627309)) (lf 3195205))) (node (node (node (lf 40134926082057) (lf 107214061830190) (lf 40134926082057) (lf 40134926082057)) (node (lf 11142328850567662002214) (lf 6420169582758764707864) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232641372183) (lf 806241099852414990) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040503) (lf 8781650056275731136526) (lf 1040503) (lf 1040503))) (node (node (lf 2080579607) (lf 878304193193394216) (lf 2080579607) (lf 2080579607)) (node (lf 1564857) (lf 8486529180390187106332) (lf 1564857) (lf 1564857)) (node (lf 9298167940976408625308) (lf 7986610244) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9445881521099734106302) (lf 990876586591420442) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 34636831121423) (lf 954873085252239432) (lf 34636831121423) (lf 34636831121423)) (node (lf 864793395117523100) (lf 9371954888128416448552) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 15839568098) (lf 792708305905909768) (lf 15839568098) (lf 15839568098)) (node (lf 3326223) (lf 140746078945348) (lf 3326223) (lf 3326223))) (node (node (lf 6778429481) (lf 1008893187614048286) (lf 6778429481) (lf 6778429481)) (node (lf 40136939708425) (lf 1135039060378615872) (lf 40136939708425) (lf 40136939708425)) (node (lf 132507192058031) (lf 76970512121868) (lf 132507192058031) (lf 132507192058031)) (lf 3342673))) (node (node (node (lf 7379454313395251101828) (lf 878287699444989976) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 8781505959783715618958) (lf 7822257240352062128152) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101239497) (lf 12013928496) (lf 15101239497) (lf 15101239497)) (node (lf 8523849851) (lf 122056528871456) (lf 8523849851) (lf 8523849851))) (node (node (lf 1261038683667218440) (lf 963877534184423468) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 3825639465) (lf 8412490003615593103390) (lf 3825639465) (lf 3825639465)) (node (lf 9371954918371161194702) (lf 140754065293382) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002353) (lf 87966299488288) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 7010483411371519295630) (lf 1117009268907638868) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575611) (lf 8265096202707324796972) (lf 12953575611) (lf 12953575611)) (node (lf 8121016393) (lf 990866690986868744) (lf 8121016393) (lf 8121016393)) (node (lf 3277089) (lf 1153042459476590662) (lf 3277089) (lf 3277089))) (node (node (lf 15503532199) (lf 963864887921655852) (lf 15503532199) (lf 15503532199)) (node (lf 1794253) (lf 1080989269122383956) (lf 1794253) (lf 1794253)) (node (lf 1153054011731837104) (lf 1152998479011381260) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3277151)))) (node (node (node (node (lf 1597573) (lf 3506547) (lf 1597573) (lf 1597573)) (node (lf 101166882300040) (lf 1135017066924834888) (lf 101166882300040) (lf 101166882300040)) (node (lf 7449862223) (lf 693629112828510216) (lf 7449862223) (lf 7449862223)) (node (lf 2056371) (lf 693632412638461966) (lf 2056371) (lf 2056371))) (node (node (lf 1171471) (lf 878304192388087836) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 1080956280014962716) (lf 132504104607917) (lf 132504104607917)) (node (lf 6107586587) (lf 17181892736) (lf 6107586587) (lf 6107586587)) (node (lf 14020102025498824900700) (lf 14764703814) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 102815008776339) (lf 1008913530995081268) (lf 102815008776339) (lf 102815008776339)) (node (lf 1531963) (lf 7379472340983537303592) (lf 1531963) (lf 1531963)) (node (lf 15101321437) (lf 76974940848136) (lf 15101321437) (lf 15101321437)) (node (lf 9482770506747171700928) (lf 990888681219326000) (lf 9482770506747171700928) (lf 9482770506747171700928))) (node (node (lf 106113677910173) (lf 1144039662764933220) (lf 106113677910173) (lf 106113677910173)) (node (lf 17248559295) (lf 1144046258425413678) (lf 17248559295) (lf 17248559295)) (node (lf 1925347) (lf 8781289767206029213708) (lf 1925347) (lf 1925347)) (lf 3359035))) (node (node (node (lf 1105927) (lf 3359103) (lf 1105927) (lf 1105927)) (node (lf 1417357) (lf 1117018061578109028) (lf 1417357) (lf 1417357)) (node (lf 14698569875) (lf 98415686582284) (lf 14698569875) (lf 14698569875)) (node (lf 16980582645) (lf 1071934784022282254) (lf 16980582645) (lf 16980582645))) (node (node (lf 97316511015049) (lf 900827138461597726) (lf 97316511015049) (lf 97316511015049)) (node (lf 1482931) (lf 9297996768450533867548) (lf 1482931) (lf 1482931)) (node (lf 12839366271999406669852) (lf 1071944679626792992) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2089087) (lf 140752387571806) (lf 2089087) (lf 2089087))) (node (node (lf 10537361549) (lf 1135014320964337722) (lf 10537361549) (lf 10537361549)) (node (lf 16980074669) (lf 9150449844055423057960) (lf 16980074669) (lf 16980074669)) (node (lf 15504007331) (lf 120955406614536) (lf 15504007331) (lf 15504007331)) (node (lf 3326217) (lf 8781650074967428808752) (lf 3326217) (lf 3326217))) (node (node (lf 123708011454609) (lf 900805697045331996) (lf 123708011454609) (lf 123708011454609)) (node (lf 1859779) (lf 8412616119798322495546) (lf 1859779) (lf 1859779)) (node (lf 9298240007368016167084) (lf 720652910756888588) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3342661))) (node (node (node (lf 84122371432583) (lf 109964250185800) (lf 84122371432583) (lf 84122371432583)) (node (lf 11879702671) (lf 8486204919017992585240) (lf 11879702671) (lf 11879702671)) (node (lf 14967038103) (lf 78070694699022) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 10335322138) (lf 2089207) (lf 2089207))) (node (node (lf 10671562903) (lf 963877533915988008) (lf 10671562903) (lf 10671562903)) (node (lf 1564851) (lf 9150620974244193681436) (lf 1564851) (lf 1564851)) (node (lf 69825498701855) (lf 135804584968260) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 1153006175592677402) (lf 2105473) (lf 2105473))) (node (node (lf 86441664369572614550765582) (lf 1035937878545055816) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1135009372759752860) (lf 1080990365681238056) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 1892455) (lf 74771488866312) (lf 1892455) (lf 1892455)) (node (lf 3490073) (lf 1071978764487606340) (lf 3490073) (lf 3490073))) (node (node (lf 10773348927599370633250) (lf 1134993977180651550) (lf 10773348927599370633250) (lf 10773348927599370633250)) (node (lf 5436416069) (lf 9371954905720602493000) (lf 5436416069) (lf 5436416069)) (node (lf 140203773452463) (lf 1071933684510654476) (lf 140203773452463) (lf 140203773452463)) (lf 3490133))) (node (node (node (lf 106507) (lf 878304192119652376) (lf 106507) (lf 106507)) (node (lf 35737416605737) (lf 9150422813661565763608) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295834777) (lf 573491) (lf 14295834777) (lf 14295834777)) (node (lf 17114833147) (lf 11811717168) (lf 17114833147) (lf 17114833147))) (node (node (lf 10805780631) (lf 1116999921515298860) (lf 10805780631) (lf 10805780631)) (node (lf 4362543129) (lf 7895990176750040891422) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918370892693662) (lf 135804584968272) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358969569) (lf 87966299504672) (lf 141304358969569) (lf 141304358969569))) (node (node (lf 8191210140627843072142) (lf 1026938375871692886) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325103) (lf 9298167914032467279916) (lf 12819325103) (lf 12819325103)) (node (lf 8120999977) (lf 8191345235418162102280) (lf 8120999977) (lf 8120999977)) (node (lf 3408175) (lf 1153051255569743942) (lf 3408175) (lf 3408175))) (node (node (lf 15503581351) (lf 1135001673762045996) (lf 15503581351) (lf 15503581351)) (node (lf 1925327) (lf 9298185957018279116896) (lf 1925327) (lf 1925327)) (node (lf 140753663525040) (lf 8781650055176219508748) (lf 140753663525040) (lf 140753663525040)) (lf 3490145))))) (node (node (node (node (node (lf 155653) (lf 3391851) (lf 155653) (lf 155653)) (node (lf 401449) (lf 954865385248292922) (lf 401449) (lf 401449)) (node (lf 15906611405) (lf 9372063005305799114848) (lf 15906611405) (lf 15906611405)) (node (lf 2023669) (lf 96766553096206) (lf 2023669) (lf 2023669))) (node (node (lf 1206988890263601156) (lf 1008913529116033048) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 97318524526761) (lf 8412724187497681911832) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711753881) (lf 14764703795) (lf 16711753881) (lf 16711753881)) (node (lf 17114816731) (lf 129754184122416) (lf 17114816731) (lf 17114816731))) (node (node (lf 12416393353) (lf 1008913530592428078) (lf 12416393353) (lf 12416393353)) (node (lf 12953526453) (lf 7379535385880762466334) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051105) (lf 140746078945331) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224751857) (lf 1062937480238071840) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 53328528793629) (lf 1144031966183538774) (lf 53328528793629) (lf 53328528793629)) (node (lf 17114325151) (lf 9371972904725949218860) (lf 17114325151) (lf 17114325151)) (node (lf 1925227) (lf 8781650052977196253192) (lf 1925227) (lf 1925227)) (node (lf 3309873) (lf 1153042459476590672) (lf 3309873) (lf 3309873)))) (node (node (node (lf 1597587) (lf 3424633) (lf 1597587) (lf 1597587)) (node (lf 128655344124076) (lf 1135023663994601556) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714383) (lf 98415418064904) (lf 16040714383) (lf 16040714383)) (node (lf 2007157) (lf 792711604306575374) (lf 2007157) (lf 2007157))) (node (node (lf 96217938927759) (lf 1008913529384468508) (lf 96217938927759) (lf 96217938927759)) (node (lf 132504104607889) (lf 6641611578635998052380) (lf 132504104607889) (lf 132504104607889)) (node (lf 14832853147) (lf 135800021450778) (lf 14832853147) (lf 14832853147)) (node (lf 16980599005) (lf 14764703824) (lf 16980599005) (lf 16980599005))) (node (node (lf 981886983952621714) (lf 1135014320561684532) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 12819325083) (lf 7084360464600666636328) (lf 12819325083) (lf 12819325083)) (node (lf 141302345490593) (lf 5682236760618164142088) (lf 141302345490593) (lf 141302345490593)) (node (lf 3162371) (lf 990888681219342384) (lf 3162371) (lf 3162371))) (node (node (lf 106113677910161) (lf 136355549569144) (lf 106113677910161) (lf 106113677910161)) (node (lf 17248559289) (lf 8412553066105004310580) (lf 17248559289) (lf 17248559289)) (node (lf 1639370194860933164) (lf 9395798028) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3350935))) (node (node (node (lf 4764917767) (lf 3539327) (lf 4764917767) (lf 4764917767)) (node (lf 130304007577741) (lf 136355549151352) (lf 130304007577741) (lf 130304007577741)) (node (lf 1531287651155091538) (lf 1071955127001006092) (lf 1531287651155091538) (lf 1531287651155091538)) (node (lf 16980549845) (lf 1071934784022298638) (lf 16980549845) (lf 16980549845))) (node (node (lf 97317584773257) (lf 1035935127282958366) (lf 97317584773257) (lf 97317584773257)) (node (lf 1387172460663054386) (lf 8412670146501176623132) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 139103053717661) (lf 135801497845808) (lf 139103053717661) (lf 139103053717661)) (node (lf 141304358985967) (lf 792718201510559770) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 14832378013) (lf 1008913531800387648) (lf 14832378013) (lf 14832378013)) (node (lf 12953428125) (lf 8486403086197690269736) (lf 12953428125) (lf 12953428125)) (node (lf 7315693637) (lf 6493947543058389352456) (lf 7315693637) (lf 7315693637)) (node (lf 3293453) (lf 129749620408388) (lf 3293453) (lf 3293453))) (node (node (lf 8265006124671624741008) (lf 1134992877669023772) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 56630687899719) (lf 9150593969139103825978) (lf 56630687899719) (lf 56630687899719)) (node (lf 1957999) (lf 8707583855704349605900) (lf 1957999) (lf 1957999)) (lf 3162443))) (node (node (node (lf 110512261111941) (lf 126456924602470) (lf 110512261111941) (lf 110512261111941)) (node (lf 11745419407) (lf 9297870665461944008728) (lf 11745419407) (lf 11745419407)) (node (lf 14430150809) (lf 1071955127135223822) (lf 14430150809) (lf 14430150809)) (node (lf 8658034745) (lf 129752707727386) (lf 8658034745) (lf 8658034745))) (node (node (lf 10671546503) (lf 1116999921246863400) (lf 10671546503) (lf 10671546503)) (node (lf 2023615) (lf 9372062967922403770396) (lf 2023615) (lf 2023615)) (node (lf 123710025162911) (lf 12013142086) (lf 123710025162911) (lf 123710025162911)) (node (lf 70927023808577) (lf 999883785980477466) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 122606352326807) (lf 1144024264971190339) (lf 122606352326807) (lf 122606352326807)) (node (lf 8523358271) (lf 9298275998224501112872) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 1071931485487398920) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3490077) (lf 122052099571782) (lf 3490077) (lf 3490077))) (node (node (lf 1368103) (lf 1026913083681701928) (lf 1368103) (lf 1368103)) (node (lf 745551) (lf 1080990367828721736) (lf 745551) (lf 745551)) (node (lf 9372026984762097385646) (lf 1062926485121712140) (lf 9372026984762097385646) (lf 9372026984762097385646)) (lf 3490135)))) (node (node (node (node (lf 286727) (lf 3309933) (lf 286727) (lf 286727)) (node (lf 97318121824393) (lf 1135009370343440442) (lf 97318121824393) (lf 97318121824393)) (node (lf 5436465223) (lf 1117024664419237990) (lf 5436465223) (lf 5436465223)) (node (lf 2007219) (lf 120955809267726) (lf 2007219) (lf 2007219))) (node (node (lf 112711552868493) (lf 1116999920173121560) (lf 112711552868493) (lf 112711552868493)) (node (lf 132503030849705) (lf 7895918118056491204636) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117010369560772760) (lf 15838576691) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889607277) (lf 655428) (lf 70926889607277) (lf 70926889607277))) (node (node (lf 50031738724379) (lf 1116999921649516590) (lf 50031738724379) (lf 50031738724379)) (node (lf 12953526441) (lf 9150422816960100646942) (lf 12953526441) (lf 12953526441)) (node (lf 70925010313297) (lf 1112518865097424988) (lf 70925010313297) (lf 70925010313297)) (node (lf 141304224686273) (lf 9445723845626832846880) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 35736342732825) (lf 1117015865977405536) (lf 35736342732825) (lf 35736342732825)) (node (lf 11806492703664705568816) (lf 9372062976718496792620) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 8255299691) (lf 9445804897225986129928) (lf 8255299691) (lf 8255299691)) (node (lf 3506485) (lf 1153051255569743952) (lf 3506485) (lf 3506485)))) (node (node (node (lf 872488965) (lf 3187075) (lf 872488965) (lf 872488965)) (node (lf 3288702989) (lf 1144031962760986710) (lf 3288702989) (lf 3288702989)) (node (lf 184724396580942) (lf 12013633548) (lf 184724396580942) (lf 184724396580942)) (node (lf 8121131061) (lf 8191147080333092323342) (lf 8121131061) (lf 8121131061))) (node (node (lf 927837190414786694) (lf 1116999920441557020) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 8855301943827497320592) (lf 8264952078723155656732) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16846119067) (lf 1062947928685772826) (lf 16846119067) (lf 16846119067)) (node (lf 17249050861) (lf 17180917840) (lf 17249050861) (lf 17249050861))) (node (node (lf 51129237069837) (lf 954870335869190202) (lf 51129237069837) (lf 51129237069837)) (node (lf 12953542837) (lf 8412553059507934543912) (lf 12953542837) (lf 12953542837)) (node (lf 17248821409) (lf 8781289765007005958152) (lf 17248821409) (lf 17248821409)) (node (lf 3416479) (lf 999895880608383024) (lf 3416479) (lf 3416479))) (node (node (lf 106113677893785) (lf 1144050657881211000) (lf 106113677893785) (lf 106113677893785)) (node (lf 106115288670369) (lf 8486403092794760036404) (lf 106115288670369) (lf 106115288670369)) (node (lf 139104396091621) (lf 122055186694156) (lf 139104396091621) (lf 139104396091621)) (lf 3522881))) (node (node (node (lf 10134610055) (lf 107212853870620) (lf 10134610055) (lf 10134610055)) (node (lf 34637904994319) (lf 1144050654458658936) (lf 34637904994319) (lf 34637904994319)) (node (lf 16443482325) (lf 12013649934) (lf 16443482325) (lf 16443482325)) (node (lf 16443416757) (lf 1152999578523009038) (lf 16443416757) (lf 16443416757))) (node (node (lf 792721505079378056) (lf 1144021518340046878) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 516119) (lf 9150593952646429409308) (lf 516119) (lf 516119)) (node (lf 9298167940976811344028) (lf 16576462916) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 141304358756543) (lf 8781442897289941483546) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 18144022454287) (lf 1116999922857476160) (lf 18144022454287) (lf 18144022454287)) (node (lf 16980025517) (lf 9371846801737359360040) (lf 16980025517) (lf 16980025517)) (node (lf 7315693637) (lf 720650712538939400) (lf 7315693637) (lf 7315693637)) (node (lf 3244303) (lf 122052099571780) (lf 3244303) (lf 3244303))) (node (node (lf 1859747) (lf 810734804009386014) (lf 1859747) (lf 1859747)) (node (lf 1646665) (lf 8412724209487914467392) (lf 1646665) (lf 1646665)) (node (lf 13503584176538449985582) (lf 792710505600253964) (lf 13503584176538449985582) (lf 13503584176538449985582)) (lf 3211601))) (node (node (node (lf 110512261243017) (lf 136352529252472) (lf 110512261243017) (lf 110512261243017)) (node (lf 16040452239) (lf 1080962876816392216) (lf 16040452239) (lf 16040452239)) (node (lf 16711868617) (lf 10737836064) (lf 16711868617) (lf 16711868617)) (node (lf 17249018041) (lf 10737991712) (lf 17249018041) (lf 17249018041))) (node (node (lf 10330428900450345598984) (lf 878307491996762156) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9076653869361316282518) (lf 7379454321087469649950) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612319) (lf 129754385449030) (lf 140202699612319) (lf 140202699612319)) (node (lf 70926889394241) (lf 8117360113933724549152) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606218076303) (lf 1026937276360065108) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 9298023798844391161900) (lf 4228243487) (lf 4228243487)) (node (lf 8121016421) (lf 999873890375745544) (lf 8121016421) (lf 8121016421)) (node (lf 3490079) (lf 999920069864292422) (lf 3490079) (lf 3490079))) (node (node (lf 11342766243) (lf 837764098355052588) (lf 11342766243) (lf 11342766243)) (node (lf 12175328519692063621130) (lf 1144046260170244168) (lf 12175328519692063621130) (lf 12175328519692063621130)) (node (lf 141303419363505) (lf 999876089399083020) (lf 141303419363505) (lf 141303419363505)) (lf 3342685)))) (node (node (node (node (lf 1106053) (lf 3482023) (lf 1106053) (lf 1106053)) (node (lf 96768366002312) (lf 1035937875122503752) (lf 96768366002312) (lf 96768366002312)) (node (lf 6375989319) (lf 1144052859924365436) (lf 6375989319) (lf 6375989319)) (node (lf 2023603) (lf 140747018862606) (lf 2023603) (lf 2023603))) (node (node (lf 918828891648401540) (lf 878294296783290396) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 97318390276241) (lf 7379454319987958022172) (lf 97318390276241) (lf 97318390276241)) (node (lf 6376104027) (lf 15973376110) (lf 6376104027) (lf 6376104027)) (node (lf 14020102025499227619420) (lf 15972810820) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 85232590957988797898440714) (lf 900827139937992756) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 16711622825) (lf 9298122870339612098590) (lf 16711622825) (lf 16711622825)) (node (lf 12986944728738600452128) (lf 1153057309192093790) (lf 12986944728738600452128) (lf 12986944728738600452128)) (node (lf 141303956119745) (lf 9445804910420125663264) (lf 141303956119745) (lf 141303956119745))) (node (node (lf 10625756967207516225564) (lf 131956697751652) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 11806492703664302850080) (lf 8486340039101441851438) (lf 11806492703664302850080) (lf 11806492703664302850080)) (node (lf 1941739) (lf 639588118269378572) (lf 1941739) (lf 1941739)) (node (lf 3424567) (lf 9445732885811436437596) (lf 3424567) (lf 3424567)))) (node (node (node (lf 4630618117) (lf 3416479) (lf 4630618117) (lf 4630618117)) (node (lf 1450157) (lf 1144037460319125600) (lf 1450157) (lf 1450157)) (node (lf 14698586323) (lf 98415686483980) (lf 14698586323) (lf 14698586323)) (node (lf 7852564565) (lf 78070694838286) (lf 7852564565) (lf 7852564565))) (node (node (lf 88520417992845) (lf 878296495940796446) (lf 88520417992845) (lf 88520417992845)) (node (lf 483379) (lf 7379535384781250838556) (lf 483379) (lf 483379)) (node (lf 53332555767837) (lf 98417028759584) (lf 53332555767837) (lf 53332555767837)) (node (lf 16980549853) (lf 140752253354076) (lf 16980549853) (lf 16980549853))) (node (node (lf 88521223397517) (lf 1035935129162006586) (lf 88521223397517) (lf 88521223397517)) (node (lf 12550840477) (lf 7379562412976084877352) (lf 12550840477) (lf 12550840477)) (node (lf 15504023779) (lf 9127362568) (lf 15504023779) (lf 15504023779)) (node (lf 3178761) (lf 8707854091473201627184) (lf 3178761) (lf 3178761))) (node (node (lf 123708011454621) (lf 774704907478728732) (lf 123708011454621) (lf 123708011454621)) (node (lf 565315) (lf 9298167918430513791028) (lf 565315) (lf 565315)) (node (lf 139104127590605) (lf 693631312992616460) (lf 139104127590605) (lf 139104127590605)) (lf 3227973))) (node (node (node (lf 9740205143286557491204) (lf 107214464483380) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 91277957943850287122137102) (lf 6641530511643681980440) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 12618104422856248672278) (lf 98415820701710) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 9445804900524521013262) (lf 974951) (lf 974951))) (node (node (lf 5838675991) (lf 878307491728326696) (lf 5838675991) (lf 5838675991)) (node (lf 1515687) (lf 1080989265364287516) (lf 1515687) (lf 1515687)) (node (lf 1826911) (lf 16576544836) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 999883785980379162) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 52229017165839) (lf 963880284506996808) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671697354924) (lf 8486529186987256873000) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 16376439010) (lf 792708306576998408) (lf 16376439010) (lf 16376439010)) (node (lf 3375385) (lf 999920069864292420) (lf 3375385) (lf 3375385))) (node (node (lf 6778429485) (lf 1026907586123563038) (lf 6778429485) (lf 6778429485)) (node (lf 5436416071) (lf 1144046259633373248) (lf 5436416071) (lf 5436416071)) (node (lf 140203907735759) (lf 76971183210508) (lf 140203907735759) (lf 140203907735759)) (lf 3375445))) (node (node (node (lf 7379454317793297612932) (lf 878288798956634136) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 7896044216647034552344) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 16577331248) (lf 16711950549) (lf 16711950549)) (node (lf 8389615723) (lf 129753110380576) (lf 8389615723) (lf 8389615723))) (node (node (lf 10330428900450345598984) (lf 1026927928967725100) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 3825639449) (lf 1080958479172468766) (lf 3825639449) (lf 3825639449)) (node (lf 8265145767599913156766) (lf 120952453726259) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002337) (lf 990879885126303776) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 8191075032088930599054) (lf 1135023667417153620) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575599) (lf 9298113870836938735660) (lf 12953575599) (lf 12953575599)) (node (lf 8121016361) (lf 999873890375827464) (lf 8121016361) (lf 8121016361)) (node (lf 3195173) (lf 1062971565098647622) (lf 3195173) (lf 3195173))) (node (node (lf 11745419427) (lf 1008900884195442732) (lf 11745419427) (lf 11745419427)) (node (lf 1925325) (lf 9298185950421209350228) (lf 1925325) (lf 1925325)) (node (lf 132507124990128) (lf 8191345237617185357836) (lf 132507124990128) (lf 132507124990128)) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3539315) (lf 1204359) (lf 1204359)) (node (lf 12550791341) (lf 1144024266179592264) (lf 12550791341) (lf 12550791341)) (node (lf 6375989263) (lf 806229004821676040) (lf 6375989263) (lf 6375989263)) (node (lf 1859795) (lf 693632413309550606) (lf 1859795) (lf 1859795))) (node (node (lf 9961448981879698046982) (lf 878307490923020316) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 132503030833297) (lf 9150341751067296202780) (lf 132503030833297) (lf 132503030833297)) (node (lf 8255135771) (lf 98416626008090) (lf 8255135771) (lf 8255135771)) (node (lf 141304224768237) (lf 14898937926) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 837756402579759250) (lf 1026927929504596020) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1414197357364863026) (lf 8412490009113151242280) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 141302345490653) (lf 630578719320277000) (lf 141302345490653) (lf 141302345490653)) (node (lf 9482770506747171569856) (lf 999895880608284720) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 123705863954589) (lf 131956831969382) (lf 123705863954589) (lf 123705863954589)) (node (lf 106115691323553) (lf 7379535397975390371892) (lf 106115691323553) (lf 106115691323553)) (node (lf 2056427) (lf 9445372553860781031436) (lf 2056427) (lf 2056427)) (lf 3391803))) (node (node (node (lf 1006706695) (lf 3383707) (lf 1006706695) (lf 1006706695)) (node (lf 1941677) (lf 1135032460087623780) (lf 1941677) (lf 1941677)) (node (lf 1744981) (lf 135799081926668) (lf 1744981) (lf 1744981)) (node (lf 16712114405) (lf 1152999578522910734) (lf 16712114405) (lf 16712114405))) (node (node (lf 97317584773263) (lf 954870333990141982) (lf 97317584773263) (lf 97317584773263)) (node (lf 1532083) (lf 1080969474154692636) (lf 1532083) (lf 1532083)) (node (lf 12839492374438441861148) (lf 1071955128343183392) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 70927023726687) (lf 130857722298476) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 121506572230797) (lf 1144021520219095098) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980074653) (lf 9371810772940340330536) (lf 16980074653) (lf 16980074653)) (node (lf 8634112179769926238370) (lf 122054918258696) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3178765) (lf 8781713125362212110384) (lf 3178765) (lf 3178765))) (node (node (lf 7084274890716363292816) (lf 954848892573876252) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 55531042054213) (lf 9371846811632964010042) (lf 55531042054213) (lf 55531042054213)) (node (lf 8855504637150434525356) (lf 720652910891106316) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3162439))) (node (node (node (lf 84122371432581) (lf 116561319952468) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040468655) (lf 9297861658262689251352) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 98415820800014) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023655) (lf 10335338522) (lf 2023655) (lf 2023655))) (node (node (lf 10268893319) (lf 1008913530189774888) (lf 10268893319) (lf 10268893319)) (node (lf 1466535) (lf 9298194926834138529820) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 130853897093188) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023841401) (lf 84667764621338) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 88521357615247) (lf 131954818703432) (lf 88521357615247) (lf 88521357615247)) (node (lf 1135012671294636188) (lf 9150620980841263448104) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6913024071) (lf 74772159954952) (lf 6913024071) (lf 6913024071)) (node (lf 3522841) (lf 1071986461069115460) (lf 3522841) (lf 3522841))) (node (node (lf 10773348923201055637508) (lf 1144001176435408926) (lf 10773348923201055637508) (lf 10773348923201055637508)) (node (lf 44535120437257) (lf 8486529204579442917448) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372026984762366017742) (lf 1152998479011282956) (lf 9372026984762366017742) (lf 9372026984762366017742)) (lf 3539285))) (node (node (node (lf 122891) (lf 878307490654584856) (lf 122891) (lf 122891)) (node (lf 1369121227842879528) (lf 9297996766251510611992) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711852185) (lf 655411) (lf 16711852185) (lf 16711852185)) (node (lf 16980599019) (lf 11811733552) (lf 16980599019) (lf 16980599019))) (node (node (lf 10268893321) (lf 1144021519279570988) (lf 10268893321) (lf 10268893321)) (node (lf 8120705081) (lf 6862999530218191224862) (lf 8120705081) (lf 8120705081)) (node (lf 9371950412022486253726) (lf 135805524607056) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358969537) (lf 999887084515278880) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 8191210140077751713934) (lf 1035945575126450262) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819325087) (lf 9371954890327439704108) (lf 12819325087) (lf 12819325087)) (node (lf 6778593321) (lf 8707854069482969071624) (lf 6778593321) (lf 6778593321)) (node (lf 3440943) (lf 1153052355081388102) (lf 3440943) (lf 3440943))) (node (node (lf 15503515783) (lf 1144008873016803372) (lf 15503515783) (lf 15503515783)) (node (lf 1794243) (lf 1080990369439334496) (lf 1794243) (lf 1794243)) (node (lf 1007733) (lf 9445732841830971326476) (lf 1007733) (lf 1007733)) (lf 3514795))))) (node (node (node (node (node (lf 286725) (lf 3178861) (lf 286725) (lf 286725)) (node (lf 335881) (lf 1008908580776837178) (lf 335881) (lf 335881)) (node (lf 14832738445) (lf 1080990369707769956) (lf 14832738445) (lf 14832738445)) (node (lf 2056437) (lf 9530015758) (lf 2056437) (lf 2056437))) (node (node (lf 1206988891270258698) (lf 1026927927625547800) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 132503030849709) (lf 9298167903037351002136) (lf 132503030849709) (lf 132503030849709)) (node (lf 1117015867253227720) (lf 14765416540) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114816699) (lf 130853695766576) (lf 17114816699) (lf 17114816699))) (node (node (lf 828750302635278472) (lf 1026927929101942830) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 12416622761) (lf 8264979101420431556638) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329681) (lf 140754065293392) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224751841) (lf 1071944679627030560) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 35736342749209) (lf 1026943873429831776) (lf 35736342749209) (lf 35736342749209)) (node (lf 1581121) (lf 9371981911925203976236) (lf 1581121) (lf 1581121)) (node (lf 7449976939) (lf 9445732839631948070920) (lf 7449976939) (lf 7449976939)) (node (lf 3375413) (lf 1062971565098647632) (lf 3375413) (lf 3375413)))) (node (node (node (lf 1597603) (lf 3449251) (lf 1597603) (lf 1597603)) (node (lf 128655344107682) (lf 1144030863249358932) (lf 128655344107682) (lf 128655344107682)) (node (lf 1513262256791076936) (lf 98415418146824) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8389599349) (lf 792711604440793102) (lf 8389599349) (lf 8389599349))) (node (node (lf 113811198828687) (lf 1026927927893983260) (lf 113811198828687) (lf 113811198828687)) (node (lf 7084346957107568115856) (lf 6862972507520915324956) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 14967070931) (lf 990876586591281178) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719085) (lf 14898937936) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 1286173) (lf 1144021519816441908) (lf 1286173) (lf 1286173)) (node (lf 1532059) (lf 7379508369780556333096) (lf 1532059) (lf 1532059)) (node (lf 17248821469) (lf 6493893499862860808200) (lf 17248821469) (lf 17248821469)) (node (lf 3227907) (lf 999895880608301104) (lf 3227907) (lf 3227907))) (node (node (lf 123705863954577) (lf 138554572824700) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953460897) (lf 8486340042399976734772) (lf 12953460897) (lf 12953460897)) (node (lf 1639378441399468076) (lf 9395814412) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3375425))) (node (node (node (lf 9597689991) (lf 107212987154443) (lf 9597689991) (lf 9597689991)) (node (lf 15906218125) (lf 138554572406908) (lf 15906218125) (lf 15906218125)) (node (lf 1531287650685304900) (lf 1112519959240359948) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 16980549813) (lf 1152999578522927118) (lf 16980549813) (lf 16980549813))) (node (node (lf 720655664502898824) (lf 131954482855966) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 134152768102578) (lf 8486466129995403804700) (lf 134152768102578) (lf 134152768102578)) (node (lf 139103053652125) (lf 999895880608145456) (lf 139103053652125) (lf 139103053652125)) (node (lf 141304358985951) (lf 792718202181648410) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14832345229) (lf 1026927930309902400) (lf 14832345229) (lf 14832345229)) (node (lf 16980123821) (lf 1080973873006575656) (lf 16980123821) (lf 16980123821)) (node (lf 893029) (lf 693629113969360904) (lf 893029) (lf 893029)) (node (lf 3326221) (lf 130849266253892) (lf 3326221) (lf 3326221))) (node (node (lf 8265006124671490523280) (lf 1144000076923781148) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 98530627489893313900199942) (lf 9150620990736868098106) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 69826438291503) (lf 9445453618654073847820) (lf 69826438291503) (lf 69826438291503)) (lf 3195211))) (node (node (node (lf 92919001391241) (lf 16107307019) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452263) (lf 6862945483724127797272) (lf 16040452263) (lf 16040452263)) (node (lf 15101255881) (lf 10335182874) (lf 15101255881) (lf 15101255881)) (node (lf 13872528070710259515448) (lf 140747824168986) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 14429708439) (lf 1135014319756378152) (lf 14429708439) (lf 14429708439)) (node (lf 1368215) (lf 9372080982320913285148) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 16576544838) (lf 140202833862863) (lf 140202833862863)) (node (lf 70927023611969) (lf 1071941381092147226) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 105014166282383) (lf 1144024269602144328) (lf 105014166282383) (lf 105014166282383)) (node (lf 4228341807) (lf 9372080988917983051816) (lf 4228341807) (lf 4228341807)) (node (lf 135255434215590) (lf 1152996279988027400) (lf 135255434215590) (lf 135255434215590)) (node (lf 3359007) (lf 129749620490310) (lf 3359007) (lf 3359007))) (node (node (lf 3154452519) (lf 1116985076229275688) (lf 3154452519) (lf 3154452519)) (node (lf 876623) (lf 9150620998433449492552) (lf 876623) (lf 876623)) (node (lf 9372022478413690945710) (lf 1071933684510670860) (lf 9372022478413690945710) (lf 9372022478413690945710)) (lf 3539287)))) (node (node (node (node (lf 286739) (lf 3342701) (lf 286739) (lf 286739)) (node (lf 101716705222793) (lf 131954281414720) (lf 101716705222793) (lf 101716705222793)) (node (lf 6376005711) (lf 1135039062928752742) (lf 6376005711) (lf 6376005711)) (node (lf 2056439) (lf 122055320911886) (lf 2056439) (lf 2056439))) (node (node (lf 112711552966797) (lf 1135014318682636312) (lf 112711552966797) (lf 112711552966797)) (node (lf 106114751783057) (lf 8486213928416270598172) (lf 106114751783057) (lf 106114751783057)) (node (lf 1117015867253129368) (lf 15839158380) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492573) (lf 14764703812) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 85231410240267290920763402) (lf 1135014320159031342) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12953526425) (lf 9297996769550045495326) (lf 12953526425) (lf 12953526425)) (node (lf 53332555735073) (lf 1071977664975962163) (lf 53332555735073) (lf 53332555735073)) (node (lf 141304224555201) (lf 8781650066171335786528) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 53328528777241) (lf 1135030264486920288) (lf 53328528777241) (lf 53328528777241)) (node (lf 11806492703664705568800) (lf 9372080991117006307372) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 13355992209000642732130) (lf 78074720927756) (lf 13355992209000642732130) (lf 13355992209000642732130)) (node (lf 3522869) (lf 1153052355081388112) (lf 3522869) (lf 3522869)))) (node (node (node (lf 73733) (lf 3219847) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 1026943870007279712) (lf 7315267629) (lf 7315267629)) (node (lf 184724396580936) (lf 16577036300) (lf 184724396580936) (lf 184724396580936)) (node (lf 8389566565) (lf 8707655914397899292686) (lf 8389566565) (lf 8389566565))) (node (node (lf 927837191354318991) (lf 1135014318951071772) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8855301943827497287824) (lf 8486313007608072929308) (lf 8855301943827497287824) (lf 8855301943827497287824)) (node (lf 9224371956933029675162) (lf 1071941381091909658) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 122060555403356) (lf 17249050845) (lf 17249050845))) (node (node (lf 51129505521677) (lf 963877535123947578) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953542829) (lf 8486340035802906968104) (lf 12953542829) (lf 12953542829)) (node (lf 1153045214564941984) (lf 9445372551661757775880) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3514795) (lf 1062946276331094064) (lf 3514795) (lf 3514795))) (node (node (lf 123705863938201) (lf 1144052856904466556) (lf 123705863938201) (lf 123705863938201)) (node (lf 141300197630113) (lf 9371846808334429126708) (lf 141300197630113) (lf 141300197630113)) (node (lf 132507057823917) (lf 129751768203276) (lf 132507057823917) (lf 132507057823917)) (lf 3547567))) (node (node (node (lf 11208351879) (lf 107212988088350) (lf 11208351879) (lf 11208351879)) (node (lf 61026184060943) (lf 5829873772398985314328) (lf 61026184060943) (lf 61026184060943)) (node (lf 134155184283858) (lf 806229005224329230) (lf 134155184283858) (lf 134155184283858)) (node (lf 9298276040562678857908) (lf 8191345238716696985614) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 792721505079361672) (lf 878296496611885096) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 93696104730989123072213014) (lf 9298167905236374257692) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 9298167940976811278492) (lf 5369266227) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 140204578824415) (lf 84667093516314) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 52229017165851) (lf 1135014321366990912) (lf 52229017165851) (lf 52229017165851)) (node (lf 16980025501) (lf 1080987067146305576) (lf 16980025501) (lf 16980025501)) (node (lf 134156258156770) (lf 9445453616455050592264) (lf 134156258156770) (lf 134156258156770)) (node (lf 3260687) (lf 129749620490308) (lf 3260687) (lf 3260687))) (node (node (lf 3557138473) (lf 864777999537930270) (lf 3557138473) (lf 3557138473)) (node (lf 44535120453701) (lf 1080987068756918336) (lf 44535120453701) (lf 44535120453701)) (node (lf 140203907735787) (lf 8117360102938608271372) (lf 140203907735787) (lf 140203907735787)) (lf 3244369))) (node (node (node (lf 6198790635083801870468) (lf 138551552508028) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403384938639) (lf 9150395792063801491480) (lf 131403384938639) (lf 131403384938639)) (node (lf 14430052505) (lf 12013797408) (lf 14430052505) (lf 14430052505)) (node (lf 1153058410315284664) (lf 10738073632) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 1261025489527685128) (lf 900827139401121836) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 1515577) (lf 1080956280149180446) (lf 1515577) (lf 1515577)) (node (lf 140202699579551) (lf 135805524607046) (lf 140202699579551) (lf 140202699579551)) (node (lf 70926620958785) (lf 8191147090228696973344) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 122606218043535) (lf 1035944475614822484) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341871) (lf 9371810775139363586092) (lf 8523341871) (lf 8523341871)) (node (lf 6913040457) (lf 1062924286098456584) (lf 6913040457) (lf 6913040457)) (node (lf 3178785) (lf 1062970465587003462) (lf 3178785) (lf 3178785))) (node (node (lf 11745435815) (lf 900814493138354220) (lf 11745435815) (lf 11745435815)) (node (lf 1695949) (lf 9372081006510169096264) (lf 1695949) (lf 1695949)) (node (lf 141303419347121) (lf 1062926485121794060) (lf 141303419347121) (lf 141303419347121)) (lf 3162463)))) (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (node (lf 101166412513416) (lf 131954818285640) (lf 101166412513416) (lf 101166412513416)) (node (lf 7449731143) (lf 806221308240166920) (lf 7449731143) (lf 7449731143)) (node (lf 2056419) (lf 6493947546356924235790) (lf 2056419) (lf 2056419))) (node (node (lf 918828892453732493) (lf 878296495806578716) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 132503030833321) (lf 8412471988117571960860) (lf 132503030833321) (lf 132503030833321)) (node (lf 6241869851) (lf 16577839214) (lf 6241869851) (lf 6241869851)) (node (lf 14020102025499227553884) (lf 17180917828) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 85232590957989897410068490) (lf 954870335466537012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 16711622809) (lf 8412724190796216795166) (lf 16711622809) (lf 16711622809)) (node (lf 12987084341976450695200) (lf 1071986465699643500) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 141303419248833) (lf 96761721421872) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 12953575601) (lf 9150422825756193669166) (lf 12953575601) (lf 12953575601)) (node (lf 16846282987) (lf 8117206980551277395980) (lf 16846282987) (lf 16846282987)) (node (lf 3506487) (lf 8781713149551467921500) (lf 3506487) (lf 3506487)))) (node (node (node (lf 565253) (lf 3441021) (lf 565253) (lf 565253)) (node (lf 11879686285) (lf 1035953268285292644) (lf 11879686285) (lf 11879686285)) (node (lf 14698602707) (lf 98415686500364) (lf 14698602707) (lf 14698602707)) (node (lf 7852564533) (lf 990869989521653774) (lf 7852564533) (lf 7852564533))) (node (node (lf 97316511015053) (lf 878300893987373086) (lf 97316511015053) (lf 97316511015053)) (node (lf 417827) (lf 8486340029205837201436) (lf 417827) (lf 417827)) (node (lf 68725987057693) (lf 135800424103968) (lf 68725987057693) (lf 68725987057693)) (node (lf 16980484317) (lf 129757271130206) (lf 16980484317) (lf 16980484317))) (node (node (lf 10805813403) (lf 131954483085370) (lf 10805813403) (lf 10805813403)) (node (lf 16980074677) (lf 8265006128515753967656) (lf 16980074677) (lf 16980074677)) (node (lf 15772459235) (lf 9127378952) (lf 15772459235) (lf 15772459235)) (node (lf 3211529) (lf 8781641067768174051376) (lf 3211529) (lf 3211529))) (node (node (lf 106113677861009) (lf 810733704497758236) (lf 106113677861009) (lf 106113677861009)) (node (lf 581699) (lf 1135039059573309492) (lf 581699) (lf 581699)) (node (lf 139104127590573) (lf 693631313797922828) (lf 139104127590573) (lf 139104127590573)) (lf 3260741))) (node (node (node (lf 9740205152082650513412) (lf 107214867136570) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 11879702695) (lf 6862891440528599253016) (lf 11879702695) (lf 11879702695)) (node (lf 12618104419007622332438) (lf 98415820718094) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 87971265249306) (lf 974935) (lf 974935))) (node (node (lf 5838659603) (lf 900827139132686376) (lf 5838659603) (lf 5838659603)) (node (lf 1515671) (lf 9150611967044938924060) (lf 1515671) (lf 1515671)) (node (lf 69825498701911) (lf 120952453627955) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 1062934181703090202) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52228882915343) (lf 1008916280780783688) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671697354908) (lf 1080989266169593896) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 134156258156770) (lf 8117360100739585015816) (lf 134156258156770) (lf 134156258156770)) (node (lf 3408153) (lf 1062970465587003460) (lf 3408153) (lf 3408153))) (node (node (lf 6778429445) (lf 131951999713310) (lf 6778429445) (lf 6778429445)) (node (lf 44535120453641) (lf 9371900862525073948744) (lf 44535120453641) (lf 44535120453641)) (node (lf 140203907735727) (lf 990868890010025996) (lf 140203907735727) (lf 140203907735727)) (lf 3391829))) (node (node (node (lf 7379454317793767399558) (lf 878294296514854936) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 35737416622125) (lf 8264979098121896673304) (lf 35737416622125) (lf 35737416622125)) (node (lf 15101239449) (lf 1466436) (lf 15101239449) (lf 15101239449)) (node (lf 8389615675) (lf 130852622024736) (lf 8389615675) (lf 8389615675))) (node (node (lf 1261038684137005064) (lf 1035935128222482476) (lf 1261038684137005064) (lf 1261038684137005064)) (node (lf 8120639541) (lf 6641611579735509680158) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194654) (lf 135804450734160) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304359002305) (lf 1062937480237973536) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 8191210140627843104918) (lf 1144030866671910996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 12953575583) (lf 8412724198492798189612) (lf 12953575583) (lf 12953575583)) (node (lf 6912811049) (lf 1062924286098538504) (lf 6912811049) (lf 6912811049)) (node (lf 3227941) (lf 1071978764487606342) (lf 3227941) (lf 3227941))) (node (node (lf 15503515811) (lf 1026915282704957484) (lf 15503515811) (lf 15503515811)) (node (lf 1695939) (lf 1080990368634028116) (lf 1695939) (lf 1695939)) (node (lf 1153054011731837104) (lf 8707854071681992327180) (lf 1153054011731837104) (lf 1153054011731837104)) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3252619) (lf 1335431) (lf 1335431)) (node (lf 12550791331) (lf 1008922874427998292) (lf 12550791331) (lf 12550791331)) (node (lf 7449731087) (lf 720650710592782344) (lf 7449731087) (lf 7449731087)) (node (lf 1859763) (lf 8117261024846317568014) (lf 1859763) (lf 1859763))) (node (node (lf 9961593097067773902854) (lf 900827138327379996) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 106114751733905) (lf 7822194192156302082076) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967087323) (lf 98416626024474) (lf 14967087323) (lf 14967087323)) (node (lf 17249050875) (lf 15838576710) (lf 17249050875) (lf 17249050875))) (node (node (lf 981871590655615122) (lf 1035935128759353396) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11585104751532957909018) (lf 6862972514117985091624) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 123710025212065) (lf 630578719991365640) (lf 123710025212065) (lf 123710025212065)) (node (lf 9482770506746634698944) (lf 1062946276330995760) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 88521357598865) (lf 1117019164512288870) (lf 88521357598865) (lf 88521357598865)) (node (lf 141300197744817) (lf 7822257255745224917044) (lf 141300197744817) (lf 141300197744817)) (node (lf 1941613) (lf 84671790792716) (lf 1941613) (lf 1941613)) (lf 3440955))) (node (node (node (lf 4764803079) (lf 3408255) (lf 4764803079) (lf 4764803079)) (node (lf 15906218125) (lf 131956831551590) (lf 15906218125) (lf 15906218125)) (node (lf 51132995625029) (lf 990890333708189708) (lf 51132995625029) (lf 51132995625029)) (node (lf 16712114389) (lf 78070694854670) (lf 16712114389) (lf 16712114389))) (node (node (lf 88520417976457) (lf 963877533244899358) (lf 88520417976457) (lf 88520417976457)) (node (lf 1466531) (lf 8412616103305648078876) (lf 1466531) (lf 1466531)) (node (lf 12839492372788973043740) (lf 98418102403120) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 115457138711704186634747998) (lf 140753327095916) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 14832345243) (lf 900827140743299136) (lf 14832345243) (lf 14832345243)) (node (lf 12953493677) (lf 7822320299542938452008) (lf 12953493677) (lf 12953493677)) (node (lf 1876069) (lf 129751499767816) (lf 1876069) (lf 1876069)) (node (lf 3195149) (lf 5369282628) (lf 3195149) (lf 3195149))) (node (node (lf 8264866511433774596240) (lf 1008892088102420508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 11953868501719538221060) (lf 8486466146488078221370) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 9298240007368015970476) (lf 720652911562194956) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3227975))) (node (node (node (lf 92918464454789) (lf 117660831580246) (lf 92918464454789) (lf 92918464454789)) (node (lf 97318524477583) (lf 6862900447727854010392) (lf 97318524477583) (lf 97318524477583)) (node (lf 15101255893) (lf 990869989521514510) (lf 15101255893) (lf 15101255893)) (node (lf 2023639) (lf 10335420442) (lf 2023639) (lf 2023639))) (node (node (lf 14429659287) (lf 1026927928699289640) (lf 14429659287) (lf 14429659287)) (node (lf 1466519) (lf 1117024659453181980) (lf 1466519) (lf 1466519)) (node (lf 105785658228184424664121374) (lf 135805658841156) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70927023841377) (lf 999883785980395546) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 105014166282395) (lf 1117002671837872200) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592315) (lf 1117024660258488360) (lf 4362592315) (lf 4362592315)) (node (lf 7449927751) (lf 990866690986770440) (lf 7449927751) (lf 7449927751)) (node (lf 3162395) (lf 1153051255569743940) (lf 3162395) (lf 3162395))) (node (node (lf 10773348927599102148612) (lf 837761899331797032) (lf 10773348927599102148612) (lf 10773348927599102148612)) (node (lf 4899512329) (lf 1080989268317077576) (lf 4899512329) (lf 4899512329)) (node (lf 9372026984762366017710) (lf 76971183226892) (lf 9372026984762366017710) (lf 9372026984762366017710)) (lf 3359063))) (node (node (node (lf 221195) (lf 900827138058944536) (lf 221195) (lf 221195)) (node (lf 1369129474381430828) (lf 9371846792941266337816) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711950537) (lf 1466448) (lf 16711950537) (lf 16711950537)) (node (lf 16980599003) (lf 11811815472) (lf 16980599003) (lf 16980599003))) (node (node (lf 101715631349897) (lf 878307492130979886) (lf 101715631349897) (lf 101715631349897)) (node (lf 3825541145) (lf 8264952079822667284510) (lf 3825541145) (lf 3825541145)) (node (lf 1843297) (lf 130849266335795) (lf 1843297) (lf 1843297)) (node (lf 141304358904033) (lf 1153009474127577120) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1318945) (lf 131955758227542) (lf 1318945) (lf 1318945)) (node (lf 17114325179) (lf 8486529189186280128556) (lf 17114325179) (lf 17114325179)) (node (lf 8120770601) (lf 8781641045777941495816) (lf 8120770601) (lf 8120770601)) (node (lf 3457327) (lf 999920069864292432) (lf 3457327) (lf 3457327))) (node (node (lf 8486285992611741450374) (lf 900818891184865332) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925315) (lf 1117024664016584800) (lf 1925315) (lf 1925315)) (node (lf 958547) (lf 9445795892225754628108) (lf 958547) (lf 958547)) (lf 3359079))))) (node (node (node (node (node (lf 548869) (lf 3195245) (lf 548869) (lf 548869)) (node (lf 31339370061833) (lf 1026922979286351930) (lf 31339370061833) (lf 31339370061833)) (node (lf 15906480269) (lf 9150621013826612281444) (lf 15906480269) (lf 15906480269)) (node (lf 2007267) (lf 9530032142) (lf 2007267) (lf 2007267))) (node (node (lf 9887652997285959254020) (lf 1035935126880305176) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 106114751783081) (lf 6641539521041959993372) (lf 106114751783081) (lf 106114751783081)) (node (lf 1008923978503880856) (lf 14764925020) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 9372081034554964132026) (lf 140749300564016) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 1269787) (lf 1035935128356700206) (lf 1269787) (lf 1269787)) (node (lf 12416622745) (lf 8412553054010376405022) (lf 12416622745) (lf 12416622745)) (node (lf 53332689952801) (lf 999920075568562268) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224751809) (lf 1153009474127659040) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 53328528793625) (lf 1035951072684589152) (lf 53328528793625) (lf 53328528793625)) (node (lf 70922862469153) (lf 1144046258291195948) (lf 70922862469153) (lf 70922862469153)) (node (lf 8255283307) (lf 8781713103371979554824) (lf 8255283307) (lf 8255283307)) (node (lf 3391797) (lf 1071978764487606352) (lf 3391797) (lf 3391797)))) (node (node (node (lf 873787397950718084) (lf 3506553) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 128655344124066) (lf 1008923973939626070) (lf 128655344124066) (lf 128655344124066)) (node (lf 1513262256791076936) (lf 1071955126732570632) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 8121131109) (lf 792711605111881742) (lf 8121131109) (lf 8121131109))) (node (node (lf 783713206245908614) (lf 1035935127148740636) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 8855301943827497320616) (lf 7895990175650529263644) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 16846151899) (lf 990890334647713818) (lf 16846151899) (lf 16846151899)) (node (lf 17249050869) (lf 15838576720) (lf 17249050869) (lf 17249050869))) (node (node (lf 18143888236557) (lf 878307492936286266) (lf 18143888236557) (lf 18143888236557)) (node (lf 2056379) (lf 7896044225443127574568) (lf 2056379) (lf 2056379)) (node (lf 15101304993) (lf 639585918440816648) (lf 15101304993) (lf 15101304993)) (node (lf 3252619) (lf 1062946276331012144) (lf 3252619) (lf 3252619))) (node (node (lf 123708011454623) (lf 139654084452478) (lf 123708011454623) (lf 123708011454623)) (node (lf 17248559281) (lf 9150422829054728552500) (lf 17248559281) (lf 17248559281)) (node (lf 139104396091627) (lf 9395896332) (lf 139104396091627) (lf 139104396091627)) (lf 3408193))) (node (node (node (lf 10134560903) (lf 136352529055755) (lf 10134560903) (lf 10134560903)) (node (lf 1433647) (lf 139654084034686) (lf 1433647) (lf 1433647)) (node (lf 1531287651155091524) (lf 1153019920293822476) (lf 1531287651155091524) (lf 1531287651155091524)) (node (lf 16443547861) (lf 1062927584633421838) (lf 16443547861) (lf 16443547861))) (node (node (lf 792713258540826760) (lf 1116999920575774750) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 516153) (lf 8412724189696705167388) (lf 516153) (lf 516153)) (node (lf 9298167940976811344076) (lf 1062947930162167856) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358985919) (lf 8117360110635189665818) (lf 141304358985919) (lf 141304358985919))) (node (node (lf 990879889489084556) (lf 1035935129564659776) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 16980123805) (lf 9150485872852442087464) (lf 16980123805) (lf 16980123805)) (node (lf 958565) (lf 693629114774667272) (lf 958565) (lf 958565)) (node (lf 3162383) (lf 140746078863428) (lf 3162383) (lf 3162383))) (node (node (lf 1335331) (lf 756691608480841758) (lf 1335331) (lf 1335331)) (node (lf 98531217785703672605851654) (lf 9298276008120105762874) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584176538450182222) (lf 792710504794947596) (lf 13503584176538450182222) (lf 13503584176538450182222)) (lf 3293515))) (node (node (node (lf 110511187435657) (lf 16107307075) (lf 110511187435657) (lf 110511187435657)) (node (lf 12819226767) (lf 7379454317788934766616) (lf 12819226767) (lf 12819226767)) (node (lf 16711950551) (lf 12013748250) (lf 16711950551) (lf 16711950551)) (node (lf 17249018101) (lf 96767761055776) (lf 17249018101) (lf 17249018101))) (node (node (lf 7895918115861830975622) (lf 1144021519011135528) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 2023591) (lf 6346436652957855711262) (lf 2023591) (lf 2023591)) (node (lf 140202833862815) (lf 122057803939910) (lf 140202833862815) (lf 140202833862815)) (node (lf 70926889590881) (lf 8191345245313766752282) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 122606352326799) (lf 963886881576763476) (lf 122606352326799) (lf 122606352326799)) (node (lf 4228341791) (lf 8265006130714777223212) (lf 4228341791) (lf 4228341791)) (node (lf 135255904018598) (lf 74772159971336) (lf 135255904018598) (lf 135255904018598)) (node (lf 3408159) (lf 130849266335814) (lf 3408159) (lf 3408159))) (node (node (lf 6912548903) (lf 1134999474738790440) (lf 6912548903) (lf 6912548903)) (node (lf 876611) (lf 9371981927318366765128) (lf 876611) (lf 876611)) (node (lf 141303419363565) (lf 1152998479011299340) (lf 141303419363565) (lf 141303419363565)) (lf 3195229)))) (node (node (node (node (lf 548899) (lf 3285391) (lf 548899) (lf 548899)) (node (lf 828759099802173576) (lf 1008916277358231624) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449747535) (lf 1135043461646352504) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 129751902421006) (lf 2023651) (lf 2023651))) (node (node (lf 774704907479523460) (lf 1144021517937393688) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 132504104607919) (lf 6641584557038233780252) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867118911640) (lf 16577822828) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 114852675792889672658419804) (lf 14898937924) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 85232590831888008332066826) (lf 1144021519413788718) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711688377) (lf 1080969474288910366) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313249) (lf 1112518865231642718) (lf 70925010313249) (lf 70925010313249)) (node (lf 141303956250849) (lf 9445732852826087604256) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 53330676293661) (lf 1144037463741677664) (lf 53330676293661) (lf 53330676293661)) (node (lf 11806492703664705503264) (lf 8264979110216524578862) (lf 11806492703664705503264) (lf 11806492703664705503264)) (node (lf 16040960235) (lf 639588117464072204) (lf 16040960235) (lf 16040960235)) (node (lf 3359031) (lf 8707863122861712195676) (lf 3359031) (lf 3359031)))) (node (node (node (lf 4630585349) (lf 3375485) (lf 4630585349) (lf 4630585349)) (node (lf 59926672416781) (lf 131956428898400) (lf 59926672416781) (lf 59926672416781)) (node (lf 5839167571) (lf 806229005090111500) (lf 5839167571) (lf 5839167571)) (node (lf 8389566549) (lf 8781442890692871716878) (lf 8389566549) (lf 8389566549))) (node (node (lf 927837191354310790) (lf 1144021518205829148) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8855301943827363070096) (lf 1080962877084827676) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1810525) (lf 1071955127940530202) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 129757136912476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1279072873855819802) (lf 1008913531397734458) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 12953542813) (lf 1080966176425066536) (lf 12953542813) (lf 12953542813)) (node (lf 6913040483) (lf 84671522357256) (lf 6913040483) (lf 6913040483)) (node (lf 3547567) (lf 1071953475720052784) (lf 3547567) (lf 3547567))) (node (node (lf 106113677893777) (lf 711654512695427100) (lf 106113677893777) (lf 106113677893777)) (node (lf 9445602264933327044768) (lf 1080980470881746996) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 139104396091565) (lf 130851279847436) (lf 139104396091565) (lf 139104396091565)) (lf 3178821))) (node (node (node (lf 1122313) (lf 107213659177000) (lf 1122313) (lf 1122313)) (node (lf 11142112670088899641358) (lf 6198808653873847435288) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 1761367) (lf 806232303759261710) (lf 1761367) (lf 1761367)) (node (lf 991351) (lf 8781641049076476379150) (lf 991351) (lf 991351))) (node (node (lf 945853788618670227) (lf 878300894658461736) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 1515699) (lf 9371954881531346681884) (lf 1515699) (lf 1515699)) (node (lf 9298154428528259072156) (lf 12013142084) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881521099734106334) (lf 84667764604954) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 18144022421519) (lf 1144021520621748288) (lf 18144022421519) (lf 18144022421519)) (node (lf 16979959965) (lf 9298167911833444024360) (lf 16979959965) (lf 16979959965)) (node (lf 134156258156770) (lf 792708305771692040) (lf 134156258156770) (lf 134156258156770)) (node (lf 3293455) (lf 130849266335812) (lf 3293455) (lf 3293455))) (node (node (lf 6778363945) (lf 963857191340261406) (lf 6778363945) (lf 6778363945)) (node (lf 4899528773) (lf 1117024661869101120) (lf 4899528773) (lf 4899528773)) (node (lf 140203907735783) (lf 8191147079233580695564) (lf 140203907735783) (lf 140203907735783)) (lf 3293521))) (node (node (node (lf 7379382255801213173892) (lf 139651064135806) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131404458745999) (lf 7379535382582227583000) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868569) (lf 11811577904) (lf 16711868569) (lf 16711868569)) (node (lf 2056315) (lf 120957017227296) (lf 2056315) (lf 2056315))) (node (node (lf 1261038684137005078) (lf 954870334929666092) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 4362543157) (lf 6641602572536254922782) (lf 4362543157) (lf 4362543157)) (node (lf 140202699514015) (lf 140749501890630) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304359002361) (lf 87965628399648) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 122608365592719) (lf 131955624009812) (lf 122608365592719) (lf 122608365592719)) (node (lf 8523341855) (lf 8486403088396713525292) (lf 8523341855) (lf 8523341855)) (node (lf 6913040425) (lf 1152996279988043784) (lf 6913040425) (lf 6913040425)) (node (lf 3211553) (lf 1071977664975962182) (lf 3211553) (lf 3211553))) (node (node (lf 11342766215) (lf 954857688666898476) (lf 11342766215) (lf 11342766215)) (node (lf 1679555) (lf 8412724220483030745172) (lf 1679555) (lf 1679555)) (node (lf 140753663541484) (lf 1071933684510752780) (lf 140753663541484) (lf 140753663541484)) (lf 3211615)))) (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (node (lf 828759099802173576) (lf 1117002668415320136) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5302181903) (lf 12013600776) (lf 5302181903) (lf 5302181903)) (node (lf 2056403) (lf 693632412504244238) (lf 2056403) (lf 2056403))) (node (node (lf 918828892453707908) (lf 878300893853155356) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 106114751766673) (lf 8486258964412544385052) (lf 106114751766673) (lf 106114751766673)) (node (lf 6376087579) (lf 17181335680) (lf 6376087579) (lf 6376087579)) (node (lf 14020088513050675347548) (lf 655430) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 102815008792731) (lf 963877534721294388) (lf 102815008792731) (lf 102815008792731)) (node (lf 9150449853405299277976) (lf 1080989265498505246) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12987084341976450596896) (lf 1112519965682810988) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482770506747171700960) (lf 96762392510512) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 88521357631633) (lf 1135032463510175844) (lf 88521357631633) (lf 88521357631633)) (node (lf 12953575585) (lf 9371846805035894243374) (lf 12953575585) (lf 12953575585)) (node (lf 1958123) (lf 8190993956846249820172) (lf 1958123) (lf 1958123)) (node (lf 3522871) (lf 8781713150650979549278) (lf 3522871) (lf 3522871)))) (node (node (node (lf 9463472261) (lf 3539325) (lf 9463472261) (lf 9463472261)) (node (lf 15906250925) (lf 131956697333860) (lf 15906250925) (lf 15906250925)) (node (lf 14430134419) (lf 135799081844748) (lf 14430134419) (lf 14430134419)) (node (lf 7852433461) (lf 1062927584633323534) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520417992841) (lf 878307491057238046) (lf 88520417992841) (lf 88520417992841)) (node (lf 417811) (lf 9150422815860589019164) (lf 417811) (lf 417811)) (node (lf 68725718556701) (lf 1112511164489383968) (lf 68725718556701) (lf 68725718556701)) (node (lf 9445872513900345131228) (lf 130856782774366) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 121506840682651) (lf 1116999922454822970) (lf 121506840682651) (lf 121506840682651)) (node (lf 12550774941) (lf 1080969474959999016) (lf 12550774941) (lf 12550774941)) (node (lf 15369789603) (lf 9127460872) (lf 15369789603) (lf 15369789603)) (node (lf 3227913) (lf 8707863098672456384560) (lf 3227913) (lf 3227913))) (node (node (lf 123708011454617) (lf 837755302262030364) (lf 123708011454617) (lf 123708011454617)) (node (lf 1728707) (lf 1144046258828066868) (lf 1728707) (lf 1728707)) (node (lf 9298240007368016167116) (lf 6493974566855176880140) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3293509))) (node (node (node (lf 79791760605869319544422404) (lf 107215269789760) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 12819243183) (lf 7895909108658213191704) (lf 12819243183) (lf 12819243183)) (node (lf 12618104422856248573974) (lf 135799216062478) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 2040055) (lf 96767358402586) (lf 2040055) (lf 2040055))) (node (node (lf 5838725143) (lf 954870334661230632) (lf 5838725143) (lf 5838725143)) (node (lf 2023609) (lf 9298185919634883772444) (lf 2023609) (lf 2023609)) (node (lf 53332690001951) (lf 122057803939908) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 1071941381092048922) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 86441664369572614550798358) (lf 1026930679290298440) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1135012671697289372) (lf 9150611973642008690728) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 16376496357) (lf 8707655911099364409352) (lf 16376496357) (lf 16376496357)) (node (lf 3424537) (lf 1153042459476590660) (lf 3424537) (lf 3424537))) (node (node (lf 10773132750418941853700) (lf 1116979578671136798) (lf 10773132750418941853700) (lf 10773132750418941853700)) (node (lf 4899528713) (lf 9371909869724328706120) (lf 4899528713) (lf 4899528713)) (node (lf 132507191861423) (lf 999876089398984716) (lf 132507191861423) (lf 132507191861423)) (lf 3424597))) (node (node (node (lf 7379454317793767399556) (lf 878297595049787416) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 8486340027006813945880) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852233) (lf 2023492) (lf 16711852233) (lf 16711852233)) (node (lf 8523833403) (lf 140748226822176) (lf 8523833403) (lf 8523833403))) (node (node (lf 88520954929289) (lf 131954482970668) (lf 88520954929289) (lf 88520954929289)) (node (lf 4362543145) (lf 6862972508620426952734) (lf 4362543145) (lf 4362543145)) (node (lf 9371954918371161129118) (lf 122052099571763) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358969585) (lf 1153009474127560736) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 8191210140627843104910) (lf 1008923977362178134) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114341567) (lf 1080987067414741036) (lf 17114341567) (lf 17114341567)) (node (lf 8121000009) (lf 1152996279988125704) (lf 8121000009) (lf 8121000009)) (node (lf 3309861) (lf 1153043558988234822) (lf 3309861) (lf 3309861))) (node (node (lf 11745419399) (lf 1116987275252531244) (lf 11745419399) (lf 11745419399)) (node (lf 1794255) (lf 9150621006130030886998) (lf 1794255) (lf 1794255)) (node (lf 140753663541424) (lf 8707863078881247084556) (lf 140753663541424) (lf 140753663541424)) (lf 3440993)))) (node (node (node (node (lf 1597575) (lf 3375481) (lf 1597575) (lf 1597575)) (node (lf 102266259734690) (lf 1026937272937513044) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040845519) (lf 806241099449761800) (lf 16040845519) (lf 16040845519)) (node (lf 1728691) (lf 720654011073822734) (lf 1728691) (lf 1728691))) (node (node (lf 9961593105863866925062) (lf 954870333855924252) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132504104607913) (lf 8264916049926136627228) (lf 132504104607913) (lf 132504104607913)) (node (lf 14832853203) (lf 84667764465690) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 15972810822) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 981886983952629915) (lf 131954483036212) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1414197357163462682) (lf 7379481348182792060968) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 17248821471) (lf 9445363544462503018504) (lf 17248821471) (lf 17248821471)) (node (lf 9482770504547611443392) (lf 1071953475719954480) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 106113677910169) (lf 1135033563021803622) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526449) (lf 7896044232040197341236) (lf 12953526449) (lf 12953526449)) (node (lf 68726792429613) (lf 87970325725196) (lf 68726792429613) (lf 68726792429613)) (lf 3473723))) (node (node (node (lf 1543626759) (lf 3441023) (lf 1543626759) (lf 1543626759)) (node (lf 11879686285) (lf 1135033559599251558) (lf 11879686285) (lf 11879686285)) (node (lf 64327672045637) (lf 999897532962947084) (lf 64327672045637) (lf 64327672045637)) (node (lf 16712114357) (lf 990869989521670158) (lf 16712114357) (lf 16712114357))) (node (node (lf 97316510998665) (lf 1008913529518686238) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466515) (lf 9150485866255372320796) (lf 1466515) (lf 1466515)) (node (lf 123709890928797) (lf 98418102419504) (lf 123709890928797) (lf 123709890928797)) (node (lf 115457138711704186634747966) (lf 140753461313646) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 10805813389) (lf 954870336271843392) (lf 10805813389) (lf 10805813389)) (node (lf 12953493661) (lf 8265042157312772997160) (lf 12953493661) (lf 12953493661)) (node (lf 6778806341) (lf 130851011411976) (lf 6778806341) (lf 6778806341)) (node (lf 3244301) (lf 120952453644356) (lf 3244301) (lf 3244301))) (node (node (lf 8265006124671624773784) (lf 1026906486611935260) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 11953940559313576148996) (lf 9150548933142830039098) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 9298226494919463764140) (lf 8117288045344570212364) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3260743))) (node (node (node (lf 92919001325701) (lf 123158389719136) (lf 92919001325701) (lf 92919001325701)) (node (lf 105015240155279) (lf 8264852997332330070040) (lf 105015240155279) (lf 105015240155279)) (node (lf 14430150857) (lf 1112511163281424398) (lf 14430150857) (lf 14430150857)) (node (lf 2039929) (lf 120956614574106) (lf 2039929) (lf 2039929))) (node (node (lf 10671546515) (lf 1035935127954047016) (lf 10671546515) (lf 10671546515)) (node (lf 1564839) (lf 1144046257217454108) (lf 1564839) (lf 1564839)) (node (lf 140202833862875) (lf 140754065293380) (lf 140202833862875) (lf 140202833862875)) (node (lf 70927023841345) (lf 1153006175592693786) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 122606352326811) (lf 1135017070347386952) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362592303) (lf 1135039058768003112) (lf 4362592303) (lf 4362592303)) (node (lf 108203214782563297027211302) (lf 999873890375729160) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3195163) (lf 1153052355081388100) (lf 3195163) (lf 3195163))) (node (node (lf 10773348927599370584068) (lf 900812294115098664) (lf 10773348927599370584068) (lf 10773348927599370584068)) (node (lf 5436416009) (lf 9150611991234194735176) (lf 5436416009) (lf 5436416009)) (node (lf 8855513644349823500462) (lf 990868890010042380) (lf 8855513644349823500462) (lf 8855513644349823500462)) (lf 3408215))) (node (node (node (lf 1155085) (lf 954870333587488792) (lf 1155085) (lf 1155085)) (node (lf 1369129474381430824) (lf 8265105198911463276568) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101141145) (lf 974928) (lf 15101141145) (lf 15101141145)) (node (lf 16980598971) (lf 120958090969136) (lf 16980598971) (lf 16980598971))) (node (node (lf 10805780617) (lf 900827139535339566) (lf 10805780617) (lf 10805780617)) (node (lf 8120639529) (lf 1080962877219045406) (lf 8120639529) (lf 8120639529)) (node (lf 53332690051153) (lf 130853897093200) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304358904001) (lf 990879885126402080) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 18144022470681) (lf 1117010368419266646) (lf 18144022470681) (lf 18144022470681)) (node (lf 12819226783) (lf 1080989266438029356) (lf 12819226783) (lf 12819226783)) (node (lf 1621351947657871400) (lf 9445723832432693313544) (lf 1621351947657871400) (lf 1621351947657871400)) (node (lf 3178801) (lf 1062970465587003472) (lf 3178801) (lf 3178801))) (node (node (lf 1384489) (lf 1035926880006225972) (lf 1384489) (lf 1384489)) (node (lf 1925339) (lf 1135039062526099552) (lf 1925339) (lf 1925339)) (node (lf 1007699) (lf 9445804899425009385484) (lf 1007699) (lf 1007699)) (lf 3228009))))))
set_option maxRecDepth 524288 in
private def p28734 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x420e2119082a19700cc11890caa1ef05240de4047808e43da87dc0c1080a050487cc235012943be05e90eea1ef012417550f5859a1e4c412877b04a143ce20f849d0a3a13ca878c3bf1fcf3f9c2d150ef880a050401b8090a1db0f3401990ed08511ce63d18738a1db1f2c39e8080a1d70f4c214407787aa10a203ac075002601da874c59704b60882873c03d20fd205e1668601102e1e42136c04d04da02aa24fc49f0c4142fe85f8413082a3e1a3cbc2cd0f5a1e5a3afc82d0ebd42e62cc90b8a1cb0bac0268263015d438e39a873d905a1cf2870c3b70801437e4a1894f0dc2252a3f4c7e9101e1ed2850c5d52141437634186d28ebb00ac3ae4b6396c62d3c3708b64a1b7099c17550d984d63e722cac6150b2a15942f250d784d6165c11050d58b361882869c597044543461048fe0a19f006c09150c184d6165c860476b8ff61daa866c0332197150c3934807900e20b43e5504f8876133a7edcfdb0a86413a864c8230fed1f8641287e0a18f007410f50c5808a02c40555067893a419a861c045006e02c403850c1844e007405750bf902a3d9c20c8f62902b103c2068f748fab20543ea50bd8046100285dc4a9023d42e60e58226a0f7148c83d50b78d92178285ac8910346226a859c3b90c4142be09990af012142c628084baa15f0fc408e50ad802a0482855c3ff044d42a625481228e8b1e8c3a250a7803a02aa3b8c80f0ee1429602280b120dd1f9e41687e6a147165c2f050a18b2e089c0128400a13f165c200509d808a033228dc49d0d92146c27b509b808a02c4054509987be10b284bc045016e02a284ac3192127165c1135091880a02cc0a08090a11f00ac041508d8cba196427d508b8cba1964278508985b618742b1480190020efa3aec0810e761cf4415882d0eba1cd4087800900a9421e0a181c4a10b02ec841c261015542061008054a0ff00ac02a507d864a047a3b0c80f0ec141ee36484f6a0f31a743538620a0ef080c7f25075864e1a1a839c2bf057a009a838c7210baa1c6a837c26b01551e0e3f98782a09700cc825506d880e025a7eac4031fa941ae0b0816505d5202e286842c89f31fcc40544f589f20fdc27a45cd8ba61734200500d8cb20df480646d38cb21b4a775c313042d1d1e3a3882b0e6536de6db812b1dd541a616a82d102f5419e28e84cca0cb1ec43e5506380664186041842720bf1d143d187d08e6f207439b505d905a201a808d0110585416e31e866ca0b30ddc37f83aea0af04b4763431d8566042418e505585660c7241cc83b107119b632b83130cd9414e24b8155021d0b8617083aea0a3412404147b1905a1ec2827cfe7077d41367d7873aa09702041de90498e8a1e8c3dc47ab8f561eb441b4789904a1e223ccc83b0f31411e15080c8a08b04ac72c41f183e215923c3ce691b46049c72c472b8e561e1c16150438cb2138436982e108b5410680c82c2a07f195c336503d81fe01ba802c657200940ee07f81bea07319042d586b6a063195c18990048fbb40c43ee478d8c8a0b12397c72f0f190b0e15882c2a06f196433c86cea06b20cc3ea4dbb9b7636e41e68dbca067409407850138cb6404a818c83b103d40be7dc82c2a05b12cc815c1091cbd40a63d48823904a208a813c0f3204b1cb44134177a01e20820b9c17305c205da811c29b0bf1408632085ab0a9a185435b501f8e5e1eaa803d00701e51d5e4128756a03b195c31d901305a619b280dc6570c7e0c243365019a02a03ba40ac8330ea91cc639888150c01405e7f88752a02b403c3aa50138a661592808c7a7201f20cc3c3500d8d0a1b4a3c7c7310f1e0b323fec83b0ff9402e0288d33079e34d27dbc2cd1f6e1d4a804c1f90ba2159a803c757104a1ea2802c6390cd9400e0968e54a00319e43104fff8c920b127fec7a507113fee07382ea8eb304ac0938e6e8e5b1cb43ac4ff9857619643428620858b0ae41624ff79e3a1a3478c4ff586ca3fce33a831a9fe320ec3ee4fef8cf21b42591c2fb05ea2c8a59dc35f07220b347db87a48aaf196c0fa85390ac515462a886070aad2ce659d8b350dc22ce27f6c2d105be0852607cbcf181e1b7c6084feb8c8e15327f4c70106ee1b4a400c7b70afe1ca639488009fcf20243d9c81d0f65115e32a84569027094c166877b104a1e4a3bec8130ef908660f885668427084c16982189fcb00c411580831fc709ec39e882d0f013f861eb8fc29fbf096c2ef4fdd8766150c01783be8e4f020c39f87270f660efa7edc5430b453f6640787e89faf0ecc2a58035077d3f562c984009fa7163c2004fd1847a16ea7e7c7b70eef1fcc3bb4fcd894a1882191c32302ba046a7e5c24d013d3f2625484009f8f07fc7d5c0311f56020e03c80829f8b00d410083d11f8700f402a409f80f6027a7e0c035040615240ed4fbf84b202aa7dec30d075d3eee22986010fbe205e41988168f7720ac3dd4fb9859a1e147dbc83b0f1d3ed6020809e9f430e0c33c8fa09f671cec7d8c82b0e8d03de07b82ea9f5f20ac3ae4fad90161fcc3a14fab83b61cfc3bac81d0ee93ea616482cb07193e9e258862f0d251fe63fd87f89f4b0d7418dc2b306353e8e21784529f43196427386f30da53e7e32d81f105d53e7621180ae8bb319642ec856983f215a25fbc6530caa2fda7cdc35d06be2e527ccc2ef071529b617782f914d9) (q (ReplayFast.packedGroup 6 0x16f2900c6790da542c624990b0a3ff030404a51fd893a107c20051c38062470a8fdc0310462020a8fcc5e90846177a8fbc40f085147d62a28faaa3e71d447da51f189fe10928f7c03d23da43323e0c57f0e521f028f6c7bb0f9201da8e5c12d239647528f5c3830dad47a62858424a3cf02ec0b381c2a39312748e44137826e479625184c8a3c7478482f91d4a3c300ac8efc12d010145a60a09168a3bb040407c82eaa3b7447439945918b8216ec33d85908023004439f51d98842059c05447d1a23a1f223a8c7510fa1475e3c987c8a3ab143421351d3805a45bc40e91d18e721f428e7c6c909e946fe8df83c6a39b1ef43e6514b8b1e17a4130842304da452c2dd51cba0be02028e4c42109e5471e2d18fad9f5a020a8e2c02b238720748e0d05f01050fae24a83eaa0a7059c82951bf8ade3f827e7cfcf077d3f6e1d98fdaa37b1ebc8ddcfb1234d46e62548178a36f165c8a751b5801601528d9c6890b7d46c611691b0a27f101c89f519f806a467a8d8c5850f2a463a8d7cfcf03b546b605a91ac90270d9440951ad846a46b2408c81102db05b405451ad84b2024c05583f3003a08822cdc4a70b351e5627c8794a3571e5c41451a9806a152c1e051a78082105c04e51a58f320c6a84dd09b06fe43128d1c42102de426a8c9c03723253f2e20e8fcaa34309347da874b0f7a43328cfd13d1f9e3f028cec68506fa1b428cdc0bf2333090c04951978e6646563dd90cc8b37166c2005193817e464611a8092a31f152c8c4518d8a32131a8c5c22b01021d0c3bb8fc0a31316142d1517d808a45f28c3c10301f60baa8c2c49d1fa9204605488110155460e08b8226a30323542bc895ca1b7098c86d517f82da05bc175481186fe204207ec50301f945f605c8fbea2f7053424b810ea2f31494263449b8096013417544998932126c22187c38fb21f0a8bbc42f08a6110c81a87de8e9b12540a5874d021d45d620d8153013945ce02084170296049c7d9c09d1f6602028b8c58f1f9145be1028fe0a2db00ec0295049a09202028b5c407047a025a8b4c4070182090c04a51678456020a29dc1cb0a7545963c791638ea603ca8b0c1670842425a8afc0b722bb0114837c42320dd456e0e48026a10b108c8425159806608ac2a48083209341241df45918b2218828abc1cb0aa545562f686a90b79454e1e382470ab2177a8a8c5771535453e1358226a29b0fac3f75121882a44828a5d0130bbd450e1ee9146a1c708dc2dd508f8836450a83fd08f21c641fa8a4c593046e08828a3c02b040a448c87e907ea1c3056c05746af8d5e1a7c24f90e10c4145161158fc521c6423a8a1c155013945062038037017a44fe11e8092a27b0f3c89c513b905a01b289cc549077d44de390871f0cf21b5a89ac37d0d0a1b5a866c415219944ce1f683f90b7544c6054804b05d544be2c785e90b75442620e9108a25b03fc0364113892a044a07ec493097103de07e80f6a2571ee4894c7450101449e1e5903ca24315241e79120a24b1eec3d751238a920f741df5121877e15743d787bb078d447e3dd8732a23b3ec404e474d8ec21d3404e511b8a4e133288cc2df0421445e323844ca22b1a342d25113846a43a2888c1db0eea20242d14fc9883e3f22887c09f0e9e1e0c13d510d87da0242885c0ff00e9070629581c0a21300ec7e55107875a030c0e151058bca13d41e4c559089e0f22881c4950221440600b8220a1e312a440a50eb8d921c72866c55d078d432e3f987c0a18300ac04050bf8076027283dc22f211d414e05d8261084602b2825c3f904413e8e3d586929f33020c000809e907709347da483382aa200c418c009013920b6105820d05d520ae39d8fb1013d200621190c08c1b0ecc40045958c1a1652412c07920951c9e0198726903b102c8754077881601da40dc3b3219920661d990ca902b107c83d480380fa414a2afc6530abd0ef61d983bc87830ecc1e043bf87660efa229c65508a51ffe32a8fa28ccb193c33244558caa1152360c6510d811af632886bc8d7f194435f43c9876a0f2218fc2b3063d045603e8114821b01f4086411380fa044a088c07d02210f1e1da83c6821f01f408740a180f6028204dc07b0135027603d809c878b0ed41e247fb86ba3e62040c0790101021603c8084810f01e404347d7a17e1eb620588148a37107c28d475b8f5a1d6a3c8c8250f211e8e41287d68ea31e8c3a843eb905a0faa3b9c82d0ee51f8e3fd87e28fb31fec3ec47638ff61d8a2c6c8330b191fb641988308f3720cc3cd476590761d92008c81d00211f1e40e87fe8f7b20743de479390561e4a391c82b0e451f1641587ec8c03206c30047c3903218022c6c8030b190fae3e283ea8f2b1f1c1f547938f860faa166c79505991e463c982cc8e4b1e4416640118e4a0042391c723002142261d983dd0a8600bc8784fb5882e01ec7da41f18cb607c27f7c6591fdd402632d90089fd319647f44b2385fe2c8a10cc65b04313f761ee8fdc8d9f19643674a6d85f629b236bc6590dad1b4632c86d08dab196436a40cf857e033a2b2c65b0ac915a632d85688ac3196c2b045638cb6158a2b3c65b0acd14ee1dc853a88b7197422d426d884609b2309c613211143fe381903097ef193c5fb480f887613223f8c80f0fe143f63d88734893f128424f481184ba0baa3f9c7f31021) (ReplayFast.packedGroup 6 0x4d46016820100a94d3e1da849308261e4a9a6c4e70da54d2e283842ca693164c11052ff840a4bfa8f2c40523c946be8d783bea68f08a41105345882247529a1c3d321994d061eb90cc8bc7011405c90828bbb178c1fc85dca67f1b54806837706ad4cf633a86928c6b18d4161533b89ae111a99cc4b325954cde2cf8690a66b0c0495953338c4a1992803c0d105f2401c5ef53318eee1d0c041532f81a603ba996c7991fe54cae3cc8784a65318c416147ab85f6189433a838d0f561a42968c62b25a14c9e1c086d4a64b1b7c991c6710d814476208911d21814c8633286930fda2082906c62524194c7e35684cca63b1d5c076531b8cee1b0298cc3051ffd4c5e934905f01094c5629e9048a2a7105c8a953138bda1aac2de53118d6a16f242fc85f004d42be0ad8133215e024400d83ed015149261bf9248a61f18ec336530d86220baa985c26b0b814bae01b80bd25d547ce8f9881ca61308e495653078276025a982c03122cd4c0e3598620a603049c040507d894604f483e52999f624a6295cc41b25714bfe01690e6a5fb08e404b52fb8a1a10aa97cc3fd0bc9015601e83d500aa01da97bc5970bc9442e061910aa5eb010486652f387e60892978c3fd004d475e8eb8424a20308d4880403f807e053c04e52ef86ee108436a516f805a45ba8e8c41525bd447e299856080af447c02b5197843e008409050e787be104401d842900ab474402a508787aa01dc8e890e69fc300f41eb91971fc11dbe022820d041641ac053476d874a421a04dc13f047e023a004c14b03261dbc3b6875f1f62028404d83e30012043a976c23925d704fc04752e989fe4a46206842a9eb3103c2068f588f2f0acc1b38796a37f00bc3e587c90f9a1ec43dd8737237e0efa85ec40f085512ae1928222865312ac19490bc878b105c1e251ad8b1e100c8fe90dd080130261ec8c092521454e0208fb10f76454c04f5101816a096488080930026005c82580aaa20309641f683f3220246b2973c407048a0252972c4950252043a971c02f07b60ef2970d0c52137426c924525580660ef21e2c7bb1f6201041e2809d089e49528a3c3dd0076451a2d3c40307fe169c26752df807a0f1a96cd2d91d514b761178082a5b70f9411885a2901f049440751299f7248623f5c12d097644a43f552d988163a7a96bc6ab0b714b5617980ee888f035c3ff40f5896218bc22340ed81ea0b2407652d38ce21af2968c2f50cc9479609d91e4a59f019418892cd05ca085a966c0650622041294ac40b2529481e01d841100a61cdc90352cb885e110a964c2a317b9205e2978816a58f049c91752c58e6e1f3421649b1937e15e44d850bda17a0482961c3db084d4b0620892baa24700d489152bf882e0f1295ec03301021cf43e592bb87b210a295cc155217d4ade5078a1d077628b295ac40502820252959c6290cc94ac627383830da94abe2a485451c6d4ab62028145012d4aae327830101a21e428edc03b23b60152954c4d722ed4a9e8328426a54b0f6c0178052a54700cc04152a18822027a94fd29d184a0f74667529d87b20f7c610426584ca09a4175528182864a0294dc20316a94a663e48428a52f1f2421548339f5e3ec420d8832a52b1cf4949c7cb08514a462a183d9077d4a3e2f39202a42f0c0490b528d8cba195c24450fda1fa3f82824c03320914a2e1ff83f70cb619642f252898c960b12943c2c506a94a163f6883ca507112c24f52818d5a132a93fc4d50ffd49f641c87f4a4f70f6493cc3cf1d2d49de1e98e88a4eb49d493b8d5b079e359a93bc3dd07ae3cf293ac3d907a60f7c6ac52739e9605547195271882210a2604d06508512f766048bdca4df3a0c74891591b5949b63cc882ea4d700cc82883bca4d3102c214526788223892932c3ff07ee498e32d86590bb54986016925f8076015292ec3ff07e2025c00b8224a4b70f7c01d92048e4f0ecc3934c09a4b62d742bd8c08a4b715f42bb8b5497bb2d145ee857917d149662c2840f0f25447601d911d0e75495e09a923aa4ab052427952538e7a48c2928c22504420de413282ea89a301041e344cb89960fc4268524f824e08bc042524d81c60364037524b8066477a924c06f00e207b48c3519b806e466a923c6bb09b943e60a290f8878b01041e252458952057c27950f789fa43da921c23d212f164c11247e98846425a25ec7e90979490629583a9038948fe82f842aa47b0f348ea513b818644ea91dc3f307e20c9491cc121246f00841125235807a0f12919d065077948c6095922f80660202916c06f00e20364416510d806e4434862522b864a04828cdc4072335170621190c48b7316e41f985c0a45317442b4522783da0842912c0d305e603bc3a987551fe2403c22985fd058507ce013907303e60baa33ec0d1030e03ca33dc67b0cfa1002911c36d0d7d09be1378165015948861e68426a38f00c42a291c68de719e437986b6a43f19dc82a521d8c5e12dc349521b8ce21afa90cc62f05f20b0a77acef30d1a3bd27f7c6f1070217547f752178c5203bc8128664a42b1b7c909c36307192f962e786d497bf0d841c64bdb81a203ba5a1cbdb168e2d0c2b58b4097b72f7c2bc857317b52f7e5f2856f17bd48463b28752a41f0d84906c6e905f61994905d029071948261f292078f9a10a2902c41108521d4404f52038b1e))) (q (q (ReplayFast.packedGroup 6 0x84416f81c9230605d284ac3d926f9045684a81148973125425c539b879e338a9cac54b10c11e061c3878122294c1e27d846909ed12e609484b8a4bb101498351b1876646c291dc519080a12740a284c88f031e0414050ad84720c9409c923b24ba42b404b4781a0ba1e029c5c79b0e49344603e8d1082330dec08c81749acf0f3c1ee8d66a6fb0f3c6ee52e1808a02c401b92e0a5070e1c140449fa0061324359849ea007133494184ca82db1d648018e5e8097012c0b65301892a04ac25d50cf82d6433c7ce529187c22162935c3f107fe16f22d3c4030b72169c2df52018176097c0b280a6a3f3103c2068f90a38313fc2858d84a3170a2c3b7426f881610346b540e38176098460c826f0b1e108c2f485e101c60aac30c83ad0da5459e0199131a38210a2871c59321c541ae27384ed0911413e27f850b1e1d3f3e120931081fb04b407e4fc187da4e6a7cfc40f08493e4e9c4934a9a23125c3c94d0d892a124c77148118842011405c881099fb125c0a6811099ef164c12c822299c3164c12c84aa99730afc15d8120994b141c2888f9298df0f342144c49879a49a2086c3d924d500469ca8c6f046e00440868c4883bf08ac7e041138066462a086c1130a7a04340ef8c6e98d7141c9484113994a044a632d0650859044e6358cb91906044c6324cb9826a056c658c59326f932b6010811a98d731ac652c40322cd31ae6358c7a993f0fc463cc3ff0b7d31ae6418c6b24961cf43e5923d18f13176283840d247d316620186b5099d04360868d0c983b48fc0404c198842059c0564ab1884202ba500c3ed07f216fa4ffc6050c2a154a4fed06b2261038e13084230b1e47e484185e105520aac05680e307060c2c7cf49b58f9a47c2182c65d01ca0baa0eec6ab2401043662c859304b2088400e81dd0bd2043405380ab07c20fb41fb84210b26088c11085570392072c62c8033095626d41588ab1074a0a9410a8305062627fc4fe8571140126d61bd82b102fa05d416a8215054a0cc4197832b0b7e154c32384cf194a26d2086c1dd0bd2164c12c8221003a00cc05d8ab1021a32b2558ccb1274232e2086c2b7056600cc09380810e761cf47d787cb021a45ec0a480af084234449bf8cf683bb164c12c8221003a077462e80aa83bb316401980bb03ba307465883db040a152467041dd817609642c984ab0442072c11182b103ba0a9c198832f065616e42de853d0aa6100c31d8ca5151e2ac42be904883bb31640ff8c190a7a077260cc2b10b7616e42018ca519f9077615a82b1006630640ee8cb1193e1ddc09387430101306615a82b100660774670877707b61d0c60e93011831329609681271949338615a82b119c1340e2c99157044933f619d8335155d33ce20186b50286419a670cfcf03b93246320855298bb0fb49cf4c5998ba100c00880330d6a33cc2f48ce1192231649bf83d9270e1f2c29e873d0f6216fc04083bd07fe413a670ccf30bda17a462e86b5080600cc05c917d08120fdc1fc84210b7e14f46708cfd2706340c67b83cf0d76412409284cd099e4cfc2388a1aa70700cc9c14cfd99fa4e0e40e83cd271133ce9c18c5d802231249ce8c5d19e617a4089803322fa0fe4656c259095632b42a4938a99e733cc68653a5877e4e8e83291f09a1b00446244cf381724e7a62ec011006631742f18d0d19e64e862a49386a73f164c12c85bd04460cc4155539d80220fb48be8c48a35f00d48d7476f816e1dba3a6c1290e994cfe81b933ea67318dc99c53658c5a4cda7ccc4111f31401e0c290068f571ba43d5523d881648f25edc2f317b5483e312920ea3df0f7c8f751c78462471a890c035224147e613091f8a27b00d489e532584764d92857c0b3215d4c6e1b193248137030404d44d1882e1342940c3692635487e2949280a1f3101487c50f186d2487a137c42304dd3f9e0af90f08b333f9c1df453b8b3214ea944c30725114e6e1fc85bca7330efc8329270a09f04948275397879e0efa9cac54903bf00cc0ef4ce199c24e4e1ec9391a71210a2988c40326214e3e06183a5055d4e361e790cca7174e1c64f5389a0ca0efa9bcc2290a7a16fa998c37304e1459e2c986b50b7d322e2088c08802300cc0088c8b0a9608c499893788023164c0088c83080600cc35a823b0b7a16fc29e938918de077e8b3822b0e861ddc0ef5389806617a46488c7b270f0f641df9385a0ca47da9c1c4030d6a4e062c985bca6ff0f648fb537d864a48dc08d537b8a02491a9bcc23103bd4dde324854c802331ec0088c78a09b0f648f887cb0f6244e2008c41100660ecc03d82b7056a01041e6872300221ebc3e483bd0966109a089c12b24624134089537584b612aa089c2b70566044a008c2b7056a00cc008922ea4ab142c21541df856a0ac401881de901f4954407922e904b0ecc4125373807a4a929b8c40b07aa4b7a9b7c22d231d463624e918ca6db128c09e84cea6d7103c953913c864704d4191536782be4d9a9b4c2330642095c10f5367895204d408e53658b260c8411151a18082468281ec045016e40f29b1c55d0c1944362ae8c04a137011401b8091221a0fb484d5361879a3f5a9afc037046a02fc047535d823a0fdc054535b880613228f8c40d23e14d6624984baa6af1cc44178692a1670edc8595355845e206a8d9c4bb0b0646ca9a9c0b52105) (ReplayFast.packedGroup 6 0x7fc105820d024a021c3a1873b0e7e1ddc7d787b3078210ec243939b03b60c14006816902ba3d8c4018edaa56b195c32c871ea52b10448985279a362359c40c4fad9f5a16920afc15f026a0c9485d4fad80663eb2937d1b11c1148ce2c29088a39f00cc64551b187b220628c1c7b90e8a4a8a8bdd233085145768f581be901f1cf43d8880ea1ab128c09e84cca173089c85c90d4a1fb103c89850db8a064d62775c1ed1dd5433e25490ce980b00cc2a19396822b301408a8e7ca18b14ac38e50af84123f827f1c00d1fc53f1e0e380171f8e01ca393c543079e1c9a0cac38703293f6e28f91ce822b04547ed50a5879e3d9a848c22f2121045608a822f180a424693c881aa0c7128c0914fe3824e45ea7edcea7180b0f646024f978c8215527b9c6c124fa145279dcfe325b93cde0a184ca9e4f0c0c1754d698a9246ba6abc7b3276134462148d018f961cf49824c05822a301440c8e82987700cc6044c05822a4d5408a807f24dd285615d82bd2125166694a80828267141c83141158b32045461d83cb1ad228546b341158b3230ec6b480b31e4e04546028d01002604cc0548ec508463f5c2a5822d1dca1edc27c91889a03301461d8d690b3242bc72e4c05987635a405981151e4e166403e8d570026476405380a9084634446808c05092a3cda680c0b30a4e05040de90a5020203e467f8d0121b5355e61d8d571ad130167c090a51e51045661d8599022a056c72e4115822a30ec0b38f270b32301479d8d118766344279dd0a51d5130160098c3b180a35a208acc3b02ce3c9c6b485990766424408a8ea31e7634467958f2f0832344279dc49500fa059c79bcea51d5210648d841159e4e30ec6b4859904d63cec79b8495029202cc21180ab003a045473e4f3b84d6108c8628d369e6f42447514f278b323a9a6c0c7b3224535b62108167015d04567eb822d04024ecc3d7800d1f5e04526b4c5991b4d331e0178fdd041243f22ccc3d90b31285601b903c8b3330ec9e08a15005e02cc1d993cf198e35a46ab8013026647642cc840d1ada13fc74285851e4e10926b6cd6d0b0a3a126b6c02f0b3210341d98d6d278636026b6c02f1ada4ad22ccc3b31e723b247eb854b0b0a1ebc2cc93bb04524ad47984f27a74e1f22688c5851a2236063d78fd69adb08a47ed4d69a412331e9e780b31aae004c8ec8d69081a331c214413380260054059815b02664d726b4d1831f2d355e05992ec942b30ec9e08a151aae35a405993ae9ad7150c2a88a369aaf35a46ab8f3b22c243bc79b8f3309fe3e7c9d58f269ad345746984a15942a35a46b58d8127a135ae69e916121de3dcc9e48f6c9ad328540598d6d22ba09ac8378c19002635ac8488fd7274635a26b6d15d1ad9285650a8d81279e4f468528d3ea79f02cc837801325d93e5632e865909e936060598d7b806e4bb2602c0b320dd28566c080b3180a0f846bd85f3142935ee9e78f951af54f3e0599091002641ba602d15d0be6011405980ff006e01b48ae8c04a79b15744cd4c05843243bc6028f95a75647c26c3c7b1227930167ca855d1809360605993cd0be64f3c6c083e11b0e47642ae804d0ace2f8a9e7c0b3008a458407f80371f2e01b42ae8219180b15442a48c04a79b02cc8ae8d8104d630628aec0b322b94f061ec93c11b4115fe2ae857ea797142c21653c9a3e24f1e3e587b1276146d61138221065a0cdc0e2509b900e16927e2c657091930ee84d8c3b1f8a46d473e53c58d12132a8dacd371d4e00bc7eb854b045a08043dc91af0e7246d27ddc43f087a3eea9cec3770da93f1661d909b1f8a4e729e1cf311a223b1a9d3ce811a22395a91dd34b1e613f169d3923b1f8a4efc2058e7aa74f3f1491d93a71aa148ee7418fc5a4123f128dfc40d18113f1673993c31f8a4824663880b00ee3db27e2d2092786331c8df843b25c61ee439c8fc49987330c39a51bfa69646fc91d8f729f8b3f1474e4499990e320c24c8e5ea77701f49dd53c3a41234f2088c14902211f0e21787c325954f069048daca77f00bc60453bd805e103c60451bf881600f46395183a3ee331e3e58cc38f62448a639d1bf00ed30ee84d8cc718e630ec67d8cc31fae460c3db4c73998e426c6399209191d4ed63e587b11fad4bde21186590cb609ac97b4cc7a77a4ed46638da6a77b331c75353bb892a4962663d39d276a331a852c58521494ee63db93b789f216929dad30b01624eba9d9c54b235d4ebe2a885f30a8628da9bed2a71fad468e2a5937ca14b00d42a5822d0b31331e9ce909b1ce64ec43d987cd198e4d2c40e8f72998f4ec43d987cd006e10848628247198e07fc85291a323ee3cea852c4212149468e3d987cd0f6e1e0c214827b1016102c11492ad1ed9331e21090c5234600dc058804504c601b48c393af198d4ec601a9138a75f01b48c390730406213a9d6c81d2757419489e539da73a36b26e7d34b1b9d4ea606c82eaa73b4e746e493a788164e7e01a8c08a73b426c904411981560fd41fc8421004e089c05380df023105de0bb92d0a4133f5c01a854b045a1ecc9048598a6fb16142cc536f89da1c6a84dd09b07b20f3c672518389f24dbc9858d00a137426c861c3d91acd426e1ec9095008a0f2c01b80b100de430c188939b21360b94108509b808a0f2c01b80b100de430c18892e121360fe421090db014e)) (q (ReplayFast.packedGroup 6 0xa9615480631b59083601a82a900c60a940ff9095041a37b46ee854b26c5083603182a5212a08340ff803513fa18442e349fd80c642541548b7d0daf4e147eb42a5970631140318da70552018c05c85e313fa2df47eb8c910f66096411487cd054a0e9c36b4b7d9b862df46fb4c91806a468a622c42122f90aa6154919b00c6178c6488ced188a310c12c876e99db0aa46488063233642540ff803504b2164c8f3876f0c2230da648c0b9008a0aa48968017170b09648a4481187720fbc1fe85bd192216ea154c2a922f9171e61b8c3510210aa601a82a903fe018c8cd90950bc6171c6f78ddd0c2315249b145c78b8e018c8cd9095084210242f68b848b8f184411491331f8219042a9853720790aa612c8063233610842f180450172029c0a4861104520aa42f69095081233b46de8def1bba37ac6f893b10aba1aec28487b70f5e1fcc3e285c707d21372676c409170b4f1c36b46118c22466c5c1c063212918468be80351706466c03185e3084236bc6d38b850c2213fc9b58da4970b00d46e08df31bc214349b54611806a36fc3088dde970709648a480450172029c11b8cf7002e071c8be84210b2633841bd817501b201b40ff91af0a7a4f3a5bed3b10f661f349a549fd881e10346fc46d7884a1b5c9a585111bf51b5e6e287751b811846283936a84332df458d85731701018e10c804500c648048b0927b103200cc05c85e301fe184436b822904b240f40538017057a058489d8cfb1a2e33b46878d0b09fe4daa36bc06301fe086493d8819006602e42f18ea71d764ec43dc87b30e8a1f340438f9f024a13f49ef46118eda018a10cc063017208641148611074a09642c982ab054a479c640918a8c23178c0319161008a480407f83a50eda086411487d724f602e412c85932292029c15582a523ce0724106918b060a180c3088657089a122427e93c7084908660318219008a48048b085e313fa0e9412086d71d521b542a48e971d4a3aac2ae86bb1706447c5c249fd80c603fc2f191610fae0864022920124f602e41d2876d0dae27f4926904a93fb3afc4fe8eb6a097458493d803327621ee43d987450f9a021c825812b1d661dd4756504b9cc2412c732524d82b64d624fec9fd27611b5e2f686d6a09714147cf4d698d6a100c6b445a780661cf43d88081077e0ef409285a69ad34db423890d48daf1aac96b89ff0dae1c7423e87189aaf1494354871c814b0fdc052812282674e9c91e40638172011493d825922fa0fe421080a700c608a481e8017026607fc01985e31aae35a42a493a11f263ada6b4c0330a9239d49b18e6a9aaf08a4111831927621ebc2558faf1cda3a9472e812719f904ce114822306f601b406c93f280c7096402280b9043249ec09981ff00c604640e38d68826745f412c8421081202e493d8819008a355c0368017229204ca6abc21904b245f402280b9014e1084204927b1032018408c80211aae0dd415282370265355e06c803302ea412c0438d570e7d412e1fb8125245540f68be82592095086610c825922fa0fe481e922d802e2fa210cc25924f6178c92693f5043202e402280ab07f2479c91686030c1e195c2a98a13142e15ac50853f5a49a011405c8071002e452286ac6b521a9493602280b9015610841fc8409014e49ec40c813304520884111801706f649349f9c4ab02e904ce7538e7302663ad2916c0450172029c11b8cf726920dec00b922ca6071a8c9814ca58a1a32929f8c50f1ef94fbe73581271cb54fb60968ea297d308cc1104be3a47e020a5a2cbe917c615cc5a253eba37204829f4c04122414b96972881927621ecc3e692711d4d4f460aa8eb4a5cb20647074831829620c49725257a4ae4f442dd53e7877e0ef42d3c53d0876169a910c40b24414f960f981f705d5465e1929196a7a3164c9e853e3825620ca9f0c241276d35fe8e08d790a0a35fa9efc3a503894f4e96580d327a54f763ad80ee9c37053470d4c5798aa315c31052d784824b5a9edc3ff099d4f662078e50a7af0a541458220a7ab072411353d38faa03ba9e8c3250b7a340e3588d0284af095c9924c6598ca0efa9d7cfb1275d4f3e35a84030b7d4f263448356a7870c641ab42a7848e07fc15353bb883a125c0aa9246a76f1ad42d353b3884205ac0544fdf8b2e3f7a9d7c24701414eae9a293a7a0be492a69cc12d1a713c9e15c8f26a737096c84952798d92428e12d90a2a20f20e4360415d82ba02ec40c83cb220e49e40229201014e05849cb80ff221620b432e86030c22195c245848d0a4e11329cbc3d927354d761ee83cf1add4d6609a81baa3cf0aec15e8226a20f09640ae49fda0ca1dd21d5c0bb1832097c29081671f2a4764026842123ba27f41d591e68f1b02ec12c8c188eeb141421241db86ae1e341a8415d82ba46c4755935903fe150c1188033074a076c8d487b70f7213e43bb87450b4a0784043868905820494119835a83b708c4883935903fe150c019843b26ba20243ba81db038e4bb29aec819046246c42a185a50d121a3410583cf1ec14d6640c83cb1006442c8d88d36a5db08cc87451078466441a937d3b70e85441e118815d0b3a17bc2a8854316fd200e1ee88188edb149c07f80c30ed9082e2938f3682d3152c9dc8fd682bb08c440c927924de0f2c06183ad0066150c1ec83cf0a5603fc03a81c5220e) (ReplayFast.packedGroup 6 0x2c3c050811514c230ca2aac2bd057646da050ca6107f20af415d80a1048e1554614824d2126310a2aacb0f07f2172c6278c61045e15543e5873d010a493c0928dc3189915562aa85cb8142091c58783f9057a0aec12685cb045e424c8f38cbb0b06308c041924f0002306c6574c238e8613e42d1854b19b5172e15e82bb21263452050cc6d07f209cc4e582290b96312c2088c231f3202843a1873d0f061f2c13e81890855308e3a4874f1f621cf43c187c9010a09f40c7842a8b97298416c82dd186230a42088c2f01423ec43e492fb085630f461185ca985f30a40a58c2e9847351c0b84c1788463e7484e80ac961f08ec577c2bd0576425a573c3cd2411298611c83f904e6272c41583f913ab09cc08a8c7493970b6c16c82bd0576087c112859704e120ae15e82bb2485187e7d887c910390fe6638861d0c32182c30f8d4b18da37dc1fc8c6118ae15543e587b126c2314a2aac61d0c3e182c30c881d18ad0fe620883f91056052c093855504520af415d803101021cec9d7821e8aab0fe44158127010a305c208814b0e763ec404e80390e7a1f2c16c82dd020e05c4611855500ba272414a89d48aab18743058555057229844e589d303a2271a530c61d0c16155415c8a6115e22bbc0e88ae694c3308c02d829b052e29842158191161d308e15e82bf1846321414d88c5004d32164269072984722cc8394c179056052c1fc81270e763ec48d3911d184520ae4158c1700820fe42088c850e763ec464e809c990b321404281251b8532761fc8c1719ae326e1e692e4983710446e18125010a1cec39e8fb10f9602748ba814918364bec683482b982e01041fc8411057a0aec11482311956370c092821f0062091c4158080990b47ec6554c1b85760afc8314c1787f233ac664939710310fe630e860b07f230ac6858c85182e02fc01b8c1b007201048398ceb0aaa4e546644c1b9f62104415d82bf013a45d40a48c1b193a42a46734c1b88223ec404e8149183632ac65387cb0f624d8464d4c1b85760afc09183f12325305e642841118363f8401d8c169fc33ec415e82bb057e027404f8149048e42ac0914c1b87f230ac6428fb108220af415d8c1b0076027c123823f043d32166858c84994f329c64e923d1935342e61583f91a16319a6e2c40523250fe620883f91fc230f461fcdc5082230fa7f0c2d905ba041c0b8814b08220af415f8fe1017e00dc4268027007202747d88c858f92321420892fa9fc3321460b8c478822052c85f8fb1187f1f2497d43f987f20af415d82b921f2051411f8351051a087a3f9c2bd05764e6a2e5cfb10f9214442838c47187e146c6218c3523ee0f3461943f985b20b7408381710296104415e82bb046643a410f82251886091c1fc858307fe02843a78fb10fe61f242e5842b18d61ae427e84f7187d37de6df8c709b8b3ec47d78830985f052415d82bf185230bc0a98123095230fa6e1c2d905ba0aec15f811b237232e26e0d1bb0e75335e15d82bf0292052c0a98c9b2152335a683c2bb057e329c8548d069b7f0af415d8237212d35d612390929acf1cfc3d983d92761352e6b38c711a9631d46ba8c8d103230aa6bac2bd1709359e8808c7098bb049c62e90c09ab70984211858f0bd2177a6a5c0632539342e09d8d0a9a8f04f46854d178c624cf2687c2c70635342e2518cb899f70f646af4cf787b62062676c585238d33860318ce119da34cc03191b11a3133b61e88e89277a33860318d371b4e200c74545e384b208cc2f14cdf805643f2648d1a3231e00048ca88048ec305ac05743d187a205843b04c8f880643525d5c03d26812906210816b14812dbe210918493fb0c94255821f07f2429a043c0310462021c3a184f913f9290612c8233064a431c05747618ec247bc1e8476180c634ca1e8d10107a11836203919887a3323c1e8860d1482018c6a58d751a3a35c4096824104b22df45c28ce1063200746a38b6f0ec21d049254b6f99fa440c6b98149156118366478a41191e0f440318d75048200d42e18063170a164c0e481cb279e158c29e83e11ace154c2ae86490c1a2dbc0e68baa991f018c6228d5a947b00b451e4c45805a08147f043d187a23a2a61bc03d271a44947ee4a41807a44821e8d10100c6369c69b83d110311f062ae83d7040a15143e091d080af0f5c01e820500ae433251ec231146b020c39f876f8e6e45ba2f1c4a3027a465a031c76f00c6178c64a40b9864a2df2031c76f00c602e46228cd881731dbc0318ccb0cb2183c301865b0172154c2ae8a35148228f42a286bb1d2217b466f476f8ede018c2f18e928edf1dbc0318c74946f151451b4b7d846e33da3b7cb7d008a02e48be825907f21dbc916912c96fb44045be80631b452df65be80631d112df65be80310452018c02280b9186e096405583f91cd220743e5873d0102049c2558e5896fb018c6d18c3700c62df47444c3780c63a2a5c1c3f907da45525bec3d3081e44c40008aafa4d24734866457f87a615fa4fec545231123a65698a9903a22aba403c8e903a223ca3e3c0311b45171e403918885531f1c3e64063a202018a152cc8f191a0baa106c3d9079e3d92025c4210095058601a93a080c7018c2f18daf1706083415280ff008a02e412c80a702c245f41fc91e70a96480401a8063192208a481e801700da44ec0ff9363186d)))) (q (q (q (ReplayFast.packedGroup 6 0x1b9c4f049b193ae27444ec89b083e74a241a0833d0b720c1c16f81f30bce03fc1d749d99d6604ac6d849d193a2276408489bd0dce270a4ecca0b0dce28124e8c9d10dce27624ebc9c1141204244eb41f3867a0cfc16f830705ce0ae402383410b7228cc56381eb18f228042ce832b01fe0ebc82c86d9152a02ac6038ee703e60b143048623019e041c6fb8a1d13ba1a5451f8a490ae6279a4eec835105e208c3cc89dd21e2292c4f48bf91449277650489dd17f2280a6fbc9c3136e27141b48df69dcf018456c4a95860e0d0419e85b9067e0b7c5638a3301fe41641958a95002a018456782c5090a13dc304845a952b0d0419e85b9060e0b7c19f81eb158e28cc07f9059276e0b9c15c804725ce0cac03882c508da181c2b08a950042425a54acacf23da13dc4e78a95143a3b9a0f9c2df05ce07ca773cf091be6049c7734c7987de0ff42df41f383e602aa4edc04d015113de50089db18f213da0f5c33d03da07ac195821e95af0f6c8b34ac7836e1c541d74ac395ae2b0c2588ac69ee719c426c836f1ee50c761b3831c95ab13641b7932295a3432428a4a9b914a009a54bc89d004d2a5654a8a9b15a92a565688a950ad62a5a568c5730af22b42909c3f525f1454602280a69f1f20e49404bf985fe4aca571c6e70dba2b8a518ca3117f215ec8a84bf995aa15f454a4bf38042089a5f7c9ed13ee15dc4fa4abd8aca2b62549c9bd135e13644e24a3195262af2515ca2b096612d45f94a2b97de12dc5fc4a279efa48247c74a1d824a287451849db87da0fc427b49cf944e28ac4ed84d5139d28ae26b84d914552b960cf837502e92b3e0cf91fe959b1b845724acb95962b3436d8ace96bb09540e492f1044d2d661f783fb099128ce388901a87e70fcc9ed444789b6111a513ca33144e136c4e84b4596ba2d142b8857d16b147fe1ba8b5a95672acc2b88ab4a31f16ac2a64c0b8cb20ddc7934c0786e6196c0fc8f2696bb2d14605857516b92d6e8f6817096af0c1c0824b4380ce041255fd18f13452a4e5498579157d2b6656c8b4296a744b41f04ad995b215b42bd857716b52b6656c85710aea2d5a56ccb530afa301a54dcad90ade2a6a8f6d3eb0235479e1fe8025044d463e2bc88e098bf12dc25a8968823307240268118943b12dc25a8a1c954332dc6208d0918be33e466c8a9f87b24eaa12ec04d04ba029a4ddca31137a12c44dd4a319386288c2598a30953b2a7c55084b1153907be0f7918e9e6f07b40518f36a3a31e6c3bc51bd87a620748e692bea37704ac80851b98b2e351a8dbc041268542c634690b0a35f04ec8b550bd80820f4c85e93428cef00dc058809281b7108c022826d00de01c433b80db2619468e20887af0f663ec43dd87cd234e4afc26b8426a33340342ee519784b6434a8cac06b06220a2c10b518f83d6009a8c5c6810d9d45f60f682709fa7108c7e941e18d52132a06fd00d070605cc0bc90dd01be04820ecc593044500160f0800503b1459630d86150959455606c8fed89ce05d2156cfed0559083e16f82d1041d44ee2088831268940462059010a257469c3a89220a24b143484c44e58f32139285ed1cd24e1171e2e390bca2430ffc8a9405380a6203c39a511d8822404603c90ec80eb0084091404980ea01c402491869987330c92f4df78cea1a4493690548d3307b46fb46958d2a17ec34c439386ce3fca1c7c393058e0e3a609c6f71fc1303e177901124252f465e88c0f18262f4a885d34b0ea245d27e1c02d04023f0a5e8c6b917a132be17c8cae99230f3c6484cb1847632c2827c50d209d1eae1ae87aa99770c3c65d45cb827e172a272c36909c9336e2038cdaa13b165c84e4cb3814232ca882c41f22091d7603e875ca2071a042004057805a015a27dc46909f51f460a5841100761f4496150f98a8a27d2875c26b02d62ac2862c3ad218915fe01983cd0b310aa6101881d0a8a0aa42bf48318f9620c43e450d58796442a866c3d9278e4aea865c03507b215246325081805a42026c0cd810e7d431e05a8114a157080493050a988224efa853c24d20ed42761199374a0e7104460480012409418e1dd89ee8b934bd4865855d0b0a10542e4504b868640f619782249fc317541c086d09f33007400b807097a3303c6098bd09e6f0dfc1384c138dc6304a5e8c6db17a1304e3748c129bef0dfc18241db85a20e5c1bc81da9b8700cc89583c09acf0a2c9134d4b829246f26a3c41f0bca177c36485f89a2b04540634d0b848a4ab2418c75f1f6220c2683c045276533ae20f927899cf148c8754cdb848a1aac9474ab1808a2ac229cc1f50a72159266bc14b234d32ee388903e995f06145ef40db81b2036c0544cab807a102c639c3db18e519de055837f0151139633b831a89bf139426f8400886f100c354928e832b143c0ca40e1886e03840674ca7846a47fa64ec031252932368f69370990b2854636c0310462471c1f2913098c3107c85b4c578d6a3cda627c13f25cd31361ed91f70ea2442261ec0830e7a1f2c9604c318b1e100c8fe4c2f9ace4c12611c2f322c9306e03181148b970aec15c823f0b950a9616d82d9059e0b741524a1585b60b6416782dd161e0a922e5c3a506a10fe61238a14857f0aec15f815b026a046a050cb0f191a02842aa85cb07f209cc58780a1022a33b466d4a61848e41da2e5c3f904e6) (ReplayFast.packedGroup 6 0x23c10f8105067e0cf440d853f00be0d044db811b04e60e540f5c1eb1b450e562cf868d072a0e665638bf1096e2b4a1cac3991b61046e183806100be087c047810507e60cfc19e881b1b420b143018395067e0cf440d832b057201244168015023628c407bcd9f02523672047c21f067e0d040db89bb074a087c02f804701ee0cf419f832b011e26fc3078dcc811f067c10f805f00c2011c19e833f0656023c6ea89ed20c627d229fc21f00be011c07b89b1036e26f2047c08f012a00541f881210a7d26f619e833f06560d044de89bf811e273c04a49bd937637d24d8c21f00be03dc19e833f060e04146d6881b806e023a18fc7150bf1087e18381b5259a018419e832b058a18fc10f8c0715b1087e10f90d30aae2b6202fc061008e03dc19e833f07e6017c0da831f259a26c4518881b13733a340968e6893634b2403f87a31d21206e40d8543170215f458d47a3819a306c064431f80c20fcc02f831f036a0cfc9668a30863f011c07b831f136208bc0da92cd259226f218fc1b501ee04b41188e7280bf0c1c4e281b7020a0d0419f833d063e1d644e281b707e6018407b805f0f4626e44df857713811e8e0968e67045e39ca3acc9f9136612dc4f7405f836e018c1ca8047067e0cac1838049002a017c8f6816d1461012615c8395058a180c4168048863f27140db83f3008e0cfc195834113a226fc51c8a1f140e28ec312867508d21d64514831f0f3a1e8c96549d186820cf403083f317de011c07b89d1142e288452483bb0b3e3d524e8c33d00c20fcc5f78577068228642cf89b0938b0fcc030833d17de0cfc1a089bb008e03dc4e282311ea9273e00b92f2938b0fcc030832b06824adc0f589b10b3e28e450f8a070dce189433a933d106a20bc41187991a1e4aca4d8c04701ee3aba4d7c59f1d5d14fe4f689f513d626cc4f789c90776042476843f3860e18fc162406189060cfc1a0847f135e26ec1f983a500c20cf419f89af011e0f2c02380f70a7e018c6d492e51d1926be1f980670a7f0e945ab43f3860e0fcc0da8b4287e711b423f8047067e0d044dd853f18160fcc0cf839709ea273c6848f2687e70d04195833d08fe11b419f89bb0a7e302c1f989c5008e03dc030808f0c1d0fce4f889f913d627cc4d783f313f620bc26a8f8e8a7f0d0419f847f13762714236804701ee0cf4195830705be26c403083af011e1b6430789f513e227e44f589ef07e61954217862d056619d441a93570f4614fc22049b1860e0cfc19e80f7008e0f2c23f846d138a0d044dd82df033e0ea44e880ff0656275c1fb811f1361275e183833f067a03dc02383cb08fe11b44e2834113760b7c0cf83a913a203fc19589db13ae49144d8c2131361275e16f83cb060e03a44eb89cf0da6181416249d79af237cc7be8e4d0056481a4e8c095058a0fb41f8860509e61b4c4e78a271ea527164e28341008e03dc19e833f060e2744027810493a311fc4eb89e713a1018618380610209279e23f811513ce355406589ba93cf11fc1e5806700c226ec0478f3318da37324ebc47f1e3a3c642a284fa93a3152427d8f28938b11fc023833f068206d44dd8e7e9387045478e49bd84623cca4dbc33f068226ea27dca2b158507de27d81c903ee087a27bca9d136e13dc5bc49b7896e12d45b849af8dce1b745c5460f845608b46fa44fb83924bc411244f789662dca1f9c9f913d627dc312933c860b0fec01341eb944628ec1dd8a18808f0cf40f5847506820cfc1f9832b246e011c30183070589011e19e81eb036e11d41a0833f07e60cac1838525008e13dc1d7405b806e4ab2023c30703d60d0419f8475060a11fc1f9833d06560ae41ca8f27008e20b427d805b16b913ee7cc822489ef0dcc111430583d606dc5ab41eb867e0d0494484ca81ef0cf419f8341193e03dc9db840308ea133207bc33f067a275c0f981eb01ed07ce01b906c83d70c1c1a0832b067e0cf40f58c9f023e0dd44e840f789f60ae4183834106560cfc19e81eb1816275c07b8c9f14020c140f984f7135e2a4c4e189b7137e26cc4e289bd0cea0d9c31686dd266e4a1436044f786820cf40f58c0b09f60ae41838a01193e0cac19f89d701ee0c142dc82a300ca019c4f283731e4e183c32b8abc83e70ae41838341067a280464f81eb18160cac19f89d701ee13ec18285b9146607cc151806500ce2b6460389e483e70d0419e81eb181613ec15c83071402327c195833f13ae03dc0f9830586ea0c14278817483e70d0419e81eb181613ec27b89e703e63c9a4f3c65d139e3104684812b195127960648059015d13ee1a0833d0b721c5415c832b067e07ac60589d701ee327c50084fb03d60c1c4e8cf270c060b1207bcc9f036e06d40cf839701ee0ea408f84f713a1275e0f58c0b06820cf464f833f06562d5c0db81b5033e0e5c1d4811f09ee3c9c4e8c6570cba273c6548d1313a2275a27dc37509f614b20f9c373264907ae1a0833d03d616e4195828f03b107ae9448341067a16e418382df03d606d41d7833f020a016c83680c900ce0b9c15c80470e222b1c64f832b090a07cc070811f014607624f0d3ed1cd9277620690cc83e731e48ad41eb83d60d0419e85b9067e0cac1838a3303e64a249db92e70b720b7c5638c9f020a067c1d4811f136326c44ee89bb943a26ea4eecd491dd23b1c10489e713ca)) (q (ReplayFast.packedGroup 6 0x7d45e08ba1160a29d45b882b10c56078c0fc82c3171e2a96307878483eb05f433786150c0a185c32c8215154a1f7453b8b7103f207d485c47dd8fba2c345d48b8981a22e0e3159040954b18543278aa91572295455a8a8905621b9c5b892d103c607e4552881e966319bc32f834506860cb419e8b3116da03bc548c573152103be0778b818ae62992077c0d101de2ea43eec6e7096a1f725b6c32d0ae62ca2598cb6d15d103be07786e70ae62cc25b9c0d114452dc62e785628b6310042d885f4954b183c5524b6d8ae62c2a5b5c03522f52da6996878496c717345abc5b10bf12d0e32d81f905d52d062ed81f90bc12ce629c85650772009a58dc411106210aa572c0d915c92a4e7c787f494972a4c5254aef890e416c2464ad98cba3f12569c25b17d10dfe0f6837e959f059c0df4ac788222f8a561cbfd17fe1ba45e645298a524c7a55ed23f26092abe1d48ce6893f080c3084449a006127c2249302953b164c11d9310952b17a490145b38dce12c468b45a98b5216cc2004a9395262dac36d8b6895271b8c36f8b8894972e345b686e917152926355823b251d28fe1fe83ef048a28ee51885bc947328c41228c78946b00bc9c8433386660892519c3cf22b11a9634d86a5216528c635086b1216528ae0e48263269128a60598c4e944f05149db4a2581ba116a511c36720aa055c3b5c76b0f4128861ba81788c030d7c90645318c5a19cc2988600901b107c3d79121078920161179189100a20347d887451f96000496e4a1f87a62aba182c23717063f5210ec21d0609187e30f91a6943b164c203840094331bec3684a178cea0c72505c20921cd282620890cc878b0f343d787b3078a1f3427e9220940f04540654a05848e280e11e934894030f649aa49fb880e08f433b49f987b64a624fbc58f0bd23f3a4f9c031146927c61e7881893df492405449ed883e179c85b49eb8962061c36e8f7281df03bc81292d093d312d42e547dd86021894990418185f606045ef44478c52111c3ee866493cf0bec314818517b6279680a82c293971bb44e549db861e40fa4ebc37721b927464f280cc939f063c25a8fa32429272e17d818f24164aca1bfc37f275127162178444937b17ec2ff84429377034c079484189b60dbc22393230fc621024dcc2f90eaa1e9c7d480ea9363045c0518172861318fc18482c4901303440c392d48ecf034c078461381a610bc22a901701e1172e31782c30f161cbc3ec8837088617fc349454fa31640dc2de43f98822103c6cc42bd82ba31d210bc5530b6d05760ae83f918e1057663e854f18e202840ae8217057a4ef460a42bd8142172c638421798e20af415d8613046a085a309c54f18e236fc152858518ea184c4048c388c27471c152454f9362324a1fccdbf054908662a28b54842b08541148aef04320854114882d0be508666df821918fa172c0504219842a0a941188c2a842f4bcc8c9421587f2085c10a82bd170a0a9210bc59d07f20854031854f042e17bc10c9101253a1614309881921123052309cc3319be308210cc3f9042a018c4dc8cce842b1d9c1fc8219187208d41fc82150ece086461c80bf006e0af415d92f3012508661fc8dbf054a33b42a742158ece153c1fc8215187236fc67682a4842b1d9c66782170c260fe430e860b05b60b3c4dc903f0aa608544dd82430a9208624ddc9b9054a085c2ce85ee9373153c1fc85ed184a48cc1524809942a02840ae8c2a8ecf153c50a85452312201440487bb0f661d9c8db8cc9272e3f5a2a7c3f9042e18743058cff014228542ce89bb184e030c4dc82950a9e43e24ddc21719fe26ec62183df190926ee10b83f91376440463149bb842e4bfc67f49b9842e33fc05083f91372172c62149b98142435464249b796722d8c36f86e90dd6300a415c02b215d1d9e6298c9118a91076126841d221d0fe610b8b0f0be5085e4db882b054a1fcc16782db07f2085c4db861d0c161d9c63885450406153c4f14767857a0aec3b38c1f1982028405989b918a11d9e16782db042e080c305861d0a9e0f842a2929f16810fe61fc89b7161e1d9c4de89bb0fe631424ddc2bb057a35d44dd49bd806e32fc671809b014126ee8f987f319810fe64db89bd161e271405e80a119c6010420b83f913752716152861d0c1615342a2823913e9270643789bf8dc621aa4dec555189526ee101910e936f26c42aa89b7187230a41fc91f3186926e66ba925a936f0fe483b49b18aaa1fcc15e82bb1982314465f8d7523e520b62aa89ca8ecf018c3b347698ae226523b3cc1b197916963a1839909f210ec9e285a48eb313b41c180e50da6185c22d460f86d603443c7453f8a16143c77843f38bbe1b421e0c3b90aa50e66019905107810e561db83ef099a1132183c6872165087e14f9119075d07ae1b9828d075d05b61b9828f075d046e1b2831a820b0ddc3694015802a0c1c7ff40f786ee1bec1d7408f9372368a030c16d01ee36a200ad2890029017e06b84d702ae1da43b387e10f36114c2ff831c809339a40948e58808f15147aa4015867e0cf410f8307011e041440d804700be36a410f833f067a0d043ac8307011e041429f821f00c20cfc1a0811b06ea0054024859f073213ea024c061043e0c1c0478105067e0cf440d805f068207aa00ac33f06560c1c0248063002a2b3a08dc061060e) (ReplayFast.packedGroup 6 0x2be2075c2f306ce04240688157242203aa1c9c3770dfe042c3418fe113ae134c27481ef02fa0a8c0c18343067a0e4c5518a51244a2a9a1c9c3770dfe042c34186d10b9e07bc0dc80ef00ba0a8c0c1834506860cf41c98a8d155a2b6c5648a5905e619d428987f8872701741b283430dfe042c4eb84e906ee1a0c36885cf0efe07bc0dc817d01de0acc1518183068a0cf40f485d30fba296c52b80d707260a8c1bb86ff03060d0c19e8a530216275c27481ef03720bc44228a4e8fbb1f7455587fd05fa2a3c422c83515dd1ff60fa87f98ea619f23eec0d105e607d48b145d39516293454380d31845031e0f783a102161bfc34180ef1fc2174c1518239018d1dfe329865515891c9631e89da87271c943cd83928d9b195416687e308ad174e37f83770cb2085424d85d325dd1a4e33a8a228c6b0424511449b893602ba085c22905461bfc19e832d06860d1402e80ef03de042c5b182a30dfe17da289c365234913be1799328823f12dc72f410b823e06e415183770dfe060c1c283ef099a13bc9ce86d10c0a19bc1ca810b117e228c4c6810918be397a085c4d307de13341d8811f02fa14bc8f382470c6a12cc81688c910e6211445a863105e64ca47588e5f1cfe1e2c397810b04fa1fe441b877f0a26496434b4635917621fc2d8c10916e514be43890b5112e22b41798809202a4ca2277c3ef07ea4282276cfb9265107be11c82a30dfe03bc064855f0baa305a077c343065a1bfc1bb82a303460ebc16a80ef03de2d6c510802309d6173404580c883df03bc2ea81a306ee0a8c37f83af06160b541a28343065a07bc36984eb09ce433c2768b570b9e17342668049114e15cc449404980c2091486380491d1913b61bb86ff05460cf419683430306068c1d782d501de07bc36984ed09ce13ac269830f0a5e1734490888b1156262c277897e8a5f1bfc1518b5683df175434186cd0c6903be0d1837705461bfc1d7830f03060d141a1939d0da24ac407784eb09da18141ca848880bb1bfc1bb82a300ba068c1d782d303de1754051827083df07bc02e81a306ee0a8c37f83af06160bb416a8183068a0d0c196833d0a5e1a0c2d8939d0c6b05d40908021212516c615183770dfe01740d183af05a618545b881ef06160cb436680ef11a215cc499452f8da61b4427584e709da173c3ee84d30a5e2aa45d08b9f031a034c548452f8b9e14bc2d8818d165215cc5e045b191322d8a297c5cf0c560b0c3c5872d265e2c9c2b98bbc83df0ddc15186ff00ba068c1d7830f03060d0c196833d174e29e455b81ef0da6134c27384ed17862efc277c18d244907be1bb82a30dfe01740d183af061e0cb449b868316c603be340868305461bfc9ce84ef0b6101761a28343065a0a8c1bb86ff067a03bc02e81ef174e2c2c55b8bc705620bcc0bf80d126521e143c5872d01d6013c29786150c6a2e540fa8bc50b9e2f945b882d303f617d482c8d6d048a031a31ac6ff054617542afc23b0be914be7f086d1172a173c5e281f58ca62ad20f7c05d05460ddc37f834506860cb419e8229061e41640be81b903de1a4c31186050c7a18ec3698fe10da2134c2e1852f01a207d45548ba917422e8c5ce84b522ee2e7c235856d173507d6068832d0abe0a8c187905902fa0cb40fa455f85e60ac43298b91058607a455241f58ade15b431a883503e914be31d862315f62c145448b0d160e2bdc17984b50a5e0b0c0f487850f161ff439687630ff2157c0768131238a144a349c6ff13b507d617981f5177118d61798b2b03eb406431a41ef8dfe0ddc4ed86230c0a1b442e78bc1174a2c2417982c3202a202202ec0ef05460ddc37f8183065a29e402e8a770b9e2864070c60513b5017637f832d05460ddc0c180ef14f20c3c82c81b914ea0cf45348a5d068629541a28a7b0c6212d40fa8a6f00ba134c08286050cda15d4532405d865a0a8c1bb86ff03060cf45348a5d01de29e41a18a55068a29ec318830f20b206e453a84b503ea19643498a6f14f6295453a84b510f208542658ead090e42ec22c80e105d615d453281ef00ba084a349c63d197507d6235847714e629c406b92a881df0a8c1bb86ff03060d141a1832d067a03bc3698fe10da2134c2e7869302fa06e40fa8a770ae229bc41a8b8083eb0c040fa883515662a440688b090ae22c0a548c30117062ea45d086250dce12d456886648d270ddc37f82a3030603bc36885cf1fc20cb419e83af05da0c2c34981f583ea18ac158864f05861e145488b2d15d22c7455ac1e90c1d2a4631582c30f0a0ac4327857316122e4c0f2860e8d27173c3ee4183836a3ef2077c32d067a03bc17a830114d103be30a8343065a0a8c1bb86ff067a03bc0dc83af05a60c2c5b881830d261f76532857314ed1a4e3498ae90ae62c22349c17f01a22e0c0facb210ae62e920c1ca91156903be3378615068a0d0c19682a306ee1bfc19e81f5075e0b4c1858b710d2603bc52a8ab51512061c59840ef8fba297453b818301dd1f760c687dc8d270a8c1bb86ff065a18540fa83af05a62dc41858b6d178107d61968343068a0a8c19e817d03ea1a4c5d08b05171229d241ac06904251a4e0be869315522ae452a8a890dce4b44413872d0cfa013c10946938cde1f745348a7b0c561b9c25a8693106a07e641192d083eb05f430a864f068a0d0c196833d1662))) (q (q (ReplayFast.packedGroup 6 0x3a1c1fe8025046a08841239204906304dc4188ef70506296c09b88311dee3bf4205802518de1f247d88a051c42286c4fd8d4c943704dc4188efd19563bda502c041140a4a82418ce95143609cc41885f8947f0fbc00c809306860242418c13701420064685913f22d604e464c8a390a7a3a8420583cd18de4e440178eb31a82399405888311c25286e09b80a11436326451f4a1b826e286c5268ef714b748247884a4d9436256c139813707fa00944348e95022a032c034806711c22224526808911ee09e481e8948949b0fbc00c8023012e22a40bf818b118a252419682e123fd286e141886914363d1c1ea8d65016238ec526814502723d5c76c8a538a1a2c6a526c3ef00324bf250dc28304e60fbc00c83cd022a391497e8411028a04e47b88c3f1dbd0a0e09b8efd079a3bda09bc2831d2a04dc5268a1b14a602cc05e8e4b1c8a32ac6964a5385063a5409b8a4d143637c46f38d9b016e32ac68f4a4da6ba02f46f883cd1bcd286e50d8e870506293405e83e10426080c46a4a4d826e3a545048df0943704dc74a82830182030c05d8d1f1b3626f60178960826f3a541418a1b026e030c4de91471add26f64de8283026e030c50d80991d2a4d741f092e50082287c5268d8b0bd2256a526c041082231ca4dec283026e030c50d8e95228e35da09bceab1d2a286c4de911d024a293421d807f192e32641f783b9026e39944ec8527089104de74a828307f60fbc011811d26ce05240d28eb9225604dc27f87d494a34c0c2674a4d879a105c019917a937b286c7b4841119e233bc7438e9500660f648989391137a08a429e8a3118f1286e7508e950506293405b8a1b1d0e4514115857f1aed293674a93ad1c95286e74a8283018602ec6968e450c2300f48a142838c223d4452692910c223d1c50d8e8700c638ec0208f51149a29446ed8a1f18da3d7c1418f5c94a3286c74383ef2325184650d8e8707de00648c886111d56293452893b094330a5487446119d56293450d8e870032007c0198a53143244b403181ff0c2229662088a57806629562a493908c23394c3088e4494a73aac5268a1b1d0e007c84292e514320a0e1fa83fd0bd20ee400c801f225a07c41414a519bce286c743801f0f5e1eec5288d9b00c6420c68f8bab1bfd29467558a4d14a128ee1fe83ef048228ea528cde707f60fd48d183c51bf50a0e2ef82831021293e74383ef00324642526ca4d26ba3d1c1ea8d64949b006400f91269437275c50d4a23a4ea4a4250dceab1d2a09cc43485f900324eb489f8de693af275c7a88f471a02207250cd35d2521275e6178a331ed126f69aa8f7892c7379c68f8dff186e37f24b0c20507ba330a499c0d3060240cc33242e185aa0b82468c593064a08ec03a8224908b00941124837826a20da091c023023a0cdc091483782b632c23fec325047648e23bac40d0ee91fe675187dd9d56140475247d59d661414756477f9b46411474646978cae12122fdc5fb0d8107ee0fd85648d2b2fcc0904693845e107412680011e750dfe13485970642089a188c31106fd1a0e26a88391fe24c8c165927e8c0f0c2c14f90588bfb1b6c338921c8ba718ec2a645cb921a1ba448545318c4a483433282cb204d144e37486e316c9111606883610f1d0fc621787670faa11121c9c6250dce1992143c373050e0eba1b2c2f30c6241020fac70713b503d60758cbb17d503be06992d481d718f45ea86390cce03ac07780f5179103be31f8bad01d629f4179863d17aa199c158863b17c218e45f6851324321e143c5872f1fe21f64298846717b212c437585ca81d718f45ea80eb162218e45f6848117b212c42378bd70c460fc495440eb8cce19a431f8bad0c7a2f5431180ef03ea2f241ba819f075e0b0c17880ea83eb18f45ea80ef0c7e2eb431182ef058503be06c846f17ae10bc31c8bed09022f6425886690c762f8431f8bad0c46182c32b87850f161cbc3cc87d9106e4ce42208ac103ea03bc5cb8b4306fe2f9c2b78b4a83eb199c31f8bad0c722fb41ba837b17922eec1b28d1681df199c31d8be10c722fb40778bc906ca150c34a40ef865e03ba07ac393172e18fc5d682b10c762f845f6862f14fa0bcc16187850f161cbc7f8872d0fb220dc0fa853108ce2f6425880f5137a150c34b453194fa18bc21d896112c62f5c2438655085e034c3ff8455259613f429884130926453426e41f58c7e2eb417982b10c0e07d44048be717b2119c5eb86550c1e078c2b24513a0362eb41f881850a262f54239846117b22f5c26b92248a27406c5d682f30c6e41021f8c0d101ae29f42378bd687270c3c4ed86070c760e4c5a58287244d0e4e5f0856f17d648a45f34365862a12048028bd90dd62fb20c0c19b014603220abc089019103be7fa8bba81db051c970817080bf035c26b86ed03020bec3d488230fc2017a075cb4b053a286a063c63b1975017e22985fd0cc901761bb81ef02161bfc4eb84e90d0603bc7f084d306860d141f89067095206e40be805d0546060c19e8229018e013c05e839301d6017c52f8a63096a3a8c74c8da90afe3a3202fc1091cbe017c53f84b51501017e084836701ae18d433a805f150903ae07581570a26042457a8b0106ca03b499687528a27397c732850b1cb9055e57e8bb30212034434940eb81d6055c1b2922516262da42774157a44a) (ReplayFast.packedGroup 6 0x406c48e8631026e0bbc37589870902221c161878b1cf21cb41c380ef08ce25ea29fc13714f20fcc12a83b9133607c42b282db05a60b7c53b8abf154a25241d78a310d5e06e443443f38a7e16442da8aad0a7e16442da86690ab209544c989a312920c2c53f813707fa0fd44d286db13fe08444d382df03da0fca53cc3fd07ea498c53e466994f2268a2daca77061e25222c8c53f026e2acc32b8a5114ee2aa43348591156a264c47085b50aea26944ad86eb08fa262255ac56f11c12ace29f8aa5155b15ac4d14aa5954a268a554c31314ed2a961c281370cbe258c4c98a7f8b6a2042537c6590cf242ca525c94b10a715ac4a2453f84aa29bc1098a4b0a7e170403488610ed315ac43545c18b821da44ab45c18ada29fa29fc25514de292c1fe83ef21fe16fc189821105be359c336863d0c0a188c87f901b0426013c2ac813707de007c1fa85f724261b4c8c688531556170448d853f110a2a945548759015d14fe07f84810a7e26122e0c56d1226075443e80ff090214fc4aa41d58452013c7448e8b1552075420591310b82368a555c9510ada25aa429c66d0c7a188c80d8213009e007c1fa806900d602ac424885310b62aa61798e891d1638141f891bc954b246c4b5888512f20bcc1f84a6f949629bc2d78aa50ade15cc2ba8997132a255c80d8477123625ac178863107c211ac241804f12f20fc44424aa591ba15b42b588d511c611dc46b88e507f60fbc23e84c711b612c47464a6f949629bc55288dd0ad6238c80d81d3119d2a962b78573132a406c551c1cd123529be479856f1199292e5258a89149e16b42ac8a4b151229cc2d583b90aa627fc31186490c8e29bc2b98a9f839a2482537c559026e23944718a6311ae1b6c37385710cc6239c46d8a6f06ee1b4c27083e100ce236402783f110e92a462b9857512b92a3625888a2951701a41f04a4b95164c3c2d585ad04aa04dc1fe80250426292c78a8a8d03fe15641fe83ef00320fd42f282471ace3f941858dd1012602f40348eef151e0e1c2b8894a951b17541104a4b84aa2a2c98781370b5616b41fe80250442091c13585d51ace0c2c5258f1723e6388a525ca4b04260064546913f25d601a4547857107a6252c1c38ef0951f25744af86db12c92a361158dd323e6363a545c2550bed172e2e588fc94c7298c4724a4f949e213a544c3b9150f18ec2a94a8587c22a06241806c94ff15ac4ae4a7d8772158466593cd19b929ee4d1899b14f315cc470459187de0ee41db85530b2129de1fe83ef200a40fc31d85b694a30b3c305903e84ab04dc1fe83f504aa294466e85e924c5294666586590cae0ba432d83fb07ea008c2ae899d13421b6c37186bb133e251c66c83a506620d1c84683d123fd09561fe802514a24f5c12a4a5d94ba267a12ac3fd14a2009400c801f04aa0f2c93a807114eb0a445f4425584820ff41f78a51042a28c42df83b90aa618ec2f4856114de09541f04a7391f223d42b988cc84ab08541fe80250032007c110936904aa0a44538d18700d929be46a8a6992ba29962b9895894c7234c37488e294bb2674374894694b724f44ae86e912bd294613982bd1475275e4d389a30dc6252229fc53f1e9214447794963934a268c37489488d5f1abc4c4481990da06c44c646af934a1b9c4d14235934e1b7c4d241379d2a04dc11a86af1a3e3a846558df08d5f04dc9ae86af22b23a1a357c6af12c604dc9ae895a8d5f258c09b935d0d5e3a841dc88190bd215844ac855d1f1a32ac6c548199f1632ac6c446af826e1abc74a935d1031258e09b83e08d5f1abc52e802521d208d46ed81370b3a258a357cea1026e08d474386af1bb6331c68f46af9d0e04dc3578d6514b641ea357c13726ba4d547434137846a29446f3813713ae3a1a09bc23514a2379c7a380631c8a04dc7bc91cf1ed104de11a8a511bce3d1c09b8efd07ea0fbc67783b907fa33c453186af1ee2018c7228a9f1ed1298e11a8de71e8e00cc52e83fd07de16fc54a853d1ef64e1c7b44a51826e39dc11a8db11d2a3aac09983cd006601e4205813701420fec1f783b9076e45ec876843b024a3acc64c8a5094bf009400c801f0046217a52ec2351b623a5475082290afe3aaa3c4c7890585048e1fd812294b73d1c39e87cb103a3d42527c57310d5286e00c801f07ea028c4f74a0587f60fd49834831943622fc0c888b68e7307c4469460d87b23d1a11ac2351d550f1619d8224846b3a544188e87003208d430680b51c2620c474382352336090c00c860d016a28149ae8411078a35bc0178a4f0f5e1ee43d98fb10e721f3485f916d030e4b0a1e2c8311d0e08d48cd82430032183405a8a05078a293c0178d40878b4d74020910b07f60fd43d787b90f660f147d887390f9a36148d39221030e4dca527c8311d0e08d48cd8243003218349ae83fd07de0ee41df853d225e16ec150856107c22354526c56f12b128169ae813707de3bf46a68e01005e00ec50283bf0a7a44bc50f8f12940b04dc77e83fb07ea468c1e28f0e8507052c30f423590623a1c141823507de009400c8a05017e08fc9568097027229349ae91131d7a1b5c75f4a4d9aca38ec7ab8c471db1286e0c38185128521161fe8844940b20c4527428387de006405a9190846b20c47438137003e3bf411a8e2126a60f447894235826e3bf402082831062)) (q (ReplayFast.packedGroup 6 0x3a442cf88eb0de62be435b88d295f32be47484255869a0d244a6859f11d5011e379825507fa0d6402383c51299011e1ac805d026e15444a280470d1a3a4257cc59f03a223ac1a489108d6f0a542fc433386920cca189c3591291095637986b715f20d2419b831315f204dc02e86e90d120d644b182551fee0a6c4354255826e01743748255070e14fc77a4313826e017458186eb0772174c18989891326247c233897d03a2238423e895b03e20f0c4cd4b039e861a3479f431380ba174c09b86eb1d221a341898047130a237402e8019003e408c240820500da3572189c3fd052a0c4c1088d6727a92be602e83fd004a2c0c57c8313160a359c1104b058ba623dc4c9859f1d212be602e85d31d222c1457c859f100e2372582c05d1d22174c2a288f2960704dc374868906b20ff40128963160629e235bc3fd0d6e1bcc1e2c34f004a0f1235bc6b70de604dc4d486e3135a0d644b183fd004a2064581c22107fa00947f0868504492a1e00f83f5015202ac2ea92b08beb0ff401285f4903304dc1ac896300ba0ff4012881910da17d6044829b019217d419b914e90332a1c40c46b78d6e2bf2580c3c31d112bf602e85d3132e151474845d38772174a57cc3fd004a0cca35bc6f300ba0ff401286390d6e19fc1a7822491330ee42a646f386b2017409b889b15f22bf445586f30dd61b9445688af0c7219e435b46f38de6225c57e830911551bce4518afd11562be41ac889b00ba0edc1778b01115a18e422686b70de6227c33f88af0c6e0b0c44c84e50f092c0657c805d026e3a443468e8c95fb2be41ac889b00ba04dc0128019003e008c37486ed0dc622b445188af11521bcc7d086792072190c32288911536227c44b89e710e211fc2bb889c95f30d6444d813707720edc57c8afd11561b8c45788a90cb22bea57ec35911362be41dc83b70cae22a457dc21526052be609b83fb07de133445684cf0dd211cc4554af79346269c36d89a495eb1b844d14aef87f618f41ca4adb98ea4c0a39cc3fd004a1ce2564c8ad11561b9c4514ac589ce40323c3c77f0a4e1e1a1acc359158a0a641fe8025051e0882330c3b90cc12b1602e85f906b1293e527886286b30d6443445f1854617e21acc3fd004a412c1ac439f91ca257c2bd899686b317c402e83fb07de0064562809715920d64151839f053a154455f89db200a18f4267808e957f2afc4c94359958a17c41fe802506b22b6c57481eb04412ba61dc82d30616159453d4adb80ba17e21acd01b061e40141ac8371075d2b4609b83fd004a088411281eb0baa0cc41878ab895932b2415188a8959301742fc88a8958b0174562902311512b162f8802307f60cb409082390f0d17c602e813707f60fbc01183a5035e068c0dc811d0be20d142668ac50efe02f42fc83e124ea256a562c3fb1152228c456810b0dba22ba2f8c05d026e2b1445488a30be20ff40128221044a175419888af0dba22b2562c3ef0032025c01183fb023a1dfc1f783fb07fa0094266833104492b061fe80250476089255ccab91582263c36d898c95831b8437389ac957326a44d586dd13152ade19582248b6322fc451892f0b62220a559c27104412ab61dc9228900f201c0e681cf12352aa655289ad0dca2632552c6eb0dbe263a543c6eb0dda26a253fc25513521bb44c64a7d87fa0fbc1dc8a870b6d29e64d586df135128e609b82550dd21b7c95889aa914b04dc4a6894b0db61b9c4a792b112851ce619883450449198e470830b129114fe0d8886a87e71b9c4a142558dd21bac4c540eb91161ba443d405d87e614fc02e80eb0b5e16ac12a83f08a5f25640f888d487e30ee44ce899511f207c40e788e284ab14fc075821507e60954297857907e2196451846618b9e15821f8c215026e174437185b507e2237c33092130bed19861858d668ba30ee44d081f111cd16d61dc8739128d14be2d5821513220fc632d8a3081d7017429f83f304aa04dc1dc80eb03fe0fc42b085650b9e14bc2c88a8f07c216d42bc89970db626622dac2df05a604dc00c801f135226ac36f86dd1296262c1d781b9225916462bd857d132914be1fe802507720fcc29f805d01d60fc42b085d10b5a08821f8c137133a267c33186610afa1b9c4ac898708fe0f842388465110e013c4b683f112f503ae02e853f07e6095409b80eb133a29744cf88df0db61b9c18589a1130e41640dc886281d70ee4075856083ab0ee44c881f111b903ae1dc81f10b9e238c47286db11cd017629f821504aa04dc1fe83fb07de0ee40118657203601742b081f10aca48a42e7901d05a60b7c802903f0b7e188c31e80eb0b220ebc1058a39065a0d0c09085b503aa1dfc44941d5877215842bd852f12be248c4b9848307c2075444645b58efe2292297c01900460fec09083b903e2158400f857b14f2120c5a985b503461b7429788cb12ea40b449d4a7983a2244a2dac47d09060f8448c888303aa25a22c8c94d11a625144a7857b0dba24f423e894281d7406c09b859101d6265c0e8892281d704dc37586df131e266423e857b01d5164647286df11cd017680d853f07e6247402e85af206223d40e688de80bb406c1f9891d026e267c318805d13421b744c3848108e611f4233888712da25644bd82f31d120f5c1f8405d87e6267c29f825507fa0fbc2c88947018e16fc02e88628b23) (ReplayFast.packedGroup 6 0x66e23e8019003e0d3c93a415791820eec45d414f80ba03ac23e8019003e06b40d8806f008e430c42c40ef877214ba075c1370dd20e1400f83f51156258c53f84c101de03ac49b86851fc202bc08d88f90a7e21ac098c29b02ad046e1fe8025268d03ae0778137070a1ba41fe8025063219d409880eb02360bbc49083490449046e09b829514fe0c641c284c10336258c08d814f11f20a142af414f87fa0094114822482370a5453f81ad0566231c1b0838512c60ee41fa85cb10d6094c47c827502361e743cf879b0efa1e9c1c4814f03c607a42b18a5c829f1e440a7824e852b29fc0d688c706c213041c2896307ea170c2e785d514ba172c0f4886b04a623e413a811b23a20942129c29b01122742098c67505660e1409b86e914fe13040cd80ef118e0d844b182f9030a03440988791034306842e785d514ba07a42e541a183c604dc4b183b90ac629740f481e70b96298c1c093270516134c138809902b21dac18d419b826e258c1dc86530caa29744bf85cf0ac6138416f86d4826304dc37480ef118e0d843ce8ff281df04dc2608a7f070a258c3748383033628e456284e70eb22f942e185d5126e25fc52e8bf70b963e6c159867503d204c409b838512c629fc26084e707062f9452e81e901de0364083817920aa0264543879f259a1df4531827704a504c644582f901a61e443ce8ff481df0e0c0d0915481230e0c9a6405d824a04dc37586e9070a011c1fd83ef076203bc4b18a7f0982211c35b805d099e25c425b862f0cc2320c74c8c8714ba0f3c2ad8a5b1d461194205849912fe475c33987c280bb049409b8a7f09821adc3748385008e0a5402e89210122149c23a847127de222c52d818b079a39b202ec13714fe0e1402e82ef26521e2c3b181370dd229fc14a84af024a130435b818b0262149c28c845d06ca4fbc738845112fd0a5614a845d124211d44bf888b0316034c1b2434f890201ca199c993077625ba077d01b008e0ccc23e927b01dd0cce80d8125026e1bac1c28355008e04dc1dc83b715523fe431d8549130903be09b86eb12aa244c24082ef2652119c43e878b12a6062c39680ee852b0edc325844c8123049409b8a7f09821adc1c2804707f60fbc1dc8019076e133c3258ff9126e149c28c847508e2222c52d818b1caa36ec0848091118e05cc05890c280bb11d4075404780ba0ccc023812507e60a541ac8355064a0d3a2bdcaa9129e253436e89428a8315ec4a4444194a229ba1f9c3fb07de133423984ce852b406c02e408f934a1bac4c4405d8666017409b8023008e04941fd808f02420d644b18a7f0a821e1a02ec2950046011c09283fb011e04841ac805d026e0ee44a583f312c6253474886610d161a343738a5d12861f4c45b838309ce1b4c302854d14950fce1ac894b052a11045378641128a15e42b585b4852b008c023812507f6023c090835907e625242a0877f06b20fcc4a58137129e1b6c14a894c8a83011c092805d07de006404b902301210fce2a08136811f04dc04783f30a830ccc26043f3826e0d64047894b1292253c36d894d0cfe0cd4488829520720ce44a281d311d50df62a090de811f0d6409b83b9076e3fe4806837d011e29fc4a583f31299023e023812507f60fbc00c80230c86132419c80970efe4d9c047437d876e0ee47fc8047024a0fbc00c86b706fa1acc19c80970efd0df61fe80250d0a0df43688ad306b2017409b85f912c51f4e493812507f60fbc084831d1da21e842678763025e05fc379c47510f51ade1fd802302422b1408e44c194f21ba437189ac897f196433c82152165110610a894886670a54023812507de00641998047024a0fec011922a869f04941f7801906674bf43bf4313918a042449a429587720edc63b8ada84ab0ee49bb4047808e1bcc1fe80250665011e12a80470de60d6402e813707720edc1a7853d088213044b18a7f1d2212fc32686b71352248453c859f1ff223e41898a8703a2298c1fe802505291ade220834f0a7a13043798047026e095453f84bf0c9a0d641dc83b70dd21b8c4d68ff910320d4a14ac29515f2089a260c44104aa011c379813709821adc397c9890dda268a35bc13704aa110437980470982150432c83b9076e2bea2fac57911b515062a0898f0dc6262a2a0c6ed0dca26aa220c541088115ee4d386e51311150632b804707720edc528930288832bf41a78255008e04dc1fd83ef088215042fa8aa5098e15bc2bd866108ee25622fac05d1d220d3c2cf86f308fa17d4476831310b117d62bd834e8a83074448f4441869e18b412a81370dd6011c25786f30a82247c4c48467097e25f44b7842f08821f6c3979219090222222a0c34f0c5a095409b86eb008e12bc379805d1d221a2c2fa88cf11b60ac425f846711ae236432a842f08821f4c2a087308beb017401285f9143217ba1a7c255008e1bcc02e8137077217d41a786b70ba6265c46e86eb130a07c423e84671322255c58089788d6f15444cb86e9132917d61dc84c10bea3e5c4c286ed132917d61dc83b70cae174c57d8992869f0954379805d026e0d3c4cb86eb132626144308313100d0d3e02e8550862706c42fa425580ba15441ac83b9128a0c4c35b894d04aa234c0f890ff1496251a12ac359128a1adc4a6805d1d221bcc1a78255100d2be61c085d522f91ade1ac805d0626))))) (q (q (q (q (ReplayFast.packedGroup 6 0x68609b819f0dce023c02e81e7129e250c0d083078a4240320d0c137033e1b9c02e81e7128606840d28856834301740f38137033e1b9c4a1812f82fa04bc0d88856825f017445b89270cea04dc373894311360c74084879d0f421d8c09784b7127e1bcc1b382b3011e01744a7813712c603440d092aa83cf04dc0cf86e702fa023c0128019003e008c0f3812506062ae4357885f06ee068c0c188bf1106094c49782b30cea0d9c50b85b10f3a134c955939d17ca17544c381e912050c0e09b86e703ce05f40d381b9036e21a4426886f10920c0c1298854860703441bb8869056619d41b3831d0c6a1e7426992ab273a2f942ea886303d221420f3c1e7036606e442541e7804a006400f8023114606bc42f419f80ba0ff4012894b033e0cf455b419f80ba252c490830703ce067c277888a8357191c2df419f826e1abc4c5805d1296023c4d583fb07de008c0cf81ab118e047445584cd096a094c815893684a70ff4012825283cf04dc02e894b011e26ac18386af07fa00943c2879903ce222c0cf81ab118e22ac50b893704a71a141968fe10441079e04789ab03ce034406988c70eb225fa0f3c92102fa0d92047c05d026e1ae40478ab915ee094c36d894b0606079c183c1b910d5079e09b86db0636079c1b88921075e0cb418388f883cf04dc36d89210ce219441fe83fb004a008c49b8369063621141a188ab0242079c471830b02da089a0f3c2e10c620bc40f3890b03ca0c341d78375118e0d2618e87890f390c3615882d1061a222c99487850c1e0d243c741e785e20ac41b98aad02da267418681e711164ca43c287990f1e0c741a4c0d3118e25fc2718174860f0c2c0e688e28607023c02e813704a61b6c4a586b915ee2ae41fe802506060c1c0b6832b044d0c6e151886a860f04dc36d817d034e06dc0d988c7111622ac0688307065624da183c671063a042431a87a109b61d8c4bf812f096e11744b8429587fa0fec1718371060d094e02e894d026e023c35c8af715720a54129831a852b0a544cf808f135215cc472431b80ba253409b808f0d722bdc185829f04210a56047805d129a04dc35c8af715720ee42b2825390da0b7c16982a301d706e41d7408f8d72023c075824f8572093a075c13701d6094c239896f008e247c233847d090225f44ad888906660bcc987901d11c2266c028c0510786184a129c9a50dba2622075c6b9026e0fec1f783f504a603ac241847d08ee2234235898d203625cc263898109e2248c26a80d305e61ffc75687e50a1e4f72075ca8904a603ac4af42539512085404786b9026e1b740988985049e1204544891b08fa11cc4b5888505e6255c023846712f2094c0ea83c307ba184a129c019003e07fc039900a849f195c1fe83fb0c7e055e859832b0d0d04c62a48046811f1ae402e8047026e15ec239893f151211f44a283bb127901760238137070a017435c86df0af6130423e84731512257c4b983bb132d017602e808f135204dc1c2813114b6055c2be8a62835b258c0f381e514ba2ab42e54157935204dc52d83b903e2053e2b88a5c8263017404789a9026e0e144b189ad0cc229742b98a63151621b2047ca8900ba011c09b89970262053c047413180ba265c0238131131a053e23e895f077611cc4b9413180ba26b4330899f0ca6406c49182b105de03ac4af81310cda11ac24186051302223460980d30322243496a835f03d23eda098c9970ade2392075c997008e0f2c1dd89730c7a19b41cf405d826e1bac02e80eb0262053c554808f1fc2181433681ac829f04c402e80eb008e11cc544814f08fa2ab411a8467070217547f092b10daa1814337868509a61204336824f02ae0d8414a88d712da21fc4b3825312550a561dd88dd132222144bc893104a70bdc0f380d307860acc366424f91aa25444ab887d12a624a44ac82f703ce18bc0698655085e0acc1ae8816829f2a240238333029d066e80d891e8263017407580470262066c239824f04a611f4544823484a7011c958847d1512094c4ad88d512ae173c52642538666173c12983bb050b23742ba899084a72aac4b6424f808e4c3c23e823501221814336423592ca26641dd8974833704dc375804707722aa4481875906be25dc32a819b261e406c33681f1130a246431e898705620bbc4b481e907762554241888301a644a20cdc137011e06b4554413180ba03ac09b86eb02622aa40478903117e066c0d6c1ad151226120d6c8db0cc215bc4c3419b86be04dc375804707724c3c80d866d03e2261448c863d130e0ac417789690ca607a41dd8955090608d4441413180ba03ac02383b9033611f40988229151231e423981ad203607c4240824f0b3e08340e98912849f25ac48288c11322246c442835f0ca607a415882ef046b48640688fb8835b01740cd813101d62a2423e80470032007c240901b00e606b4861896511aa198452641ad954623720cdc0eb026e0ee41db823512122314239846706be25bc4be86550336264c987863b11c212047fc82f703ca09dc4448935030a0acc2228ffc8337011c1dd814f88fa256a098c05d01d6011c0128019003e008c23e8131112a22740d68a9b077611cc44f413180ba03ac23e801f07ea02bc023814f08e604c40cd930f049e216c1dd8860849f411c150808918f217e2098c8ed026221620d6c5ad0ba5) (ReplayFast.packedGroup 6 0x4c4a0f3c2f305850466131811883a71b7456a40f7861e03da0dbc1ed2329069e1448f3682ff18e40fa414f8fe620b2028c68900a104c61458af8825f05f4670412387b2429206fc05100ba253404789ad008e09cc0ae80df1349047e1dc81f081eb014443640df86ee1964012801f05460a3c14f85cf03fa037c93a83e112bd037e00c801f14e1014607a813700a2037c3578ab9025e047c1fe802502462b448ce8224824704dc02880df004a006400f802310d61b9c42f40f5825e04dc02880df15721abc08f83fb07de008c1a181ef1592133451f832d01c3048403040df81c211fc06f812f023e023c07a814f111e05fc09188fb02620dc419583af124a0c2c0e688e68263023c08f812f01ea053c4478845024705241a1832d024622bc084893a81eb038406f812f023e006400f81b7034e181c09886b701ea0cbc8f341a7836e038406f812f023e023c02388cb02fe0dd40e9831f011e047c00c81a722d6032443741d3822a05ac6b4852c836f037c097811f011e011c00c814f11960dd40bf82e102e205d408a81a722d622bc28c8060834f023c097811f075e0c2c47382d300a226ac1fe83ef068616fc8098573134105fe151886e829f038406f812f023e006400f86070262094c07a91e682630a8c0a740df81c204bc08f808f003e269c23281310c9e25f40d38273036e247c195833f126a22a435b82b308fe222418080d30212231495884e70b86037c04c908304c20a7448488e103ca204a084c17f021239520dbc0e1036e11fc44441b781c2023c4d3846512fa069c32c804704e605740978a3b0772034c27787851fe211c44b787ff09a604142a486050a9a264a0d3c12f011e01444d38377023e2ba41d74131825e023c02889a706ee047c09883af05a60c2c1dc86690aca2672098c05110d604c4097819f87fa00940cd413180a204bc098828d10d504c6028812f011e269c1bb811f075e0ee42ec899d061619a2070c05101c204c44d1419b852e0882098c0e112b604c42be88e0826304bc08f805d12b6066c09883fd004a0a1c5f4419b825e023c4d38377023e01741d781318afa198a070c051025e047c04781370772038430381f113562a3c2b889a081c3014407086610262238c46a857111bd04c63308a690cc215f42ba899c81eb416416983fd004a3f842ea8685266208940f78a8681c30144047813713562a3c2be88e680a304bc08f808f008e0c3c098847300a22a2423e823520b20a8c0ab4051826211f40284091900e237446781d3119901460988473025e023c0238091049e03d411a8975124a4c3c80e84670902239c4d08983111e0bc40284091825e0c3c32b811f008e03dc139815d1476024451f80bf0ba6430c2a489568123047c0978131061e03dc32b804704e6057451d819b033e11cc04885d302ad024608f812f061e04c400f83f503d6031405780e10121067e00c801f069d066e2398047261e0a740abc86110b20eec42d4131825e1c94098815712b6047c097830f011e269c07b8657008e09cc0ae8a3b0ba60ccc0234157890611dc098819b02622624318896f111212c4277878b0fb211ac965897c826304bc08f808f026e0fec1f783f50262055c4c780f508ee11ac263897509e212c473785091d59055e18790590c0e0a8c42c82a30032007c542414f80da0f82098c12f061e0f2c098814f1512085432b812f011e011c1fe83fb046a249431e8156829f04bc08f816d07fa00945f4905882630f2c097811f1512023c023813108760eec11a86070cc20a12098c12f023e023c4ed82c107962a2418780470c7a08d482c86070532201c46b412f80ba04c402e894b026e047c047894f029e2444318896305ea1b9c4a1819f034e04bc52d41ad82aa39520d3c4650a5a25042578471127e0b0c96587d90f15067e02e813712961b9c4a1814f122218c4047894f09a613842738941116e035c0cf8a5b035a1ffc0d341ad80ba252c17a872b0fbd069e238893e833f01744a582b105ea067c49380d70c9e04dc0d387e50f2e06b42b885b4834f035c02383cf08ad067e06b805d1296193c09b8963011e253c1dc83b70d0a3fe48ce8fe10b9e172c52e836b03d20b343f1856b0ffe2514323893e829f406c02e813712c6023c4a7814f0c9219845258a5c829f196415c90b312c6198452e89ff149504be330814e823f0174097811f02632a240988944823f04bc1fd83ef033e11cc0d981b9099e069c08f86190a423fa20d3c08f10dd047e1cb81b3004611cc0db81b9034e0c3c32b801f08ce039c17581e303ce215480d811e83cf0ff4012832d24a2467208fc02307f604740f388b5112e2454084811e83cf0acc01183fb023a0c0c18384b710fe22ec0f38966860f397c084884c86070acc44888711142079e1b382f301a213bc32a8fb8833f067c0f383a5047617e20f3c12f1512023c1fe8025044a0cac12988fb124a074c4cc419f87fa0fec1f78025033e089419784cd07fa0fbc2de812f0ba62bbc47b88a91326317c4d7419f825e0fec1f78343099a2bbc187804713b629dc31d88a91326317c2a18eae825f04dc0d0812f03ce067c373808f0606297a0f3c2a303721aba097c1a1026e067c373808f00ba0ee44b1894f128604bc45280910b9e17a43028a5d0a9a214a097c05d033e04dc3738943025e023c02e8307129d)) (q (ReplayFast.packedGroup 6 0x170498c8912856719c402886d900d60a6415992d311fe22e42e181a6846b08d44ad436582ba09cc1d742b386de136c991423586ca2354159895d05fe0eec36c87150e121bf449e895f12ca0d8c31286651052407c8c08957046a0e2a1ddc365056601444af806d06d3257446a857912ad0ace46a806b042a0ee400c83b7003e195c387848108ce014443e807312a6257c17e80d30caa18e4537862112ca19bc33f892905660da41dd893d088a0a4447f81e527163e92222c05112be195c10a8a310bf10eee03583ef00320a8c0dc80cd068e0d1404b436586ca257438790ff00a2257a1b2c1ff01de197c14a805112be01b42e0429583fe03bc03586d90e2a1c2437e893d12be259417d86250ce20d8c332881f105220e480f931b0d7e0a642e188ff034e22e426d895308d232bc43e423580da257c0288715127a09dc47f8aad14c9055e2ce8fea80db1904260406b888a0d940ab806d10b621a410a806b0c8629bc23c8445138204da0abc473052901b621d8445008e01b41b28235090211740ab423580da0d9422b846709c2117421d8479088a011c09b8861046a0eec371895c89c311141b2806b076e19e4821445d88f2111409b89bf10d201ac320845c88af01b421d844506ca0a54245406d86ca11f423f806b00da115c320886088af11e44348445026e01ac1dc84570dc6463c4ca445790d208540358a6f08ae2662036c3b90032007c1f0806d03e21da443144759296292c4a285790b69115e43484c100d511161b2806b0e1221a21b2c44510ae009400c801f0046217c22b806b08ea1bb41b24457826e01ac356845689af0e2496886650c522452267c8f911f623bc45988f109870bec22344c18772463a25fc72f1291115e22b806b078b0ff41e2449987720edc83c4479888a215a22bc457042a21a222bc0250046006400f885f08ae11d409b844510ae212c03583b9076e41e4537865710de21ac1b189cb07e6216a23ac44510ae01ac372886908bb12fc4374457888a215c03586a70c7204dc376886a88a3250426a894e80e301c447344458e7201aa1f9c3b708990f0e1a0809087632bd44c4439f8c7229ba1c4c643076e130c2264375924207444ca437387720edc53d8abf0cb60dc4320900086e30ee418f856086cb18e44354295808e2a2423e815681eb269c2e2899a80e30d9426c88b080df0b9c16d86a480d701ac427886900d6288c00c801f00da01c423f848301ea01bc38d8661149d01be0358019003e288c036807108da03ec241847f10da03d436c88690dfe00540378371052a0fec1fa84f105fe199440f88210f321fb41ba8373122e098c492437587f60fd42788977131e210445f8ae5020e43c42fe892f022e228a1b9c9e90b660dcc496832f11410dce7f8933b04c6232c49d88af022e2b921b8c06b0032007c511806d00e211e442d436b932a15cc4c8436791b615bc4c2436589a6135407288d886bf2434556899e86b3134c26c84d5119203944c0434f9e421574797433391c615ac46e432b86860caa14ac29510d50cae1fe83ef0b7a154218fc3fd0032007c1fa802316822ce42ed429580d60a5218dc87b129624cc4a043118cae196438c430f934625f44998888861b268c4cd856b13250c1e32483c080d721a4035886c81cb0edc072845a836f0ee431186250c5a15344ca413186021992054c30105f2252a037c6310c4a2482035c0510db2009400c801f004602a435c81b700de01ac0be852b0e3611dc235885f10b6217426a81308607014436c8943127e04c625882630fea1452035c06f00d606dc05486b900a20fec1f780250032007c1fa802306061c6c42f813108ee11ac263885b10ba13c425884d51e110c0e037806b10920f8402780510db21c3c232886b10ba0bb6312893280df02a41dc81f1042a01ba0d5c9ef015501be35c83fd0032007c1fa886310b2288c03781ab05da0c442f288510b8a048c179cf4507a63d3a176c8630d720edc4268a05144a21741e184db1e820f647b141ab8cae06aa0dbc051077207c438882ed036d0bc62e081d512b215dc4ce42ed80a21c54388830b015219c436c83b903e208540128019003e008c1f0806b009e218c435885f10920c041c9881f104e20e439681d305322134428869910ba13544dd9281031a2154197884a8533171491140a980a20bc402883b903e202a443786f70dfa04c403581b68263009400c801f00460c32035c06b07c102a6054886f00a21bdc098886b10ae180442841b790c621640d5c57110d502a60d5886f07ea007c05480ab042a196450d8a2283570a6417983f5003e02ac0f680a900a2009400c8023036e0f84027886f0dee1bf42ea82c1091217cc2ce81ab04220bb41818307061b215c42f819110910c1e183894112fe1eac4964307937621ec43c87ab11150c0e02886d90ea61d6c3cc88292666252c166893683570ff41f783b9076e3fe410d81aa85e70144178c6ff10dd0b3633a8fa4858301741db80e508b6147c9b7405d80ba01444a6408f80a2023c4d6429f8c0a1b4214cc29910d20ff401293d685330a6443582959446006400f8294853321b402888690cbe0ee42f58561149d0a565408070851f135c4c1428b86ba0e2a129c6ff04a50a1e1bb8294850b164c3fe42638dba1a0a130c1430a5107d61228a2683df065c4d841eb8482) (ReplayFast.packedGroup 6 0xce418e834908820e1c0d28e6c86270b9c09b4049871211c407580d9062609cc1c4847104e219fc337833101d613f406c806b0e1211f409b8339063a11040d28349070e39ac3518351009244ac700434988ea16ac2fc431d8692252c488892710f618a418e932b03cd0d2653683490dc624944f3888e8693248449b86370691110646388b70dc6232a189c9a7123e2524444896f0c6e062c60782e788fa275a138c33100d609c41738215088231f463380a1034a0c4a220c21511510e560ae920918f90b9e03580eb01b20a74173813713ae09c41ca8350867325d44b886e3127d0b9e06c8709063e0a74138806b0032007c011833905ce42cc3528641088214ac5ae8a0688831c241c4806b00d22afa19cc33906bb0f841c443398772158c384829d0712110403542e18c820f02138c3fd004a0b8409b870906ba09c419c822084e30aec1fe83b9076e0fd41bc86ab20f20454173926304e10d7617081370e120aec14e80d900d60ee41fa90a306ba0a242b48a7a86bb0ff4012835d04410b8615d829d01d6036403583fd004a275c53a80d905760a7407589d705c21b6419883ef0032111404b844714621ad46348c2d02563222223c6d90bf111161ca806a8663008c1fd812106720cc21aec29d00d60a6c1498237075e2afa198c3fb19720ee41db833120f201ac1fd8023023a0694198870907de006404b8cb9024219fc14e83890cb60d74062844180d229ea1aec3fd00d60fec011811d004a0d72198c3ef0032025c1fd8cb90046048433f829d00d604740d280eb01b20ff4012813713ae0cc4220835d01911106301806b07770a842608090866303ac06c813707f632e401181210cfe0a744eb83ef0032025c035811d034a42cc3208a310f460a84048429d8cae18e485940eb87f6008c0758331024103ae1f7801900d606e43868345012e0b3c1c483cb07fa0a7451886b505ae0b8c07582a3185a018498a85ba853b01ac0dc83ef0032025c3d1829d075e02421d8d079026d0ebe1dc8f9681b301ac1fe802501b21bc47f78221072b16bc81140d9871201ac5458395073e036455f439f8032007c01182db042a2ce453d43958c721bbc220439187f60fd436284f0871f195c518432987fa0fbc1fa832900c10e362f68550871704e48b54235865a08d20cec06b0a561c6c0da81af03390e2693d801486df235c47188d911ce22c4591844686d3235c49f827712010d960c189a2859f0b3c16c836485c322bc45586e311350b361d889a6851f12fc38f813683ab0ee42c885c105e207540f8857711c50a2e145898f051e232a145c28b117e135445e428b89b2136c4bb4235865e025a0c1c3b90afa15c447081f113350426380805100d606e41bb829706860cb40c182e1115a1adc49c888d02123fb4464419d891e06261fd8647072905c604487a281bb022404840d98c8229ba00ac23512aa005449e895b033a03744ae86ed05f604dc16682b30de2257c06c838f0f52208c1c940d992be24f44ae82fb0dda01ac1fe80250032007c011817d031e062454b88b9070603641c98829203e0a2c494811702e20cdc1aec0a304410b3649e895501ba2574376813705f6009400c801f00461c6c166818f152e0d3419d891309ae24a481487fa859b25941b1895512ba1bb409b82fb042a0ee41db8391059a197483c42cd8f4a20e43d4882312ba254c26a85fb0cc9037649e821b01ba259210dc215043506764ad8215002a08d402f819d04371bdc1cf805c833b08d400a895b00be24f44aa895d0dda0bec09b86f112be0acc1c9881f10521e6480f82cd033a2f7c45c419d846a255400a893d12b6017c4ae86ed026e1bc44af82b305f60e4c40f879901b201ac0ce821a859b01ac0be81891172036410dd2cd11aa09e413b88ed11fe086c16689288567123c4aa895d127a1bb409b86f112be189443e81311052407c0c882fb00d60ee41db920f0c020e3445c88ff06ba41c449481a71ff2191c1b4405f842a24f44aa83b912ca1b941b1813701ba257438d82fb00be21f424781910c860e343d48ad910461a9409886270a9a255a02fc95512ca1b9409b806b07f60ee40128019076e007c1fa8023056625441c48463152e13c44a9818f09aa017c45c9079033a32da159c2fb06c61b940128019003e008c95989cb103e2a5c19d84e51251037637281370e06257c06e8843203e20f43f686711f4e25441b7921503220aca1b7c2f9056711ec43e40dda636074c26984d5117203944a94015846a01ac00a80dd05660ddc37a818312b6085453786430c72123a159c015046a25544b2895b0e1604dc370817f12b9067e03583ef00320d1c1a286ab0752066e04b87a281bb037403540ef851a066a06ec28d01b900564af8051002a1bfc4ad40dd833e01aa00ac95f00a208d400a88d501de03744ac40ef81de257c02882b312ca25544a984d512be19c402886d912ba1c5c17f8aad072623fc40f836d220d03be4af89650ce2014436c895501de2564159895d0e2e0bfc556839311fe207c1b688390d82074c26980e511710ace388837081df257c02880dd95221c444ad401592be259433880510db208d44aa81ff0616256c10a871101de257431282b3002a207c41c829903a623fc34c88b8802b4b44098891310fa037400a42b392ba014436c895309aa0acc41f882325a2))) (q (q (ReplayFast.packedGroup 6 0xfec02483ef099a033407b805102420e2407283fb0dfe0fd4030845f09e23dac9d68f7c819b039407b805102421c441c481e7004a006400f8023019a12d44558a9b0af2224a090c389026e0484030817900920d0c1fe83ef077216f47f5417980c2039402481890712048409bc47700c103de030804901ee26a4084c477071103de02480610712079c47280f7021204762bc899682130edc88b40f780c201241c481e711ca0ee422585790aa6265a072c06108e20e22063cff9044d023e244906b01c9018604780610092031c38080510212269206fc0f712e622b4259898c818f018404780c701be1bec37f810b8aa2048207bcc5f151a227a06fc377009204dc08486af01ee276c06f829e821317c403540c7811e01241d483a500a217e44d2408f80c2012403583fb01c2023c063810b14fa012403083fb00d6038404780c7021606e435783a9026d031e03581af07f6008c0d1811d07de06e426380e107fa16f42df86ff04a6031c09b81a1159225cc49c898d205a2322070c06b07fa0fbc15182970b79023e030804907fa0fbc07b838903ce023c11e80e10b79023e03080f70092023c070c6ff0cc2014447289a90ae6267a047c06100920ff41fd83ef0b6e16f408484c707f6008c195832d01c222a2030c04900d6023c03087130e2a0e24545817186e229ea030c38900d6018404bc06707c10186024815d00920fec0b8928d00d6023c38b82a3042a0ff403090b30d0e012403583fd07de0cb40bc87a3078216fa030c06b0092023c1f781710e2e0a8c1fe801900c2192419f833d012e16fc3d1406180920fec1f784c702e2023c38b864d0912180c03582a303ce08541d1817b0f4603242d685e7223e05fc0518ac111a20cbc0308893112e073444a417f804a007c1fa80af03fa45fc072417b809219340bc8ac10aa105c6024808f02ba199c1e58049011e0f84388806b00d2093c0b8865707fa0fec53e87a302f21a1c8598395054905e61f78019046905c6024806b07fa0fbc14b85bd0ba602420aec3a9011d04861dc830d03e22afa077c2bb0cfe0a72024c3c5009103ae14d817080e3033403880d986d615e42b7899c819b26142fa898a8093012406c806b07fa009409080cd051e03bc02480d902420334147819f02f103360bc812101d60334024838900d60fec011870702f60aec16e82d902ba32e465980a1194209cc503811500ce316c5ad81751152052c0c6887282f705e432b849882f30484066804901b20e241fd83ef003204dc16685410cae18e41a282cf216611dc04b84c9065222a2090c0eb01b201ac1fa8215024218e4381829d207e17bc2fc82d305221652090c0eb019a012406c806b07de0064090813706fa0d14151819a824308541dc83b7024241e20bac8a31106062c4a1412181d6033402480d90712180c26081790d5a0fec02483f521160b8c174865d01d6033406c838900d60fbc00c802306960cd404b81210f460f840ba806305162a820bcc3fb07ea422c17182e90cba01ac0bd90c702f20a2c67c93ad19d105ee0f3806b0f460a6c04840eb8d5605ec1c480eb03ce16bc2d5804901b204dc1e1837c82f70e2407581e70b5e16ac381901b012103ae0758b0f071d03ae02480d9059a1aac09b40cd871201ac06680bd07c103360248389019a2d6423b806b019a01241ae80c301b20fec1f780eb04c204da075c6d9059a1ad42fc40cd809203641c4806b019a04dc07581b509060df2075c38907c201241c480d9019a03ac0bd81bf026e01ac03480c302fe0e7c16685f907e64a34518417b826e01ac1fd83f50046068c2a0837d042a40fc14e846b07c20b54168867f09e202dc090817a81d70334035804901b204dc31c82cd06fa0a8c35885f8819b1a9c0668049071201ac1f08067042a0ee41db907907e64a32066c38901d61aac06640eb80d6030c1f040cd871201ac68a806901b20dc41dc83b714f6195c31c854d1326150c1529078809301241a580490712036406680eb0682191415c83b9076e0c2416289d705ae0ec2075c3410c8a1c2423e84c1026e079c07582710dc623e40e7899484e323ec0e7899883cf2a2c03540cd8092079c1c4801906820fbc04b80d9019a04dc23e89d7068219142608474819b11fc238834105721c24382894b019a11944a040cd90f6034c36c806b07fa0fd449f8629266a10bc90b8933103e05f40278ff109320334062845524c60f4464a41e7869a01220e8c579133103ae47388e30dc6234a024c38907c20e240358069009e012423f80d908fa11c4232839f068e03ac488892503ce2482075c0eb1042209c807872d03a1079e37181370e120dca0e8c1d1015203c40f380d312cd074643a81d105c222120f3c63703cd03ae173863701d602a44f2827081d7223c44580eb10f50b9e4b8833925a109c6138894b10f6250417a876684e329b41388767111e03ac4454271930625fc075c6e325a101261c4847f01d60124238889f112e226c438863705de079c3c5872d07c2013c3b384651141012613880490d3a04da024c049071211c4138867f0cde181419880eb09fa0364035831305ce11f419c831d088206941a48e7b1cce395c89581291c0639fc34f8114869301ac14d83ba862701ac73e835105360b9a024c38908e209c433f866f01d60364035827300921a7409b831308fa) (ReplayFast.packedGroup 6 0x7c30286790152268c33592750a9a0c7c1b880cd00e6034c06e81ed01cb0a2410840dd81ea2422069c01505e5033693a806b00ca023a054c18312b501764ad8015019a332402e83b90032007c0c180dd01a649d477789a301fe18f403990b303e202a44cd8feb0ada264a06ec015019a332402e83b908e607543238feb015242ca069c015019a060c664805d008e3cf44d1863d08c242cc1c88f410a0e2622066c3d300e102a600a804707fa0fbc1dc869b042d018600a8061008d01c600a8e8a80c31b0c18f405d802a332c4ad83d319a50056035801506ba01a41c4405185123baa024d1cd078d0056038806124f60054024847d157d0126024805100ba0184188807107721c8438e8667011e15942b082db0d8642ca047c993156a266a030c061021202a402880610436195c10a80710092017436c8667216619bc06680d3011e25d44b588d712e624fc44f862d05ee273a047c051011e033406980e500920174030870f01be085432b83890cce42cc33783fb04360fd423584f107de131c36c80e70c5e03744a0898311420be44e740e7935a0d6475640e5831a064444d40dd81a6085403086570092014402e83890cce42cc33783e1009e11ac047870f04361b6406e894f08a20c0a06ec2f913761d543f68fa681a70124028805d00c21c3c06680df07120f84027846b011e03a436c894312d205d44c689770c5e10bc22190351371033602483fd07f60144030821b042a195c02e83890cce42cc343870f07ea11ac27883e10db2037406680eb131e26344bb8841117d0336024805100ba0ee4030821b0e1e023c1fd838907c20fd423584f107fa085432b866721661a1c06e80cd01ce15842f5856503c648a414580e501521b644ba88d7127e259c1b489010ca20bdc0698cc5167503ae024805100ba0ee4030821b0e1e023c1fd83ef098e0e241f083f508d613c41fe82150cae199c859868701ba033407385610bd6170c914828b01ca19bc02780a90db203ac35e894f135a239c48784b104ee3cc2075d31d107d039e461899f134225b44f58986819b0124030805100ba086c1fd83ef07fa085432b866721661a1c03880cd00d601241c483e101ca008c00f806108d6023c074805100ba1c3c1fd821b07ea13c41fe82150cae199c859868701ba039c14580f70186156433580eb0be503de2ac804900a20174030870f07f6086c1fa838908d613c43358657042a0ff477d855d1e1a03ae13285e481bb01c4024806b07fa0fbc0cb80dc81cb01241fe83fb00a2018410d82150cae01741c4866721661a1c38783f508d613c41f083ef011e01c40be883101bb045c0b98063022a033619b85be8153079c1c4408f8092014402e80610e1e086c03886d90712120c2358477111a220c4478885110221fc31784b104c619c441785430d1d0186038806b0712079c1f08067019a014403884750712079c03080510092017438d866100e2023c0c88367130d023e02880a907120f84027808f01ca01c406e40e58092014402e86d90a61023e0388049011d037606c88e280c30e2403583e100ce079c0388061019b222c442857910e901861c4804903ce01c4030808f91ca04744d44061871211c40f3807100c225ac4b8857911ad018602880a900d60e240f383e1009e019c024805d0dfa11c4232852500c214ac03886d9011e252c4ca89ab12fe03343b3867106c601ac1dc87530eaa20e43f6921b26ca170c47c8561053602244ce81810532242a066c8ab031612dc737408f8712079c2328071011e23642bc8978811f0e241f0862f0092014402e804f0db224ca030c071011e033402880a90092017436c80d101ba0614079875b105201844b889a9135621044bf40618092014402e86d9266a01844b940dd8092014402e86d9127e25044a68841129d033646088c70af222c2047c04900a2017436c887f111621ec4478881098621ca038c04900a2017436c83b91512154c1c4862300e21c8423f846507c2013c187407195120e241e583b90aa6192432386230aa214f4024805100ba1b6403583fb07de0e340f385e70b5a45e41f0911f009e019c03887d706a60d6c89a871b0a56119418d80cd011e00d49c840cd80d6009408b81ef1406051a047c04900a2017436c836f099e09e41a781cd123901c61dc85530c92012402885510b5a0d6c1c4806b0092014402e85510bce0f841e5853d024a412403880bd019901c65448389079601ac29e804900a201742a883b90aa6191c1f080670a3e122422c86030c1619240f383170e361b2c04785e7071a0fd403890e5019103366d3809182c236ba038c06b0162024401a80708123382473e8e9723423aa2038d391081e102c2088e4280c30124028805d0db21894098866505f621ea028c3b900c20144323855280a3048403580f700a20e240f383cb0dfe0394030843b07f60fd422f84f1019a049419f882500e2024406e8dea812301c4030843b01ee01440908389079601ac0668125104a0cfc0d780e507f61bfc1fa845f09e2079c048816101d602242f38df880e3048403580f700a21c441c481e700c203340d7845f0dfe039403840cd81ee014409087110712018422f80e503ce1bfc1d480cd00e30a2c03880e507f603dc02881210dfe0fd41c4806100d6117c27882a3077215942b082e50bce045451040cd81ca)) (q (ReplayFast.packedGroup 6 0xe049f2405d802a437488186d280a30f547e140498816012440e404797ba404c5a240438086049c82b40439b6e3952012c417007e469c7da815121e9008e1ec8f14803f0c9409a8cad044d00668ab8220802b006402180ef00ba01ac1fe8025002a01a401140158086005402386ef0e060dc4170808e8033007c02180190c7629f444c401980ba01ac5458019011d008e0288226803f010c00a804707fa0fec37b82150cae199c83a90b28033010c32b8015008e0ee400c801f00460dc459c856105b61b0c054404380ba01bc0328061002a011c038871908ca017c1f783fd008616dc036865b223e1b0c859862308fe0f8402786d9061d01c602f8043002a011c1dc85e70ac101be02f806500c2005402387210cc21c6a02fc06500c2017c02e8015008e1b64035899d133e251c31282fb00de261c1f08665009e019c41388870e5a064433e89bb11860b044bd406f80be2674030894705f6005402386d900ca267c312805d08ca25ec3328821206a2714238896c80db2c3c021406580ca010a030c043002a011c030870b00de01b408f9013157d01b600a804700c21c2c02f899a80c3010c02e8015008e01ac070806d0dfe018441a8a7a80c301b41f783fd0086005402386ff0b7a1c0432c83fb0772006400f80230ac22ce436182db21660374263834300c101b602e806b012e01b4021805f00ba005402386d907720f84027847108be1c5c2f38561133a267c44382ed12f501b6021805f00ba005402383fd07de0ee403685b703ce179c2b080d911bd01b6038801500ba011c035806900da1c540b8406d8086017c00a804707f60fbc38b84c70bce05747468e8b223e39a4286898680c3037c74640438aa2042c00a8043008e0ee432d8215076e41e402f810b00ba079c00a8043008e0ee42b085eb00da034c03080cd06bd0186030810b00ba079c00a8043008e0ee42b085eb00da170c3308aad0db206dc063883f1046199417d8474818f005402386d9018e243c47e83632435031e00a80470db2031c338922280c3042c02e81e7002a010c02383b90ac217ac0368aad00c1034e069805d03ce0394471833d06e9039602e81e701ca265c2bc88e481cb017403583e100ce005402381e70db21894072866502620bfc43a40e582160054023871501a6010c55680190046007c02e8b3900be01ac1f083b90ac2019c02782e50b86198407281d10ba10396413872d103e20e400a80470db20edc338921b25a6488c16382cb09a6240c43b80f308b613540c68343154d034e0858043155a017402f81e7023615441f888cd0af223ca036c0151cf1010e00a810b00ba01ac02f83cb01a623d414d80431e2a3c5c2058c8d0852353c3e487bb09a20f1c7118001016216646e3404380be2674036899f0c4a042c069805d03ce237c17f864f002a0f2c02386d907f60fbc07283850e2a1bfc4c389a101ce229c26684b51e7e3d2466a840b08521f3c3e487830f7609f41e3866503ca0db402191aa81cf034c1a188f481cb017c036806b0216034c47a829b00ba079c46f894704ee241c07285d50be5039602f8947133e267402e8015008e268438d836308fe221c072818b2419039602e847f110e01ac47a829b0796005445380890362060446181851de23bbc98b8db880db042c02f805d03ce237c03680d881a701740f388df0aa2073c4c8407187c2017202fc0d300e2017c2ac805d01ca079c2d68a7281cb017403588110cd20a4c41a40dd87fa0fbc32186470b6d034e2a88070819b239413b894c818f239c13b894e80bf017c038c55900ba03640f3833280bf0ee402f80710aa6192454f40718ae6017a032c0150d56011a02fc22900ba005402386d900d60ee42a8881103ce01b41f088e511c6019c312887502620c04410900f0aa6192499488ce80bb017400a804700e2019406387110e1e017a063c05d0772031c0f881ff05e201b4063805d00e2257400a8047052a01c44ae80c703fe01741dc81f105e20c1c48982f512be189403289650ce201ac1508015008e1b640ce866510421fb4967869102ae123a032c07100ba031c03582a1002a011c37f86f70dfa0acc032821280e3005493b8070818f01c406380cd07a6005474440cd80ba005402386d911aa2574548857912b2255c5568661223e23fc4b285c30bce0db41d7825512be244c90d81f9107d031e02e8015008e1c4410d870f00be0054023805d0e1e1c4410d87030cae01c410a83fd07f60fbc00c801f07ea49d41e980730cce03fc07d847b08de42cc8bc84f10d0e3cfc7a080df0516045c1bd80ec8153199c859406191c6242c13b894a80bb256c1b280eb00ba256c00a804700d60ff41fd8019003e008c32b86670cd6120423386f90e0a42cc93a8371063e1a1c03980d301ba07b40d383791ff5017602e8015008e039c07580a901ea199c85980610d8e0a1c38e40618772017407380eb002a011c07a8667216601842b0895b01a60ff401283b7019a031c06e40cd80ba039c0758015008e03d4335895b24ea01ac00c801f019a461c0728072819b03ac02e80e7002a011c07a866721660ee405480610ac2256c93a8019003e07b40398a7d0a9a033207bc14701120d4a07ac36512b503ae4ad801519920f4c66740e78cba1a5a054c95b015242cc14e864103a902a600a804707721a944ad806b0032) (ReplayFast.packedGroup 6 0x25e80985e480030f4c8fb87cb0e7a287c0008081012e037409391df23de42f40b08c6d260a39e41e8819f1c6a074470b409787a647dc3e5873d23de157485e85c302c231b498281cf033e381403180bb07c2025c50941cfa60a39e20dbd085003a4bb20d0c237034106d60a18448834302ec12c83a505550636018840b1ac208c4898417b879a102c2bf901127062dac11481250a7a073c21d9087276e34946aa812b106e350a079c3cd01e503e608080f921c90556286812d1839036639d841f00823ec43dd809f234e091c0a485df079243ca05ac58f13d901de11580310a162b1a02ac0411f621eec04f817b234d014635a8a94807b1ef426a92be800b0f4c85691d300aa001401e805100ee10148c991011a4501de70a91d3036e350a028d1d300a200f402a8405232634ba028c03d000a015402890ef23a6350a028c03d000a010402a840501ba442c50f8ec9036a3b2a01ec03d00a2015420291932202063201ec051007a1674002807680a30a0c02a80dd21de02d40208a1f103a187c3e691bd0292055439b844f22de014205ac055028200f42ce8005080a329c03bce03022a39e201ec07701b200f40028055080a02d40d08d3c816b07c466b876f0e9501de06c919b007a015403b80b5220234848f78e10816b090c8cd8405016a03b48978e051a42383429e81e680ef03648cd803d00aa335c3a58fb10f7a1f248db89f700ee34fa06cc03d000a07e478e813901b2335a0fcc03d000a07e402a42099b0e1d220fcce79006a05842a48e851f2603b4740403d807a037209cc9c31c5900f60028055007a01540a08005080a04e46538e82807b3a448b48e78800b07e401e80dd081610a43e787290f061f2c3b9822d000907e60fc803d00aa08fc02782730412084c1f089df019632ac0c48d0b005242bc74941898b1e342c122818883f307e4205824f0446433476a4223807a037402a840b044627ec8668e168447102c02091a12216088c07690cd1dad088e8668ed283f307e4139840b046a00dc10d80b1227e088a10dd3ad1c0907e601e828301b9014669f90f31a7500f602a90ef02fa12bc0fc840b08521f3439b803d00a107e610d805521de09cc0fc8d32849f43346a2421b843608fe20590cd1d21086e139805521de084c1f0840b046a32ac10489df0166086c7024235a19a34ca09cc0551892419409c4223822a3a4210dc59300aa0504877916b047a005c11082471f6a1d243a587b10e6e04e4028405580aa4eb4746418da3a6348202ac055275a086c06e8e592276063210dc055275a474c699809b806e026a103c0c1189d07f628680dc80ab4eb402a81fd01ba086c73c93ad1c0a27ec103421b881647543e68737043645bc698421b881647543e6873700a107f602a93ad1cf207f48a082079d220aa410d41fd83fa081a028c0511a65086e749930b1c0907f69a88d3280ab4eb402a80dd2276396202ad3ad1cf207f40208a1f103a46f48f980490f92195412381e9049615647d891a701ae086c11680548437469c05e8037043645048dc8eba843744fc9e88e6283fb086c0fe8207a3a634c20fec81d0f9a1cdc02080490ab2481412387cb0c3e167450f840b076a07f40aa807d040e160c6a393511a7d086e10d92ff1a61086e0208a1f08160ed440e91f300921f2c3e487cd048e15647d8873703fa01f48478583040e085c6a38eba842f280c00b8211827e45aa103d2ff1a7507f68558d2e83f32b9c69841f1a202383a0bbc3e113bd0386282814480ab102c21487cf0e521e0c3e5877301c100f6017803d081601dc02a917b27221f243e682070c661eec39b923527a64a92002c545040600142c082810c560bd4161838702ed052e0a5820523b503862a280e104060a04002858105f60ac427641ef88421d820f3c02f1f2507960768c1a83a3128c0e841e38a7a07562c9823b279d074609e8284836f101411c8676833f067c6b041b58b2e047a0d5c23900b5069e01b8d0a828b4b1484041398d6a0914685814500524f9a03ac325095608940518074817f02fc09c41a1a3263a0a09cc23f0272206a0cfce3700c63c720cec0450355066e2a1855103230f84508418da20238120c1c41f24ca422a090c41f0242060a05ac407048602d48a5418b8a7a101c2c98fd08313005c0c2c26b0441060e20f92631f9a042a06dc0370162036a03ec07d07d506061ec9138823b107c08e417f883e04c20bdc149048e441200ac0150b5105e600a8a1c82eb00547e94171802a45c20aec01516dd055e00a84de82a300548c24137802a46b2098c015213d048600a867a823f00548fe411d802a166a08dc0151f91045e00a85cc821700542004027802a009a084c32104ce088a02ec015047629242c784231fa609ac99290d326920c9c0e585390c421794252805c81e71ad407940f5a09e3c2a079c0f3045215fa079c5a70f963122077c3d3252903b600a8c3081d714f4899915281cf17ac7ef40e58bd633aa070c81d0a8a426a06fc8330a0a4a5a06ece6b275a39a206cc7511891003e00783e72221034e24984ff0975033601a849e818f356c29c8b848153081484340978aae2e12047c2b5056e1c8a038c015060901be0aa841b02563eca036c22b254501ae78d81151c55000e02084170e9a000c8b9406589464d6a030c015233a30c4806405f802a)))) (q (q (q (ReplayFast.packedGroup 6 0x47454069870e143c0c94067826a0a1202ec5011be1000e00080031d45009e8c1913c8013105c0008d731dc63c0401683d70295000e001806700b9000e013800900ba010c2f48001048201a47788003213a3b3a034c58f00020f3c4f0922f209203ac39d402780120174013806780023a2c00089bd1a6d009e000919b1b4d0026004802680bb00242ce805d004e00047048e8b00c6184469b4027800239f200cc12b1cb90026000802700320024090858f000208ec8ac8cd1199a00c41158203260a1d0c39d87830eee3ec43dd8fb5234e4afc123824b0492035c11081c71f56075c2a3828105de40ba004c01900ce00dc00484070b1e09148b585bb24060cec681400980320024033c09904e60004099927507c2084c4ef80cb042200a400b8a03048e3ed43a5873721a234da004c01900020024013c3cf1d150066013859d00ba00041e793050e761f143a1878304060064719806924ea01142118f490b1e09ec03382470bc202ac05780b50d7202dc0a48f4b1de2104c249850309b9009e000859d00ba009c21180190b1e09ac2ef853904760612034c4230b1e08a413580832691006600c859d00ba000470485e70846019e1e7800124ea3d44022822b04064c1483b8743048e1e0c0559283016e3bc200cc59d00ba09cc000801907c2084c099822b04762c6200cc59d00ba000400c915f004d00662f3859d00ba000400c4027a2b238ca00cc22b22b24c141018f511de203cc3a140098032009c2f38037080e163c1228211071645ac2df812506761a84869852d042a00dc00082470bae3ed4085874f001212b43948433086a10e4101826903ee461c244865f0b0215247454027803200dc203858f083e042c252811d02e2179c10a8001048a08448b585bf024a1ac419d80090c42434c804853a8033101c2c780270032175c0858037071601664ff80e28033009c0338407006e16b404980bd03e6179c81082150b1e055c296800103b24d2400c9325065e07243018647230e123c0348203136e3aaa013c407006e16b404980bd03e6179c033858f083e05c408584a50a7a009c2f282471f6a1d3c3a587290f7a4afc22780590cbe080c2c040278a72404c29981fb004e0b940674059a22e408400082471f6a1d3c3c187291d56045c245810301f601640b68fff019e087407b41178a7a01a4101827f0a261602004cca319ea32d4682928b0a1e0e1c123800880cf019c2ea823d080e163c0f985bf0676434a033c4070baa179c01b85ad012602f4033900d21a5019e2c785e7029e045c2d685d5094a13a40338157222e1212033c067222e12240abc63b0031053e0ab852c81c7459425686090aa5017602e80e282730c2c10f40f38f064a0a02ec0f300ba0482099c2050406354a02ec24500b904860008da681e7000475340e38002382202ec40702ea163c211826b029e4bdc0c2805d0956007429c86090c0a12b486c84eb0bc902a61ff8054811f149c64740058b2608ec25540018002001440e87cb0f6244f46d140518cbe1c6a012c4030b1e17a412d823721c64d2454a84370c8214e40e580248093056c3f440438186014201fc52503c100060548000804b096c8cb81212331000620583d31a220004024802500920264021803f00020f4c205808f01c603cc89e92e50f5e1ecc8d185e90b1e454c3e6880d07da109c6bc81eb238103ce1e98c6d1ac203be2f4825b046e452429c8fdf0bba095c20f81dd1f81038e1e98d631afa44f48dd91a31a5e057c6c1408f8092010c00080ff0186023c749805107a631b4748408f87a6102c89e911d0f5e1ecc0928fb10f9a469c87b842680a317a412d823721d2465c155853907360eb47ef85dd083e1a143694049808600fc018800107a6102c02480dd239601440318d5d0a9234e4824405188160f4c01880dd239638d472785492092049c84e8e1c8093010c01f83d318da28540188001081601241f08051011e03bc0718549209204ac84e8d2e81c7349c07183ab0452357c27f906081df357469485490176356c508826d2025023e1e98d631a5635f489e83ab0f6626d46c1405188160f4c6888c6d033e15240c8404980c6086a021c03f0002010c20583d30062295420583d31a223c7c0e78f190e761cf47d887bb0f96469c95f93cb23e205242278e871fb63c6a021c40b07a6344463681390092010c028817b1a9d020e29c85de8087102c1e98d11045231b409c8031000a0374041858f23963c64714826b0a9212ac021904881073cd40998f1e80a3102c1e98d1100a2457c20583d31a2200c452a8e2280a30f4c7178f351e3e458489e93a31e71012620583d31a2200c404190610e7e1ecc89e8d4f1e32388c28684ff01ba458478d403f80620f4c2058a5503ce470c11480ef04e60f4c6368001031a01443b6802581ba0f4c020910b006231b403c840b076a20748f991bd00921f240f486550ab63ec40478025007e0b1c079418d806206347ad909d0eda3b548b980dc83cf470c11480ef00620f4c636800108162954139819f00a2018c4fb8e3880a3100c0288d6283230f4c64d855100c602ec0c840f384a21dec3bc87e108a617fc218858d0f2503be00080f301de08ac9d68e7881df00c407740f387a631b48e18229045604e420180f30d6a3c7c71185930b7e108c21b80ed02ea0424515826b21ba) (ReplayFast.packedGroup 6 0x1260018241074a16e429e89ff0d9e2f4480d863b261e0d6c2a98139271e049404f81b1035204d430d844d016a040c6d3803101021cec0828049039a0542081c1030225009e013814f0dda1b94608414f804e2f4c3708bce829710943e5873d0fce1ec4069814f077d034e3bf814b01a63a32081c50b23f2040c6bf8a3502eb142c2828f52804b2b740128aba82e31b5436782d10c0a40fa086c1af036604320abc1571d31014e015805282db19547dd415f87b241ca0abcda50256396a0aac0dd1df105465bd8b670dbe2de20a0c60d1ed104e64ed930f055d0026004813902824fc478040938126386c70f40f597fa03d45ff414f805e00cc68c414b9abe43046eb41418a12140477f41398a22413c2828f0880df01bc704803b1a6d04de7a485011e9501be6d38e0900663a9472e806f1d4504763fc811d0a161f52090c1210a02142c79541219e621414794411d93b23992086c10d145d045e5218a470db62912089cc0117fe1b7c5e6410d948e1b745224105810638cc7a588331d9d040e1ef850519f500260048eaa81eb1b6c60040ef941a290c3718a4681db291452186e9141903867a892a31be102d65da8aff175e2edc53589eb176102be5658ae3159a2b8204fc19703320aba041d0490fba0f746b8405d9bd201746f540298d92148c38f402798022ff43718bcc8013329407a400380063a5c01380b501da0024001858f048a4ab49e780290a7a49d4041826f27223562041c58f048a4f3c29e92ad005227dc66d80ed0312020c05793911e2a38c404f8f46816b00240018d35004e336c004800324ea00b405a8f711e7e25848658e3f0a22038205ac0ef01ba28a405a40ef90161f2c3d891231d11038651480dc81af42b476640af9c8200b45058f248093012459a409f80760382013c027013d01265a786df16a1009e0048003004e346c01880ef1aa24c1439f87b301ad009e0018da5004e000c081840d015e27dc0248f148207009c00180ed1d3503be4fb8026818f0e149e440af87be103452b408f806203ba013c02700063a62024c3df1a21009e04780490006031c0578105011e002402480c70206108c00183df040a0434286850b01ba009c11590771a2241fc12383e3007243846b68f9d1dba0524095875c804f3c940138e86821b0434982905f213104360018f14820b023c0048049018e040c001840d07be344473d410380063544982873f0f6600c406bc1811ab101260048049000602d697f8e068093000c69a40439fc6044a004c09f008627ec08280b5006a002406b93048013010c031804901ba041405a80090006040c7614105816a010c02480dd000604340f281051bbd04364ee8de0816b010c024810d0006018c6e88f15260a1d0c3c1822b01ba000c83b82032506091c05a8f46821b000c0218049021a0372024d15f0085002602190eb022e01240218009006a15241ec81810f721ecc3a287cd023a45647c9880b1be504761ec80632476477c1ec80631b9d045e02190eb0092010c001810d821a3744982873d0f9631ac7a0410d80c63c52024c04300920372044c08915e1041628690ca82070f640938549209103be1158ac681d700d482640c98a22141c7bb40438086027e0018e968087010c00180dd013e38c486690cb0812020c28681511c7d027e04f80430006040c01b9309082203748668104813f03bc02180030192027c7128d9100624c1439f87b3030238c204fc411219a0374075823b013e03b40e880971e8205cc11581531391027e04f809681d710442c78dc90062055479184030d6a03ac78a41059e7e143458d8ecc820700dc1c54043a282010a07dc03501ef15241ec93890ee903ae019841107b203ac9bc939081e70f648ac8e0281d700cc61e40e387b2296206fca091b19032e20880de8087000c74b80cb0006010c04b8e8900061ad4105843b021a08ac73d40d78e7e1ecc0c040cb80063a5c0018043012e027c00180af87b2456473d409f8b1e38c479f8f1500ee00c411590771e8e091c56385e718c213fc7a040979b2228246e8408f80063692041c40d08223902030c0ff248100f684a8dd2804f179c3558aae804b1b8c56f40098806128c0ba4003801209cc15e8025000500260018009004e000401e8dcb0312389a01ec027001200f4030800103123822030c4030002163c6c98d1d005a047c6f583d721a2104c39987bb25be1564211858f04d617942ef85e700c204dc1c18800807b002401381a70002364c21184030b1e09ac11d8a4903aa4c945158137012d00260008e7d0132009c0008009007a084c099808f0196020a01ec121006e46ba004c4030b1e047c00080d70266084c04c803d02e6032c4e38093001100f60008ea501ae149c00081330426100c013858f015e49d41f08b3f01c608a421b86b526224f3c62b84cd13fe112c1fb85530a6600f458f85e504ea0414599403d8082105c1238fe1013e2d2c01e874a81c700040718133042608f493a83e11631038e0008d1d1b6a45bc3a392b881af100c2c7811f004e000406b81a71bd5035e04c8001004e033c0b9858f0126035c11484372622016c6de80c91be2080c1c389c70272273206bc001004e033c049809902e6069c04c80c904762722067d0ef1b4d02be0a08da68127054c0d640278002009c73e4083a4ea05da013c22b004e)) (q (ReplayFast.packedGroup 6 0x3f9c20b8e5d0256165c04280550e75012602d91410091045e0008de481f710449ec40f581ee369a076c40f1579012607d80ed01ea016c00180011e8e05047bd91f700922a743e58edf24a63dc207dc0ed026e016c07686ab0a560ea4390866b0cce000c38e91350fae4a1c09292bd01ed03b602d80ed1d0e3d447b480031f1a03361e780cc81db03fc00180ed080614ac13083a9028612848ae8d5681db14ac07683a90d561c8438e86670cd63a2c6d38e7d000644d4943812501f603fc00180b7038647ac30b8615089a15847518e971d5215745fa8bfb0962303207dc003024238f408b8f6281db14ac07f8003075204d435580ed01f504fe78b883b1c650486917873b1f62382441d8ea8822f48bc39d8fb110663b1476d883b1dc9044e6e08084821b10349df4105804e39f2011c3d30045016e082805b004d041602d8e7c81d71694951405b81d6016c09b40ed8e3a44d4184835481d7016c745409980020f648ac8de2812709340af405b8296016a044c3090225016e75380eb020a02bc04c80eb1d56149408a85510a86043402d808901da101425191e5099a10ec34493b92351022609d8173012602244e940ed82e6024c58b40eb827e026487790911b4d032e5198e3c8133026474880991d5e02bc0758ea701330484065809900023cfa06bca5301ad026605781210196045c0a980ed25d21f240008493028a0264058886710ca49640a84153822e053c07641519e8a4c2c718414f817a35ea0a5c9dd015d051606e8001047242b40b981451c3208b40a68af2828b054c1168af2820b281c09982130aa2041209fc133042615442a18b5482433a2c065c1170aa2150c0654117822e048409b41398002374209bc0011d11048608b81151402000404b4117822e369a08ecc051ec1045e8488e8a803f01e47d893e3269e3ed48d38ecf0b06007a089c32506a904363d18d6a820b150c4f1410380023a7207dc71f226e0e0c0df40f78002369207ac0011bcd03be2a2929a803f091c0a4801e805700ac3f5405b8452016a076c20301d902768e38583013902be0578ea4813b10440479077260a034c27e82470e76002c0e38221044e3ec404e833702920cb40df40ed8aa2084c10c40d3845e080c8fa40cb845a08e45bf40c3806608bc93792dc816b12c41cc40258db20092057c0011d35027e01783db2721020e06e8f00810300cc3f5405d8002000c74f402d80063a12013c0011cf50096600939d206e05c45614015953a005441b80251d4a009400a8027145236aa013c0251d1e009c20792bb0f961cf475692311cc1009e0018eb6804b2a740128027002a28a46d34025804a009c00a8837005901668ce8b86805b3a8c35d86d9000614042c9823b02121b54600802d00322b7a016c1b1148d009e36c8003010200b401380250d76005402c805d0a0a10645148001157a346a02cc04f07b60f845f5402d8db2000c0408027004a005428286bb0832000452380b3157a3742013c02d002a1b6400180590106009c0008d508107016401680250d76005402e8d30805b00b407b805900df000478a4027816e009a02ec0b7148d009e36a932702ca4542012c025004e00540018505081a2af407d8a291bb1009e00a8003004e06847974027802a000c013405983420052013c0fb03423c7a00ac0271d4a009c00a808300b2017454e86bb00de091c10b406f8db2000c6278245027e01bc05e933f0a022e646b881db040245f45b04083804e3824013805900ba429c6d340818daa4c9c992405d804e005473e4059804a009e54e8059004e000472040278102000c013805900ba020c8a0840f013e49548fb83db1af1027e3e48fb1221234ea041c40f1ea649543e48fb1221245046af4081802a016409090cb1e3501760008f7480b32a7402c86bb0a0a009c36c801500060174037c407189e0914037854f18022e1c0dc827517a501be2038c4f048a04fc2a78c01170e2e640dc81db17a645f413c8b6080bb00547018015004e0164037805d189e02f4698405d881a0172037c5051e324ba43e487c5277642b4760405d806a0f6c0c5939080b3009c00a800300b203ec71c40599d26313c05e80591a7d009e54e80150006009c02e81611e7237e47c880771ca1017607d802680b314141ed803b028a3a12013c015000605d47ac842b0f961cf40138f1b260a375a013c17500063d643e380490efe009c60e80cb1b1d012611d859324ad009e3bf8c1d1b6500561038014804b000c7544015802a100c35a8143048249ac88d40158db2000c0249037074a005401380ef018606940d8805d0006012481b83a5002a009c07781b1034a32c40019037004a009c27e90ca804b1dfc0124015874a09040249031271e0abc00a8059034a06c402eccb100de3a2a02cc049002a09041d29031271e401418a901b010204dc02c8351037e0c94834405980ba04942a48082802b09041d29031271e0abc80d8001013e02040d281b1196200540ab88e8802b1a2429e8059002a10240a5842b0f961cf43f383d901a5027e6bf81750a0a142c4de8e4c81032ddc5d881cd1699012602482451f8249ac0bc406784824e02024c00300ce0124076939d022d019e0018049047616e493589ff00ce1b3c5e8810d037202bc08e80f48093012411d80030b7218ec2a9903f0a6e14d416982d11565) (ReplayFast.packedGroup 6 0x6409b803b00ee0f6c9728003002a2b5c21482290f961ad42d340538806019a01dc019026e0f6c03b92e50002000c01d8e4307b6100c24e937f0f961464407403b87b64b94201849d082200ec4fc90bf014e031428c805301ba0f840c38a0e814f0f6c20892e50806127428e880f2525017e32c805e8033006488080a6818316740cd40bd8d1a47a41f285a0814f02f400192ff1c1e4bfc09b802f014e46fc7064091805e38342068090814f04dc00c80bd014e4bfc06580c1000600bc1ed92af077e1ecc3e693cb1c2617ac6b540cb826e0f6c0178003255e0efc3d987cd279644940728e20814f02f409b8e0b000642a4757409982c2384203ec3b325861f2c3f38495236601f2048cc091c1d006609b83db0122000c00c92e5013206dc0538d8123c1029e0018cf71ce50266000800319ee3db200cc1370122026400c80a70002000c01783db1bc24e942a58de2814f000c0178df5237e37ca00cc0031b5a006482980a701b9030e01783db01dd02660488003026e02646d68073277d026604881370132000c6d6802f07b603942a483bf0f661f349e58c8b1b3502660488003026e00bc6ca8c8b1be9024605e813707b60af4048809902c2030c0b08001005e0eac8268f74818739d496c91e28123024409b40bd826e02dc4de8e10816f058409b40b580761cd43a4925f054e4a82053cfdd20ca449204ec0010dae3792033c6a90bda019a04cc0011d31025e89a933f0d560d5a047c6ab0bda4312044c0011a6901de97f8d8c80c30e9405d815b249a09748ee920100360c8a02cc0bb04b208cc4fe405584b22e1400e80a680a304d40e040498a3e3d1a01ed1fb0e7a1f2c3a184f90a8a4b6c97d40399a0e12a403a4027897a46a200cc0011bbd002e00c800b004d00a620592668033002c73e4015881a03ea005c00b016e00f2005c01521de002c00c80290002374471890a71e8900a600a800b003200a487783f9219900a661780198016005487780191ba63d3c1158e33040610740208f3c803300540058019019d002e00a8039001600040018e9121de03fc6e8809d1c61002e01c801521de374c018800b00063a4496e873b1f6238cc79e91a702923ed4123852701fe165c00f851b01a649cc0e38ecf005246d201ec0150016050c030801e807300e400a90ef0006026400a8527028600e400090ef0092025a01cc01521de000c01c822d045637b201cc0031d4e149c07f90ef0016050c00f8543243e0ea4075843b037e364c6ee8d4b235100a62938143001641f40d1801f0946165c19286950d5a02248384015805202f401b913f001600540228029017a41bc2f94015802a04dc00a80011412381a014c015005204da019c0cd1b4900a6014801522c2045400187ad219900a60148da3005238140148033214e3a4a019c0291c0a00a4001801501863a42014c02901be0052014c01501c603ca00ac14f0016005436c801f8bf2000c2fb40159d160054001801f1bde03346ee401f802a08ac00192a30e7e1ecc00f80cd1d2d007e89e8f668033038472480cd1c79005600585f322be007c00a8f511e9a3cf47a48dd3003238ca00ac01f0a4200546f88ded0d9208b42a1803d02d23f5c10186890f6e1ca41d480510b01005600f852101fe002c02785f90aa20ea400a401f9d56369c2a8852b01fe013c1d480151e7a3d247198f4b260a007c39d4015806600a411692dd0e7e1ecc08e8543073210ec7d68689002a2a0c5e58a2d200e13ec0cb8b14805308348ac40158a8602d47d6400b801639ec0008e7d00170154005801519e601548a080290002002c02a801522c2000c01c8d911c7e390c28580ec807300a4000800b00aa000c6d280010db201dc126808f04564c1464e85930e860f2c07f8783007208ec13e80170dca0164112407780ee3dba014c02922820152014c055001600548b08003005203840658e3281c3429c7a7812322b101ce208840d1b2d01560a780731d0601cc73c80731b4201548e780e081df150c63240e19836000471240d988160f34953936080e701cc02a80d900023d0a06cc055013201ce06c80731b45036602a807301b200042a88e31016e28da06cc055018703fc04e407380e603dc02a40739402015673e814f1d4e002c6d380550a4e050c0248e8a80ab01cc02a8e8a80e71a347514049845e150c075400b80924584005807301530004703407380e6002a042c0011d3d01ce0008411219a3a2201cc24d260a3f9439d81ff1f6201cc01c8fca80b70e841cb82ea8017053c73e800b1b4d00a66c98ddd000637bc01e91a08017012401491611c12000c75493050e861cec3bb8fb100b63f2c00581de80b73d3c09f8f3c80ab150c0614019845e3f9c00c86c90a46105c089808502921cec0548814805300a402a8f2d1b963cbc7908f170462324202ac0290092458402a8ded1b2637746f7824d007a172202ac0290092458402a805b1c8e3d947a6820d2341016e117805b100a1a4c29e81ff01dd01567c4822f00a9016e71e8c911c6501567c48f670e4e3d3a014c0550092165c02d80291d46146c08f8199098a339a02dc055009245847438f8b1f063da46f88e4b045e105c06c80e08053165c2908183083e1b2463083a90bb62d0481d80290aca058c335861d04c90156024852122c23a9c6d38e7d1d563a5c704822f0d92))) (q (q (ReplayFast.packedGroup 6 0x3ebc3b88fd9015e08ec67e814d0a06436c18c80c7032500460508015183602a4058809b009e01b43a08fd9013a004434486ab2602143c04a404f802a018c00580908023005460d823b092a00441d980630016029c08380f700f201b43a1873b0e821e0c3b88fd9013e014c20a87930b16162402780950a3e08ac27b404f809e143c1c3819500d212e4068814901da2ac43a9824701e20bf413f40b1893a3162054c01500c60412053c015006f00dc4fd8c1a806f005407d803713f602a201bc01500c6002c01b80b10232167405380890aa217cc2a28567221903ee985801481ef024407a812700dd03ce03180d58132000c06a809c81df02fc029800307a20272041c083025e0212076c43d087e1cc200ac00d0029039e00e8b8481bb149c0da40d7894e1a0408540d5988a014a006c00d013a02849f480528117124c9bd407b81ae037409780de8083036c1e88154806b27cc02940279526032a006c003014226f404c80a1001a014c4f880be801b009c07a8035017e002c0828053013602441168041082e42b4037874d001a467a01ac0f50016014c04880410b2e03bc057820922e9009e07980f5017e0ecc03d808b00a6026c020854b006a0f3c9d887b70f5e1ed427c87bb1fb2464c889935f09a24afc1f681c70a7204942ad872301ce035404a868d01da42c41f4858702da009a079cdc501e903be202811e81db1a342d040d3825204b4069406199da02a2007c2bf00c1001e003800e8003000409940eb80023432072c00113c1038e0008f8881c3000467a40df800237ba06ec0011bd9036e0008f0481b3000463e40d7800236f2069c0011b69033e0008cf88197000428b40c980023d92062c0011f09030e0008f8a8183000478140bf80023a9a05ec0011e5d02de0008f7e816b00047c140ab80023df2054c0011e99029e0008f3c81430004745409f800231fa04ec0011d51026e0008ea28133000469b409580023aaa049c001190102460008e6c8117000463d408980023d3a042c0011f0d01f60008f8080ef00047c6407380023c1a038c0011dfd01be0008e5c80d70004770406780023b6a032c0011ecd01760008f6280a7000474b40498002377201ec0011ec100b60008ce4805300047b440238002374a00cc0011b9500567048001816e01740818019236200b400c80230052381400a8045000208bc6768f45260a019c01e90770406034c8e387430e76141c2888e8d048e00341f487831f5e3d047a3851b03de0a040a48ecd031e043a016c029002a09cc03240298046005470280631cf1008e00c8411187604da00cc02300520064016840d273d00b62a18049002a306c1ec807700de00b4904806a805b0f64016801500164824776404980e2014c024840d07b201cc27f937c80e710341ec8e6f0a0e4df2029c54307b2005460d805280df02147264053810a383200cc0290a92005460d802300e60062014c02300a604e400a803704e6002c06e80011e8208b42a285070b8e3d14985802926123cfa029c13900a6000478a800100de005403180dd1c623cfc05f808880df053c00a405380023c54024cdc5002900a600080d71c61008e03e80530046045404883d9241200a400a800b03fa4df2011c551002a01f400580a100a604e474680dd03fa01241e5802307a6332c11682030a8a171c3c08f451e8e036c28f8e3116ea28b42cb80890116046a024c015001607f4037842d00021f2c82e822d0a8a445411c804916e901f603e80f70a86024c03880dd03fa0f647eb87b30f9a4d147eb87b30f9a1edc27c801500c602f47cf80d91c8a03947214093802a01f4031805301230f642a18001010a38fa044ca5300023b3203ec0f7002a018c02980011d1a01c406e8e3114a602fc766407181360052029c49d00e2107c029807d278204e203ec0151b8a01f2042c035273101f609c801500c600d40008c8b1b2101c6038807783560052038c071022e00046e48dd1022a024c6c84071802a371409c90950139019e8e383e51579019600580dc805f02cc8ec4015802a04da016d3b526890056044802f002a282c0164053880a04c2016c02d002a09cc08a80a8805b05840018d3f00ba00b4029802f07b6103c04f917b0a7a10ec0fa4053805a014c02e840f013e14f4122840700023a6485680dd000207f472d812900f9014e02e8015005a28a40008c4d1c0d00b60b0802d000636ba016c0150002000c0168e9e807707b424d402d805e0f6c11590fc803300d49c94015802a006405b802c803304dc00a81151d0600bc6458e02802b00548808015003204dc01783db0076000c0ae806500021f5c02980c925861f2c39e87b1077a0efc21d853d00ce48bc09293e080cf000400181611bc9019606e80bb04b208dc2c98221003a072c05583f70a4e1ad420185bf098e112c2a9403b826e006400a803b00ca019c6d68eb518ba178c7314067821a33dc6d540658206037405d83db018100ee01d8001026e3a7400083db19ee027407280c30a22379a01dc015057a0eac06e4015826e4bfc00a80030131005609b801525fe024200ac0a9026e006400a803b21f6127428c80dd0486101401783db00e2019c09d925d00ca025400b843b14064b8c14682910f6202d2033c0011cb63a8428887d0807704dc00c801500761274202817f010900ee9de8102802b) (ReplayFast.packedGroup 5 0xfc236846f008d00fe09281670a4213d422c8f9501b2016c567403b804e00ec0b3852109ea11647ca80d9008500ee092852102020e84567403982ce14847ca878d01b24584210820f007204041858ace804f059c290878d22c205f4269821315da2d3454c8b6100762d7c01f802706762cba01fc6e5068e2cda01dc6dd03a649f4065400d801a2c3c00689d5057900e601d82ea801b458401f803909a605f40b386d90a46118c22f84610f1a00041099275168e2bac5338b3f0602034406587f70fea208c3b292d1072600345928b4906c20d04599403f8f1a148c36c916102ce05f4269803f0002084c1f09275168e2bac59f8b3d01961fdc3fa88230eca4acc16382c9001900fe3c6803902ce148c36c916102fa134c235846f0002084c93a803e80871084872403f95d6299c59f80cb0fee1d5c4048309164900e60b38523084200e427984a52392458401f866707c21134243403f87c2123201cc1670a4613d436584211f2a03e201bc1670a423e5486c88010aaa007402690d706fe0cb419b91dd159d005e368816f002d004662280c8801700440054033804203d2018d1010029008600a89fb01a9005e1c080ac8023018c00a40058132005401b8099008a001400a84a902d6234401f4005808a0264008843b002a00cc192804f013604b40188593161e001411d82250042005c05280a1245e20946e18741079614f47ec803900d20672018c03300860264022804f013604b4008843b0062477c3a08fd901fa021404380c4809f018400a40338142010c06f8099002a018c0198018808b05f4022809b01ee03d404c804f0029011607a80d301320284022801080870264021801480d3038407e80ce80c302840e88c1a809f004421d80a11836078c6e14045887649ec412400d801a0562008c0150022010e001803f98360282008c011015200fc02280a1009e0054092922f0e763ebc60d813d00de057402180ae808b0044053801500c6002c0a380a9007e0114044806114c20012022c03f015208ac00a80630016029c0088147008a306c04d804f047600e42a489f48073005460d80630016164c11d80750072124464f86890d5600240404045802a306c11d803f015208ac01f853d002a018c0058011024a41241e58c1b014e01140a380d901260c942c98a2b021208948c38fc6807f029c07a4011814e03d4050801500c6002c01f80e5002202a400a8c1b047601bc0028cb1014608ac4d9403f802a306c0318a9d007e007a008c0a9014e0054031800b020e03dc0508c1b002201a404d86b50996013c963873b1f5e02bc11d8a9d19fa007c38a93c280d30244036873b0e82)) (q (ReplayFast.packedGroup 4 0x264008801500c60264102800f00f200243e085850462151402e80670b46001c24b8794802703ac055849700d5000e00a80130082000c00b80c08027004c001801b0139004e00c801280370054007807f025e03ba00cc015001e018c04c801f1006028200bc015001e018c04c8a3d02a9003e01880f4801342740188015001e002405c807a8013427400a85e30011003e02c80148013005403f800901c2003c05c801880130054520801500b2005403f801700c602642968009004617bc00e801b004a124c35d80db01c61a3401540238172005200ec015002e01cc00e80768033006405b401d825e030a00dc0150106031200bc01b002e427400e401f800602fa00bc01504e60af405d815b075a14ac12e92b50386005c8ee401d803a004e0188012803b03cc00a401b802a17b42f58031074e004c05d815b00a1006600a8071025e01f200bc01500c6097c1ce82ac8027005404880bf025e0272006c0e71f7d000600a80d9001a00dc0b38421000246742908019016600bc0258c19002e006c009801d00be035c3408225020202340de4019803e012401b80df00461e340668018803f00dc8b080990f1a007c05e8065228a022200fc78d020a458404c882b00a50006006878d003e1e348b0800102ce148427a8459004e049401c803b05be) (ReplayFast.packedGroup 3 0x500060004115800680030004010803501e9001e0198000800b001c0028090800f002c04c400181420054000811480070414000c015000606dc04e800900de0054003800300021f5c05d800f0012018c04c800d024a04ac1d28241012e023c0298bab00ae1efc07487f1038a06ec27e85270292004c055924701690036003800300021f5c00b80150006000402e8497005a02ec13982bd170a068400680550022072c2f683ed02921d7c01487ef0116037401e4017802a018c6228098802300545be805506320442003c015013a000c00087d700c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28734 : (runProg 6 (evenMask 217) (s28734,get4 s28734 0) p28734).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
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
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1079 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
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
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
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
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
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
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3906 := (m.poolC true [14] [4, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [4, 32] 0 1 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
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
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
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
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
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
  have Z4585 := (m.poolC true [35, 62] [4] 0 0 (by decide))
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
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 50] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 50] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 50, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 42, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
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
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 28, 50] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 45] [58] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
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
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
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
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h18 h38 h52 h56 h74 h82 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s28734 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3799,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u18 Z1001 18),(R Z4835 u8 8),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨(R u101 (R Z1904 u69 69) 101),(R Z5849 u56 56),(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u57 Z2929 57),(R (R Z7038 u10 10) u74 74),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z4092,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨(R (R Z1227 u8 8) u56 56),Z5034,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),(R (R (R Z6204 u10 10) u74 74) u104 104),(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3142 121),(R (R Z7233 u10 10) u74 74),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4388,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1404 27),Z5245,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2438,(R Z6624 u104 104),Z2438,Z2438⟩,⟨Z3300,(R Z7463 u104 104),Z3300,Z3300⟩⟩,⟨⟨Z780,Z4644,Z780,Z780⟩,⟨(R u91 Z1597 91),Z5496,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R u52 Z2673 52) u56 56),Z6875,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,⟨Z3546,(R Z7806 u104 104),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3859,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4873 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1999 101),(R Z5990 u98 98),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2945 121),Z7081,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z324 u8 8),Z4160,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1246,Z5100,Z1246,Z1246⟩,⟨(R u101 Z2310 101),(R Z6262 u104 104),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u94 Z3193 94),(R (R (R Z7264 u10 10) u74 74) u99 99),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R Z669 u69 69),Z4460,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨(R u94 (R u85 Z1475 85) 94),Z5340,(R u94 (R u85 Z1475 85) 94),(R u94 (R u85 Z1475 85) 94)⟩,⟨(R u108 Z2468 108),(R (R Z6731 u10 10) u74 74),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3316,(R (R Z7652 u99 99) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z810,Z4708,Z810,Z810⟩,⟨(R u94 Z1644 94),Z5591,(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z6905 u10 10) u74 74),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3885,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u94 Z1136 94),(R Z4897 u8 8),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R Z2138 u44 44),Z6084,(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨(R u121 Z2977 121),(R Z7140 u99 99),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z393,Z4232,Z393,Z393⟩,⟨Z1307,Z5156,Z1307,Z1307⟩,⟨Z2371,(R Z6462 u104 104),Z2371,Z2371⟩,⟨Z3234,(R Z7333 u98 98),Z3234,Z3234⟩⟩,⟨⟨Z712,Z4524,Z712,Z712⟩,⟨(R u94 Z1539 94),Z5376,(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u18 Z2548 18),(R (R Z6763 u10 10) u74 74),(R u18 Z2548 18),(R u18 Z2548 18)⟩,⟨Z3376,(R (R Z7736 u98 98) u99 99),Z3376,Z3376⟩⟩,⟨⟨Z827,(R Z4765 u8 8),Z827,Z827⟩,⟨(R Z1737 u38 38),Z5688,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨Z2805,Z6941,Z2805,Z2805⟩,Z3649⟩⟩,⟨⟨⟨Z182,(R Z4028 u8 8),Z182,Z182⟩,⟨Z1184,(R Z4933 u56 56),Z1184,Z1184⟩,⟨(R u108 Z2252 108),Z6158,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u52 Z3063 52),(R (R Z7183 u10 10) u74 74),(R u52 Z3063 52),(R u52 Z3063 52)⟩⟩,⟨⟨(R u91 Z554 91),(R Z4300 u56 56),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1388 91),Z5190,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2414,(R (R Z6569 u99 99) u104 104),Z2414,Z2414⟩,⟨Z3270,(R Z7371 u104 104),Z3270,Z3270⟩⟩,⟨⟨Z755,Z4585,Z755,Z755⟩,⟨(R u27 Z1559 27),(R Z5414 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z6845 u98 98),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3446,(R (R Z7770 u99 99) u104 104),Z3446,Z3446⟩⟩,⟨⟨(R u18 Z909 18),(R Z4792 u8 8),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),Z5778,(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2856,(R Z7004 u99 99),Z2856,Z2856⟩,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3813,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z1008 52),(R Z4846 u8 8),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨Z1958,(R Z5857 u56 56),Z1958,Z1958⟩,⟨(R u121 Z2933 121),(R (R (R Z7045 u10 10) u74 74) u104 104),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z287,(R Z4108 u56 56),Z287,Z287⟩,⟨Z1233,Z5061,Z1233,Z1233⟩,⟨(R u108 Z2272 108),(R (R Z6212 u10 10) u74 74),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3158,(R (R (R (R Z7248 u10 10) u74 74) u98 98) u99 99),Z3158,Z3158⟩⟩,⟨⟨Z621,(R Z4408 u56 56),Z621,Z621⟩,⟨(R u91 Z1424 91),Z5253,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2445,Z6656,Z2445,Z2445⟩,⟨Z3304,Z7474,Z3304,Z3304⟩⟩,⟨⟨Z787,(R Z4660 u56 56),Z787,Z787⟩,⟨(R Z1627 u30 30),Z5506,(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u37 Z2712 37),Z6882,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3566,(R Z7815 u104 104),Z3566,Z3566⟩⟩⟩,⟨⟨⟨Z35,Z3864,Z35,Z35⟩,⟨Z1095,(R Z4877 u8 8),Z1095,Z1095⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6030,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2949 57),Z7112,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z348 u69 69),(R Z4176 u56 56),(R Z348 u69 69),(R Z348 u69 69)⟩,⟨Z1250,Z5115,Z1250,Z1250⟩,⟨(R u101 Z2317 101),Z6276,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,(R (R (R Z7270 u10 10) u74 74) u104 104),Z3198,Z3198⟩⟩,⟨⟨Z675,Z4476,Z675,Z675⟩,⟨(R u94 Z1483 94),Z5356,(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2477,Z6742,Z2477,Z2477⟩,⟨Z3326,(R Z7661 u104 104),Z3326,Z3326⟩⟩,⟨⟨Z814,Z4724,Z814,Z814⟩,⟨(R u94 Z1648 94),Z5596,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2784,(R (R Z6911 u10 10) u74 74),Z2784,Z2784⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z3976 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1154,(R Z4901 u8 8),Z1154,Z1154⟩,⟨(R u108 Z2144 108),(R (R Z6101 u10 10) u74 74),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2981 121),(R Z7150 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z403 u104 104),Z4248,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨(R u27 Z1365 27),Z5173,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2377,(R (R Z6534 u98 98) u99 99),Z2377,Z2377⟩,⟨Z3245,Z7338,Z3245,Z3245⟩⟩,⟨⟨Z724,(R Z4540 u56 56),Z724,Z724⟩,⟨(R u94 Z1543 94),Z5380,(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 (R u18 Z2557 18) 52),Z6773,(R u52 (R u18 Z2557 18) 52),(R u52 (R u18 Z2557 18) 52)⟩,⟨Z3384,(R (R Z7742 u98 98) u104 104),Z3384,Z3384⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),(R Z4769 u8 8),(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨Z1791,Z5716,Z1791,Z1791⟩,⟨(R Z2829 u56 56),(R Z6973 u99 99),(R Z2829 u56 56),(R Z2829 u56 56)⟩,Z3689⟩⟩,⟨⟨⟨Z186,(R (R Z4036 u8 8) u56 56),Z186,Z186⟩,⟨(R u85 Z1189 85),Z4979,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2256 108),(R (R Z6172 u10 10) u74 74),(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u108 Z3094 108),(R (R (R Z7192 u10 10) u74 74) u98 98),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z565,Z4320,Z565,Z565⟩,⟨(R u91 Z1392 91),Z5196,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2420,(R Z6584 u99 99),Z2420,Z2420⟩,⟨Z3277,Z7387,Z3277,Z3277⟩⟩,⟨⟨Z760,Z4596,Z760,Z760⟩,⟨(R u27 Z1566 27),Z5461,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u99 99),(R Z6850 u99 99),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3463,(R (R Z7775 u99 99) u104 104),Z3463,Z3463⟩⟩,⟨⟨(R u27 Z954 27),(R Z4798 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1885 37),(R Z5783 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨Z2889,(R Z7010 u104 104),Z2889,Z2889⟩,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3824,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1037 u82 82) u116 116),(R Z4862 u8 8),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R u37 Z1962 37),(R Z5870 u56 56),(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2937 121),(R (R Z7051 u10 10) u74 74),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨(R Z295 u69 69),Z4124,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z1237,Z5076,Z1237,Z1237⟩,⟨Z2276,(R (R Z6225 u10 10) u74 74),Z2276,Z2276⟩,⟨(R Z3180 u30 30),(R (R (R Z7254 u10 10) u74 74) u98 98),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z642,Z4428,Z642,Z642⟩,⟨(R u91 Z1428 91),Z5276,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2455,Z6681,Z2455,Z2455⟩,⟨Z3308,Z7487,Z3308,Z3308⟩⟩,⟨⟨Z796,Z4676,Z796,Z796⟩,⟨Z1631,Z5526,Z1631,Z1631⟩,⟨(R u101 Z2732 101),(R Z6892 u99 99),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3574,Z7835,Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3874,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨(R u18 Z1114 18),(R Z4887 u8 8),(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u57 Z2076 57),Z6042,(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u57 Z2953 57),(R (R Z7128 u98 98) u99 99),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z380,Z4192,Z380,Z380⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5124,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2341,(R Z6317 u104 104),Z2341,Z2341⟩,⟨(R u94 Z3202 94),(R (R Z7281 u10 10) u74 74),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨(R (R Z697 u10 10) u30 30),Z4492,(R (R Z697 u10 10) u30 30),(R (R Z697 u10 10) u30 30)⟩,⟨(R u94 Z1530 94),Z5361,(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u57 Z2493 57),(R (R Z6752 u10 10) u74 74),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3341,Z7673,Z3341,Z3341⟩⟩,⟨⟨Z818,(R Z4752 u8 8),Z818,Z818⟩,⟨Z1659,(R Z5634 u56 56),Z1659,Z1659⟩,⟨Z2795,(R (R Z6916 u10 10) u74 74),Z2795,Z2795⟩,Z3633⟩⟩,⟨⟨⟨Z161,(R Z3996 u8 8),Z161,Z161⟩,⟨(R Z1170 u21 21),Z4907,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2188,Z6122,Z2188,Z2188⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7165,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4268,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1379 91),Z5178,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2381,(R (R Z6539 u98 98) u104 104),Z2381,Z2381⟩,⟨Z3259,(R Z7356 u98 98),Z3259,Z3259⟩⟩,⟨⟨Z732,Z4556,Z732,Z732⟩,⟨(R u94 Z1547 94),Z5402,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R (R (R Z2590 u82 82) u98 98) u116 116),(R Z6820 u99 99),(R (R (R Z2590 u82 82) u98 98) u116 116),(R (R (R Z2590 u82 82) u98 98) u116 116)⟩,⟨Z3390,(R (R Z7747 u98 98) u104 104),Z3390,Z3390⟩⟩,⟨⟨(R u18 Z898 18),(R Z4777 u8 8),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨Z1822,(R Z5748 u56 56),Z1822,Z1822⟩,⟨Z2839,(R (R Z6992 u98 98) u99 99),Z2839,Z2839⟩,Z3696⟩⟩,⟨⟨⟨Z190,Z4052,Z190,Z190⟩,⟨Z1199,Z4993,Z1199,Z1199⟩,⟨(R u108 Z2260 108),(R (R Z6186 u10 10) u74 74),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3106 57),(R (R Z7197 u10 10) u74 74),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R Z589 u10 10) u44 44),Z4340,(R (R Z589 u10 10) u44 44),(R (R Z589 u10 10) u44 44)⟩,⟨(R u27 Z1396 27),Z5216,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2429,(R Z6600 u99 99),Z2429,Z2429⟩,⟨Z3292,(R (R Z7445 u98 98) u104 104),Z3292,Z3292⟩⟩,⟨⟨Z771,Z4612,Z771,Z771⟩,⟨(R u91 Z1580 91),Z5474,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2655 52),(R Z6857 u104 104),(R u52 Z2655 52),(R u52 Z2655 52)⟩,⟨Z3472,(R Z7786 u99 99),Z3472,Z3472⟩⟩,⟨⟨(R u91 Z971 91),(R Z4805 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1891 101),(R Z5803 u56 56),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R Z2907 u116 116),(R Z7015 u104 104),(R Z2907 u116 116),(R Z2907 u116 116)⟩,Z3754⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3840,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1041 u82 82) u116 116),(R Z4866 u8 8),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u37 Z1972 37),Z5965,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2941 121),(R Z7059 u99 99),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z300,Z4144,Z300,Z300⟩,⟨Z1242,(R Z5084 u56 56),Z1242,Z1242⟩,⟨(R u37 Z2294 37),(R (R Z6232 u10 10) u74 74),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R Z3184 u30 30),(R (R (R Z7259 u10 10) u74 74) u99 99),(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z656,Z4444,Z656,Z656⟩,⟨Z1447,Z5317,Z1447,Z1447⟩,⟨(R u108 Z2462 108),(R (R Z6714 u10 10) u74 74),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3312,(R Z7646 u98 98),Z3312,Z3312⟩⟩,⟨⟨Z806,Z4692,Z806,Z806⟩,⟨(R u94 Z1636 94),(R Z5583 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z6899,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3589⟩⟩,⟨⟨⟨Z88,Z3880,Z88,Z88⟩,⟨(R u94 (R u85 Z1129 85) 94),(R Z4891 u8 8),(R u94 (R u85 Z1129 85) 94),(R u94 (R u85 Z1129 85) 94)⟩,⟨(R u121 Z2109 121),(R Z6070 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 Z2973 121),(R Z7135 u98 98),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z385,Z4216,Z385,Z385⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5136,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2351 u38 38),Z6341,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3211,(R (R Z7286 u10 10) u74 74),Z3211,Z3211⟩⟩,⟨⟨(R u94 Z705 94),Z4508,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1535 94),Z5370,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R u121 Z2529 121),(R (R Z6758 u10 10) u74 74),(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3359,Z7680,Z3359,Z3359⟩⟩,⟨⟨Z823,(R Z4758 u8 8),Z823,Z823⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5666,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2801,(R Z6936 u98 98),Z2801,Z2801⟩,Z3641⟩⟩,⟨⟨⟨Z172,(R Z4012 u8 8),Z172,Z172⟩,⟨(R u85 Z1177 85),Z4916,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2203 108),(R Z6137 u104 104),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R (R Z7178 u10 10) u74 74) u98 98),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4284,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1383 91),Z5184,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2392,(R Z6552 u98 98),Z2392,Z2392⟩,⟨Z3264,(R Z7361 u98 98),Z3264,Z3264⟩⟩,⟨⟨Z749,Z4572,Z749,Z749⟩,⟨(R u94 Z1551 94),(R Z5408 u56 56),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨Z2594,(R (R Z6839 u98 98) u99 99),Z2594,Z2594⟩,⟨Z3437,(R Z7761 u98 98),Z3437,Z3437⟩⟩,⟨⟨(R u18 Z905 18),(R Z4782 u8 8),(R u18 Z905 18),(R u18 Z905 18)⟩,⟨(R u52 Z1830 52),Z5773,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨Z2850,(R Z6999 u98 98),Z2850,Z2850⟩,Z3713⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z4076,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1212,Z4999,Z1212,Z1212⟩,⟨(R u108 Z2264 108),(R (R (R Z6197 u10 10) u74 74) u99 99),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3132 121),(R (R (R Z7228 u10 10) u74 74) u98 98),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4360,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u27 Z1400 27),Z5227,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2433,(R Z6612 u104 104),Z2433,Z2433⟩,⟨Z3296,(R (R Z7453 u99 99) u104 104),Z3296,Z3296⟩⟩,⟨⟨Z775,Z4628,Z775,Z775⟩,⟨(R u91 Z1590 91),Z5492,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u52 Z2662 52),Z6869,(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3538,(R Z7795 u99 99),Z3538,Z3538⟩⟩,⟨⟨(R u91 Z980 91),(R Z4811 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1896 101),Z5841,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7029,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3803,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u52 (R u18 Z1002 18) 52),(R Z4840 u8 8),(R u52 (R u18 Z1002 18) 52),(R u52 (R u18 Z1002 18) 52)⟩,⟨(R u101 Z1939 101),Z5851,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2930 121),(R (R Z7041 u10 10) u74 74),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z4096,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨Z1228,Z5036,Z1228,Z1228⟩,⟨(R u108 Z2269 108),(R (R Z6209 u10 10) u74 74),(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3143 121),(R (R Z7235 u10 10) u74 74),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4396,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1421 91),Z5248,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2439,(R Z6625 u104 104),Z2439,Z2439⟩,⟨Z3301,(R Z7465 u104 104),Z3301,Z3301⟩⟩,⟨⟨Z781,Z4648,Z781,Z781⟩,⟨(R u91 Z1598 91),Z5498,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2700,Z6876,Z2700,Z2700⟩,⟨Z3550,(R Z7807 u104 104),Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3860,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4874 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2000 101),(R Z5994 u99 99),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2946,(R Z7108 u98 98),Z2946,Z2946⟩⟩,⟨⟨Z334,Z4164,Z334,Z334⟩,⟨Z1247,Z5102,Z1247,Z1247⟩,⟨(R u101 Z2311 101),(R Z6264 u104 104),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3194 94),(R (R (R Z7266 u10 10) u74 74) u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨(R Z670 u69 69),Z4464,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u94 Z1476 94),Z5341,(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨Z2471,Z6732,Z2471,Z2471⟩,⟨Z3317,(R Z7654 u99 99),Z3317,Z3317⟩⟩,⟨⟨Z811,(R Z4712 u56 56),Z811,Z811⟩,⟨(R u94 Z1645 94),Z5592,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R (R Z6907 u10 10) u74 74) u98 98),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3886,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1137,(R (R Z4898 u8 8) u56 56),Z1137,Z1137⟩,⟨(R (R Z2140 u10 10) u44 44),Z6094,(R (R Z2140 u10 10) u44 44),(R (R Z2140 u10 10) u44 44)⟩,⟨(R u121 Z2978 121),(R Z7143 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z396,Z4236,Z396,Z396⟩,⟨(R (R Z1330 u10 10) u30 30),Z5159,(R (R Z1330 u10 10) u30 30),(R (R Z1330 u10 10) u30 30)⟩,⟨Z2374,(R Z6464 u104 104),Z2374,Z2374⟩,⟨Z3239,(R Z7334 u99 99),Z3239,Z3239⟩⟩,⟨⟨(R u94 Z713 94),Z4528,(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1540 94),Z5377,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u52 Z2553 52),Z6767,(R u52 Z2553 52),(R u52 Z2553 52)⟩,⟨Z3378,(R (R Z7738 u98 98) u99 99),Z3378,Z3378⟩⟩,⟨⟨Z828,(R Z4766 u8 8),Z828,Z828⟩,⟨Z1773,Z5690,Z1773,Z1773⟩,⟨Z2806,Z6943,Z2806,Z2806⟩,Z3661⟩⟩,⟨⟨⟨Z183,(R Z4032 u8 8),Z183,Z183⟩,⟨(R u85 Z1186 85),Z4935,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2253 108),Z6162,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u52 Z3070 52),(R (R Z7185 u10 10) u74 74),(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨(R u91 Z555 91),Z4304,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1389 91),Z5191,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2415,(R (R Z6570 u99 99) u104 104),Z2415,Z2415⟩,⟨Z3271,(R Z7372 u104 104),Z3271,Z3271⟩⟩,⟨⟨Z757,Z4587,Z757,Z757⟩,⟨(R u27 Z1560 27),Z5415,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u116 116),(R Z6846 u98 98),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3456,(R (R Z7771 u99 99) u104 104),Z3456,Z3456⟩⟩,⟨⟨Z936,(R Z4793 u8 8),Z936,Z936⟩,⟨(R u37 Z1879 37),(R Z5779 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2857,(R Z7006 u99 99),Z2857,Z2857⟩,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3816,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1021,(R Z4847 u8 8),Z1021,Z1021⟩,⟨(R u37 Z1959 37),(R Z5863 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2934 121),(R (R Z7047 u10 10) u74 74),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z289,Z4112,Z289,Z289⟩,⟨Z1234,Z5065,Z1234,Z1234⟩,⟨(R u108 Z2273 108),(R (R Z6221 u10 10) u74 74),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3160,(R (R (R (R Z7249 u10 10) u74 74) u98 98) u104 104),Z3160,Z3160⟩⟩,⟨⟨Z628,Z4412,Z628,Z628⟩,⟨(R u91 Z1425 91),Z5255,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2449,Z6664,Z2449,Z2449⟩,⟨Z3305,Z7478,Z3305,Z3305⟩⟩,⟨⟨Z789,Z4664,Z789,Z789⟩,⟨(R Z1628 u30 30),Z5507,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨(R u37 Z2714 37),Z6883,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3569,(R Z7816 u104 104),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3866,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1107 18),(R Z4882 u8 8),(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6034 u10 10) u74 74),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2950 57),Z7113,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R Z349 u69 69),Z4180,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨Z1251,Z5120,Z1251,Z1251⟩,⟨(R u101 Z2322 101),Z6282,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3199 94),(R (R (R Z7271 u10 10) u74 74) u104 104),(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨Z680,Z4480,Z680,Z680⟩,⟨(R u94 Z1527 94),Z5357,(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2480 108),Z6746,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3331,(R Z7662 u104 104),Z3331,Z3331⟩⟩,⟨⟨Z815,Z4728,Z815,Z815⟩,⟨Z1649,Z5612,Z1649,Z1649⟩,⟨Z2790,(R (R Z6912 u10 10) u74 74),Z2790,Z2790⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z3980 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1156,(R Z4902 u8 8),Z1156,Z1156⟩,⟨(R u108 Z2155 108),(R (R Z6102 u10 10) u74 74),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2982 121),(R Z7151 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z404 u104 104),Z4252,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨(R u27 Z1372 27),Z5175,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2378,(R (R Z6536 u98 98) u99 99),Z2378,Z2378⟩,⟨Z3247,Z7341,Z3247,Z3247⟩⟩,⟨⟨Z726,Z4544,Z726,Z726⟩,⟨(R u94 Z1544 94),Z5381,(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u18 Z2560 18),(R Z6785 u104 104),(R u18 Z2560 18),(R u18 Z2560 18)⟩,⟨Z3385,(R (R Z7743 u98 98) u104 104),Z3385,Z3385⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z4771 u8 8),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1818,Z5732,Z1818,Z1818⟩,⟨(R Z2830 u56 56),(R Z6974 u104 104),(R Z2830 u56 56),(R Z2830 u56 56)⟩,Z3690⟩⟩,⟨⟨⟨Z187,(R Z4040 u8 8),Z187,Z187⟩,⟨(R u85 Z1190 85),(R Z4987 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2257 108),(R (R Z6173 u10 10) u74 74),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u108 Z3097 108),(R (R (R Z7193 u10 10) u74 74) u99 99),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R Z586 u10 10),Z4328,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u91 Z1393 91),Z5198,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2424,(R Z6590 u99 99),Z2424,Z2424⟩,⟨Z3280,Z7428,Z3280,Z3280⟩⟩,⟨⟨Z765,Z4600,Z765,Z765⟩,⟨(R u27 Z1570 27),Z5462,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2649 52),(R Z6851 u99 99),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3465,(R Z7782 u99 99),Z3465,Z3465⟩⟩,⟨⟨(R u91 Z964 91),(R Z4801 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z5785 u56 56),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,⟨Z2894,(R Z7011 u104 104),Z2894,Z2894⟩,Z3749⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3830,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R (R Z1038 u82 82) u116 116),(R Z4863 u8 8),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R u37 Z1969 37),(R Z5871 u56 56),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2938 121),(R (R Z7052 u10 10) u74 74),(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z296 u69 69),Z4128,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1239,Z5078,Z1239,Z1239⟩,⟨(R u37 Z2278 37),(R (R Z6226 u10 10) u74 74),(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3181 u30 30),(R (R (R Z7255 u10 10) u74 74) u98 98),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z643,Z4432,Z643,Z643⟩,⟨(R u91 Z1429 91),Z5290,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R Z2457 u44 44),Z6688,(R Z2457 u44 44),(R Z2457 u44 44)⟩,⟨Z3309,Z7488,Z3309,Z3309⟩⟩,⟨⟨(R Z801 u8 8),(R Z4680 u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R Z1632 u30 30),Z5527,(R Z1632 u30 30),(R Z1632 u30 30)⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z6893 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,⟨Z3575,Z7836,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3875,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u94 (R u85 Z1123 85) 94),(R Z4888 u8 8),(R u94 (R u85 Z1123 85) 94),(R u94 (R u85 Z1123 85) 94)⟩,⟨(R u121 Z2096 121),(R Z6062 u98 98),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2954 57),(R (R Z7129 u98 98) u104 104),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z381,Z4196,Z381,Z381⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5128,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2342,(R Z6318 u104 104),Z2342,Z2342⟩,⟨(R u94 Z3203 94),(R (R Z7282 u10 10) u74 74),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨Z699,Z4496,Z699,Z699⟩,⟨(R u94 Z1532 94),Z5363,(R u94 Z1532 94),(R u94 Z1532 94)⟩,⟨(R u121 Z2516 121),(R (R (R Z6754 u10 10) u74 74) u98 98),(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3351,Z7675,Z3351,Z3351⟩⟩,⟨⟨Z819,(R Z4753 u8 8),Z819,Z819⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5636,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2796,(R Z6922 u98 98),Z2796,Z2796⟩,Z3635⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z4000 u8 8),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1173,Z4908,Z1173,Z1173⟩,⟨(R Z2193 u44 44),(R Z6130 u98 98),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7172,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R u27 Z522 27),Z4272,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1380 91),(R Z5179 u56 56),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2382,(R (R Z6540 u98 98) u104 104),Z2382,Z2382⟩,⟨Z3260,(R Z7357 u98 98),Z3260,Z3260⟩⟩,⟨⟨Z733,Z4560,Z733,Z733⟩,⟨(R u94 Z1548 94),Z5403,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R (R Z2591 u82 82) u98 98) u116 116),(R Z6821 u104 104),(R (R (R Z2591 u82 82) u98 98) u116 116),(R (R (R Z2591 u82 82) u98 98) u116 116)⟩,⟨Z3432,(R Z7754 u98 98),Z3432,Z3432⟩⟩,⟨⟨(R u18 Z901 18),(R Z4778 u8 8),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u52 Z1824 52),(R Z5749 u56 56),(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2840,(R (R Z6993 u98 98) u104 104),Z2840,Z2840⟩,Z3707⟩⟩,⟨⟨⟨Z191,Z4056,Z191,Z191⟩,⟨Z1201,Z4994,Z1201,Z1201⟩,⟨(R u108 Z2261 108),(R (R Z6188 u10 10) u74 74),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3110 57),(R (R Z7199 u10 10) u74 74),(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4348,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u27 Z1397 27),(R Z5218 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2430,(R Z6605 u104 104),Z2430,Z2430⟩,⟨Z3293,(R Z7447 u98 98),Z3293,Z3293⟩⟩,⟨⟨Z772,Z4616,Z772,Z772⟩,⟨(R u91 Z1584 91),Z5479,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u52 Z2656 52),(R Z6858 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3489,(R Z7788 u99 99),Z3489,Z3489⟩⟩,⟨⟨(R u91 Z973 91),(R Z4806 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1892 101),Z5805,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R (R Z2908 u104 104) u116 116),Z7022,(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3841,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u85 Z1070 85),(R Z4867 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1973 37),Z5966,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2942 121),(R Z7060 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z321 u8 8),Z4148,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1243,Z5085,Z1243,Z1243⟩,⟨(R u37 Z2296 37),(R Z6254 u98 98),(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨Z3186,(R (R (R Z7260 u10 10) u74 74) u99 99),Z3186,Z3186⟩⟩,⟨⟨(R Z665 u69 69),Z4448,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R (R Z1469 u21 21) u30 30),Z5321,(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨Z2464,(R Z6722 u99 99),Z2464,Z2464⟩,⟨Z3313,(R Z7647 u98 98),Z3313,Z3313⟩⟩,⟨⟨Z807,(R Z4696 u56 56),Z807,Z807⟩,⟨Z1640,Z5588,Z1640,Z1640⟩,⟨(R u101 (R u85 Z2746 85) 101),Z6900,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3881,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 (R u85 Z1130 85) 94),(R Z4892 u8 8),(R u94 (R u85 Z1130 85) 94),(R u94 (R u85 Z1130 85) 94)⟩,⟨Z2117,(R Z6072 u104 104),Z2117,Z2117⟩,⟨(R u121 Z2974 121),(R Z7136 u98 98),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z387,Z4220,Z387,Z387⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5144 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2353 u38 38),Z6342,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3219,(R (R Z7290 u10 10) u74 74),Z3219,Z3219⟩⟩,⟨⟨Z706,Z4512,Z706,Z706⟩,⟨(R u94 Z1536 94),Z5372,(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2537,(R (R Z6759 u10 10) u74 74),Z2537,Z2537⟩,⟨Z3372,Z7685,Z3372,Z3372⟩⟩,⟨⟨Z824,(R Z4759 u8 8),Z824,Z824⟩,⟨Z1726,Z5671,Z1726,Z1726⟩,⟨Z2802,(R Z6937 u99 99),Z2802,Z2802⟩,Z3642⟩⟩,⟨⟨⟨Z178,(R Z4016 u8 8),Z178,Z178⟩,⟨(R u85 Z1178 85),Z4919,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2222 u99 99),(R Z6138 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R (R Z7179 u10 10) u74 74) u99 99),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u91 Z546 91),Z4288,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1384 91),Z5185,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z6562 u98 98),Z2401,Z2401⟩,⟨Z3265,(R (R Z7362 u99 99) u104 104),Z3265,Z3265⟩⟩,⟨⟨Z752,(R Z4576 u56 56),Z752,Z752⟩,⟨(R u94 Z1552 94),Z5409,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2597 52),(R (R Z6840 u98 98) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3439,(R Z7766 u98 98),Z3439,Z3439⟩⟩,⟨⟨(R u18 Z906 18),(R Z4783 u8 8),(R u18 Z906 18),(R u18 Z906 18)⟩,⟨Z1831,Z5774,Z1831,Z1831⟩,⟨Z2853,(R Z7000 u98 98),Z2853,Z2853⟩,Z3715⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z4080,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R (R Z1224 u8 8) u56 56),Z5000,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),(R (R (R Z6201 u10 10) u74 74) u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3136 121),(R (R (R Z7229 u10 10) u74 74) u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4368,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u27 Z1401 27),Z5235,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2434,(R Z6620 u104 104),Z2434,Z2434⟩,⟨Z3297,(R Z7456 u99 99),Z3297,Z3297⟩⟩,⟨⟨Z776,Z4632,Z776,Z776⟩,⟨(R u91 Z1591 91),Z5493,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u52 Z2663 52),Z6871,(R u52 Z2663 52),(R u52 Z2663 52)⟩,⟨Z3539,(R Z7796 u99 99),Z3539,Z3539⟩⟩,⟨⟨(R u91 Z982 91),(R Z4812 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1898 101),(R Z5843 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u57 Z2915 57),Z7030,(R u57 Z2915 57),(R u57 Z2915 57)⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3810,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u52 (R u18 Z1005 18) 52),(R Z4842 u8 8),(R u52 (R u18 Z1005 18) 52),(R u52 (R u18 Z1005 18) 52)⟩,⟨(R u101 Z1940 101),(R Z5853 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2931 121),(R (R (R Z7043 u10 10) u74 74) u98 98),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z4100,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨Z1231,Z5040,Z1231,Z1231⟩,⟨(R u108 Z2270 108),(R (R Z6210 u10 10) u74 74),(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3144 121),(R (R Z7236 u10 10) u74 74),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R Z612 u74 74),Z4400,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1422 91),Z5251,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2443,(R Z6628 u104 104),Z2443,Z2443⟩,⟨Z3302,(R Z7466 u104 104),Z3302,Z3302⟩⟩,⟨⟨Z783,Z4652,Z783,Z783⟩,⟨Z1606,Z5502,Z1606,Z1606⟩,⟨(R u37 Z2703 37),Z6877,(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3563,(R Z7809 u104 104),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3861,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4875 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2032 u38 38) u56 56),(R Z5998 u104 104),(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u57 Z2947 57),(R Z7109 u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z346,Z4168,Z346,Z346⟩,⟨Z1248,Z5103,Z1248,Z1248⟩,⟨(R u101 Z2313 101),Z6269,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3195,(R (R (R Z7267 u10 10) u74 74) u104 104),Z3195,Z3195⟩⟩,⟨⟨Z671,Z4468,Z671,Z671⟩,⟨(R u94 (R u85 Z1481 85) 94),Z5342,(R u94 (R u85 Z1481 85) 94),(R u94 (R u85 Z1481 85) 94)⟩,⟨(R u108 Z2473 108),Z6736,(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3321,(R Z7655 u99 99),Z3321,Z3321⟩⟩,⟨⟨Z812,(R Z4716 u56 56),Z812,Z812⟩,⟨(R u94 Z1646 94),Z5593,(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R (R Z6908 u10 10) u74 74) u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3906,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u94 Z1141 94),(R (R Z4899 u8 8) u56 56),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R (R Z2141 u10 10) u44 44),Z6096,(R (R Z2141 u10 10) u44 44),(R (R Z2141 u10 10) u44 44)⟩,⟨(R u121 Z2979 121),(R Z7144 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z401 u104 104),(R Z4240 u56 56),(R Z401 u104 104),(R Z401 u104 104)⟩,⟨(R (R Z1357 u74 74) u82 82),Z5167,(R (R Z1357 u74 74) u82 82),(R (R Z1357 u74 74) u82 82)⟩,⟨Z2375,Z6473,Z2375,Z2375⟩,⟨Z3240,(R Z7335 u104 104),Z3240,Z3240⟩⟩,⟨⟨(R u94 Z717 94),Z4532,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1541 94),(R Z5378 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨(R u52 (R u18 Z2554 18) 52),(R Z6769 u98 98),(R u52 (R u18 Z2554 18) 52),(R u52 (R u18 Z2554 18) 52)⟩,⟨Z3380,(R (R Z7739 u98 98) u99 99),Z3380,Z3380⟩⟩,⟨⟨Z829,(R Z4767 u8 8),Z829,Z829⟩,⟨Z1787,Z5699,Z1787,Z1787⟩,⟨Z2824,Z6945,Z2824,Z2824⟩,Z3663⟩⟩,⟨⟨⟨Z184,(R (R Z4033 u8 8) u56 56),Z184,Z184⟩,⟨(R u85 Z1187 85),Z4940,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2254 108),(R (R Z6169 u10 10) u74 74),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R Z3075 u44 44),(R (R Z7187 u10 10) u74 74),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u91 Z557 91),Z4308,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1390 91),Z5192,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,(R (R Z6572 u99 99) u104 104),Z2416,Z2416⟩,⟨Z3274,(R Z7375 u104 104),Z3274,Z3274⟩⟩,⟨⟨Z758,Z4588,Z758,Z758⟩,⟨(R u27 Z1564 27),Z5417,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z6847 u98 98),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3460,(R (R Z7773 u99 99) u104 104),Z3460,Z3460⟩⟩,⟨⟨(R u27 Z941 27),(R Z4796 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1880 37),Z5780,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2858,(R Z7007 u99 99),Z2858,Z2858⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3817,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1032,(R (R Z4855 u8 8) u56 56),Z1032,Z1032⟩,⟨(R u37 Z1960 37),(R Z5864 u56 56),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2935 121),(R (R Z7048 u10 10) u74 74),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z293,Z4116,Z293,Z293⟩,⟨Z1235,Z5068,Z1235,Z1235⟩,⟨(R u108 Z2274 108),(R (R Z6222 u10 10) u74 74),(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3172,(R (R (R Z7251 u10 10) u74 74) u98 98),Z3172,Z3172⟩⟩,⟨⟨Z639,Z4416,Z639,Z639⟩,⟨(R u91 Z1426 91),Z5256,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2450,Z6665,Z2450,Z2450⟩,⟨Z3306,Z7481,Z3306,Z3306⟩⟩,⟨⟨Z790,Z4668,Z790,Z790⟩,⟨(R Z1629 u30 30),Z5508,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨(R Z2722 u21 21),(R (R Z6884 u10 10) u74 74),(R Z2722 u21 21),(R Z2722 u21 21)⟩,⟨Z3570,(R Z7817 u104 104),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3868,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),(R Z4883 u8 8),(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R Z6036 u10 10) u74 74),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u57 Z2951 57),Z7115,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R Z350 u69 69),Z4184,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨Z1252,Z5122,Z1252,Z1252⟩,⟨Z2325,Z6285,Z2325,Z2325⟩,⟨(R u94 Z3200 94),(R (R Z7278 u10 10) u74 74),(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z686,Z4484,Z686,Z686⟩,⟨(R u94 Z1528 94),Z5358,(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R Z2485 u104 104),Z6747,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3337,(R Z7664 u104 104),Z3337,Z3337⟩⟩,⟨⟨Z816,Z4732,Z816,Z816⟩,⟨Z1652,Z5616,Z1652,Z1652⟩,⟨Z2792,(R (R Z6914 u10 10) u74 74),Z2792,Z2792⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3984 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1158,Z4904,Z1158,Z1158⟩,⟨(R (R Z2168 u74 74) u98 98),Z6106,(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨Z2998,Z7158,Z2998,Z2998⟩⟩,⟨⟨(R Z405 u104 104),Z4256,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨(R u27 Z1377 27),Z5176,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2379,(R (R Z6537 u98 98) u104 104),Z2379,Z2379⟩,⟨Z3251,(R (R Z7353 u98 98) u99 99),Z3251,Z3251⟩⟩,⟨⟨Z728,Z4548,Z728,Z728⟩,⟨(R u94 Z1545 94),(R Z5399 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R (R Z2588 u98 98) u116 116),Z6792,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3386,(R (R Z7745 u98 98) u104 104),Z3386,Z3386⟩⟩,⟨⟨(R u18 Z894 18),(R Z4773 u8 8),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1819,(R Z5734 u56 56),Z1819,Z1819⟩,⟨Z2834,Z6976,Z2834,Z2834⟩,Z3691⟩⟩,⟨⟨⟨Z188,(R Z4044 u8 8),Z188,Z188⟩,⟨Z1193,Z4988,Z1193,Z1193⟩,⟨(R u108 Z2258 108),(R (R Z6174 u10 10) u74 74),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R Z3100 u116 116),(R (R (R Z7194 u10 10) u74 74) u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R (R Z587 u10 10) u44 44),Z4332,(R (R Z587 u10 10) u44 44),(R (R Z587 u10 10) u44 44)⟩,⟨Z1394,(R Z5204 u56 56),Z1394,Z1394⟩,⟨Z2427,(R Z6592 u99 99),Z2427,Z2427⟩,⟨Z3283,Z7429,Z3283,Z3283⟩⟩,⟨⟨Z768,Z4604,Z768,Z768⟩,⟨(R u27 Z1571 27),Z5463,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2650 52),(R Z6853 u99 99),(R u52 Z2650 52),(R u52 Z2650 52)⟩,⟨Z3469,(R Z7784 u99 99),Z3469,Z3469⟩⟩,⟨⟨(R u91 Z967 91),(R Z4803 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1889 101),Z5788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2900,(R Z7013 u104 104),Z2900,Z2900⟩,Z3750⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4864 u8 8) u56 56),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R u37 Z1970 37),Z5954,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2939 121),Z7056,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z297 u69 69),Z4132,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨Z1240,Z5082,Z1240,Z1240⟩,⟨(R u37 Z2285 37),(R (R Z6228 u10 10) u74 74),(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3182 u30 30),(R (R (R Z7256 u10 10) u74 74) u98 98),(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z644,Z4436,Z644,Z644⟩,⟨(R u91 Z1430 91),Z5292,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2458 u44 44),Z6702,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3310,(R (R Z7643 u98 98) u99 99),Z3310,Z3310⟩⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u94 Z1634 94),Z5529,(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨(R u101 Z2740 101),Z6895,(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3578,Z7840,Z3578,Z3578⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3876,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨(R u85 Z1124 85),(R Z4889 u8 8),(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u121 Z2102 121),(R Z6066 u99 99),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2955 57),(R Z7131 u98 98),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z382,Z4204,Z382,Z382⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5133,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2345,(R Z6320 u104 104),Z2345,Z2345⟩,⟨(R u94 Z3204 94),(R (R Z7284 u10 10) u74 74),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R u94 Z700 94),(R Z4500 u56 56),(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1533 94),Z5366,(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨(R u121 Z2519 121),(R (R (R Z6755 u10 10) u74 74) u99 99),(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3352,Z7676,Z3352,Z3352⟩⟩,⟨⟨Z820,(R Z4755 u8 8),Z820,Z820⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z5648 u56 56),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨Z2797,(R Z6924 u104 104),Z2797,Z2797⟩,Z3637⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4004 u8 8),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u85 Z1175 85),Z4909,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2194 u44 44),(R Z6134 u99 99),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7173 u10 10) u74 74),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u27 Z528 27),Z4276,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1381 91),Z5180,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2388,(R Z6545 u98 98),Z2388,Z2388⟩,⟨Z3262,(R Z7359 u98 98),Z3262,Z3262⟩⟩,⟨⟨Z739,Z4564,Z739,Z739⟩,⟨(R u94 Z1549 94),(R Z5404 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R (R Z2592 u82 82) u98 98),Z6823,(R (R Z2592 u82 82) u98 98),(R (R Z2592 u82 82) u98 98)⟩,⟨Z3433,(R Z7756 u98 98),Z3433,Z3433⟩⟩,⟨⟨(R u18 Z903 18),(R (R Z4780 u8 8) u56 56),(R u18 Z903 18),(R u18 Z903 18)⟩,⟨Z1825,Z5760,Z1825,Z1825⟩,⟨Z2841,(R Z6995 u98 98),Z2841,Z2841⟩,Z3708⟩⟩,⟨⟨⟨Z192,Z4060,Z192,Z192⟩,⟨Z1203,Z4995,Z1203,Z1203⟩,⟨(R u108 Z2262 108),(R (R (R Z6194 u10 10) u74 74) u98 98),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u57 Z3112 57),(R (R Z7200 u10 10) u74 74),(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨(R (R Z591 u10 10) u44 44),Z4352,(R (R Z591 u10 10) u44 44),(R (R Z591 u10 10) u44 44)⟩,⟨(R u27 Z1398 27),Z5222,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2431,(R Z6608 u104 104),Z2431,Z2431⟩,⟨Z3294,(R Z7450 u98 98),Z3294,Z3294⟩⟩,⟨⟨Z773,Z4620,Z773,Z773⟩,⟨(R u91 Z1585 91),Z5488,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u52 Z2657 52),(R Z6860 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,⟨Z3491,(R Z7789 u99 99),Z3491,Z3491⟩⟩,⟨⟨(R u91 Z977 91),(R Z4807 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1894 101),(R Z5807 u56 56),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2909 u104 104),Z7024,(R Z2909 u104 104),(R Z2909 u104 104)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u85 Z1079 85),(R Z4869 u8 8),(R u85 Z1079 85),(R u85 Z1079 85)⟩,⟨(R u37 Z1974 37),Z5969,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2943 121),Z7062,(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R Z322 u8 8),Z4152,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1244,Z5093,Z1244,Z1244⟩,⟨(R u101 Z2304 101),(R Z6258 u99 99),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u94 Z3188 94),(R (R (R Z7262 u10 10) u74 74) u99 99),(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨(R Z666 u69 69),Z4452,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R Z1470 u30 30),Z5328,(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨Z2465,(R Z6723 u104 104),Z2465,Z2465⟩,⟨Z3314,(R Z7649 u98 98),Z3314,Z3314⟩⟩,⟨⟨Z808,Z4700,Z808,Z808⟩,⟨Z1641,Z5589,Z1641,Z1641⟩,⟨Z2753,(R (R Z6901 u10 10) u74 74),Z2753,Z2753⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3882,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1131 85),(R (R Z4894 u8 8) u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨Z2122,Z6078,Z2122,Z2122⟩,⟨(R u121 Z2975 121),(R (R Z7137 u99 99) u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z390,Z4224,Z390,Z390⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5151,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2354 u38 38),(R Z6454 u98 98),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3232,(R (R Z7291 u10 10) u74 74),Z3232,Z3232⟩⟩,⟨⟨(R u94 Z707 94),Z4516,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1537 94),Z5373,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨Z2541,(R (R Z6761 u10 10) u74 74),Z2541,Z2541⟩,⟨Z3373,(R (R (R Z7733 u98 98) u99 99) u104 104),Z3373,Z3373⟩⟩,⟨⟨Z825,(R Z4761 u8 8),Z825,Z825⟩,⟨(R Z1734 u38 38),Z5682,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨Z2803,(R Z6938 u104 104),Z2803,Z2803⟩,Z3645⟩⟩,⟨⟨⟨Z179,(R Z4020 u8 8),Z179,Z179⟩,⟨Z1180,Z4925,Z1180,Z1180⟩,⟨(R u108 Z2250 108),Z6145,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R (R Z7180 u10 10) u74 74) u104 104),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u91 Z548 91),Z4292,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1385 91),(R Z5187 u56 56),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2406,(R Z6564 u98 98),Z2406,Z2406⟩,⟨Z3267,(R Z7365 u99 99),Z3267,Z3267⟩⟩,⟨⟨Z753,Z4580,Z753,Z753⟩,⟨(R u27 Z1554 27),(R Z5412 u56 56),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u52 Z2600 52),(R Z6842 u98 98),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3441,(R Z7767 u98 98),Z3441,Z3441⟩⟩,⟨⟨(R u18 Z907 18),(R Z4787 u8 8),(R u18 Z907 18),(R u18 Z907 18)⟩,⟨(R u52 Z1834 52),(R Z5775 u56 56),(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨Z2854,(R (R Z7001 u99 99) u104 104),Z2854,Z2854⟩,Z3716⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4084,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R (R Z1225 u8 8) u56 56),Z5020,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),(R (R (R Z6202 u10 10) u74 74) u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3137 121),(R (R (R Z7230 u10 10) u74 74) u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z608,Z4380,Z608,Z608⟩,⟨(R u27 Z1402 27),Z5240,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2435,(R Z6621 u104 104),Z2435,Z2435⟩,⟨Z3298,(R Z7460 u99 99),Z3298,Z3298⟩⟩,⟨⟨Z777,(R Z4636 u56 56),Z777,Z777⟩,⟨(R u91 Z1592 91),Z5494,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u52 Z2667 52),Z6872,(R u52 Z2667 52),(R u52 Z2667 52)⟩,⟨Z3540,(R Z7803 u104 104),Z3540,Z3540⟩⟩,⟨⟨Z985,(R Z4828 u8 8),Z985,Z985⟩,⟨(R u101 Z1899 101),(R Z5847 u56 56),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u57 Z2917 57),Z7035,(R u57 Z2917 57),(R u57 Z2917 57)⟩,Z3784⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3811,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1006,(R Z4843 u8 8),Z1006,Z1006⟩,⟨(R u101 Z1941 101),Z5854,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u121 Z2932 121),(R (R (R Z7044 u10 10) u74 74) u99 99),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R Z272 u38 38),Z4104,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨Z1232,Z5060,Z1232,Z1232⟩,⟨(R u108 Z2271 108),(R (R Z6211 u10 10) u74 74),(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3155,(R (R Z7237 u10 10) u74 74),Z3155,Z3155⟩⟩,⟨⟨Z618,Z4404,Z618,Z618⟩,⟨(R u91 Z1423 91),Z5252,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2444,Z6654,Z2444,Z2444⟩,⟨Z3303,(R Z7467 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z784,Z4656,Z784,Z784⟩,⟨Z1626,(R Z5505 u56 56),Z1626,Z1626⟩,⟨(R u37 Z2708 37),Z6881,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3564,(R Z7810 u104 104),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3863,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4876 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6022,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u57 Z2948 57),(R Z7110 u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z347 u69 69),Z4172,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨Z1249,Z5107,Z1249,Z1249⟩,⟨(R u101 Z2316 101),Z6270,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u94 Z3197 94),(R (R (R Z7269 u10 10) u74 74) u104 104),(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z673,Z4472,Z673,Z673⟩,⟨(R u94 (R u85 Z1482 85) 94),Z5355,(R u94 (R u85 Z1482 85) 94),(R u94 (R u85 Z1482 85) 94)⟩,⟨(R u108 Z2474 108),(R Z6738 u98 98),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3322,(R Z7657 u99 99),Z3322,Z3322⟩⟩,⟨⟨Z813,(R Z4720 u56 56),Z813,Z813⟩,⟨(R u94 Z1647 94),Z5595,(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2781,(R (R (R Z6909 u10 10) u74 74) u104 104),Z2781,Z2781⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3962,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1148,(R (R Z4900 u8 8) u56 56),Z1148,Z1148⟩,⟨(R (R Z2143 u10 10) u44 44),Z6098,(R (R Z2143 u10 10) u44 44),(R (R Z2143 u10 10) u44 44)⟩,⟨(R u121 Z2980 121),(R Z7149 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z402 u104 104),Z4244,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨(R u27 Z1363 27),Z5172,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2376,Z6482,Z2376,Z2376⟩,⟨Z3241,Z7337,Z3241,Z3241⟩⟩,⟨⟨(R Z719 u74 74),Z4536,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u94 Z1542 94),Z5379,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨(R u52 (R u18 Z2556 18) 52),(R Z6771 u104 104),(R u52 (R u18 Z2556 18) 52),(R u52 (R u18 Z2556 18) 52)⟩,⟨Z3382,(R (R Z7740 u98 98) u99 99),Z3382,Z3382⟩⟩,⟨⟨Z830,(R Z4768 u8 8),Z830,Z830⟩,⟨Z1788,Z5705,Z1788,Z1788⟩,⟨(R Z2827 u56 56),(R Z6972 u98 98),(R Z2827 u56 56),(R Z2827 u56 56)⟩,Z3668⟩⟩,⟨⟨⟨Z185,(R (R Z4035 u8 8) u56 56),Z185,Z185⟩,⟨(R u85 Z1188 85),Z4942,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2255 108),(R (R Z6170 u10 10) u74 74),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u108 Z3090 108),(R (R Z7190 u10 10) u74 74),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨Z560,Z4312,Z560,Z560⟩,⟨(R u91 Z1391 91),Z5193,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2418,(R Z6582 u99 99),Z2418,Z2418⟩,⟨Z3276,Z7383,Z3276,Z3276⟩⟩,⟨⟨Z759,Z4592,Z759,Z759⟩,⟨(R u27 Z1565 27),Z5457,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6848 u99 99) u104 104),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3462,(R (R Z7774 u99 99) u104 104),Z3462,Z3462⟩⟩,⟨⟨(R u27 Z945 27),(R Z4797 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1883 37),Z5782,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2887,(R Z7008 u99 99),Z2887,Z2887⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3823,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1036 u82 82),(R Z4861 u8 8),(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R u37 Z1961 37),(R Z5869 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2936 121),(R (R Z7050 u10 10) u74 74),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨(R Z294 u69 69),Z4120,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z1236,Z5075,Z1236,Z1236⟩,⟨(R u108 Z2275 108),(R (R Z6224 u10 10) u74 74),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3179,(R (R (R Z7252 u10 10) u74 74) u98 98),Z3179,Z3179⟩⟩,⟨⟨Z640,Z4420,Z640,Z640⟩,⟨(R u91 Z1427 91),(R Z5264 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2451,Z6680,Z2451,Z2451⟩,⟨Z3307,Z7482,Z3307,Z3307⟩⟩,⟨⟨Z793,Z4672,Z793,Z793⟩,⟨(R Z1630 u30 30),Z5525,(R Z1630 u30 30),(R Z1630 u30 30)⟩,⟨(R u101 Z2729 101),(R Z6891 u98 98),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3572,Z7834,Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3873,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1111,(R (R Z4885 u8 8) u56 56),Z1111,Z1111⟩,⟨(R u57 Z2067 57),Z6038,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2952 57),Z7116,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R Z352 u69 69),Z4188,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1253,(R Z5123 u56 56),Z1253,Z1253⟩,⟨Z2329,Z6286,Z2329,Z2329⟩,⟨Z3201,(R (R Z7280 u10 10) u74 74),Z3201,Z3201⟩⟩,⟨⟨(R (R Z694 u10 10) u30 30),Z4488,(R (R Z694 u10 10) u30 30),(R (R Z694 u10 10) u30 30)⟩,⟨(R u94 Z1529 94),(R Z5359 u56 56),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨(R u57 Z2490 57),(R (R Z6748 u10 10) u74 74),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3339,(R Z7665 u104 104),Z3339,Z3339⟩⟩,⟨⟨Z817,(R Z4751 u8 8),Z817,Z817⟩,⟨Z1657,(R Z5621 u56 56),Z1657,Z1657⟩,⟨Z2794,(R (R Z6915 u10 10) u74 74),Z2794,Z2794⟩,Z3632⟩⟩,⟨⟨⟨Z141,(R Z3988 u8 8),Z141,Z141⟩,⟨(R Z1169 u21 21),Z4905,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨Z2170,Z6110,Z2170,Z2170⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7161,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z455 u74 74),Z4264,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u91 Z1378 91),Z5177,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2380,(R (R Z6538 u98 98) u104 104),Z2380,Z2380⟩,⟨Z3258,(R (R Z7354 u98 98) u104 104),Z3258,Z3258⟩⟩,⟨⟨Z729,Z4552,Z729,Z729⟩,⟨(R u94 Z1546 94),Z5401,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R (R Z2589 u82 82) u116 116),(R Z6819 u98 98),(R (R Z2589 u82 82) u116 116),(R (R Z2589 u82 82) u116 116)⟩,⟨Z3388,(R (R Z7746 u98 98) u104 104),Z3388,Z3388⟩⟩,⟨⟨(R u18 Z896 18),(R Z4776 u8 8),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u52 Z1821 52),(R Z5747 u56 56),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2837,Z6977,Z2837,Z2837⟩,Z3694⟩⟩,⟨⟨⟨Z189,(R Z4048 u8 8),Z189,Z189⟩,⟨Z1194,Z4992,Z1194,Z1194⟩,⟨(R u108 Z2259 108),(R (R Z6185 u10 10) u74 74),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨Z3105,(R (R Z7196 u10 10) u74 74),Z3105,Z3105⟩⟩,⟨⟨(R (R Z588 u10 10) u44 44),Z4336,(R (R Z588 u10 10) u44 44),(R (R Z588 u10 10) u44 44)⟩,⟨(R u27 Z1395 27),Z5209,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2428,(R Z6598 u99 99),Z2428,Z2428⟩,⟨Z3291,(R (R Z7444 u98 98) u99 99),Z3291,Z3291⟩⟩,⟨⟨Z770,(R Z4608 u56 56),Z770,Z770⟩,⟨(R u27 Z1572 27),Z5468,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2651 52),(R Z6855 u99 99),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3470,(R Z7785 u99 99),Z3470,Z3470⟩⟩,⟨⟨(R u91 Z970 91),(R Z4804 u8 8),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 Z1890 101),Z5796,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R (R Z2906 u104 104) u116 116),(R Z7014 u104 104),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1040 u116 116),(R Z4865 u8 8),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1971 37),(R (R Z5962 u10 10) u74 74),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2940 121),(R Z7058 u98 98),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z298 u69 69),Z4140,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1241,Z5083,Z1241,Z1241⟩,⟨(R u37 Z2291 37),(R (R Z6230 u10 10) u74 74),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3183 u30 30),(R (R (R (R Z7257 u10 10) u74 74) u99 99) u104 104),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z647,Z4440,Z647,Z647⟩,⟨Z1446,(R Z5299 u56 56),Z1446,Z1446⟩,⟨(R Z2460 u44 44),Z6704,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3311,(R (R Z7644 u98 98) u104 104),Z3311,Z3311⟩⟩,⟨⟨Z805,Z4688,Z805,Z805⟩,⟨(R u94 Z1635 94),Z5550,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z6896,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,⟨Z3579,Z7846,Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3879,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u85 Z1125 85),(R (R Z4890 u8 8) u56 56),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u121 Z2106 121),(R Z6068 u99 99),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2956 57),(R Z7134 u98 98),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z384,Z4212,Z384,Z384⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5135,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2348,Z6332,Z2348,Z2348⟩,⟨Z3205,(R (R Z7285 u10 10) u74 74),Z3205,Z3205⟩⟩,⟨⟨Z701,Z4504,Z701,Z701⟩,⟨(R u94 Z1534 94),(R Z5369 u56 56),(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u121 Z2523 121),(R (R (R Z6756 u10 10) u74 74) u104 104),(R u121 Z2523 121),(R u121 Z2523 121)⟩,⟨Z3353,Z7679,Z3353,Z3353⟩⟩,⟨⟨Z822,(R Z4756 u8 8),Z822,Z822⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5649 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2800,Z6934,Z2800,Z2800⟩,Z3639⟩⟩,⟨⟨⟨Z165,(R Z4008 u8 8),Z165,Z165⟩,⟨(R u85 Z1176 85),Z4913,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R Z2195 u44 44),(R Z6136 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7176 u10 10) u74 74),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4280,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1382 91),Z5181,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2389,(R Z6550 u98 98),Z2389,Z2389⟩,⟨Z3263,(R Z7360 u98 98),Z3263,Z3263⟩⟩,⟨⟨Z747,Z4568,Z747,Z747⟩,⟨(R u94 Z1550 94),Z5405,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R (R (R Z2593 u82 82) u98 98) u116 116),Z6826,(R (R (R Z2593 u82 82) u98 98) u116 116),(R (R (R Z2593 u82 82) u98 98) u116 116)⟩,⟨Z3434,(R Z7758 u98 98),Z3434,Z3434⟩⟩,⟨⟨(R u18 Z904 18),(R Z4781 u8 8),(R u18 Z904 18),(R u18 Z904 18)⟩,⟨(R u52 Z1828 52),Z5767,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2842,(R Z6996 u98 98),Z2842,Z2842⟩,Z3710⟩⟩,⟨⟨⟨Z193,Z4068,Z193,Z193⟩,⟨Z1206,Z4997,Z1206,Z1206⟩,⟨(R u108 Z2263 108),(R (R (R Z6196 u10 10) u74 74) u98 98),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u57 Z3118 57),(R (R Z7201 u10 10) u74 74),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z596,(R Z4356 u56 56),Z596,Z596⟩,⟨(R u27 Z1399 27),Z5223,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2432,(R Z6609 u104 104),Z2432,Z2432⟩,⟨Z3295,(R Z7452 u98 98),Z3295,Z3295⟩⟩,⟨⟨Z774,Z4624,Z774,Z774⟩,⟨(R u91 Z1586 91),(R Z5490 u56 56),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u52 Z2661 52),(R Z6862 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,⟨Z3495,(R Z7790 u99 99),Z3495,Z3495⟩⟩,⟨⟨(R u91 Z979 91),(R Z4810 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1895 101),Z5829,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7028,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4870 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z5982,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2944 121),(R Z7074 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R Z323 u8 8),Z4156,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1245,Z5095,Z1245,Z1245⟩,⟨(R u101 Z2307 101),(R Z6261 u104 104),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,(R (R (R Z7263 u10 10) u74 74) u99 99),Z3192,Z3192⟩⟩,⟨⟨(R Z668 u69 69),(R Z4456 u56 56),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R (R Z1472 u21 21) u30 30),Z5330,(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R u108 Z2467 108),Z6730,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3315,(R Z7650 u98 98),Z3315,Z3315⟩⟩,⟨⟨Z809,Z4704,Z809,Z809⟩,⟨(R u94 Z1643 94),Z5590,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨Z2771,(R (R Z6902 u10 10) u74 74),Z2771,Z2771⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3883,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u94 Z1135 94),(R Z4896 u8 8),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨Z2134,Z6082,Z2134,Z2134⟩,⟨(R u121 Z2976 121),(R Z7139 u99 99),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z391,Z4228,Z391,Z391⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5154,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2368,(R Z6458 u99 99),Z2368,Z2368⟩,⟨Z3233,(R (R Z7292 u10 10) u74 74),Z3233,Z3233⟩⟩,⟨⟨(R u94 Z711 94),Z4520,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1538 94),Z5375,(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u52 Z2544 52),(R (R Z6762 u10 10) u74 74),(R u52 Z2544 52),(R u52 Z2544 52)⟩,⟨Z3375,(R (R Z7735 u98 98) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z826,(R Z4762 u8 8),Z826,Z826⟩,⟨(R Z1735 u38 38),Z5684,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2804,Z6940,Z2804,Z2804⟩,Z3647⟩⟩,⟨⟨⟨Z181,(R Z4024 u8 8),Z181,Z181⟩,⟨Z1182,Z4930,Z1182,Z1182⟩,⟨(R u108 Z2251 108),Z6152,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨Z3052,(R (R Z7182 u10 10) u74 74),Z3052,Z3052⟩⟩,⟨⟨(R u91 Z550 91),Z4296,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1387 91),(R Z5189 u56 56),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2411,(R Z6568 u98 98),Z2411,Z2411⟩,⟨Z3268,(R Z7369 u99 99),Z3268,Z3268⟩⟩,⟨⟨Z754,Z4584,Z754,Z754⟩,⟨(R u27 Z1558 27),(R Z5413 u56 56),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2620,(R Z6843 u98 98),Z2620,Z2620⟩,⟨Z3443,(R Z7768 u98 98),Z3443,Z3443⟩⟩,⟨⟨(R u18 Z908 18),(R Z4789 u8 8),(R u18 Z908 18),(R u18 Z908 18)⟩,⟨(R u52 Z1837 52),Z5776,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨Z2855,(R Z7003 u99 99),Z2855,Z2855⟩,Z3718⟩⟩,⟨⟨⟨Z247,Z4088,Z247,Z247⟩,⟨(R (R Z1226 u8 8) u56 56),Z5029,(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2267 108),(R (R (R Z6203 u10 10) u74 74) u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3138 121),(R (R Z7232 u10 10) u74 74),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4384,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1403 27),(R Z5243 u56 56),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2437,(R Z6622 u104 104),Z2437,Z2437⟩,⟨Z3299,(R Z7462 u104 104),Z3299,Z3299⟩⟩,⟨⟨Z778,Z4640,Z778,Z778⟩,⟨(R u91 Z1596 91),(R Z5495 u56 56),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R u52 Z2670 52) u56 56),Z6873,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,⟨Z3545,(R Z7805 u104 104),Z3545,Z3545⟩⟩,⟨⟨Z989,(R Z4833 u8 8),Z989,Z989⟩,⟨(R u101 Z1901 101),(R Z5848 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u57 Z2924 57),Z7036,(R u57 Z2924 57),(R u57 Z2924 57)⟩,Z3795⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28734 ok28734)
