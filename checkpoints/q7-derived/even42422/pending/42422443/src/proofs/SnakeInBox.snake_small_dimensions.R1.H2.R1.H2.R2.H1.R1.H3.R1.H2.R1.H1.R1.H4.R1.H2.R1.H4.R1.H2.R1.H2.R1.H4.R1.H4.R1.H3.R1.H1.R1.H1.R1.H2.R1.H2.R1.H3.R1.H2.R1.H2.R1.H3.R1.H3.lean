import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s37514 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3473719) (lf 57349) (lf 57349)) (node (lf 55528894275619) (lf 837761899331797032) (lf 55528894275619) (lf 55528894275619)) (node (lf 1477224663142137864) (lf 936852084572684348) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 1117024664420122792) (lf 882793492458635296) (lf 1117024664420122792) (lf 1117024664420122792))) (node (node (lf 92918464454791) (lf 3457383) (lf 92918464454791) (lf 92918464454791)) (node (lf 1433647) (lf 900822191598796858) (lf 1433647) (lf 1433647)) (node (lf 5704933395) (lf 630578723212591112) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 114357799878704) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10182981059645284720644) (lf 1116999920173121560) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 4362543129) (lf 720652909616037900) (lf 4362543129) (lf 4362543129)) (node (lf 6376087635) (lf 7305577262904345001996) (lf 6376087635) (lf 6376087635)) (lf 17114816699)) (node (node (lf 10805747853) (lf 1144021520219095098) (lf 10805747853) (lf 10805747853)) (node (lf 12819325087) (lf 806234503990509600) (lf 12819325087) (lf 12819325087)) (node (lf 6913040483) (lf 7305649324896429572116) (lf 6913040483) (lf 6913040483)) (lf 3211529))) (node (node (node (lf 1597587) (lf 3227973) (lf 1597587) (lf 1597587)) (node (lf 1368103) (lf 864790094165835828) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 999906881429028932) (lf 14027399305) (lf 14027399305)) (node (lf 1941613) (lf 7674737335355692335136) (lf 1941613) (lf 1941613))) (node (node (lf 17985282052) (lf 3506547) (lf 17985282052) (lf 17985282052)) (node (lf 483379) (lf 8265006135112823734324) (lf 483379) (lf 483379)) (node (lf 14295916741) (lf 720650710391455752) (lf 14295916741) (lf 14295916741)) (node (lf 8389566565) (lf 8707863105269526151228) (lf 8389566565) (lf 8389566565))) (node (node (lf 10671546503) (lf 963877533915988008) (lf 10671546503) (lf 10671546503)) (node (lf 4094124059) (lf 891811141905858572) (lf 4094124059) (lf 4094124059)) (node (lf 1794261) (lf 7305631306099873546252) (lf 1794261) (lf 1794261)) (lf 139104664527037)) (node (node (lf 10805829783) (lf 1080973874818842696) (lf 10805829783) (lf 10805829783)) (node (lf 35737953509409) (lf 936847139521822752) (lf 35737953509409) (lf 35737953509409)) (node (lf 13134604257418382426148) (lf 7674728321559367811092) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3375385))) (node (node (node (lf 11074084997) (lf 3178833) (lf 11074084997) (lf 11074084997)) (node (lf 31339370061861) (lf 1026930675867746376) (lf 31339370061861) (lf 31339370061861)) (node (lf 1712333) (lf 1062958375723958342) (lf 1712333) (lf 1712333)) (node (lf 8855504637150434525356) (lf 7674692301558441803812) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 11678236816) (lf 3539325) (lf 11678236816) (lf 11678236816)) (node (lf 101716973625493) (lf 1112466082901360648) (lf 101716973625493) (lf 101716973625493)) (node (lf 14967038163) (lf 882780298319101960) (lf 14967038163) (lf 14967038163)) (node (lf 9298276040562678857908) (lf 8707863110767084290118) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10268893333) (lf 131954482970736) (lf 10268893333) (lf 10268893333)) (node (lf 68723839311925) (lf 806234503185203220) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825498701855) (lf 936825693676109836) (lf 69825498701855) (lf 69825498701855)) (lf 70927023808625)) (node (node (lf 1297089473536073758) (lf 1135024766928781398) (lf 1297089473536073758) (lf 1297089473536073758)) (node (lf 1728707) (lf 1112503468176310308) (lf 1728707) (lf 1728707)) (node (lf 130307497435301) (lf 8707583863400931000346) (lf 130307497435301) (lf 130307497435301)) (lf 3293473))) (node (node (node (lf 13355786375) (lf 3539287) (lf 13355786375) (lf 13355786375)) (node (lf 828755251310133384) (lf 900814494077878302) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 12396716473473078771784) (lf 122057804218462) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 1974385) (lf 882808885621522480) (lf 1974385) (lf 1974385))) (node (node (lf 1812127763) (lf 117660831580246) (lf 1812127763) (lf 1812127763)) (node (lf 1515671) (lf 891811141637423112) (lf 1515671) (lf 1515671)) (node (lf 15101239497) (lf 882780302345797640) (lf 15101239497) (lf 15101239497)) (lf 16712114361)) (node (node (lf 1270064574955216914) (lf 954870335466537012) (lf 1270064574955216914) (lf 1270064574955216914)) (node (lf 12685058221) (lf 1112477079225761818) (lf 12685058221) (lf 12685058221)) (node (lf 53332689952801) (lf 8191246158425383026700) (lf 53332689952801) (lf 53332689952801)) (lf 116061638510497148659695680)) (node (node (lf 15100813457) (lf 1144040762276560998) (lf 15100813457) (lf 15100813457)) (node (lf 56630687899719) (lf 114357195898928) (lf 56630687899719) (lf 56630687899719)) (node (lf 16175128777) (lf 882790197950447642) (lf 16175128777) (lf 16175128777)) (lf 3309867)))) (node (node (node (node (lf 286727) (lf 3440955) (lf 286727) (lf 286727)) (node (lf 10773348921001831055364) (lf 1026913083681701928) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 14027399367) (lf 1062952878165819452) (lf 14027399367) (lf 14027399367)) (node (lf 1117024664285675688) (lf 1062937480237809696) (lf 1117024664285675688) (lf 1117024664285675688))) (node (node (lf 92919001325701) (lf 3195245) (lf 92919001325701) (lf 92919001325701)) (node (lf 1433767) (lf 1035933478955040832) (lf 1433767) (lf 1433767)) (node (lf 14698602707) (lf 7305577260705321746440) (lf 14698602707) (lf 14698602707)) (node (lf 2023603) (lf 7305793462074738245692) (lf 2023603) (lf 2023603))) (node (node (lf 14295670933) (lf 963877533244899358) (lf 14295670933) (lf 14295670933)) (node (lf 8120639513) (lf 738667308125552652) (lf 8120639513) (lf 8120639513)) (node (lf 8255135771) (lf 5903651734897633214476) (lf 8255135771) (lf 8255135771)) (lf 2072701)) (node (node (lf 1548449) (lf 1008913531800387648) (lf 1548449) (lf 1548449)) (node (lf 17114325151) (lf 98417028497440) (lf 17114325151) (lf 17114325151)) (node (lf 15504023779) (lf 882786895388868628) (lf 15504023779) (lf 15504023779)) (lf 3326217))) (node (node (node (lf 872488965) (lf 3162439) (lf 872488965) (lf 872488965)) (node (lf 6912532515) (lf 1116991673299042356) (lf 6912532515) (lf 6912532515)) (node (lf 745551) (lf 1062957272185798724) (lf 745551) (lf 745551)) (node (lf 1639378441600868458) (lf 8191291205416773091360) (lf 1639378441600868458) (lf 1639378441600868458))) (node (node (lf 9731940485) (lf 3408249) (lf 9731940485) (lf 9731940485)) (node (lf 1532083) (lf 8265042170506912530496) (lf 1532083) (lf 1532083)) (node (lf 2007253) (lf 7674566185375712411656) (lf 2007253) (lf 2007253)) (node (lf 7852564533) (lf 8191246189211708604484) (lf 7852564533) (lf 7852564533))) (node (node (lf 18143619768341) (lf 1080971124227833896) (lf 18143619768341) (lf 18143619768341)) (node (lf 67624193450011) (lf 936825696293617676) (lf 67624193450011) (lf 67624193450011)) (node (lf 16980385997) (lf 720652914783420428) (lf 16980385997) (lf 16980385997)) (lf 2089087)) (node (node (lf 10671579287) (lf 963886881576763476) (lf 10671579287) (lf 10671579287)) (node (lf 106115557171361) (lf 1112518861070893088) (lf 106115557171361) (lf 106115557171361)) (node (lf 15906676963) (lf 8191246162823429537812) (lf 15906676963) (lf 15906676963)) (lf 3522841))) (node (node (node (lf 13221601413) (lf 3293521) (lf 13221601413) (lf 13221601413)) (node (lf 10920724719606218145828) (lf 1008922874427998292) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906480325) (lf 135802974634054) (lf 15906480325) (lf 15906480325)) (node (lf 16175161519) (lf 7674728330355460833316) (lf 16175161519) (lf 16175161519))) (node (node (lf 14026940557) (lf 3309953) (lf 14026940557) (lf 14026940557)) (node (lf 6936804533563976614036) (lf 806229004821676040) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14430036119) (lf 1062924286098276360) (lf 14430036119) (lf 14430036119)) (node (lf 974951) (lf 999913475076243536) (lf 974951) (lf 974951))) (node (node (lf 101715094446217) (lf 878307492130979886) (lf 101715094446217) (lf 101715094446217)) (node (lf 1423205656064114740) (lf 846775146168942612) (lf 1423205656064114740) (lf 1423205656064114740)) (node (lf 105785658228184424664121374) (lf 7231970430594467725324) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 70927023743041)) (node (node (lf 10805829777) (lf 1080987068958376032) (lf 10805829777) (lf 10805829777)) (node (lf 55530236715013) (lf 103358119960624) (lf 55530236715013) (lf 55530236715013)) (node (lf 1612353544697692198) (lf 846761396367917082) (lf 1612353544697692198) (lf 1612353544697692198)) (lf 3227941))) (node (node (node (lf 13355901063) (lf 3318163) (lf 13355901063) (lf 13355901063)) (node (lf 163834346455074) (lf 900814494748966952) (lf 163834346455074) (lf 163834346455074)) (node (lf 1513271053890756680) (lf 135805524770924) (lf 1513271053890756680) (lf 1513271053890756680)) (node (lf 70926083956785) (lf 103362683437104) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 10403094675) (lf 131954482741360) (lf 10403094675) (lf 10403094675)) (node (lf 1466519) (lf 999897532694511624) (lf 1466519) (lf 1466519)) (node (lf 16711852185) (lf 891787501600555016) (lf 16711852185) (lf 16711852185)) (lf 8389615707)) (node (node (lf 12550660251) (lf 1080971125033140276) (lf 12550660251) (lf 12550660251)) (node (lf 9298023808194401697964) (lf 846775146571595802) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1585337444088922144) (lf 8707800028486463782924) (lf 1585337444088922144) (lf 1585337444088922144)) (lf 3195139)) (node (node (lf 123708011454609) (lf 1135043458626453624) (lf 123708011454609) (lf 123708011454609)) (node (lf 98531217785703672605851654) (lf 135805524607024) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15503794345) (lf 891797397205205018) (lf 15503794345) (lf 15503794345)) (lf 3178801)))) (node (node (node (node (lf 1106053) (lf 3277117) (lf 1106053) (lf 1106053)) (node (lf 125905692598437) (lf 105564660170816) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 103362683920444) (lf 13490512009) (lf 13490512009)) (node (lf 893035) (lf 7674692299359418548256) (lf 893035) (lf 893035))) (node (node (lf 110512261243017) (lf 3342701) (lf 110512261243017) (lf 110512261243017)) (node (lf 62126769446959) (lf 1144019870012129344) (lf 62126769446959) (lf 62126769446959)) (node (lf 46734814781461) (lf 693629112627183624) (lf 46734814781461) (lf 46734814781461)) (node (lf 1859763) (lf 882808889648119868) (lf 1859763) (lf 1859763))) (node (node (lf 5838675991) (lf 1135014319085289502) (lf 5838675991) (lf 5838675991)) (node (lf 16711622837) (lf 76969236889612) (lf 16711622837) (lf 16711622837)) (node (lf 2056411) (lf 7305604284502109274124) (lf 2056411) (lf 2056411)) (lf 70926889492541)) (node (node (lf 1548429) (lf 1116999922857476160) (lf 1548429) (lf 1548429)) (node (lf 70922862583869) (lf 882793492458659872) (lf 70922862583869) (lf 70922862583869)) (node (lf 59930162520133) (lf 1062930883168043028) (lf 59930162520133) (lf 59930162520133)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3375433) (lf 1409392645) (lf 1409392645)) (node (lf 11745419427) (lf 900825488254632000) (lf 11745419427) (lf 11745419427)) (node (lf 1679555) (lf 107760730431556) (lf 1679555) (lf 1679555)) (node (lf 139104127639781) (lf 1062937481580478496) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 918828891648401540) (lf 3506553) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 33538930286613) (lf 9298239982621621616704) (lf 33538930286613) (lf 33538930286613)) (node (lf 16443416773) (lf 738665108900970504) (lf 16443416773) (lf 16443416773)) (node (lf 16712114389) (lf 8707800059272789360708) (lf 16712114389) (lf 16712114389))) (node (node (lf 31338296188949) (lf 107214062059566) (lf 31338296188949) (lf 31338296188949)) (node (lf 855787295844221082) (lf 1062926485121556492) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 2072789) (lf 7305649320498383061004) (lf 2072789) (lf 2072789)) (lf 14093884496544902398014)) (node (node (lf 14966841503) (lf 1080980471888609364) (lf 14966841503) (lf 14966841503)) (node (lf 106115624304800) (lf 846775147242684452) (lf 106115624304800) (lf 106115624304800)) (node (lf 125909316706469) (lf 8707800032884510294036) (lf 125909316706469) (lf 125909316706469)) (lf 3277083))) (node (node (node (lf 1105927) (lf 3473749) (lf 1105927) (lf 1105927)) (node (lf 10920724719606218129416) (lf 1144046256412147824) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 15906480269) (lf 1062963873282097232) (lf 15906480269) (lf 15906480269)) (node (lf 17114685671) (lf 7674737337554715590692) (lf 17114685671) (lf 17114685671))) (node (node (lf 88520417976457) (lf 107213659177000) (lf 88520417976457) (lf 88520417976457)) (node (lf 9002857884217955877012) (lf 1112479277041090568) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 16711868629) (lf 7674692286165279014920) (lf 16711868629) (lf 16711868629)) (lf 2023655)) (node (node (lf 10805780617) (lf 1008913530592428078) (lf 10805780617) (lf 10805780617)) (node (lf 12685107381) (lf 936830091722645524) (lf 12685107381) (lf 12685107381)) (node (lf 140202699579551) (lf 8707709956493916209164) (lf 140202699579551) (lf 140202699579551)) (lf 70926889590849)) (node (node (lf 123705863954585) (lf 1035953271707844708) (lf 123705863954585) (lf 123705863954585)) (node (lf 11953940565910645915652) (lf 107756703342640) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1892551) (lf 84670985666586) (lf 1892551) (lf 1892551)) (lf 3375401))) (node (node (node (lf 40134926082057) (lf 3375461) (lf 40134926082057) (lf 40134926082057)) (node (lf 130304812884133) (lf 8855337967672552390696) (lf 130304812884133) (lf 130304812884133)) (node (lf 132506252353681) (lf 6051162634893771505672) (lf 132506252353681) (lf 132506252353681)) (node (lf 1974481) (lf 1062957271447273520) (lf 1974481) (lf 1974481))) (node (node (lf 29138736029715) (lf 878294296514854936) (lf 29138736029715) (lf 29138736029715)) (node (lf 2023575) (lf 1112518859460280328) (lf 2023575) (lf 2023575)) (node (lf 16711753881) (lf 8707863076682223829000) (lf 16711753881) (lf 16711753881)) (lf 8255135803)) (node (node (lf 12684894363) (lf 878307492936286266) (lf 12684894363) (lf 12684894363)) (node (lf 4228341791) (lf 936833390257528858) (lf 4228341791) (lf 4228341791)) (node (lf 15101321425) (lf 1062926486464200716) (lf 15101321425) (lf 15101321425)) (lf 3293443)) (node (node (lf 6644080675) (lf 94568201715736) (lf 6644080675) (lf 6644080675)) (node (lf 1035937878814244998) (lf 16576938032) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 16711983305) (lf 1062934183045595162) (lf 16711983305) (lf 16711983305)) (lf 3391797)))) (node (node (node (node (lf 1204359) (lf 3522881) (lf 1204359) (lf 1204359)) (node (lf 8412490009117514285188) (lf 131952939237488) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646789) (lf 936856480001851443) (lf 1646789) (lf 1646789)) (node (lf 15906726115) (lf 7674728328156437577760) (lf 15906726115) (lf 15906726115))) (node (node (lf 7379454317793297612932) (lf 3359091) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1369155863667154990) (lf 1080973873275338824) (lf 1369155863667154990) (lf 1369155863667154990)) (node (lf 1531287650685304852) (lf 7674539163777948139528) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8389599349) (lf 891816088902877244) (lf 8389599349) (lf 8389599349))) (node (node (lf 10671562903) (lf 878300894658461736) (lf 10671562903) (lf 10671562903)) (node (lf 12416524441) (lf 846775145632071692) (lf 12416524441) (lf 12416524441)) (node (lf 14967070875) (lf 6051252709085342334988) (lf 14967070875) (lf 14967070875)) (lf 16980599021)) (node (node (lf 34636831121435) (lf 963880284506996808) (lf 34636831121435) (lf 34636831121435)) (node (lf 35738222010417) (lf 891800691847618592) (lf 35738222010417) (lf 35738222010417)) (node (lf 64328745918501) (lf 7674692292762348781588) (lf 64328745918501) (lf 64328745918501)) (lf 3195157))) (node (node (node (lf 4630683653) (lf 3244363) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 1116998270368809024) (lf 1384489) (lf 1384489)) (node (lf 1925315) (lf 936857582130823238) (lf 1925315) (lf 1925315)) (node (lf 139104396091565) (lf 1062939679261065252) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11745353863) (lf 3309947) (lf 11745353863) (lf 11745353863)) (node (lf 93091568025198314593337380) (lf 98415686901772) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 52232641372183) (lf 7674584199774221926408) (lf 52232641372183) (lf 52232641372183)) (node (lf 16980549813) (lf 1062957272789778500) (lf 16980549813) (lf 16980549813))) (node (node (lf 10330428900450345598996) (lf 109964250415176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1548349) (lf 98415686975500) (lf 1548349) (lf 1548349)) (node (lf 53332690034775) (lf 738667313292935180) (lf 53332690034775) (lf 53332690034775)) (lf 70927023841401)) (node (node (lf 53328528793625) (lf 1008923977362178134) (lf 53328528793625) (lf 53328528793625)) (node (lf 565315) (lf 1112497970618089508) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 720660605996105754) (lf 16443547845) (lf 16443547845)) (lf 3178785))) (node (node (node (lf 4764917767) (lf 3408215) (lf 4764917767) (lf 4764917767)) (node (lf 101716168319113) (lf 9150395792063801491480) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 114361222824016) (lf 1712209) (lf 1712209)) (node (lf 131957100691630) (lf 8191291207615796346916) (lf 131957100691630) (lf 131957100691630))) (node (node (lf 936836693155217544) (lf 107214867136570) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 93696104730989123072213014) (lf 1112492471180820488) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 15101255833) (lf 7305793433487435923464) (lf 15101255833) (lf 15101255833)) (lf 13872528070710259515448)) (node (node (lf 1269787) (lf 1135014320159031342) (lf 1269787) (lf 1269787)) (node (lf 139101174472885) (lf 1062947928283119636) (lf 139101174472885) (lf 139101174472885)) (node (lf 1144037465621446814) (lf 8191237151226128269324) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 70926621089889)) (node (node (lf 10805780625) (lf 1144039662764933220) (lf 10805780625) (lf 10805780625)) (node (lf 8412670170696942895236) (lf 108863664209968) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16711999717) (lf 846761400931418138) (lf 16711999717) (lf 16711999717)) (lf 3522857))) (node (node (node (lf 79791760605869319544422404) (lf 3539301) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 129754989961380) (lf 900818893063913524) (lf 129754989961380) (lf 129754989961380)) (node (lf 1080987069898653840) (lf 7305541231908302716936) (lf 1080987069898653840) (lf 1080987069898653840)) (node (lf 958547) (lf 1062958370958917680) (lf 958547) (lf 958547))) (node (node (lf 10182836929063844724740) (lf 954870333587488792) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 3825639465) (lf 666609718650896396) (lf 3825639465) (lf 3825639465)) (node (lf 1117010369560772760) (lf 6051198665889813790732) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 16980599003)) (node (node (lf 1269909) (lf 1026927929907249210) (lf 1269909) (lf 1269909)) (node (lf 12953575599) (lf 1062947928685772826) (lf 12953575599) (lf 12953575599)) (node (lf 1843409) (lf 693635715065659412) (lf 1843409) (lf 1843409)) (lf 3514795)) (node (node (lf 15235063971) (lf 864777999537930270) (lf 15235063971) (lf 15235063971)) (node (lf 44535120453701) (lf 891816092325429308) (lf 44535120453701) (lf 44535120453701)) (node (lf 16712081577) (lf 7674584212968361459744) (lf 16712081577) (lf 16712081577)) (lf 3522869))))) (node (node (node (node (node (lf 155653) (lf 3506487) (lf 155653) (lf 155653)) (node (lf 55528894308389) (lf 864783497096069160) (lf 55528894308389) (lf 55528894308389)) (node (lf 114912455614661) (lf 1112503469786923068) (lf 114912455614661) (lf 114912455614661)) (node (lf 1080990369708572840) (lf 891800691847594016) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 84122371432581) (lf 3506535) (lf 84122371432581) (lf 84122371432581)) (node (lf 3288719399) (lf 1008908582655885370) (lf 3288719399) (lf 3288719399)) (node (lf 6107619411) (lf 666607514862911496) (lf 6107619411) (lf 6107619411)) (node (lf 2056437) (lf 1062971565098647600) (lf 2056437) (lf 2056437))) (node (node (lf 12147957909) (lf 1135014318682636312) (lf 12147957909) (lf 12147957909)) (node (lf 8120705081) (lf 806232303625043980) (lf 8120705081) (lf 8120705081)) (node (lf 8255168603) (lf 7674512144379207122956) (lf 8255168603) (lf 8255168603)) (lf 16846250171)) (node (node (lf 1319061) (lf 900827140743299136) (lf 1319061) (lf 1319061)) (node (lf 17114325179) (lf 738678307805233184) (lf 17114325179) (lf 17114325179)) (node (lf 7181475939) (lf 7674584206371291693076) (lf 7181475939) (lf 7181475939)) (lf 3227913))) (node (node (node (lf 1597603) (lf 3260741) (lf 1597603) (lf 1597603)) (node (lf 2751782947) (lf 900818891184865332) (lf 2751782947) (lf 2751782947)) (node (lf 14027399305) (lf 1112511166905303108) (lf 14027399305) (lf 14027399305)) (node (lf 68727060930661) (lf 8191246169420499304480) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 17985282052) (lf 3539315) (lf 17985282052) (lf 17985282052)) (node (lf 417827) (lf 9371954894725486215220) (lf 417827) (lf 417827)) (node (lf 14295916693) (lf 6936696422425988169736) (lf 14295916693) (lf 14295916693)) (node (lf 8389566549) (lf 999902479959965756) (lf 8389566549) (lf 8389566549))) (node (node (lf 14429708439) (lf 1008913530189774888) (lf 14429708439) (lf 14429708439)) (node (lf 8254890043) (lf 1112497969007476748) (lf 8254890043) (lf 8254890043)) (node (lf 2072795) (lf 7674566187574735667212) (lf 2072795) (lf 2072795)) (lf 16980549821)) (node (node (lf 12819112095) (lf 1117002671837872200) (lf 12819112095) (lf 12819112095)) (node (lf 70922862469153) (lf 936836691409895456) (lf 70922862469153) (lf 70922862469153)) (node (lf 13134568224772871192612) (lf 8707745989688981749780) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3408153))) (node (node (node (lf 13221568645) (lf 3211601) (lf 13221568645) (lf 13221568645)) (node (lf 26940786647049) (lf 1035937875122503752) (lf 26940786647049) (lf 26940786647049)) (node (lf 15906513101) (lf 1062958371697426502) (lf 15906513101) (lf 15906513101)) (node (lf 9298240007368015970476) (lf 8191201135623248773156) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 11678236806) (lf 3383707) (lf 11678236806) (lf 11678236806)) (node (lf 134702591025317) (lf 666607515064238088) (lf 134702591025317) (lf 134702591025317)) (node (lf 14430134471) (lf 891787497708060680) (lf 14430134471) (lf 14430134471)) (node (lf 2023543) (lf 999907977518104646) (lf 2023543) (lf 2023543))) (node (node (lf 10805780631) (lf 136352529481848) (lf 10805780631) (lf 10805780631)) (node (lf 1423172670715281460) (lf 81367283400724) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 69825364418591) (lf 999876089398820876) (lf 69825364418591) (lf 69825364418591)) (lf 70927023808609)) (node (node (lf 10625756967207516225560) (lf 1144031966183538774) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 1859779) (lf 999897534573559844) (lf 1859779) (lf 1859779)) (node (lf 134705543946405) (lf 720660611364814874) (lf 134705543946405) (lf 134705543946405)) (lf 3326241))) (node (node (node (lf 1237127) (lf 3490139) (lf 1237127) (lf 1237127)) (node (lf 3959808035) (lf 1008900885134966814) (lf 3959808035) (lf 3959808035)) (node (lf 1513262256791076936) (lf 129750962896947) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 70926084186193) (lf 891816085010481200) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 5570256915) (lf 123158389719136) (lf 5570256915) (lf 5570256915)) (node (lf 2023609) (lf 1112497968739041288) (lf 2023609) (lf 2023609)) (node (lf 16711950549) (lf 7674737322161552801800) (lf 16711950549) (lf 16711950549)) (lf 2039993)) (node (node (lf 1270064576834289691) (lf 1008913530995081268) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 139100905971885) (lf 806234503587856410) (lf 139100905971885) (lf 139100905971885)) (node (lf 70925010329633) (lf 8707754992490189996044) (lf 70925010329633) (lf 70925010329633)) (lf 116061638510497148122693696)) (node (node (lf 15101075617) (lf 1117024662070427760) (lf 15101075617) (lf 15101075617)) (node (lf 56629748359175) (lf 135803645329456) (lf 56629748359175) (lf 56629748359175)) (node (lf 16175128745) (lf 7674737332057157451802) (lf 16175128745) (lf 16175128745)) (lf 3326251)))) (node (node (node (node (lf 286739) (lf 3473723) (lf 286739) (lf 286739)) (node (lf 10773348927598900822020) (lf 95669055520814) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 14027399367) (lf 1112518862949941308) (lf 14027399367) (lf 14027399367)) (node (lf 1925227) (lf 87969520549920) (lf 1925227) (lf 1925227))) (node (node (lf 92919001391241) (lf 3244397) (lf 92919001391241) (lf 92919001391241)) (node (lf 1564847) (lf 1080969475228827712) (lf 1564847) (lf 1564847)) (node (lf 14430134419) (lf 7674512142180183867400) (lf 14430134419) (lf 14430134419)) (node (lf 2056419) (lf 7674728343549600366652) (lf 2056419) (lf 2056419))) (node (node (lf 7822230218758660702340) (lf 1008913529518686238) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526453) (lf 806234502648332300) (lf 12953526453) (lf 12953526453)) (node (lf 12765696389844703002650) (lf 6051225687487578062860) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 70926889607277)) (node (node (lf 12684796045) (lf 1026927930309902400) (lf 12684796045) (lf 12684796045)) (node (lf 1581121) (lf 87968916570144) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 891794094777827348) (lf 15772459235) (lf 15772459235)) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3211591) (lf 1409359877) (lf 1409359877)) (node (lf 6912598055) (lf 864793392700719162) (lf 6912598055) (lf 6912598055)) (node (lf 876623) (lf 1112518863486812228) (lf 876623) (lf 876623)) (node (lf 1639378441399517284) (lf 8707800039481580060704) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11611021453) (lf 3424633) (lf 11611021453) (lf 11611021453)) (node (lf 1466531) (lf 8855446067257749012544) (lf 1466531) (lf 1466531)) (node (lf 1745045) (lf 8191075019440519381000) (lf 1745045) (lf 1745045)) (node (lf 7852433461) (lf 8707755023276515573828) (lf 7852433461) (lf 7852433461))) (node (node (lf 13745439023113) (lf 1116999921246863400) (lf 13745439023113) (lf 13745439023113)) (node (lf 8254873627) (lf 1112503466565697548) (lf 8254873627) (lf 8254873627)) (node (lf 1843405) (lf 738667307924226060) (lf 1843405) (lf 1843405)) (lf 70927023824991)) (node (node (lf 12819095707) (lf 1008922877850550356) (lf 12819095707) (lf 12819095707)) (node (lf 869299194305118368) (lf 98417029152800) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789637) (lf 8707754996888236507156) (lf 15369789637) (lf 15369789637)) (lf 3162395))) (node (node (node (lf 11074183301) (lf 3342673) (lf 11074183301) (lf 11074183301)) (node (lf 10920688686960707141640) (lf 1026943870007279712) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 13758931085) (lf 999913478498795600) (lf 13758931085) (lf 13758931085)) (node (lf 17114734823) (lf 8191237164420267802660) (lf 17114734823) (lf 17114734823))) (node (node (lf 10805715081) (lf 107212585435160) (lf 10805715081) (lf 10805715081)) (node (lf 9002857885867424759972) (lf 806232303356608520) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 9076798001593970114710) (lf 74775381016584) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 974935) (lf 1062963869859545168) (lf 974935) (lf 974935))) (node (node (lf 10268876937) (lf 900827139535339566) (lf 10268876937) (lf 10268876937)) (node (lf 1423205656265465908) (lf 882803943187972116) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 140202833862871) (lf 7305757406889440149516) (lf 140202833862871) (lf 140202833862871)) (lf 70927023611969)) (node (node (lf 12953329823) (lf 1117015865977405536) (lf 12953329823) (lf 12953329823)) (node (lf 11953940565910847266882) (lf 103366105989168) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13208400238163494748198) (lf 882790193923751962) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3260709))) (node (node (node (lf 13356032135) (lf 3440993) (lf 13356032135) (lf 13356032135)) (node (lf 163834346553390) (lf 1080958479844114472) (lf 163834346553390) (lf 163834346553390)) (node (lf 132506252353737) (lf 5460866824533992112136) (lf 132506252353737) (lf 132506252353737)) (node (lf 1657395039200706608) (lf 891820483057057840) (lf 1657395039200706608) (lf 1657395039200706608))) (node (node (lf 14161191059) (lf 136352529252472) (lf 14161191059) (lf 14161191059)) (node (lf 1564839) (lf 1062924286098300936) (lf 1564839) (lf 1564839)) (node (lf 16711950537) (lf 8191291192222633558024) (lf 16711950537) (lf 16711950537)) (lf 8389615675)) (node (node (lf 14698143899) (lf 1116999922052169780) (lf 14698143899) (lf 14698143899)) (node (lf 4362592315) (lf 882803943590625306) (lf 4362592315) (lf 4362592315)) (node (lf 12987084341976450596896) (lf 936825696897597452) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 3227907)) (node (node (lf 8265006124671624741008) (lf 1144050657881211000) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 98531217821732469624815622) (lf 8590352432) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16712081637) (lf 8191291202118238208026) (lf 16712081637) (lf 16712081637)) (lf 3211569)))) (node (node (node (node (lf 1204357) (lf 3309885) (lf 1204357) (lf 1204357)) (node (lf 125906229502117) (lf 109962706681928) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 135802303545404) (lf 14027399365) (lf 14027399365)) (node (lf 876643) (lf 8707709967489032486944) (lf 876643) (lf 876643))) (node (node (lf 6198790635083801870468) (lf 3285391) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 62126769446953) (lf 1008916279237279816) (lf 62126769446953) (lf 62126769446953)) (node (lf 64327135043605) (lf 6936669400828223897608) (lf 64327135043605) (lf 64327135043605)) (node (lf 1728691) (lf 7674737350748855124028) (lf 1728691) (lf 1728691))) (node (node (lf 2080563219) (lf 1144021518340046878) (lf 2080563219) (lf 2080563219)) (node (lf 12953526441) (lf 98415686320140) (lf 12953526441) (lf 12953526441)) (node (lf 1794203) (lf 7674539165976971395084) (lf 1794203) (lf 1794203)) (lf 114852675792889672658419772)) (node (node (lf 846764701211852940) (lf 1135014321366990912) (lf 846764701211852940) (lf 846764701211852940)) (node (lf 35738356162593) (lf 882803943993278496) (lf 35738356162593) (lf 35738356162593)) (node (lf 59930162520101) (lf 81372450783252) (lf 59930162520101) (lf 59930162520101)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3490121) (lf 2483134469) (lf 2483134469)) (node (lf 11745419399) (lf 1008911879311720512) (lf 11745419399) (lf 11745419399)) (node (lf 1794253) (lf 135802840416324) (lf 1794253) (lf 1794253)) (node (lf 139104127639725) (lf 882795691481890852) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671497351) (lf 3539321) (lf 10671497351) (lf 10671497351)) (node (lf 31339638464533) (lf 9150621006130030886998) (lf 31339638464533) (lf 31339638464533)) (node (lf 14295802005) (lf 6936714436824497684488) (lf 14295802005) (lf 14295802005)) (node (lf 16712114357) (lf 936856483223175236) (lf 16712114357) (lf 16712114357))) (node (node (lf 31337759285257) (lf 107214464712756) (lf 31337759285257) (lf 31337759285257)) (node (lf 1126004373065261234) (lf 1062947927746248716) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 2072781) (lf 7674584201973245181964) (lf 2072781) (lf 2072781)) (lf 17114816735)) (node (node (lf 8191210140627843104918) (lf 1117009268907638868) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624272032) (lf 882803944261713956) (lf 106115624272032) (lf 106115624272032)) (node (lf 16443613413) (lf 936830094944108564) (lf 16443613413) (lf 16443613413)) (lf 3293467))) (node (node (node (lf 1543577607) (lf 3490133) (lf 1543577607) (lf 1543577607)) (node (lf 92919941079177) (lf 774711505085333528) (lf 92919941079177) (lf 92919941079177)) (node (lf 5436465223) (lf 1062963869255565392) (lf 5436465223) (lf 5436465223)) (node (lf 17114685615) (lf 8191246171619522560036) (lf 17114685615) (lf 17114685615))) (node (node (lf 114908697043081) (lf 13087637648) (lf 114908697043081) (lf 114908697043081)) (node (lf 466983) (lf 98415417884680) (lf 466983) (lf 466983)) (node (lf 14430150809) (lf 8191201120230085984264) (lf 14430150809) (lf 14430150809)) (lf 2023639)) (node (node (lf 12416458905) (lf 1026927929101942830) (lf 12416458905) (lf 12416458905)) (node (lf 12685107373) (lf 936847138716516372) (lf 12685107373) (lf 12685107373)) (node (lf 1144037465621479638) (lf 846753704350023692) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 70926889525345)) (node (node (lf 106113677910161) (lf 1080989267981631588) (lf 106113677910161) (lf 106113677910161)) (node (lf 8412670172896167502018) (lf 107764152565808) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1892519) (lf 7231970438291049119770) (lf 1892519) (lf 1892519)) (lf 3408169))) (node (node (node (lf 9740061028098481635332) (lf 3391845) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130303739076749) (lf 864786797510000686) (lf 130303739076749) (lf 130303739076749)) (node (lf 1080987069898653896) (lf 630578717843881992) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 16175177937) (lf 107760730013744) (lf 16175177937) (lf 16175177937))) (node (node (lf 46730922074131) (lf 107213927677976) (lf 46730922074131) (lf 46730922074131)) (node (lf 9076653869361316282518) (lf 98415418540040) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1117015867253227720) (lf 1062924287440945160) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 114248139091603012690067514)) (node (node (lf 1319067) (lf 900827140340645946) (lf 1319067) (lf 1319067)) (node (lf 4228243487) (lf 936847139119169562) (lf 4228243487) (lf 4228243487)) (node (lf 15101321377) (lf 5903651739295679725588) (lf 15101321377) (lf 15101321377)) (lf 3318163)) (node (node (lf 319523) (lf 837753103238774808) (lf 319523) (lf 319523)) (node (lf 8486466154191170060422) (lf 882808893070671932) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16711983273) (lf 738678303040503840) (lf 16711983273) (lf 16711983273)) (lf 3424565)))) (node (node (node (node (lf 1335431) (lf 3547567) (lf 1335431) (lf 1335431)) (node (lf 8412526037914533249156) (lf 136350985748600) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 936856486645727300) (lf 13490495625) (lf 13490495625)) (node (lf 16846266603) (lf 8191237162221244547104) (lf 16846266603) (lf 16846266603))) (node (node (lf 7379454317793767399558) (lf 3391859) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1369155863667154984) (lf 1117002670294368328) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 12544308434414017740820) (lf 8707556831907562078216) (lf 12544308434414017740820) (lf 12544308434414017740820)) (node (lf 8121131109) (lf 8191291220809935880252) (lf 8121131109) (lf 8121131109))) (node (node (lf 10268893319) (lf 878307491728326696) (lf 10268893319) (lf 10268893319)) (node (lf 9150449853405299277976) (lf 1112492471449255948) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 15101288661) (lf 720652909414711308) (lf 15101288661) (lf 15101288661)) (lf 139105067180221)) (node (node (lf 52229017165851) (lf 1008916280780783688) (lf 52229017165851) (lf 52229017165851)) (node (lf 35738221944865) (lf 891811143248035872) (lf 35738221944865) (lf 35738221944865)) (node (lf 59930162274341) (lf 8707709960891962720276) (lf 59930162274341) (lf 59930162274341)) (lf 3227925))) (node (node (node (lf 4630814725) (lf 3260747) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 1135012668878323776) (lf 26940786663461) (lf 26940786663461)) (node (lf 1925339) (lf 1112503470458011718) (lf 1925339) (lf 1925339)) (node (lf 139104127590573) (lf 90168543805476) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 95668115996806) (lf 3375485) (lf 95668115996806) (lf 95668115996806)) (node (lf 93091568025198314593337364) (lf 630578718045208584) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 12618104422856248672278) (lf 8707601867903835865096) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547861) (lf 8191291226307494019142) (lf 16443547861) (lf 16443547861))) (node (node (lf 10330428896601853558792) (lf 116561320181844) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 35738222026805) (lf 135799082319884) (lf 35738222026805) (lf 35738222026805)) (node (lf 69825498701911) (lf 846753699786522636) (lf 69825498701911) (lf 69825498701911)) (lf 70927023841393)) (node (node (lf 53330676293657) (lf 1026938375871692886) (lf 53330676293657) (lf 53330676293657)) (node (lf 581699) (lf 936838887815667748) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7231844337501482516506) (lf 16443547813) (lf 16443547813)) (lf 3211553))) (node (node (node (lf 4765048839) (lf 3424599) (lf 4765048839) (lf 4765048839)) (node (lf 12416524453) (lf 8855446045267516456984) (lf 12416524453) (lf 12416524453)) (node (lf 53331750412361) (lf 114357800198224) (lf 53331750412361) (lf 53331750412361)) (node (lf 139654084772014) (lf 8707800041680603316260) (lf 139654084772014) (lf 139654084772014))) (node (node (lf 1204243) (lf 107215269789760) (lf 1204243) (lf 1204243)) (node (lf 1515699) (lf 882803942382665736) (lf 1515699) (lf 1515699)) (node (lf 16711868617) (lf 7674728314962298044424) (lf 16711868617) (lf 16711868617)) (lf 1693419988264583224)) (node (node (lf 50031738740763) (lf 1144021519413788718) (lf 50031738740763) (lf 50031738740763)) (node (lf 12953559213) (lf 1112518860265586708) (lf 12953559213) (lf 12953559213)) (node (lf 1144036915530088606) (lf 8707745985290935238668) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 70926621089857)) (node (node (lf 12953329817) (lf 1080990367493259366) (lf 12953329817) (lf 12953329817)) (node (lf 8412670172895966150788) (lf 135802974158896) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504023753) (lf 7305793443383040573466) (lf 15504023753) (lf 15504023753)) (lf 3162411))) (node (node (node (lf 9740205152083657170950) (lf 3359079) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 129753983254668) (lf 1008905284121002036) (lf 129753983254668) (lf 129753983254668)) (node (lf 1080987069898621072) (lf 7674476113383164837896) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 958515) (lf 108860241657904) (lf 958515) (lf 958515))) (node (node (lf 10182981044251920580612) (lf 1008913529116033048) (lf 10182981044251920580612) (lf 10182981044251920580612)) (node (lf 3825639449) (lf 1112470481216372748) (lf 3825639449) (lf 3825639449)) (node (lf 1117015867253129368) (lf 666609713886167052) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 16980598971)) (node (node (lf 12684845197) (lf 1080971125435793466) (lf 12684845197) (lf 12684845197)) (node (lf 12953575583) (lf 98416626499610) (lf 12953575583) (lf 12953575583)) (node (lf 1843361) (lf 7231844334202947633172) (lf 1843361) (lf 1843361)) (lf 3547567)) (node (node (lf 1351717) (lf 1144001176435408926) (lf 1351717) (lf 1351717)) (node (lf 40136939708425) (lf 1112497972228702268) (lf 40136939708425) (lf 40136939708425)) (node (lf 16174882985) (lf 8707601881097975398432) (lf 16174882985) (lf 16174882985)) (lf 3359031))))) (node (node (node (node (node (lf 286725) (lf 3522871) (lf 286725) (lf 286725)) (node (lf 10773132748219717271556) (lf 900812294115098664) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 13490512069) (lf 999902483382517820) (lf 13490512069) (lf 13490512069)) (node (lf 1117019166727536808) (lf 936836688792387616) (lf 1117019166727536808) (lf 1117019166727536808))) (node (node (lf 92918464454789) (lf 3539303) (lf 92918464454789) (lf 92918464454789)) (node (lf 4228259887) (lf 900825490133680192) (lf 4228259887) (lf 4228259887)) (node (lf 5839151123) (lf 6936642379230459625480) (lf 5839151123) (lf 5839151123)) (node (lf 2007251) (lf 122054381387824) (lf 2007251) (lf 2007251))) (node (node (lf 14295441557) (lf 1144021517937393688) (lf 14295441557) (lf 14295441557)) (node (lf 3825541145) (lf 720652914179440652) (lf 3825541145) (lf 3825541145)) (node (lf 6376087579) (lf 8707529812508821061644) (lf 6376087579) (lf 6376087579)) (lf 16846119099)) (node (node (lf 12684894349) (lf 954870336271843392) (lf 12684894349) (lf 12684894349)) (node (lf 12819226783) (lf 1112479278651703328) (lf 12819226783) (lf 12819226783)) (node (lf 6778806307) (lf 8707601874500905631764) (lf 6778806307) (lf 6778806307)) (lf 3260681))) (node (node (node (lf 873787397950718084) (lf 3293509) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3154452519) (lf 1008905282241953844) (lf 3154452519) (lf 3154452519)) (node (lf 1646729) (lf 1062957271447273523) (lf 1646729) (lf 1646729)) (node (lf 13429788193594314408036) (lf 8707755003485306273824) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 2195469) (lf 3252619) (lf 2195469) (lf 2195469)) (node (lf 417811) (lf 8265006138411358617658) (lf 417811) (lf 417811)) (node (lf 14295916741) (lf 7231844327605877866504) (lf 14295916741) (lf 14295916741)) (node (lf 8389566517) (lf 1062952874743267388) (lf 8389566517) (lf 8389566517))) (node (node (lf 7895918115861830975622) (lf 1026927928699289640) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 67624059232283) (lf 936825693676134412) (lf 67624059232283) (lf 67624059232283)) (node (lf 16980386005) (lf 8191075021639542636556) (lf 16980386005) (lf 16980386005)) (lf 16980484285)) (node (node (lf 14966595743) (lf 1135017070347386952) (lf 14966595743) (lf 14966595743)) (node (lf 96718788228421268288241712) (lf 1112503467907874848) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 13134604253569890156580) (lf 882786899415564308) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3473689))) (node (node (node (lf 10000375941) (lf 3244369) (lf 10000375941) (lf 10000375941)) (node (lf 31338833158153) (lf 1117002668415320136) (lf 31338833158153) (lf 31338833158153)) (node (lf 14027432077) (lf 1112518863621029958) (lf 14027432077) (lf 14027432077)) (node (lf 9298226494919463764140) (lf 846766898489557028) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 9731940489) (lf 3441023) (lf 9731940489) (lf 9731940489)) (node (lf 103915996881045) (lf 806225706286743560) (lf 103915996881045) (lf 103915996881045)) (node (lf 14967038151) (lf 936823494652854280) (lf 14967038151) (lf 14967038151)) (node (lf 991351) (lf 1062958372301406278) (lf 991351) (lf 991351))) (node (node (lf 10268893321) (lf 138551552737404) (lf 10268893321) (lf 10268893321)) (node (lf 11658900736126696767540) (lf 98416223191060) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 69825364353055) (lf 1062926485121531916) (lf 69825364353055) (lf 69825364353055)) (lf 70927023808577)) (node (node (lf 1297089473536073752) (lf 1026943873429831776) (lf 1297089473536073752) (lf 1297089473536073752)) (node (lf 1613893) (lf 1062947929356861476) (lf 1613893) (lf 1613893)) (node (lf 9003074083391570215076) (lf 7231862351899992031258) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3178789))) (node (node (node (lf 1368199) (lf 3162463) (lf 1368199) (lf 1368199)) (node (lf 7181131823) (lf 783720904437121064) (lf 7181131823) (lf 7181131823)) (node (lf 1513271052884099144) (lf 129754385612908) (lf 1513271052884099144) (lf 1513271052884099144)) (node (lf 70926084186161) (lf 936852081955274800) (lf 70926084186161) (lf 70926084186161))) (node (node (lf 82814444134824463330082835) (lf 125357412974692) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1564851) (lf 936847137911209992) (lf 1564851) (lf 1564851)) (node (lf 15101239449) (lf 8191246156226359771144) (lf 15101239449) (lf 15101239449)) (lf 2056315)) (node (node (lf 1270064576834265106) (lf 1026927929504596020) (lf 1270064576834265106) (lf 1270064576834265106)) (node (lf 16980091061) (lf 98416625844250) (lf 16980091061) (lf 16980091061)) (node (lf 70925010214945) (lf 891789700623810572) (lf 70925010214945) (lf 70925010214945)) (lf 116061638510494949099438144)) (node (node (lf 106113677861009) (lf 1135039060579942512) (lf 106113677861009) (lf 106113677861009)) (node (lf 98531217821735768226848834) (lf 122057803939888) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711999689) (lf 8191246166121964421146) (lf 16711999689) (lf 16711999689)) (lf 3440943)))) (node (node (node (node (lf 548899) (lf 3178813) (lf 548899) (lf 548899)) (node (lf 10773348927599102173188) (lf 98967590404148) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 1646791) (lf 103362683437107) (lf 1646791) (lf 1646791)) (node (lf 7315742819) (lf 7231970441589584003104) (lf 7315742819) (lf 7315742819))) (node (node (lf 110511187435657) (lf 3260781) (lf 110511187435657) (lf 110511187435657)) (node (lf 35737416622121) (lf 1116998272247857216) (lf 35737416622121) (lf 35737416622121)) (node (lf 8043744303020015894674) (lf 8707529810309797806088) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 2056403) (lf 8191237177614407335996) (lf 2056403) (lf 2056403))) (node (node (lf 1237015) (lf 1080971123556745246) (lf 1237015) (lf 1237015)) (node (lf 12416622761) (lf 738667312688955404) (lf 12416622761) (lf 12416622761)) (node (lf 1827035) (lf 693631311650439180) (lf 1827035) (lf 1827035)) (lf 70926889558125)) (node (node (lf 1220749) (lf 1035935129564659776) (lf 1220749) (lf 1220749)) (node (lf 35738356260913) (lf 135800423841824) (lf 35738356260913) (lf 35738356260913)) (node (lf 8634112179769926238370) (lf 936830091722620948) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3227975) (lf 2483101701) (lf 2483101701)) (node (lf 11745435815) (lf 1008908580776837178) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 107760730013747) (lf 876635) (lf 876635)) (node (lf 1639378441600868452) (lf 936836692013875232) (lf 1639378441600868452) (lf 1639378441600868452))) (node (node (lf 112711552868493) (lf 3449251) (lf 112711552868493) (lf 112711552868493)) (node (lf 1466515) (lf 9298167925027583557696) (lf 1466515) (lf 1466515)) (node (lf 16443416773) (lf 8707583853505326350344) (lf 16443416773) (lf 16443416773)) (node (lf 16980582645) (lf 891820486949388356) (lf 16980582645) (lf 16980582645))) (node (node (lf 18143619768329) (lf 1135014319756378152) (lf 18143619768329) (lf 18143619768329)) (node (lf 94905178124558541550665754) (lf 999897532962947084) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2072801) (lf 6936714439023520940044) (lf 2072801) (lf 2072801)) (lf 70927023595583)) (node (node (lf 14966579355) (lf 1026937276360065108) (lf 14966579355) (lf 14966579355)) (node (lf 106115624304824) (lf 135800424497184) (lf 106115624304824) (lf 106115624304824)) (node (lf 15369789605) (lf 891794098670321684) (lf 15369789605) (lf 15369789605)) (lf 3195163))) (node (node (node (lf 13221666949) (lf 3375445) (lf 13221666949) (lf 13221666949)) (node (lf 10920724715757726105608) (lf 1135030261064368224) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1941709) (lf 1112511167710609488) (lf 1941709) (lf 1941709)) (node (lf 16175128751) (lf 8707745998485074772004) (lf 16175128751) (lf 16175128751))) (node (node (lf 14026940553) (lf 107212988088350) (lf 14026940553) (lf 14026940553)) (node (lf 9002857885867424759956) (lf 1112477078017802248) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 15101255893) (lf 7231970428395444469768) (lf 15101255893) (lf 15101255893)) (node (lf 2040055) (lf 1062971566440939614) (lf 2040055) (lf 2040055))) (node (node (lf 12416393365) (lf 954870335063883822) (lf 12416393365) (lf 12416393365)) (node (lf 106115557187765) (lf 891811142442729492) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 7674692288364302270476) (lf 140202833862815) (lf 140202833862815)) (lf 70926889590897)) (node (node (lf 15100813471) (lf 1135030264486920288) (lf 15100813471) (lf 15100813471)) (node (lf 11953868501719538221060) (lf 103362079457328) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1612353544697462822) (lf 936833390257504282) (lf 1612353544697462822) (lf 1612353544697462822)) (lf 3309861))) (node (node (node (lf 1122313) (lf 3490145) (lf 1122313) (lf 1122313)) (node (lf 163834346553378) (lf 7084360464600666636328) (lf 163834346553378) (lf 163834346553378)) (node (lf 123709085524113) (lf 5682227753418909384712) (lf 123709085524113) (lf 123709085524113)) (node (lf 1974509) (lf 936856480001851440) (lf 1974509) (lf 1974509))) (node (node (lf 7748434236364146507923) (lf 138551552508028) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1564823) (lf 1062947927477813256) (lf 1564823) (lf 1564823)) (node (lf 15101141145) (lf 8707800026287440527368) (lf 15101141145) (lf 15101141145)) (lf 8523833451)) (node (node (lf 981886983952621714) (lf 1135014320561684532) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 4362592303) (lf 1112496870435356698) (lf 4362592303) (lf 4362592303)) (node (lf 1585337444088807456) (lf 8707863078881247084556) (lf 1585337444088807456) (lf 1585337444088807456)) (lf 3252619)) (node (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 1035945575462789314) (lf 12013535280) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 16175112393) (lf 8707800036183045177370) (lf 16175112393) (lf 16175112393)) (lf 3309873)))) (node (node (node (node (lf 1335429) (lf 3326269) (lf 1335429) (lf 1335429)) (node (lf 6641602578041397330052) (lf 123156846215264) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 891820490371940420) (lf 14027399365) (lf 14027399365)) (node (lf 1007723) (lf 846764699466301472) (lf 1007723) (lf 1007723))) (node (node (lf 7379382255801213173892) (lf 3441009) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1369129474381430824) (lf 1026930677746794568) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1531287650685304900) (lf 7231817306008113594376) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 9224480056518695862450) (lf 8191246184813662093372) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 5838725143) (lf 107213927809064) (lf 5838725143) (lf 5838725143)) (node (lf 12953526425) (lf 76973800292364) (lf 12953526425) (lf 12953526425)) (node (lf 14967070931) (lf 8707556834106585333772) (lf 14967070931) (lf 14967070931)) (lf 14020102025499227619388)) (node (node (lf 1302559) (lf 1144021520621748288) (lf 1302559) (lf 1302559)) (node (lf 70922862583857) (lf 882793495881351200) (lf 70922862583857) (lf 70922862583857)) (node (lf 55531981545509) (lf 7231970434992514236436) (lf 55531981545509) (lf 55531981545509)) (lf 3326221))) (node (node (node (lf 4630618117) (lf 3162443) (lf 4630618117) (lf 4630618117)) (node (lf 15503581351) (lf 1026926277821235264) (lf 15503581351) (lf 15503581351)) (node (lf 1925325) (lf 936857579513495603) (lf 1925325) (lf 1925325)) (node (lf 139104396091621) (lf 891802890870849572) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 11745239175) (lf 3187075) (lf 11745239175) (lf 11745239175)) (node (lf 33538661720085) (lf 135798813253640) (lf 33538661720085) (lf 33538661720085)) (node (lf 1761367) (lf 7231862342004387381256) (lf 1761367) (lf 1761367)) (node (lf 16980549861) (lf 8707863109667572662340) (lf 16980549861) (lf 16980549861))) (node (node (lf 31338296188937) (lf 107214867365946) (lf 31338296188937) (lf 31338296188937)) (node (lf 9224227824150620029082) (lf 1062926485860220940) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1135030266031145164) (lf 8191093036038052151308) (lf 1135030266031145164) (lf 1135030266031145164)) (lf 17114587327)) (node (node (lf 1318945) (lf 1135023667417153620) (lf 1318945) (lf 1318945)) (node (lf 106115490054304) (lf 1112496871106445348) (lf 106115490054304) (lf 106115490054304)) (node (lf 15906676933) (lf 1062930884510711828) (lf 15906676933) (lf 15906676933)) (lf 3326235))) (node (node (node (lf 2617319431) (lf 3539285) (lf 2617319431) (lf 2617319431)) (node (lf 11342766245) (lf 8412471985918548705304) (lf 11342766245) (lf 11342766245)) (node (lf 6376005711) (lf 1112518864292118608) (lf 6376005711) (lf 6376005711)) (node (lf 17114652847) (lf 8707755005684329529380) (lf 17114652847) (lf 17114652847))) (node (node (lf 114909770817677) (lf 107214061830190) (lf 114909770817677) (lf 114909770817677)) (node (lf 466967) (lf 135798813229064) (lf 466967) (lf 466967)) (node (lf 15101255881) (lf 8707709954294892953608) (lf 15101255881) (lf 15101255881)) (lf 2039929)) (node (node (lf 12416393353) (lf 1035935128356700206) (lf 12416393353) (lf 12416393353)) (node (lf 106115557138605) (lf 936830094340128788) (lf 106115557138605) (lf 106115557138605)) (node (lf 1008928926708973726) (lf 7305793435686459179020) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 70926889525313)) (node (node (lf 123705863954577) (lf 1117018065000661092) (lf 123705863954577) (lf 123705863954577)) (node (lf 7822338331541218279556) (lf 107760126033968) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 7305757414586021543962) (lf 15503777959) (lf 15503777959)) (lf 3457321))) (node (node (node (lf 9740205143286557491204) (lf 3457381) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130304812884109) (lf 900815594529030190) (lf 130304812884109) (lf 130304812884109)) (node (lf 1008921229187940496) (lf 6936606350433440595976) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 974965) (lf 936857579513495600) (lf 974965) (lf 974965))) (node (node (lf 46732801122323) (lf 878307490654584856) (lf 46732801122323) (lf 46732801122323)) (node (lf 1515577) (lf 135798813884424) (lf 1515577) (lf 1515577)) (node (lf 1008923978503880856) (lf 5682263784414951669772) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 17114833147)) (node (node (lf 10403094669) (lf 954870335869190202) (lf 10403094669) (lf 10403094669)) (node (lf 8523341871) (lf 936833392875012122) (lf 8523341871) (lf 8523341871)) (node (lf 15101321425) (lf 7231817312605183361044) (lf 15101321425) (lf 15101321425)) (lf 3326211)) (node (node (lf 811043) (lf 1008889889079164952) (lf 811043) (lf 811043)) (node (lf 1035945575395639430) (lf 882808889044140092) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15369576617) (lf 7231862355198526914592) (lf 15369576617) (lf 15369576617)) (lf 3473717)))) (node (node (node (node (lf 1597575) (lf 3178821) (lf 1597575) (lf 1597575)) (node (lf 8412526040113556504708) (lf 138550009004156) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 936856482619195460) (lf 13490495625) (lf 13490495625)) (node (lf 1925347) (lf 8707745996286051516448) (lf 1925347) (lf 1925347))) (node (node (lf 7379454317793767399556) (lf 3424627) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1466419) (lf 1144024268058640456) (lf 1466419) (lf 1466419)) (node (lf 1531287650685190164) (lf 693629117995892744) (lf 1531287650685190164) (lf 1531287650685190164)) (node (lf 8121131093) (lf 8707800054874742849596) (lf 8121131093) (lf 8121131093))) (node (node (lf 14429659287) (lf 900827139132686376) (lf 14429659287) (lf 14429659287)) (node (lf 1531963) (lf 882803942651101196) (lf 1531963) (lf 1531963)) (node (lf 16980386011) (lf 6936696424625011425292) (lf 16980386011) (lf 16980386011)) (lf 16980598973)) (node (node (lf 10551960982613844549654) (lf 1026930679290298440) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 70922862567473) (lf 891800695136108576) (lf 70922862567473) (lf 70922862567473)) (node (lf 64328208785445) (lf 846758102396534804) (lf 64328208785445) (lf 64328208785445)) (lf 3277077))) (node (node (node (lf 9463472261) (lf 3293515) (lf 9463472261) (lf 9463472261)) (node (lf 22542605918217) (lf 1144019868133081152) (lf 22542605918217) (lf 22542605918217)) (node (lf 128657491853506) (lf 999907980940656710) (lf 128657491853506) (lf 128657491853506)) (node (lf 139104127393965) (lf 7231970443788607258660) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10604380294) (lf 3391869) (lf 10604380294) (lf 10604380294)) (node (lf 93091568007182266614972436) (lf 806221308240166920) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 12618104419007622332438) (lf 738665114269679624) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443547829) (lf 8707800060372300988486) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330428900450345598984) (lf 123158389948512) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 68723839311931) (lf 806229005626982420) (lf 68723839311931) (lf 68723839311931)) (node (lf 53332690001951) (lf 882782497342357516) (lf 53332690001951) (lf 53332690001951)) (lf 70927023841377)) (node (node (lf 1297071879269629976) (lf 1080981571400237142) (lf 1297071879269629976) (lf 1297071879269629976)) (node (lf 1614019) (lf 936847139790258212) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 7305631313796454940698) (lf 15369543845) (lf 15369543845)) (lf 3244321))) (node (node (node (lf 1122439) (lf 3473751) (lf 1122439) (lf 1122439)) (node (lf 11342749833) (lf 9371954879332323426328) (lf 11342749833) (lf 11342749833)) (node (lf 62128917192783) (lf 135803645722704) (lf 62128917192783) (lf 62128917192783)) (node (lf 139654084739246) (lf 936838891037130788) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 1812111379) (lf 109964250185800) (lf 1812111379) (lf 1812111379)) (node (lf 1564857) (lf 1112496869227397128) (lf 1564857) (lf 1564857)) (node (lf 14430052505) (lf 8191237149027105013768) (lf 14430052505) (lf 14430052505)) (lf 1693423836756623416)) (node (node (lf 50031738707987) (lf 878307492533633076) (lf 50031738707987) (lf 50031738707987)) (node (lf 139101174472877) (lf 98416223846420) (lf 139101174472877) (lf 139101174472877)) (node (lf 1843297) (lf 882782501369053196) (lf 1843297) (lf 1843297)) (lf 70926620958785)) (node (node (lf 15100813465) (lf 1117019164512288870) (lf 15100813465) (lf 15100813465)) (node (lf 1630279) (lf 114354578415664) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 7674728324857902694426) (lf 15504023721) (lf 15504023721)) (lf 3195179))) (node (node (node (lf 9740205152083657170948) (lf 3408231) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 129754989961356) (lf 1080962878159061044) (lf 129754989961356) (lf 129754989961356)) (node (lf 5839167571) (lf 8190984947447971807240) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 999913472794427440) (lf 811091) (lf 811091))) (node (node (lf 10182981059645284720658) (lf 1026927927625547800) (lf 10182981059645284720658) (lf 10182981059645284720658)) (node (lf 8120639541) (lf 806229005090111500) (lf 8120639541) (lf 8120639541)) (node (lf 1117015867118911640) (lf 6936642381429482881036) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 17114816747)) (node (node (lf 1269901) (lf 1116999922454822970) (lf 1269901) (lf 1269901)) (node (lf 17114341567) (lf 135800021843994) (lf 17114341567) (lf 17114341567)) (node (lf 15101206689) (lf 7674566191972782178324) (lf 15101206689) (lf 15101206689)) (lf 3383707)) (node (node (lf 29139809902627) (lf 94569275457576) (lf 29139809902627) (lf 29139809902627)) (node (lf 44535120453641) (lf 936852081955274803) (lf 44535120453641) (lf 44535120453641)) (node (lf 16711753897) (lf 738678308409212960) (lf 16711753897) (lf 16711753897)) (lf 3408183))))) (node (node (node (node (node (lf 155655) (lf 3391803) (lf 155655) (lf 155655)) (node (lf 10773348927599102173218) (lf 1008898685172187176) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512069) (lf 1112511166368432188) (lf 13490512069) (lf 13490512069)) (node (lf 1117024664419893416) (lf 999887084515098656) (lf 1117024664419893416) (lf 1117024664419893416))) (node (node (lf 110510650499205) (lf 3178861) (lf 110510650499205) (lf 110510650499205)) (node (lf 1360121175547961382) (lf 1008911881190768704) (lf 1360121175547961382) (lf 1360121175547961382)) (node (lf 14430150867) (lf 7231790284410349322248) (lf 14430150867) (lf 14430150867)) (node (lf 2007219) (lf 129750962896944) (lf 2007219) (lf 2007219))) (node (node (lf 117110136316053) (lf 878307491057238046) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 1112477078286237708) (lf 8120639529) (lf 8120639529)) (node (lf 6107586587) (lf 666609719254876172) (lf 6107586587) (lf 6107586587)) (lf 9372081034554964132026)) (node (node (lf 1319053) (lf 963877535526600768) (lf 1319053) (lf 1319053)) (node (lf 17114325167) (lf 87964353167392) (lf 17114325167) (lf 17114325167)) (node (lf 6913024035) (lf 846758097833033748) (lf 6913024035) (lf 6913024035)) (lf 3293449))) (node (node (node (lf 1089541) (lf 3342661) (lf 1089541) (lf 1089541)) (node (lf 6912548903) (lf 1080962876280012852) (lf 6912548903) (lf 6912548903)) (node (lf 647235) (lf 1062957276212330564) (lf 647235) (lf 647235)) (node (lf 1639371844329750628) (lf 891800695740088352) (lf 1639371844329750628) (lf 1639371844329750628))) (node (node (lf 17985282052) (lf 3375481) (lf 17985282052) (lf 17985282052)) (node (lf 1482931) (lf 8855301948771138011194) (lf 1482931) (lf 1482931)) (node (lf 1745093) (lf 7305631303900850290696) (lf 1745093) (lf 1745093)) (node (lf 7852564565) (lf 7674737355146901635140) (lf 7852564565) (lf 7852564565))) (node (node (lf 1253401) (lf 1035935127954047016) (lf 1253401) (lf 1253401)) (node (lf 4228341787) (lf 936847138179645452) (lf 4228341787) (lf 4228341787)) (node (lf 1843413) (lf 8707583855704349605900) (lf 1843413) (lf 1843413)) (lf 1139548161054703804)) (node (node (lf 122608365609119) (lf 1144024269602144328) (lf 122608365609119) (lf 122608365609119)) (node (lf 106115691421857) (lf 1062947929088426016) (lf 106115691421857) (lf 106115691421857)) (node (lf 13134604257418382180388) (lf 7674737328758622568468) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3490073))) (node (node (node (lf 11074117765) (lf 3260753) (lf 11074117765) (lf 11074117765)) (node (lf 31339370061833) (lf 1144024266179592264) (lf 31339370061833) (lf 31339370061833)) (node (lf 1679557) (lf 108863664685126) (lf 1679557) (lf 1679557)) (node (lf 17114734827) (lf 7305793448880598712356) (lf 17114734827) (lf 17114734827))) (node (node (lf 10805715085) (lf 3211649) (lf 10805715085) (lf 10805715085)) (node (lf 134702322458773) (lf 666607519627640840) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038103) (lf 999873890375565320) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 8707863116264642429008) (lf 1040503) (lf 1040503))) (node (node (lf 88520954912905) (lf 139651064365182) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465914) (lf 135799618535444) (lf 1423205656265465914) (lf 1423205656265465914)) (node (lf 105784551419033653416149022) (lf 76974404272140) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70927023743073)) (node (node (lf 10805829785) (lf 1035951072684589152) (lf 10805829785) (lf 10805829785)) (node (lf 55531042054213) (lf 98417297588260) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892455) (lf 7674584209669826576410) (lf 1892455) (lf 1892455)) (lf 3195173))) (node (node (node (lf 1630343) (lf 3211615) (lf 1630343) (lf 1630343)) (node (lf 163831125229602) (lf 864785697729937448) (lf 163831125229602) (lf 163831125229602)) (node (lf 1513271053890756686) (lf 129750962987116) (lf 1513271053890756686) (lf 1513271053890756686)) (node (lf 62129722499121) (lf 999902477677985840) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10134659219) (lf 126456924602470) (lf 10134659219) (lf 10134659219)) (node (lf 1466535) (lf 1112503466297262088) (lf 1466535) (lf 1466535)) (node (lf 16711852233) (lf 8707754990291166740488) (lf 16711852233) (lf 16711852233)) (lf 8523849851)) (node (node (lf 10404369013426501148690) (lf 1035935128759353396) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 16980091053) (lf 135800021188634) (lf 16980091053) (lf 16980091053)) (node (lf 1585320401457250336) (lf 8191291194421656813580) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3162371)) (node (node (lf 123708011454617) (lf 1144046259834699888) (lf 123708011454617) (lf 123708011454617)) (node (lf 98530627489893313900199942) (lf 129754385449008) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711999657) (lf 8707755000186771390490) (lf 16711999657) (lf 16711999657)) (lf 3457327)))) (node (node (node (node (lf 9518817198302440767492) (lf 3195197) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 99517413531813) (lf 102266125287482) (lf 99517413531813) (lf 99517413531813)) (node (lf 13490512009) (lf 103366106546236) (lf 13490512009) (lf 13490512009)) (node (lf 8255283307) (lf 7305757417884556427296) (lf 8255283307) (lf 8255283307))) (node (node (lf 110512261177481) (lf 3309933) (lf 110512261177481) (lf 110512261177481)) (node (lf 62125695688745) (lf 1135012670757371968) (lf 62125695688745) (lf 62125695688745)) (node (lf 1744981) (lf 5903651732698609958920) (lf 1744981) (lf 1744981)) (node (lf 2056371) (lf 8707746011679214305340) (lf 2056371) (lf 2056371))) (node (node (lf 2080579607) (lf 1116999920575774750) (lf 2080579607) (lf 2080579607)) (node (lf 12416622745) (lf 1112479277309526028) (lf 12416622745) (lf 12416622745)) (node (lf 1794259) (lf 7231817308207136849932) (lf 1794259) (lf 1794259)) (lf 70926889558077)) (node (node (lf 1548437) (lf 1080971125838446656) (lf 1548437) (lf 1548437)) (node (lf 35738356260897) (lf 846775146974248992) (lf 35738356260897) (lf 35738356260897)) (node (lf 1876069) (lf 999880487445331988) (lf 1876069) (lf 1876069)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3342663) (lf 4630585349) (lf 4630585349)) (node (lf 15503532199) (lf 1080966174814896186) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 107764153057348) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 132507057873069) (lf 8707863089876363362336) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 13758734477) (lf 3473785) (lf 13758734477) (lf 13758734477)) (node (lf 1482805) (lf 9150666030031676768320) (lf 1482805) (lf 1482805)) (node (lf 14295802005) (lf 720650715760164872) (lf 14295802005) (lf 14295802005)) (node (lf 16712114405) (lf 8191291225207982391364) (lf 16712114405) (lf 16712114405))) (node (node (lf 18143619751945) (lf 1144021519011135528) (lf 18143619751945) (lf 18143619751945)) (node (lf 138001394393243) (lf 1112511163147206668) (lf 138001394393243) (lf 138001394393243)) (node (lf 1745101) (lf 7231862344203410636812) (lf 1745101) (lf 1745101)) (lf 69827243532351)) (node (node (lf 14966579351) (lf 1035944475614822484) (lf 14966579351) (lf 14966579351)) (node (lf 869299194305118368) (lf 98417296932900) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 130307497681093) (lf 8191291198819703324692) (lf 130307497681093) (lf 130307497681093)) (lf 3244315))) (node (node (node (lf 13221798021) (lf 3391829) (lf 13221798021) (lf 13221798021)) (node (lf 10920724719606218145800) (lf 1080990364070707302) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 1679501) (lf 1062963868517138483) (lf 1679501) (lf 1679501)) (node (lf 17114734767) (lf 882795695508586532) (lf 17114734767) (lf 17114734767))) (node (node (lf 14027071633) (lf 92368640958504) (lf 14027071633) (lf 14027071633)) (node (lf 9002839869819446395028) (lf 806234502379896840) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 14430150857) (lf 7305757404690416893960) (lf 14430150857) (lf 14430150857)) (lf 2089207)) (node (node (lf 101715631349897) (lf 963877534318641198) (lf 101715631349897) (lf 101715631349897)) (node (lf 106115557187757) (lf 1112497969544347668) (lf 106115557187757) (lf 106115557187757)) (node (lf 122610245099679) (lf 8191201122429109239820) (lf 122610245099679) (lf 122610245099679)) (lf 70926889590881)) (node (node (lf 88521357598865) (lf 1144037463741677664) (lf 88521357598865) (lf 88521357598865)) (node (lf 11953940559313576148996) (lf 135802302988336) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 1892579) (lf 1062934181702926362) (lf 1892579) (lf 1892579)) (lf 3326245))) (node (node (node (lf 40133852209159) (lf 3514795) (lf 40133852209159) (lf 40133852209159)) (node (lf 103915460010125) (lf 8855247895680004816936) (lf 103915460010125) (lf 103915460010125)) (node (lf 132505178546321) (lf 5903588682303826657288) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175177937) (lf 999906875724562480) (lf 16175177937) (lf 16175177937))) (node (node (lf 1220629) (lf 139651064135806) (lf 1220629) (lf 1220629)) (node (lf 2023615) (lf 1062924286836965384) (lf 2023615) (lf 2023615)) (node (lf 16711950489) (lf 936823497874341896) (lf 16711950489) (lf 16711950489)) (lf 8255266875)) (node (node (lf 10805797005) (lf 1144021519816441908) (lf 10805797005) (lf 10805797005)) (node (lf 4228341807) (lf 891811142845382682) (lf 4228341807) (lf 4228341807)) (node (lf 1843423) (lf 999876091680899084) (lf 1843423) (lf 1843423)) (lf 3260675)) (node (node (lf 303139) (lf 756688309945958424) (lf 303139) (lf 303139)) (node (lf 963880284776317062) (lf 8590909488) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 16175112361) (lf 936833393478991898) (lf 16175112361) (lf 16175112361)) (lf 3375413)))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855906) (lf 125355869470820) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455598217) (lf 1112497972765573188) (lf 114912455598217) (lf 114912455598217)) (node (lf 1941739) (lf 7305793446681575456800) (lf 1941739) (lf 1941739))) (node (node (lf 7379454313395251101828) (lf 3482023) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1369155862660497448) (lf 1035937877001551944) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1531270608053633044) (lf 7305604282303086018568) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 2007157) (lf 8707755018878469062716) (lf 2007157) (lf 2007157))) (node (node (lf 84023517438318590189256710) (lf 878297596123529256) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16711688377) (lf 135799081664524) (lf 16711688377) (lf 16711688377)) (node (lf 16846151899) (lf 693631317019148300) (lf 16846151899) (lf 16846151899)) (lf 14020088513050675347516)) (node (node (lf 18144022454295) (lf 954873085252239432) (lf 18144022454295) (lf 18144022454295)) (node (lf 70922862583841) (lf 1112496870838009888) (lf 70922862583841) (lf 70922862583841)) (node (lf 64328745918533) (lf 7305757411287486660628) (lf 64328745918533) (lf 64328745918533)) (lf 3358995))) (node (node (node (lf 2483200005) (lf 3195211) (lf 2483200005) (lf 2483200005)) (node (lf 8486285992611741450374) (lf 1080969473349779520) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794243) (lf 936857586157355078) (lf 1794243) (lf 1794243)) (node (lf 132507057823917) (lf 936838887815643172) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11745353873) (lf 3219847) (lf 11745353873) (lf 11745353873)) (node (lf 64325524299797) (lf 135799081689100) (lf 64325524299797) (lf 64325524299797)) (node (lf 52232641470535) (lf 7305649318299359805448) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549845) (lf 999906878006476868) (lf 16980549845) (lf 16980549845))) (node (node (lf 10330320810210796666888) (lf 107215270019136) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1126003273486450842) (lf 1112518859728715788) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1826911) (lf 8707601870102859120652) (lf 1826911) (lf 1826911)) (lf 1148555360443547838)) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 1597507) (lf 891811143516471332) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 6051252716781923729434) (lf 15906676901) (lf 15906676901)) (lf 3440927))) (node (node (node (lf 4764803079) (lf 3359063) (lf 4764803079) (lf 4764803079)) (node (lf 11342766217) (lf 900814493675225112) (lf 11342766217) (lf 11342766217)) (node (lf 6375989319) (lf 114357799878707) (lf 6375989319) (lf 6375989319)) (node (lf 139654084772070) (lf 891802894763343908) (lf 139654084772070) (lf 139654084772070))) (node (node (lf 114909770817673) (lf 107214464483380) (lf 114909770817673) (lf 114909770817673)) (node (lf 319511) (lf 846775145363636232) (lf 319511) (lf 319511)) (node (lf 16711950551) (lf 846751505326768136) (lf 16711950551) (lf 16711950551)) (lf 1693423836756623476)) (node (node (lf 6789122479188201341064) (lf 1116999921649516590) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953559221) (lf 1112503467102568468) (lf 12953559221) (lf 12953559221)) (node (lf 1144037465621479582) (lf 7674728317161321299980) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 70926889394241)) (node (node (lf 123708011454623) (lf 1135032463510175844) (lf 123708011454623) (lf 123708011454623)) (node (lf 8412634141899923931268) (lf 135802839924784) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16175128805) (lf 7674692296060883664922) (lf 16175128805) (lf 16175128805)) (lf 3506473))) (node (node (node (lf 9740205152082650513412) (lf 3506533) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 103365704188044) (lf 864790096044884020) (lf 103365704188044) (lf 103365704188044)) (node (lf 1080978823225868432) (lf 7231754255613330292744) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 958563) (lf 999907975236206640) (lf 958563) (lf 958563))) (node (node (lf 46732801155093) (lf 900827138058944536) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362543157) (lf 806225706555179020) (lf 4362543157) (lf 4362543157)) (node (lf 1117015867253227672) (lf 5903624713299868942348) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 16980599019)) (node (node (lf 12684845205) (lf 1008913531397734458) (lf 12684845205) (lf 12684845205)) (node (lf 12953575611) (lf 1112503467505221658) (lf 12953575611) (lf 12953575611)) (node (lf 15101321377) (lf 7674539170375017906196) (lf 15101321377) (lf 15101321377)) (lf 3416479)) (node (node (lf 11208532131) (lf 94568604368926) (lf 11208532131) (lf 11208532131)) (node (lf 1646665) (lf 1112496872717058108) (lf 1646665) (lf 1646665)) (node (lf 16712081609) (lf 7305649331493499338784) (lf 16712081609) (lf 16712081609)) (lf 3506485)))) (node (node (node (node (lf 1335443) (lf 3195205) (lf 1335443) (lf 1335443)) (node (lf 8412526040113757855876) (lf 837768496401563700) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712329) (lf 1112503470323793988) (lf 1712329) (lf 1712329)) (node (lf 2056427) (lf 882793496485330976) (lf 2056427) (lf 2056427))) (node (node (lf 1155085) (lf 3473779) (lf 1155085) (lf 1155085)) (node (lf 434227) (lf 9150422825756193669166) (lf 434227) (lf 434227)) (node (lf 1745107) (lf 6051252706886319079432) (lf 1745107) (lf 1745107)) (node (lf 8121131061) (lf 936852085176664124) (lf 8121131061) (lf 8121131061))) (node (node (lf 14429642899) (lf 954870334661230632) (lf 14429642899) (lf 14429642899)) (node (lf 34638710399003) (lf 1112496869495832588) (lf 34638710399003) (lf 34638710399003)) (node (lf 16980336853) (lf 7231844329804901122060) (lf 16980336853) (lf 16980336853)) (lf 16980549869)) (node (node (lf 10805829787) (lf 1035937878545055816) (lf 10805829787) (lf 10805829787)) (node (lf 70922862567457) (lf 1112497970349654048) (lf 70922862567457) (lf 70922862567457)) (node (lf 13134604257418382426180) (lf 7305793440084505690132) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3277079))) (node (node (node (lf 10000343173) (lf 3342667) (lf 10000343173) (lf 10000343173)) (node (lf 26940786663433) (lf 1008916277358231624) (lf 26940786663433) (lf 26940786663433)) (node (lf 14027432133) (lf 1062958370958917683) (lf 14027432133) (lf 14027432133)) (node (lf 9298240007368016167116) (lf 7305757420083579682852) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11678122118) (lf 3416479) (lf 11678122118) (lf 11678122118)) (node (lf 103916265447589) (lf 630578722608611336) (lf 103916265447589) (lf 103916265447589)) (node (lf 12618104422856248573974) (lf 846751500763267080) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 16443416757) (lf 936857582734803014) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345582600) (lf 125357413204068) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 68723570860085) (lf 806232304161914900) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332689936415) (lf 891789696731316236) (lf 53332689936415) (lf 53332689936415)) (lf 70927023841345)) (node (node (lf 1297089471455674392) (lf 1117010368419266646) (lf 1297089471455674392) (lf 1297089471455674392)) (node (lf 1630403) (lf 936838890433151012) (lf 1630403) (lf 1630403)) (node (lf 134706081079493) (lf 7674566195271317061658) (lf 134706081079493) (lf 134706081079493)) (lf 3277089))) (node (node (node (lf 11208302727) (lf 3490135) (lf 11208302727) (lf 11208302727)) (node (lf 12416524425) (lf 864785697058848798) (lf 12416524425) (lf 12416524425)) (node (lf 62128917192777) (lf 1062971569863491678) (lf 62128917192777) (lf 62128917192777)) (node (lf 139653682086062) (lf 1062939680603734052) (lf 139653682086062) (lf 139653682086062))) (node (node (lf 5570207763) (lf 116561319952468) (lf 5570207763) (lf 5570207763)) (node (lf 1515687) (lf 891787497708085256) (lf 1515687) (lf 1515687)) (node (lf 16711868569) (lf 8707745983091911983112) (lf 16711868569) (lf 16711868569)) (lf 2040053)) (node (node (lf 1270046982769172498) (lf 900827139937992756) (lf 1270046982769172498) (lf 1270046982769172498)) (node (lf 16980123837) (lf 806232304564568090) (lf 16980123837) (lf 16980123837)) (node (lf 70925010329681) (lf 7674737324360576057356) (lf 70925010329681) (lf 70925010329681)) (lf 70926084087873)) (node (node (lf 12953329809) (lf 1135033563021803622) (lf 12953329809) (lf 12953329809)) (node (lf 56630151028807) (lf 114361222430768) (lf 56630151028807) (lf 56630151028807)) (node (lf 16712081639) (lf 8707745992987516633114) (lf 16712081639) (lf 16712081639)) (lf 3260715))) (node (node (node (lf 84122371432583) (lf 3424615) (lf 84122371432583) (lf 84122371432583)) (node (lf 1062952877763625100) (lf 864793394579767354) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 6107603027) (lf 8707493781512778776584) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1062963868517138480) (lf 679987) (lf 679987))) (node (node (lf 10182981059645083369476) (lf 1080971123154092056) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362543145) (lf 1112473779751305228) (lf 4362543145) (lf 4362543145)) (node (lf 1794139) (lf 7231790286609372577804) (lf 1794139) (lf 1794139)) (lf 17114816731)) (node (node (lf 1548443) (lf 1135014320964337722) (lf 1548443) (lf 1548443)) (node (lf 12819325103) (lf 738678303241830432) (lf 12819325103) (lf 12819325103)) (node (lf 15101206689) (lf 7231862348601457147924) (lf 15101206689) (lf 15101206689)) (lf 3178761)) (node (node (lf 55528088969251) (lf 810740301567524904) (lf 55528088969251) (lf 55528088969251)) (node (lf 44535120437257) (lf 936852088599216188) (lf 44535120437257) (lf 44535120437257)) (node (lf 1117024664420122824) (lf 846764694902800416) (lf 1117024664420122824) (lf 1117024664420122824)) (lf 3424567))))))
set_option maxRecDepth 524288 in
private def p37514 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xa0406080c300220074463884308aa113c80f846907ee0ffc810856f1e6e3aa2810c0ab150d407e2ae85651c462e6c5cf850d087a155c2aa861f0c3a1ca4380865109821d8455886950daa1ad4300501d8b7a0f5a801c42b015a18a444788690f26222445b87eb08b24074801900d014a31e2806c05d019602f2801d00d00ba400c061501d885602b4314888d1126204444488b70fd640646a5839d05360a6411c8243050234c4061901b8022006c80a501980523fe2806c0d90182400e1408299073a0e8c70740ad9d2e0e7480b81871d2e0e7480b900d08aa3b041d88e250aca28cc4c48a87015a143480150179d2e358c80888b70fd60a6414d82810472030c008801b00ba339c0148243014639543c98869102640561a582af202709f410a50119ac6403e3c680a4a01b11542b78ec0a01714b4804ca8f015628ea803c42b0c523b02802c42b0c523892801c5570e022aaa800c78d111210ac3148ce71ac63ffe01480a29ffb3f144244ffb8ade155a7fcc42b1fb53fde36986cf0ab53fd62198ff38da61b3c2a94ff184b20262776c4311dd93fae7f5843100ce3bb27f7c2af04353fae226845308aa117422d842b0aba10cc2238eab1d523ab42b2844f1c2e35540d285570aaa1cd42638feb017a030c06582811cd6336401480a30f2621a444787ed0c521d5c14c4feb982a305c008801b00a201740328cd905e639ac01480a30f261e3443488b7111e1e04314862700ee1c442c7823904863a247f58e469fdb00a403b4feb857e086a7f4c28104d53f9e0d281ad1b793f967dd80dd1f113f8e44987b09fc302943c58fdf916a1eac3dbc32102c50676161821a8227058c0b281130f6e06727eec40d1e353e3e443888f116a21a43d587931f1d3f6e7e980a29fb318a4770cee101493f5e2188fd5855a0aac0124fd39dc218a27e8c24304093f3e434888f0c513f367dc80c29f97174420383f09ddb10347764fc9824e06ec04c8fc784720a6a7e2c8690fd93f0e0d285549f8300d47c34fbf84be052404c4fbd809a111c25983d49f7700c40504fb98342068c1794fb7844e3b3a7dac031014e3b843134fb390d2223a380c64708790e0e36783830e011cde36787369f630a9c081830f05990cc615483309f5f07bc76f42378ba608da7d6c66d0c7d20fe41f842e9f57207c4214fa9806a3e9e05184631f4b1e5440b884a86630e041984f15862e3c527d1c41f08e93e86051878f00ee3e7e45287829f3b22dc4444f9b8956064a7ccc37d062e0eca196c2a106593e5e0f183b09f2b077c1d84f9381ba05827c8cf8501453e3e050800302c1207e45b881e9f1b19c42394f8b8f1602827c4c1611dc61e2a7c3c0a1079a3e163ca8817104d206640c881b11813db607b82ba8dbb1b1436e47f188fa3db23bbc7770fe20aea7c1c5a90d293e0608a847d09793dfe7a982ba9efb1fdc3bcc77910a612527bdc5e70cad3de620f84729eef054404a4f55853e1a7c7aa4f75898a15527b9c49f0d293d5636282fd1ea93dc61c386589edf1ad47ab4f6586263c561be83ac90af1b1434e8edb0db61fe67b288568f6f0b6478a87b68ef71dec3fc42bb853e0aea7b6c777109e12627b5c8bf109d3da66908d1f07f2348a7b3c2a706b20c2c35c82cc9ecb230c4534f5d8d8a3d923fdc3070d8a3d723eac8970fa91df616c87fb0efa3d9645386da9ec7086c13b48ab915a22aa7b0c7a711610b4615382d09ebf1bd43934f5d849e1b6c7adc7d5112e22ba7acc2a706160b327abc6350e4d3d5636d82b91ea73d144544f5188fa1de442984989e9f06fc3c688b70f753d361be83b29e972174440c89711013d2645f87a291331df444c86809e8f3c9c3d04f45917e1fc2380c7010e6d3d0e3be87fb05b121ee461887a9ddf0b6477787a09e831f5444b87a49e7f10940a880989e7b0fe45704f3b842a171279cc57908e51e9e3bc87a69e6f129c1ea4f3585521b3c38086949e6711f424a42cb854e0b2a167c2a7059d3cc6162821a9e5f052c04c4f2d884a0262795c87b11861f42794c6110c513c9e46188569e4b31ec63b83f918f13c8e1e68f21904603ea78fc1f7046d208e411879d91261e72164c2a705910ed6154833087630ed416e83b09e3b0df439b4f1b898a0fba78cc27308a2011c0584f17911620864528820897f1b2c25f4ed580923b523f2c28705b21f9478ac8ad0ffd0fc61df83f09e27012422580b08fcf225c3f34f118066028c14b8f0f8f1a22dc3f5422f817a02fc04b809502460e1418c822e9e1b22d43ed476d81461e3c3b68821079d3c2e1dc859b079d3c261dc859b00760f3a3b9c7730fc13c1e30b843c9e0b00ec1dc83cf04163c0e41287cd90d21f32780c8b70fb93bfe28c843c9dbf00cc76f80a288ef19c423b4efd8076090c1fd8efb80ae01da77cc31507653bde25d868110b23bd645f889a905322d44144ef38c22189a778c2d90fde3bbe46187fa9ddb17441f84eeb8fb622d43c54ee984ba025a773c4430cde11da772c3890dea3b62771c8b50f553b8644788690f253b7e1048edd8f1e1f2645287c890db21bc4364edb88fa12ea76cc6cf0a9a1cda117c6d1045e0bca76bc3830e020cd276ac44b07ad3b4e2c085a09da302ac13f4ab38d921b2c5594a9f86d60db454f43a585ee0cec1d24ecf8b02172236bc6c50dad296617b830114b1) (ReplayFast.packedGroup 6 0x9f450c454588561fcc3df8e951d2e383c3148889116e1eec4638e990746158c3b1854503811efe05687c10fe610ac3df839b0fba06547ef90071b5222dc4448629200936a606487bb0fd606f40e08299050202fc02e8da90ac605f46f44da999ca379409781751b51401e3e087f30f7e1f740ca839b085610a455390070c52405c0e087bb116e1eb40b080dd031a36aa7efc42b1d7a18a4553817d1bc51f763df839b015a1f042158fdf0192030414082990fd622dc44487dd0c5240ac802c17d1bcd3f7e818842b1d7a18a4444888d116e224c3f5881105320a6c1a582810472090c15780c101863944770c011003602ac10a47bf815a1f047109005110e222445a88b70f561fac77081950f7e05f46de4ee1819203041408ee08f8302b421587c11d2e352c74990191ff218a46678005110e017406688b5017e1f6c462c28104d11f063f9842b0f820e6c7c781951fbe231480890070c52358c052878d116e1eec80b81c0a0230e6c44488b70f761fac0de829905024044800c05d017d3f7e0568fdf0fe61f041cd8f8f032a10ac46280cd200222dc3dd81bd038240448038629202f158c7625011911e21a43c980a51a2231e409781791a013f7e2158ebd1fb2357a7c7c42b202222dc3f5829905360a040618011003601747ef8239111a223c449886910221e4c0528c790486405469848c58f821fcc2158159202e06547c78d63118a18a280bc39b085623147efc629202d231644788690f2602946b0819b154d1fce3f980ad118a3a4c0648e97085618a444388b50fb63f7c6ea81ad0a3202f40608019050205b418e826a9fbf10ac4628e970c52222445b87eb110e22d43d587f3015a3a4c0648e0f08523a641d18299050206340608d97032a3e4a462c7f3015a10ac4628195036206b47ef839b2066379c6f186290192111444488b70f7607042ae8fa2a0670e6c056842b154e18a475e80c9076a3f9e19083b114553f7e7ef88c58fe63f9c1cd80ad08562314819862918823af46f380c9088a146405e80c1003200740b6843d06fe1c0c19950339112223445b88930fd6204414c834705020c7406080c3019200646f1851902d940c6812842b19c6339c0648629018240cc44448c5885623143148ebd0192030414082990fd622dc40787fe9fcf1fcc0568e21200a032444480c1116e0a043f58ee185320e7471347f388561fcc74b8fd91a951fce056842b08521f041cd87f3032a06b47c78d5f1a22358c31488871112223445a88b711261eac3dd87eb102205840de829905360d2c06d80dd05020abc6808ee11fce31e2770c12704863b846984f8f8f820e6c056842b085202943c9878b0f1a21a445a88b7111e1fb440987ab0f7618a414c829b069606f475e8de705020abc0b08fe501b636ac7c78ce71fcf017406680be9f1f049c1218e551dc3012c7c747f38f820e6c21590111dc222dc3f582990502030c00c87f31a22358c28c816d0c520c747e7c88d068e224c40847f3a02222dc3f582990502030c02e842b014a1fcc3c98fcf19cd3b862159011116e1fac3e0839b05320a04061805d1dc231e47ec8ce69dc310ac3f98d630c522316446889310221ffe19083468fe7406480b47c1a00a3b846904325902e1e52056c0ad032a115419281a5033e3a548038aa71bc91efe21487b6864b02b40ca842b064a3a5c7078629111222dc3dd8e990aca1cc61d181c0864b11541928e23200e0e6c444888f116e21a43f5879305320a043988ce500ba02fc06280a51ac11cc619284551c46401c1cd8889116e1eec76080ad032a40646b081bd025e06346d44325815a06540d687f31fce0e6c21583251bce37a43148565111a070433ac8930f7d0c962158429064a1ffc3144325873611542148ec5188630fc2b281c10f761f0445b88690f5a203c3f688c902c605841a5829905361d8c18f832501ba0384112824704861cc446286749fcf02b47efc195085240143ff8fe68fe702b40ca81ad0fe60e6c7ef90310856379c64b862900ba031444480bf206722dc14087eb053140c61cd842b154e18a4673805d018a02fc817c28120560a643ed902d916a1fa27efc39b015a06542158fdf1a223f646f34fdf885610a455386291ac6339c7f280a51b561e4c3c5878d007e21a445a88b710261eac3dd834b02c206f415780db024e3e3e255810a954f10a43ffcfdf110d1fce0568195085240146538fe7110e017445a87db205602fc0628f8f1a4119d63ff87f305b219d415e40ad815a3a640568aa7201a33a455380ad2059231645688c4a05b061c811cec520323592553c0ad08aa3b0c816839b015a408c215844f0a1a3b141d88629111222dc3f582990502030c00c801d087a187c7fd8c470e6a1c041998aa702da0c846f4502d815a389a815c42b050240a6190826aa04f14342ab502388b2389c1cd9011116e1fac14c8281203f0304061805d01b1404621588890c524042801c6b70e4d02b6801842b015a18a444488b70fd6407c8128ccf073a0a6414080c1018e0ec4811502580ba031405e50238fd60e7414c828101820314653856508aa3394810c56f2041407e8018187200610ac0568629111222dc42187eb203e383c2b283a308d20a6c1fb83ff04863a2471f901d877a112c024901ca03f0ec421580ad0c52222445b90030fd60e7414d82990472)) (q (ReplayFast.packedGroup 6 0x1fb414c8281203e06540d68fe11bd940e61cd8453085640e40ca81ad209a1c44314888d111e224c43488110f2602943ff8d12a09b35ac7f08deea0730e6c80f90390aad40b62158e2b1c5a348c7ecc7111fb13f862148fe09dc30e6c8128ceb05320a6c1408239048603040618ee11cb13e1e1cd829905021efc1a381bd064235dc0978c989e4702ac5454dd588ae114c0528d668f6f40b43d546e18072109c09783fb1e4502b605687dd0dc102b637085790f6e383c05687090dc2375474a8e9907620e8c2b186711555375622084270ae2143429a848f1f0e03240c6817d08ea365c6ea83f7209a06542a287ab116a20742538e8900720f327c3c5710882143429a8d4b20d215c4220850d20b23e1a835c01d087941a62538e88a0cf222445b88429c7f0a0414c46e18f6e3a4c22a8e950dc2061c2b78e0f1d320ec41d18565150e02ac51946e18f6e3a4c22a8e950ade1edc7498d4b08aa3a542868bf917f63a5c056870908563a6483381a5201a155c8118555199e1ccc01480a30f261e544348817111e1fb442586270b1e13042638aaf1d12166c1ff86e11c7e11a47c386470c9e192c3ab843101860a6c008801b00ca08e410d858d05870bcc1618694955f111c82d46e188aa3a5428681a50aaa1c2474c900d199e00a40518795102e212c26384c10f2621a43f685570e66408c5fc8bfb07fe11a47c387570e9e10d414c82810cb203042e785d303be1a5417986e1155d419e74c8e931c1e0ec41d1856520cb09f454347998f021e0e45b879880fb22943c1807b80fa000403d5063824e07aa82dc3bd20b614d2830c4b1094a40ba7c3c035084e14d42478f868f6f1edc2bc905d0f6d417e2538534a0bb11047c7505b89621294823505987ee3e3282bc031005631e23cdc8a50f35415601880391aa9414e06e8164a0a322ac435504f916a207242dc8ad10b541362678554a097030c00c816d06670aa4199503d80ba033405e47b7815a1edc81e5049825e1514822c1bd20431eac45a87b88f7f017406280be8f6f1efc0c38455015a1edc8224f9b80ba00f406280969bcf212c3e1c8170f851ede3df80ad08523e6c0ca81ad20421c447128de70aca3d243dd88b70f5a1eda810ce271bd20e6c810818d1b59411e817843ca04315143d588b50fd21ee414d81bd0472049c097902119d140be30f861d0d29408602e803d018a024a7cdc7bf02fa02b43df8f9b0e2238942b283b1073a379c817902101813e6e28683b11c4e0e6c227817d188e37a481780c10186007421e861f066e0c840558a7e9e930e6c0e047bf815a3d243df8f9b208e40f27cdc7090a1a15cc29a818302e6123c21490490e22358c6d58de7014a00c406e878b0f1e22d445287ab0f363e6a824c1a5201a10a46b28ce9014a00a43c5878f116a22943d5879b1b5a37a406e8f9b82ca0cfc07f47bf815a41247a480ad207a15cc2198f9b034a03042ab864f0f7d3e6e22384271f36358c75581a5019600d467380a31d8a0ffc3c98795073a21a440b87ed104e0a6414d83cf050208e4121858f018639547fac01100363fa27cdc0ad0e22032c6b280ad0e220694674842b014a1e4c434888f0fda189c2c78f9b05320a6c14082390486030c008801b1fd2395a7cdc42b014a1e4c434888f0c4e163c2b98433034a02b43888ff5088e0cf47cd80c30022006c03280632046311c75682f30b36395c12d8fe984fa08627cdc0a50f2621a43f0842b1fd13d2605690491e923e6c712839b20960364820504b9c4a358c056870900ba412a7cdcf49015a1c44826850d015a1c247138d65073602943c9878d10d222dc3f687bb05320a047cd80c0a09b02b43888f490e12036402e8e271aca412e1cd850d014a1e4c3c68869116e1fb43dd82990502030c7cdc195035a07042ae8f9b0a69412681e80ad208f1154822cec10e223b0a7a4cf49208a410c7125045815a1c447139043873641061d8903f84fa284281ecebd0e223afa81dc299038240de1408fc9832a030a7a4c4471e923f2475e84551d813f2606c805d08563f246af8e211d4e02941cd87930f1a21a445b888f0fda1eec31382990b360a0481b8e509f93017421584551c463584754839b014a1e4c3c68869116e223c3f687bb0c4e0a642cd8281206e394a7a4c0d900ba01b422380ad0852109c7e48ebd1c4a358c755839b014a1e4c3c5878d10d222d445b87ed0f561eec14c829b0502030c0ca81ad037a07040c98de7060a116c07781611f82038407186a3093204ec427cf49109d3f2606c80ad0e2214ac02e903b032a06b40c9803f1c4e0e6c6b280a50f261e3443488b70fda1eec7e4503b8866389c2ab80c3073640e61d8864f04fa2a2a81bc0c3008206547e4c1bd038210947e45035855e0872819c0dd01f140c62868f5f0aad40a6220857d08e9408e39a8556a02f11042be8fdea0231bec1995007887a40161e186949fbf108423a4f8f8ce23de2407c8b7101d379618a83aa9b53042c157820c954f10ac81447f38582042a3e0cf0d110d15162148f92815b02b40c38544815b151405687c11d2e352c74990191ff2033c6678027006a00c402e8e891b2e105c0a3c14701291f7606784410afa3e8a3e0c545085610a43e08195033e1f743148d631fc2379a3eec88f154e21a4688879301491f062a28f8f201a0e748118ce88f7f) (q (ReplayFast.packedGroup 6 0x155c7fb86610cca35ac62c8cef005202943ca878d102e22dc413882f0f02203480ac3bd088e2abc21e90310ca61adc35a80c300220f6a406c45319de015c25a84271d660f7e1fd83cf07d601dc2c785c70472180426d8602866b1f841ef83b12036114c544856f08a60e6c286880d0e120cd4546c195035a1f7e3ef866520551f7e6f78f230fbd0cd628690230aae40c439986870d5a05f40558335150e2a3453f87591e452036229880d01561d845438a918ea63b2a547c6651ad50f7e2b783de951338ac3328e2c87bf0ec481684530fc20f7c7158ecb07362a243a387530eb209f45478a91151a1ccc62dc6ad0e4d2a261cd906487bf0ec481684530a1a1f843328d6b1c5a02941cd87930f2a21a440b8813104e0f7c544834704fa24dc791843d035a155c329901e951335ac28684270e12188c62d85351d66123c01a83d087bf114c6b580a50f2621a440980d90a1a198421a84471d660f7c2c786230b360d2c72e82af20290f7e2298d6b1d6600d4052878d116e1eec3ca8817104e38b41d88427079e0f441fb83df091e2a240ca80b7037a196c093855109e92a262ab901f0caa09f4544502ba05637b2816c7e12037406c75e86691d89406e33286671d7d3cde1de8447083a010c79b50158082097413e821e9feb1e047f0c8b70f193f661e0843c9daf0ef402783d698b7143429a83bd096610f40c9861f035a155c81186532095315e1548ed6913726244ca87431321223e00c80bc8dff1bfc39b47dba09e1f6a444c6e309f921fe02e803f01251f8605685790fc120461cd87b08fdb0aa41c083348fc3417405647b1864228aa1ccc0ab11b5044e060864f0aad03861cd8298815b02b4229811301c23a741cc87ab830e3532295c5bd04350e6622984571d3606948068cd1203210ac052879310d2223c31386a10f1a22dc3c08795102e20bc384845308ae3a6c0d2900d19a200a402b8bfd1802300c5ff84270ae6143455785551d3e3a2c25a870b07f616447e083eb00ee089c767887d030622fc6cc889b09221a02089c0e1030e044a1c6c8ad10fd044e07080ad08ae114c0898195034a067c6f58fe11acd044e070900d015a114c0898c7b19da40342158fd919dd044e05680e10226114c22b838d1ace3b1c80c87111d910e3622984270ae614347fb838d18a235a401480a50f261e5443488170fda204c413829905360a0411c82430186396c008801b202a1c245578eb107f60f3c2c78fe8871b114c215838d203218a4444888d116e224c3f5881105320a6c14082390486030c80d8d32871b015c22984270e121c446b58c590052029455787930f1a3acc43488b707f61fb43c0876d00ee0a6477e858f04720a0472e8ff50185044e05680e1201a0e742298cef073a115c2298ec900ae0e341cc839d036a115c22984290ae614347fb8ecb1ad6316c62b8c59203200a40528709067a1e2c3c68aaf116a22dc75987ab0f020fec03b823f022605cc6f740e181c2113c056845708a614ac74d87b1035a375c0d781b1032a384474e8c0317fe10ac74f83a3031a36642a287ab0f6622d443488870fc2189c2c7904919a2017401e80c50f7e02c4140828904f20bcc12c8269012607b4187821a8f630384056852b08a6384422b8e9b0a1a113c74f83b1074615bc3d840e1815a114c2958d4d1d3a115c74d8429014a1e4c3c58869116a1eac8168195035a375c0b0816301c2038c2158e11014a1e4c434888f0c521bac31386a10e121e3445b87bb0fda2ff46008c0317fe143474f83a305320a6c0e081bd044a0dbc2ae830505b22abc3fe8e8b117e164481cc89b0d0140b62158e9d111e189c2c787e10fda407c140829704fa08e413481ed03de390410c80110082036405e502b86421f7e21487de9fa70594005826c9f0f03dc0de4f23864237ba6eac01b043120360558a8e8dab0e74716452b815a115c229842b0daa15742958dd51d923b1c7148711073a18a4444888d116e224c3dd87eb10222034770c195038137562b786d48a571574229902d073614ac6b48ee1014914ae229855d1baa40b41cd850d085614ac0ca81ad209a1c443148889116e1eec7a4452b8762407c13e8a8b126e1924295843c9bab115c2298e2907363754770c7930f1a21a445b87ed0f762ac614c81c1154f0a04463c195203d1b560568fd308ae114c21586d51d923b1c388839d0c522234449881108ae114c1a3832102fa37aa406c34b055e3b8236acfd30762114c36a8e2b0736114c286844f08521ec40ca81ad1bda1b8438483210fbf0d1c0b18ee310191b862298c5518a2113c29a905b031a123c7588db10a8a03743d986e110d233b43f0902b0f7d1ec62ab87b10c9e194c4c7843c8dab14347e9844f076210ac36a839b0ec218a4444888d116e224c3dd87eb10221f7c0ca81ad08a606347c347df9c7e1ec62ab80c1018600743808f228ec3113c22987090e2214d462e8c59031a05f4247905b1b6637bc75980dd0dc233bc81287bf032a0a042a287b1154e224c3ef46d59fa60ec4229842b1c5a1c441ce86291112223445b88930fd6231c40886d5035a1ffc6df46d58a1a113c2ab87290ec21b54286855705360a6411c82810186007421e87010ca22ac430086b520613f4e81c845708a610ac7648ec70e223f4c6ea503988a61434816839b207235a4052879310d2) (ReplayFast.packedGroup 6 0x3483f8e9300ce3bb430b83bf17fe300c21e85d10cda195c1fa86410c861bd42448f838b663e0a83fc029014e1e3c410800d07f60f3c2c786170cda113432048358b4221cc41a507d8ec210f283dc00d20f3112483bc5b5095941d605e806305e541ce22485c120b941c67f1842ea0db0ee402b83fb0eea209c1e644ad8c2e19b432044a1894212b434a506387ee3dda825c5b7043140e641483e8a02320a43bf500b8c8a14c41ed4fbf84ba024a3d5c00504d1003600687aa918b019c46280be9f6f16f47c0c049089e417276dc1ef04d10fb62e883ec9d9f01840124a918716418a531c6111001232683683ce8fc71e7c443458d8b1a09a23e0c1ef0b3609a43e086268b1b1f8c41f41f983f21632461c42509f9170e434887c8b6316c42e18694917f111c02684b307b516b62828fe48b1b16b42e7858c9033206438a48bd80ce030a45cc25d013122de2b99026801b3a740068a911cc922d603388ad8ba210341f848a58ba20fc2451c0671f95228603380bc801b060c6cc81731bae00c4053878b1dc600342a28195201a3a740c18d990062029c3c98fb3001a10ac3148fb50d421e2c77181731bae037421481650dd615141b881951cca02b43c7879b0ee63f1404f8cd100ce030c1408299052e08e417f8243047e39042c78bfd180209f4134821703da1614157821901fe03e4027812b1d161e542488680801b060c6cc81731bae0034451900c8acf0024134400d9d3a060c6cc8031014e1e4c3b98fb3064a05cc6eb809f036a2ff460088a11d26019c45180c3017a0a040f0827d0c22413c13481f50c5209ac350800d065620fc282850702b620e4531886d0acd228e0ca81a51fca141474d48a199a2060c6cc803100ae029c3c581731bae03741dd876710521e4c7d9832517fa30040f78611209e07d4314883f0d4213fc28286e90a0e3a6c41a81a50ae621cc2aa85a5096a0fec1f3422f80ba08ba3b6c0350ed9227e229900a813b114c04e489d8772412a44bc03f1f7d224e3658f8090eb1b247db486f8d923b3a2e5c6c90b95173636485cc8b931b242e443cd87720f321e8c3b907a10f2e1dc83ca879f0ee41e744bb8d9612ea41bc6cb1db51b6636286d88db71b1436d44bd8d9612f21f2c3bb07c90fae1dd83ea87d30eec1f442b9853e0ae215ec29f05790f9e1dd83e6874b0dac1d2481b855240423ecc81b0fb11ea640d87a8902f22b441b4775902e1dd240ac81710291f8e40b87e28f9f205c3e747b5902e1ed2400c8b710011da645b87688f8f22dc3e3450b90de142a42fc86f10bd214e4378852906721bc4194873912e21d2434c8bf2071219645f88bc90c722fc4394807917e201a072c8c301c91bce43486f2907b21a4464481390d2204a08bc893022d1dae452876a905b2294416479f916a1e7a3b3c8b50ecd20ee45a88648de722e4379468191461a0241cc8a10d0120de44e8680906b227c340450b90c6142a217c83b085d200e41c842e900320dc21747fd907a10ba3cfc835085d0b6640182d88f2f200416c476f8ffa0b6208bc79f022d03963cb80e4801f1dbc00747698ed2003a3bac775001d1dc63b8800e8ed71dac00747678ece003a837c04307ad3c763678f1c87eb0efc1fa43ed877e0fb252cc30314b10cde1548336891b0f0424643d5877a0f52076c2ad01d90b3615382cc87e70efc1f943ef877e0fba2c6c3c30b190f4e1de83d287b70ef41ed43d9877a0f621ebc3bd07ad132e36984ca89630ef42584fbd877a3ef2559c6c515653b561de8ed49f1300a406e8f89014d41b640f87808963013c22384b10b860f6a3b0c5110ec141a61df84051f7941962d585b90d2941761de84a707b5416e2868fc38ae63f0a0fec1fd01f1413e3088fb48f1b22dc3c6504d80960862825c0350b361db23c6c0350f1a028a824c3bb07ce01d425a81270af6410625384f4a07f1194818c843201f22dc807502d8e1213fc29a4f2b9e56092278bcf170c4d40ae1fc901b806a40567fd8464a01700a48054789902e1e22805c09d1ff7210c791cfe1014102761fe84648137026c008809c9deb1ad439347e1877a111c253804f07a90cd602b8fec815f1f8405783351d3a2a463328e9e951b0b643408ef50ff90cd63f084530cce3a5a057c7e1015e0cd480d84571d8e19947644a8984b60bca10fc27d042f087c00a8216901b019414480be8fbf06a417947618a1e1a52370c00b02c90cd622984550cce3b02057c0af034a0cd406080bd003a14340c385730aae09f4329843d0a66287419a80af034a1f8480d8453030e09f42b9900d101a2a4450a40af8fc2406c2298335015e1b84544839b07621d840be90408ec30e6c2868a1104fa402c2ab81950fbd1b862298a8907362a3480a40af8fc2406c2298a8907620cd428686e1015e06b47fd40af88a614341cd8a1111b628f413e80af087a1cec30f8c591e460cdc51546e188a61434544839b076240540ca81ad0a9a40fc38484530ec21b846f650158a1a030405e8653003a10f42279040905f109404a480584be0bca3d6c26b0ee61eca3cac2d910362012213c8b70f590f7e00f810a866b1f84330850d066a069406380cb0ae63fdc2ab85552036114c4068c511ad233b405280290f2a1e3440b88b7104e20bc3c0901508a633b402b84b5084e0f7c758480d8fc2406c229850d0aaa)))) (q (q (ReplayFast.packedGroup 6 0x360068199204a031402e803d17fa04644174bfd833240943df8385018a017401e8bff180610944028096801b00345fe801119a2404c74583f707f642ca006c19921a206645fe80471c8200347088d9919a204bc7498e9b10ca1ebc7cf909500f53a4e8648e9317fa004460050c9833200347088d9919a2404c745803900ae42d4868878119a2015c0cc8bfd008e39046cc90131d1600e41dc8fdd81ba07bc3b44bfd916a2ff2732c3f711491946286843d0a1a13142b783f50ca2154a6ebc06718030efc7ee4bfd833205f474990eb1d3614340068e1120263a2c66883fb1b32015c01c90b50f0a19d43bf88290f02207c2138783033204bc1dc8dd701ba1da407d80f903da124c24882af0ade2ff41e7858f04023904732821d04e602ba5fecd991bae03748098e8b007200347088bfd18020fa41f38587096a15540ca81612192142434081ef21eb1dec15c50eb801a38448098e8b19a20fec6cc8057007242d43c0842703322194868c17d1bad219606e90de8e27219438945bf8b1e082a2d7c5af0b7e1a5284cc4a7080a0f52809c1991d3b012422584a708320f526a6c4111149066674e81790332375a0fbc56f0a6906660fb8d4d006602843c58ee30f261f340f781f71a9a066401f803300ba00347088bff1806052c21290130132225c06d80e704ae0bcc86f828b1d3606c480f5013807e052c25584250132042c11c82af04093a7687c90131b32144c0fb8d4d1cca07ec5ff8c0304ee434474e844d0cda185c320843d0c8616cc2d483c1213143460f7803301421e4c3b9859b0c223b7c827828f04d1404e8758e8a900b095c402500782aa051417946198e3218648034f2f889a4332411c823079907de0cc8e41008201748758e8b21ea43ec7978d4d0332390401a804100ba2ffc601825d0132049c0a28155212607da7f4c3c7131507de0cc825d0a2635346cc8fbb0f1e1e6c0208e9d03ee43f47f441f79d3a066412e80410b760b3486881f72025434600f90129fd33fa40fbcd4d17fe300c0f681f705e606ac86850fd803e036c10d82af01f143ee72090f521f20664020805d1e5f097479750f9801a064a87bc28905160bca87ac425033143ce0d790f183620bca877c4b507c943b614080bea1d73cdc0cc4da98a1a14d2250c12700e236a2192c3d507ae16ac250419999a2066419290e71d2543a60cd85aca1cf019c45250df833614140b043259a9a00a40068e1100ae0c941fd8e8b1f7a1f846cc8e41025e02843c78f9f00e642561218e6483fb07f43b3432580ae35348738e8b064a421c73243259a9a0c946eb80570052003470880a10f1e3e7c85a81791b310c966a68057077600a40068e1117fa30047e080a10f161e3c19288291f3e208419a90b500ea0f3c182812d0d4e425474e90df0b2211f486d90e10932115c426883f0c1e2262873cd4d005200347088fbd1b32422684490b48fe705343f950e587d20fac22b84baa1c70a2c80f50b980c6019417947df83561f7a0ccc19921714386283850909031264429883883333344870805707760fdc6a68029001a38445fe8c0108323a2c7e080a10f161e3c7718f9f104242d419a8075079e0c1409686a7212a165411e81ff0ece120424c884d113203947a1850903320ca40b1485190e62142870cd4d1d3a015c1dd83f7005200347088bfd180202843c5878f064a20a47cf8821216a0cd403a8305025a1064745889d1f820f3c353859121be11f486d849908ae213444c860f0a0620fa86fc3dd07ce0fac05790dd844e3cae7958874a1b711f425d84991ed6216286cc6b30dc60b2a86bc4af07a9408681081bea1ab006c10d50d39e861f4412750d182da0c74867c61104da3bac05250cd877e3c1a865c03f1e5d432609881bd05ee03e2863c06b05e5431606e80faa187111c25383d500222292860c3c3211942fe260848ca17b129c1ea50bb8b8222fa85cc40d1d2542de01a80a2a16b04bc03a50b3914a3a4a195c32706562a32858c5d10c0542be2ea83f2a15b12d424784f8a0df11248374fbf80823efa855c379075942a60d2900c9f0b032c4068fb92019186e0518f85079d186630d86190d29429e3b086950c3610f2849c66d0c2e424a852c58f079d428e1de84490879428611c8076a13b112484e509f803e086284ec5c11dad421612190850669413682682cca1373ffc7fa8feca1331c6434a5097833e030a84ac66d0c2e2ffc6018e41212716dc0fc908ca123015c014878b0f1e20a47cf882107d20cd41e783cd211f160411385c90d4e21f443185a0a11b113431f908b8e3e3f6638c87611fb21a52840d081014142267fa80a0a10f3bf4842cff51ffd420e7f08ffea1031e3c7cf8074a0e7013c839400d830e00340658d4d17fe300c406900d1f7206540e381a5033e3a6c6eb85051fca366412f887ea0df16d4837507f8ece3e2a83dc5b51f0100360c388b50019122620383d6801b12246688d4d005200345ff8c031d26015c30b907b1d160fec053878b0f1e20a47cf8821079a0f3c2c78277066a01d411c81270cda41fc32c86030c020a2c14486e309b61b7c7dc82f300c60494009801f01ce0b3410d507f824e123c2e383e907d6115c25a8e9b0aee13dc2f284f4a0f712240068617077a112421e8277009e170429083da9ddb02fc0e480c2891333446a6907b1d16) (ReplayFast.packedGroup 6 0x3a940448eb9077200bc08e87810efe3f843c18427230a36d452580a71ae214b40c380ab015205f47188df101ba219407c8ecd056a397c27b821d098a07b4762918180ae1d9a08ec239023a45e629684fc823b00bc1fb811d00ed292e017812f1c62031c525411d80ae1034762409180ae3b14003852d030605e47188df121be3b3426284f68113111c8bc88bf07b646041e98e5f1b6a009c02487930f1e0fdc15a8d710f9a3e7c7f68009040901f611c87230e3e1adc35a8127011233cc048811d1d72111c8c083d30f1e0fdc03e5189818e38c208ec12719e6461c3c286750f023f8401783191d4a02846b880c7023a0324765411d9c62049c743839b038a06f4296818d0ac206540ab8ecd023a12127c6c5791f19461e017823900f601cc1fb83ff07f601447658ec5088215e41f885e308e5024638f808919e6049c11c87230d6e1ad4356868301220fdc03d87811fc2460475c802f230546160c68a4aa3073a9405088119ae23a1c0c3817d1c620ec46f883371021460622383db004e0124525c0a71ae102460488a499d7228fe22383d2812302448bf8eca812333cc0178319024e08e41ff807b0f023e7c7f08845012213cc08e8a3f02ae063485b8d70947f02840c38d70812315742b7846308aa3b32044c7230e3e3a9435c86b70d6a024404581511c6245fc765808901220f6475c808b029636d45248c031d9a15842968a3e94933b141fc8a23056a097472f4a3f947e29241e38a4aa2ff110423b517d8d3a1b6250ac6670cc639a222fca1508be284a8bdc5b122f3013c1ed517781ba00c48b68164a2d72d1415a8bae919300bc4649174820f041c8b5517587fe00bc03a5173805e00b45d951719fc6211a8b7c5a90ec145b67f18791014d45ae35f82cea2d31dec340516780720f325fec69f17f9459601a91639f220f328b0c45308c9457e36886cf0cad1db61dc876ca21b0a640568fc52219457600980110249456e1df80671e35456633384668243048408c8094a2af025404b822d200d45567d28466a2a71844136515180ae0f9a8a7cfab07994536113824ca2971a6c36b51498dea451e2a58f1c846300947ea823105e51be608781b902791bde37b86f90879451614581a30181450e1fc8462a2830ef4223843c88f311042be8478a27f1a7c36d513d83c60d5c1d7513b80ce02fa89cc6a306020d047b6513781ee04e23f6c1690fd944d6215884508c944ce333809ca237185c3214f0b8dea1cda782c673088611ca3d0c78f1fc2208478587a1079d2256286843c90b700cc051466b8856189a1c6d10f01390396006911b01ca32fa09ac7090a6903960728ff11cc6015c01783f71a9604d41e783cd0d4e0e348998462871b1594734413580ae00bc40e8827104220a43c4884507d20f9c85a807500ee118c04e812d026a089c2b085651e0a19ac44a838d10b6172433e84ba9e0b089c1dc86111006120c25d885d10b222043ea8f4510ea1724124867703e20aec7825133908221144148f9f07d20f9c85a913100ed3cae0f9822b04d1352e0c38dfe8f43015c3c0882b00ea01dc1f4830521b903960728ff10f411e9630b90c108791e861fb87a10f4a352a3e9c5c310e91e9602b802f0fa642d403b8f2b103e0f3c1e686a70f4a210441483e907ce44c623e8499109a41b643d88749e57210c3d247d39f3e21143d2c4630aca354a3d0c02f07ee1e847d385651d311e8e3ea87f48f4300bc1fb8f230cf519fe12487d30b4119ee02b9089005e0ee43c0882b108601d41f38463025a15840508fc10f1e436c41086a7079d03967f88e631a760fdc3d080e51b0e44cc02b802f07ee1e04415833500ea0fa4099913081cb03bc0178f2300ae00bc1dc8781105601d403b83e907ce044418281390d921e8c0728f6b054619ec152867f093241b23d0c057005e028c3c5878f10523e7c1f4807500ee0c1479544858a1a1552193c43b0c81039602b8781105601d403b83e907ce04441828139044e1e843d287d5049207bc051878b064e1d9c24280e4a2673f847dd5131844e0ee40508fc10f1e124c079882120fe0f3c1248ed30fa7218c3e9512f8146354a795c22707722274795876ca25b00bc7fd50b5805642d2895c0291ff544a6384855d0a69449e88a8462a24b054c0a182f2a247001413643278052015c3c9878b0f1e1dcc4148f9f07ce0fa419a832700e944863668600864f0444113830502721e843d2887b1e861f54193824903de09b430985c8a23f16d445f507f83de41fa88ec1a50179446e20c8e60a233013c2de83daa22f44443e7c7cf112144563c4884aa227015c844c029211144460f78208a21f20b4422510d909211927f8c4531cc505260a48ff0a217018445247db80761f6c785510987ee439a883c6170cb544160048076a20706540de50d787f600bc86b419986560592006c199031a0032880c3f707a943fe0a5882e9e073c0c10447e586de1f9287dc58f095943e60d780bca1d7006408550d79dfa166c46447e38c221f8c31350d18f2a22ca864c517087942ce01d859b07a14256212809aa0df107483750138832435a74dc4191f793a4e0628e8b812e02540a288051c8340941c287be9c2306c48124d998c2209a26a6c25d043533461d18936845f103c03083f1045e0fba601c061077e103c78d4bff80c235325fec2fd0db1)) (q (ReplayFast.packedGroup 6 0x36422a81a51d6908262fd82091c9908d618782c884130fdc0168e710cc230a4612823508de3ac423488431fc2028c6ad80c70412387211ac3f7005a39c41218661140e11ac7588469108a3e7c03b80571d5644ec1408234841300b412184691086212442287c71f8a3e7c14d918700ee01ec1d083930012014c02a812f040a08243b786a90eed08d612191a88293019c0a4864d081e0fc20a4c235019a3ac40658e1d233203146ad80670cc2309c61580c302920fbc2ea82f3035606c46ef8eb508aa132423345d580ce10442ea83f087df019c0d48123035e377c1f78eb507ee11a4264c8431fc2109c050800321bd05260338235019a3ac406580c5081e38748cc8d5b02923f84421866108ce1154264414990b63eec7268da300820522264d15b1d6908d60338c27185644ec4508385081e0fbc1f884c9046a0bcc80391ab84be026a8d4c1ef052e1fac7e28f01109209a42158464a34f03743c18427101e03e40af81b7068546962b28eb8a3471acc7d851a18abe3ae28cfc56f1d6937560088dd480f301e43cc80f8a33b445403b519b87fa027488a8334a33315846018eb4a32f0e2432d5195861a0b220eac0c303aa02fa8c9c45508cd3fae2328feb08d119ee229867a864f10cc193519185fa0af21b8c2a106e21e528c7c2270b9716042e5518d8b1e1db276bc43f1dad1bfe30b844d112a1bfc21e518b8b6e114413984aca3131844190842f0ffa3f8c3b981650016454a8c3c39b053546162ba8474a307199c308846722fb419c3135179805e0ffc1e64e9380ba3a4a89bc0350799449e20c84a7147d43ae2c0860f0b8621ba863cf2b10dd3ce62208f38a15f15e420484749e37015c1f446258e1218923f2c3bf080a3c6a33cc3bf1e3512763f2826c892f127433c849685ab0bec89b413f822a20da09bc13f05aa04da035c06b215d01a603490c6a1ab112c1ea50d1806238be0508fa522c1319e6338e2f0abe38aa7adc08b0632055a6dac8b30db5319e2b285631d8d318e02483da94db449c03a4a49803a030a514c05707f601d21efc04b07be0872408c2491eb61b6a3f6c47d09311df63348468863f3b9406141eb847e1df2048c20314f1022620283d280ff0ffc231407d8112049c03e87230e3e1ae435b86b50d5a1a0c03f8cf303d62044765831f1c621fb40488d709187037408e47ed8e3e01fc67988111d961ad435b86b90e4601f404481270d5a07ac18f8e310052029c3c787911f3e19d43f6805100ae3b144508195037e15846008ecc863f230c22784471ae23ae401480a30f161e3c7718f9f063e45d2461c1871ae200a4051878b0f1e3b8c7cf831f00ea45d41fb88c2863f001c02b8ec51142067c18f8df090231c7c35687230d6a1adc35c807d011201fc0f587b1883e45fa0f5c1270f6207647188cf3102235c40148ea5014e1e4433a878f1f3e1e4c7e28e87073606f40ca81eb07ee18241e986611d7203841fd8281117a3b12461c3d31d71204622080d883d701ec12181ea8fdb45d403a8eb907ee28fa3d8d18919e63a940c68db50fda3a940da8e8707621ec472f80ab042d1ec615a824314d901fe044871f00fe052c6da407f884a01fa048cea50fda02421ecc44707b501fe38f86b70d6a292435687230d6a1adc38f86b900fa022403f81271d4a00e41ec8d71014e1e4c3c787cd0f36017404b80411cbe0ad407c81010016082c1e38a2287b300f402e809680ff01fc0628d708693443c232407f810602341ec8eb900fe049c1a481511c610d267528039014e1e4433a86091d0e0e6c302864d043f3f240de40898e461c7c75286b70d5a02242968183030e05cc6da8d711be2087c27e834908323ae21a4c3f70062029c3c988130e12459407b83210691087e38f8089030636d40c38d7100621ad435c87231d4a01f4053878f0f3605cc6f880dd01f20ad40f5c21f1cbd022638f8e3101121c8c75286b90d6a1c240f58e5f0f6236d445f818d02f23ae46b88df10076029c3c988130fda1ffa3d8cea5006e0ad43d88ea50696204c3c980a11ae202ac7ca8a768f6338c43f68ea483d71c7c044807d0e461ae435a81ea803f012c085801f043507ae10b80ab04f90226391871f1d4a1a0c044881081233a940c3817d076237c419b87b0811301f4391871f1d4a1ae435a8709011236d401880a70a5a1e4c3c588131dc6024467981eb1c621fb41a582b51cbe010486a80928fdb0e6c74341eb99e605cc6f880dd0ffe0e2c0f5819502c214148548ecc863f015c76288a1032a06940b085051d99024635b871f011236d401880a70f1620a429686ad09fa103418f80571d89022635b871f0d7201f435a86ad117e14b475c803501421e2c7718829011233cc048831f89fa13dc20683f7083e12d47628ecb08a60f9a08ec32102bd022601f90eb012501f6391871f0d721adc35a86ad0d0601f418f88c3023a08e47528cf301123ae43f681871c611fb60c68db5005604bc8c387811fc2460a18fc6ad0e461ad435b871f0d7201f408e8ea50d0635c48c28cf323163ae41dc80291d4a08e46318c6701421e2c3c78ee31f3e461c8bc83f71fda3f0419a805300aa02447628db5114204bc09980f70fda38c40b98a29143e37c48be831f21a1462e11c8088a30b1adc03e86ad118714b4461411d823a33cc0479178949706346da411d8472) (q (ReplayFast.packedGroup 6 0x10f20ccd1bd23c637648f0843f1d22476470a802f0772303460891e51b3a037485b8fc10f161e3c35384911dc620a43b38f9f0b0a45d403b81330256088c8ee91e71d4614140cc51e7a0b612d426283e71d31477622a845323b947968ec81831c29478e8ec81731c29478621f8e9123bf00bc30d51dd9d463a648edc4c520b5476621f8e91237e00341ff8e451aa642dc7f0867b116a3a628ebd1611d32019c8eac44d239946e622a91b88e2b226445d8714a37f19c4802c41f1e713e8e21e8f2187824012722ce451d3e15e47228e9f019211147d14e45a3ae06346ce812f087e3a4401780dd1c8a123c79091789c8b10fc74883ff089e47542b08ea3031a367406e812f0a1a157401783b90a6a1c248ec90b50efe1e1446487670f021e748ed80f9237e080405880471c89476e21f8e9107fe00bc1dc8f9d0f06207c07c83cf0ed2080472282731d4a285479451d980a2015c8e68e98a3ab47540c68d9c8ddb15242c1847d0dda12028eac43f1d22475403f8843108a3e7c213844f07fe42d402880571d32473475191d90a2621946ec51d9877e10fc748844f077210f430588010a0a475e0be8dd8a3ab113c22a84531d463a648e9c067239b0efc32851cb84e6191228dc45508a63a8c6eb8e98887f10fc024851b001a472c1fe90991d31472e8e5851b001a11542298ea31dae3a628e5d1cb108a3e7c21f91cd239d474609790c4a39f061c70a51cd887e012484c818d1d32367402b90b4a3974714752851b001a285423251c9a2fa02728e3c02d208f090c1c9451b887e012420a90d51daa16e42258c13181e19c423983bd094a146c8235041809e426237ec6fd0e6d10fe21f88a31d313b5e03387e49cd30ff422980a30f161e3c7f088291f3e210c8a8807508c612d409384190aba410221fce69238a3a946a9802901463f8442191331d3e3b5c21f8e449daf105476b48c58c2207bc4624ed78b7a3b5a8e2c5b5224d470e2bf8f04a38316d451f5099888e42628dfc58f015205f46ec80dd0ece03e40f682af0402087472251bd80a2015c4568e989e073c0c1e751bb908600247808d98a373158423151b78ce23ce28dac049094e435285ec4131f7915f6338857d088211ca21fd0bd19ae090c019843f014e1e4c3e691110b1e46ce338841508e6149c1e950bd882e10fc02190bca07b034c211844508ed400602e903d180240028d8c4c70aa946be329843ca35b1bac38a51a5845621ba8d0c69b233f0c1c36c519d89560b328cdc11102714666038824ea2af1a9415d502d8d3e0ae2165c6b90595405e373877b11821c52370cf0d1dc609ac133842d0dc13b7676e820aa0230c441664fdf8e6e195a787d0670c5139967cf807298531c9432148038c223f6a235c821100505264718024820f309c615810719be052402e903d019a4004235842118030e148ab446b88d6356c0a4810719be033480082811ce2300470e8eb90746198401382991e1e029a090c09702422012235c149020e337c066846a984b12d42a94c018292041c66f80d781ae405a43fc31905e511ae6138c2b007a21fc2358e9290ff05240838cdf088a3f7a3dbc35b076105260838cdf1ce219840a48d5b030e1efc8128e1d031a0a040ca8da3032205f47478ddf07360c8406e82990f6e057a0a4ceb10292198443f8e1d014a3f8442191a508cd21fe0838cdf00ba39c43308c27185642a40658f85201a3ad405f814f032a067c1408ddf0a0a3f946d1887f047209647888e4c8293041c66f845302923aaa522c29705fe0a62520c0950bf6024a083c661020e356c01486711d6229047558a439ff60272520c1071ab619c475880290cc2019c73280a31fc2210c232845518023ad2391c7230d29175628685d4940f090c14d477780ce00922eac5710aad13760678474899304bc1218072820f05f40838dde88df0e2c1b44107820e064474743ef808e09bc05841079ce20fbc70e81070aba0e6c0c68da3025e07143dd842710ca467a1f7c57b020d047621c865e820f041c1f78195018e38747388191031a05f47478da31bbe0e6c09780dd037a1eec213811c87df041c0638e1d01923ac47388661032206340be8e8f1b46377c1cd812f07de07143dd8675084e211c43284691d6a0ff46eb8eaa87df3ac473886610ac23ad46eb84851d5602b425a805707fa0f9c80890b4820f113c1f7841f020d0fbe23a81079d6239c40838047016209bc7478187031a05f470e8da31bbe04bc1cd802b064208243dd91a50389082606e8783084e203c07d8165068e123c816410784120fbc227810721ce3aaa1f7c0c707de3872083ce4d005a39c41218209020e11d4758410780ae114c1fe8a0500ee17e42f7877f0bc62914520882914861a6c2c091510b3e12d443184fb09e622a418c86db020e0bf451143ef9c9a00b473882430cc20324758846f1d56015c22983fd00ee1e043bf8f9f084e20a4422915108d212d42ae85611d6a063424283ef1b4511be10490e68727015c1fe84dc8413393473882430cc20fdc2fd8209083e3ac41c98d5b08de46842648eb489bb467404e44c98aba0fdc0c68da3030e3874097807b13de1e047cf84dd084e21141f7848488df031c8d28e1c87df06540d68ddf0a8a11921c9ce711d6200b4121806d0cc2027c788919b01460a047558fe100ce210c89d80c308ca) (ReplayFast.packedGroup 6 0xfec6af47b387ee3a2c3d947c9856a064400647b387ee1c046b48d410f6643d469990b3151e1f22445c28b0362030a3e4cd691a82348c2cd803b00ba18440f787b9241a0a04445888d01861f2433a8195036206bc888820b100a0a348658f871a0543d602e83f71fcf010412e809701323d663e08f1fa03e1f8e1458289200d1f0612e805d036202dc90b90068f7318443e047b387ee442438087b31a8235a4691805d0772359c22b8f1f1a260e84699803b0b361ee43e2c5050c2207bc8fb87c48f7335a46a08d131ace141402e8d23074234cc2cd83b90fc5183e1d1856303810e86282819b164a2ca41dc81fb0082097404c90cb024e340c01c80dd10ca1ebc7f18ee30f3610bc3dc80fb01f2183430781bd09261244340839b074243d278fc701199e34cc6a08d6902fe003454781ef0c22166c01d920d11161f2410582b502f2340a3e2c7c50b1a0a3c8884ccf87ee488a64bc7df016e3c7a3d9ce8b1abd1c0688483c507fe0fe490e922d1e4a05040be8c971986339c33386110e0232dc0f7920d110e3c348a98321245d1c066738cc3076b325c3338f5905021ecc00e83b5198615bc227850d0322155c6678ce907621c041cd856515550ed603280630036011c05981b115120bcc1da826f057e08521dacc971986333c1da839b1fcd1ece3d980c29eb3199c907922e8f67339c0ca81b1035e2a243d9818d19111ece3338c9701ba03bc3088191199e0e6c190815f0f663ecc31386290b1e1c247ac4a8984aa2a227accc970a1a06447ac8ccf017e0a049074f59992e15bc22781910a6a333c1da80ab09520c8410b8f5914fd48c61d18ce8a45f0644667522d87f244241fb921d1d16489c6888d3f1ac6199c1e28f6920aa34c48598d3f0b3600ec02e861103de4834443888b111a3c343e486751db64444105828104720a3480f90cb032a3e1c680505587f20fdc74583c51ed20174020825d219602646808127078a0fe482a8d3f0cce1844916845b24620f1c313888d0cea48ba918c0dd01f61e6c3de922f838a0e8c6b2522d8c220fe469f80dd0cce48b47d98849245548b61e283f920aa189c1e380fb0f3a211c915c467245315946b2522787f20fdc7458d3f1ac6199c0d6901f05023a2c30892230f8234c2911ce8b04ba486a90ec3f907fe44241e2921d1e4a05046738cc324463392912c61123ed488e333919310863e7433386110c520644667871119d1487690e922187ee3a2a90ec3f922120fdc1e283b91ed2358c6b08d3f0cce464c420921d1a22487e30891f8a43b34fc3339193243a210a90dc05d0082486a90ecf9d1a7e199c02e8611241a34c4020825d2437026490cc25d00ba485414492178ba63c7a90ac155200e1f7c8715213852a48461d18eca8a8f066c2828546a0e314148388864a41f0e6c19082990dc21fa2403c32d100e1dba906c59b0c4d3a2e02e80c5007a3a2a8bed17d2325482e02e80411fa948267648db310ca37ba84fc013213d481e5d08b5315ca04bc03d50a180a242846ea50f980c643e2902c1ad2407030c00c816ca40333a42af8ce48ab71b3c36981a50ab547fe36886d300ce0fd28fec45308aa33920a0c3ff07f2329a073c063035e131c07381410249429e22690a68877113431f843b0a6944be89791b8a3f7322c64c886519d547e622a91f78a0a1e7a1efc2c507be085c093823900f547d609790b5000e03e28f9c5050336058a8f8c3f908c947be2c7908ca3db159428d51eb84b2024a337c0cf0cde11e226ec57f09b947a606691dca32715848c94fab879a3eac2344eeb85420a8c01a8eeaa3cf069406051e5802e008c10a50759f7241d28f1c05121d94786369812305e5448636891209f233e441e851dd88463b9a8ecc03507f244bc8b04f0380763c0a80bc73d202d41fe019907e864b106419248c987fe23228ebc039014d473e34d86daa27b0c2c89e4e1588a23852816c2fd2059464634f9190a0270134809513f85fa44fa85fc515217d3c5e78b83cea1ab012486a4c638896318a0fcc61d03f146f689784649853113461451718ece1dfc03b504da09a085a775c0a31dd609b2897cfab079d43fe15082a304d942be1d18298a00300fc87f4f719ee2195a7bbc79d001d3a9609780f89d47015c8ba4e9f88a60ff478d4e918a1a07da70ac2750161376606690009b3b185c32c4cd7888242ba0a3c03f028d146e0cc8cd70a363a7c6a9c423236d304e01f80cd00ba43fa607d0070131146e28d819919ae303c6ec4c1180ba032c7bb4c0f83322ffc66b451b8332335c6ce91711aa600d4608878f10420f3c2c791cf108645c428d8e150332335c6098c0f0196017488e8ea308aa119450a8ea5089a424c13b84ac982345c4897451ba2e2354c8eb8ea5237a3a4401a80a31fc2210c28d8c10a3af473c42191711aa646f4748918d23723a8c8eb86610a1a11346098c0f0f49473e8b88d53237a1e3474851bd83323cdc66b5171a2e206642128cd6a2e3066466b803d1826303c7495029a37245c44324e9991562022608c19919ae28542328c111bb33a641fc8d9d9e6e3a42608c4670332335c2b08c031d45303620f8ee6833306646a991d9239d10fe53188428333476470a843f1d2206641ff8e9f019e10fc748819907fe3a7c8ec8e1507ee40a228ecff500f506660cc8e9f23b21f7470a42238a3a))))) (q (q (q (ReplayFast.packedGroup 6 0x34dc01d83cd091e0f3c2c78bff1ac63514693845300ba0ee40438d6d0ac246e44218841084e109459882df05d6095c2e982370c0a005404c8d71076613bc1d18aa89663109441d882900ba02fc0ca8b331a4e2cc412f808b0fbe34548fb85050a8e182c2a484b50e5213e459ac5f90cb52cc62128b331a4e017491e8d0510ca34543ef92150dc6181427c85c721dd021e02e81951ac6351469b8b33035e06c40d688051a2a021c110823703da09ec53a845323e2210c598923d1a092cc6213803b079e16742ca83cd16622cd41dc849101ba057c3b4842500b229a4120832a810f358c6a28b33100a017405f82f3010e29d63348d70810f114c8f88843084e0bd469b803b079e16742ca83cd1a8a2cc459a827b249e00fc04380831a0a29d452b849101ba0a0c094832b02bd493e5998c0e82431094090524d80821f04599805d249a0a24145825d181d49363e08d2717fe358c599805d076a030c0ca825d242e493c216924d1ada46e44218427084a48f490d8d051f263452927c25d0082114c599805d077249346b691b9108247dc68a81ab181d493612e80411666017412cc1b1181d094e12c825305e533d62c78d248f832ffc1da87c11a7e33d46958f0910422114924524b850244d2924c45323e249063318d46a47b1094865521f96261f7c68691f721e6350a67ac25d00822ffc3e08d3f08a6346c589805d076a109404c80971eb233d48dc8d4299eb210412e804100ba109404b809916260ee490d8f591a1a48946a147c1876a199c3e0845319ea487c68c923d1e11487e3e084530cce01b41da91f110862124420881f10523c2490f92358502491a90fc3b50f8233d402e80c3032a114c33391f11086207c784884110522c24586884b0f8648d42b28d389a4b086410d82c504f933d667a87c108a6199c1dc91f110820974020805d084a026404b8b0324363d64684921f1a4933d63e0924119e9491e7e28f011f3a490a922c39b2219490e3088ef31b320a5c522800903e609341f487d110f6431a920c4530cce47c44218f9d04ba010402e842501320104144828b200e0a9c155923f8436163c77951ad9e861f441264cf580ba030c91f80be91770a8419c86e9032a2be40bf8cf50a0e22640e088bb074646b291fc7c104ba010402e84250132049c229866723e2210c7ce8ef30b1e065442587c32482086c153923ea4830974020805d084a026409384530cce47c40ca884b0f860aac91fcf59037e3cb62b285611add1f063338bff076a1f0488b8d308f832ffc3e0825d00822c8402e82890516303e2128c0e8f832ffc690866700ba030c05f923f04ba0104590805d232635843e08f2ca47f18445ff83b9108209740208b2100ba109490d80991a223d648fc8d60a07321040009038a47b208442291f0a477066c7a45235903e3c042138f9d0772184477988010c521ba42c8859710120f3400083e707d2483624188178b86431a404c6e908fe21a440b889910fa2164404884d218e12641f483e5001201646cc915309760a144328f49065944d63088edaa22f3c2401d859b104244d478b43f388aa158423043b5876a0fcc8ff888d15ce0fec61d488d87fe0fe457143f3876a1b3417782f10da60fdc02e83f3165631545f180c5007a3e6c04a814b04ba2d5c5e0803924422094859848f09e615bc3d9c17d036640921f9c6d30da20fdc02e83f307f22c8c6228bdb018a3e6c8008667047209745a78bb90072166c380d1171de50ed644687b3076a1c044129109241a487282ad0551ca148ae65c9227807648862cd8ccf9f6618446678ef2a41b3ecc906488f835a223c0b6520da45e48841fd86110322483475f52218c220644677920d801a199487ac7110c514156017824320a922363d983b50f93442444647b3876a0fdc3d987c918a23a2a3e4c3f70f663e6c1da825d04721c0441287cd0f922ef401d90558b3644423e4c3f71d161ece1da8701104a3ecc6b48d410f66415469987c9151e483282acd67164e43d23d9c3b52212357c6a08d690e0220947d987b31a6600ec2cd87c9241a333e3b987cd22220a3c76d47c98c2235a23d9c457164e3504691805d07ee333c1d0c3a11a250ed63808821108a20947d983c507fe0fe43d987c9221205047928ce71986199c1da8cb7241a10ac2338a558aca33a21dac3ff07f2330c0a08ce70cce464c67283ff07f2330c0a08ce702fa0ed23e4c7b3244244243d983f90e02208442288251f660f147b48d631a7e199c8c98d61244e344482a8d31241a10ac9154701878a1c0417482db05ce1a1c34887b318a22c9c5ef8ba10f922b941fd8c37077e019c7ea8047008a2ef42e2826116a6055c121859b025e29523e4cc510d221a1c15383f7078a0174062803d1f3602547ea814b04ba2d4c5de85c50b361f244b247b387ee0ffc1fc87b321ce2b823d9c6910d0e0f1402e90e716423104062803d1f363f5412e8bb70b8a166c4724701a2121c043d9888d245e487491a83fb247638823e7c7cf0c5548ee0be92399bc60644006839b0c220c847e78ebea46b487491a8ca8a46f19946775235a45e48ce0be8c99032200341cd8611064233bc7e7c6650e223f3c3144891869618a440ac815112148be75e83fb19d948b600680af2311487666283fb1ce9325e3ef85d3192d483e3328ebe9f0f06441d8488d98f6) (ReplayFast.packedGroup 6 0x114c420882910923f1440f8f0115da2bbc57581fb079e0f34353819119aa0e6c8c3829904720a1414183a107d2002402c826d0642326c64b82f52359023604383b501b2023417182ef0d861b3436791ff15822c1c59b8b17156e2c8c01786672266114c02b90d70726210c4248841108a2c3c11c8247103e3f144148f9f22f20f3c8a88ea3216a123c353858f0222049c57d801f058a2c6c1d5839b01c228f451c837503d5023604380d9076a023436c8af91a563c244108845104a1dcc92488c51a7d2c16229802f10862104422881f10523e7c8bc83cf1e36454403b86a7044e11f48754af9810e036440686d918e6346c589808d076a184458280110036014403180671a7e114c57c901f05162a245d4924108c92ea60178843108a207c7cf83cf216a163c6928cfa960b203405e8af9115a34fa57cc1fb2482114c01783b9072602744218841103e20a490f83cf1e360bd486e46d98db22be40464b01910222ba57cc087076a1f6c638802f16122c3433386111e2e22ec45a8d308fb7199c88b460580ae181236cc08d0cce021c06c83b50db22c046378b050fb60a04308926b117622d46904aa98096349245dc5910b2e00bc33383b92266114c1c9884310823e7440f8801105218a48bc847f0dd21f4c78d47db805e2c145808667077244ec690913308a60e4c4218841047e3e7440f882922f20f3c78d91510d4e164443a847d10fa43ac43486290dd2200236cc08701b202341da86d905022ea445a86670fb644cc55447db805e199c1dc8843109221144258f9d1e02207c7e28f9f0f8645e41e780e10d4e16443088d9904d618a414c8009216a45d40dd81b70fb6004402580bd19fa340445d845310012026162801e8fb700bc421881f079e16442c791790d4e212c3e188451f3e210441488491f8a3c042138f9d0cce0ee43088d990c520a5c14c800903da0a8c11c90b522ea1f6c6928af90376114c4048800975322d4137c66718f209bc22991bb23e11b6604380d9011a0ed489d80bf0022006c02886d904dd2e1643d8f5c8db300bc33386111e2e163c36c87db1f3e2114554d22908d11f6e85a80771a0208e469246d98cce114c302426f8cce0ee455f8abb18f2114c8f88611108621043cf8f9d1e0220a4779862907ce0fa42cb85910dd24832046c08701b20ed4693808d1a8a31fc69b8243005e2034137866904f607bc4fe8a131e0609842fe8313061a0c642ce82f51436284450689f10db20e6c0978f7e84df351412183931ac644ec14091a8811b35140438c7f1a4e03641da808d0022012c05f80bd1a0a0a0453a826e8c0b00bc04e839310862104422823f103e20a47cf83cd079e3c6c8a890b50d4e21bc3f68853110502366a2808718fe03641da8a7501191186017828f050601dc3c0877f103e20a41e683cf1e360fce35383a19da621bc43d8870811b3514693808d05020a2c1d090431aa10e86406802f16660e8445080bd1ac6006c031809d07260bcc4218239057e207c852821a8743349c137818f1a0909be0ca812f04de34540d68d6d0ac20fcc42587c321dd09be13784690aca35c2137c843108a109c7808f9f1f2642d42168566811b00bc05f913b003601446b1809d0726210c4228239103e3e7c1e790b50b1e34946824087876a021c0468b2b18aa2f8c93183a11781023604383b5011a09bc1dc819117d22f3c230866317e111863df8281204a47fc5ed845302fa1b3c17782f10da62d9c0d9832123121b8427f88410aa61574230426f8c0a199c3df828104de1ee49318b8484df1efc140866723fe01b413787db0856114c92e8bb88fb7199c2328843109221047ce8f01103e3f144148f0924862ee2137c7bf050200f406291ff00da1f6c057826f15511f6e3338465108621244208fc5105203847e28f011f3a07ec7798d99052e491c2c781ed04722fec13782188c0b47fc5d487bf05020644605839b221a094e3348c68811b021c1da8b37162e47fc59184530cce47c4421881f1e122c3c7ce86cd0da23bcc2c7825d084a1812043c3b5010e02346a08e7f0f7e0a0412987db1c6d094e81280c500ba094c93481191f7d49a672087b284a73904062880d007a2f7c02e8253200e024a046d2690119489e062805d20011f6e3ed9134a4331ca432f50f1a1ee030c90b90f0811b021c0468d3324da0ed41d0cf09244e2092046cbff0082017404684251dd10236043926d24e2357c6b38457164e348c02e926f011a48641d0527386c2086a938c08700ba22e45938f58a4df017445cc041084a22e2936c0871ad231447454087a4d2021a935c6111de63c5c44380051e1a3662934d263249d499e1bd926586b60eaa931c42524c309747cd482f807a031402e882e8f5b1eb40af525f83da366292ec03b0b363c5a92dc3a30aca070a92cc2a70556086a92bc45308aa39da92ac5052311493e062924ea4a7182c3144e8b884a3a2a927c03d089e493605887c1832209e2129c0c51c2243e4129408797fe1f046b18d4508a6021c410884514ea47c2043c7c1249a0ed40438d451a4e2ccc02e80c305020a24145827b249e35b48dc88491f8a10948038a6114ae06dc53a8298a49f493c69352518cd242ba927cb33084a401c5308a57037215bc54950ef83860e8c6b84087a49a0ed404380b7166309ec554c4251425021e1da87c1249a)) (q (ReplayFast.packedGroup 6 0x2104422881f10523e7c8bc83cf22a23c6c85a80770b3a44c241ace09106a22ee45a8e78907b0c848f9483588a607ec1ca876580fe1cbe2b28e86872b015c229802f10862104422881f10523e7c8bc83cf1e36423c03b421f844e0e8203ec7db00fa22d46fb407d8fb62dfc5c18667005e44cc2298393108621244208845048e08fc40f883d10523e7c8bc83cf22a23c6c75185970b2211f4088887510fa220c442887b10d2217c3ca88a709761cbc36d8dfd0abe0e543b2405b80b6087c03e88b50cce2c6c0c880af0322210c7ce8667106a383c79487111c4d20d60178843103e0f3c2cb9179108a3e7c42088290cce0e4c8a88f1b1d461b2c23e887510fa3dac24c860581e6015c0178843103e0f3c42283b90c221dac15188ba843f01f402d821f0c0a22d471246059bf6090c0178253072503ae07590be843f01f402d88b51c4a087c04e82538cd238c210fc1fb005e210c4208845103e20a47cf9179079e1a9c41a407d80b601f48ff82530cce47fc0c880af08ca181410f818d169d094e62282530c091d8e0178843103e0f3c8bc88451f3e2104414845307263a8c8a88f1b025a118641b8f4b10e901f603e805b08c2199c3ed8763226611a4525c565116a395a3b1c8b500b6118403e87db043e1d8c33386048ec706346c0446180fa016c2278aeb237211841ee8067239a1d8a230caeb08c22c6c3348a4a88c300bc0978aef0f021e1c3bf87850f8e207c7e288290cea45e41e786a7160a2c6c3348191015e04bc0178e4507360a540de8281032a030c028846103de0ad4102446188c2395258dc465032202ba582c243047e39541d084531e352bbe751807b04863952575caeb116a21147cf818d15dd2be641a8e5495df361477e8daa95d721147cf812f216a3a8c03d8051048622b472a4ad98cce461a568c23907252b1e0ca81c280fb01f402d81910cce2b1c2b38464958f199c302821f031a06444218ac70cce3e747948711116a36b2563c18d116a365a302c4530c092b0e02b8b04843f210c42587c3108a3e7c780812f216a01ec00480511b320a04146821e956f14342b785350e122adc011925311292ade09791f500f60abc55ac239043528f635388c5906a194645a8ec48797375c6d5407d80b60f2c32886691496194433491b900fa3b3222ec6d90f0101f60c886510cd239141cd812f0cd2113c023802f0ade01f40de81c5032a11740be8a3d118a37c441586d98642082203ec56f0a1a04bc01787bb0f7a1e0c40f8f9f22f20f3c03d91f5091e163c11c82af0a6a43f410d807d217e008c15586d8947b15bc24284c51d8923168a88ea3096a1e142428675220519468dc8191013a119405780670ec60dd61df83748797210c422884b0f06207c7cf87c3079619a43288a4a906b114c02b8f1b00ee1b0e11f83a08ca300bc1e7858f025e42d403d805104720a4c8fa81bd055e065410b80ab01790f2e0178843103e0f3c8bc819103f60f2c32886a7108220a44248fc5230e08fc1d08e9f031a1b0a3b1c8b51d811b0e45a8daa8ca306346cd43cb90961f0c4228f9f10923f1409790b51d460144191839b037a065471f80c2864722b474b405b80b62bc456691ff15c6114c3338465108220a44248fc510863c047ce87db15a22ad436183b903222b641e580e1000a000414186111de6454c1f383e90f3e21bc2cb85910646120624185c280b7016c656819109021942387c39d1f9d1946656866708ca11540578dd71955120630881911946199c4218f9d0c521c44657405b80b6120433387db0ca211a42b28cbc8ca31f6c4218f9d0cce1844314819119661c4465e44818902194416284648db340bc44a4651a372114c6788dd719cd120636c8843101e064465d8cd507360ad41a1832102fa326a0fbc50d0e1207da02dc05b0cce120432884648903016c24086518322159e45a80ae89030f2c002803910863c048a9866710863e74308862909020c84388817d193912060c8818d190911fe39987068797063442183b90c22200440f83cd0cce3e7431486e908fe0f3c2c886a707962b0c56384808797210c1dc86111002207c1e686671f3a18a438484ff079e163c247884b0f8621247e2842703220f2c1cd80e1230e0a0411c844f0a6a15740e081950182030c0558dd48797113c29a817d0ade324c4328cd280b722d402d4375889e1942132c0f30ecd016e673834504ca0d1446283750c26185402d4375908220a422983750ace478c1f4434588a60b148f8426584ca0b163348cf284cb21044148849107a3f14421881f19ce114c5778aeb058a182c309861500b600041f383e90b8e09941e5847d032233541cd91870532089c140865f0e52172443e8cf310d21594387876284cb21247e28843101e07ec0c88cd50736461c14c822704ca0e8435086a90689016e42088291086207c22981fb079e0f343538a3d00b620d41d083e4906b210c40f83cf079a1a9c5778aeb03f620d251ec843103e0f3c1e686a7108220a42298aef15d607ec1f3883588fa20d23d5c8730b410b164218f0119ce28f416282810f56159e4218453108220a478083750ace0fa251ecce708a62104414805107d20dd4462c0390db3063464643759086207c78081fb079e0f343538f2b07410b164218f0101860b140028039191a064466a826d064205d464d42c59086) (q (ReplayFast.packedGroup 6 0xee445a834704de3f3412a838e84df0a04137438fa42e3f321a3c8b518f231f455d8abf0dc613dc25a85c307c90ac60fd81a520b612d42628c7908a6199c8f888431092210441483e700a248d4061414f8cce10ac22a925d1a69044e020814f23d5023602d81510562199c065805d0af602341a3827f20021094089809b15322a4c52b82fb04be095c2fc85ef09f62a6c54a86d30d361b6c2cd88b116161e9c7dc86f914c10d1e0c4805a85af095c212880523c20b2636684fa8563023402d80cb02a2062413f81831a6e354468282b50227109404d8a7904be0b22046c05b010f032c02e81511f7d016e1da808700b6044c0464165825e0ad4819411385ae39fc0898e7d02ca05f46e64165832200341dc925508ae22d473a41138322003416b811302fa05946e6420983da3fba0b2c321031a363406e8e05025e15bc2278bdd17c200bc1dc8347216a1e043c184270ed2469c10480fb02be05940fa81f305620adc1c78491032e1424546434780ae375c73a42d7868e0b5c714819108ba05f46df445d8a0a003471583b90ace462216bc18d02260d1c0c8800d08ba1b643b287810efe1e1421388290cea0b5c1cd812f10ca07140de853f0a7a05f48a886f08ecb117400686d90eca0b5e16b817d1aed0b5e1dc88b505ad1d96006839b025e42d41ba805702fa1bc645a8de28db3113c1cd802f1b5e04bc37887810f0a19d40e2855d02fa1b646f546f1a16a015c45a8eba88bb3b1c22e818d1b61128e91d87bb084e20f222ec12f032200341cd876506eb066c8228864868f0d1c251817d1b7e0644006861106421c3c716434788ba128c089818d068e209c3c4817d06ea35da1a3c191001a0e6c0c6856f0a1a113c29b802f07720f341e7848f0b2e16440be85351aee2dd45b887091bae124491c80af00ae42d43c0880f14c60d1c37881f688bb044c22e84a2904b0ee4414879f21d60fa222ec18d08b91d8e0178f090b36090c4138f030f12441222ec191001a117430883210e1e36ca1bac37521691176017812f032200341cd81590ade113c1ba845d21690dd6028805706ea48e2251c113005e38ac0c68db1025e128c85a87630f011d960be8dec8ec706346d8856f089e0644006839b02fa1b646f644a380a2015c1ba8ebc822733140898ca885af14149164113a46633b2046c05b1a82021c63d8d231ad203641da82d7011a209441387730f12140485a8d03116a063c05740eb894603aa046c05b010e036463d82d7076a35a47848d33005e1d8c0468781084e0f3c2c784291a82375c0578113031e340a089d0f9101a2cac593850d0ade1d9480f81130aae408c32a881785e62a2437186008ecb06540d68f931a251d8e6b38457163502361da805b010e31ec0178d69079a123c1e7858f1e1234cc06c8d2316562c9c87c808d1a061d943b142d780b6021c63d8d6901b20ed41dc82d7106a209441387730f12140440b483580b60b5c0438c7b005e35a41da83b9079e165c2c888350f021dfc4148b05163722d46af4b059ace2c945948d691073454478d84b70b873c043088a63218e140e28185c2906b0ed402d808718f60b5c1dc8765102f359c6918d69216a340c0c7800d02f24954689476580a2015c4568d5e85af021c06c90f900b6350463d8d23005e2cac5938d69076a143416b8825103a209c3b988290f12140485a80771a06090c25580eb0ade34cc3b181f91bae16ec6af869522a21ccc61245018012014405f82811b310b5e04380d921f2016c6a08c7b1a4600bc6b483b51e120f3c1e68d330b2e1404681848f0b1e14dc5958b271bae357c02b87630efe20a48a88f1b0fda436c42682d710f621ba3b1c04b00ee01d411c8127003e0b04878850b80363492280c12f011a1dfc3c28dd70ade20a433a8d5f22a212d42428d6b032a0e8c0de408da16a015c6eb8d5e80b7021c1da805b011907de285883880b707dc02d8765106a22d492b87631c06381c280807f0abe382a280c611170e2e2c01783b910862104780881f14c620a41e785010a063c6c2cb8591102d1d8e3b1925700fe46e42b28e848ec721147cf87630cc62c123b1d2570ec6210441488431f3a064458d91511cc62d3c73d4b1b805e210c40f83cf0b22165c8bc83b90d9611f458d8b7f0fda214c5318503031a2d0c41c4b7f908621147cf8f9d032204bc7518e63169f184487a4b1b908a3e7c582ce7b00ae42d455bc18d1b251d8e3b18e76906b07dc3b2805b106a375c55b8e031be63c244108845160a027255bc5371636063455b4b1b8cc6159423488430ec6207c7848e34956f38ec73d8d930b36015c09788c8906b375c0fb876500b620d4701861108a606446ff8ab708ca2c163318e0a956f210c7ce8e0b0cc643d2461c6631cf520d6023844f031a230c41a84531cf5230e29b802f0cc615942348fab108621143b1848f1f3a1e0c40f8f9f1b160f3c2c78ab6906b06346c98e7b0ade0644097883508ca3a8c3c0877f084e20a48a884b502fa12146e88a15032a230a41ac12f108a3e7c7518e7a83ef22d402d87651986114c0fb883523e12bae260869483ef330c22981f68c531c0c19b41f78772210c420861103ee331c8fb817d192107de40f8f9d0c22113c0c68c8322ce123c0fb8629106b198c665476580b6332470488351c72332445d84530eca015c229802f1086) (ReplayFast.packedGroup 6 0x46e4760872b024e052c0a28f5b1eb20f2c13d8e5501ba03e41018a688e57310439544df80b600d425b866909be028c7f086f1908638c48dc8ecc89bf016c25b86690cc2017404f86f104f61bcc2b7872b02aa052c0a28f5b0eda163c30186092242174c26f82f303621212395c56f0a1a017404c86f92362408c7fb88048df3097c0d881af05ad1bce49c8fd48de3017402d809f117209743b6858f0b1b44846328f58896f00d4717408d99320fec378405b80b6061c046416780823042046c08d16562c9c0b383f700b609bc3e4438f8b2a0caa15fc5730a1a408a0e7cd8d0ec6360a0d1c1a5189a312c7dc416780b6061c046805b1ad2350415f838f02ce004405e81a3039d0e3e0468d67011a016c15f8d411ad242a463d87631a6612dc01386f9071d059e0d28d67033e344c28284b7016e0a0400883b90c2222d46af816708ae31ec2c6804103de34ca25bc0110de602ec25b81ce8de700440cf8d13017e12de1a38d670347032c63d88b50346357a1a3c1a501850c6e11c8cf482cf45145958b27101a41d417a802f164a2ca41dc911d017a02fc6b38195033e0a0422b86111a2614148fb8a630b1a20fc40e882b001607d40f987b5079e45440b38597096e0d1a15fc08d00b635a46a0834918f61d8c69988b51abe0c6c15f8b2b164e06943b2838f96562c9c194c28b051215dc0d2905b0a1a131c2ab82f31512193c32a86e30c0d0c6e046805b1ad235041a48c7b0ec634cc6af8775057f359c0e7845700ae00bc5928b290772141430891f710021ff43bf881d105601dc03a83cf22a23c6c123823f10ea04442cb8591096e21f444288690f2a35ac194870b0e561bca0e7c1731a25068e22b80570ec634cc0178b2516520ee428281a30502184453191f70ffa16343c0882b103a1dcc0fa81f300ee01d48a883cf04d6091c08884b70b2e0caa0d1cb2b164e0ee406181a30342074c0e78a89071e1b8c18d82bf231200323bac05b034a02341a48c7b005e2cac59386f90ecb030c0cec06500c6006c2bb81a503f2416c28684c10aae408c39982f315121a542dd819c8df302346a08d690c221be42c78a8f1e2d1be602d808d16562c9c26dc28b0aee069482d850d098e136c2ab8a890db3193c32a86008c0b22d466145c3916a33922b3c195114115662af8e8688d7067c05e4395805e0e4c1ca809c811b016c0c3808c88c322d4673445d8da61b3c2ac4349884a3042046c05b011a0ffc1fc83f7078a439c1fb8f2516462c84137c0cb02a20b0a046c08d00b609bc6a2845d24820d2222ec45308aa34fc8ed8d4286930d2445a8d3e86930d246a18d45162a2c441dc8465158621048fb81731a190d2682d84b5098a34fc1a49150858746ac7c2426f811a016c63990a91a8611546a290a91a86032c02e8b13162e0ee47c281730226343469586110a0a11ac784414f80ae0ed2046c08d00b609bc0a780670a7e05cc03380510fb6199c017846510862104422881f10523e7c8bc83cf00ee1a9c11f82c3161a2c246988d0b22a2118423e8d350a0a2092161c02f00a2199c23288451f3e01dc11c8843103e0f3c2c7801900ce0194031801b0022086c15382c30cce11944228f9f22ea049c421881f22f2123c42088290af60ee40fc845d085f45441f484b50b8e13d427b86cd0bee1b7c371876105e612348178f7085870a9c33384651086207c8bc848f005e0f3c4228f9f108220a42bd81f9076a358459181a50a1a42fc2ab90230e660b0a1dac02f085e01da0a7c7db076a159c229814f23b634c22b3c7db005e199c23288411052118469a8843103e0f3c2c891790d4e2c2458683b9116a20e46984461a0b6375c25a91511a610ed61da845508a6118482d84c50a7f06240574461916a35821dac3b5005e199c2328843103e0f3c8bc86a7108220a41dc88b508ba015c1c9915107d21184898445d82e61172230c66708ca210c40f9179108a3e7c420882922a23a8c365860488bb34442828a62876b199c01784651086207c1e7858f22f221147cf884110520ed445a8d6100ae0e4c217d15107d23a8c0888460876b15ec0d2905b0a1a3fdc06184b5098a131c2ab9023051219548a8864f1642205a137c26f1ada0ed40338d6314ea1154017846507260e561218394876b29d41378d6d08aa15ec2328843108a207c7cf9179091e0ed469b82431dfa01ec6b18127081a0fc427e85e70bbe29c21dac1fb04de35b422a8465072a22d46b1426fa0b612d42628d6308a64544416884514ea1192046c08d18fe09bc3ed8c70856310fc232426f80b6060c1da806500c6016c0468c7f04de2af456082b1228a0bca158c08d00b631fc63582b1076a31f422a8c7f077205cc636842f244a2072217c01b002200e41e7858f04b6086c6ea82bf04f90ed602d808d18fe09bc63582b118fa11543338abd15762afc56083b9228a203445a80bf02e602f483a8c79050231b40ca82f50c22141406e91f7085e49ac2c68a63103a3f8c2cb8591001207cc415916702ce0f9c248834789720caa137cc6b00720ac463e84550cce2aec55f83b908ca210c420884b103e20a48b383cf0d4e1244137805100ce05cc63c8c6d07d2141406e877504522092137c1d918d600e41588c7d08aa199c2328843103e0f3c8b384910d4e123c2bd859118fa11543338465108220a44218abd1582)))) (q (q (ReplayFast.packedGroup 6 0x295c0dc81b715260a545428203227a29e22acc05b00fa38ac04f8c5518a20b1472d885b22ca123c3c88675203e065422f8127242206f2230c85b0f263f14908829888bf3154628805d035e06c4402809b013202dc00a823705e615bc444426f832a06b47f28dec810720246d8407d80fa0ffc1fc80830c0a22d4041807d07f20fdc5ed8bd904de01f41fc80831176230c02d807d07f2020c701803501463f84421845f232639da22fc05b00fa0fe40418bd917b622ec1fb8035013e0b1471a859b01460ed63c98fb31de5020e03e83f907fe020c3338461076a01f41fb910a88b71ad42e243b58106199c334807d02830fe4762408380fa442402d807d07ee0fe4041814107fe00d467380a30f260ed49108cb6876b016c01a807d07fe0fdc1fc80830282028c7f08843076a47f49008466876b0fdc1fc814107fe2b8444683b508be0d1a1dacae107ee0ca20a0c0cb02a2026c11c80cb00ba00d405187931f8a43b414b4083916a0ed402d80350106028c7f088430f263ecc03e83f907fe050465b859b0cd6116c2334141876a01f402d8083013e03641ff83f9006a028c7f088430282464c67287931f8a3ecc22d8467085602bc313858f24620a6414d8281047202fc008801b1baa15bc10d83551465116e1fc83ff06890ed645a805b006a020c051879300fa0fe41da845b244237da22dc3b508b6016c01a808301463f84421879300fa0fe48c992211ca50ed622d805b006a028c7f0884300fa0fe41da8e2308aa119c2af8e26876b00d40518fe110861e4433a87931f8a0fe404f919300ba22e409383b51d85116e02d80350106028c3c9922100b600d405187910cea1e4c7e2807d07f20fdc22d44df878e189a0fbc0df01ba07da22dc05d013e116c6fb8e57096f15941d1903a88b7017445c812709be0ed45cf8b9b05890ed61d1925b154e0a62041c07d07f2016c01a80a30f261e447f08fc50cea210c45a8e250106116c1da83a31d890ed6712809f15610e56770901e858b01747f3408388ce1594762407d80b6020c03e82c5072a163402d808300fa0b141ca83b5006a406c7179019116a39ec0c487111fe10ed645a808300fa016c25b8cc2872b0ed42298455072a39e21daccc91176015c01a80a322ca3ea43c5878f10523e7c41083cf0ab20ed21cad1db1d050b1603e808300b60b141ca858d916a198c73d80350146114c3d08cca872b163445d42c5916a00d40518fe1108645842348e030aca39ea03ec05b006a0b1433380a31fc2210c23286510106016c04f80d90b860b14333803501463f84421846908ca11548b0889d072a292c03e45c380b60b14333803501463f8442184650b86194645a853e8b87016c1628083013e0364333803501463f84421846908ca3fe48b0878f1f3e1e4c7e2876d0b1e22d422a8395085202bc328818f02fe08e42e180511fd919460c7817f0b86004400d92732141170e05e80bf032a0a0414c87571bd23f946d643958aba170c286834500ce44ec26283f50caa154a1a2ca55194d0b1602d8083068a1bc445a8035072a19a432882c5072b1bcc1ca8e550486216c788878f20360a047cf84551fda3b0402883468de7339c65d91611f4a216a378c8b5068a016c04186f10cd233cc0fd8035014645943c5878f10523e7c4108a3d079d1bc629f901a88bf00440ce434580b6020c1a288b508be19a437880350ca3028c8b2878b0f1e20a47cf8821079e1a9c57c90870ca11bc6162845f88be216c65d83951ca9117e3c9878f1fc23f147cf884322c211a46738e251caa2bbc0dd8a06868b020c02d88b508be19a40fd8035014645943c5878f1fc220a47cf882110860f3c35388c5068a339a22fc5951c4a00d422f459588a640aa16bc57b05ad020e02d80830196027c0438b30810722d402d80830b2a017401a809f113a1bc471a8e0317b62f640518fe1084a22e442183cb23723d6473b46f188a612dc3318661113a1db47d4858f1c761bc42b08e0a8de3017412e88b9224205540a28e8517da43c22cace790b1b114c704803501423f84421872f08c5020e02d80350106227433380a31fc2210c8b0846508d2115404f858d1bee159472b458d884a01741e588b90b1a15945cf8e2317363d622c6cec309bf017445c84250796311c6248f588107016c01a80831c4a117e7fd8ec50cd2087e2b284688107087c02d805d013e020c21283cb04f6284a041c45300b600d404180a31f523f8463386f08107016c212845300ba00d404f845f04f6028c7d4878f1fc2208442183cf22c2163c330866909be052c0a28f5b0106448430186f30ba648546f844df94ae37c471881ad0372298222fc05b00ba00d404f88b904ba028c3c78fe11042210c1e791610b1e1984334858c843f016c02e8035043e203405e80bf070a117c7128c41188a028c8038fe1108646e476090f9084a201404d445f80ba00d404f8453096e10940508fe11086118c2ae83cb04f6117a1e5c0411dd10d4637184fa843f056402d809f084a0f2c020803f0106021413d8a6914ae45943b68193060a1a9c10f8e25187e310c72a8dab0b2a08ec101849102520cac53c83511501087e01a80a30f1620a48b286a7091e114c25b8fa90526157454284f506ae12d453c83e50406087a1e5c05b084a00d404f84df1c4a310462280a30eda1e3c7f0879b1086) (ReplayFast.packedGroup 6 0xa043088d99037a0024005807301f60a4c26f40f3806a028c3c886750f1e1e6c3c98fc51f66027c06c8ca9191603cc008801b03d60b0e91b8ef283d732a42c783c7043633bc157823b01fe0a0406e901f193206540d6860f19d503ce01a80a30f263f1405f828101e504b603e80150106016c01a80a30f1e3e7c3c587930ee6027c06c83b90eda163c09681a30472022c2808fec8117096c04f80d9101a32a45738ae519c607ac0318a890516407c3ef81b11932022c675423788ae47da0f5cae515ce203405e80bf0fbe0a041c28d9919320bcc00580f501ce33aa0d1c04b01b2142c02580bf1a4a0a0492f412d80b6020c03e80150eda165c2c7803501461e3c7cf87931f8a027c06c81a31afa322c6d38057066a01d411c812d1b66199411d83a3050202fc008801b2142086c0f58a3106aa0ec20f5c281017e006c11c858f0022086c04f8d7d1b660e8c1238b5516a209f4142835503d628dc2fb8a388347020c02d807d002a1db42c8859722ca00d4051878f1f3e1e2c3c987731f8a027c06c83b90922068c051878f1f3e1e2c771809f01b220340288063046e08e412d8fed240e32a457381c321c62a2211bc01b0022163c6ea821b013e0d8413e41c395ce1f7c17981b123f5068e05e80bf050218447758d9904d600240f981a3105242d47f6807517463884123812b065636fc0d68e2908ae3c6c3cf850310e9068e1408ca901e708ec6774083802a01f402d922f19da3af48438e5b00ae00d41dc80a322ca1e2c3c7848f10523e7c410833500ea0f3c8488239047e049c2c786a708ae02bc1d083eb08fa044425d885d10e616842c2876701e6020a00ac8b5002a01f402d80350386032c0a884250136097c12b805d07960ee48a2900d017e06840cf81a3050207f42cd8237186e2dcc22b87c50f7108de12f815105ad070e00a8151019601f46288c55084a0b0a00ac8b5002903d68b690de802b005403e805b00ba03d45d28ba103861f8c061803501461e4c0a58d7d084a2e945d0809f032a0e3c71485ad1b7e488c11b438f884a2e945d082c5046f48846fc41c3802a01f402d805d117237e442d801500fa016c07a805d117237e42cd8035199e1e4a00ac05b01ea01f401a809f01461e4c3c5801503860e3c0a58ee31f8a01740618281047608dc22f814b0a6e181211bc23b0a6e3b8c3028236871f016c03e8558846f08ec1c741c3802a016c07a807d08c200d405187910cea065409381c3029614dc3c58ee30f2608dc2b18195024e070c22f45638296027c30242378a6e00d4051878b1dc6027c30282368387158c1d181c28c0b09742128c5d18b2486c90445c386121b6a230c05d1172005402d803501ea01f411b84608b1b0a9c085446181461e4433a81950c1e1e4c667805d1172397211bc195006a028c3c886750c1e0e3a045c4572449005602d80f500fa00542ac814502aa00d405187931f8a017406180bd05020a2c144808b0476163411b84608b1b31346259006846f017411b455980ba00d405187931f8a030c140823b00ba22e4230c38f08c1131e89a8d8288c300d4051879308bf333c72e438f8b36397211dc665215d005602d803501ea028c3c886750f2601f404f8015024e06540de83a31d92109462e8c59058a488472e423798ba3164878401580ba22e402d803501ea028c3c9807d002a08dc02e88b90f2606bc0d8823b244207f211dc05d11721e4c91e92211b05005602e88b900b600d407a80a30f2601f400a8237a442396200ac05d1172065401a80a30f2219d43c788210f261f340d781b1002a08e40fe859b2166083407b81bf037a15741d18c590df107f65de8bc1100900560d881ad035e017445c8195084a00d4051878f10421e6c3c58ee30f26026c04c80b7002a08dc9108bbd17762f045df8dc705e63e4c06e85090a0e0bd4371815f0ade13f424783d101fe0c842cb859122d20ae207ac05b00fa38ac62a8c51013e03d429b842503fa396c42d878b0f223b8c33a838f00b601f471581fd1cb6216c3c58ee30f261dcc3e6805d006a027c22f901f050207bc133831d0476444411c923d013236c400988651bda05b6289816c847738ac42d87910cea1e4c7e2858f08c2198411d8239242508ee29b8c5518a238ac04c823b0c061824009819b0b9e1b7c6f6876102d9117e0ca885b0f2219d429b823a871f052c6d888651bda4854144901f032a08ea137c36104fd08ee7158ecb18ce1cc20fecc5518a238ac02e88b92446052c6f690e91b6103d602d807d1c563af462a8c51013e3b1c21282c51cb6216c3c88675242203d409381bd032a3c7a07ac07d1c56484422f805b013e315462882c51cb6216c3c886750f1e20843cd87930ee61f347e2878b18a6313c02e803504de407c140828b051207bc76d82670c2a184c14c82950cc208e4120823b247a02646d880f507a2163c30486e305e6131c8ae40f5806a0ee41e384910926082c34080f701ea06f40fe805906e109be42d878f10421e2c77187930ee631546288c53189e017401a83b9032a06bc0d681b1100a37b491e809b013236c405b801504de037411b842d0a0e057c179856f05ea1b8c27e848f1db60a0c83f83d100b216741c7445f80b601f4715809f18aa31441628e5b10b61e3c41087931f8a00d48b283cf091e1564140828b0512401c13d845f14c2)) (q (ReplayFast.packedGroup 6 0x16e28c9204803708e41578216802b22d400d807d002a39fc02d803501461e4c3b980871c6e227490e805d0196022a043c05b006a028c03e80151cfe39d400d8be317be021c90e8cc50f42023422b8011033a39f2046c05b00fa005473f801b1cea021c90e876d0b1e331401a80a317be1e8422b8e7d034a0c641a3408ba49602fa041c14b1171006e03e80151c0a2f8c5ef8e7f00b600d405187930f1e1dcc7cf801b01060a04308913504d238dc00481ed011648746629089011a3632045c7e31171006e02d803501461e3c7cf807d002a381473f809f0036014402e921d198a1db444e8fed2112163c71b823915523632041c05b013e407c0ca807d002a39fc01a80a30f1e20843c58ee30f261f345f18bdf17ba2f8405f80d9084a020c6c6814b247a225c45c823904ae38dc3ef859b2166373476f820d001607c435590e102c1020e03e80151cfe184403e80151c0a016c73f8425013e407c0ca803501461e4433a878f10421e2c77187931f662f8c5ef83c5010639f44328dcd244606a40d58e370b3642cc313848f0cc2022c2e986590dfa1972045c805084a0bcc80386e30c12181c27c85cf09961a142e24083884a38145f18bdf058a38dc2cd862b0c4e3a043aa87530381005645a808b0306020c045801500b601f407d803501461e3c7cf879310261f343c583b920aa0fec02b812d22ca01d40e7826501ee02bc14682630686070a057c03501461e3c7cf87930ee60fec86b8057025a1db48b2807517762efc123823f0b2e1644248812b0c2209ac19581731b8d0056045818300290236025809f0eda0c6c7f640158116016c041801500fa02bc07980830116005403e812507f630dc61d8011077205cc0ce808d1d7614140c4922c824b014400d801100b600d4051878f1f3e027c3b68fed0b1e08e40d140f3806a028c3c583b919c618445728ae7002205cc0ce8c99046e33aa057c05b006a020c051878f1f3e1e4c7e2808b002a01f4057823901e604b46d381250502483c14b412d87f60cd2079c239006a028c3c98fc5191603cc1409237052d02be02d80350106028c3c98fc51f66022c03e81eb015e0fec61d8c371b4e0494140828b0512449475f8665052e0a6479480710e7e1d5c2bd8a5d0c9e296a092c347018606540cf826e815f020c02d803501461e4c7e2808b00fa0b0c14080af1b66199414c839d038502be161828100b6020c8b2876d0b22165c2c7803501461e3c0f58f9f0f261dcc045807d077212440578c35187218446cc826b001207cc03a813302560cac0b98de2815f0a2424780a30f1e3e7c3c58829013e015c03a8265024e07b416b805703f215ec096909f042e0a9c0c480af22a210bc25a8124863315ec22e84db06510b5e02b81f90512027c0d081a3002615ec16b82a70a7e10ba16bc12d042d0b0e776808a84df378c2d68eba84cb099403a41eb8106022c00a807d1916016c01a80a30f261dcc00a807d01e60a04308826b02e6326419081c3831200320d1c219025b062413e40f3868e030c84b8ceb032a16b464c408b80b6020c00a807d013e0364406808b01e603bc096826105ea1b8c189830d006a028c3c9809f01b248ac13d8a1b1422283434f86db11523d148c882bb210e0e6c710412d81e6016c03e80150106022c01a80a30f1e20847cf87930f9a027c06c812d0032004402880fb038622740d18df883870fec728859b048642cc039848f0941068e03180510022006402d803501461e3c7cf880d013e459444e8fed00ea123c5de8bc1024e042c13781a301720a2c4fb82f3036e0c2c50841a394160a345088357076104b602d807d002a020c045803501461e4c7e2809f01b202fc915827b050227f41218df904763972079c08b00b600d4041807d002a028c3c788210f261dcc04f80d9101a04b405f80f3245609ec1408261098e0c6418689f1141a04bc07b90b31bf104b6045805b006a020c03e80a30f1e3e7c02880fb025a0fec7108da709923942096c035113a01d46fc812f1b0503ee02d803500fa0054051922b0f2503ce02d803501461e3c7cf87930ee6027c06c80bf245609ec14089fd098e090c6fc8e51025e28a2045c05b006a020c03e801501461e4433a87930ee61e2c04f80d9077204b407980fb01160fec7108c3b186e068c0318a890516070a0d1cc371876096c4068035017a02fc3ef8281070a02346cc8a890016039c07a8eba81f703cc096807d002a020c02d803501461e3c41087931f8a027c06c880d01f60fec7108c3b186e068c00c801b00c62aa42c783d1091e06bc179828b00fa04b407d83fb1876005402d809f01b2203461b8083006a028c3c98fc50f2219d40798e210346018c00c878f1042006c554858f07a2123c0d782f30387407c0ca81b11d76183c75f41af80961fca0d1c2d7017d03ee079807d002a020c02d803501461e4c3b98fb3013e068c2c782c281e704b403e80150106016c01a80a30f2219d43c7879b1f3e1e2c77187930ee63ecc04f80d901e608e40d783fb1c42369c097807300a203ea0d7c25b01b220346548ae715ca06bc80f80bd0516018c54441af95ca2b9c0e187df035e47ea079c12d00fa0054041805b006a028c3c886750f263f1404f80f307f638846d3812f03d60b5e140823b1d7d07ae710901f032a06f41d18ebe81f704bc05e80bf032a) (q (ReplayFast.packedGroup 6 0x20fc2ed83b3178e0e8c53945db851e185c33684ad0cb2176c54c483f83860b9416d839314ca19841488a6722360d7c1d547c79d3a209c0e1804508a20aac1568839004a0144033881d22e61f1412180770f021f1c022845121f6444240ec7c515b62b84567866d08a600ec40e90fb079d207640e882907d2171c6ce483985b60b9c0e1882704c23a7415383bf0f8a20e45678915127214042f68941107b19a45794839922a090c0c88b8105ca0b6c1d58bb1105b0e6c49b404585b60b9c0e1882704c23a7422c82ab05d20ab400a8b93184e2ecc56d8667048600b448a8393182a019c012804502ae2d2c0978a52904f3a7415582a7008e20b47ea8839015608742db818d104d20e60e182e505b606441d58e9d055220e45c98bf3073628ac0be832116d520e678c883588b20052416c1911d3a0efc00e87c5105a09cc05581c308b2005405f8b93184e2fcc1408667248920b674e804705560ab401283bf0f8a070c22c82a7043a08542f785b70bea268400a8667184d209e0e1845900ce00543e28b93182a309c56d8b4b0cce1bf2412c3fd0df920663338392902f0ff485a481185520a9c5108a2b067e28ea404cae104862eda400ca03040628823fecc410cf2317a0b6c2a9055a05b2105c1ef006e082a3f9c03d0f691f8e02490988a570aac153852a8f933a7c841882a8c6318c439344af809a0a9c1568029095e042c09390808f8b1eec56d83fd18291eee1ff8f3c8f67420c33d47a1856a0c8450f4533856a2fca1d2c0311f4d070e5c4853317ca1e845a281c315a61ecc5898fbb1fc2210c1d291b88f67070c569853305ca0ba43d947b585560ab41df8ece83871e845a2853317ca070c2ae8b890f6a0fdc1ff8bd3236a2e240e1855d0a662f943d08b450f6a0ff45ec812f00da116458980d90f733eec3c886750ace06fa3dac7b917a61ed45898fbb1f4a46e23dac3bd025e00ac15582ad0092009402880750f02109c43287b48f73115403f88431fc2109c7dd886516261ed60be8b648f4314cc5f28455038615743d083bf0f6a2b4c3dc8fd5008a01345898bd307fe3ea23dcc0670f411ed61df82ab055a00fc76747a197b21e84569821f8956087a3d0c53317ca2e2422c868f05ca0b6c174806d02f22d940d9819b07662fb439b818d1626036444f89f90e9227ea3c4c519111d1dd602e85588a6715bc0e143a580ba15645e983f9063322d45ec421f807e052c18c41c385ca0b6c1d98b8903861dd458987a10f6a2f2c15482a70f1228b4512821f0dd61a940c78533014a3f8442187b910320e923dcc75508ce114c5ff8bd8843f29343928bed17ce198c3dc8843043e119c1fb845321ce2f623dccf9d1e511e865c481c30f421ed63c48a328f432e241cf8bec8eeb06340e182e505b606441d58bcb17120aac17482a9054e0ab43ba8a1f145a28ac46c916b0376011c4f9802500ba055a3bac191179605f41908b648a672d140e18b8905b60ba45698157025e27d20e1c53303222e240e18be50a662c4c0bf8b65033614147f2818f1689070e29984590a1a064458980d90eea3cdc601844d0e4a2f4c5ec853507720fe40e14533971214cc3c4c56517d91dd606c8765802a3cdc5e9453397960b9416d83ab08b214cc3ba89890eca2a1a3bac2a90eea25dc3b28a828eeb0a9c19d8a7b12c61d96055827f24160362299cbcb05ca0b6c1d58b8905520a9c5f6839f15422a944c4833f150e2ab429986330a4610f2398c5b3214d189622384a71d22189451f472f8d7a1a52395c5b322dd123625a848c8e4714342b78ff30c33143422684ab01d63a4438f86188e3b163c7c046fd80ae027488a90b48df33a7466f46f387ee46d2378c41921a91b861fb87e0826b1d8409a46858b7a449a32dc03507f2196a32ec05707f2210c4208845103e20a47cf83cf1d3e01dc2c785c70472180232dcf230cf519462c7843a8c4b163c312461b8dee1a52250c19b10ca141425045bf9ffe1e3c3cd87930f9a00b409782b5211203e41fb800b0b7e28fa309ce91217e117a303c58f224d181620c91c08b4307bc89a915305020c74901459787fa444a2c8c56519c116361fd911280f304bc15a80dd00f207fc7bb80f88ac70c846ee4559877a010c7ea453f832a16b228ec4211bb1142e2b28466882f010c20b8dd88a0741c468745019266080c49f40f9806e0ad407c420b856a082a26fc4db19fe00dc69744db806600c46bf44c9856a3b7405344c796b62d6417944a1884e219c2a444918e321c7c3198fa288f705ac0c94461889a1434392856f01f5057e06e815e88bf1c74391442f82be058c0058429885a09b21e8c361021502460488a688797114c8a14233846208cc179438f864210a42158fd28697107c2ba8f04858b110c16243298e4a1134322431b86fa196a18cc2ad0b190b5e36886cd0c0d0b1620f8f8c8587107c2ba847a803704bc03d801b23e909be3318cae80cb019490b42698642454c005815e84c71c441cf834a843f198c10f41f383e63afc1fd8cee83e70fe41ff8ce883e320a48a841eb986e0fec57241cf860e20420e1c48f1f8106a63888fda83471034858419d8b1e186a095d14f08c9049619086e11f15044e2548f7281f700d429a848f22c503ce02e80cd079502be22085711b510236121851d10b5021e246902e80fb017406581131f09) (ReplayFast.packedGroup 6 0x38407880d92276066411883f704d244cc565919315d21434312860b228109a607080450386116407880d9227607ec059885b0f263f143338b9b10120a6c1d18c468463038402281c308b203c406c913b05b607ec17382610166216c7f088430cce01bc8b0880904f627f20ccc06f08b200543e29161182903c607081c30166216c7f088430f163b8c3c987731f6607ec333806f08b2005402282e505b60aa4153805d0eea2e4c8c98c21018606540d68b6b04f63ca4134870901e22fca070c0b310b61e4c3b9924a816701140378b330386199c22c8015163a2c0c30880e1203e02cc89d80bf1642017455e91c907fa163c37e88bf15ed02ce06c80b30ab10386022806f166618440e1866708b2005458e8b0305520a9c140819904622c2c13d8edb1e1a221c3f48f2901c20a64384846f163108c602281c300de116400a8b1d077a2ccc17282db0d120ba4156920b009e2af4118913300ce2c820ccc61105560a9c42188491f3a3c047e28627226a0a5c2c78b0b0472013c10d4085a02e0ae2037c47b00de0dd404280a51fc2210c8c9839518c214340c78b5d02fe2dec3c58ee30c2e06640228459203e428c7978195185e311c2a2902a872b0dd405287910cea06640378045038611642b283a307290dd602281c306ea19a459c43758386011417282db076601bc59c83a30aca02140cc844d02fe2bf40c78af70c2e18cc1ba8b2d112a18f6336898e8c670b94174812f157a017406181b3112a15bc4c44199810a1c9433680850386185c226863f0b1e30a413881a308f60a040378199014a1e4c7e29251052e2f1c617824323b22bcc5ff8c46833311ec0e1828100de011459c81990aca49447fe846888f702140e186170cc219a423d8c2f0e4a068a23dc1c30cd219840428617008a11ec59c8af3089a1c945ff863f188e163c1fc876c88f70ffc0e1866900de011423d863308aa158445a8fa9164118ce30b8c61188e11341df889488f701bc022865b16710fbe017865c83330fdc30b90e70346066459041a3889216d431f419987f22c72042c1c305ca0b6c1d5806f008a1164042827703320e6c1f781a3077e0b9416d83ab04ee019c9058fd501b2012c40888a10c7a11ec86641a3838601bc1cd804508b20aa459080a51fc2210c0d180d90d8628ac8dc8321187a1e245b743ef83320114042827705ca0b6c1d581a307ba070c037819907360114042827703f60b9416d83ab08b20aa415380d911b620445108a2b0c7618cc31c863d146a28dc35486c30642070c3348045167202943c5878f1fc220a47cf884307dd1b0e1fb909d0f890fbe0e1806f0c4246e41f783350bb71b0c74f43ef95923bfc57441a3838601bc1cd82ab05520a9c020920b12ba25c419f89930c7635320ccc0450386021413b8b190332068c5fc805d0ab22fcc1efc03507f238bc100c6690a35068e02087b483332b5c0cc81a317f106660228b1903863ffc7f08843013a19a40cc41a3808a2c6456b8fff1fc2210c042827700de0efc0338fd5009e2fcc1ff91b923aa3012042c04503462c6422c81c3008a01bc0d182e505b60eac04280d915ae20045084085810a0aac156805d0f6a00942ac8bf917e60fe42128938810b0a9c021804117e62ec45ff842517f20fe43b68a13010a02420d1c4590386011403782e505b60eac15582ad0736284449b80d900ba009401f81930a26113478340f187660da2037c045160601bc5c9803501463f8442181c301e22ffc5cd8453107103c60228b0300de2e4c01a80a30f1e20847cf83ef0386116415380d915960ffc8bc83cf091e163c33680f104e2085c1ef8a0d04722cfc07b807a81e32b2c17382db1702098484381a3173501be0228b030386116417382db05d20a9c2249013167e00c47dd878b0b6a41bc20c80d91596055c84e8b8104c2090c5028a0913fe233c4f7820101e201bc3b343ef971e070c1f7839d17550fbe0228b8f05ca0b6c1d58459054e0fbc2ed80d9007e010459f8b81056a09dc53b45db971e070c17282db075620445088639104e28da1f7c2ab055a0fbc01285db00ce2e6a2edc04516062e3c052878f1f3e014417282db0756116415582a700ba03645658811142200a41fe80770c762ad413b43ef808a2e3c17282db0756116415582a9054e0efc1de893711b625744b88b9b1726036419f83f91326260c31d808f1ec501160228e9d08b2176c01e82db05520a9c02e80c51fae3f5405888d911ae409493388db06761fcc00a8bb307de2fca3f9cf191c2a2ec22edc0450fe600f474e81c305ca0b6c15482a70bb6207402e80c51faa385446c88d70756236c19d8bf907f220fe21288dc907347c4413c669175520765c9803d05ca0b6c02e80c51faa38541d58bf30f8f0e6c46d45db83f6011401e805d018a3f5c92640458322070c74e8827008a176c17282db07560b9c13087c7171e2ec41218a0310030e8c0cc47c783863a7441380450bb60b6c173826105520a9c3e3839b1702090c4ff833b14011f1e0e18e9d104e01142ed82e505b60eac1738261055228ac5018321048605f45b145db85ca0b6c1d582e704c21a4434382a715962b3c56b839b142220044088a35016b18ec2e2404581560b6c173882704c23a7415582ad008a11440548839004a014403380b50f8a20748b987c7176e2e040e182e505b6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3450a84b88993187c19244b999a600a405191bf0c4200547468fe11086334c25c800c898f0ff41ff8e9501e23a32100d1bf001a00bc1218201072512e604e88a31d2903c67e5801101e112be12188188927114c1fe8a6c8917107c23b44898746146a205c40b1f1911ee20591b688df03243d8446b882646d21e9c4410af2144c253853508260f4c35a83bd1e721bdc7ab446187f244da215cde91b5a16b476143f1943228743118a16871f49cc10c438d9e9e3eea1c2c6a7108220ec42184270a0a151c43291f703361bb2132c02b04c90dd60d6855686e34354174d06102dd0af602e80c28557043c1b88db483870ae43d1824c83330bec07b82bc83031b242c087d28237046408d80bc82df0ef42238894823f02fc1c280bc81db122c08f80ec82db011460d414f871a3a7a070c37d01530ddc383408580ce0fc2037c085033201bc022814f163a2f4c0548adb01a23c640c2818102de2ecc5f98b4b01c22daa054c06d05ce0b6c15380a91766098412180c713fe06045a581850a6502a62db80a8829f01bc0cc8085029d05ae02082e8829f185c0a78fbb0f163b8c0188045089a05cc5b5818917e60c84092917702be0a0427f819520d6030a0a7c375169502160cc816b029e02140b6866903860e3a054c2ab054e02a21c7d18b1671070e0a7816d0cd205ac579819902d6053c330808502da19a40fd838f0386311a1c7c3ff0463459401a8fff0f1e20841e786a71f3e1e2c41482178bb604b20b6c19902d6053c042838f02da2c4c569802f008a0aac15385b7042e086c118827100222d140518bcb0f163b8c0b98b65024a0c841408fc902bd0e3e56982ab054e16dc1c78b1301533c6413980a904390e3e11c802f07fe3e840288057115a2f62042c08506eb060c0224085810a19840e1c68f05ca185c2e88dd71fbd02161ba82db05ce09840e1808517b1070e02b842b005e0ffc022838f00ee1e047f080a308c219a459c816f0322031c0e14461808a11260c38b12871f0e3c215cbaf0cd22f1a1c7c617008a090c5a2844d0af606245f6868f05ca0b6c15383ad17960ad41c78963154222543a4873715450e3e153855f0ebe2f944ae889486eb20f4569414f808a060c0a7423185560a9c025821a82db0aac153804704e608520a7c16b02da22d40a7416d805e00e4562414f82d606640b68375071e06440b5819902da0dd41c782db05ce09843dd82a7029e2edc5a6823117f219b415a8a6e829f06640b58045054e053c5628acf15ae19b415a80c7144d053e22991f11086207c1e683cf0d4e21147cf884110520ee402281b500ae0e4c74f91511d460c140a78875044e12e444183a10f4e07fc1328138871f2af45898b21208e2c2a1bac16b0f7606640b681fb06ea09cc55e8b1315ee2c841c9809d047e210c420881f105245e41e78e9f09260e821bac2a70b6e462c10b8abd15a22c820b6c8b50f7600d402280a3202a38bc3c9878b08aa1dcc7718c3d034a05b42308374855b0aac15683bf0eed05ae1c78011004e00fc020816a87eb185c226889482d7068c02280cb08d60fd40b58af7084a10ac1fc88b5164110ae5858045054e288c15a8189163105ae21588b5169a0fe40b58e2e88570114065846b085622d45b783f91c5e19a45bd442b81461e4c3b98045019642a480680bf032a0a047f285ad085a3b6c5e143f5808a42a45898b4517ca2d941cac5ad032a40321c7c34900890dd65fc838f16dd0ba615582a70b6e3532134c151084a13d20d1c187008906660378835184d03c622480f080df01bc0cc81a2846320245ec41c387760ff401682a9054e27fc50080770f02070c5a48fdd16d1070e15a83211679068e03783bd05560ab4012806700a21dd402282e705ca0b6c17482a715da31045f383fd03462f14130802d048601dc3c08fe110b62ccc06389ff0302061426382b51811068e03783bd05560ab4012806718821dd4576805103463edc59941a3805239a20ccc4490b6a4172078c5b5091101be021806f15da010c0278acf00922af4013804d158a11240f780f104ee2b5c87d84c881e3185c83c866d06ce068a037c06f009a2d14078816b8cd22d72078c04f009a2d04121802700220e4c7e58b4c80df471403740e185520a9c3d040b384860cd2042c669188d01be5f3804f178a0124599885b1fc2210c3c98fc504860044037866918c901be022809d052e310414088bd080a06540cf87fd0b5a2de2022c45905ce0b9416d82e9038601140378015010a2e9c61383bd0eea036457680b31faa013c0268bc504c2131c0ab8243025e27ba059c06f010a116400a8c270eea2bb45d380b300a2019c62083fd222612bc5ac4085838601bc22c801505560a9c33380e1010a1dd45d9804101e21e4c7d9825d247d03c605280b2810b02cc81880450386116406c80e10166199c037801501e211a48b084651fd6157422a808503322b8461e90190e12143482f408588560b9417483bf00ce44ec4508fd50502009c0518ff90f263ecc7e28627148a0a6414b86a1010a0fd41188649087a153c0b581b284630aa41538a2f144e293c19d82b910ea22043fa408585520a9c3268655145e289c528833b010903c61fb90e707ee070c0708667033203c43f08bb681e303840e191330fc22b3a070c1c30cce02cc022845910b61e4c7f08fb31086) (ReplayFast.packedGroup 6 0x6346c381871bfe04bc8f6849286a33dc4785406b88864332034c06b00d244941a84349807a031405842eb80ba203404a8097023e046c43f42c7841e0c32160c4510a1a4332117c6630035083634f8bfd0e2622a2103c02d00e500161068005040d08061908dba837f1a0c34585c482df04642a681b281d70efc21e40e385d60b74130403fa31637f200fc41f2309006e071801f02de39cc01f8e850036364c5f68bf10c32005200fc16f1ce603ac73d803f1d0a15c46a3801f216d03ae01f82011d09007e00d8d93007e3a1407380eb0f1e20847cf878b1052351c0b78e73006a2fb45f8834b083e304c7438ccb00ae0fec7f68075113a0f3c1e68239024e38ec2c7848f003e13d416082c7096a43dc817863307d505be00d8d93031e08bc01f8e850036364c0c181bf1f7a146c0b7827d02f23744314841d06420364507422f8036447c6c941bf888e143445f84b3077a063c05791410d6a1bdc318403f8036364c01f81831c15058e7b886fe807f00fc73d816308f63a020b1c03f1cf6006c6c9816307ee3ef473983ff17fe332a0b1c03f1cf6006c6c981632372210c7f0801b1b2642dc0c68d4682c741a4739403f807e351c071c01b156d00fe00d8d93007e3a0485e8e73006a2fbc5f581791ba214146a98ccb07f606fc70590b7033603d48b2876d0f16038c35384991dc608dc42681630b061bbc44c403f807e332c1fe81bf1c1644ac8dc41bf8036060c6c9403f8036364c01f81bf0ac20d2470541bf88ae3cdc73983f91f51006e00d8e731e6e06fc11787c5003639cc22384dc845f1f146658e81045e0ff48738e7a845f2fc45f6801b1ce63a040df857b0f8a129c51f844707aa004c2018e850fd2351c0b98dd1045e332c01583a503e239ec04283ed0b12130c2dc87610b15100e25384470a1a3a4485f86b50b1508be22984551cf6456c74241bf8806006c7398f37045e146c70587e91a8e1f4c00d8e73199606fc7408cd7094e1f8473d8e3b00ae16fa0dfce0b0fd2351c665812f0fa6006c7398fbb0f223f8433a8843037e1e8c74241bfa37215841fe81bf0ace39ea117ce0b0fd2351c7dd878b1dc608bc742886502fe3742117c22f1d021fa46a38e0b003639cc21d8ccb0f473b5c2cb8e7a8807006c739840307ee1fa46a38e0b003639cc88984051cf5132602484c908961e8a3f4c01b1d3a39ca3e9c01b1ce63cdc3e2822f003639cc8da80d88f8b006c20c8e728f6b015c249461ba05e05ba117c01b1ce6100c117801b08d639ca21dc01b1e6e39ca201cf37199508be6a386711c16006c7398f3907ee100c8898e7a81f7123c862407980ea1e343c0401b8036382c3ee801b1c1601e40c38d4680f33a0407d8ccb0036382c03c8e8508aa00541ff857b007205cc6e885051f760e943b691651fca3f840f8858f091e06544218e7b117a1194140866108761c94092851a80f300542268e8107fe143482d8187219a12d46a38e7b0f1a015c229882b07cd006e07d8ccb00720ee40da812f0036113c1178e81002a0ffc0be8dd101ba0954742850d0322146c8668e7b00ae3a8c46487810b1e01e43c187691c763a940f68273008e40d2117c1b508de006a07dc0ef1aa63a0407d801b007a064428d84c7018a08bc71d8e7b056a0fe42128f9b232a288a1cac1111ded03ee07d81731ba103ee8548e85030e0e546a3401b9a8e382c01c87b519961634097861b1cf602843b690890f1e163c0038f9f0f363a9403d82031c76006c07d8e85040218be8e9844d002903ee0508fe110860efc07a91b91ba23a0428984410af2401407d843d0cc218bc384860b1fb63a1a3dace0b1a8e1ed4742861b007202847f088432372354c74047b59a8e2fb45f8850d0c36300c73d8d531d0243443b686610b1e197400a461b8c361e9474083f917fe39ea3d2c3f7236d186e66583ff07f63a0423d8e7a8b170ef422391410a6a162c30d405f8136025c02f90068f470ef48648324899310d426447a18516030a186c30d05951e26188919c8eef083c86c47318776015c1fe91708dfb019c89d834701b1153e01682431df509560cd854e845f0ab4117406584aa019211bc3bb046d1aae06480148a57013c29541998d560662376c4412309136e01a84da857f069c15f40f3884603ca361c04517411a260378c508cbb11343d2432b85420caa32dd0bd03250c8e19191bf001918ce2e386710cb11896121802910b63b7c3c780091cc90c8e19188351d1e189474e8d508c4b3a5c41a8e8f0cb6384c3198cd507fa444c312465b9d2e114c41a8e8f0c6633541fe802900ae3ffc3c5878f10523e7c20c90488c6720d479b8e8e8c4b111c8098d9a86470f7403383228bb7157c28d45d18a7a04820f8c3fd08ae14140508fe50f1614f40f8454f90ca15840979020840310248ad41218402153c0908d4f040246fc0068bff1d2a0f7c733454f9e6e3a322a3c127117114ce20e901c898f00540628f188243080401e8c07180a031402e9025023e048225cc02d048601da100ccd3116a3a5473384b91d42301c60284c71d1a08048498e42898f131c29945458b521cc2263c4b91d42334c8df800d098e334c01480a30a8a390c25c8ea1180e3014849454599a6151402b88b51d2915163c78f9f19a63fb41218e66897346fc31084b9002a3a3225cc4b90a673a746a744b9a37e)) (q (ReplayFast.packedGroup 6 0x6142c140818ae62f7c0378621010207ec04f827a810302041f88b130066156418c862100de47745ef4559810218840378bdf019a0fc4589803301020c66569862100de2f7c2219077095a2f4c2c780a30f1e20841e783fb06310fc6040862100de2f7c064862100de30345ef40818ae62f7c022844917ce15cc5ef81a3054e00cc05187931f66162c0408203045e29f2040cbe70ae62f7c01980a30f263ecc2c5858903f602041178f288103163c0d182e705b61c2431183f114d6098404085588b17184411786268b1315cc2c1c01517a515ce0d1900483af075c05e45698ae6069481344878052121c0514567844e070a243cff50259120e31c8739132511de05580d888430e741d18b8e853b1fac7808eda838f108423b41a38cc219b433881c7053a068c2414185818e3c4c7db8184890719843368671038e0a7400a8e9d18350a763448015116a121c14e8b270ace2b9214ec29d0ad22c8455c8abd0776114c02b83fd029e02743088843108247247ce8f0114c620a486385811e521ba41f3887d0d42120c43445698ace2bcc308804503062b1401881a903122b5a2b3cfff0f263ecc2a8c6071de513760149014890f2b6c58e8c1b113e30520e3c66d0ce2071c020825d0a5649642f6801502ce05b20e3c6710cda121c01e801500ba40943ba80c502da071c5204185830a09e2243c66d0ce2198424385510eea13722a8c27b008a017406588d31fa9121e5ff86890086009c24384dd002a01146178611035206245f944dd802a306a243cb2716422c2c58e86110b360fe478b44358aa20e2409187370d1a132a1f6cfcb0022101c1f684350c3e0f541eb848720c913161b9810f1e85057678081ef14c61da40ae915289873a6436d438d8ac20e3224cc0351f2110ee3838f2088670ef421886430b8910561bc83b288270c1c36d440d819a0052205c37b06f202ea202c8a90db5100e45788a910e63dac2d2867d09290f4e20f80d88773005473843a5886210e4322438591d2235414788d0864b1b5c82885688177017405d42c18b6e18020f8c307044a09320cfc00d199a0ff474441478faa0932090c1e7076103d6228863e81ab08940e74085864628540064069860e215a026c06b1bfe061c034812101ea32fc0358dff1a7600a40268d870582003422a81731b92141406a8e6303e2130a026c0851cc23ef4026841500190136042804d1cc1035607a8cbf00d637fc06a88a1032a067c7c48dc8810b051c0428d3a828f03d4034812100d637fc06a82c10876398c4508183032a067c0a38d86858303543d84069858203d40358dff179e2f2c2bb83251cc210ec731850d081a01a2192c06b1bfe15dc5e78bcb070a398c3f28405002201a4219851706490e1607a8cbf058200341fe80d508320e1425386850c0a09fc5094385979e2f2c26442c180d6124c6ff40f580d637fc85480f4834f054484a40f5884a03d20a3c5ad1b9103d609080d500ba01ac6ff81471b0e021469d806b1bfe40340b984dc81cb15fc00640859a9601ae06a80e51cc201ac73181a7087603d469d803d010a2f3c5e582ea81eb01ac73180e51cc2069c00683f9010a035446e80f4834f021422080d508ed02160728e6107ee069c2108085197d069e0728e6100d6398c212843a81cb01ac79b81a7082603920d3cf37197e01ac73180d5236a3ef469d8d870b2e45fc006406b81aa335c006806b1cc2129c79b8ed720d2101486a8cbf0242361c69d8561025e1ee2035c49901aa335c00683ff00d634ec0d3801481d7187c21e405f900a017a06ac0eb1a760b0473080490ace0b0473080eb1a7646d41ee80d501ca03ac0628d3a858303ac69d80c501d634ec16080c71bfd0b0606a843b1cc632fc00680eb1a761aac0d3c02f07fe0ee45e68bc9058204848dc912f1086207c8bc838502fa372206ac0eb1a7603540698dff197e11ac730808507f6069a075c3a51e6e03aa1d2c3a50816398404f80cf07a50e9665f809f001a03642018e61087613141ff8e630306361c8ed81210bb60e92205ccbf0882033c6ff806b07f6102c73140eb9aa600345ff8e63019603aa201c00d009a3cdc6c3800d179e2f2c65f80d90b0615cc82d817301da100c76b80e48807129c2018a3e8b0704842ed8d3b0b0616241fe90e71cc5162609084550749160e090845507ee0e92262c45908a61154731862f0241013679b804d098a159e84c8e62898b11647de83dd01c903ae6ff845908a62f3c5e58e61002a0fe4075902b0eda0f0c21c866123dd01a6262867900d23dd226ec53f1b91130e1fe83a48967110c3398f78834f11ec7314069834e01a224ccbff197d086613982188813033c23c438588aa15841c291b8810b01ac2378d3a80d70214731806b010a398c00683bf01eb0054075d0b71fc2210c8dc83f50241021603691bf087501ae0358d87081200bc2bc90050956456c0bc8121010a372485b80f50f1e001c7cf8075024e177c27e406b881200bc8448fbb00a2001c8b2878b088215e48028679091e3b8c330812121be372428980eb0a6a01ac30587091fb60c8a1e9c3d30cb5124e0d285d5019e479c32782c28877124c65f843b225a003422983fb005e118c791882b22a212d428d905b0abe0482249ccbf1bfe00341fd84930f6634ea249c493031a361a249c58d087734ec006802f00ae) (q (ReplayFast.packedGroup 6 0x23ac8cf906d114d038e0718079030e060c68340e38cce01bc03c80e3030e2cec8498d7081c7091c086807901c6061c69c40e38cce01bc22988dd00da06d41218efd11a21e043bf8f9f0bea17f42f480e3103e20a442288e511d6239c8b39151079616748a58325091e12d42ae88a70a7613dc43d88ef0286054c43786cf04420bca123c079077a061c6ae413983de090c398410d8a2e0ef41df857f027101e628b83bd077e1f9403c810d027307cc75683fd19c104363f280790a2e2374086813911ca091c47485f70bc217ec47588e711a24684453887b113e463a123c43907861984333806f048e457c84642478cce0ef400a8eb8827323741de858f0bda17d447488d10cce090c03791df1866393c099d0931d71043621c83c3077a0efc6708ce915ea2bcc3c6884322c219843338cf3231a423203cc7e50a2e06d41de8023002e007401083bf1d663afc67781f3210e237472e8079119604cc077813911a20e14086824711d6052436e84d5116223843d3919a827308e4243410d81de232c1e083bf11a2091c1c288eb0dba22c43d3886d233604e42b588e1021a14dc265438591a2008c00b86e30be217dc4748385071e0a4c85588da8267237403c88cb077e145c75f83bd1d6606d40118017003a00846d981330af61e340a487810ada04b4435823911561b7447585f104360e3c1f84079877e145c75f8057077a3acc01a812700f11f9641f857f802e007483145178afe10c47c740eb8a2e03aa044c447094e02223edc1090a691f4e08990be89e71b3427947c58dea316a346c0f70d191f061898f4c8f730d6418590aa8a3325643a8895686eb14641ba47b382320e242a681790365126e34e86da827711f409d884f09351e8e54e87b703be291a3bac6a904560e823b2cf510fed0b5608882d4852f184414b472186c60b1a38dc1db1bc90eae18983aa8e2707a41d846ffa172030a377c0710cf11b5e10180710acd1aae3d381388d1b0bec8ab468b9de2455a319c35b0c6519e6354820303851316364822b0989196e0f28ef88c8b44fc7b081388c6719b41d88631830e09f2317c30b06aa0eb21b6c36d044a0bfc86946198c2e19b432b44f589fa13d436f8aea8b47168c33b85a685931b4c16446078c2e11348af8f210ec23c1a302c5451e0d176e00a8c948aa3199c2a845d5a2aa216a2dac4550abe16be0518fa522b1166e336911a8b17199c0374589a0ca449a252c761094a40bc8a045458a1e1512288c1ef05263c0a245c439086209d414e864288f70a7413883a4888b2e14437444389d6260a14ec71b0e423c8214bc29d052d104637b9002833b00d4392819d0c7d0fb6081823480c30184208809885d70ff484240f19e0e144428785af1f0100160028db705d622d46de83ed191e00146dc802f07f603c46849165090e028c11f878b0f1e20a441083cf0d4e110c23584451b7d11ae1d08e9e888b110c1628dc0888703c46848db907da323c01780a31fc2210c45a8dbd226646fc6df40f181e2005435584450915101e079801487db00146db83ed207a14cc2638dba87db22d46de8db91a120fb46e0906f1b7647a46df85890b290fb60028db71a120fb42df8dba87db22d46de8db907da36fc333859487db00140798db685d71a146dd40f1800a462c6db400581e236fc002847b1b7900160788dbf000a37048f480f11b7e00146e08c8f1b72107c1758ee71b7603248438d0881e300146e083ed1a1200cc42d878f1f3e03c46de840707fa0fe4647906f1b75101e0028dc107da34240198db910b61e3c7cf80f11b7a162471740f19b7203c45ff88ad1b76323c028824307fe01da1f6c3ed116a36f21f6c0051b820fb483d8dba87db36e401d83ed191e090c2c4839287db2d845af8e8a85d7110c2da91b2800b36e40028d0905d60fdc1f68c8f005a090c2038dbb1daa163c2358dbf082f199c38044079b720fb46478243005a166c6e186650e010fb617583ed1b7e2ffc6de83f90b150fb60028d09007a0bac1fb8b6116be3762175c0051a1236e41758dbb07da323c3ed903d1b7d0fb63b18db885d736e41f68dbd05d6323c0168243080e20646df4407800a11ac68442eb800a3424062841d00922d845af82ea87db001468484071daa435422585ab0d760ef45b08b5f07da41f2002cdb90066105c6478fff04861e3c7cf80050ec601dc19a8dbb00a23f2c6de40059b72105c6478fff1fc2210c3c78f9f0f261f3412183f70baa36ec096859b093236f43128005091e229409382af01ee0064008810b1ae517561fb8c8f0baa0fdc6dc8667013a430c6de44178bb600cc6dc8bff1b7a105c6df86671c5d105e2ed889d1b762d845af84168bb70fdc5ff8dbd1e6e36ec1fc85d5a36e36fa2dfc41d0fc1162e79b8dba8a43149c2908531155d16263348dc28a53300405e42238a52088a2c1c69d08fa21a22acc6a506820ae2295c3110d66413486c444988fa03dc24d413d822204f21f8c6b3202105a60b4833086331acc18882ce8277044409d42ad822211f407b84bd1e8e04ea0c2c7c11e2505760ae8842810315cc5ef8045089202045d7857317be01bc310801517a6061456982ad17b20ff402b8318855b15cc5ef806f0c4202045d78015055a013c5e943198a5608e484d41858ae62f7c03786210ec902062b98bdf008a01bc31080811626) (ReplayFast.packedGroup 6 0x1e421c8431002e007475980d90cce3ae414e863f0bba303a059c3bd01660fdc61983bf1d5a30bc21880170782007407180f307c204340c580b70a522384670812307fa132c8c28eb283170efc4a784350239043605983bf077a3ab407983e101c603441ad801b003e01e421c801d050202fc32f8659086a19c4336898701b209ec146825d124103ce07180d106b6006c00f807911ce263405b895505220a344ed89270ce219b406c825d04f5038e06883bd01a603cc07180d106b60ef46f0801f1aba01e470f8031014e1e3c3cd8177091e149c862810d121606ec4834177877a30cc61784310786008430940f381a20ef40698de1003e357403c8e1f1d6e14140cd8fe501c7063c6d240d382fe0342059c01b003e02cc13d83bd1aba3ae41df8ead01a202943c78f9f01a6038c67080f31d660506229811f8cce40fa071c3bd003e357403c8e1f077e3ab4011801700ae422419a8da504723cc2069c7930ee63ecc3c58611077a007c6ae8c3300f2387c1df8ead185e034421c858f0b76189c79086610cce196432b8eb305021ccc0798d991d6e33840048237211237840bb8da481670ef400f8d5d186601e470f83bf1d5a30bc068843908620f0430c8271053a19b4727863f00663e0c3998eb7014e1e3c7f08f9f108602cc67091b923d23aca068c0d101a6198480240d3803601e406980d1077a038c0a088e91c3e033465783fb083e2682071c0d1003e19cc13e40d3877e007c6248c47023e09f2068c07901a6011421c83c3077a0efc07180d11c4e2eb470f82210b2a00d485b86610f1e20841e7858f211a0052068c0d301c601e400f80450036062c00a81b90cc2034408f41b98a360e6c0528fe110861e4c7e28079008a007c00e83bf0b2a464c14c8ec30502030c0d687230325062e00f807901a6038c28d83b100360e6c46d80d9014a3f8442187910cea1e4c7e283bd002e00741df8ead031619848b0918705320fdc11c82810132030c093910283170ef40698079003e006c61980450282199c75c811fa12609da071c3bd003e357406983bf1aca0fe403c8d290a36006c1d8839b11b6260c21280d881a7007c6b583bd1d6600d428d80791c5a029c3c886750f263f1462c8c5d003a006c00a83b10736236c06c80d3018606540de8127117209da069c43907860a0414c8661211a16dc13b401f81a6038c00a801e81c7038c06980791c5a005c0dc8e150316047c00d41b98156006c07180d300f238b40c881b78a360ec4416418b8862005c3db80b082f7032446d40d380f2034c2188017019202c43db88da81a7034c0c8851a81a7007c03c801b0736034c65780c900f20efc71383fb083e23720b4cfe91309007e07183bd1d66007c069c0d30862071a00fc079077a387c0718eb30192007c0bd8168803f038c1de8eb30192338403c8e1f0316007c6d2418b80f20ef470f818b02d3006c1d8811f8f8e146a00fc01d023e02f4218812f1196046c00f81b2828724dc19d8932821b06e40db898881c7006c22c8079077a043470f801500f2043407184310322146c1d88143195e03141a4902511b618e40b488ed067a23620a1c079077e04347138453077a387c071866123e221147cf8221005e015c77e80771bfa08e410c410d80f2064408640e381c623a40558940828301e428d83b10736263a071c3bd077e199c07182210286050475c422180f20ef41df8e2707f2387a0a1c079008a03440a140e381a2199c03c8045077a038c70f8eb90287122c086c51b0762050a071c0d10cce01e402283bf01c6389c762848b0442146c1d8810d07360e62071c0e3106a088603c804501a2122c1d8851b007e050e1cd88db015624da086c079087210c424586410762163c288893681c7034403c8045087210c41e18835211a038c88d85b31fb1038e01d81fb01a201e402284390786122c846851b0762163c1e78821108a10c421b84910796157429a818d0d7602ac16888db11da0d0446b40d18872457a03cc079018e145c07180150cda145c071810d002a10e406885b716722cec86040d181c6043403c83bf0a2e03440658c81005e00546b58d6516762ce400d8439086234e477e82430f020e4c40f8661079e163c0a140d183e603446b583f91ac9086601180170b6e0862086c0e3006a01e428b801700420efc086801b0442395c42d80cb0f261e3c0f98ce90f9a3e7c8b28243011a12e424781270012081415780f7021636b2110c01b021a038c03c8517077e032c00a81f30c42088472e8231197908861df851701c601e406581f3002a006c086809f087210c48438cef15ea2bcc3b685950b1e19840a1c6410c7e0a7413b410d821a038c28b801502860efc310806f1892424a0a1c51701c600540a1801a82a716dc23d41438c4201bc1df851701c601e406581f3086e050c57a876d0b2a163c330865c828718840fd823082671a9c11f882908d50436071851718ba3164849801481c701e428b83bd1d66006c071810d1aba032c67083bd077e3ab401483fd08a630cc61790150cce04ca086c0c700f1038e1de807901c6031c6ae40e3877a393c00d83bf1d5a145c759807905d6032c67040798036145c03c80e3030e35aa071c07901c6061c640810d107d038e03c83bf01c6061c6b240e3848e00bc08688dd08a6038c47491bd0726053c09585f70d4e)))) (q (q (ReplayFast.packedGroup 6 0xf4e1bc837d0cda441a16ec3d308c211ac49782dd07a6007c49487470e82248c49586cd08f20de488344798c420ef41d683b3053a07a423c847580de306a235c2dd07a60df41d6835d12290b761e9801f05c60b6c16e8317053a24ac1d8846112521d043ac892f124615dc78544618c7224521e9c01f0cda24b4494874d0e761d4c495892f12460c5c1e98f4c88471d443ab89ca881b24043a888f487cb007405f81d301850f4e0f488d087a315d439b43cd8d9e0e1637a8f20866b0bdc2ac432588721f0418984150cbd0bce4d189a50e72269a123c519129108c6118892c842b17cc10a42218442277a118c91b0ea224aa110c9dd0ea2263210cc98313461d444d2420d81e6279c4f18745131d048e21c84310245054e21c8431078219040a986f51f0507ce21b843109d213bc29a40e1887210dc18b80e1075d034606889e513c61d444c741c7838e272c4e6874d1391071e0e389e50eb227a20e3c7530e9e278a0dcc99b134a1d4c4d041b7934e269439d89a0831703cc4f3874513c505de4b1874b12dd054e4a389410e82250a091c3c3211503ce07987490eb627aa086c10d0e921d544f6410d93ce1cfc4f240fb80e223fa079c9950e822642069c0711205034606889930e9a2642068c75b0eaa27a2059c75b139501e6475874d11d900e606c88d2803f00e403c801f0166234c06c87a5016624e401c801f00f20f4c4694039803e0ef41df80391aca3ab401a801b01a6395c42d879301a2488476240d1877e00e403c8e2701a2312462380b308620432069c079077e00e471380d11892311c06981531d89034e1df8039077a3ab43108d53002900e66a9803901a2034a071c321085d034e00f80791a52034c11083bd1c3e114c0598439086240ac3b6866101e500e603c801f01a602cc21c83bd007234a470f845301f640aa01cc0d3077a007c0718d5d07f2114c0598439031e341c01c884323e203ee3308c29002900e61de801f1aba00e459d8079008a10c41e18021084e207c1e6848f0c2605fc6b788651a2d038e0c780d308a601e4022843107860ef400b801d0042038c6198da500623eec3c9878f1fc23f143cd884301f61984232846723260fdc75b817f0c26378424790c5024e06ec04c8fc70035043614e859a81f7034c1de80e3016610e46148eb91282199c00d40e381a60fe4071859481e7163c320801481c7198421c84310315034e0598079087210c41de8e2d1d66317462c801501a20a74336864281a3006c0598079036d0336189841481670efc00f80cd1aca2cec59c80791a5202cc0688431078600840bf818f1a2e341c01c80d31ad60fe40718c8100ae42d412a812f0f0235bc3c180fb0c25038e00f80cd01a603441b083c307822cec59c845f016600540718f831e42044c36f86c081c703441b083bf003e03346b280b301a635ac1fc8079002a10944af83c307822cec59c845f134a0d6c4c1862108a6063c683817f1a2e0d4c6948339087210dc37287070e5208344d180e30a4e13a44cd81bb11ed038e00f80791a5210dc2188e910a6a35bc2ae84a081a710c42bc9059086e03441e183c1003e033459d8b3908be10c42bc8535091e02cc0c78d0702fe345c03c8d29002e034c28e8c8081a700e409788232189033606980f30166005c08681b9024605dc8b280cd091e038c64e41b9821a03cc05990b71fc2210c0688439086237bc22991f107f219840c5c19d002905de08680f30166005c091916511ba123c07184231939038e08680f301c602cc85b878f1f3e00d40688017004216345148d79024e0f42091cb7d16f60fdc1fd8dd91939043608684ab016642dc3c78821021a123c89b83f701e61184071879b006a03442188023002e0074010812306b6149c46d814908ea06ec8628db2824702cc24784990b1e034421c8431024610343928fac824702cc85b878f1042123c89b83bf237e07ca086c0f3016642dc7f0884301a210dc21883670a6a15741e58579021a038c05990b70f163b8c06884310786008462e8c591b6621943098ec8821b063c06840f3877e03cc08684ab1b59043607180f301a20f0c1e083bf188e312422f80b3216e1e2c7718439086e0d4c0bf8de910ca3b0c23f811281e703441e183bf188e312407180b3216e1e2c7718431004205fc6f4818f1b5a21943098ec281c701e45d58bad077e389c059801701c6005407983f707f6376465740f380f20efc71380b3216e1e3c41080e31c6203447cf80350046005c44e83cf1bfa163c2038caf025a08e41c740e380f2034405983bf1c4e006c5d58bad216e1e3c4108035087210c4138829d1bfa421c65791e90cda38b431f83f9214902ce05985c701a20ef400f8d5d186601e470f83bf1d5a30bc21c843708620f0407980e31d66114c81f80a50cc2006c3c58fe10cce20a44218eb907ca46e4231829d096a3adc2ae863f0aa61ccc7c140e381e6038c338841f01a223744d080b706b6006c4a58291130503ce1fb91b707ee04347f0884301c60ef461983bf1d5a30bc00e8eb307fa338409180bf01c602cc068836706a60ef475983bf1d5a114c03c8e1f087210dc0798467232605dc23f8eb681e7174c21c8661232e03ca0bbc3bd186601e470f8c2f0786158475b811302ed048e00b801d016e14a2086c3bd003e02946ae40f380360ef46198c2f003e) (ReplayFast.packedGroup 6 0x10e421b8017003a19cc73683fd1982025c04c83150cb63d340544079801e007c07280fb00f218dc49c4079803e003c07280fb087210c432189a1036e06e41be8079062e3c540c483b281f70ef41e085b3003e10e421883c30be217b432181c700f2278c4f2873913ce0df479a862f12f625a419f835b1cc101e600f87b703d201e2072c983022e17c4068400f816208e400f838b01ca0b1c00780fb0206045c0cb80d10eaa17c44d24103877a0fdc08191c31cd9040e1de83bf1cd60ff40814197822e03442f889a0822f17b42f5821882070a4466040fb81ca0d3a007c0e5087210c47d6801f077a0b1c700839708fe39845ea8bd717a20efc7358bd301ca02c417f838b04720edc00b83c1003a16dc7c18e3301f619cc2f685eb0bae39b410c822107fa089c1f083e31982093c0818099247a1f4419781271b123d0c6e580dd006e065c0f78117001d03ee1de82c701ca0e2c0588239003e005c00e80d10be20c7c04c8cc101a61d5407d89a081a7034c4d2431f803e03941c581f301a10b1e072838b016208e400f83c3077a005c1e0801d073a0e8c14982c71c1a0c7c1a785b70b6637d479a8243194a040c06889e50be21d5c04c84ef1391040e2d985b7002e00742f6863701320da41878103059d0d3e21c84311f590c7e336810c85bb0b744f6874b13990b763ab873f139d0b1e058829301ca007c33689e511d21d5c0f089c882f71d5c3ae89e8827f108c4f4875d1399039600f83bd01ca04fc15386b9058e0b7479086f5071605ea16ecbd7073a2fda163c2a708f60a7209fc0b10472007c1de818b027e08b416382dd053a2f4c1d18b9285bb2f5c1d18b96858f08e4148422d877a0c7c14e8bd715ba090c5da413f816208e40c5801f077a0b1c09f822d1cc20e8c7068291802e007479f413f803e10e421883c3077a0e7424840e58d9a10e421883c301ca0a9c84540e58d5a1b3405882390c42007c1de8017004203940c5813f09d613c4212841f021611d414e8f21045a1bd41ce81771b120ad4719413f816208e40c580e5003e1b3414883bd002e0074010813f09de042c04c82dd045a0a7418fcbd315b6090c5d942dd877a11fc1ce91c31cda33046c48e3307fa0ad44af422d9cc233341218e3c8317008c00b85b7043504fe31083bd0459039631083bd05b902c6310801f077a02c40728385027e062c16ec4e309ce08b67828475063d062e11686cd0522062c48f85f90bfa179c4d88997135e1d7c1f089ab09ae26a2116c6ad0d9a008c153829d1e42436437a85b7045a14ac49786390e9224a2116c77708d5062e36686e30d5a0ef40c585e708d608b41638f210dea1862163cbd3073a2fca116c22d0c420ef414e827108ea47a41304291877a0efc60a829d069d062e36683bd002e008448c8291124613bc478810b01ee062c1ce8d8885231d7c3a589290c9e24ba0c5c3bd1b2a2d2c14e413f870a03940588621003e10e4218818b0522193c32a83870c8218042ff8f0b0e4214dc09f83030eba1d6c4e48ee50a9624344de811510ae13844d8413f8a6e27544f189dd12d61d7c2c086a91396167c772854b10e2243c4df8f2709c204fc4d9429183160e1416e801f01e619b421c84310c820b1c4f1418b870a039416e801f0c6a062c07280b10c420ef41e086cf070e1bd478582911f050e1616e893705ba246c072801f0c72263c1c280f30bce18621c2c2dd01ca246c390895d0c76262c35480b10c420ef43678655070e1bd44c68f0b0b02167c43188a9227e26443568f2105230d2c23a40e585ba007c14880e50cda03421c0c9eb0e7e27a21a7c3bd077e39ac1ce8e8885230b7400f834f123502c616e801f0162246c148834f925a1d541a74291803e0b74058891b07021b3448b83bd0d5a0e944948749052224bc5e98384874b02c42304381923624ac3ad834f8cda24a218fc6cd02450c364c880f3132a120c4c742c78ea21d144f6863913cd02c605882dd003e10e41e982c7166a0c32163c01d058e030a186c0f302f618f2163c62108720ef4367829d0cda1964245847482f703cc0bd874513c618e44a1417b93ce18e44a340b181620f4a072c439086217e4063c5f30c7d02c600e80b110360e0406140b1858e0c3400f82dd063e10c41de80171492031c05881c901ca39846688e0c81cb0ef40a1847f12e1031e00f843908620f0c1de8639018e12841cc40c7803e0ef473080c7131e19a40bd800c818f007c1de83a31c1a039406388e881cb007c3af8669052203944a8431f803a09dc23583a5126e250c3ae8745127a0c7c4a342c784b616dc16e801f0046005c1a782c704e6087435c818d05990b1e1a7825d0cda0b1c1f244a1873a2f4c248cbd721150b1e21c85b70862190416381fb0c420ef400e80c3017e033c2458491093311fc73083a31c1912464ae894913161dd44c6448b8bd2441c7728f0488ff0e741cf8e0087cb007405f8eed01b10d3e12e85b7087210c400e91cb0c7e19cc05f80d9003a3bb216ec2dd06260d3c85583e507610f4e21c84310cda19642ee863e869f11ec16e83d3074a0d3c189801f087210dc21883c108fe0ecc172837d0e0e3e0c7d6447f887210c400e866d0c7e17cc0e381d783d2075a23dc6d10d9e18621d2c4390862190c2f783a487a70b7418983d308f30d7c1d6446b887210c42fc85f30c81)) (q (ReplayFast.packedGroup 6 0x1aa41cb838713210a461b0893681f7072c125898b03f6003c00f83bd0522264c3508353020e1c4449b80fb13221d3c4c48527130a0e5c107891b0806104a1cbc98b03f6008c00b895d043640b42f187f5131a21cc1c2c5810b4903ee1488353049610dc2188023002e03ec29a86b10f120e1207dc3bd077e007c0e582911326003c1a981070e223a242ef85f7131a03ec4c143538396092c4c589930d4207ec00f898f01a21d4c311898909ae149c4c3898508fa169c3bc88768523092c0e5800f003e14b42988989130a0a444c787470eb226543e289908523072c4c586a703f6003c00f829113221d0c4ca84030dea44fc39386b912b90a464c586a703f6008c00b85f90bbe086c4c683f10b0203bc2d28851092d092e0e5800f003e0a44125852d0d6a1c9c4c486f5132a1d1c3a1898f0bd62642125c1cb003e0ef400b801d077e0d4c06885f303e6092c48d43538396264c007801f07860ef41e083bf020e1c443868e8917ea16ec07285ef0bd6175c48d8991131a1ce43a78307044e0f844ca8989130e3cd421a84d9072e25c2148c1fb03960ce41cc836706c20d4c108899312ba25c448d86a50dd60be415c8f450ef622a44608717073e0e1c148439f8396007c1de83bf131e199407281b71cd50e660e58936872f241c15588f4870f008c00b85eb0bf20e3a1c2c5f904350d3e1f084d713750cbe00e864f017d0c7e00788ed063702ac13d417b82f627341b0831f06360784476431f874601ae1cf806a86370ef423f8e0c861b03dc1f08d9e845b0f0c1de822c826f007c1de8017003a04dc2f9892d0bd617c44f2875f0526273427780d30132330209bc1fb0046005c4eb813712da086c354830d139a138c4da84ef120606643fb885309ae11244e0430d803e0b7e3af85f913c904de0fd801f06c2083c1f891a3125a03bc084890305fe26d435382df139a1d7c0dd89e50bee177c06989df026e3d048a642df920613ac26b80d302762702116c6af0b89076e1e183bd0b8a17cc8f241d78346117c3e241cb845a043e2bd810e823b278c4f3873913c9043e0eb811d045a077c0ed81cb036a007c0e381830a623d9c16f830d1396258c47d890b021e26aa186c75911d50b7e48688ff13c626c44b4810f821e0bf407b864485a71d0c4f141d783ae047412883170759075e1ad81d704590b1e49e8759128508b63db822c84a310e4128422d823a10e411683b304a30de418d422d8762047400f82e305b60c5c14781d5928a250c3a68940823b08b47c3822d0f6e08b4128841505c604741d881a3003e250c14789450e720752147c3c30782117a128c22d023a0ec40d183c30782007405f80c306f60ecc17182df062618cc4a1825108be2512128c1a3003e005c00e874f127a11c460780d8823b08b418b84150bbe3d3408e422d8c66075a0f8d0ab0239075e0ef88d283ab193c4a341b9862a3d320a9c54d070503ce2808914801f19b400740b183220362054c0a90162273c39c89cc81631d0c3a789ec815327a44f5873d139501e600e81d6801f003c310843908620ef403c863f01620c5c2f880a905ca11d48e183b2815310e421880790c7e16cc058800f0d9a190c790835b062e10e421b8f1501520eb2058c079087210c4321800f06b6007c7cb81c680f3007c07981b900f20b8c16d815280f3003c03c80b11282007c14789431262234c3ac841503d224f20dcc439086203cc32080b1047206e40078079002e007418b85d90be22504147893111a63dc4855865b013208b2079c00f06ba02c411c863b224210e421883c303aa441c07990aa83ab02c411c863b2242003c1ae843908620f0c1be83ad01e70b6c845400f80f2003c0588239003e0754079830d0cda263c068828f0c761b644a440f381e607541388339001e02c40f886390c6e19cc2fb85df1326262c4c1898d044e09441b0895c84a30ef41df82f90d4a080c7238e4907fa070a0f8c6cd01e6075413880b10c420ef40f8829d045a47a423a41f1801e263c07981d504e201e40588239003e10e421883bd002e00741df89930c7e1d4c07285f1131206dc2778e470132090c66c41d5801e24da079c00f01e624da0dcc023002e412a079c1b904ee003c079899304a206e40588621003e10e4218801d03f6084c4c5863f0b4621e43ec82d31292236c16389910e9e07c44c4806d08e2075406c42c7887203cc2188251042618fc2ef82c685a70944109843901e610c431f864d058f003c1288213131602c40fd86210b4621c443d887513190a46209899081e7094403c800f0162188400f863b0c72262c4c7828f0cd203cc4a481fb0b4621c443b887b106621d44c68655061a26542f287471306262420084ef00e223d2128c0b10472062c0dc8276849703942f888f5036e02640388cd88373003c1cc40f3803e10e41e182a721b20344079863b0d9e423204bc563001901e621c843100f2025c7d6410384a20b4c1254097877a2f5c5e9812280f30ef45eb8bd3001e02c411c801f00f20a7431a863b126e054c1d885f1020624e203cc3bd17a62f5c1e08f83077e39ac00780b1003e01e404b8993036e19cc2f585d71cda264411083fd0d32089c3fd41b79326007c068898f0bb21d4c4c6898901f70f8426b8986812f02c411c8103087210c404b87b70c85025e0588239077a040c1fb83bf1cd6) (q (ReplayFast.packedGroup 6 0x3bc32780c281df007c06a813f071603443a883bf039a054c21a864b0c9e25f44df82211566091c54f82a10dd60cf411580ef020a2404180811105b21e5442f81190a4e26ca08cc1110ea21d541c586a308fa1a0425e858107c2065c4ea4105803e0e2c068813f01aa192c110822b02de04640ac832d065e202c7ad87e704620a3414340ef8456007c3a8815312fa0cf4150864f153e0efc21a864b156626fc0e681050f66007c3a889b30d4603bc11582a112020c0408887f10edd041607781050212240452c896b02221a2a0b7c38903a205ba0e1c3891db105ee007801f020626ac2f58177878e27120b6c00f0be617e409bc9d3078e26c208bc2dd132a264c39e8988820f04ec4ca8747131d040e08189e50ebe2732081c7550eae272207dc177113503561c087510e8a27b201cc6cf0dea068c790400f8396003c00f83c3077a008c00b83c101f6035401c8103020e14b40bb86cf0dea045c4e583530346117c7b781370439045e00f800f039603ec06a80390206041c29681770dea1b3c29881fb07860f04181875d0eb627244d581a30d3a117c7b7839908061b6a083c1fb077a008c00b80d1027e041c293816d0462086c8f282ff022e175c110822702f61d444da896d0d3a073c1ce8f5482f703444b589b313d21a8c38881c300da01c420688eb03ba11c423b416d81a217bc2f1822102da21e4431877b115205ec4b5833513d105ee3a8913f12d905b60b68751136a275c2c0869d0b4905b64ea89e90d420e1209bc6310931040e081800f003e00e407d81d701aa083c09b4103801e007c01c80fb03ae03540818213026f25143a889428207008c00b838f027e0ef42bd84988073035407d801f077a008c00b8103007204dc2f5821b07e2060c24c4137820603ec007801f026e14b43e2813b85be1d7c3a489ce826f00e406a81fb01f6072c00f8023002e04ec0bd821b026e17643aa81f313b625a447f8929032e089c17b83410d4a01c40e1413b803e03ec01c810301aa10dc21886b307e2468c3c480ef0fb6135c275816d042604dc3aa89d311fe26c449489bd13421a841808071027505b64a28755128100e608180d5003a17e40b6877707e2020c8028183031a00e20b6c01f0bf203ec11c822d0be6085406a4103861a03ec00f816d01aa040c0bd81370eaa0ce40fd81cb0046005c1c785d903e60e1c0cb88ff12d224a44ed807106021a942b3430d81aa0e1c2f980fb003e05b406a8103042b05ec09b87570eaa07ec4b489c913a61aa419a852709ae1fdc4d889bd10a63cca0bdc023002e085410e410382da06440c480d5003a0d840f98387200a22e401c40d581aa040c86c818f0631040e06a80fb001e007c081875103ae05ec4a241d7803e14b41b286b91ebe05da081c00f072d035607d81cb001e007c08180d501a2075c1c0894306360cba0ebc10303ae163c06a801f01f604fc29386c10396003c1e183c10ea21d144f68f35061a0c7c1b4430d877a0c344a240d5820603ec00f852d01aa02ce1a980b313910d4e3af875d13c5035600f80fb020614b40bb86cf03ae003c1e183bd0782068c22f80d50eba250c186c27f030e126206ac1a3003e05dc36786f51e421a5c327896313962544186892304060a3406a430d8c9e25440d186cf0dea3c8434b85e3138e08ac2f189c705ee11120bbc177139e1d144e541778eba1d2c4f5410381f6003c00f81030a5a05dc0b687c5045a17e4491874b125d08b6007816d0f8a14b407d801f08723dec11642df93ce1d2c4e4422d92521d7c491416d8d9a0f0c1de83c10312117c2b9816c82ef040c356852d03ae163c07d800f003e0ef40bb868f17661c9c1b3850082ef1ab436683c3077a0f0422f8f210f8a1bec0bb82031c7a0cec4bb874b1301040e0eb80fb003e040c4b682f70d5208b4496820305be177c4ef82270b02169443c877b0fb20ae41ce824885bf0ef4496820313ca0a4c719422d8d5203ec17b801f07860f041168527136a17e408684d7138211f424a88550ef61b7c0f98f35120625fc19d8f6c845b007c16f89cc8207075c07d801f045a0c3400f800f077a041c38881d701f6040c499831b11ad040e35083bd076e0efc1018e471c7a0cd40c4818f02fe06443fa8df51afe371426f8d2f10e61f541d180dd014e1694081878b0b0a4602186c6a10eae1d544b489c909ae080c29389bd066a26c423e8f7c845b075c35080fb003e1d5c3aa822d12d2272426b8527137a26c423e849510aa1dec89c84ef11fd08b60eb86a101f6007c3ab800f077a041c38585f91232248c14f852709ae247c49086cb08fa1254426885511321dec2c9833483af03ec0e5800f003e0ef400b8021077e075c1a9839f045a275c4b289250eaa1d5c4e989c50bc6149c27584d713a213bc4d6899d137623f4085830c873f034411885ef13ae1d444ea41d787860ef429681d708b60e664e2875d13a9075e1e183c10d9a08b44e2875f0e96274c0eb89d886a703ec007801f06a6275c4b287510eae1a944ea89c50a4e135c4d689bb08fa239424a831b10aa14043bd833486a7003c1168353072f250c18d88ea86a7007c07d8751063e2512125c87b0b9903ee0e5893701f6003c12580fb0396003c76888da8497064413d40fb8046005c12580fb072e0d4c1b2836704390e5e12580fb0672072c4c5829112ba) (ReplayFast.packedGroup 6 0x3c1e3898b0d7a17bc7908231082622bc3ea810911ea0a447d84109803e03442f7823102a603544c88307077a01c412681fb0cda06fa077c0d5001e007c077898f0ea6262427184d709de13ac4c2898711ea260c1e3847d0222262c2f985d9036e246c4c684bd044e217444085cc81df003c2f585f7021203bc4c540d381aa072c069801f030226243a9898f0bd6262c00781cf02120742077c0ef1309073e06a81cb039e25720ebc5eb1316003c2748985078e13c44c141d1930a0f1c2fb8982839f03540e580d3003e06044c48753131e17ac4c586a1015226542ef898d086e10c429a818902e613a42738c5711ea17e44c1897105f6246c19f86d6830303540c081cb83c6034c054843707820efc0e582ed05ca0df41bd8377022e0e9c4e789811226155c35984cb12de270c19f85d08397034c18b8189075906ee49e8753128104364f38753139d034e06a810d003e034c3a789890303078446d410d81a6007c3a781e30046005c00e802103be0522069c0d51322077c47540a981aa007c39480d30152043439c8991030207a4475418187620d6c00f8739128504761858377069a0eba086c01f01a61ca405480d5132604341ab8f96822f10e421b82ef06ee10ea086c0d313d203544c9801f0e52043408e80a912da0bf408b83130bc6277c2f789d7239e229c43d91a512b2078c20a4117925a034c4b680d51326007c3948117125a275c10189e90d3e0bf405491cf11523d1415c88ed06721c4a08bc117136a034c4f4896d0d3e0bf400f8729021a047405485d70bda277c1798227099a1b6c4e088a707c2092a08bc96d0302045c496419787f617320c0c01f01a61ca4086811d001e17bc2fd89d7078e0bca08cc1e90765045e06989e90d3e104c4548f4505fa03544c9801f0e5202a44a2811705760ce47cb411781aa264c07b890303ba1eda086c7410e7627a2069c729003e0434069811709c604640b6818112da003c26b84eb09de27044d28903078e0bec4eb85f30bb224b40bd89de82db0a9c0b64181803e1cec069811709c60464007896909ae13ac27789bd134223fc09b82fb0be6176449489db02f701c41f082ac823326d439d89b0822f045c39d873d1391045e4f287471399034e2fb85eb022e275c394800f086e005c00e83bf134a0f1c4da817b0bbe17e427484d1139a277c496809901a627042a9853b07c2339208bc5eb03460434394801f0e7a045c4e2816d09de17ac4b284eb133a138c4d68017003a00841df88fd021603dc2ef85f913a202644928071069e322208bc5f7003e1cf439486c7086e005c00e83bf022e04640bd89ab09d2134447d85f91372154c2ef8923013204444e38071060a0f84113918f15be3394442872d0f2905ee0d1810d0e5205b427784e312c205ec101818082f7138c26b89a90bd605ec0c0c5f9123d05ee47c8023002e00741df823900e2086c04c8cb707c2177c4d741199336138c4cb4117803e1cf40d1810d062e1ca400783c71336177c2fc899f123a05b44af811709ae266208bc20305f2007c39e800f078e266c35086e708fa04643bd8117057223dc19c812082db1b3421c84370d663c843838377227904662c086c7110a1a048d2829f0542252c4af8973069a42aa08bc77b0f521a3416a8339036a0ec2086c72901aa003c00f8993022e1cec271898f130a040e2f584eb131603be1e3898281ab003c00f838b01de1ca439f811701aa043427584e30bd626944da83c713ad03be07789ed003e040c1c589e9060604644eb869b170a04f6068864f0c96091c8d282208233046400f838b020603bc4f6864f01a1046600f838b020603bc06885d7044204fc4f48303023204f411881530432003c123828d02da093c3ec88b30fa221ec2e486770db505b61df83ff07f623b42388e7482a70344113822504421934123413d803e17bc06841198206007c1c585ed01a1040e07789ed003e0f0c1e081190be61abc2ec85eb125a3cd44ef810313ca0bfc149822712fe1b2426b84ef05420dac4e0890302223d0c3e8824f09d6034a08cc0ef001e007c4eb8119027a040a08cc0ef13ae003c08c89cd027b13ac4d283c709c626d208cc0ef13da177c4ef89d7001e0f0c1e085f90bee24b44d283c7136a13a435889031e6a06ec4bf82270d920dac15084e912060c0403884d113820444777813c82131ac408440ef803e054c07782dd0c9e040a084c31102120b341c382ce81df054c077800f09c605b408c84eb0c9e073208cc16d003e1d540078137023105b600f875507160f0c1e085f30d5e176427785eb021a26c449488ff13b6135c79a82ff0d92089c4de897b08fa0444150836b05b2217c25e83e1032d054e077801f0eaa003c524817b09c605b40a9810d09d617ac0e64153803e1d54007843909ae054c0e186e509de13ac0c085d90bd619620c0c1cb134224744cb899d133225cc32586a308fa0a840c0899e839704dc32581cf078e254c49289d111fa26ec0e58978839f253448f89af11f226a44ba81cb851a1b240388111039505b627585f902da26820e6c9a713b20f1c4db417b803e1d5c1df82dd0206254421a89b90bf2007c081892305fe089414685df0bd617dc4e389c5133605ec1f084e90b9623ec44287d92331072e150836c823313ac4d04105927e0f1c49d40ef803e0e2c00e80d101aa))))) (q (q (q (ReplayFast.packedGroup 6 0x75e058852d1349074605889a4839f0d7c1d840d19366268c1e389d4807300e429680d0816b084405a41cb854e1ae434a41bb8ebe007a0ccc75d003d04ee4c5874b13b100e601c801e80d30f0c1de86350b8900e6034803911b6066447140b3816626244c88759131d00e606886ad0072238a083c107027626220dcc035100500e603488db01a21d7c3a588e9007223ba0ccc75d11d5065e00a8d56830306043a387411395060616989c882931ab41e6413d8e8e007a08ec6b7079903be1fd8cea80d30344034853111bd01e63a08759139d01a603c80d10786008c00b83c1003a008400f80ef0d9e1bd41be8069029204f4474811d0eb21a5435688ea827b034437a86cf07860f040d1864b0d2a239c35a86ad0d72239447588d710ea2c0489f406981a203bc77288cd2292238408a837d1e1614dc37a86cf00f20f0c1e0811d0d2a1ab403488ea823b034416d83ad06ba234a077c00f003e123c21c88ef0372238c08e88e90e8223ac27580ef0243176432b411d891e06e4471800f00f203441e183bd037623ac18381210d6a18d42e285ed0bae07ec46e88e7023a089c45388af10f61f540cb824c8243123c0dc88e3001e2394077818111aa04848d285e111cd048624781bb11d6034443d88a7027a234c465835d0241060624781bb11d601e434e823901a20de43dc81b711ae060446581991ea6170a0ddc00f0bd613ac07741b9801e007c3a1874711d623a42f585f701dd01e646881bb0bc617e4192801f11d606e4477874300f2238a0ddc8d1091e10e40dd86570bba17a4077800e8377094418980d1003a3c2c88e83b2837303441af8f64836f079c77c41a9802a34f20c0c8d111ae080c472417b87860f04153872e82ef005475840d581aa02c44c940a9816202a44f6416f8a7a270a0b6c3fb0cf5041e2ae810682cb1abc0ed4159805e28a20a9c035079d04f6184849a823b1a74209406585120192058c7090161045e15281f6821b00c40d4410384ba07f2070c02b1d49034e016816481a323b4058c0d1003e038405889430e9e24f2068c0d101a61eda058c0d101a602a408680d101a61edc070894301a2034c081864f1e9a0c2c3e082f50d32034406983b1067202c408185e10bda1b6c49f88a7115221ec7a28117124e469448b41178a0221d415c8966816302c4081c01f01a2038406983b106b60752058c0e101a2034c054800f034602c418987c10bc610541d989eb13c2256c1bd8377022e1b1434c822b122626042f781cd0d7e25bc17e82ab020502c606880d3023a06e400b801d01320ec409e8471016104f61ad88d2823b034406980a9021b0ec41ad89468207139448240e181c213ac07084e301a202a4007810302da1e8c0e689b712de17cc2ec84d709de24bc4f089c3120a0be40bd410381a63e6406840ef91ca23741e388de81c303440698317003e02a4070810d06fa49940dd40e582ee26aa070c0d101a602a421b843101c23e6408187a281c3034418b83f701c203942f581a30d9a034406980a9001e10e421b81cd12de1ac408e843a81cb03440698f4c81c30fdc068831701a617ac054800f01c213a47a681cc81c3034418b80d3015203940708f4d120903961fb85eb03461b3400783c30d061ac40e684f51e390386068831701a610542f581a30d9a02a42fc8f210bbe038419c80ef01ca3d344ec40ef9e9a24ba072c2fb00e219e4112822712a9034605480d5001e007c1e183c1132a03944ae80d101de26243a9898f0bd6177c0eb898b131a23d417d813d078e26143588f350bf225c448d833f044e1bba09ec0d501a203bc21b84311306040e273853481df034406a80e512ba110c06a80ef09ae261c2718985001e0f1c4c585f3036e246c27782f911ea01c415640ef89c62614081800e81a30354072895d0d4a0a7c0548995003e0efc06889910e9e0bf44c480ef070625c419f813d130e10d426c8907099a23d44c2864b1eda193c11087ef098a091a09ec01f01aa02a44ca80e512ba1a94068899105fa1d3c4c480ef070625c419f86eb02a604f40b7864f02b2091c1b784c3065904f60a980d51322007c054899501ca257435280d105fa1d3c4c480ef070625c419f813d0432003c48384e5130a0f1c4c585d704420f8444987f90db5054e00f80d501522654072895d0d4a264417e874f131203bc1c18971067e04f48568527130904f626a898709da138447a898501ee1d947b640ef81aa007c4c8874f131203944ae82fd0d4a0a7c05489950a6e152c2a68987120e045409e8971067e03bc47a81530432072c41b8180839703544c882fd10b23d147b6818189c226120a9c0d51322054c42f88b1227d054e06a8115003e03440548995097e0f84325898c827b045406a89910d8a007c06880a9132a0f0c1e08f350c9e192c123822106e608ac3cb82d91102217c437883713161aec4c240ef81aa02a44ca801f13221d3c4c4854b130e153448381150a6e03944ae82fd09ca215c4c240e581aa007c07789910d321d3c07289888213188400a40e581aa264400f80a9132a149c4c281090432039435e898b09da23d4184849b114e21ec09e40e59322086426a89870d8a034415386cf07860f047908f350dca25c415080e50bf617844c582310442160418385830809042606a8527130a03544c8801f01a20a9c05489950d9e) (ReplayFast.packedGroup 6 0xe41e183c10d9a005c00f81a308be3e5200fd0050039005e00e80170292401200bc01d007210e400f8017020e11b427180cc802f005c366808e802f008400f87c5016a007438480390af2041c20f86610bf217ac09e80d102760f2401180c904fa005c05988030645008e00e841f00460fc4295818302c9005e0118017043609f407980b31a59034600e80210f8a007c20f813d020e17ac29880e48043007401c802108da01a43668123003a00e4010846d00d2138c00f847108720b6c172834b02323c2c066c12101990086259801d803a008429680ef01a2007a05ac2a90df602d2077c35f1f2a00e2068c1070bee03ea05ac6cd0d5a3c82059c1431269023e0d1828e8043005400e8039087210c4010808f0bea17ec32080b30d9e048a059c2390c420efc16d82e700de30dc572826104e6121c5934021803a00842128621023a01bc1df8c370d9e1bd40db818b00f2020401c8ae5016a421c07980ab164d008600e802109e213b43368039003e02cc1be865a816b18840dd863b010201bc57282431229008631086cf0dea06dc00b8021021602d40dd863b00de2d4c49d893301ee23ca05ac6cf0c4210e421883c3016a01bc84540b58d9e1bd40db80b501e618e40108017021610e41e1908d0e4a0b6c172808116a6007c00683ad056a0e744ae40b58d9e1bd40db818b0c4210e421883c3211601e60378bbc803b01a406886ad016a04f401c8017003a0efc0ef81d903c2007c03c85f30bd6026408381bf079901e600f80b5007207840e481d903be01a406886ad027a10dc00b801d077e041404c81bf079a155c077811509a2039403c8168820b007c03486ad027a10dc2fc8107079a0b94785855509a204da068c0d5021e02d603480b5039e05940348439086204fc06886f502921904298810481a304fc29880d0827f059400f80690bd605bc356813f079905be0b7801e82cb007c0348367076214c40b2863b0bd61f140b7c52d020d05961b383b100d21ab400f813d02d205941e680d18a5a03420b2c421010104de07281690ebe04da077c0ef07f20ffc67240ef81de3aea09fc08119a21b0a082c01f00d21b3409e80d502921ab40db83cd02ca02043448665026d0346054801f027a0734072874b039e05a2066c13d02d204dc3a481cc816b02a47cc80d480f31d2c0e64069816a00e400e801f00d2083403c81e901a20334189811906f6030a068c0b5003e01a41068079007207a408280d1003e01e401c820d03d202a416b83b10d6a0f0c1de8023002e0d741ac829d1e75041616d82e5076501a606880b5015218d400a80d1016a02a435a85ef00d2068c00f803908e203ec08282e305de0eb41ae835923c9041605a801f01f602a401c83c30782041422f83b103ca13ea082c01f020a01e60c089eb00f2279a082c039086e0f0c1e083bf0346117c1d881d30aae132c17082ed07590346082853101a1045608a89cf02de244a08ac115121614ec48441158a82150c4dc4105816a02a2068c13d020a02d40e680d10072007c3a180e508e219b400a410581a204f405a81cd03b604da05ac17b016a041408a803901aa04fc1be8118837f1eec0f5417b820a04540e3413f81aa0c4c3044115827e149400f8115016a041409e81370eb6034209fc11507160414059801e822b1b3c37a81b7016a041409e813f022a25941e389610a4a05ec00f41b787860f040e5417b92d21d644b1413f816a041401c84390862278c0688991023a0df416d8081003e199408c83ad08e60d743208688822b1bd405a8105027a045408e813702d20df400f875901ca451c0db84f8822b0bf404082e505b602d40828039087210c400f8115075a0d7408c864108e61a243328940816b041409f81bb05b60b9405a817b08f2263a0bdc13f0376041437a82e5086205ec1e8847282f70e2c0dd808105ca1bd400f873701660e8c2bb86c2816b02d40bd875b003d05ee0df8105016a04fc0dd86cf0dea05ec4ae82fd003e045617286f501661cdc772854b0a6e241c4c3811510ae14944c241bf827e06ec17282db020a00e408c81bf003d02d609f81bb01020b9416d81050072278c00f80b5132204640df40b58d6a0f0c1de8293125602d44a141bf8102199421884730d1218ec163413f820a04fc0e880d5007207a405889e9076202c401c81e906fa0abc21c84310672075432181bf1e3a070c0eb8910837f0ef40df91e504b60eca0ebc2fd08720f0c29b854b138204547aa885703f626d435d843283ab00e40f487b683a304140e3c1c7003d04fe058896d01aa0c2c1be81050072007c0e381e9075e0d540ea4105827e04140d181bb0c6606660588944820b04fc0588633128a04fc31981a3027a0474082413f827e14b406a413f834604fc0dd80d4827f04fc09e81a313160f1c0cc8984827f068c09e801f027e0f3408e86b507320f1c4d5875d136506ee35a83cc8333047406a41498346052209ec1bb034604f40eb81d1033205260a480d48333075c09e8983133606644d141d19306266c4d3874b003d06ee09e898303ae266c0dd89a0827b075c4cd803903a204f41be865b03c626840ee82db03be0eca0f1c1a3079a1adc35684fc827b07440eb899b134e04f400f874313460c5c2ef81f106ba24e209ec9a703ae266c09e89a083bb0f3400f86ad0eb2268a0edc741003d)) (q (ReplayFast.packedGroup 6 0x2e7c02284590152005470b8043083a01fa054c005173e02a4022810f8cda185c226909301d7015403b85a9007f1c9431f4005800a3cdc0028685000a00fc00f8c9f0066028c3c98fb301d61844893858f04de189a084d0f700b103ae8e28cac801f003c0754107801e1042082c00f046504060078f0681fb003c1fa40fb801e482a07bc00f235d03d60078fd4811f003c37b408d801e2252041c00f087900960078024807f007c0548c6f1e6e001600f80a9007e01140688ca5010602a401f808d003e03446528e010cce114c6fa80330b5e001411c8f110502387c12f8257172e157c70d8059808a1164879901e800b00fc0688e1f003e00fc04680d11c0237d442d87930ee63f147d9878f0f16114c01985af194a05041fb8667172a0eec2af8e1b0c2207bc7798f291db6454c02e879f0b32164c385875705020a0c18e90cb0536016c6bd8241000a045c283876b00b20caa041c25d00822e5c02e80650106303c3d081b103560654047800481a3188441a40bb8cce4052046c0a9007e11640848d1e807f1164068800f007e02ec02280f507f22e5c22687250c2e19b404640f5801e114c022844d0e4a03bc5cb8617207e198404640ef88a616548b28fa90eda1984247855d0ca102ee01f80a91a4e02a40078617160e0114336844d0e4a0236302863e807f023401f8e1d172e02ea01fc08d01ea116400a803f006a0fe402280ef1c5d03d604680a91a4e02a458380ba819b0174041408d815201140468b9700ee3872046c0cd08a602a422c83f901ea136c0468015089a136c1fc8e2f0cc2185c42d878f10420f3c2c782770c810236046901481eb349c583804500ef003c336844d1e0e151403b408d811a37ca066c0a904ee03d407b80a901f6116402e80d101fa0fdc1fc8f691c02216c86587931c3e08e47e28669019903f622980fd1a3e380401990150cd2387a07ec44d01fa43ec3b640fd889a0114583866d095a16a402a40fb9a3a01341ef8e0c81ef114c6f98d191bea00d41fc808d202903d60548453003e32846528c9f18de0fe401d90150cd232ba029c61100a503c616890d907da12a427e40a981523cdc054801f008a3284566817d01e206440028cad19460c84308870f195d03c6007844b01e102a60228459015240943df8195050206340be80050322039400a8e1d1c1a35ec308820101e703743d640e5801e05f4720902507ea06cc17880388153007c0228459159a329401c8014813b1c1419b407f888e14841ea40538f9e082a01cc00f0c2e1144783866d07ea01542a285cf01ea0d4430c402f8cc61c44787809c803f014c22983fd003e00bc70480391a3600a40724039803e00bc41a8e9d1c0100be0178667003e094a017c053238e014c44f801f005e00e43428d188073014c00f8e9d005f114c1fe83bb106a38745ca8b912266053c42188411f3a3c0441486111e523bcc53190c722a2008637486a10b02120200fc03900a600bc00f91c51c01007e0108661003e00b41fe800f1a3607ec2268617033a216c3c78821079e3c1c2c7807784ee0c9a010c01f1a3600b4521401f803e41ec700401f8036003c1fa8e0701e6198430b8b8b170e00b40fd844d00ae114c1fe855f00fe00843da801f1086210442285c7103e20a47cf83cf22a201dc371858f0406044411c823d048a21d432080f50322180c44280a9009a0ec4275879507222a82079c02d00ae114c1fe83bb013a053c1c991bd0256210442288750b3a07fc4148f9f10fa45447b582650fd903361ce829a807300bc02980390efe20a474f85c7048600b41c98661001e185c0b18618805f00bc6f9803f971a02ea017c02f00a600fc06680290056346485d8cf6819b014c017803f019a19a48398dfc819b0ff471790731a3100fe310803f008a0334077c669175a424a066c0cd08a60ff40a78393047e38bc0778d1e807f015c1fe8df51a3242dc3c5909b22ca04cc8ef402f80a641ec01780f30cd200fa017c02f005606346bd40f387fa114c0a78393047e1884077918b1be903be8de83f302550396117901481ab07bc308849d2269034600a8e1c819b00a40178d1e811b19a46fe4055801e185c22686052119014e0668df7005a2e7c0228e0300a60ffc70b80551a42216c3c98fb3238a38943338447224e129c2c785b90b5619ac3168761225216ba02ac05307fe385c1fb80cd1bee380c121802d20f63b54712858f082d014e0668df71c06090c016806d08b2014c71287630cce385c02a8d2101b2426c8f18f1080ab380c71286671bee1c743804053819a37dc7018243005a2e745cc806d08b2034469080d910b602343c9878b21363f143e687731dc60024028800700a6015410282fb017a02fc0ca82811db6099c14a842d0c2a0dac19d8161100d034600783f51c4619b422886171c062e7c0228f070a8a190407a82750446389c1d88e0f0cd20e742af8aaa819b1a1470b8835173e02ee0229092816b419c77940b3819602ea058c2a3054a1d9a054c3630595023e68f8e1b0b5a35ea034c101000603f201cc3fd0a9d008e8b090391c5d00761fe8f24802f1b4c279400f801e005c00e80d48043114c1e5910f07d1007e22983ef08c5007600b801d03aa066200ec01d002e007c0e3401d803a3e640c48f14803f18cc0588017128900760548017803a005c20f8068802f) (q (ReplayFast.packedGroup 6 0x34a017c02b07ee027c1ee802f030e4984009402f87ba00bc310918b030e039a017c02b07fa06341fc86f307ba116466f8667030e00140c8819f0c2205f402f83210e1e3382015c17d01a200ac0178187008a01243108459002a372c5b38047089e021625881f90b7a12941ed4049805603440b18dce805704f409581b50092034409f8191009a047402b84530776037440b808500561e043bf80b10ed21e0c41480e122a23a7c15b86cb08fa08a42c385c910fa21a42849188823b06440268621031a114c22c83bb002a46246c485051b1e06345a38047008a113c08e413d83220344026812b009205ec81480dd036a01143108459027a184419087bf204a0a040ca87ac827b2b546638169027904fe0da813e82f7012431080d1031a116464180151e6e3622024c18b025606d41ee809f0026011c068844f031a01246c885330b7a05ec1ed848f0109062e09581b507ba027c00980d108b2462c1dc413b889e1c9413a859a82570f74091c1870009034674e80d0823b16f409d40d188a604ac333846510923f14421880f1e023e740c3802f024601b408e812b0cce0f740c38005024620940c680d08247061c09584530cce11944218f9d1e02203c4248fc5005e062c0c8804508b2048c2638bf71d1503460688d748247061c09584530cce11944218f9d1e02203c4248fc5005e062c1ee800507361094091418b8c4211642ed811d8322199c1ee8005031a062c3108459002a04720c5c0470cce0e6c56c816584723bcc190858f22a608241a1412b9d3a04aa09dc2e907b504ae09d816300ae01b40c383dd000a06342298459002a368c095812f102e1dfc3c288290cea454425a816482c7061c0b1413b8276062c01780491e6e326a0c5c02f0276462c64d84071bbd06060898e90827704ec0178049030105a67c0844f05d2003c0b441819e6e05ee1e286f88093012422785c104e6185c805402f87ba061c017417587361ffa09dc187027e064402383dd000a11640b180150646337c1cd832102760174062825d1d6a024c05e8e110e360cc4515416f8056015c3088453077644cc333815d10862104422814f2392141428485071f3a20a40588f9f0d921604794915100ea1a841ca41618056015c06e83bb03de04e43b8804d0ee60c84214814882bb199c158414981ba07bc190876b0f5e414a0a0c60b011904fe1ee802e827b005466040d582220352042c057005604bc04288168257337c6d18ddf04aa3ad208ecd95104a3332075c84b0f8621247e2845904762a9c92d40878cd23ae2042c7992189017e64a88251ae900ee2a4860b2431004e002802f00be00ec0428005008a03ac09584471e6e106480991270b1e16ac2dc801318fa2b043b080830c1604748be4013888e129c1ea802700263cb41fe84530f6a118c097884115f620a43b09151010612d4043412b81d6114c6ac85611a7a4564424884b1f8a1f0c6ae8d3d08b24944140901f032a183a075c0450a1a15bc7f980eb0243111c08ac4a70832449c00783d50b56162400987d281d7114c04a8c77022a34f48ac884910963f143e18d5d074649441408ee1057902560a18d3c810b048404a405f80760114229803f166e356c22384a71e6e1064809912718fe0f5468285ab0b720ff402b8013102e1d843bf91411052017c817403f889a185c336810122be00fa03bc0851a6d00ee068803b0aca15846b780fd1ae100ee02280eb00760fe422c83cb1086207c1e7858f002a113430b866d22be18fc392807681d734dc587844d0c2e19b4075403f80ee1cac01f41158aca357204acd2f088e3cdc8098c71104a33e2042d1c51a5d017e2469150805f001407380d1008a04540178085008a034408a802f08a63a7404a813d0322034c0be805e81a73a740958bd71d15017e2b08e9d22b2210c213805f10ca034c6ca405f80be35d209ecc231d16337204ac143005a3624737812f0ac21ed2042ce9d02ea114c1dd8085029202542b08505027a10fc8ac413da44e04aa069c56122b2379c91d4095a44e3372042c17508a60eec1fe8057028600b47378dcb02ba46e2017c56f089e023430e850d1fe6187c089817d0322182c0c68e9d005e113c0c8862104f20d240c68c870256199c04a402f811a182c310845900ae00bc41288170cc602143c080d31bc100be6ca802f1b4904560688e9d089e06346bf81910c4238cc13c86670692209465a40e7808a058407381630df23cdc212811481cf015c1fe8005027e05840c6845302c604f40a084b90efe20a48a884b51d3a039a0b4c44f03223bd474840e789721e1433a812f02ca039c75a41658ade12140ca925b1d71058e02280a881cf15840738eb8827f011474e8161027e2ed401c4161808a116400a80a98c2e19b48af8038812b113c0c88e91199a1c2415a839b1121017e64a8b6d018a00f402e8425012a06440a282351ba602a402f4149a44e32520a1c02d095d050674e8da2827f3a7472640d38f06034a09ece9d1ce104ee2b084a280d70424035801a826f113c046413388160eaa095ce9d1981048e7e38f9a81cf039c25c41218cc634e208ec6631901046600a8e4a822f00546e24115807a30ac74940d581620352084c39b0911039e88a877c81530e6c15a840b144101fe02e8425247a225c12b804501ce042200fc28124a1001600f8005194e) (ReplayFast.packedGroup 6 0x2b6c8494023906a1884037801f0006008c56a909280470074310806f003e000c2ca866915ea424a010c1050dfd007e00180cd003d0006308801d0cce114c1dd80bb22c2008c0ae8001108621043648f9d1e0220a47798f2921fe431c01083e6804700742298022803f007c2df8002805715ec0fc88b70e66017a00fc003003e007422983dd00760fdc1fc802b1b12059c018800501423f84421805a805700ec1fb800302ce007c229801d00760fe4001802b07ba00141fb80a51fc2210c8ac804100ba097404c8561028a05540298c3300ca011431090f700b2011a01dc01f003a114c08f803b1b1208bc868403b88a6007400f811f045e165200fcf37003e00ec615800304ba01bc020801d0056114c1ee807d00ca0174002805507ee02640938145200e052c0aa90f70f42368c02c8195071a3ad202ace71010e40fa01dc06f000609742db866d03f2448402a401f88b2005403783f9003a03bc38f8719000619b40fc8606803b026c04780b1036a0114001802b08a60eec00f803b07f2007412e80411ab22c7c6ad806500ba03346078cff0f4218440d5850280770344047802b08a611640d4866708ca034c6ae80b1005621044248fc501a2116404781a90cce037467f80e1000600ac00f8d590162114c1dd80cd18ee053c2e3803b02f2343a070c281047503760158667016206d4001882518ee01742a380ea81a7023c41a401f816206d402280030056007c1fc801d163e0194020825d00ba222c607401f81a2023c05880030056114c22c81a90cce119442188491f3a3c044078fc5003e034c025866708b200540bc8d49230e343c1cd816481a7063c00fc0d108b200ac04781a90cce114c23288491f8a023c05881b5008a000c0158459002a2c7c69e8cff00ca209463b804104ba017412c801e81a3023c015845901a1007e15e801f1ab9023e30b844d000616dc04786610c7e11342918100811f000c01585b7016206d430b80d300d6011422c83dd01fa037407080e70ac2066c0e08675108e11a41fe80cd011d039e0018617005616dc06980b1036a011406e856101c2039c23483cb07ee1f8458f909281cf066c421884b084e1f0c4328cfb1e9233f2070c44d0202144c57f909281bb2cbc84940d58a26020a069c271065102c604d802b08b2034c31081a90136034c31083dd000a00ac22c80150162060c67f40b181a6188422c801501620ff404d83dd000a00ac0b781731a1d02c6069862101360f7400280030056116405840d388b200ac04d80d1089a185c037800303f216dc336863f0e321c7c30340d1802a356a058c015163a2c7c03e8c76803b11641ee801c81371a14001408f87ee4274792403b8ac220ec282819b007647e203fc0dd01fd01de1fc84530f161e3c4148f9f10423c6c0968ea3226e054c11383050b021a9c33f40479d6a014c75b40138af609a2001c013106a000a009c02b002500d685b878f1f3e1e2c41483f922ca1db43538453006a02ec10b40278a721e7a009c62100de00fa001c027002600ac22983dd00060204719803f1ce2216c7f08843008e001402dc01b00a7198c2854047800638cc0158081007e39c442d878f1f3e1e2c41487930ee600cc5ea8bd708a60eec04a8cc107fa015c3e4909b22a201d4113824501a9000e015845307760f7403b8005008a00fc0238425000600cc42d87930f163f847d987731086014c047855d0aca3ae475b8c2d186230cc333807f1b4a026c19c861103de413c89a8f29219e1e7c2c9859905020c74375871500b6141c6f0409b84fe146c1d88109056a03c453b408f8b5e021c233405390b63f844218033008a00fc2b091930b5e021a001c045007e11645da8e4d0006046403f84df0b5e159472740038cce11642b091930b5e210c00184db084e437c0bc8116808f00ac03b8045007e0f74002845300a6011c01982eb0b2216ba03bc4590af601dc212805d02a2032c05f809b05920a0411c8095176611d42c5829680ef00ac22983bb00a600cc175885b15b62b743c9878b007e3ecc3b98cdf0cce16bc670855f19ba143415f81a50306321c13d861103de44d479485a10f3e043413682810eae3254666815b0dfe0ea452f4053996a2ecc017803f008f39341758cde804f004c1ee8e9b238a3cdc02380271b22332402985970009009e20c8447094e0f5401380111e6e4714015845900ee036405f827b0502028c509879307fa1dcc89a8cb080ef020420c8447094e0f5401391270b5616e42c7857b002e1d8429a870901421e4c7d9822f0c59011e20c8447094e0f540138011224e16ac2dc858f1e6e47140158459008e01bc02980d9017e09ec14080a30f261dcc50983fd19762bc43b08edb0c16020a029c06f0093106422384a7224e16ac2dc91c50af6005c3b085350312023c39340478146199c1da402f88a60ff401480ba80270f74009802b008e2c7458f803f012a356c0178c76808f0f74009857b0056111c79b84a71d364714893841902e60f5400b858f0b7216ac0138049008e01dc63f8d051a2a037409c404982e63cdc0158d2b18e633ec686818902c1011e0b984a71e6e111c2bd802b0092011c55e8c6b0ec214d40c4870900a631d204ac0cb1f0a097c0d3405f822613d2024c143008f00ac6388cf91a160ff40b7402f80560254697402b80560fe401783fd0102)))) (q (q (ReplayFast.packedGroup 6 0xba41fb8c6308d2163c05a4053894e111c2868e9122821c243058fda808f0164023807100ce01540278001007211644518d6108aa3594029915910863e74032405980e2015402780010072199c22c8e9d116a3aa40c881871d1201642b091930736212c3e1818d00de367a038cdd700e10216008834680e3019c0008071008e2c8c590812080e3015402780010072199c22c844f030e04dc0078059008a187474e8c1702fa044c6ed81911d223a243848f29102a05d2033c09f0052028c02387931f66019601c80550aa2013a023c055009e000401c88b51aaa011c01480010109011e01c8055009e000445a8d551ffe1e4433a87931f8a019c333845903f202241fb804701b2001475685650746494414d828100e22b1c060404780ca305c60a804681133ffc7f088430002305c60a866709ba3fac80c800f0e120602033c055009e000401c8667116a35547238fff0f263f14503808900ce0012044c00107463ab2042cea90b6a3ab2033c6671ffe1e4c7e28a0700023ab41ce81891d1100e645a803900c2022201cc055000222d40308eab1d3a00e40308055000222d43428eaa8073018402a804f000222d46b18e5504863aac01c912680ab11640308014809f013c00088b51cd5013e74e8055009e228c223808100022f6c042405588b2004c4518067000239e471a885b1fc2210c049925700d6119c02a801a8127228c0008bdb088e020408a40679146019a047c8b500023362044c00119cd01f6027917b0b62133c1eb406b88b2198c013403b86661c0c01d406188b2004a02fc05d0266023c049404180260052019c0131e6e061c019801517ae020404a4033806601ac020801500023aac2078166808300cc03580890cd200546ad8e4d00023aac6018eb508aa157c2ea4033802a00cc03e806a806701ac000801501120544019804100c2017a019cbff0002391c85480330b6a3aa202fcc1700bd01f6000807c80d701ac00a8e6c80d7061c0bb81970312022400687110cca060c0b981b91b423774018806a811342a40098027804e006a033c0011a7d009e00a802700ce000445a8eac810f47fc60b407d97fe3552033c015004e3aca030c25d00c100b60008d54804f00b4013808700023b12016c7e31e6e009c6b880272082449c2c78cf300fa397a013ce9d1e6e021c0138001116a3592013c087005a00040338455114600146748027005216ba016c087013602846408d39048600b40008d650cce02242c787008143026c04380010cce228c72b8ce904863c4420c8281088e05cc2538e9b08560f540ca80110185026e043809b000241046b2409b810e019c0008455208233a401486e1017502660188c88811f102c38d40879d3a1a1479b91270b1e33bc6b58e5d00fb090c7d74079825e189203bcbff1ced019e76480011d8600540338fcb1d6d01be09781c480d70c8409280a705021e4c3c580b30ee63b8c0ca842e807700ec041405b89823f0a009c66d0c2e22d4310801300b6457c054810e80bf03ec03e405b80de30da02cc0051c41015673a855f1ced014e6b0855f1abd00fe0d587a080771c1419940398b1e3eba01aca0d141e0cec508402f97fe0012013c5650ac23b0a011c50500a5004e011918b002600045938b2b021d00960558a2a8047113401185130201008e0098001004600945de80a8804b004c011813b0026008c0c680010026008c0128b7716e600e2012c001004a004c011844d001a009c02b802d020213fc1dd814916a62d5c01c402795ce2b9401c40258026008c01e818700ba03d4072402380022c9c01f40138046009c22681010a1e42a41ee900d0342132c06581510af6113430b866d002610940d3851f018e13ea011c027005e00043368023004a424c011809f007d00be017885b0f163b8c0fd8027013e0004226803f02021a4c343868f0d221b0c10f8513007621945b9402f83f6027c00080fd189600fa013c0270102027c01781fb007d00be000802717c602048498e36804f00bc0fd809f000200d41e28027007d00d601781fb013e18848e28475007d00be000802f19722b945739092805f00bc01a4053864245da017c3fb00ae0eec31090b7090e477c8b2878b0f1e08fc35388291f3e0e840ac83eb1e36044423e845721ca436c42e802f04c900ee5ab8b530d2900d60008621238a11d47248c1f212500be0fa87aa804f306c8438ae4804b1b4417882ef0d9a2f0408182c0804718840b58078803f017412e804100ca303a00ec0e90049000e006806b0daa3812000c0030d0a008c00e8001003e00bc014805707fa000c0fd845307761e2c3c78fe110523e7c42191511e363fb403a8463060a089c08882490fa221ec79385c90cfa183401384ba803f007c00083fd08a6008c7f0884308ca00d422c8087077100d6011806f00020ff42298fe11086119400186610c2e457c849402380023ffc00e401f803a007c000802f08a60ff40118843045e1192011d0830039007e000801d0f1a0ff400e800303f6114c3c0882b02da04b475191511e3604441828227003e01dc12491d70d561f5a00fc01d000607ec01a40018046007c1ee84530006007401d8cdf198200041fb8667201e210c2338ce100ca2b7456d80530abe001466e80478ad2069439a912500550006011801f0076337c0008cc08077007c011800315ba) (q (ReplayFast.packedGroup 6 0xa00ec03f11161e8402f853f013100260c880c4800300942478093015a00040c8801b0052028c3c7879b02fe017c8e8804a80030004049800d016a0e6c0828013004a02541d88711089e041c80440018026036413e8000800f07ec012848f012602a405581ef016a015c04780370012006c0538013020a1e4c3c5878f0f2209ec3088773199e20a47cf879b0cea366414082850506407c0ca8063015a2ffc04d801d0252109403481311e861e5c3ca80ff10622204430800701be02ec86390e480d30abc1598f430f2e20c44538881017644fc86380911536179c54b401d816a00740de4063816a07ec1218062801306440044063811e04bc087910900f5015e2558024801302d40128009009712ac0474009801a024c012848f010e022401b82b50096049c004801b014e1e3c3cd807f00be127c254852f205e0352004c48f001220bc056404b801a002405682b5006e01a43ce879b0f221ef41cd80a7037a006c0ca902480130ad401b8243025e012c03482050f3a00243c28072809704bc3e587cd0f3a1e1c07c8007040d009605a8025001605f400d40258016006c0c8800b00360034049839b012e113c04183b1004a29fa013c1890019002e05a80a5015a00a408280950cca200c388800d031202d4005809280431884013400b8016041200ec3a30129002e05280ad1ffe1e3c7cf81b5013e0364014800b011e04bc00e913b0136015c039804b051a0082025c09f0f2219d40da88c70379007605280ad1ffe1e4c7e282810039008605280ad1ffe1e4c7e2801d84760252005c09f014a02b47ff87930ee606d406c800b0022012c045803c8017027c05280ad1ffe1e3c3c987cd0f1606d406c80290c22007489d809b0776015c005876b01b6203480f8021029a06bc085803d055e3f42010c087011243cc3ef8099046e017a005c0a5015a3ffc0da809f01b200743c58ee3010e022400581ef007a203480f80bf003206bc87987df0132437c02f401d8c2202940568fff0f261dcc1408d99226a09ac0f6803d010e0224145801d0032018c05c81af0041007600e818f012d02960798f370026005400d80a1014a1e2c77187930ee60174308811900be030c07183212245030e79b8013002a02d405080c30cca0252061c013002a3cdc08c805f01e6006c05a80a10066024c05287910cea1e2c77187931f8a3ecc02e806d1e523bcc350800d012a004c05080a901560e8c11d829b05020a1414180c3031e06540478f9302be06f4283813102520cac3cb8593028d046608c817f0019046600980151e6e05e4047805d007e021c08c82b5000600f208cc0f31e6e004c00a801b014200cc04980a50f26204c131809481c7049481b80e281e7498c009924e818b131c0628f19014218443df8281204a06540be922700be025c079808e822f19947da410f80da023c05a812f021d0456220853482231f8406940178832111c2bd9127094e163c2d585b9002e04d4315410f815a00f404d824300ae081a084c7931f66111c2538e910e12449c2c781410c55041600980a081af035c019400187620004508409da37e004a041c629013a020a013c665004d03ee220808c80fb00cc056405b8da601f200fc51500b5000e07d801e8003000400140978002025a081c00123f504060008ae4801b000400640f580022c9a078c0011ad103be0008c4a81d7000462c40e980022d4a073c00118f503960008d2281c300046b540dd800233b2069c0011cb503460008eca819b000471540cb800236c2063c0011cfd02ee0008400816b000473640b380022f8a058c0011d9102b60008cda8157000460c40a980023072050c0011d61026e0008ea681330004757409580023aca049c0011c31023e0008da08113000460d40878002307a03bc001191501c60008db280df00046be406b80023632033c0011cf901960008e0480c30004716405f8002377202cc00116e501560008dcc809f000473a404d800233ba023c001195101160008cc4807b0004724403980023972017c001197100b60008df8803700046ab40059a8200060308459002a011c002803900022ffc755400588b200540028039009e0174017801b115a00e422c8033019a011c000808700ba01143338d9f1f763f8442191931d52222c00f401b80720174456802f008e00140278001007201743338e4710b61e4c3c88fc50cea12dc756400580722ffc00d802d007a116400a8004803700bc000803d00d600e40168191009a01dc8c988431f3a00f40358b4f003500be01c8459006600ba016c459002a00e45ff802c800b011c0008ea90cce116401c8033000a464c42587c30ac2000402381911d1248ec0be8dda807b015402c8459002a0644227808d0072300c0008039007a011c0028e891cd60e6c33380c50f7e017c3248a3680b3116400a8039180600b6023802c80ab00e422c8032808f3cdc01cc055008e023c023803900aa013c333862108b201640008065114602b48fe818f0132014a032c055009e01640008039008e199c451806500ce48042538447013e060c7488c890e12415c401406780ca011c00088a30689019602a804f00b200e4818915880b3228c023800118f20164091804714a90166000804700720154027805923fa2b8c57091830b1e14846314059808e00045718ae100720154027866706e2) (ReplayFast.packedGroup 5 0x61c000404380060392020c06d01b1002620d8008807f035c004403d8086002201dc111004900de03e8000803b00740654035803a023a019c01d00e100ae00e806e80530074074401f80060332009d1bf001f0104002d1bf001e01940b98055005646fc00980c70c22003c0328187000a001c033801d00d63eec3c582371146013a007c02b237e111c00780671d3a007c00e800300da06d4035800501b2004c08d8157062a0c3c7dd878b1dc6219402a817f001a09f40148034803f46fc00e806b1d3a0014001806d036a03640078067025e004c7dd878b1dc6219402a817f04fa27c2007c447237e000c03681b5003a01ac059808105d2003c00f800501b21bf405f804f22260044880401f810246fc05984c8801f15bc223808d0ca602048df80b3003e14340da90270aa602dc8df801d01da0ba4223800f011a187400984c10c26016c0c28192803f111c04691bf003e15bc3298374805746fc05a401d8306004c00e4025802a0282010c2f105de06ca005c5ad032a403405e80c100120144140800a803f06b4003817d203d00666a98009a37e00ac0018009004a007c07380dd006601dc02280190042184408680268067000c0c180088033001c00c402b805600241628002805719bc0094029807606ac1bf80c0803f061c00cc0190011002e0148fff0f261e3c7e28f9f05322a4403a4007a152069428680fd0926061c82d855b002a007c0828007003602d404480950cca002c01484cf09a600cc0158036803f00f40d2857708ba007c28688b7088e00fc07b8084807f1434253861b155e1ad41ec403da15215cc00981010d12061c07a81091ffd00ce7ff87931f8a00ca01bc0d300a600f2019ca07073a009a017d1bf0161009602680030066018200cd1bf0005001e0568671015a0064067800919822b6c56e802f199a33841d1802519be199407d861d0882003c089850d0ae202bc00383671515006656d8add015a00bc666844101f615c428682c30dda187432385530c9202fc26780190c2500be05686710672009401782c3015900be6708cdf015a033c0648cc104fa12641d88665151500961a580ac801346fc023400786be0452001c00900260374001800d036a011400a8001000e039c0268665004a01dc0188fbb00a61e2c771817f0205009600981b5003b005474d8000800f06d400980150002129c0da8013002a1bc40004003836a000c00480070d0a00ba003c01d036a004c00a8e9b000d007600e81b50026005474e8006803b00240738077006e029c3c98813056a0134131801301b900260da8f3700070104000c00100ba015c0478007007a002400d801d010e))) (q (ReplayFast.packedGroup 3 0x38406880eb1ffe1e4c7d98611002d002600c8009000a05cc70f4009800a004c04e8e1f012a060c2bd84090afa033c33083f7008a0022002d1bf000a000c0da809d008a0102002c003003200140da800b0f62000422384a72232449c2c780e1006601e401c4019813a46fc00a400b813a0112004c007005e37846ae800b1b49000e01f809d008a00640018043005600c4051809d008a00640218003005600c400a8037007a111c00f800f0f2600241eb87e10b1e333c016400d8fba001c0228015004a026400d8035008e0034011817300bd011e3088037000e3ffc3c58099116a026c11b817100bd011623780151d3a) (q (ReplayFast.packedGroup 2 0x129c223800f000a4464893841904f616ac2dc83d5002202fc05e80090cca28640d186492282035401087608013001c04e91bf002a0004893858f083201140078003019a03c400e80790075001e3ee8007013a0032003c007030e05cc02480f5005203bc02c8023004d0016001809d000a00248df800b00c2) (ReplayFast.packedGroup 1 0x3809d237e00540008447000602342b7860b0a1a3fcc022800f000a449c09080090b1e03d408b80288007000c003809d008a46fc02080150002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37514 : (runProg 6 (evenMask 217) (s37514,get4 s37514 0) p37514).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1374 := (m.upC 26 0 [18, 10] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1463 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1610 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2391 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3214 := (m.upC 62 0 [63, 60, 46] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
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
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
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
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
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
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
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
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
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
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6017 := (m.poolC false [3, 53] [24] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6019 := (m.poolC false [3, 53] [58] 0 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6346 := (m.poolC false [15, 63] [24] 1 0 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 53] [24] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6559 := (m.poolC false [33, 53] [58] 0 0 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 63] [24] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6567 := (m.poolC false [33, 63] [58] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6686 := (m.poolC false [46, 63] [24] 1 0 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h8 h21 h22 h38 h46 h52 h71 h78 h85 h88 h108 h110 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := (R u71 Z300 71)
  have u14 := (R u78 Z671 78)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u101 (R u71 Z2000 71) 101) 119)
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u71 (R u65 Z233 65) 71) 101)
  have good : Claims4 f s37514 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3577,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z892,(R Z4787 u8 8),Z892,Z892⟩,⟨(R (R Z1844 u44 44) u52 52),Z6503,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u116 Z2695 116),(R Z7424 u88 88),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z173,Z3789,Z173,Z173⟩,⟨Z1148,(R Z5444 u22 22),Z1148,Z1148⟩,⟨(R u57 Z2074 57),(R Z6730 u128 128),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u57 Z2929 57),(R (R Z7666 u88 88) u128 128),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R Z485 u14 14),Z4112,(R Z485 u14 14),(R Z485 u14 14)⟩,⟨(R u27 Z1400 27),Z6041,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u37 Z2287 37),Z6908,(R u37 Z2287 37),(R u37 Z2287 37)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u78 Z708 78),Z4512,(R u78 Z708 78),(R u78 Z708 78)⟩,⟨(R u91 Z1591 91),Z6294,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u57 Z2490 57),Z7206,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z936,(R Z4827 u8 8),Z936,Z936⟩,⟨(R u108 Z1862 108),Z6550,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨Z2753,Z7453,Z2753,Z2753⟩⟩,⟨⟨(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),Z3840,(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38),(R (R (R (R Z269 u5 5) u8 8) u14 14) u38 38)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5601,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2145 108),(R Z6781 u88 88),(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨(R u57 Z2951 57),Z7724,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z555 91),Z4284,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1455 21),Z6066,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u110 (R u78 Z2362 78) 110),Z6937,(R u110 (R u78 Z2362 78) 110),(R u110 (R u78 Z2362 78) 110)⟩,Z3202⟩,⟨⟨(R u71 Z755 71),Z4576,(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1623,Z6318,Z1623,Z1623⟩,⟨(R Z2563 u52 52),Z7249,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3689,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1000,(R Z4862 u8 8),Z1000,Z1000⟩,⟨(R u110 (R u101 Z1933 101) 110),Z6590,(R u110 (R u101 Z1933 101) 110),(R u110 (R u101 Z1933 101) 110)⟩,⟨Z2802,Z7514,Z2802,Z2802⟩⟩,⟨⟨(R (R u71 (R Z350 u69 69) 71) u103 103),Z3879,(R (R u71 (R Z350 u69 69) 71) u103 103),(R (R u71 (R Z350 u69 69) 71) u103 103)⟩,⟨Z1347,Z5956,Z1347,Z1347⟩,⟨(R u108 Z2197 108),(R Z6819 u88 88),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨Z2998,Z7788,Z2998,Z2998⟩⟩,⟨⟨(R u108 Z595 108),(R Z4356 u22 22),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1513,Z6178,Z1513,Z1513⟩,⟨Z2392,(R Z6974 u88 88),Z2392,Z2392⟩,Z3269⟩,⟨⟨(R (R Z801 u8 8) u14 14),Z4644,(R (R Z801 u8 8) u14 14),(R (R Z801 u8 8) u14 14)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6372,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2586,Z7304,Z2586,Z2586⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3724,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1036 u88 88),(R Z5212 u22 22),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R Z2032 u38 38),(R Z6686 u128 128),(R Z2032 u38 38),(R Z2032 u38 38)⟩,⟨Z2859,(R Z7633 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R u1 Z417 1),(R Z4020 u8 8),(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1381 91),Z5994,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2260 108),(R Z6847 u128 128),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u116 Z3093 116)⟩,⟨⟨(R (R Z640 u5 5) u14 14),Z4436,(R (R Z640 u5 5) u14 14),(R (R Z640 u5 5) u14 14)⟩,⟨(R u78 Z1543 78),Z6236,(R u78 Z1543 78),(R u78 Z1543 78)⟩,⟨Z2444,Z7004,Z2444,Z2444⟩,Z3286⟩,⟨⟨(R u78 Z818 78),Z4708,(R u78 Z818 78),(R u78 Z818 78)⟩,⟨Z1773,(R Z6463 u88 88),Z1773,Z1773⟩,⟨(R u116 Z2679 116),(R Z7361 u128 128),(R u116 Z2679 116),(R u116 Z2679 116)⟩,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3593,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R Z906 u22 22),(R Z4793 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u108 Z1849 108),Z6522,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u116 Z2699 116),(R Z7431 u88 88),(R u116 Z2699 116),(R u116 Z2699 116)⟩⟩,⟨⟨Z181,Z3811,Z181,Z181⟩,⟨(R u119 (R u71 Z1193 71) 119),(R Z5459 u22 22),(R u119 (R u71 Z1193 71) 119),(R u119 (R u71 Z1193 71) 119)⟩,⟨(R u121 Z2102 121),Z6755,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2938 121),Z7688,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R u78 Z504 78),Z4224,(R u78 Z504 78),(R u78 Z504 78)⟩,⟨(R u27 Z1404 27),Z6045,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u37 Z2296 37),Z6917,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3158⟩,⟨⟨(R u110 (R u78 Z713 78) 110),Z4528,(R u110 (R u78 Z713 78) 110),(R u110 (R u78 Z713 78) 110)⟩,⟨(R u91 Z1598 91),(R Z6302 u88 88),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u121 Z2516 121),(R Z7228 u88 88),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u27 Z951 27),(R Z4835 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1879 37),Z6559,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R (R Z2777 u22 22) u38 38),Z7463,(R (R Z2777 u22 22) u38 38),(R (R Z2777 u22 22) u38 38)⟩⟩,⟨⟨(R u78 Z284 78),Z3859,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5710,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u110 (R u108 Z2155 108) 110),Z6785,(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,⟨(R u57 Z2955 57),Z7736,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z566,Z4300,Z566,Z566⟩,⟨Z1463,Z6071,Z1463,Z1463⟩,⟨(R u110 Z2369 110),(R Z6945 u128 128),(R u110 Z2369 110),(R u110 Z2369 110)⟩,Z3211⟩,⟨⟨(R u71 Z761 71),Z4592,(R u71 Z761 71),(R u71 Z761 71)⟩,⟨Z1644,Z6340,Z1644,Z1644⟩,⟨(R u116 Z2568 116),Z7260,(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3439⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3694,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1011 u52 52),(R Z4869 u8 8),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1937 101),(R Z6600 u128 128),(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u119 Z2836 119),Z7523,(R u119 Z2836 119),(R u119 Z2836 119)⟩⟩,⟨⟨(R u71 Z383 71),Z3891,(R u71 Z383 71),(R u71 Z383 71)⟩,⟨Z1354,Z5966,Z1354,Z1354⟩,⟨(R u108 Z2205 108),(R Z6826 u88 88),(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R Z7811 u128 128),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z605,Z4380,Z605,Z605⟩,⟨(R (R Z1525 u14 14) u22 22),Z6190,(R (R Z1525 u14 14) u22 22),(R (R Z1525 u14 14) u22 22)⟩,⟨Z2406,Z6982,Z2406,Z2406⟩,Z3273⟩,⟨⟨(R u78 Z805 78),Z4660,(R u78 Z805 78),(R u78 Z805 78)⟩,⟨Z1728,(R Z6449 u88 88),Z1728,Z1728⟩,⟨(R (R Z2616 u52 52) u55 55),(R Z7332 u88 88),(R (R Z2616 u52 52) u55 55),(R (R Z2616 u52 52) u55 55)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3756,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z5317 u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨(R (R Z2037 u8 8) u38 38),(R Z6708 u128 128),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,⟨Z2879,(R (R Z7642 u88 88) u128 128),Z2879,Z2879⟩⟩,⟨⟨(R u65 Z437 65),(R Z4036 u8 8),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1385 91),Z6010,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2265 108),(R Z6855 u128 128),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u78 Z647 78),Z4456,(R u78 Z647 78),(R u78 Z647 78)⟩,⟨Z1548,Z6250,Z1548,Z1548⟩,⟨(R (R Z2458 u44 44) u46 46),Z7013,(R (R Z2458 u44 44) u46 46),(R (R Z2458 u44 44) u46 46)⟩,Z3319⟩,⟨⟨Z823,Z4724,Z823,Z823⟩,⟨Z1788,(R Z6484 u88 88),Z1788,Z1788⟩,⟨(R u116 Z2683 116),(R Z7369 u128 128),(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3602,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z922,(R (R Z4802 u8 8) u22 22),Z922,Z922⟩,⟨(R u116 Z1854 116),(R Z6531 u128 128),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u37 (R u21 Z2710 21) 37),Z7436,(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩⟩,⟨⟨Z187,Z3817,Z187,Z187⟩,⟨Z1210,(R Z5463 u22 22),Z1210,Z1210⟩,⟨Z2126,(R Z6767 u88 88),Z2126,Z2126⟩,⟨(R u121 Z2943 121),(R Z7696 u128 128),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4248,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1424 91),(R Z6053 u88 88),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u110 (R u101 Z2310 101) 110),Z6923,(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3173⟩,⟨⟨(R u110 (R u78 Z717 78) 110),Z4544,(R u110 (R u78 Z717 78) 110),(R u110 (R u78 Z717 78) 110)⟩,⟨Z1610,Z6309,Z1610,Z1610⟩,⟨Z2547,(R Z7235 u88 88),Z2547,Z2547⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3652,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u91 Z973 91),(R Z4849 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u101 Z1890 101),(R Z6567 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2784,(R Z7487 u128 128),Z2784,Z2784⟩⟩,⟨⟨(R Z296 u69 69),Z3863,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z1319,Z5748,Z1319,Z1319⟩,⟨(R u110 Z2160 110),(R Z6794 u88 88),(R u110 Z2160 110),(R u110 Z2160 110)⟩,⟨(R u121 Z2975 121),Z7745,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z577,(R Z4316 u22 22),Z577,Z577⟩,⟨(R Z1494 u85 85),Z6089,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u110 (R u78 Z2374 78) 110),Z6950,(R u110 (R u78 Z2374 78) 110),(R u110 (R u78 Z2374 78) 110)⟩,(R Z3237 u55 55)⟩,⟨⟨(R u71 Z770 71),Z4608,(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R (R Z1656 u88 88) u128 128),Z6358,(R (R Z1656 u88 88) u128 128),(R (R Z1656 u88 88) u128 128)⟩,⟨Z2577,Z7269,Z2577,Z2577⟩,Z3446⟩⟩,⟨⟨⟨Z88,Z3712,Z88,Z88⟩,⟨(R Z1015 u52 52),(R Z4900 u8 8),(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨(R u101 Z1941 101),Z6618,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R u119 Z2843 119),Z7531,(R u119 Z2843 119),(R u119 Z2843 119)⟩⟩,⟨⟨Z390,(R Z3988 u8 8),Z390,Z390⟩,⟨Z1358,Z5976,Z1358,Z1358⟩,⟨(R u108 Z2252 108),Z6831,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R u108 Z609 108),Z4396,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u78 Z1532 78),Z6201,(R u78 Z1532 78),(R u78 Z1532 78)⟩,⟨Z2427,Z6989,Z2427,Z2427⟩,Z3277⟩,⟨⟨Z810,Z4676,Z810,Z810⟩,⟨(R Z1737 u38 38),(R Z6453 u88 88),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u119 (R u116 Z2626 116) 119),(R (R Z7342 u88 88) u128 128),(R u119 (R u116 Z2626 116) 119),(R u119 (R u116 Z2626 116) 119)⟩,Z3508⟩⟩,⟨⟨⟨Z161,Z3775,Z161,Z161⟩,⟨Z1139,Z5378,Z1139,Z1139⟩,⟨Z2057,Z6717,Z2057,Z2057⟩,⟨(R u119 (R u116 Z2891 116) 119),(R Z7649 u88 88),(R u119 (R u116 Z2891 116) 119),(R u119 (R u116 Z2891 116) 119)⟩⟩,⟨⟨Z462,Z4060,Z462,Z462⟩,⟨(R u91 Z1392 91),Z6020,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u108 Z2269 108),Z6875,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u78 Z700 78),Z4472,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨(R u27 Z1565 27),Z6261,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u110 Z2463 110),(R Z7035 u128 128),(R u110 Z2463 110),(R u110 Z2463 110)⟩,Z3325⟩,⟨⟨(R u1 Z840 1),(R (R Z4736 u8 8) u22 22),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R Z1814 u103 103),(R (R Z6492 u88 88) u128 128),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u116 Z2687 116),(R Z7396 u128 128),(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3564⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3619,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z932,(R (R Z4809 u8 8) u22 22),Z932,Z932⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6537,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨(R u101 Z2732 101),Z7445,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z191,Z3833,Z191,Z191⟩,⟨(R (R Z1225 u8 8) u22 22),(R Z5469 u22 22),(R (R Z1225 u8 8) u22 22),(R (R Z1225 u8 8) u22 22)⟩,⟨(R (R Z2140 u44 44) u46 46),Z6771,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,⟨(R u57 Z2947 57),(R Z7704 u128 128),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u91 Z544 91),Z4264,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1428 91),Z6058,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u101 Z2317 101),Z6932,(R u101 Z2317 101),(R u101 Z2317 101)⟩,(R u110 Z3192 110)⟩,⟨⟨Z727,Z4560,Z727,Z727⟩,⟨Z1617,Z6313,Z1617,Z1617⟩,⟨Z2559,Z7240,Z2559,Z2559⟩,Z3413⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3665,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z4856 u8 8),Z989,Z989⟩,⟨(R u101 Z1899 101),Z6571,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2794,(R Z7509 u88 88),Z2794,Z2794⟩⟩,⟨⟨(R u71 Z343 71),Z3871,(R u71 Z343 71),(R u71 Z343 71)⟩,⟨Z1329,Z5879,Z1329,Z1329⟩,⟨Z2188,Z6798,Z2188,Z2188⟩,⟨(R u121 Z2979 121),(R Z7767 u128 128),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R Z588 u44 44),(R Z4332 u22 22),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1500,(R Z6098 u128 128),Z1500,Z1500⟩,⟨Z2383,(R Z6958 u128 128),Z2383,Z2383⟩,Z3265⟩,⟨⟨Z784,Z4624,Z784,Z784⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6368,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2581 116),(R Z7295 u88 88),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3469⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3718,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1029,Z4988,Z1029,Z1029⟩,⟨Z2011,(R Z6626 u128 128),Z2011,Z2011⟩,⟨(R u119 (R Z2855 u103 103) 119),Z7541,(R u119 (R Z2855 u103 103) 119),(R u119 (R Z2855 u103 103) 119)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4004 u8 8),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u27 Z1377 27),Z5988,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2256 108),Z6839,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R Z3074 u52 52)⟩,⟨⟨Z618,Z4416,Z618,Z618⟩,⟨Z1539,Z6222,Z1539,Z1539⟩,⟨(R Z2433 u103 103),Z6996,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3281⟩,⟨⟨(R u78 Z814 78),Z4692,(R u78 Z814 78),(R u78 Z814 78)⟩,⟨Z1762,(R Z6458 u88 88),Z1762,Z1762⟩,⟨(R u116 Z2675 116),(R Z7352 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3515⟩⟩,⟨⟨⟨Z165,Z3783,Z165,Z165⟩,⟨(R (R Z1143 u85 85) u88 88),(R Z5433 u22 22),(R (R Z1143 u85 85) u88 88),(R (R Z1143 u85 85) u88 88)⟩,⟨(R Z2061 u103 103),Z6722,(R Z2061 u103 103),(R Z2061 u103 103)⟩,⟨(R u57 Z2917 57),(R Z7657 u88 88),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R Z480 u14 14),Z4088,(R Z480 u14 14),(R Z480 u14 14)⟩,⟨(R u27 Z1396 27),Z6035,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u108 Z2273 108),Z6903,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u110 (R u78 Z704 78) 110),Z4492,(R u110 (R u78 Z704 78) 110),(R u110 (R u78 Z704 78) 110)⟩,⟨(R u91 Z1584 91),Z6282,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u110 (R u108 Z2472 108) 110),(R Z7187 u128 128),(R u110 (R u108 Z2472 108) 110),(R u110 (R u108 Z2472 108) 110)⟩,Z3337⟩,⟨⟨(R u65 Z866 65),(R Z4773 u8 8),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1819,Z6498,Z1819,Z1819⟩,⟨(R u116 Z2691 116),Z7403,(R u116 Z2691 116),(R u116 Z2691 116)⟩,Z3570⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3578,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z898,(R Z4788 u8 8),Z898,Z898⟩,⟨Z1845,Z6504,Z1845,Z1845⟩,⟨(R u116 Z2696 116),(R Z7425 u88 88),(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z178,Z3791,Z178,Z178⟩,⟨(R u21 Z1149 21),(R Z5447 u22 22),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u57 Z2076 57),(R Z6752 u88 88),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2931 121),(R Z7679 u88 88),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u78 Z497 78),Z4116,(R u78 Z497 78),(R u78 Z497 78)⟩,⟨(R u27 Z1401 27),Z6042,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u37 Z2290 37),Z6909,(R u37 Z2290 37),(R u37 Z2290 37)⟩,(R u121 Z3149 121)⟩,⟨⟨(R u110 (R u78 Z710 78) 110),Z4516,(R u110 (R u78 Z710 78) 110),(R u110 (R u78 Z710 78) 110)⟩,⟨(R u91 Z1592 91),Z6295,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2493 57),Z7207,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u27 Z938 27),(R Z4828 u8 8),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R u116 Z1863 116),Z6552,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2764,Z7456,Z2764,Z2764⟩⟩,⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),Z3841,(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5637,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2147 108),Z6782,(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2952 57),(R Z7726 u128 128),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z557 91),Z4288,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u21 Z1456 21),Z6068,(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R u110 (R u78 Z2365 78) 110),Z6938,(R u110 (R u78 Z2365 78) 110),(R u110 (R u78 Z2365 78) 110)⟩,(R u110 Z3203 110)⟩,⟨⟨(R u71 Z758 71),Z4580,(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1626,Z6319,Z1626,Z1626⟩,⟨(R Z2564 u52 52),Z7254,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3690,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1001,(R Z4863 u8 8),Z1001,Z1001⟩,⟨(R u101 Z1934 101),Z6591,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨Z2803,Z7517,Z2803,Z2803⟩⟩,⟨⟨(R (R u71 (R Z352 u69 69) 71) u103 103),Z3881,(R (R u71 (R Z352 u69 69) 71) u103 103),(R (R u71 (R Z352 u69 69) 71) u103 103)⟩,⟨Z1348,Z5961,Z1348,Z1348⟩,⟨(R u108 Z2198 108),(R Z6820 u88 88),(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨Z2999,(R Z7790 u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u108 Z598 108),(R Z4360 u22 22),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R (R Z1521 u14 14) u22 22),(R Z6185 u88 88),(R (R Z1521 u14 14) u22 22),(R (R Z1521 u14 14) u22 22)⟩,⟨Z2401,(R Z6977 u88 88),Z2401,Z2401⟩,Z3270⟩,⟨⟨(R Z802 u8 8),Z4648,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6382,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2587,(R Z7306 u128 128),Z2587,Z2587⟩,Z3475⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3739,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u21 Z1053 21),(R Z5215 u22 22),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6705 u128 128),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨Z2873,(R Z7634 u88 88),Z2873,Z2873⟩⟩,⟨⟨(R u1 Z424 1),(R Z4024 u8 8),(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1382 91),Z5996,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2261 108),Z6848,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R (R Z642 u5 5) u14 14),Z4444,(R (R Z642 u5 5) u14 14),(R (R Z642 u5 5) u14 14)⟩,⟨Z1544,Z6238,Z1544,Z1544⟩,⟨Z2445,Z7006,Z2445,Z2445⟩,Z3288⟩,⟨⟨(R u78 Z819 78),Z4712,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1775,(R Z6464 u88 88),Z1775,Z1775⟩,⟨(R u116 Z2680 116),Z7362,(R u116 Z2680 116),(R u116 Z2680 116)⟩,Z3525⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3594,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z908 u22 22),(R (R Z4799 u8 8) u22 22),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u116 Z1850 116),Z6524,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2700,(R (R Z7433 u88 88) u128 128),Z2700,Z2700⟩⟩,⟨⟨Z184,Z3813,Z184,Z184⟩,⟨(R u119 (R u71 Z1194 71) 119),(R Z5460 u22 22),(R u119 (R u71 Z1194 71) 119),(R u119 (R u71 Z1194 71) 119)⟩,⟨(R u121 Z2106 121),Z6756,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u121 Z2939 121),Z7689,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z509,Z4228,Z509,Z509⟩,⟨(R u91 Z1421 91),Z6046,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R Z2299 u46 46),Z6918,(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3160⟩,⟨⟨(R u78 Z714 78),Z4532,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨Z1606,(R Z6303 u88 88),Z1606,Z1606⟩,⟨(R u121 Z2519 121),(R Z7229 u88 88),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u27 Z954 27),(R Z4838 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1880 37),Z6560,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R (R Z2778 u22 22) u38 38),Z7465,(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨(R u78 Z287 78),Z3860,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5734,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u110 (R u108 Z2156 108) 110),Z6788,(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,⟨(R u57 Z2956 57),Z7738,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z567,Z4304,Z567,Z567⟩,⟨(R u21 Z1467 21),Z6072,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u110 (R u78 Z2370 78) 110),(R Z6947 u88 88),(R u110 (R u78 Z2370 78) 110),(R u110 (R u78 Z2370 78) 110)⟩,Z3214⟩,⟨⟨(R u71 Z764 71),Z4596,(R u71 Z764 71),(R u71 Z764 71)⟩,⟨(R Z1653 u88 88),(R Z6346 u128 128),(R Z1653 u88 88),(R Z1653 u88 88)⟩,⟨(R u116 Z2570 116),Z7262,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3696,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1012 u52 52),(R Z4883 u8 8),(R Z1012 u52 52),(R Z1012 u52 52)⟩,⟨(R u101 Z1938 101),Z6610,(R u101 Z1938 101),(R u101 Z1938 101)⟩,⟨(R u119 Z2837 119),Z7526,(R u119 Z2837 119),(R u119 Z2837 119)⟩⟩,⟨⟨(R u71 Z384 71),(R Z3976 u8 8),(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1355,Z5970,Z1355,Z1355⟩,⟨Z2222,(R (R Z6828 u88 88) u128 128),Z2222,Z2222⟩,⟨(R u57 (R u27 Z3015 27) 57),(R Z7816 u128 128),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z606 108),Z4384,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R (R Z1526 u14 14) u22 22),Z6194,(R (R Z1526 u14 14) u22 22),(R (R Z1526 u14 14) u22 22)⟩,⟨Z2414,Z6983,Z2414,Z2414⟩,Z3274⟩,⟨⟨(R u78 Z806 78),Z4664,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨(R Z1733 u38 38),(R Z6450 u88 88),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2618 u52 52),(R Z7333 u88 88),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3760,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z5323 u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨Z2054,Z6714,Z2054,Z2054⟩,⟨(R (R Z2881 u52 52) u55 55),(R Z7643 u88 88),(R (R Z2881 u52 52) u55 55),(R (R Z2881 u52 52) u55 55)⟩⟩,⟨⟨(R u65 Z441 65),(R Z4040 u8 8),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1387 91),Z6017,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2266 108),Z6858,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u78 Z648 78),Z4460,(R u78 Z648 78),(R u78 Z648 78)⟩,⟨(R u27 Z1554 27),Z6254,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2460 u44 44),(R Z7015 u128 128),(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3321⟩,⟨⟨Z828,Z4728,Z828,Z828⟩,⟨Z1789,(R (R Z6489 u88 88) u128 128),Z1789,Z1789⟩,⟨(R u116 Z2684 116),Z7372,(R u116 Z2684 116),(R u116 Z2684 116)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3603,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z927,(R (R Z4803 u8 8) u22 22),Z927,Z927⟩,⟨(R u108 Z1855 108),(R Z6532 u128 128),(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),Z7441,(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z188,Z3823,Z188,Z188⟩,⟨Z1219,(R Z5466 u22 22),Z1219,Z1219⟩,⟨Z2137,Z6768,Z2137,Z2137⟩,⟨(R u121 Z2944 121),Z7697,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u27 Z524 27),Z4252,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R u91 Z1425 91),(R Z6054 u88 88),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u110 (R u101 Z2311 101) 110),Z6924,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3180⟩,⟨⟨(R u78 Z718 78),Z4548,(R u78 Z718 78),(R u78 Z718 78)⟩,⟨Z1614,Z6310,Z1614,Z1614⟩,⟨Z2548,(R (R Z7237 u88 88) u128 128),Z2548,Z2548⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3658,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u91 Z979 91),(R Z4852 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 Z1891 101),(R Z6568 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2788,(R Z7502 u88 88),Z2788,Z2788⟩⟩,⟨⟨(R u71 Z331 71),Z3864,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1321,Z5829,Z1321,Z1321⟩,⟨(R u110 Z2161 110),Z6795,(R u110 Z2161 110),(R u110 Z2161 110)⟩,⟨(R u121 Z2976 121),(R Z7747 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z579,(R Z4320 u22 22),Z579,Z579⟩,⟨(R Z1495 u85 85),Z6090,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u110 (R u78 Z2375 78) 110),Z6951,(R u110 (R u78 Z2375 78) 110),(R u110 (R u78 Z2375 78) 110)⟩,(R u119 Z3251 119)⟩,⟨⟨Z773,Z4612,Z773,Z773⟩,⟨(R (R Z1657 u88 88) u128 128),Z6362,(R (R Z1657 u88 88) u128 128),(R (R Z1657 u88 88) u128 128)⟩,⟨(R u116 Z2578 116),(R Z7271 u128 128),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3447⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3713,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1018,(R Z4937 u22 22),Z1018,Z1018⟩,⟨(R u37 Z1959 37),Z6619,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u119 Z2847 119),Z7534,(R u119 Z2847 119),(R u119 Z2847 119)⟩⟩,⟨⟨Z392,(R (R Z3992 u8 8) u22 22),Z392,Z392⟩,⟨(R u27 Z1364 27),(R Z5982 u88 88),(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2253 108),Z6834,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R u108 Z610 108),Z4400,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u78 Z1534 78),Z6202,(R u78 Z1534 78),(R u78 Z1534 78)⟩,⟨(R Z2429 u103 103),(R Z6991 u128 128),(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3278⟩,⟨⟨Z811,Z4680,Z811,Z811⟩,⟨Z1759,(R Z6454 u88 88),Z1759,Z1759⟩,⟨(R u119 (R u116 Z2627 116) 119),Z7343,(R u119 (R u116 Z2627 116) 119),(R u119 (R u116 Z2627 116) 119)⟩,Z3509⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3776,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1140,(R Z5420 u22 22),Z1140,Z1140⟩,⟨(R Z2058 u103 103),(R Z6719 u88 88),(R Z2058 u103 103),(R Z2058 u103 103)⟩,⟨(R u116 Z2897 116),(R (R Z7651 u88 88) u128 128),(R u116 Z2897 116),(R u116 Z2897 116)⟩⟩,⟨⟨Z463,(R Z4064 u22 22),Z463,Z463⟩,⟨(R u91 Z1393 91),(R Z6026 u128 128),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2270 108),(R Z6882 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3129⟩,⟨⟨(R u110 (R u78 Z701 78) 110),Z4476,(R u110 (R u78 Z701 78) 110),(R u110 (R u78 Z701 78) 110)⟩,⟨(R u27 Z1570 27),Z6262,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u110 Z2465 110),Z7173,(R u110 Z2465 110),(R u110 Z2465 110)⟩,Z3326⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R Z4739 u8 8),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1815,Z6494,Z1815,Z1815⟩,⟨(R u116 Z2688 116),(R Z7399 u88 88),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z933,(R (R Z4810 u8 8) u22 22),Z933,Z933⟩,⟨(R u108 Z1859 108),Z6538,(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨(R u101 Z2734 101),Z7448,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z192,Z3835,Z192,Z192⟩,⟨(R (R Z1227 u8 8) u22 22),(R Z5470 u22 22),(R (R Z1227 u8 8) u22 22),(R (R Z1227 u8 8) u22 22)⟩,⟨(R Z2141 u44 44),Z6776,(R Z2141 u44 44),(R Z2141 u44 44)⟩,⟨(R u57 Z2948 57),Z7707,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u91 Z546 91),Z4272,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1446,Z6060,Z1446,Z1446⟩,⟨(R u110 Z2356 110),(R Z6934 u88 88),(R u110 Z2356 110),(R u110 Z2356 110)⟩,Z3193⟩,⟨⟨Z728,Z4564,Z728,Z728⟩,⟨Z1620,Z6314,Z1620,Z1620⟩,⟨Z2560,Z7245,Z2560,Z2560⟩,Z3415⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3666,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R Z4857 u8 8),Z990,Z990⟩,⟨(R u101 Z1901 101),Z6572,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2797,(R (R Z7511 u88 88) u128 128),Z2797,Z2797⟩⟩,⟨⟨(R u71 (R Z347 u69 69) 71),Z3873,(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1330,Z5953,Z1330,Z1330⟩,⟨(R Z2193 u44 44),Z6803,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2980 121),Z7771,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨(R Z589 u44 44),(R Z4336 u22 22),(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1501,(R Z6100 u128 128),Z1501,Z1501⟩,⟨Z2388,(R Z6971 u88 88),Z2388,Z2388⟩,Z3266⟩,⟨⟨Z796,Z4628,Z796,Z796⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6369,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2582 116),Z7297,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3470⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3719,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u116 Z1030 116),Z5038,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z2016,(R Z6627 u128 128),Z2016,Z2016⟩,⟨(R u119 (R Z2856 u103 103) 119),Z7543,(R u119 (R Z2856 u103 103) 119),(R u119 (R Z2856 u103 103) 119)⟩⟩,⟨⟨Z406,(R Z4008 u8 8),Z406,Z406⟩,⟨(R u91 Z1378 91),Z5990,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2257 108),Z6840,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z634,Z4420,Z634,Z634⟩,⟨(R u78 Z1540 78),Z6224,(R u78 Z1540 78),(R u78 Z1540 78)⟩,⟨(R Z2434 u103 103),Z6998,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3282⟩,⟨⟨(R u78 Z815 78),Z4696,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨Z1763,(R Z6460 u88 88),Z1763,Z1763⟩,⟨(R u116 Z2676 116),Z7353,(R u116 Z2676 116),(R u116 Z2676 116)⟩,Z3517⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3784,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1144 u85 85) u88 88),(R Z5436 u22 22),(R (R Z1144 u85 85) u88 88),(R (R Z1144 u85 85) u88 88)⟩,⟨(R Z2062 u103 103),Z6723,(R Z2062 u103 103),(R Z2062 u103 103)⟩,⟨(R u57 Z2918 57),(R (R Z7659 u88 88) u128 128),(R u57 Z2918 57),(R u57 Z2918 57)⟩⟩,⟨⟨(R Z481 u14 14),Z4096,(R Z481 u14 14),(R Z481 u14 14)⟩,⟨(R u27 Z1397 27),Z6036,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2274 108),(R Z6905 u88 88),(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u78 Z705 78),Z4500,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R u91 Z1585 91),(R Z6290 u128 128),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u110 (R u108 Z2474 108) 110),Z7192,(R u110 (R u108 Z2474 108) 110),(R u110 (R u108 Z2474 108) 110)⟩,Z3339⟩,⟨⟨Z883,(R Z4783 u8 8),Z883,Z883⟩,⟨Z1822,Z6500,Z1822,Z1822⟩,⟨(R u116 Z2692 116),Z7408,(R u116 Z2692 116),(R u116 Z2692 116)⟩,Z3572⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3579,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z904 u22 22),(R Z4789 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u108 Z1846 108),Z6514,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u116 Z2697 116),(R Z7426 u88 88),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z179,Z3792,Z179,Z179⟩,⟨(R u21 Z1150 21),(R Z5454 u22 22),(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u57 Z2080 57),Z6753,(R u57 Z2080 57),(R u57 Z2080 57)⟩,⟨(R u121 Z2933 121),(R (R Z7681 u88 88) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u78 Z498 78),Z4120,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u27 Z1402 27),Z6043,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u37 Z2291 37),Z6914,(R u37 Z2291 37),(R u37 Z2291 37)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u78 Z711 78),Z4520,(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u91 Z1596 91),Z6296,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u57 Z2497 57),Z7212,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3355⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3639,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u27 Z941 27),(R Z4831 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6557,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2774 u38 38),Z7458,(R Z2774 u38 38),(R Z2774 u38 38)⟩⟩,⟨⟨(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),Z3854,(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38),(R (R (R (R (R Z271 u5 5) u8 8) u14 14) u22 22) u38 38)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5656,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u110 Z2148 110),Z6783,(R u110 Z2148 110),(R u110 Z2148 110)⟩,⟨(R u57 Z2953 57),(R Z7731 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z560,Z4292,Z560,Z560⟩,⟨Z1457,Z6069,Z1457,Z1457⟩,⟨(R u110 Z2367 110),Z6941,(R u110 Z2367 110),(R u110 Z2367 110)⟩,(R u110 Z3204 110)⟩,⟨⟨(R u71 Z759 71),Z4584,(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1628,Z6320,Z1628,Z1628⟩,⟨(R Z2565 u52 52),(R Z7256 u128 128),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3436⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3691,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1003,(R Z4865 u8 8),Z1003,Z1003⟩,⟨(R u101 Z1935 101),Z6592,(R u101 Z1935 101),(R u101 Z1935 101)⟩,⟨Z2804,(R Z7521 u128 128),Z2804,Z2804⟩⟩,⟨⟨(R u71 Z380 71),Z3883,(R u71 Z380 71),(R u71 Z380 71)⟩,⟨Z1350,Z5962,Z1350,Z1350⟩,⟨(R u108 Z2201 108),(R Z6821 u88 88),(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z7795 u128 128),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R u108 Z600 108),(R Z4364 u22 22),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R Z1522 u22 22),(R Z6186 u88 88),(R Z1522 u22 22),(R Z1522 u22 22)⟩,⟨Z2402,(R Z6979 u88 88),Z2402,Z2402⟩,Z3271⟩,⟨⟨(R (R Z803 u8 8) u14 14),Z4652,(R (R Z803 u8 8) u14 14),(R (R Z803 u8 8) u14 14)⟩,⟨Z1712,Z6390,Z1712,Z1712⟩,⟨Z2592,Z7310,Z2592,Z2592⟩,Z3488⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3750,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u21 Z1057 21),(R Z5313 u22 22),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R (R Z2034 u8 8) u38 38),(R Z6706 u128 128),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,⟨Z2874,(R Z7635 u88 88),Z2874,Z2874⟩⟩,⟨⟨Z429,(R Z4028 u8 8),Z429,Z429⟩,⟨(R u91 Z1383 91),Z5998,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2262 108),Z6851,(R u108 Z2262 108),(R u108 Z2262 108)⟩,Z3105⟩,⟨⟨(R (R Z643 u5 5) u14 14),Z4448,(R (R Z643 u5 5) u14 14),(R (R Z643 u5 5) u14 14)⟩,⟨(R u78 Z1545 78),(R Z6246 u88 88),(R u78 Z1545 78),(R u78 Z1545 78)⟩,⟨Z2455,(R Z7008 u128 128),Z2455,Z2455⟩,Z3289⟩,⟨⟨Z820,Z4716,Z820,Z820⟩,⟨Z1786,(R Z6474 u88 88),Z1786,Z1786⟩,⟨(R u116 Z2681 116),Z7365,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3539⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3598,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z909 u22 22),(R (R Z4800 u8 8) u22 22),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u116 (R u108 Z1852 108) 116),(R Z6529 u128 128),(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u37 Z2706 37),Z7434,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z185,Z3814,Z185,Z185⟩,⟨Z1206,(R Z5461 u22 22),Z1206,Z1206⟩,⟨Z2112,Z6761,Z2112,Z2112⟩,⟨(R u121 Z2940 121),Z7692,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z512,Z4240,Z512,Z512⟩,⟨(R u91 Z1422 91),Z6047,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u110 (R u101 Z2304 101) 110),(R Z6920 u88 88),(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3169⟩,⟨⟨(R u110 (R u78 Z715 78) 110),Z4536,(R u110 (R u78 Z715 78) 110),(R u110 (R u78 Z715 78) 110)⟩,⟨Z1608,(R Z6304 u88 88),Z1608,Z1608⟩,⟨Z2537,(R Z7230 u88 88),Z2537,Z2537⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3645,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u91 Z967 91),(R Z4842 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R Z6565 u128 128),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R (R Z2779 u22 22) u38 38),(R Z7467 u128 128),(R (R Z2779 u22 22) u38 38),(R (R Z2779 u22 22) u38 38)⟩⟩,⟨⟨Z289,Z3861,Z289,Z289⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5736,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2157 108),Z6790,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R u121 Z2973 121),(R Z7740 u128 128),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z570,Z4308,Z570,Z570⟩,⟨Z1470,Z6082,Z1470,Z1470⟩,⟨(R u110 (R u78 Z2371 78) 110),Z6948,(R u110 (R u78 Z2371 78) 110),(R u110 (R u78 Z2371 78) 110)⟩,Z3221⟩,⟨⟨(R u71 Z765 71),Z4600,(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R (R Z1654 u88 88) u128 128),(R Z6348 u128 128),(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2571 116),(R Z7264 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3707,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1013 u52 52),(R Z4887 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u110 (R u101 Z1939 101) 110),Z6612,(R u110 (R u101 Z1939 101) 110),(R u110 (R u101 Z1939 101) 110)⟩,⟨(R u119 Z2839 119),Z7528,(R u119 Z2839 119),(R u119 Z2839 119)⟩⟩,⟨⟨(R u71 Z386 71),(R Z3984 u8 8),(R u71 Z386 71),(R u71 Z386 71)⟩,⟨Z1356,Z5972,Z1356,Z1356⟩,⟨(R u108 Z2250 108),Z6829,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7847 u128 128),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R u108 Z607 108),Z4388,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1527,Z6198,Z1527,Z1527⟩,⟨Z2418,Z6984,Z2418,Z2418⟩,Z3275⟩,⟨⟨(R u78 Z807 78),Z4668,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R Z1734 u38 38),(R Z6451 u88 88),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R (R Z2619 u52 52) u55 55),(R Z7335 u88 88),(R (R Z2619 u52 52) u55 55),(R (R Z2619 u52 52) u55 55)⟩,Z3495⟩⟩,⟨⟨⟨Z141,Z3762,Z141,Z141⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),Z5341,(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨Z2055,Z6715,Z2055,Z2055⟩,⟨(R u119 (R u116 Z2886 116) 119),(R Z7644 u88 88),(R u119 (R u116 Z2886 116) 119),(R u119 (R u116 Z2886 116) 119)⟩⟩,⟨⟨Z455,(R Z4044 u8 8),Z455,Z455⟩,⟨(R u91 Z1388 91),Z6018,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2267 108),Z6860,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u57 Z3116 57)⟩,⟨⟨(R Z670 u69 69),Z4464,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u27 Z1558 27),Z6256,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R (R Z2461 u44 44) u46 46),Z7028,(R (R Z2461 u44 44) u46 46),(R (R Z2461 u44 44) u46 46)⟩,Z3322⟩,⟨⟨Z830,Z4732,Z830,Z830⟩,⟨(R Z1812 u103 103),(R (R Z6490 u88 88) u128 128),(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u116 Z2685 116),Z7374,(R u116 Z2685 116),(R u116 Z2685 116)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3604,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z930,(R (R Z4806 u8 8) u22 22),Z930,Z930⟩,⟨(R u116 Z1856 116),Z6534,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7443 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z189,Z3828,Z189,Z189⟩,⟨(R (R Z1222 u8 8) u22 22),(R Z5467 u22 22),(R (R Z1222 u8 8) u22 22),(R (R Z1222 u8 8) u22 22)⟩,⟨(R (R Z2138 u44 44) u46 46),Z6769,(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,⟨(R u121 Z2945 121),Z7700,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u27 Z531 27),(R Z4256 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1426 91),(R Z6055 u88 88),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u101 Z2313 101),Z6929,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R Z3181 u46 46)⟩,⟨⟨Z724,Z4552,Z724,Z724⟩,⟨Z1615,Z6311,Z1615,Z1615⟩,⟨Z2551,Z7238,Z2551,Z2551⟩,Z3380⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3661,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u91 Z980 91),(R Z4853 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1892 101),Z6569,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2790,(R Z7503 u88 88),Z2790,Z2790⟩⟩,⟨⟨(R u71 Z332 71),Z3866,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1324,Z5874,Z1324,Z1324⟩,⟨Z2170,Z6796,Z2170,Z2170⟩,⟨(R u121 Z2977 121),Z7760,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z582,(R Z4324 u22 22),Z582,Z582⟩,⟨Z1496,Z6091,Z1496,Z1496⟩,⟨(R u110 Z2376 110),Z6954,(R u110 Z2376 110),(R u110 Z2376 110)⟩,(R u119 Z3257 119)⟩,⟨⟨Z777,Z4616,Z777,Z777⟩,⟨(R (R Z1658 u88 88) u128 128),Z6364,(R (R Z1658 u88 88) u128 128),(R (R Z1658 u88 88) u128 128)⟩,⟨(R u116 Z2579 116),(R Z7291 u128 128),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3449⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3715,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u116 Z1019 116),Z4946,(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u37 Z1960 37),Z6620,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u119 Z2850 119),Z7536,(R u119 Z2850 119),(R u119 Z2850 119)⟩⟩,⟨⟨Z394,(R Z3996 u8 8),Z394,Z394⟩,⟨(R u27 Z1365 27),(R Z5984 u88 88),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2254 108),Z6836,(R u108 Z2254 108),(R u108 Z2254 108)⟩,Z3052⟩,⟨⟨(R u108 Z611 108),Z4404,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1537,Z6203,Z1537,Z1537⟩,⟨(R Z2430 u103 103),Z6992,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3279⟩,⟨⟨Z812,Z4684,Z812,Z812⟩,⟨Z1760,(R Z6455 u88 88),Z1760,Z1760⟩,⟨(R u116 Z2630 116),Z7344,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3512⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3780,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1141,(R Z5421 u22 22),Z1141,Z1141⟩,⟨(R Z2059 u103 103),Z6720,(R Z2059 u103 103),(R Z2059 u103 103)⟩,⟨(R u57 Z2914 57),(R Z7652 u88 88),(R u57 Z2914 57),(R u57 Z2914 57)⟩⟩,⟨⟨Z469,Z4080,Z469,Z469⟩,⟨Z1394,(R Z6028 u128 128),Z1394,Z1394⟩,⟨(R u108 Z2271 108),Z6901,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u78 Z702 78),Z4480,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u27 Z1571 27),Z6263,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u108 Z2466 108),Z7178,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3327⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R Z4744 u8 8),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R Z1817 u103 103),Z6495,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u116 Z2689 116),Z7401,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3632,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z934,(R (R Z4811 u8 8) u22 22),Z934,Z934⟩,⟨(R u116 Z1860 116),Z6539,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R u119 (R u101 Z2738 101) 119),Z7450,(R u119 (R u101 Z2738 101) 119),(R u119 (R u101 Z2738 101) 119)⟩⟩,⟨⟨Z193,Z3837,Z193,Z193⟩,⟨Z1254,(R Z5472 u22 22),Z1254,Z1254⟩,⟨(R (R Z2143 u44 44) u46 46),(R Z6778 u128 128),(R (R Z2143 u44 44) u46 46),(R (R Z2143 u44 44) u46 46)⟩,⟨(R u57 Z2949 57),Z7709,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4276,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1447,Z6062,Z1447,Z1447⟩,⟨(R u110 Z2358 110),Z6935,(R u110 Z2358 110),(R u110 Z2358 110)⟩,(R u110 Z3194 110)⟩,⟨⟨(R Z749 u7 7),Z4568,(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1621,Z6315,Z1621,Z1621⟩,⟨Z2561,(R Z7247 u128 128),Z2561,Z2561⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3668,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z992,(R Z4858 u8 8),Z992,Z992⟩,⟨(R (R u101 (R Z1904 u69 69) 101) u103 103),Z6582,(R (R u101 (R Z1904 u69 69) 101) u103 103),(R (R u101 (R Z1904 u69 69) 101) u103 103)⟩,⟨Z2799,Z7512,Z2799,Z2799⟩⟩,⟨⟨(R (R u71 (R Z348 u69 69) 71) u103 103),Z3874,(R (R u71 (R Z348 u69 69) 71) u103 103),(R (R u71 (R Z348 u69 69) 71) u103 103)⟩,⟨Z1331,Z5954,Z1331,Z1331⟩,⟨(R Z2194 u44 44),(R Z6805 u128 128),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2981 121),Z7773,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z590 u44 44),(R Z4344 u22 22),(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1504,Z6170,Z1504,Z1504⟩,⟨Z2389,(R Z6972 u88 88),Z2389,Z2389⟩,Z3267⟩,⟨⟨(R (R Z798 u8 8) u14 14),Z4636,(R (R Z798 u8 8) u14 14),(R (R Z798 u8 8) u14 14)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6370,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u116 Z2583 116),Z7298,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3471⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3721,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u116 Z1031 116),Z5041,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z2019,(R Z6628 u128 128),Z2019,Z2019⟩,⟨(R u119 (R Z2857 u103 103) 119),(R Z7545 u128 128),(R u119 (R Z2857 u103 103) 119),(R u119 (R Z2857 u103 103) 119)⟩⟩,⟨⟨(R u1 Z411 1),(R Z4012 u8 8),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1379 91),Z5992,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2258 108),Z6843,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨Z637,Z4428,Z637,Z637⟩,⟨Z1541,(R Z6230 u128 128),Z1541,Z1541⟩,⟨Z2435,(R Z7000 u128 128),Z2435,Z2435⟩,Z3283⟩,⟨⟨(R u78 Z816 78),Z4700,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨Z1765,(R Z6461 u88 88),Z1765,Z1765⟩,⟨(R u116 Z2677 116),Z7354,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3519⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3786,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R (R Z1145 u85 85) u88 88),(R Z5439 u22 22),(R (R Z1145 u85 85) u88 88),(R (R Z1145 u85 85) u88 88)⟩,⟨(R u57 Z2067 57),Z6726,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u57 Z2926 57),(R Z7662 u88 88),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R Z482 u14 14),Z4100,(R Z482 u14 14),(R Z482 u14 14)⟩,⟨(R u27 Z1398 27),Z6038,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2275 108),Z6906,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u110 (R u78 Z706 78) 110),Z4504,(R u110 (R u78 Z706 78) 110),(R u110 (R u78 Z706 78) 110)⟩,⟨(R u91 Z1586 91),(R Z6292 u128 128),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u110 Z2476 110),Z7194,(R u110 Z2476 110),(R u110 Z2476 110)⟩,Z3341⟩,⟨⟨Z885,(R (R Z4784 u8 8) u22 22),Z885,Z885⟩,⟨Z1825,Z6501,Z1825,Z1825⟩,⟨(R u116 Z2693 116),(R Z7410 u128 128),(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3574⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3591,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z905 u22 22),(R Z4792 u8 8),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u116 Z1847 116),Z6516,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u116 Z2698 116),(R Z7429 u88 88),(R u116 Z2698 116),(R u116 Z2698 116)⟩⟩,⟨⟨Z180,Z3810,Z180,Z180⟩,⟨(R (R Z1173 u7 7) u55 55),(R Z5457 u22 22),(R (R Z1173 u7 7) u55 55),(R (R Z1173 u7 7) u55 55)⟩,⟨(R u121 Z2093 121),Z6754,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2934 121),(R (R Z7686 u88 88) u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z501,Z4212,Z501,Z501⟩,⟨(R u27 Z1403 27),Z6044,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u37 Z2294 37),(R Z6916 u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3155⟩,⟨⟨(R u110 (R u78 Z712 78) 110),Z4524,(R u110 (R u78 Z712 78) 110),(R u110 (R u78 Z712 78) 110)⟩,⟨(R u91 Z1597 91),(R Z6301 u88 88),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u57 Z2503 57),(R Z7227 u88 88),(R u57 Z2503 57),(R u57 Z2503 57)⟩,Z3357⟩⟩,⟨⟨⟨Z35,Z3641,Z35,Z35⟩,⟨(R u27 Z945 27),(R Z4834 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1878 37),Z6558,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R (R Z2776 u22 22) u38 38),(R Z7460 u128 128),(R (R Z2776 u22 22) u38 38),(R (R Z2776 u22 22) u38 38)⟩⟩,⟨⟨(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),Z3858,(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38),(R (R (R (R Z272 u5 5) u14 14) u22 22) u38 38)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5659,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u110 (R u108 Z2154 108) 110),Z6784,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,⟨(R u57 Z2954 57),Z7733,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z565,Z4296,Z565,Z565⟩,⟨(R u21 Z1461 21),Z6070,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u110 (R u78 Z2368 78) 110),Z6943,(R u110 (R u78 Z2368 78) 110),(R u110 (R u78 Z2368 78) 110)⟩,(R Z3206 u128 128)⟩,⟨⟨Z760,Z4588,Z760,Z760⟩,⟨Z1635,Z6338,Z1635,Z1635⟩,⟨(R Z2567 u52 52),Z7257,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3437⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3692,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1006,(R Z4867 u8 8),Z1006,Z1006⟩,⟨(R u110 (R u101 Z1936 101) 110),(R Z6598 u128 128),(R u110 (R u101 Z1936 101) 110),(R u110 (R u101 Z1936 101) 110)⟩,⟨(R u119 Z2834 119),Z7522,(R u119 Z2834 119),(R u119 Z2834 119)⟩⟩,⟨⟨(R u71 Z381 71),Z3888,(R u71 Z381 71),(R u71 Z381 71)⟩,⟨Z1353,Z5963,Z1353,Z1353⟩,⟨(R u108 Z2203 108),(R Z6824 u88 88),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7809,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z602,(R Z4368 u22 22),Z602,Z602⟩,⟨(R (R Z1524 u14 14) u22 22),(R Z6188 u88 88),(R (R Z1524 u14 14) u22 22),(R (R Z1524 u14 14) u22 22)⟩,⟨Z2404,(R (R Z6981 u88 88) u128 128),Z2404,Z2404⟩,Z3272⟩,⟨⟨(R u78 Z804 78),Z4656,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨Z1726,(R Z6398 u128 128),Z1726,Z1726⟩,⟨Z2594,Z7312,Z2594,Z2594⟩,Z3489⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3752,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z5316 u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z2035 u8 8) u38 38),(R Z6707 u128 128),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,⟨Z2875,(R Z7638 u88 88),Z2875,Z2875⟩⟩,⟨⟨(R u65 Z434 65),(R Z4032 u8 8),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1384 91),Z6000,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2263 108),Z6853,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R Z644 u5 5),Z4452,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨(R u78 Z1546 78),(R Z6248 u88 88),(R u78 Z1546 78),(R u78 Z1546 78)⟩,⟨(R (R Z2457 u44 44) u46 46),Z7011,(R (R Z2457 u44 44) u46 46),(R (R Z2457 u44 44) u46 46)⟩,Z3317⟩,⟨⟨Z822,Z4720,Z822,Z822⟩,⟨Z1787,(R Z6482 u88 88),Z1787,Z1787⟩,⟨(R u116 Z2682 116),Z7367,(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3540⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3599,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z920,(R (R Z4801 u8 8) u22 22),Z920,Z920⟩,⟨(R u108 Z1853 108),(R Z6530 u128 128),(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨(R u37 Z2708 37),Z7435,(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z186,Z3816,Z186,Z186⟩,⟨Z1208,(R Z5462 u22 22),Z1208,Z1208⟩,⟨Z2117,Z6764,Z2117,Z2117⟩,⟨(R u121 Z2941 121),Z7694,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R u27 Z518 27),Z4244,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1423 91),Z6048,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u110 (R u101 Z2307 101) 110),Z6922,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3171⟩,⟨⟨(R u110 (R u78 Z716 78) 110),Z4540,(R u110 (R u78 Z716 78) 110),(R u110 (R u78 Z716 78) 110)⟩,⟨Z1609,Z6306,Z1609,Z1609⟩,⟨Z2541,(R Z7233 u88 88),Z2541,Z2541⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3651,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z971 91),(R Z4845 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6566 u128 128),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨Z2783,Z7480,Z2783,Z2783⟩⟩,⟨⟨(R u78 Z293 78),Z3862,(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1307,Z5747,Z1307,Z1307⟩,⟨(R u108 Z2158 108),(R Z6792 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,⟨(R u121 Z2974 121),Z7743,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z576,Z4312,Z576,Z576⟩,⟨Z1483,Z6084,Z1483,Z1483⟩,⟨(R u110 (R u78 Z2373 78) 110),Z6949,(R u110 (R u78 Z2373 78) 110),(R u110 (R u78 Z2373 78) 110)⟩,Z3227⟩,⟨⟨(R u71 Z768 71),Z4604,(R u71 Z768 71),(R u71 Z768 71)⟩,⟨(R Z1655 u128 128),(R Z6354 u88 88),(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨Z2573,Z7267,Z2573,Z2573⟩,Z3445⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3708,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1014 u52 52),(R Z4894 u8 8),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u110 (R u101 Z1940 101) 110),Z6617,(R u110 (R u101 Z1940 101) 110),(R u110 (R u101 Z1940 101) 110)⟩,⟨(R u119 Z2841 119),(R Z7530 u128 128),(R u119 Z2841 119),(R u119 Z2841 119)⟩⟩,⟨⟨(R u71 Z388 71),(R Z3987 u8 8),(R u71 Z388 71),(R u71 Z388 71)⟩,⟨Z1357,Z5974,Z1357,Z1357⟩,⟨(R u108 Z2251 108),Z6830,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z608,Z4392,Z608,Z608⟩,⟨Z1528,Z6200,Z1528,Z1528⟩,⟨Z2421,Z6987,Z2421,Z2421⟩,Z3276⟩,⟨⟨Z808,Z4672,Z808,Z808⟩,⟨(R Z1735 u38 38),(R Z6452 u88 88),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u119 (R u116 Z2621 116) 119),(R Z7340 u88 88),(R u119 (R u116 Z2621 116) 119),(R u119 (R u116 Z2621 116) 119)⟩,Z3496⟩⟩,⟨⟨⟨Z150,Z3763,Z150,Z150⟩,⟨Z1138,Z5348,Z1138,Z1138⟩,⟨Z2056,Z6716,Z2056,Z2056⟩,⟨(R u119 Z2888 119),(R Z7647 u88 88),(R u119 Z2888 119),(R u119 Z2888 119)⟩⟩,⟨⟨Z459,(R Z4048 u8 8),Z459,Z459⟩,⟨(R u91 Z1389 91),Z6019,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2268 108),(R Z6862 u128 128),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u78 Z699 78),Z4468,(R u78 Z699 78),(R u78 Z699 78)⟩,⟨(R u27 Z1564 27),Z6258,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R u110 (R u108 Z2462 108) 110),(R Z7030 u128 128),(R u110 (R u108 Z2462 108) 110),(R u110 (R u108 Z2462 108) 110)⟩,Z3323⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R Z4735 u8 8),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨(R Z1813 u103 103),(R (R Z6491 u88 88) u128 128),(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u116 Z2686 116),(R Z7376 u128 128),(R u116 Z2686 116),(R u116 Z2686 116)⟩,Z3563⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3613,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z931,(R (R Z4807 u8 8) u22 22),Z931,Z931⟩,⟨Z1857,Z6536,Z1857,Z1857⟩,⟨(R u119 (R u101 Z2729 101) 119),Z7444,(R u119 (R u101 Z2729 101) 119),(R u119 (R u101 Z2729 101) 119)⟩⟩,⟨⟨Z190,Z3830,Z190,Z190⟩,⟨(R (R Z1224 u8 8) u22 22),(R Z5468 u22 22),(R (R Z1224 u8 8) u22 22),(R (R Z1224 u8 8) u22 22)⟩,⟨(R (R Z2139 u44 44) u46 46),Z6770,(R (R Z2139 u44 44) u46 46),(R (R Z2139 u44 44) u46 46)⟩,⟨Z2946,Z7702,Z2946,Z2946⟩⟩,⟨⟨Z534,Z4260,Z534,Z534⟩,⟨(R u91 Z1427 91),(R Z6056 u88 88),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u101 Z2316 101),(R Z6931 u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R Z3183 u46 46)⟩,⟨⟨Z725,Z4556,Z725,Z725⟩,⟨Z1616,Z6312,Z1616,Z1616⟩,⟨Z2558,Z7239,Z2558,Z2558⟩,Z3401⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3663,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z985,(R Z4855 u8 8),Z985,Z985⟩,⟨(R u101 Z1898 101),Z6570,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2792,(R Z7504 u88 88),Z2792,Z2792⟩⟩,⟨⟨(R u71 Z334 71),Z3868,(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1326,Z5878,Z1326,Z1326⟩,⟨Z2181,Z6797,Z2181,Z2181⟩,⟨(R u121 Z2978 121),(R Z7762 u128 128),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4328 u22 22),(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R Z1498 u85 85),Z6092,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨Z2382,Z6956,Z2382,Z2382⟩,(R Z3260 u128 128)⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨Z1659,Z6366,Z1659,Z1659⟩,⟨(R u116 Z2580 116),Z7293,(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3463⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3716,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u116 Z1025 116),(R Z4956 u22 22),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u37 Z1969 37),(R Z6625 u128 128),(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u119 (R Z2853 u103 103) 119),(R Z7538 u128 128),(R u119 (R Z2853 u103 103) 119),(R u119 (R Z2853 u103 103) 119)⟩⟩,⟨⟨Z397,(R Z4000 u8 8),Z397,Z397⟩,⟨(R u27 Z1374 27),Z5986,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2255 108),(R Z6838 u128 128),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨Z612,Z4412,Z612,Z612⟩,⟨(R u78 Z1538 78),Z6204,(R u78 Z1538 78),(R u78 Z1538 78)⟩,⟨(R Z2432 u103 103),Z6993,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3280⟩,⟨⟨Z813,Z4688,Z813,Z813⟩,⟨Z1761,(R Z6456 u88 88),Z1761,Z1761⟩,⟨(R u116 Z2674 116),Z7345,(R u116 Z2674 116),(R u116 Z2674 116)⟩,Z3514⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3782,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1142 u85 85) u88 88),(R Z5432 u22 22),(R (R Z1142 u85 85) u88 88),(R (R Z1142 u85 85) u88 88)⟩,⟨(R Z2060 u103 103),Z6721,(R Z2060 u103 103),(R Z2060 u103 103)⟩,⟨(R u57 Z2916 57),(R Z7655 u88 88),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z475,Z4084,Z475,Z475⟩,⟨(R u27 Z1395 27),Z6034,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2272 108),Z6902,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u78 Z703 78),Z4488,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u91 Z1580 91),Z6264,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u108 Z2468 108),Z7180,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3331⟩,⟨⟨(R u65 Z859 65),(R (R Z4769 u8 8) u22 22),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1818,Z6496,Z1818,Z1818⟩,⟨(R u116 Z2690 116),Z7402,(R u116 Z2690 116),(R u116 Z2690 116)⟩,Z3569⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3633,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z935,(R Z4826 u8 8),Z935,Z935⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6540,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨(R u119 (R u101 Z2740 101) 119),(R Z7452 u128 128),(R u119 (R u101 Z2740 101) 119),(R u119 (R u101 Z2740 101) 119)⟩⟩,⟨⟨Z247,Z3839,Z247,Z247⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5529,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u110 (R u108 Z2144 108) 110),Z6779,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,⟨(R u57 Z2950 57),(R Z7711 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u91 Z554 91),Z4280,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1450,Z6064,Z1450,Z1450⟩,⟨(R u110 Z2361 110),Z6936,(R u110 Z2361 110),(R u110 Z2361 110)⟩,(R u110 Z3201 110)⟩,⟨⟨(R u71 Z752 71),Z4572,(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1622,Z6316,Z1622,Z1622⟩,⟨(R Z2562 u52 52),Z7248,(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3427⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3670,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z995,(R Z4861 u8 8),Z995,Z995⟩,⟨(R u101 Z1932 101),Z6589,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨Z2800,Z7513,Z2800,Z2800⟩⟩,⟨⟨(R (R u71 (R Z349 u69 69) 71) u103 103),Z3875,(R (R u71 (R Z349 u69 69) 71) u103 103),(R (R u71 (R Z349 u69 69) 71) u103 103)⟩,⟨Z1344,Z5955,Z1344,Z1344⟩,⟨(R Z2195 u44 44),(R Z6818 u88 88),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u121 Z2982 121),(R Z7775 u128 128),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z591 u44 44),(R Z4348 u22 22),(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1507,Z6174,Z1507,Z1507⟩,⟨Z2391,(R Z6973 u88 88),Z2391,Z2391⟩,Z3268⟩,⟨⟨(R (R Z799 u8 8) u14 14),Z4640,(R (R Z799 u8 8) u14 14),(R (R Z799 u8 8) u14 14)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6371,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2584,Z7299,Z2584,Z2584⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3722,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u116 Z1035 116),(R Z5211 u22 22),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z2028,Z6678,Z2028,Z2028⟩,⟨(R u119 (R Z2858 u103 103) 119),(R Z7565 u128 128),(R u119 (R Z2858 u103 103) 119),(R u119 (R Z2858 u103 103) 119)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4016 u8 8),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1380 91),Z5993,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2259 108),Z6845,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R (R Z639 u5 5) u14 14),Z4432,(R (R Z639 u5 5) u14 14),(R (R Z639 u5 5) u14 14)⟩,⟨(R u78 Z1542 78),Z6234,(R u78 Z1542 78),(R u78 Z1542 78)⟩,⟨Z2443,Z7001,Z2443,Z2443⟩,Z3284⟩,⟨⟨(R u78 Z817 78),Z4704,(R u78 Z817 78),(R u78 Z817 78)⟩,⟨Z1771,(R Z6462 u88 88),Z1771,Z1771⟩,⟨(R u116 Z2678 116),Z7359,(R u116 Z2678 116),(R u116 Z2678 116)⟩,Z3522⟩⟩,⟨⟨⟨Z172,Z3787,Z172,Z172⟩,⟨(R Z1147 u88 88),(R Z5443 u22 22),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u57 Z2070 57),Z6728,(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u57 Z2928 57),(R Z7664 u88 88),(R u57 Z2928 57),(R u57 Z2928 57)⟩⟩,⟨⟨(R Z484 u14 14),Z4108,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u27 Z1399 27),Z6040,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2276,Z6907,Z2276,Z2276⟩,(R u121 Z3143 121)⟩,⟨⟨(R u110 (R u78 Z707 78) 110),Z4508,(R u110 (R u78 Z707 78) 110),(R u110 (R u78 Z707 78) 110)⟩,⟨(R u91 Z1590 91),Z6293,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2479 108),Z7205,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3351⟩,⟨⟨Z887,(R Z4786 u8 8),Z887,Z887⟩,⟨Z1831,Z6502,Z1831,Z1831⟩,⟨(R u116 Z2694 116),(R Z7423 u88 88),(R u116 Z2694 116),(R u116 Z2694 116)⟩,Z3575⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37514 ok37514)
