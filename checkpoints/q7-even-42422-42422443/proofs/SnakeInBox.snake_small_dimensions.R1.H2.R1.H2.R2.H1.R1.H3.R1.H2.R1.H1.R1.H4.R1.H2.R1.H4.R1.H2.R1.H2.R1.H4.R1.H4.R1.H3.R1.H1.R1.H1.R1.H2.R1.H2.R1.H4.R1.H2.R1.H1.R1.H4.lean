import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1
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
private def s9747 : Store4 := (node (node (node (node (node (lf 286725) (lf 3350935) (lf 286725) (lf 286725)) (node (lf 51131384569869) (lf 114358605185036) (lf 51131384569869) (lf 51131384569869)) (node (lf 1482931) (lf 120960238452816) (lf 1482931) (lf 1482931)) (lf 1794203)) (node (node (lf 112161730035853) (lf 3342685) (lf 112161730035853) (lf 112161730035853)) (node (lf 1302559) (lf 84672327663636) (lf 1302559) (lf 1302559)) (lf 12819325087) (lf 909419)) (node (node (lf 10182836931262867980292) (lf 12013797408) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 98967590600869) (lf 103364428267546) (lf 98967590600869) (lf 98967590600869)) (lf 44535120437257) (lf 17114816731)) (node (node (lf 18143888236565) (lf 10737680392) (lf 18143888236565) (lf 18143888236565)) (node (lf 3288702989) (lf 107763145932836) (lf 3288702989) (lf 3288702989)) (lf 1513271052884099144) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3260741) (lf 1409359877) (lf 1409359877)) (node (lf 121506840682651) (lf 9932275726) (lf 121506840682651) (lf 121506840682651)) (lf 103915996881045) (lf 1567320846287716380)) (node (node (lf 1216014783430770703) (lf 3252619) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 12819112095) (lf 90169885884436) (lf 12819112095) (lf 12819112095)) (lf 12953575585) (lf 13503584176538449985582)) (node (node (lf 1515681) (lf 12013928496) (lf 1515681) (lf 1515681)) (node (lf 1384489) (lf 120956614574106) (lf 1384489) (lf 1384489)) (lf 1794253) (lf 2089151)) (node (node (lf 15944730714125) (lf 13153894408) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915728511141) (lf 107763951239216) (lf 103915728511141) (lf 103915728511141)) (lf 1728709) (lf 3293455))) (node (node (node (lf 2483200005) (lf 3293515) (lf 2483200005) (lf 2483200005)) (node (lf 121506572230797) (lf 11811553294) (lf 121506572230797) (lf 121506572230797)) (lf 1531963) (lf 2080926)) (node (node (lf 14027202721) (lf 1466376) (lf 14027202721) (lf 14027202721)) (node (lf 1297089471455674396) (lf 114359142055956) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 12953526433) (lf 1974449)) (node (node (lf 10404369013426501156891) (lf 13154803780) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 12416524453) (lf 7231970441589584003104) (lf 12416524453) (lf 12416524453)) (lf 14027432077) (lf 3178761)) (node (node (lf 18143888187405) (lf 9395355660) (lf 18143888187405) (lf 18143888187405)) (node (lf 1433647) (lf 8117450201319434911804) (lf 1433647) (lf 1433647)) (lf 1613973) (lf 3227925))) (node (node (node (lf 1188989886728839172) (lf 3342673) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 121508719763613) (lf 13153894414) (lf 121508719763613) (lf 121508719763613)) (lf 68723570860085) (lf 15369543845)) (node (node (lf 13960085664) (lf 12013699092) (lf 13960085664) (lf 13960085664)) (node (lf 1351717) (lf 87971265249306) (lf 1351717) (lf 1351717)) (lf 1459205866317692932) (lf 2072821)) (node (node (lf 981886983952629915) (lf 9395339272) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1342130966965370914) (lf 114359947362336) (lf 1342130966965370914) (lf 1342130966965370914)) (lf 5436465167) (lf 3178765)) (node (node (lf 51131384602653) (lf 90169349013516) (lf 51131384602653) (lf 51131384602653)) (node (lf 7449468943) (lf 12617367612) (lf 7449468943) (lf 7449468943)) (lf 1810651) (lf 3178785)))) (node (node (node (node (lf 548883) (lf 3178821) (lf 548883) (lf 548883)) (node (lf 88521223397525) (lf 936825695689637900) (lf 88521223397525) (lf 88521223397525)) (node (lf 1532083) (lf 13959544912) (lf 1532083) (lf 1532083)) (lf 1810525)) (node (node (lf 148437157003279) (lf 3318163) (lf 148437157003279) (lf 148437157003279)) (node (lf 18144022454287) (lf 6051252713483388846100) (lf 18144022454287) (lf 18144022454287)) (lf 17114325151) (lf 62129856929839)) (node (node (lf 1243022086335799300) (lf 98417029005344) (lf 1243022086335799300) (lf 1243022086335799300)) (node (lf 125355869667493) (lf 8117450182627737239578) (lf 125355869667493) (lf 125355869667493)) (lf 745551) (lf 2072701)) (node (node (lf 18143888236557) (lf 11006148616) (lf 18143888236557) (lf 18143888236557)) (node (lf 4094009381) (lf 114360215797796) (lf 4094009381) (lf 4094009381)) (lf 1513271053890756686) (lf 3211535))) (node (node (node (lf 4630585349) (lf 3342661) (lf 4630585349) (lf 4630585349)) (node (lf 86322065875085) (lf 10334978062) (lf 86322065875085) (lf 86322065875085)) (lf 1515699) (lf 1135028616763637916)) (node (node (lf 11879587981) (lf 3187075) (lf 11879587981) (lf 11879587981)) (node (lf 12819095707) (lf 96766955749396) (lf 12819095707) (lf 12819095707)) (lf 106115557105825) (lf 1974385)) (node (node (lf 1269787) (lf 990895284127760444) (lf 1269787) (lf 1269787)) (node (lf 26940786647049) (lf 10335666202) (lf 26940786647049) (lf 26940786647049)) (lf 15705260236) (lf 17047617728)) (node (node (lf 51129237069845) (lf 13959299080) (lf 51129237069845) (lf 51129237069845)) (node (lf 97318390243469) (lf 114361021104176) (lf 97318390243469) (lf 97318390243469)) (lf 1810629) (lf 3326223))) (node (node (node (lf 4630683653) (lf 3178833) (lf 4630683653) (lf 4630683653)) (node (lf 121508719730843) (lf 96764405612558) (lf 121508719730843) (lf 121508719730843)) (lf 4094124059) (lf 17047437470)) (node (node (lf 11812470924) (lf 12013633548) (lf 11812470924) (lf 11812470924)) (node (lf 10625756967207516225564) (lf 120956211920916) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 12953460897) (lf 16174948529)) (node (node (lf 10404369013426366930962) (lf 13960110160) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 12416589993) (lf 103364830920736) (lf 12416589993) (lf 12416589993)) (lf 13758931085) (lf 3211529)) (node (node (lf 51129505521685) (lf 81373255860236) (lf 51129505521685) (lf 51129505521685)) (node (lf 3288719375) (lf 107764756545596) (lf 3288719375) (lf 3288719375)) (lf 1098999269451923604) (lf 3162395))) (node (node (node (lf 1155085) (lf 3178845) (lf 1155085) (lf 1155085)) (node (lf 103914386137229) (lf 13959299086) (lf 103914386137229) (lf 103914386137229)) (lf 139100906021037) (lf 134155788124324)) (node (node (lf 1812111379) (lf 990890334647713818) (lf 1812111379) (lf 1812111379)) (node (lf 55528894275619) (lf 90170288537626) (lf 55528894275619) (lf 55528894275619)) (lf 11953940559313576148996) (lf 2007221)) (node (node (lf 119859250954395) (lf 114696) (lf 119859250954395) (lf 119859250954395)) (node (lf 1417261) (lf 120957017227296) (lf 1417261) (lf 1417261)) (lf 7449731087) (lf 3195149)) (node (node (lf 33537050976269) (lf 96766418878476) (lf 33537050976269) (lf 33537050976269)) (node (lf 1556655) (lf 114362363281476) (lf 1556655) (lf 1556655)) (lf 14832853147) (lf 3277089)))) (node (node (node (node (lf 1161964990027153412) (lf 3195205) (lf 1161964990027153412) (lf 1161964990027153412)) (node (lf 88521223397517) (lf 120955675049996) (lf 88521223397517) (lf 88521223397517)) (node (lf 33538661720085) (lf 14764851292) (lf 33538661720085) (lf 33538661720085)) (lf 1567305453124927516)) (node (node (lf 148439304486927) (lf 3285391) (lf 148439304486927) (lf 148439304486927)) (node (lf 105014166282395) (lf 87970862596116) (lf 105014166282395) (lf 105014166282395)) (lf 1581121) (lf 13503521126143666798638)) (node (node (lf 1319061) (lf 990890335318802468) (lf 1319061) (lf 1319061)) (node (lf 125356406538405) (lf 107762474844186) (lf 125356406538405) (lf 125356406538405)) (lf 876635) (lf 16980353213)) (node (node (lf 33537319477275) (lf 11811553288) (lf 33537319477275) (lf 33537319477275)) (node (lf 3020201997) (lf 120957285662756) (lf 3020201997) (lf 3020201997)) (lf 16107839692) (lf 3244303))) (node (node (node (lf 1409392645) (lf 3162443) (lf 1409392645) (lf 1409392645)) (node (lf 103914386186389) (lf 10737680398) (lf 103914386186389) (lf 103914386186389)) (lf 1564851) (lf 2080986)) (node (node (lf 14027071629) (lf 3219847) (lf 14027071629) (lf 14027071629)) (node (lf 104464343359642) (lf 103364025614356) (lf 104464343359642) (lf 104464343359642)) (lf 12953559217) (lf 62129856716849)) (node (node (lf 10404224882845128286226) (lf 12617932860) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 101716705222821) (lf 90170691190816) (lf 101716705222821) (lf 101716705222821)) (lf 14027432133) (lf 16913400000)) (node (node (lf 51129237069837) (lf 14764703752) (lf 51129237069837) (lf 51129237069837)) (node (lf 103915728511117) (lf 120958090969136) (lf 103915728511117) (lf 103915728511117)) (lf 1810581) (lf 3178773))) (node (node (node (lf 145138219294724) (lf 3211601) (lf 145138219294724) (lf 145138219294724)) (node (lf 103914654638221) (lf 12616957966) (lf 103914654638221) (lf 103914654638221)) (lf 105016045559963) (lf 53332555735073)) (node (node (lf 13959954572) (lf 1466382) (lf 13959954572) (lf 13959954572)) (node (lf 1319071) (lf 9933013012) (lf 1319071) (lf 1319071)) (lf 565315) (lf 137455329755314)) (node (node (lf 102265185861787) (lf 14765416540) (lf 102265185861787) (lf 102265185861787)) (node (lf 1342130966160048162) (lf 8117450185926272122912) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14832738445) (lf 3227913)) (node (node (lf 33537319477261) (lf 7674539165976971395084) (lf 33537319477261) (lf 33537319477261)) (node (lf 7449485359) (lf 114361826410556) (lf 7449485359) (lf 7449485359)) (lf 1794139) (lf 3195163))) (node (node (node (lf 147336437276676) (lf 3195229) (lf 147336437276676) (lf 147336437276676)) (node (lf 121506572181645) (lf 14764703758) (lf 121506572181645) (lf 121506572181645)) (lf 7084401006900703232156) (lf 1974441)) (node (node (lf 1220629) (lf 12013748250) (lf 1220629) (lf 1220629)) (node (lf 55528357437477) (lf 96767358402586) (lf 55528357437477) (lf 55528357437477)) (lf 1459221259480481796) (lf 16980598971)) (node (node (lf 119859250970779) (lf 9932275720) (lf 119859250970779) (lf 119859250970779)) (node (lf 3288703013) (lf 10738319392) (lf 3288703013) (lf 3288703013)) (lf 1712209) (lf 3244301)) (node (node (lf 51129237020685) (lf 103363488743436) (lf 51129237020685) (lf 51129237020685)) (node (lf 1450033) (lf 120959433146436) (lf 1450033) (lf 1450033)) (lf 1794259) (lf 3195173)))) (node (node (node (node (lf 872488965) (lf 3227973) (lf 872488965) (lf 872488965)) (node (lf 103914654638235) (lf 9396142092) (lf 103914654638235) (lf 103914654638235)) (lf 103916265447589) (lf 12839492374438441861148)) (node (node (lf 148439304617999) (lf 3309935) (lf 148439304617999) (lf 148439304617999)) (node (lf 10805829787) (lf 720657311621971988) (lf 10805829787) (lf 10805829787)) (lf 12953575601) (lf 110621361578709332567638062)) (node (node (lf 1515669) (lf 12013830180) (lf 1515669) (lf 1515669)) (node (lf 1026919682631073957) (lf 114359544709146) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1486246157188972610) (lf 2089087)) (node (node (lf 51129505521691) (lf 12616957960) (lf 51129505521691) (lf 51129505521691)) (node (lf 4094009357) (lf 103365904662576) (lf 4094009357) (lf 4094009357)) (lf 1794259) (lf 3260687))) (node (node (node (lf 4630618117) (lf 3195211) (lf 4630618117) (lf 4630618117)) (node (lf 103914386186381) (lf 11006148622) (lf 103914386186381) (lf 103914386186381)) (lf 12752191666) (lf 1786014)) (node (node (lf 14027202701) (lf 120958292295688) (lf 14027202701) (lf 14027202701)) (node (lf 1318945) (lf 107762072190996) (lf 1318945) (lf 1318945)) (lf 12953526449) (lf 1974481)) (node (node (lf 10404368998033204142098) (lf 990899682174271556) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11879653541) (lf 96767761055776) (lf 11879653541) (lf 11879653541)) (lf 14832771277) (lf 3162371)) (node (node (lf 51131384569883) (lf 901128) (lf 51131384569883) (lf 51131384569883)) (node (lf 103915460010125) (lf 11812061232) (lf 103915460010125) (lf 103915460010125)) (lf 2007237) (lf 3195157))) (node (node (node (lf 145140366778372) (lf 3244369) (lf 145140366778372) (lf 145140366778372)) (node (lf 121506840682637) (lf 990899676335603726) (lf 121506840682637) (lf 121506840682637)) (lf 1126004373065261234) (lf 1876069)) (node (node (lf 13960085644) (lf 990890334245060628) (lf 13960085644) (lf 13960085644)) (node (lf 303139) (lf 7231844337501482516506) (lf 303139) (lf 303139)) (lf 1613893) (lf 16980549861)) (node (node (lf 119857371906203) (lf 1466478) (lf 119857371906203) (lf 119857371906203)) (node (lf 1342130966965370924) (lf 107762877497376) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 7449747535) (lf 3326217)) (node (node (lf 51129505521677) (lf 84671790792716) (lf 51129505521677) (lf 51129505521677)) (node (lf 61026184060943) (lf 120958896275516) (lf 61026184060943) (lf 61026184060943)) (lf 6241869851) (lf 3277083))) (node (node (node (lf 147337511018500) (lf 3277149) (lf 147337511018500) (lf 147337511018500)) (node (lf 121508719730829) (lf 901134) (lf 121508719730829) (lf 121508719730829)) (lf 9298023808194401632412) (lf 16107995304)) (node (node (lf 1243008891726479364) (lf 98416626352154) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 88255274378863047984037892) (lf 7231970438291049119770) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 15302492357) (lf 17114816747)) (node (node (lf 1286173) (lf 10334978056) (lf 1286173) (lf 1286173)) (node (lf 4094042157) (lf 103365099356196) (lf 4094042157) (lf 4094042157)) (lf 1513262256791076936) (lf 3326221)) (node (node (lf 51131384569877) (lf 107761535320076) (lf 51131384569877) (lf 51131384569877)) (node (lf 8855301943827497320616) (lf 13154238532) (lf 8855301943827497320616) (lf 8855301943827497320616)) (lf 2056411) (lf 3195179)))))
set_option maxRecDepth 524288 in
private def p9747 : Prog := (q (q (ReplayFast.packedGroup 6 0x40c0c2817500ba028405840ff8466026407f823c8133026412a819b047208c410c814102e209420cdc15902350266086810b02da026401f8230820f040c19140e78302041a00fc0f901ce007a09cc0e70389047608e8024825702840ba818e81ff024407f411d81420c8a08dc03b009d03fe0bd810681e3034c0cd40e5836204b2063c1b1039903060d8833c814b071c0c640998472043a031c07700c5024e12b810e81030904087407b80f601d404082da80f70b4c03b82f680af030409a8057023609741308071063d015e01883210182015c03d811b04ba0884136407b812604d418f811b04ce01ec12e4093826a0c7c04c80db0256047400780a504d60ac403482c701ca0b8c0498197018e04ea052c0a50132036c095811d001e056408d825d00d2039412f8263019e024c07f819701e204ec101830b0052028418b411b801e04e4063c1d70415029600780a504d60c0c0ad80f903c102960d5800f02360c9a02bc05701ce0a5202bc0c1051202940cb834300d2015c14540a584420a7409a80a5051601a418f40a5846a0e4c049c0c70126029408740c18642039c060406380c60b220c5c2db00da0ae2084c0af00690306060810901b6033c0078267031608140c3c13b032e030a084c0c101ca0b7a060c39501b6042406780c0823f061c08881c3023d0e560728394872f03c406480fe872b003c13181cb03150e4e072828e839304bc07f41c5801e0722096c12d0389024e0498316833f06c40cf43918302063a063c0e9018d0e0e053818e847f08fc087418b83a6062a08ec1010206047219cc1d5002d072e10281388393056c07c801f8672007a0b0c11b02c106de050818e8337066c0db819e8337066c0cf40898392072a02cc08900b10cf60cb819e81af044c06b420d834208320e2c1c503990236046805a864b05541c1405982f60162191c18100b90356007832502c1033605b80d4818f033406341078206016a063c107018d0c760308322809f019c02740f582aa03d201fc009007d088609a833c827b004c09e409d82aa027204fc155013d0466007831d0241021e08c835280af029c0c0808700ad077e11081df02410e3e0fd837a865b06540a0800b00e60cb40ebc1d7002d020e0c08082871b05641ac8352871706cc1994389836600ca1c3c15906a50e16034806b05090df60ac831b863608420d3c15b034d027e04f837c870702440104381816e0c3a068c10701a203021bfc04505ad0d261a4802482c706540b1437d81de00821bdc0730161035e0d080d6834f069c0134337866e005a0d3c1e9043e069a1bcc1e303b604821bbc15702c10dd60a781bc86e705e40c64371836605920afc14102bd0dbe0d9819e86db055c0d68160809b028c026436b82aa027c010436982b2009a0f0c1e1004d0d0e0078342869b0564014432782b20582190c00f064204e208cc215040a0d3a029c0610699010601d817700a6010408c8188841304e410481848317001c00b4121801a01f400e411b864e04e208bc00f003900fe030803b007e07b418581f3064503d60bd809100b60c5c010818b0242046c08b40d781ea035a1b3c0eb00410d9601582d286a30d4402b409d813a00821b1c009002d0d860c0808b00ad0d7e003835d80ee00721adc049021d0cde19b81d084330654051815906b2057a0f5c1eb04310d6619b821286a706540af40bf816e02fa192c325003d051e0bb8146844f056c1a9420d844e08321abc17f02950d56050832e86a7028401243518242016a1a7c013027106960d2821f03d10d36004801703a607440fa830b06450d2e051802481ab068406a404f82ee028c098804e808f011c087434983f6079a191c0a3064600921a3c03b007d0d16012830d00390d0e1a1801c863b0c7409e4005800a01021a1c31d027508ae0d080b704550d060d08146867f038400f4083814e020a19ec07d063d0cee07281f7036b076418580ba82cf059c0bf81b48673076418580268177056c05d431182b60c420b4c16902de06d205ec0bd02750cde1858024826304c40f38024845b078c01340838106015a115c0f901a901460bb8050844f087c0d2405382ee014a108c007003902ee07c8026800b02ec002420f81e6035a100c30b01e6009a09cc135027104f609a813c827704d409d41178206045a0f5c20103d5051e116814683fb08b40fe41cf8456073a002c22b0009051e1078146841b08440a341cf841a051a002c1cf00090896050822382f2063a10fc223044d075e10081d683eb08b40fa41db845a076a104c21f044a08220f7c22d03dd0cd60d78229829a05920f8c22903e1014e01d8052837b06bc0b24117837a045a191c14306450cce0a7816483bf08040ef41fb844a07ea10ec22d04390cc60a98199027d0cbe0c0805683ef001c00f4131844a07da094c1290262043a196c2190442057c0a18184863f003c18f432b801a01c400e432982a600820f0c01703c208ac0e84327840a0852192c1df040208620eac22903a90c8e01d804e86430c7400f4205845a081218fc01d02720c760ef820104150c6e18680248633048c056431782f6015a18ac12f024e043a103c229040d0c4e0be81b483ff08b40ff431181ee009a183c30703fd0c3e0d080f501a90c360ec830b845607820f9c22b03e50c260fa8307845a078a069c0d3021d) (ReplayFast.packedGroup 6 0xe5c1b4401f807e007c174403f82d60144176801f807e007c134403f803e01440b5826c803f007c028803f00eb00ac043403f807e0bf202ec0ef015900fe0b5829d02d60c14198802b007e02440b580c705c900fe0b5805d00ea00fc164407582d605c4159405d82d60b6a00fc01f00a2020402e82ff00ea01dc072829680ef01d417e8077035604b203bc1a101f2069c0e3837280eb09fc14c8077001e0b5c03a822506f901de16a82f100ea022c1be405d8102014400f80b505f9007e028801f02d60a7200fc05102d601740ac8079003d0176182805d00ed0166053805880ef05ac142405d86760b9200fc00f060a0a1414e8007003d0146028826500a20ba4028805d00fe019403b827b0522001c07f81d906160b3c1a582bc80ef01fc13d8291059e01dc085837c80cb0564083405180a2024c02ec08102a6017403281688127057401a807f8102015203cc199019e03a406140678102017a032c1bf0125016e07c81a103020cbc02d80a1022201fc03c4051821200ac028405f83620432028c2d70102042417f805f00a2060c032819502ae0a6416280a3069202c2028c05f032a055c07680b901360a64162810302ee028c03381e3069202cc028821d024a047a05cc05f05320abc0ab811b0589022e050811680bf02e416b8127035604bc045829900be079c0fd819503060abc1bd80a101b104be09381ab05c203ac1b38149019e0d4407dc0fb0392043a05cc0b9030603c2093c15702c6084c185805f053103c60d880d9062a02ac07881cc823b0c2c02f411783620366077818f021e05f409781cd008e0362086c0ef06b5042e05083908213042c0ae810906fd042e13f82ff055e04840ec830b01760a62083c1570525000600081e3062104061028100820b078c014410382b60d2a080c197027903fe00e835d057103d615a80a106c20b2a073c0a101cd03be0938088818f031c00740e785520d8415d40d581aa078a060c0c1023100060ed81ff0001038e071822a80a304c402840df81da0daa063c0e301f2031c11540dd8672085a06bc177057101ce06f80d6802701cc00940d9837205ca065c30d03ed01e607c834c80d3077c0c44057862203dc0ad81a4806f01a412f803700d20b1c02b807100d20ae40a78165019602d202bc07d00ad01be070806e806f01f401b8057803601e201bc16b00ae057400d803680af01a406c8057058903660a082c48123023c0768328810f03d4048404b81f20da40258141010e07941b440d583fe014a000c0e100020cfa049c17f031902060088249006208c412480cb06660434085823501020954017823306be07640b2830b01260524113818e819b03240cf40cb835e0042063c30706d102360c0808c817f0704189406380c6062a03cc385059101be0a080d480cb01e403782d500ca0b0a03cc2f1057e019c168406f80f201bc15b40b582f202d205ec151037902d60c780a906b502460bc818f06320dca03dc181070501761ab816880a703741c040118012094a002c0110009003e14a80bd00a60bd403d809102a209f40a682f3001e053c17b8149052a063c05080a7004a0b0402e81e280f7014c17a8091029e054413e814d05e6052414a807b022e076418580b5017b056c17c40b5836e0092048c053037a0bd2029c267052a014c179816b00a60bcc04882f7016a05240a9827d00f606dc1be40b580a60bcc04882d3032a0be4126817102d20ab40bf814b037e03e40c9836901420e3c0f3409180a60bcc126805582de0152029c15d04ce050405a805300ae09f202fc0f906d1014e0ae8267016a0d94133805f0582014c14a80a3017d014e02f82c104ce05040ca82f702da0ab4029829480bf099c0a0800b018e0b4c02f819505ee05b405e82ac80bf017c065829480bf099c06382d30282017c048808b05ee004c15640cb84ce0d5405f40c784ce057401580b4817f05641ac815e817b099c19682f702f60a540ac81b7066d02d617382f5052a050405a836d05f102d60ac82010425025609980c6810f002c0ea8207017a0062042c1b506bd01fe18380d880db0c2c109816280bb076c00ec06d003901561ad80a902ce063a025c30701990006000830e808705041b681eb0621010607081c4801308c4021823300120944020814100ad01061248041046a07640ac82008087010c025802b0491012e004825100160504080823502b203cc01381e303ca08140ea813b0032065c06480cb018a091a004c00902e208e2020c249046602fc0fb4009846205ac12a82350096092407981590012009c0f181db043a07bc0fa81fd024208cc0a9813f032e010402f807f0042093406d80ef010e091a020c043020601041a38055047901060428095047a0104126404b809608f411a8043005608cc0b5825500da08c410881d9061602ec12b404b8086040c0258055816a0152025c231009608d40ac804300be0214119805d042102fe0708232810f032c05f4013832a004c04381430411010e12080430469017602e81d88087010c00d809982ba00d202ec30b004a0284083823c8087010c0ac805d0616040c08e405d8132010c1858159021a042c01380f9047d010e07f8233013207440f681f90436010c073823c8087017c02e823b045e022c047823704960d8c0048141049e0cc412281050085017611e819500be)) (q (ReplayFast.packedGroup 6 0x1c000837103660524011818f031a0044091811901a60cf2002c00901fa00140194009817a001a002c00d0026001c002802d00150016003800900020012006c031000d00260018375000d001607e801b002a01ec02a8011001a012400b807d0242046401d810f026a07640ee8197015207c40078005001100060008234802f000414c401380020a42008c00105110036000828a80170004138400980020a3a003c0010025000e14e8001800e000c004800105da0034182400186ea0002004c001005e002c000c0010012016a006c0d5062100260038003003e002402081e303fe014c071803d01be019a003c007001a0044021800100b6000c00f809f00ce00240ad80f900320274192803f002e044c05180290099006600680070022000402d80eb0071004600680070002016c001801f013e019c0048155012e00ac010803d0622036c0f181a103fe083c039811100b2005a006c0bd0017000c00083750509001e00082790096000c172802d010d000e00380bd0005001e000800b04fe00340038032801b0004143815b0466000c0d9816500460524139818f031a0284091802501a6078c080836e8017000c003806c8007001c021800902b603e401381e9043e06840d481c700be00240ad8017009e000c05181470209001e000800b001a001c03d8056800f002c0068007000201940ad813501f206840a3822c801b0034015800b007900360058009000e04d40ad80f70622078c0f4821f068205140ba80a50351002e0168001001a00c4008827b000e002c000831103c607bc03d8277008a00d4139401180020a1a007c18f0322052405f8165033a06ec062400d80020962003c007066a001c0088054800f000413f802d00310006003800d000205b401f4001800e0034000800f003601d2007c16d008e0aaa000c0fd000205b4003c007001e000600e800d00020aaa00ac0450065003e022806b000f0034003800f0566095401b400f803e001e003800d04ba01441188036800f0074038800f000e02140214007800e00740418015002d003e0188071003a056c030800f00c60c6c050806e801f03f4040801d02720174007406180e205c400e81b500c101c600e800d008e02141524047806200fa00ec047001203f40408037003901b61c48228808f011c057806a808f011c00680450569011e004800d00360a9c0198243006f06cc011c1650292063c0c68123008d007600682b4802b06d400e400d80da0cac0ec81f306160054038800d063a09bc0ad834501420e4412f4015804601b4006832b03ba075400a80c9006e01c40d9838b02ca08a40a4818f01420c6c0ad830501820bfa037c18f02920dc2011c02300d501b601182dd02b600dc011801b00de01b403ac38b006501be011801b006601f401b800d036605940a481b7068901b601182da80d7006c0194069829a0dc2020c0bb001100de0118009008606d4195402380d6008c01b8041003e04840ec830b062200f2020c03700d6056c0118041012a007c0e1807d063604ac034403780d6056c020807b044600dc036406b8012008e035803105de01ac1ba8305035e05940a4812103b20c2c07981b7004501ae018837500d60bb402080e101960c42034c07d00d101060288041066a09a2020c04100620142020c265008209ba036c0a10635018616b826906be0bf2026c03b00c20132014c309005101ae1bc80ba80130024181406780120bd2032c0090505016e004828080af002413a4051801209aa025c00905c5010e00482d8807f0024158403d80120baa00fc0090601006600482fa802f0024163401385360026009801f002e002407e815d00aa00e200bc01305fe004c14c801f035a068402b4013802e09bc00c8043010e0064009823101690066009826d0026006412d81ad02ae00f403d826100da0c4201ec0130032096c07b81ad02ae04d412f81770419006600c803d00850066009825b00a2010c00c80ed010200fc04783910156043c02d80d1016e098a009c0130282002c0ab81ad02c1010e02182590096010c020825a8087004c02181ad02ae01bc138405d811a0454023405180a2017401ec03d010d0146040801f0032014402e8137036203c407780eb019e03ea02fc181031901760078013003e09bc12c813904b5014600f803f807a0064040803e809700f404c403f826e06c402e8116807b019c00c403580d60d1a00cc2650027004c0ae80390026007c032808100a206ac094808906b5004e00980750069005e00581410032074c00b4019801605040e5401380ee007c0408013053e017c005815702820a341a98215042e08140ea813b032e033400c4013803e00d403b802b007a050416e8013043203d41c6403d8102007c01a8077005600f4075804b028200fc009821900fe0e3201fc00b02820a941a78205062a06c401f404b819e03ac0058141026a01e40c3403d803e00d403b802b028200f4025808b040e085c1c382cc8117002c0a0834f01160a8a03fc10b054100f600f803500ee00ac0a0803d009601fa045c0dd070d01fe166821901ce0e3203cc1590406081c1858217004a0da41c383770142068c1b080d7039d01de00f803500ee0a7406780eb0016050418280c3032e04ec08e820280ef0a74172804b060900d60ae806700690146005814102c100fe0e981e30032) (ReplayFast.packedGroup 0 0x700020dd40014001800a004c00380090016000403480168003)))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok9747 : (runProg 5 (evenMask 217) (s9747,get4 s9747 0) p9747).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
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
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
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
  intro h8 h21 h38 h47 h52 h54 h72 h85 h99 h108 h111 h116 h118 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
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
  have good : Claims4 f s9747 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z3613,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z691,(R (R Z7013 u54 54) u118 118),Z691,Z691⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z7805 u54 54) u118 118),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,(R u111 (R u101 Z2317 101) 111)⟩,⟨⟨(R (R Z298 u66 66) u69 69),Z3749,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,⟨Z724,(R (R Z7185 u54 54) u118 118),Z724,Z724⟩,(R u91 Z1591 91),(R u37 (R u21 Z2716 21) 37)⟩,⟨⟨(R Z484 u42 42),(R (R Z6338 u54 54) u118 118),(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R (R Z930 u66 66) u81 81),(R (R Z7350 u54 54) u118 118),(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,Z1831,(R u121 Z3143 121)⟩,⟨⟨Z672,(R (R (R Z6790 u54 54) u68 68) u118 118),Z672,Z672⟩,⟨(R u21 Z1098 21),(R (R Z7528 u54 54) u118 118),(R u21 Z1098 21),(R u21 Z1098 21)⟩,(R (R Z2034 u8 8) u38 38),Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3637,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z701,(R (R (R Z7050 u54 54) u71 71) u118 118),Z701,Z701⟩,Z1350,(R (R Z2354 u38 38) u42 42)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3854,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u111 Z760 111),(R (R Z7212 u54 54) u118 118),(R u111 Z760 111),(R u111 Z760 111)⟩,(R u128 Z1642 128),(R Z2832 u51 51)⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R (R Z6482 u54 54) u118 118),(R u108 (R u76 Z610 76) 108),(R u108 (R u76 Z610 76) 108)⟩,⟨Z989,(R (R Z7385 u54 54) u118 118),Z989,Z989⟩,(R u101 Z1891 101),(R u128 (R u111 Z3247 111) 128)⟩,⟨⟨Z676,(R (R (R Z6845 u54 54) u68 68) u118 118),Z676,Z676⟩,⟨Z1132,(R (R Z7649 u54 54) u118 118),Z1132,Z1132⟩,(R u108 (R u106 Z2145 106) 108),Z3388⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3668,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z706,(R (R (R Z7115 u54 54) u71 71) u118 118),Z706,Z706⟩,Z1447,(R (R u111 (R (R Z2433 u103 103) u107 107) 111) u112 112)⟩,⟨⟨(R u72 Z399 72),(R (R (R Z6018 u54 54) u68 68) u118 118),(R u72 Z399 72),(R u72 Z399 72)⟩,⟨(R (R Z799 u8 8) u12 12),(R (R Z7269 u54 54) u118 118),(R (R Z799 u8 8) u12 12),(R (R Z799 u8 8) u12 12)⟩,(R u128 Z1651 128),(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨(R Z642 u5 5),(R (R Z6558 u54 54) u118 118),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u116 Z1030 116),Z7434,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u101 Z1935 101),Z3351⟩,⟨⟨Z682,(R (R (R Z6898 u54 54) u71 71) u118 118),Z682,Z682⟩,⟨Z1148,Z7691,Z1148,Z1148⟩,(R u108 (R u106 Z2158 106) 108),Z3415⟩⟩,⟨⟨⟨(R (R Z164 u3 3) u8 8),Z3696,(R (R Z164 u3 3) u8 8),(R (R Z164 u3 3) u8 8)⟩,⟨Z713,(R (R (R Z7134 u54 54) u71 71) u118 118),Z713,Z713⟩,Z1507,(R u116 Z2583 116)⟩,⟨⟨(R u72 (R (R Z404 u68 68) u71 71) 72),(R (R Z6222 u54 54) u118 118),(R u72 (R (R Z404 u68 68) u71 71) 72),(R u72 (R (R Z404 u68 68) u71 71) 72)⟩,⟨Z883,(R (R Z7304 u54 54) u118 118),Z883,Z883⟩,(R (R Z1734 u38 38) u42 42),(R u121 (R u106 Z2978 106) 121)⟩,⟨⟨(R Z668 u69 69),(R (R (R Z6728 u54 54) u68 68) u118 118),(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z7465 u54 54) u118 118),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,(R u37 Z1962 37),Z3372⟩,⟨⟨Z687,(R (R Z6956 u54 54) u118 118),Z687,Z687⟩,⟨(R u21 Z1164 21),(R (R (R Z7730 u54 54) u118 118) u119 119),(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R u111 (R u101 Z2304 101) 111),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3632,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z698,(R Z7014 u119 119),Z698,Z698⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R (R Z7815 u54 54) u118 118) u119 119),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2329⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z3756,(R (R (R Z321 u3 3) u5 5) u8 8),(R (R (R Z321 u3 3) u5 5) u8 8)⟩,⟨Z726,Z7188,Z726,Z726⟩,(R u91 Z1598 91),Z2810⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R Z6342 u119 119),(R (R Z485 u12 12) u42 42),(R (R Z485 u12 12) u42 42)⟩,⟨(R (R Z932 u66 66) u81 81),Z7356,(R (R Z932 u66 66) u81 81),(R (R Z932 u66 66) u81 81)⟩,(R u37 Z1879 37),Z3158⟩,⟨⟨Z673,(R (R (R Z6803 u54 54) u68 68) u118 118),Z673,Z673⟩,⟨(R u21 Z1100 21),(R (R Z7543 u54 54) u118 118),(R u21 Z1100 21),(R u21 Z1100 21)⟩,(R (R Z2035 u8 8) u38 38),Z3384⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3641,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z702,(R (R (R Z7065 u54 54) u71 71) u118 118),Z702,Z702⟩,(R u91 Z1378 91),(R Z2379 u112 112)⟩,⟨⟨(R u72 Z393 72),Z3866,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨(R u111 Z766 111),(R (R Z7235 u54 54) u118 118),(R u111 Z766 111),(R u111 Z766 111)⟩,Z1646,Z2859⟩,⟨⟨Z618,Z6510,Z618,Z618⟩,⟨Z1001,(R (R (R Z7395 u54 54) u118 118) u119 119),Z1001,Z1001⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),(R u128 (R (R Z3315 u112 112) u124 124) 128)⟩,⟨⟨Z678,(R (R (R Z6860 u54 54) u68 68) u118 118),Z678,Z678⟩,⟨Z1133,(R (R Z7664 u54 54) u118 118),Z1133,Z1133⟩,(R u108 (R u106 Z2154 106) 108),Z3390⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3689,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z707,(R (R Z7116 u71 71) u119 119),Z707,Z707⟩,(R u21 Z1455 21),(R u111 (R (R Z2434 u103 103) u107 107) 111)⟩,⟨⟨(R u72 (R (R Z400 u68 68) u71 71) 72),(R (R Z6090 u54 54) u118 118),(R u72 (R (R Z400 u68 68) u71 71) 72),(R u72 (R (R Z400 u68 68) u71 71) 72)⟩,⟨(R Z801 u8 8),(R (R Z7280 u54 54) u118 118),(R Z801 u8 8),(R Z801 u8 8)⟩,(R u128 Z1652 128),(R u116 Z2904 116)⟩,⟨⟨(R Z643 u5 5),(R (R Z6618 u54 54) u118 118),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u116 Z1033 116),(R (R Z7441 u54 54) u118 118),(R u116 Z1033 116),(R u116 Z1033 116)⟩,(R u101 Z1938 101),Z3352⟩,⟨⟨Z684,(R (R Z6914 u54 54) u118 118),Z684,Z684⟩,⟨(R u21 Z1151 21),(R (R Z7694 u54 54) u118 118),(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u106 Z2168 106),Z3441⟩⟩,⟨⟨⟨Z247,Z3742,Z247,Z247⟩,⟨Z714,(R (R (R Z7149 u54 54) u71 71) u118 118),Z714,Z714⟩,Z1535,(R (R Z2592 u113 113) u118 118)⟩,⟨⟨(R u1 Z411 1),Z6270,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z892,(R (R Z7317 u54 54) u118 118),Z892,Z892⟩,(R Z1735 u38 38),(R u121 (R u106 Z2982 106) 121)⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R (R Z6745 u54 54) u68 68) u71 71) u118 118),(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨Z1095,(R (R Z7476 u54 54) u118 118),Z1095,Z1095⟩,(R u37 Z1974 37),Z3373⟩,⟨⟨Z688,(R (R Z6979 u54 54) u118 118),Z688,Z688⟩,⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R Z7745 u54 54) u118 118),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119)⟩,(R u101 Z2311 101),Z3472⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z3633,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,⟨Z699,(R (R Z7024 u54 54) u118 118),Z699,Z699⟩,⟨Z1324,(R (R (R Z7840 u54 54) u118 118) u119 119),Z1324,Z1324⟩,(R (R Z2351 u38 38) u42 42)⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),Z3823,(R (R (R Z322 u3 3) u5 5) u8 8),(R (R (R Z322 u3 3) u5 5) u8 8)⟩,⟨Z753,(R (R Z7199 u54 54) u118 118),Z753,Z753⟩,Z1606,(R Z2829 u51 51)⟩,⟨⟨(R u108 (R u76 Z604 76) 108),Z6378,(R u108 (R u76 Z604 76) 108),(R u108 (R u76 Z604 76) 108)⟩,⟨(R (R Z933 u66 66) u81 81),(R (R Z7359 u54 54) u118 118),(R (R Z933 u66 66) u81 81),(R (R Z933 u66 66) u81 81)⟩,(R u37 Z1885 37),(R u128 Z3200 128)⟩,⟨⟨Z674,(R (R (R Z6826 u54 54) u68 68) u118 118),Z674,Z674⟩,⟨(R u21 Z1101 21),(R (R Z7554 u54 54) u118 118),(R u21 Z1101 21),(R u21 Z1101 21)⟩,(R (R (R Z2058 u100 100) u103 103) u112 112),Z3385⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3661,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z703,(R (R (R Z7079 u54 54) u71 71) u118 118),Z703,Z703⟩,(R u91 Z1383 91),(R (R u111 (R (R Z2429 u103 103) u107 107) 111) u112 112)⟩,⟨⟨(R u72 Z394 72),Z3868,(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R (R Z771 u71 71) u75 75),(R (R Z7245 u54 54) u118 118),(R (R Z771 u71 71) u75 75),(R (R Z771 u71 71) u75 75)⟩,(R u128 Z1647 128),Z2869⟩,⟨⟨(R Z639 u5 5),(R (R Z6522 u54 54) u118 118),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1026,(R (R Z7408 u54 54) u118 118),Z1026,Z1026⟩,(R u101 Z1932 101),(R u128 (R (R Z3316 u112 112) u124 124) 128)⟩,⟨⟨Z680,(R (R (R Z6871 u54 54) u68 68) u118 118),Z680,Z680⟩,⟨Z1135,(R (R Z7675 u54 54) u118 118),Z1135,Z1135⟩,(R u108 (R u106 Z2156 106) 108),Z3412⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),Z3690,(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,⟨Z711,(R (R (R Z7125 u54 54) u71 71) u118 118),Z711,Z711⟩,Z1476,Z2450⟩,⟨⟨(R u72 (R (R Z401 u68 68) u71 71) 72),(R (R (R Z6158 u54 54) u71 71) u118 118),(R u72 (R (R Z401 u68 68) u71 71) 72),(R u72 (R (R Z401 u68 68) u71 71) 72)⟩,⟨(R u76 (R u72 Z808 72) 76),(R (R (R Z7290 u54 54) u118 118) u119 119),(R u76 (R u72 Z808 72) 76),(R u76 (R u72 Z808 72) 76)⟩,(R u37 (R u1 Z1666 1) 37),(R (R u121 (R Z2945 u113 113) 121) u123 123)⟩,⟨⟨(R (R Z665 u69 69) u73 73),(R (R Z6662 u54 54) u118 118),(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u21 (R Z1065 u5 5) 21),Z7447,(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z1940 101),Z3353⟩,⟨⟨Z685,Z6924,Z685,Z685⟩,⟨(R u21 Z1152 21),(R (R Z7709 u54 54) u118 118),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2276,Z3443⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3743,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z715,(R (R (R Z7160 u54 54) u71 71) u118 118),Z715,Z715⟩,Z1547,(R u116 (R u115 Z2680 115) 116)⟩,⟨⟨Z459,(R (R Z6282 u54 54) u118 118),Z459,Z459⟩,⟨Z896,(R (R Z7340 u54 54) u118 118),Z896,Z896⟩,(R (R Z1737 u38 38) u42 42),(R u121 Z3138 121)⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z6761 u54 54) u68 68) u118 118),(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u21 Z1096 21),(R (R (R Z7486 u54 54) u118 118) u119 119),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2011,Z3375⟩,⟨⟨Z689,(R (R Z6989 u54 54) u118 118),Z689,Z689⟩,⟨Z1201,(R (R Z7756 u54 54) u118 118),Z1201,Z1201⟩,(R u111 (R u101 Z2313 101) 111),Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3635,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z700,(R (R (R Z7034 u54 54) u118 118) u119 119),Z700,Z700⟩,Z1344,(R Z2353 u38 38)⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),Z3824,(R (R (R Z323 u3 3) u5 5) u8 8),(R (R (R Z323 u3 3) u5 5) u8 8)⟩,⟨(R u111 Z754 111),(R Z7200 u119 119),(R u111 Z754 111),(R u111 Z754 111)⟩,(R u128 Z1641 128),Z2830⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R (R Z6390 u54 54) u118 118),(R u108 (R u76 Z607 76) 108),(R u108 (R u76 Z607 76) 108)⟩,⟨(R Z935 u66 66),(R (R Z7374 u54 54) u118 118),(R Z935 u66 66),(R Z935 u66 66)⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3211⟩,⟨⟨Z675,(R (R (R Z6836 u54 54) u68 68) u118 118),Z675,Z675⟩,⟨(R u21 Z1103 21),(R (R Z7640 u54 54) u118 118),(R u21 Z1103 21),(R u21 Z1103 21)⟩,(R u121 (R u106 Z2096 106) 121),Z3386⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3663,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z705,(R (R (R Z7092 u54 54) u71 71) u118 118),Z705,Z705⟩,(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),(R (R u111 (R (R Z2430 u103 103) u107 107) 111) u112 112)⟩,⟨⟨(R u72 Z395 72),(R Z6006 u68 68),(R u72 Z395 72),(R u72 Z395 72)⟩,⟨Z777,(R (R Z7254 u54 54) u118 118),Z777,Z777⟩,(R u128 Z1650 128),(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R Z640 u5 5),Z6546,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u116 Z1028 116),(R (R Z7431 u54 54) u118 118),(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R u101 Z1933 101),Z3317⟩,⟨⟨Z681,(R (R (R (R Z6881 u54 54) u68 68) u118 118) u119 119),Z681,Z681⟩,⟨Z1138,(R (R (R Z7685 u54 54) u118 118) u119 119),Z1138,Z1138⟩,(R u108 (R u106 Z2157 106) 108),Z3413⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z3691,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,⟨Z712,(R Z7131 u71 71),Z712,Z712⟩,(R Z1495 u85 85),Z2541⟩,⟨⟨(R u72 (R (R Z402 u68 68) u71 71) 72),Z6210,(R u72 (R (R Z402 u68 68) u71 71) 72),(R u72 (R (R Z402 u68 68) u71 71) 72)⟩,⟨(R u21 (R u1 Z836 1) 21),Z7297,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,Z1712,(R u121 Z2977 121)⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R (R (R Z6702 u54 54) u118 118) u119 119),(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z7450 u54 54) u118 118),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u37 Z1961 37),Z3359⟩,⟨⟨Z686,(R (R Z6929 u54 54) u118 118),Z686,Z686⟩,⟨Z1158,(R (R Z7720 u54 54) u118 118),Z1158,Z1158⟩,(R u37 Z2285 37),Z3446⟩⟩,⟨⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3746,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z717,(R (R (R (R Z7170 u54 54) u71 71) u118 118) u119 119),Z717,Z717⟩,Z1550,(R (R u116 (R Z2699 u100 100) 116) u124 124)⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R Z6286 u119 119),(R (R Z481 u12 12) u42 42),(R (R Z481 u12 12) u42 42)⟩,⟨Z906,Z7343,Z906,Z906⟩,(R (R (R Z1761 u66 66) u97 97) u100 100),(R u121 Z3142 121)⟩,⟨⟨Z671,(R (R (R Z6776 u54 54) u68 68) u118 118),Z671,Z671⟩,⟨(R u21 Z1097 21),(R (R Z7519 u54 54) u118 118),(R u21 Z1097 21),(R u21 Z1097 21)⟩,(R (R Z2033 u8 8) u38 38),Z3380⟩,⟨⟨Z690,(R (R Z6998 u54 54) u118 118),Z690,Z690⟩,⟨Z1249,(R (R (R Z7766 u54 54) u118 118) u119 119),Z1249,Z1249⟩,(R u111 (R u101 Z2316 101) 111),Z3519⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p9747 ok9747)
