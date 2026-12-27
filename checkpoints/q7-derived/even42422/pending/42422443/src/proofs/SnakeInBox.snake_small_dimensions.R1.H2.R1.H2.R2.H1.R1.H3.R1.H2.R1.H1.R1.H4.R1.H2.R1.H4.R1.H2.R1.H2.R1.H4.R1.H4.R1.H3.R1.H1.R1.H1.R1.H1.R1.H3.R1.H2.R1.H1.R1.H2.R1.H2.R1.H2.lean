import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1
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
private def s28846 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 139648446742556) (lf 90119) (lf 90119)) (node (lf 8412526040113757855876) (lf 1117018065336205412) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 15906611405) (lf 6936696424625011425292) (lf 15906611405) (lf 15906611405)) (node (lf 1728691) (lf 120958896275516) (lf 1728691) (lf 1728691))) (node (node (lf 1155211) (lf 17047388286) (lf 1155211) (lf 1155211)) (node (lf 97318524477583) (lf 1112518859728715788) (lf 97318524477583) (lf 97318524477583)) (node (lf 68725718605853) (lf 8117261024846317568014) (lf 68725718605853) (lf 68725718605853)) (node (lf 9445872513899808129212) (lf 8707863122861712195676) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 102814874558611) (lf 954858788983521308) (lf 102814874558611) (lf 102814874558611)) (node (lf 4362543129) (lf 1153057307581481030) (lf 4362543129) (lf 4362543129)) (node (lf 141302345490593) (lf 8560027925209495666714) (lf 141302345490593) (lf 141302345490593)) (lf 3482023)) (node (node (lf 122606218043535) (lf 1135023665873649708) (lf 122606218043535) (lf 122606218043535)) (node (lf 8523341855) (lf 8707601867903835865096) (lf 8523341855) (lf 8523341855)) (node (lf 16040960235) (lf 8781442900588476366880) (lf 16040960235) (lf 16040960235)) (lf 1008913530592428078))) (node (node (node (lf 1335443) (lf 136350717116456) (lf 1335443) (lf 1335443)) (node (lf 57727112224777) (lf 9150593984532266614870) (lf 57727112224777) (lf 57727112224777)) (node (lf 14698586323) (lf 9445471633052583362572) (lf 14698586323) (lf 14698586323)) (node (lf 991351) (lf 140752253354076) (lf 991351) (lf 991351))) (node (node (lf 351306060709052422) (lf 139654889193596) (lf 351306060709052422) (lf 351306060709052422)) (node (lf 26941122248744) (lf 1112518860668239898) (lf 26941122248744) (lf 26941122248744)) (node (lf 139103322218653) (lf 6493992582353198022670) (lf 139103322218653) (lf 139103322218653)) (lf 9408965512754617893054)) (node (node (lf 51129237069837) (lf 6641611585233067819048) (lf 51129237069837) (lf 51129237069837)) (node (lf 105016045559963) (lf 76974940848136) (lf 105016045559963) (lf 105016045559963)) (node (lf 7047258149) (lf 8191147086930162090010) (lf 7047258149) (lf 7047258149)) (lf 10604339230)) (node (node (lf 53328528777241) (lf 116561655742510) (lf 53328528777241) (lf 53328528777241)) (node (lf 70922862469153) (lf 8707655911099364409352) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906676909) (lf 8707863089876363362336) (lf 15906676909) (lf 15906676909)) (lf 117661972848726))) (node (node (node (lf 9597689991) (lf 123156980039726) (lf 9597689991) (lf 9597689991)) (node (lf 8560118009301034123428) (lf 9298276032309361573990) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1108007568553951430) (lf 9445525676248111906828) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1153058410315186360) (lf 8781541988576371720240) (lf 1153058410315186360) (lf 1153058410315186360))) (node (node (lf 1879244818) (lf 900815593186639896) (lf 1879244818) (lf 1879244818)) (node (lf 1532083) (lf 792723702357032996) (lf 1532083) (lf 1532083)) (node (lf 3542202753600629358622) (lf 7305703364793423233038) (lf 3542202753600629358622) (lf 3542202753600629358622)) (lf 17249067233)) (node (node (lf 121506572230797) (lf 963886879764824104) (lf 121506572230797) (lf 121506572230797)) (node (lf 68723839311925) (lf 8190993954647226564616) (lf 68723839311925) (lf 68723839311925)) (node (lf 131407143297191) (lf 8560289133987883630618) (lf 131407143297191) (lf 131407143297191)) (lf 15301959780)) (node (node (lf 1008894837821505688) (lf 1026930678283665460) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1728707) (lf 8781650052977196253192) (lf 1728707) (lf 1728707)) (node (lf 16040911023) (lf 6936768495413189017636) (lf 16040911023) (lf 16040911023)) (lf 1144037459983581280))) (node (node (node (lf 92919001325703) (lf 126456722931776) (lf 92919001325703) (lf 92919001325703)) (node (lf 103915728511141) (lf 1071955126732570632) (lf 103915728511141) (lf 103915728511141)) (node (lf 8255152219) (lf 9445723834631716569100) (lf 8255152219) (lf 8255152219)) (node (lf 68726792364093) (lf 8781641074365243818044) (lf 68726792364093) (lf 68726792364093))) (node (node (lf 270361) (lf 1117009266021957656) (lf 270361) (lf 270361)) (node (lf 1515687) (lf 16577822828) (lf 1515687) (lf 1515687)) (node (lf 1843297) (lf 8560280120191559106574) (lf 1843297) (lf 1843297)) (lf 3457321)) (node (node (lf 52229017165839) (lf 900815594528817196) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557073053) (lf 87970057289736) (lf 106115557073053) (lf 106115557073053)) (node (lf 15638257833) (lf 8707601881097975398432) (lf 15638257833) (lf 15638257833)) (lf 774704907143184412)) (node (node (lf 450388552992489509) (lf 9150593972437638709312) (lf 450388552992489509) (lf 450388552992489509)) (node (lf 745551) (lf 8707502790911056789516) (lf 745551) (lf 745551)) (node (lf 1153052362330144944) (lf 9445723847825856102436) (lf 1153052362330144944) (lf 1153052362330144944)) (lf 13423018008)))) (node (node (node (node (lf 1106053) (lf 14228373534) (lf 1106053) (lf 1106053)) (node (lf 11745435815) (lf 1008923978503028822) (lf 11745435815) (lf 11745435815)) (node (lf 7449731143) (lf 8560009903114404757516) (lf 7449731143) (lf 7449731143)) (node (lf 8121131061) (lf 130854501072956) (lf 8121131061) (lf 8121131061))) (node (node (lf 1879154698) (lf 125359358771296) (lf 1879154698) (lf 1879154698)) (node (lf 131404458745999) (lf 806234502782550030) (lf 131404458745999) (lf 131404458745999)) (node (lf 558499136593936412) (lf 8781343811501069385742) (lf 558499136593936412) (lf 558499136593936412)) (node (lf 70927023726687) (lf 8781695135152958406748) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 8043618172539944263818) (lf 1008922875233304604) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 1112518865231642718) (lf 12953526453) (lf 12953526453)) (node (lf 17248821409) (lf 96767358402586) (lf 17248821409) (lf 17248821409)) (lf 3375485)) (node (node (lf 8191210140627843104918) (lf 8412724198492798189612) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 17114341567) (lf 103363220307976) (lf 17114341567) (lf 17114341567)) (node (lf 1126030764565946594) (lf 8781496943784004911136) (lf 1126030764565946594) (lf 1126030764565946594)) (lf 1008913530995081268))) (node (node (node (lf 9463472261) (lf 105564659515436) (lf 9463472261) (lf 9463472261)) (node (lf 97318121824421) (lf 9371981935014948159574) (lf 97318121824421) (lf 97318121824421)) (node (lf 14698569875) (lf 120955675049996) (lf 14698569875) (lf 14698569875)) (node (lf 2040055) (lf 140752387571806) (lf 2040055) (lf 2040055))) (node (node (lf 86871016292486) (lf 954848893110288408) (lf 86871016292486) (lf 86871016292486)) (node (lf 11879702701) (lf 12013797408) (lf 11879702701) (lf 11879702701)) (node (lf 8265136760400524181660) (lf 8560027918612425900046) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 70927023841345)) (node (node (lf 6241394717) (lf 9371729708147047514152) (lf 6241394717) (lf 6241394717)) (node (lf 9224227824150620029082) (lf 8117197971152999383048) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 134706081079461) (lf 7305757414586021543962) (lf 134706081079461) (lf 134706081079461)) (lf 13087653934)) (node (node (lf 432363708182921240) (lf 1117002670428586030) (lf 432363708182921240) (lf 432363708182921240)) (node (lf 106115557171377) (lf 8560136001704948105224) (lf 106115557171377) (lf 106115557171377)) (node (lf 1957999) (lf 9445777888822361391136) (lf 1957999) (lf 1957999)) (lf 136353670520952))) (node (node (node (lf 10134610055) (lf 139649654702126) (lf 10134610055) (lf 10134610055)) (node (lf 8560118009301034107016) (lf 806229004821676040) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 9076798001593970114710) (lf 8707709956493916209164) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 16980599019) (lf 8781641067768174051376) (lf 16980599019) (lf 16980599019))) (node (node (lf 2080579607) (lf 900825488791437336) (lf 2080579607) (lf 2080579607)) (node (lf 4094074917) (lf 1062947929356861476) (lf 4094074917) (lf 4094074917)) (node (lf 123710025195679) (lf 8707655914397899292686) (lf 123710025195679) (lf 123710025195679)) (lf 141304224751809)) (node (node (lf 121508719763613) (lf 1135023665605214248) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723570810909) (lf 6051225685288554807304) (lf 68723570810909) (lf 68723570810909)) (node (lf 9076870068535266164902) (lf 8707908122574102265882) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 16644595832)) (node (node (lf 11208532131) (lf 9150611980239078457396) (lf 11208532131) (lf 11208532131)) (node (lf 47284235067398) (lf 8781713103371979554824) (lf 47284235067398) (lf 47284235067398)) (node (lf 140203773485231) (lf 8707655926492527198244) (lf 140203773485231) (lf 140203773485231)) (lf 1135043454868357240))) (node (node (node (lf 110511187370117) (lf 1736904) (lf 110511187370117) (lf 110511187370117)) (node (lf 103915460010125) (lf 806222408020246540) (lf 103915460010125) (lf 103915460010125)) (node (lf 14832853203) (lf 9445732841830971326476) (lf 14832853203) (lf 14832853203)) (node (lf 139105067180253) (lf 8707854103567829532742) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 101715631349897) (lf 8486511163792654336024) (lf 101715631349897) (lf 101715631349897)) (node (lf 1466535) (lf 846775148047990832) (lf 1466535) (lf 1466535)) (node (lf 8657838175) (lf 9445732842930482954254) (lf 8657838175) (lf 8657838175)) (lf 3522869)) (node (node (lf 88521357615255) (lf 9297969755648862617644) (lf 88521357615255) (lf 88521357615255)) (node (lf 139100905971885) (lf 8117288043145546956808) (lf 139100905971885) (lf 139100905971885)) (node (lf 15638241449) (lf 108862389141536) (lf 15638241449) (lf 15638241449)) (lf 864777999202385950)) (node (node (lf 99517413531813) (lf 123159531028576) (lf 99517413531813) (lf 99517413531813)) (node (lf 1679555) (lf 6493947545257412608012) (lf 1679555) (lf 1679555)) (node (lf 2007267) (lf 9445777891021384646692) (lf 2007267) (lf 2007267)) (lf 125354526933016)))) (node (node (node (node (lf 1597573) (lf 98967321215016) (lf 1597573) (lf 1597573)) (node (lf 15503515811) (lf 1144031967324389462) (lf 15503515811) (lf 15503515811)) (node (lf 7449731087) (lf 90169349013516) (lf 7449731087) (lf 7449731087)) (node (lf 16712114389) (lf 127556637229126) (lf 16712114389) (lf 16712114389))) (node (node (lf 774704907278172292) (lf 139653010145376) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 1071961176731410574) (lf 1062947927880466446) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 139103322218715) (lf 6493974567954688507918) (lf 139103322218715) (lf 139103322218715)) (node (lf 141304358985951) (lf 8707908159957497610334) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 2214830107) (lf 9150620974244193681436) (lf 2214830107) (lf 2214830107)) (node (lf 12953526441) (lf 1153049059969204328) (lf 12953526441) (lf 12953526441)) (node (lf 15772459235) (lf 122056126218266) (lf 15772459235) (lf 15772459235)) (lf 3359103)) (node (node (lf 1318945) (lf 9371954890327439704108) (lf 1318945) (lf 1318945)) (node (lf 12819226783) (lf 127552476479496) (lf 12819226783) (lf 12819226783)) (node (lf 59930498072620) (lf 8707755003485306273824) (lf 59930498072620) (lf 59930498072620)) (lf 1116998270033264704))) (node (node (node (lf 1105927) (lf 123156845821996) (lf 1105927) (lf 1105927)) (node (lf 101716705222821) (lf 9298194964217533874272) (lf 101716705222821) (lf 101716705222821)) (node (lf 134155184283858) (lf 130851279847436) (lf 134155184283858) (lf 134155184283858)) (node (lf 8121131113) (lf 130857722298476) (lf 8121131113) (lf 8121131113))) (node (node (lf 1204243) (lf 8412471985918548705304) (lf 1204243) (lf 1204243)) (node (lf 11879686313) (lf 1112497970349654048) (lf 11879686313) (lf 11879686313)) (node (lf 9298167940976408625308) (lf 103363622961166) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70926889590881)) (node (node (lf 4093878285) (lf 8265006128515753967656) (lf 4093878285) (lf 4093878285)) (node (lf 35738222026805) (lf 8781280757807751200776) (lf 35738222026805) (lf 35738222026805)) (node (lf 1099005867797004452) (lf 8560181047596826542106) (lf 1099005867797004452) (lf 1099005867797004452)) (lf 1638539)) (node (node (lf 106113677910173) (lf 1144030865262624814) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115288670369) (lf 8707754990291166740488) (lf 106115288670369) (lf 106115288670369)) (node (lf 567514583058399310) (lf 96768029491236) (lf 567514583058399310) (lf 567514583058399310)) (lf 1035945575126450262))) (node (node (node (lf 13356032135) (lf 117659824472116) (lf 13356032135) (lf 13356032135)) (node (lf 59926672416805) (lf 738665113665699848) (lf 59926672416805) (lf 59926672416805)) (node (lf 8120967193) (lf 8560181039900245147660) (lf 8120967193) (lf 8120967193)) (node (lf 17114816731) (lf 8781650074967428808752) (lf 17114816731) (lf 17114816731))) (node (node (lf 14429659287) (lf 963880281621315608) (lf 14429659287) (lf 14429659287)) (node (lf 846777897163571364) (lf 16577331248) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 122610245099679) (lf 8560136005003482988558) (lf 122610245099679) (lf 122610245099679)) (lf 17249018081)) (node (node (lf 990895282853224602) (lf 9371954888128416448552) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 106115557187757) (lf 7305604282303086018568) (lf 106115557187757) (lf 106115557187757)) (node (lf 57731273498665) (lf 9445795899922336022554) (lf 57731273498665) (lf 57731273498665)) (lf 17047249022)) (node (node (lf 29140078370853) (lf 116561655889984) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 6051171644292049518604) (lf 963880284776317062) (lf 963880284776317062)) (node (lf 2105583) (lf 8560136017098110894116) (lf 2105583) (lf 2105583)) (lf 85772107743256))) (node (node (node (lf 900803497552822404) (lf 16913072252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 846773498580074636) (lf 9395658764) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 16846151899) (lf 8781713105571002810380) (lf 16846151899) (lf 16846151899)) (node (lf 141304224653533) (lf 8707863110767084290118) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 101165338640520) (lf 9372080980121890029592) (lf 101165338640520) (lf 101165338640520)) (node (lf 2023615) (lf 1062947930162167856) (lf 2023615) (lf 2023615)) (node (lf 6510321697) (lf 9445795893325266255886) (lf 6510321697) (lf 6510321697)) (lf 3359035)) (node (node (lf 88521357582479) (lf 8412580083304722071596) (lf 88521357582479) (lf 88521357582479)) (node (lf 9298023808194401697964) (lf 9445453616455050592264) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 16712016041) (lf 129753110380576) (lf 16712016041) (lf 16712016041)) (lf 1144001176099864606)) (node (node (lf 99517413499013) (lf 138552693817468) (lf 99517413499013) (lf 99517413499013)) (node (lf 1794243) (lf 8191048000041778364428) (lf 1794243) (lf 1794243)) (node (lf 2023651) (lf 108863462883376) (lf 2023651) (lf 2023651)) (lf 86871887822876)))) (node (node (node (node (lf 1597575) (lf 117659019165736) (lf 1597575) (lf 1597575)) (node (lf 8486285992611741450374) (lf 1135030265627770976) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1843401) (lf 8191093036038052151308) (lf 1843401) (lf 1843401)) (node (lf 16980549813) (lf 122060555403356) (lf 16980549813) (lf 16980549813))) (node (node (lf 7527046286980775231620) (lf 139653278580836) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 26941189365801) (lf 1153019920428040206) (lf 26941189365801) (lf 26941189365801)) (node (lf 139103322218709) (lf 8707583856803861233678) (lf 139103322218709) (lf 139103322218709)) (node (lf 9445881521099734106334) (lf 8781713156148537688168) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 1946378253) (lf 9371720695450234617886) (lf 1946378253) (lf 1946378253)) (node (lf 16711622825) (lf 1153052358504087662) (lf 16711622825) (lf 16711622825)) (node (lf 8634112179769926238370) (lf 140747824168986) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 10201686040)) (node (node (lf 35736342749209) (lf 900818893197967406) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356162593) (lf 7305703361494888349704) (lf 35738356162593) (lf 35738356162593)) (node (lf 15906726117) (lf 8707854082677108604960) (lf 15906726117) (lf 15906726117)) (lf 14228717763))) (node (node (node (lf 4764803079) (lf 139649520484396) (lf 4764803079) (lf 4764803079)) (node (lf 128104447385737) (lf 9372081019704308629600) (lf 128104447385737) (lf 128104447385737)) (node (lf 6376054855) (lf 8191147079233580695564) (lf 6376054855) (lf 6376054855)) (node (lf 1153058410315284712) (lf 8117459201921619902512) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 14161240211) (lf 9150359763266782461976) (lf 14161240211) (lf 14161240211)) (node (lf 434227) (lf 1153057305031344160) (lf 434227) (lf 434227)) (node (lf 69825498701855) (lf 127552879132686) (lf 69825498701855) (lf 69825498701855)) (lf 17249067261)) (node (node (lf 88521223397517) (lf 116561655693352) (lf 88521223397517) (lf 88521223397517)) (node (lf 68723570860085) (lf 78074452492296) (lf 68723570860085) (lf 68723570860085)) (node (lf 61029942616135) (lf 8560280126788628873242) (lf 61029942616135) (lf 61029942616135)) (lf 14362435670)) (node (node (lf 106113677893785) (lf 7084387492795500675124) (lf 106113677893785) (lf 106113677893785)) (node (lf 9445602264933595480224) (lf 8707854069482969071624) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 16040943847) (lf 122056797306916) (lf 16040943847) (lf 16040943847)) (lf 1117015862219309152))) (node (node (node (lf 1610686470) (lf 13423345728) (lf 1610686470) (lf 1610686470)) (node (lf 33538124849165) (lf 1044933528968298504) (lf 33538124849165) (lf 33538124849165)) (node (lf 8053850136) (lf 8191345237617185357836) (lf 8053850136) (lf 8053850136)) (node (lf 2072701) (lf 8707755018878469062716) (lf 2072701) (lf 2072701))) (node (node (lf 14429708439) (lf 1144024266716463128) (lf 14429708439) (lf 14429708439)) (node (lf 1098981675319574692) (lf 16577708126) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1008928926708973726) (lf 8560181040999756775438) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 9482770506747171569856)) (node (node (lf 1302559) (lf 9371981909726180720680) (lf 1302559) (lf 1302559)) (node (lf 103916399599773) (lf 8707556831907562078216) (lf 103916399599773) (lf 103916399599773)) (node (lf 57731206381608) (lf 7305649331493499338784) (lf 57731206381608) (lf 57731206381608)) (lf 1026927927625547800)) (node (node (lf 234211372563734562) (lf 1135017070146060352) (lf 234211372563734562) (lf 234211372563734562)) (node (lf 13490512009) (lf 7305550241306580729868) (lf 13490512009) (lf 13490512009)) (node (lf 1941681) (lf 9445624768634053771300) (lf 1941681) (lf 1941681)) (lf 95667712540696))) (node (node (node (lf 900812294652502148) (lf 15302557796) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1062952877763625100) (lf 1112497969007476748) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 9224371956933029675162) (lf 84671925010446) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 139104127525053) (lf 8781713137456840015942) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 3320675157441081655306) (lf 8412471988117571960860) (lf 3320675157441081655306) (lf 3320675157441081655306)) (node (lf 9076653869361316282518) (lf 1044943977214443590) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 141302345490653) (lf 90170288537626) (lf 141302345490653) (lf 141302345490653)) (lf 3408193)) (node (node (lf 122608365609119) (lf 1144024268058640428) (lf 122608365609119) (lf 122608365609119)) (node (lf 9298023808193998979228) (lf 7305649318299359805448) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 1925227) (lf 8117360113933724549152) (lf 1925227) (lf 1925227)) (lf 116559776407596)) (node (node (lf 8412526040113757855906) (lf 1117010368754810966) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1053962173263921290) (lf 9445426597056309575692) (lf 1053962173263921290) (lf 1053962173263921290)) (node (lf 2056403) (lf 129754184122416) (lf 2056403) (lf 2056403)) (lf 105563585773596))))) (node (node (node (node (node (lf 155655) (lf 95668115193886) (lf 155655) (lf 155655)) (node (lf 1368103) (lf 1144039663100477540) (lf 1368103) (lf 1368103)) (node (lf 14832738445) (lf 7305631306099873546252) (lf 14832738445) (lf 14832738445)) (node (lf 9224480056518695862450) (lf 122058407919676) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1171595) (lf 125358687682646) (lf 1171595) (lf 1171595)) (node (lf 105015240155279) (lf 1071955127001006092) (lf 105015240155279) (lf 105015240155279)) (node (lf 68725987057693) (lf 8191048001141289992206) (lf 68725987057693) (lf 68725987057693)) (node (lf 9335178535360133824700) (lf 8781650099156684619868) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 120409073885339) (lf 116561655595036) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120705081) (lf 1112511168515915868) (lf 8120705081) (lf 8120705081)) (node (lf 17248821469) (lf 8707601877799440515098) (lf 17248821469) (lf 17248821469)) (lf 3391859)) (node (node (lf 122608365592719) (lf 8265105209906579554348) (lf 122608365592719) (lf 122608365592719)) (node (lf 12953575611) (lf 8781388844198808289288) (lf 12953575611) (lf 12953575611)) (node (lf 15906726115) (lf 7305757417884556427296) (lf 15906726115) (lf 15906726115)) (lf 1035923581135798318))) (node (node (node (lf 1597587) (lf 138549740404776) (lf 1597587) (lf 1597587)) (node (lf 57727649128457) (lf 9371954913417183887446) (lf 57727649128457) (lf 57727649128457)) (node (lf 14295916691) (lf 96766418878476) (lf 14295916691) (lf 14295916691)) (node (lf 1040503) (lf 127558247841886) (lf 1040503) (lf 1040503))) (node (node (lf 351306061715726346) (lf 6420169582758764707864) (lf 351306061715726346) (lf 351306061715726346)) (node (lf 35187660800044) (lf 1071955127940530202) (lf 35187660800044) (lf 35187660800044)) (node (lf 139103053717661) (lf 7305649321597894688782) (lf 139103053717661) (lf 139103053717661)) (lf 2105473)) (node (node (lf 51131384569883) (lf 8264925063722461151272) (lf 51131384569883) (lf 51131384569883)) (node (lf 138001394393243) (lf 6493884492663606050824) (lf 138001394393243) (lf 138001394393243)) (node (lf 7315693605) (lf 8560081968405024210970) (lf 7315693605) (lf 7315693605)) (lf 13087522846)) (node (node (lf 53330676293661) (lf 1008916279371497518) (lf 53330676293661) (lf 53330676293661)) (node (lf 96718788228421268288241712) (lf 8781442887394336833544) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 16980484301) (lf 8781650066171335786528) (lf 16980484301) (lf 16980484301)) (lf 123159530528864))) (node (node (node (lf 10134560903) (lf 125356003328046) (lf 10134560903) (lf 10134560903)) (node (lf 8560081976655523119240) (lf 9372063008604333998182) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 1108007568553951382) (lf 7305757406889440149516) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 8523849851) (lf 8191345257408394657840) (lf 8523849851) (lf 8523849851))) (node (node (lf 3489857554) (lf 954858788715085848) (lf 3489857554) (lf 3489857554)) (node (lf 1466531) (lf 846775147242684452) (lf 1466531) (lf 1466531)) (node (lf 4649011904371877330974) (lf 8117360104038119899150) (lf 4649011904371877330974) (lf 4649011904371877330974)) (lf 17249067201)) (node (node (lf 121508719730843) (lf 1008922876038610984) (lf 121508719730843) (lf 121508719730843)) (node (lf 68723839311917) (lf 8559928836122088685576) (lf 68723839311917) (lf 68723839311917)) (node (lf 9076870068535266394310) (lf 8707863086577828479002) (lf 9076870068535266394310) (lf 9076870068535266394310)) (lf 15302418532)) (node (node (lf 1008911880453079196) (lf 963886880570130484) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1859779) (lf 8707908112678497615880) (lf 1859779) (lf 1859779)) (node (lf 17114718383) (lf 7305703376888051138596) (lf 17114718383) (lf 17114718383)) (lf 1144037463741677664))) (node (node (node (lf 110511187370119) (lf 136352327729216) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 1112519958971924488) (lf 97318390243469) (lf 97318390243469)) (node (lf 6241869851) (lf 8560289126291302236172) (lf 6241869851) (lf 6241869851)) (node (lf 114852675792889672658419772) (lf 8560289152679581302844) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 204809) (lf 1135023664531472408) (lf 204809) (lf 204809)) (node (lf 1515671) (lf 15973376110) (lf 1515671) (lf 1515671)) (node (lf 6510338141) (lf 8707854072781503954958) (lf 6510338141) (lf 6510338141)) (lf 3375413)) (node (node (lf 52228882915343) (lf 6862999537914772619308) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472877) (lf 6493974564656153624584) (lf 139101174472877) (lf 139101174472877)) (node (lf 136904835915977) (lf 9445471644047699640352) (lf 136904835915977) (lf 136904835915977)) (lf 864776899690758172)) (node (node (lf 95119098552483) (lf 9298167925027583557696) (lf 95119098552483) (lf 95119098552483)) (node (lf 876623) (lf 9445372553860781031436) (lf 876623) (lf 876623)) (node (lf 111830139851395718072385586) (lf 8560289139485441769508) (lf 111830139851395718072385586) (lf 111830139851395718072385586)) (lf 14228324376)))) (node (node (node (node (lf 1138821) (lf 123155906297886) (lf 1138821) (lf 1138821)) (node (lf 11342766215) (lf 1026938377012543574) (lf 11342766215) (lf 11342766215)) (node (lf 5302181903) (lf 8707583855704349605900) (lf 5302181903) (lf 5302181903)) (node (lf 8389566517) (lf 140750105870396) (lf 8389566517) (lf 8389566517))) (node (node (lf 2952896522) (lf 126458870415456) (lf 2952896522) (lf 2952896522)) (node (lf 855780697969049742) (lf 12013649934) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 68175962783772) (lf 9445426598155821203470) (lf 68175962783772) (lf 68175962783772)) (node (lf 69827243663455) (lf 9445777921807710224476) (lf 69827243663455) (lf 69827243663455))) (node (node (lf 8043618171440365453450) (lf 1026937273742819356) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 1062977067421630568) (lf 12416622761) (lf 12416622761)) (node (lf 1153045214564941984) (lf 103364428267546) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3391869)) (node (node (lf 8191210140627843104910) (lf 8486511174787770613804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12819325103) (lf 108860778528776) (lf 12819325103) (lf 12819325103)) (node (lf 1941613) (lf 8117459193125526880288) (lf 1941613) (lf 1941613)) (lf 1026927929504596020))) (node (node (node (lf 11074084997) (lf 13423181868) (lf 11074084997) (lf 11074084997)) (node (lf 92919941079177) (lf 9150612004428334268512) (lf 92919941079177) (lf 92919941079177)) (node (lf 134155184283858) (lf 122055186694156) (lf 134155184283858) (lf 134155184283858)) (node (lf 2089207) (lf 129757942218856) (lf 2089207) (lf 2089207))) (node (node (lf 95667109314694) (lf 6346391613663047041048) (lf 95667109314694) (lf 95667109314694)) (node (lf 11879702697) (lf 16577200160) (lf 11879702697) (lf 11879702697)) (node (lf 9298167940976811344028) (lf 8707601871202370748430) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 70927023808609)) (node (node (lf 33537319477261) (lf 8412526037910170271784) (lf 33537319477261) (lf 33537319477261)) (node (lf 1126003273486450842) (lf 8190984947447971807240) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 1099008067021611234) (lf 8560136011600552755226) (lf 1099008067021611234) (lf 1099008067021611234)) (lf 13087703092)) (node (node (lf 432380750814494744) (lf 1135017068938100782) (lf 432380750814494744) (lf 432380750814494744)) (node (lf 106115557171361) (lf 8707709954294892953608) (lf 106115557171361) (lf 106115557171361)) (node (lf 69826438324327) (lf 8781713116566119088160) (lf 69826438324327) (lf 69826438324327)) (lf 138552693776508))) (node (node (node (lf 11208351879) (lf 102266661453876) (lf 11208351879) (lf 11208351879)) (node (lf 1417261) (lf 1112473779482869768) (lf 1417261) (lf 1417261)) (node (lf 8120967255) (lf 8781496932788888633356) (lf 8120967255) (lf 8120967255)) (node (lf 16980599003) (lf 9445723854422925869104) (lf 16980599003) (lf 16980599003))) (node (node (lf 10268893331) (lf 954868684319883288) (lf 10268893331) (lf 10268893331)) (node (lf 93091568025198314593337380) (lf 1071955128611618852) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 140202833862871) (lf 8781442890692871716878) (lf 140202833862871) (lf 140202833862871)) (lf 17249050849)) (node (node (lf 121508719730829) (lf 8412724196293774934056) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570745373) (lf 84671522357256) (lf 68723570745373) (lf 68723570745373)) (node (lf 9076870067985174806694) (lf 8781695098869074690074) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 16912572540)) (node (node (lf 15235063971) (lf 9371972909123995729972) (lf 15235063971) (lf 15235063971)) (node (lf 56080328089606) (lf 9445795890026731372552) (lf 56080328089606) (lf 56080328089606)) (node (lf 1144045712696983726) (lf 8781442902787499622436) (lf 1144045712696983726) (lf 1144045712696983726)) (lf 1135043458626453624))) (node (node (node (lf 110512261111941) (lf 15302459492) (lf 110512261111941) (lf 110512261111941)) (node (lf 130304812884133) (lf 806229005090111500) (lf 130304812884133) (lf 130304812884133)) (node (lf 16846135515) (lf 8707908114877520871436) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180221) (lf 8781641079862801956934) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 828750302635278472) (lf 9150593950447406153752) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1466519) (lf 1112497971423395888) (lf 1466519) (lf 1466519)) (node (lf 6510338081) (lf 8707908115977032499214) (lf 6510338081) (lf 6510338081)) (lf 3359031)) (node (node (lf 88521357615247) (lf 7084387488397454164012) (lf 88521357615247) (lf 88521357615247)) (node (lf 139100905971869) (lf 8191075019440519381000) (lf 139100905971869) (lf 139100905971869)) (node (lf 136904835899593) (lf 120957017227296) (lf 136904835899593) (lf 136904835899593)) (lf 1008893187278503966)) (node (node (lf 95119098552453) (lf 125358554284132) (lf 95119098552453) (lf 95119098552453)) (node (lf 1794253) (lf 6936669403027247153164) (lf 1794253) (lf 1794253)) (node (lf 2007251) (lf 9445795905419894161444) (lf 2007251) (lf 2007251)) (lf 136349643374616)))) (node (node (node (node (lf 1138823) (lf 105564391079976) (lf 1138823) (lf 1138823)) (node (lf 11745419399) (lf 1026943874570682464) (lf 11745419399) (lf 11745419399)) (node (lf 15101173961) (lf 6493992581253686394892) (lf 15101173961) (lf 15101173961)) (node (lf 16712114357) (lf 129755660517446) (lf 16712114357) (lf 16712114357))) (node (node (lf 918820095354028164) (lf 126459138850916) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 8781505959783715618958) (lf 1112518859862933518) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 123709890977949) (lf 6936696425724523053070) (lf 123709890977949) (lf 123709890977949)) (node (lf 141304358887647) (lf 8781695136252470034526) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 18143888236557) (lf 9372062967922403770396) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 1071986465699643500) (lf 12953526425) (lf 12953526425)) (node (lf 15369789603) (lf 127553684439066) (lf 15369789603) (lf 15369789603)) (lf 3383707)) (node (node (lf 18144022470681) (lf 8486529189186280128556) (lf 18144022470681) (lf 18144022470681)) (node (lf 17114325167) (lf 129751499767816) (lf 17114325167) (lf 17114325167)) (node (lf 68177036656684) (lf 9445624766435030515744) (lf 68177036656684) (lf 68177036656684)) (lf 1135012668542779456))) (node (node (node (lf 1006706695) (lf 125355869110316) (lf 1006706695) (lf 1006706695)) (node (lf 97318121808009) (lf 9371981940512506298464) (lf 97318121808009) (lf 97318121808009)) (node (lf 16376365269) (lf 140746884644876) (lf 16376365269) (lf 16376365269)) (node (lf 8658034793) (lf 140753327095916) (lf 8658034793) (lf 8658034793))) (node (node (lf 188435) (lf 954857689203441688) (lf 188435) (lf 188435)) (node (lf 12953460909) (lf 990890335050367008) (lf 12953460909) (lf 12953460909)) (node (lf 1826911) (lf 108861181181966) (lf 1826911) (lf 1826911)) (lf 70926889590849)) (node (node (lf 6241361933) (lf 8412580081105698816040) (lf 6241361933) (lf 6241361933)) (node (lf 35738222026797) (lf 9445363544462503018504) (lf 35738222026797) (lf 35738222026797)) (node (lf 1099008066820260004) (lf 8707755000186771390490) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 1638595)) (node (node (lf 123705863954589) (lf 8486529190285791756334) (lf 123705863954589) (lf 123705863954589)) (node (lf 7121298999747529801888) (lf 9445624753240890982408) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 499957839600140334) (lf 103365099356196) (lf 499957839600140334) (lf 499957839600140334)) (lf 1117010368419266646))) (node (node (node (lf 7305658333200028598407) (lf 138550545711156) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 33538393350157) (lf 12013600776) (lf 33538393350157) (lf 33538393350157)) (node (lf 8053850198) (lf 8707754992490189996044) (lf 8053850198) (lf 8053850198)) (node (lf 17114816699) (lf 9445732861622180626480) (lf 17114816699) (lf 17114816699))) (node (node (lf 10671546515) (lf 1008916277895102488) (lf 10671546515) (lf 10671546515)) (node (lf 9002857885867424759972) (lf 12617932860) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 140202699612319) (lf 8707709957593427836942) (lf 140202699612319) (lf 140202699612319)) (lf 17249018049)) (node (node (lf 8117414157133615939724) (lf 8486529186987256873000) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 106115557187741) (lf 8117261021547782684680) (lf 106115557187741) (lf 106115557187741)) (node (lf 66527500754985) (lf 9445804907121590779930) (lf 66527500754985) (lf 66527500754985)) (lf 116561320017944)) (node (node (lf 55528357437477) (lf 963880284305670208) (lf 55528357437477) (lf 55528357437477)) (node (lf 1035937878814244998) (lf 78074720927756) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 1958065) (lf 8707709969688055742500) (lf 1958065) (lf 1958065)) (lf 86871619387416))) (node (node (node (lf 900812293645844612) (lf 17047289982) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1062952877965025444) (lf 12013633548) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 14967070875) (lf 9445795892225754628108) (lf 14967070875) (lf 14967070875)) (node (lf 141304224522429) (lf 9445732873716808532038) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 828750302635278472) (lf 6420223628153316507676) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 1368215) (lf 1071955129416925232) (lf 1368215) (lf 1368215)) (node (lf 70925010313249) (lf 87971265249306) (lf 70925010313249) (lf 70925010313249)) (lf 3391803)) (node (node (lf 122606352326807) (lf 9298023798844391161900) (lf 122606352326807) (lf 122606352326807)) (node (lf 9298023808194401697948) (lf 90169080578056) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 15638012073) (lf 130852622024736) (lf 15638012073) (lf 15638012073)) (lf 116559507161099)) (node (node (lf 125905692565637) (lf 139652205445246) (lf 125905692565637) (lf 125905692565637)) (node (lf 1925315) (lf 8559982881516640485388) (lf 1925315) (lf 1925315)) (node (lf 2023635) (lf 120958090969136) (lf 2023635) (lf 2023635)) (lf 92369446043676)))) (node (node (node (node (lf 1204363) (lf 123156577386536) (lf 1204363) (lf 1204363)) (node (lf 1384489) (lf 1117018066141511780) (lf 1384489) (lf 1384489)) (node (lf 15034056904) (lf 8560027917512914272268) (lf 15034056904) (lf 15034056904)) (node (lf 16443547861) (lf 127558113624156) (lf 16443547861) (lf 16443547861))) (node (node (lf 1171471) (lf 136354877866086) (lf 1171471) (lf 1171471)) (node (lf 35737416622125) (lf 1152999578523328526) (lf 35737416622125) (lf 35737416622125)) (node (lf 123709890928797) (lf 8781370833098833657870) (lf 123709890928797) (lf 123709890928797)) (node (lf 9445881521099734106302) (lf 9445795942803289505896) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 4093878299) (lf 116561655611422) (lf 4093878299) (lf 4093878299)) (node (lf 16711622809) (lf 5239505895649074839560) (lf 16711622809) (lf 16711622809)) (node (lf 1876069) (lf 6936768489915630878746) (lf 1876069) (lf 1876069)) (lf 13087473688)) (node (node (lf 53328528793625) (lf 900825490267832366) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221944865) (lf 8117360100739585015816) (lf 35738221944865) (lf 35738221944865)) (node (lf 16980484331) (lf 8781641058972081029152) (lf 16980484331) (lf 16980484331)) (lf 123158725681248))) (node (node (node (lf 4764852231) (lf 105564793733166) (lf 4764852231) (lf 4764852231)) (node (lf 128104984289417) (lf 9298276031209849946212) (lf 128104984289417) (lf 128104984289417)) (node (lf 103367511432038389123694614) (lf 8560081960708442816524) (lf 103367511432038389123694614) (lf 103367511432038389123694614)) (node (lf 9445854497302812360888) (lf 8191246178216592326704) (lf 9445854497302812360888) (lf 9445854497302812360888))) (node (node (lf 945853788618670227) (lf 9297933715856727310360) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 483379) (lf 12013830180) (lf 483379) (lf 483379)) (node (lf 69825364451359) (lf 129751902421006) (lf 69825364451359) (lf 69825364451359)) (lf 141304359002305)) (node (node (lf 103914654638235) (lf 1026930677478359080) (lf 103914654638235) (lf 103914654638235)) (node (lf 68723570860077) (lf 6493893499862860808200) (lf 68723570860077) (lf 68723570860077)) (node (lf 61029942616103) (lf 8707854079378573721626) (lf 61029942616103) (lf 61029942616103)) (lf 14362894422)) (node (node (lf 123705863938201) (lf 9297996781644673400884) (lf 123705863938201) (lf 123705863938201)) (node (lf 9445602264933327044768) (lf 8781641045777941495816) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 17114718443) (lf 127554355527716) (lf 17114718443) (lf 17114718443)) (lf 1117015865977405536))) (node (node (node (lf 2684428294) (lf 14228652096) (lf 2684428294) (lf 2684428294)) (node (lf 59927477723173) (lf 1112516660436992008) (lf 59927477723173) (lf 59927477723173)) (node (lf 1794139) (lf 8560280119092047478796) (lf 1794139) (lf 1794139)) (node (lf 70926889492573) (lf 8781541995173441486908) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 14429642887) (lf 963886878691082264) (lf 14429642887) (lf 14429642887)) (node (lf 93696104730989123072213014) (lf 15570722920) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 1144037465621479582) (lf 8707754993589701623822) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3547567)) (node (node (lf 18144022454287) (lf 9298275998224501112872) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021037) (lf 8781343808202534502408) (lf 139100906021037) (lf 139100906021037)) (node (lf 65977744916520) (lf 8117306070738196004896) (lf 65977744916520) (lf 65977744916520)) (lf 1035935126880305176)) (node (node (lf 450384154677518370) (lf 1008922877649223744) (lf 450384154677518370) (lf 450384154677518370)) (node (lf 128106595147913) (lf 8117206980551277395980) (lf 128106595147913) (lf 128106595147913)) (node (lf 2105577) (lf 8191345250811324891172) (lf 2105577) (lf 2105577)) (lf 98966247473176))) (node (node (node (lf 106507) (lf 15436775526) (lf 106507) (lf 106507)) (node (lf 8707709976289488437388) (lf 1112510063635562508) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1810525) (lf 6493947546356924235790) (lf 1810525) (lf 1810525)) (node (lf 9445872513900345131228) (lf 9445795924111591833670) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 87421711769747) (lf 8486258964412544385052) (lf 87421711769747) (lf 87421711769747)) (node (lf 4362543157) (lf 1062958375723958342) (lf 4362543157) (lf 4362543157)) (node (lf 123710025212065) (lf 6493992588950267789338) (lf 123710025212065) (lf 123710025212065)) (lf 3522881)) (node (node (lf 87421577519247) (lf 1008922876307046444) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523358271) (lf 8117306057544056471560) (lf 8523358271) (lf 8523358271)) (node (lf 7449976939) (lf 8191147090228696973344) (lf 7449976939) (lf 7449976939)) (lf 109962840858670)) (node (node (lf 8412490009117514285188) (lf 1144031966519083094) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1810637) (lf 6051252709085342334988) (lf 1810637) (lf 1810637)) (node (lf 2056371) (lf 130853695766576) (lf 2056371) (lf 2056371)) (lf 14228357148))))) (node (node (node (node (node (lf 286727) (lf 105563719991326) (lf 286727) (lf 286727)) (node (lf 3154452519) (lf 1117019164847833190) (lf 3154452519) (lf 3154452519)) (node (lf 15906480269) (lf 8117288045344570212364) (lf 15906480269) (lf 15906480269)) (node (lf 2007157) (lf 127555966140476) (lf 2007157) (lf 2007157))) (node (node (lf 1269899) (lf 136353804124246) (lf 1269899) (lf 1269899)) (node (lf 131403519221903) (lf 1153057303689166860) (lf 131403519221903) (lf 131403519221903)) (node (lf 68176164135002) (lf 8559982882616152113166) (lf 68176164135002) (lf 68176164135002)) (node (lf 9445872510601273245884) (lf 9445732885811436437596) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 6862900449933387776138) (lf 1035937875927810076) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3825541145) (lf 1112518865097424988) (lf 3825541145) (lf 3825541145)) (node (lf 15101304993) (lf 8781388854094412939290) (lf 15101304993) (lf 15101304993)) (lf 3539315)) (node (node (lf 7010483411371519295630) (lf 8412679162496524402732) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 12953575599) (lf 9445471630853560107016) (lf 12953575599) (lf 12953575599)) (node (lf 16846266603) (lf 8117414157129253093408) (lf 16846266603) (lf 16846266603)) (lf 1035935128356700206))) (node (node (node (lf 1597603) (lf 139649252048936) (lf 1597603) (lf 1597603)) (node (lf 89464347826477860678582308) (lf 9150621006130030886998) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 14698602707) (lf 103363488743436) (lf 14698602707) (lf 14698602707)) (node (lf 974951) (lf 129757271130206) (lf 974951) (lf 974951))) (node (node (lf 2877899257575230226438) (lf 6641530511643681980440) (lf 2877899257575230226438) (lf 2877899257575230226438)) (node (lf 97318524526761) (lf 1112519960179884058) (lf 97318524526761) (lf 97318524526761)) (node (lf 139103053652125) (lf 8117306060842591354894) (lf 139103053652125) (lf 139103053652125)) (lf 70927023841401)) (node (node (lf 2214830093) (lf 8412499016312405999656) (lf 2214830093) (lf 2214830093)) (node (lf 855787295844221082) (lf 6936606350433440595976) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 130307497681061) (lf 8707655920994969059354) (lf 130307497681061) (lf 130307497681061)) (lf 11543863340)) (node (node (lf 53330676293657) (lf 1026930677881012270) (lf 53330676293657) (lf 53330676293657)) (node (lf 96718788228421268288241696) (lf 7305757404690416893960) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 16980484269) (lf 8707908125872637149216) (lf 16980484269) (lf 16980484269)) (lf 123159530987616))) (node (node (node (lf 11208302727) (lf 126455514972206) (lf 11208302727) (lf 11208302727)) (node (lf 8560118005452542083208) (lf 1112466082901360648) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 1108003719927611542) (lf 8117414146134136815628) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 8523833403) (lf 8560280138883256778800) (lf 8523833403) (lf 8523833403))) (node (node (lf 3489890322) (lf 9371756720948718764056) (lf 3489890322) (lf 3489890322)) (node (lf 1466515) (lf 891811143516471332) (lf 1466515) (lf 1466515)) (node (lf 4649011904371608895518) (lf 8191147080333092323342) (lf 4649011904371608895518) (lf 4649011904371608895518)) (lf 17249050873)) (node (node (lf 103914654638221) (lf 1026937274548125736) (lf 103914654638221) (lf 103914654638221)) (node (lf 68723839311901) (lf 8707502788712033533960) (lf 68723839311901) (lf 68723839311901)) (node (lf 9076870068535266394278) (lf 8781650062872800903194) (lf 9076870068535266394278) (lf 9076870068535266394278)) (lf 15436636262)) (node (node (lf 1008911880453079192) (lf 1008922876843917364) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 8781695088973470040072) (lf 1630279) (lf 1630279)) (node (lf 140203773485287) (lf 8117360116132747804708) (lf 140203773485287) (lf 140203773485287)) (lf 1117018065000661092))) (node (node (node (lf 110512261111943) (lf 138551351017536) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915728511117) (lf 1153019920025387016) (lf 103915728511117) (lf 103915728511117)) (node (lf 6376087579) (lf 8707863078881247084556) (lf 6376087579) (lf 6376087579)) (node (lf 114852675792889672658288700) (lf 8781713131959281877052) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 2214797321) (lf 8265105198911463276568) (lf 2214797321) (lf 2214797321)) (node (lf 2023609) (lf 16577839214) (lf 2023609) (lf 2023609)) (node (lf 70925010329693) (lf 8707863079980758712334) (lf 70925010329693) (lf 70925010329693)) (lf 3391797)) (node (node (lf 52228882882575) (lf 7084360466799689891884) (lf 52228882882575) (lf 52228882882575)) (node (lf 139101174472861) (lf 6936696422425988169736) (lf 139101174472861) (lf 139101174472861)) (node (lf 16712016101) (lf 96767761055776) (lf 16712016101) (lf 16712016101)) (lf 1134992877333479452)) (node (node (lf 125905424130211) (lf 9371954901322555981888) (lf 125905424130211) (lf 125905424130211)) (node (lf 876635) (lf 6051225687487578062860) (lf 876635) (lf 876635)) (node (lf 2023669) (lf 9445732855025110859812) (lf 2023669) (lf 2023669)) (lf 117657945423896)))) (node (node (node (node (lf 1204357) (lf 94569274638376) (lf 1204357) (lf 1204357)) (node (lf 15503532199) (lf 1117010369560117334) (lf 15503532199) (lf 15503532199)) (node (lf 7449862223) (lf 8781370831999322030092) (lf 7449862223) (lf 7449862223)) (node (lf 16980582645) (lf 120959567364166) (lf 16980582645) (lf 16980582645))) (node (node (lf 24191134965770) (lf 136354475212896) (lf 24191134965770) (lf 24191134965770)) (node (lf 1071961176731410598) (lf 891811142040076302) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 68176164134940) (lf 6051252710184853962766) (lf 68176164134940) (lf 68176164134940)) (node (lf 115457138711704186634747966) (lf 8781713149551467921500) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8043618172539877081226) (lf 8486529180390187106332) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 1112518865902731368) (lf 12416622745) (lf 12416622745)) (node (lf 7181492323) (lf 108861986488346) (lf 7181492323) (lf 7181492323)) (lf 3416479)) (node (node (lf 8191210140627843072142) (lf 9150593961442522431532) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12819325087) (lf 120955406614536) (lf 12819325087) (lf 12819325087)) (node (lf 68726792478765) (lf 8191246169420499304480) (lf 68726792478765) (lf 68726792478765)) (lf 109964250579008))) (node (node (node (lf 11074117765) (lf 14228488236) (lf 11074117765) (lf 11074117765)) (node (lf 128104447402149) (lf 9371972933313251541088) (lf 128104447402149) (lf 128104447402149)) (node (lf 14765695186) (lf 127552744914956) (lf 14765695186) (lf 14765695186)) (node (lf 2023655) (lf 130857453863016) (lf 2023655) (lf 2023655))) (node (node (lf 95668115988618) (lf 6346436649659320827928) (lf 95668115988618) (lf 95668115988618)) (node (lf 12953460911) (lf 792721498770374688) (lf 12953460911) (lf 12953460911)) (node (lf 9298167940976811278492) (lf 9445471634152094990350) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 70927023808577)) (node (node (lf 51129505521677) (lf 8412553059507934543912) (lf 51129505521677) (lf 51129505521677)) (node (lf 1126004372998078618) (lf 8559919828922833928200) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 9003074085041039229092) (lf 8781496940485470027802) (lf 9003074085041039229092) (lf 9003074085041039229092)) (lf 12886040640)) (node (node (lf 432380750814478360) (lf 1144024268192858158) (lf 432380750814478360) (lf 432380750814478360)) (node (lf 106115557105825) (lf 8781496930589865377800) (lf 106115557105825) (lf 106115557105825)) (node (lf 69826438291535) (lf 9445795903220870905888) (lf 69826438291535) (lf 69826438291535)) (lf 1008923977362178134))) (node (node (node (lf 13355835527) (lf 105565196386356) (lf 13355835527) (lf 13355835527)) (node (lf 33538393350181) (lf 738665109102297096) (lf 33538393350181) (lf 33538393350181)) (node (lf 6510272537) (lf 8117459182130410602508) (lf 6510272537) (lf 6510272537)) (node (lf 16980598971) (lf 8560289146082511536176) (lf 16980598971) (lf 16980598971))) (node (node (lf 10671562903) (lf 9371810764144247308312) (lf 10671562903) (lf 10671562903)) (node (lf 103916265447589) (lf 1153019921904435236) (lf 103916265447589) (lf 103916265447589)) (node (lf 123710025162911) (lf 7305757407988951777294) (lf 123710025162911) (lf 123710025162911)) (lf 17249050817)) (node (node (lf 846764701413228684) (lf 9150593959243499175976) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 4575080794194715181084) (lf 6493947543058389352456) (lf 4575080794194715181084) (lf 4575080794194715181084)) (node (lf 1908841) (lf 9445777885523826507802) (lf 1908841) (lf 1908841)) (lf 16913031292)) (node (node (lf 1017911383462019235) (lf 9298023806540972556346) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023044231) (lf 9445804897225986129928) (lf 127008023044231) (lf 127008023044231)) (node (lf 1958125) (lf 7305757420083579682852) (lf 1958125) (lf 1958125)) (lf 1144050654123114616))) (node (node (node (lf 110512261243017) (lf 15436677222) (lf 110512261243017) (lf 110512261243017)) (node (lf 130303739076749) (lf 1112473779751305228) (lf 130303739076749) (lf 130303739076749)) (node (lf 14832853147) (lf 8781695091172493295628) (lf 14832853147) (lf 14832853147)) (node (lf 139105067049149) (lf 9445723866517553774662) (lf 139105067049149) (lf 139105067049149))) (node (node (lf 87971199107208) (lf 9371954879332323426328) (lf 87971199107208) (lf 87971199107208)) (node (lf 1564839) (lf 1112511165563125808) (lf 1564839) (lf 1564839)) (node (lf 70925010329633) (lf 9445777878926756741134) (lf 70925010329633) (lf 70925010329633)) (lf 3408183)) (node (node (lf 105014166282395) (lf 9297996777246626889772) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100905906333) (lf 8560009900915381501960) (lf 139100905906333) (lf 139100905906333)) (node (lf 136904835899561) (lf 122056528871456) (lf 136904835899561) (lf 136904835899561)) (lf 1116979578335592478)) (node (node (lf 125905692598437) (lf 126458065911910) (lf 125905692598437) (lf 125905692598437)) (node (lf 1925325) (lf 7305604284502109274124) (lf 1925325) (lf 1925325)) (node (lf 2007219) (lf 9445804912619148918820) (lf 2007219) (lf 2007219)) (lf 138548666662936)))) (node (node (node (node (lf 1204359) (lf 13423149096) (lf 1204359) (lf 1204359)) (node (lf 15503581351) (lf 1035951073825439840) (lf 15503581351) (lf 15503581351)) (node (lf 1679561) (lf 6936714439023520940044) (lf 1679561) (lf 1679561)) (node (lf 16980549861) (lf 130855172161606) (lf 16980549861) (lf 16980549861))) (node (node (lf 918828891447050372) (lf 136354743648356) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1071961176664227982) (lf 1071955127135223822) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 139103053766869) (lf 8117288046444081840142) (lf 139103053766869) (lf 139103053766869)) (node (lf 141304358756543) (lf 8781713150650979549278) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 33537319477275) (lf 7895981169550786134046) (lf 33537319477275) (lf 33537319477275)) (node (lf 16711688377) (lf 1112519965682810988) (lf 16711688377) (lf 16711688377)) (node (lf 15772475619) (lf 129752707727386) (lf 15772475619) (lf 15772475619)) (lf 3408255)) (node (node (lf 35736342749213) (lf 9150611975841031946284) (lf 35736342749213) (lf 35736342749213)) (node (lf 17114325151) (lf 130851011411976) (lf 17114325151) (lf 17114325151)) (node (lf 558506284292014124) (lf 8191345248612301635616) (lf 558506284292014124) (lf 558506284292014124)) (lf 1144019867797536832))) (node (node (node (lf 1543577607) (lf 126455380754476) (lf 1543577607) (lf 1543577607)) (node (lf 101716168319113) (lf 9298276029010826690656) (lf 101716168319113) (lf 101716168319113)) (node (lf 1761367) (lf 7305703363693911605260) (lf 1761367) (lf 1761367)) (node (lf 8121032761) (lf 140753461313646) (lf 8121032761) (lf 8121032761))) (node (node (lf 221203) (lf 8264916047727113371672) (lf 221203) (lf 221203)) (node (lf 12953460905) (lf 1112510064977739808) (lf 12953460905) (lf 12953460905)) (node (lf 69825498701911) (lf 120955809267726) (lf 69825498701911) (lf 69825498701911)) (lf 70926889394241)) (node (node (lf 6241624093) (lf 9150449844055423057960) (lf 6241624093) (lf 6241624093)) (node (lf 68723839311931) (lf 5682236760618164142088) (lf 68723839311931) (lf 68723839311931)) (node (lf 1099008067021611172) (lf 8781541976481743814682) (lf 1099008067021611172) (lf 1099008067021611172)) (lf 1736843)) (node (node (lf 106113677910169) (lf 9150611976940543574062) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933595545776) (lf 8191345235418162102280) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 567514583058202670) (lf 108862657576996) (lf 567514583058202670) (lf 567514583058202670)) (lf 1026943873429831776))) (node (node (node (lf 1122313) (lf 105565599039546) (lf 1122313) (lf 1122313)) (node (lf 59927477755949) (lf 806241099449761800) (lf 59927477755949) (lf 59927477755949)) (node (lf 6443155480) (lf 8781541968785162420236) (lf 6443155480) (lf 6443155480)) (node (lf 16846250171) (lf 8707908134668730171440) (lf 16846250171) (lf 16846250171))) (node (node (lf 14429642899) (lf 1026930676404617240) (lf 14429642899) (lf 14429642899)) (node (lf 1098981675520925874) (lf 13289021510) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 140202699579551) (lf 8117459183229922230286) (lf 140202699579551) (lf 140202699579551)) (lf 141303956119745)) (node (node (lf 990895282651873420) (lf 9150611973642008690728) (lf 990895282651873420) (lf 990895282651873420)) (node (lf 139101174472891) (lf 8191047997842755108872) (lf 139101174472891) (lf 139101174472891)) (node (lf 66527500738601) (lf 90170691190816) (lf 66527500738601) (lf 66527500738601)) (lf 963877532842246168)) (node (node (lf 55528894308389) (lf 1008916280579457088) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035945575395639430) (lf 6493893502061884063756) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 1941737) (lf 8117459195324550135844) (lf 1941737) (lf 1941737)) (lf 92369177608216))) (node (node (node (lf 7379454317793297612932) (lf 14363033686) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1062946280693858444) (lf 9396215820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14698569883) (lf 9445804899425009385484) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 8781695123058330501190) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 101165808427144) (lf 900812294920142876) (lf 101165808427144) (lf 101165808427144)) (node (lf 2023591) (lf 1044938479656304700) (lf 2023591) (lf 2023591)) (node (lf 8657838113) (lf 8117288053041151606810) (lf 8657838113) (lf 8657838113)) (lf 3522875)) (node (node (lf 105014166282383) (lf 116561655726124) (lf 105014166282383) (lf 105014166282383)) (node (lf 9298023808194401632412) (lf 6493992579054663139336) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 136904835670185) (lf 140748226822176) (lf 136904835670185) (lf 136904835670185)) (lf 1008913530189774888)) (node (node (lf 125906229436549) (lf 1008923977697722454) (lf 125906229436549) (lf 125906229436549)) (node (lf 1925339) (lf 8707556834106585333772) (lf 1925339) (lf 1925339)) (node (lf 2023603) (lf 122057602613296) (lf 2023603) (lf 2023603)) (lf 94568469331996)))) (node (node (node (node (lf 1335435) (lf 125355600674856) (lf 1335435) (lf 1335435)) (node (lf 26940786647049) (lf 1135032464651026532) (lf 26940786647049) (lf 26940786647049)) (node (lf 49483795292178) (lf 8707601870102859120652) (lf 49483795292178) (lf 49483795292178)) (node (lf 16443547829) (lf 129757136912476) (lf 16443547829) (lf 16443547829))) (node (node (lf 207182076540174342) (lf 138555109113976) (lf 207182076540174342) (lf 207182076540174342)) (node (lf 35737416622121) (lf 806234503587856410) (lf 35737416622121) (lf 35737416622121)) (node (lf 139103322218701) (lf 9445453619753585475598) (lf 139103322218701) (lf 139103322218701)) (node (lf 9445881521099733975230) (lf 9445804952201567518828) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 6241361947) (lf 8264916056523206393896) (lf 6241361947) (lf 6241361947)) (node (lf 9150449853405299277976) (lf 5903588682303826657288) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 7315726437) (lf 7305703371390492999706) (lf 7315726437) (lf 7315726437)) (lf 10470121500)) (node (node (lf 53330676293663) (lf 8412580084404233699374) (lf 53330676293663) (lf 53330676293663)) (node (lf 70922862567473) (lf 8191147077034557440008) (lf 70922862567473) (lf 70922862567473)) (node (lf 15906726061) (lf 9445723845626832846880) (lf 15906726061) (lf 15906726061)) (lf 136352865214584))) (node (node (node (lf 4764917767) (lf 13423198254) (lf 4764917767) (lf 4764917767)) (node (lf 128105521160329) (lf 9372063007504822370404) (lf 128105521160329) (lf 128105521160329)) (node (lf 122609976631495) (lf 8707655913298387664908) (lf 122609976631495) (lf 122609976631495)) (node (lf 1153058410315284664) (lf 8560181059691454447664) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 3557007385) (lf 9371720692151699734552) (lf 3557007385) (lf 3557007385)) (node (lf 417827) (lf 792723697793630244) (lf 417827) (lf 417827)) (node (lf 69825364418591) (lf 130851414065166) (lf 69825364418591) (lf 69825364418591)) (lf 17249067257)) (node (node (lf 121506840682651) (lf 1035937876733116456) (lf 121506840682651) (lf 121506840682651)) (node (lf 35738221977645) (lf 6936615357632695353352) (lf 35738221977645) (lf 35738221977645)) (node (lf 128108608643271) (lf 8781641055673546145818) (lf 128108608643271) (lf 128108608643271)) (lf 15033524320)) (node (node (lf 123708011454621) (lf 9298023803242437673012) (lf 123708011454621) (lf 123708011454621)) (node (lf 9445602263833815416992) (lf 9445723832432693313544) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 16040943791) (lf 129753378816036) (lf 16040943791) (lf 16040943791)) (lf 1135030260728823904))) (node (node (node (lf 21991843241990) (lf 123158187999296) (lf 21991843241990) (lf 21991843241990)) (node (lf 59926403915789) (lf 1062947927477813256) (lf 59926403915789) (lf 59926403915789)) (node (lf 6376104027) (lf 8707854071681992327180) (lf 6376104027) (lf 6376104027)) (node (lf 70926889492541) (lf 8560280145480326545468) (lf 70926889492541) (lf 70926889492541))) (node (node (lf 1253401) (lf 1008922874964869144) (lf 1253401) (lf 1253401)) (node (lf 1515699) (lf 16577790056) (lf 1515699) (lf 1515699)) (node (lf 1144037465621446814) (lf 8781541969884674048014) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 3383707)) (node (node (lf 52229017165851) (lf 9372062974519473537064) (lf 52229017165851) (lf 52229017165851)) (node (lf 106115557138605) (lf 9445426594857286320136) (lf 106115557138605) (lf 106115557138605)) (node (lf 16712016103) (lf 8191093047033168429088) (lf 16712016103) (lf 16712016103)) (lf 1116999920173121560)) (node (node (lf 450388552724029474) (lf 1026937276158738496) (lf 450388552724029474) (lf 450388552724029474)) (node (lf 15638012041) (lf 8190993956846249820172) (lf 15638012041) (lf 15638012041)) (node (lf 1908913) (lf 8560280132286187012132) (lf 1908913) (lf 1908913)) (lf 102264782405656))) (node (node (node (lf 122891) (lf 16644735096) (lf 122891) (lf 122891)) (node (lf 1433647) (lf 1112511163147206668) (lf 1433647) (lf 1433647)) (node (lf 68725987057755) (lf 6936669404126758780942) (lf 68725987057755) (lf 68725987057755)) (node (lf 9445872513900345131196) (lf 9445804931310846591046) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 102815008792731) (lf 9150341751067296202780) (lf 102815008792731) (lf 102815008792731)) (node (lf 3825639465) (lf 1112518863621029958) (lf 3825639465) (lf 3825639465)) (node (lf 17248821471) (lf 8117306067439661121562) (lf 17248821471) (lf 17248821471)) (lf 3547567)) (node (node (lf 105014032031887) (lf 1026937274816561196) (lf 105014032031887) (lf 105014032031887)) (node (lf 8523341883) (lf 8191093033839028895752) (lf 8523341883) (lf 8523341883)) (node (lf 7449960547) (lf 8560081971703559094304) (lf 7449960547) (lf 7449960547)) (lf 116559910625326)) (node (node (lf 8412526037914533249156) (lf 1117015866312949856) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1941709) (lf 87970325725196) (lf 1941709) (lf 1941709)) (node (lf 1859795) (lf 140749300564016) (lf 1859795) (lf 1859795)) (lf 123155772080156))))) (node (node (node (node (node (lf 286739) (lf 13423067166) (lf 286739) (lf 286739)) (node (lf 11342766243) (lf 1135043458961997944) (lf 11342766243) (lf 11342766243)) (node (lf 6375989319) (lf 8191075021639542636556) (lf 6375989319) (lf 6375989319)) (node (lf 8389599349) (lf 129754989428796) (lf 8389599349) (lf 8389599349))) (node (node (lf 1155085) (lf 138552827412566) (lf 1155085) (lf 1155085)) (node (lf 131403384938639) (lf 1112477078420455438) (lf 131403384938639) (lf 131403384938639)) (node (lf 52782799994908) (lf 8707556835206096961550) (lf 52782799994908) (lf 52782799994908)) (node (lf 2089087) (lf 8707908158857985982556) (lf 2089087) (lf 2089087))) (node (node (lf 8043492070650799079562) (lf 1117002669220626460) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 8120639513) (lf 1112516666208354398) (lf 8120639513) (lf 8120639513)) (node (lf 141302345474209) (lf 9445471640749164757018) (lf 141302345474209) (lf 141302345474209)) (lf 3408249)) (node (node (lf 8191075032088930599054) (lf 9371909854331165917228) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 12953575583) (lf 96766150443016) (lf 12953575583) (lf 12953575583)) (node (lf 16040943843) (lf 8560136014899087638560) (lf 16040943843) (lf 16040943843)) (lf 1116999921649516590))) (node (node (node (lf 7158066364012550996100) (lf 95669054717996) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 89464347826474012186542088) (lf 9298194958719975735382) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (node (lf 14430134419) (lf 108861046964236) (lf 14430134419) (lf 14430134419)) (node (lf 974935) (lf 130856782774366) (lf 974935) (lf 974935))) (node (node (lf 96217938911367) (lf 900805697581842456) (lf 96217938911367) (lf 96217938911367)) (node (lf 106114751783085) (lf 806234503990509600) (lf 106114751783085) (lf 106114751783085)) (node (lf 9298167940976811344076) (lf 8191093037137563779086) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 70927023841377)) (node (node (lf 4093911069) (lf 9150368779262130241576) (lf 4093911069) (lf 4093911069)) (node (lf 1126004373065261234) (lf 7305541231908302716936) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 130307766132901) (lf 8781442897289941483546) (lf 130307766132901) (lf 130307766132901)) (lf 11678081070)) (node (node (lf 288248520107065368) (lf 1035937877135769646) (lf 288248520107065368) (lf 288248520107065368)) (node (lf 106115691421857) (lf 8117414143935113560072) (lf 106115691421857) (lf 106115691421857)) (node (lf 9298226494919463764140) (lf 8781695102167609573408) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 125358554243172))) (node (node (node (lf 13355786375) (lf 136351119769646) (lf 13355786375) (lf 13355786375)) (node (lf 8560118009301034123400) (lf 806222407751811080) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1108007568553853078) (lf 8560136003903971360780) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 17114833147) (lf 8707854091473201627184) (lf 17114833147) (lf 17114833147))) (node (node (lf 3489890328) (lf 9371783742546483036184) (lf 3489890328) (lf 3489890328)) (node (lf 1482805) (lf 990890335318802468) (lf 1482805) (lf 1482805)) (node (lf 140202833862875) (lf 8560081961807954444302) (lf 140202833862875) (lf 140202833862875)) (lf 141304224751841)) (node (node (lf 121506840682637) (lf 1117009267095699496) (lf 121506840682637) (lf 121506840682637)) (node (lf 68723570810925) (lf 8781289765007005958152) (lf 68723570810925) (lf 68723570810925)) (node (lf 9076843046387410583718) (lf 9445732849527552720922) (lf 9076843046387410583718) (lf 9076843046387410583718)) (lf 16644137080)) (node (node (lf 1008911880453062808) (lf 8412724202890844700724) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 56080865017927) (lf 9445777875628221857800) (lf 56080865017927) (lf 56080865017927)) (node (lf 131407411994799) (lf 8191147092427720228900) (lf 131407411994799) (lf 131407411994799)) (lf 1117019164512288870))) (node (node (node (lf 92919001325701) (lf 139650862661696) (lf 92919001325701) (lf 92919001325701)) (node (lf 130304007577741) (lf 1153057303420731400) (lf 130304007577741) (lf 130304007577741)) (node (lf 14967087323) (lf 8781650055176219508748) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 8191345269503022563398) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 88520954929289) (lf 8486466127796380549144) (lf 88520954929289) (lf 88520954929289)) (node (lf 1564851) (lf 17181335680) (lf 1564851) (lf 1564851)) (node (lf 53332690051105) (lf 8781650056275731136526) (lf 53332690051105) (lf 53332690051105)) (lf 3473717)) (node (node (lf 52231030431759) (lf 8264952087519248678956) (lf 52231030431759) (lf 52231030431759)) (node (lf 103915996946589) (lf 7305631303900850290696) (lf 103915996946589) (lf 103915996946589)) (node (lf 15638241481) (lf 103364830920736) (lf 15638241481) (lf 15638241481)) (lf 783713205909569566)) (node (node (lf 99517413499043) (lf 117661972889686) (lf 99517413499043) (lf 99517413499043)) (node (lf 58280156708874) (lf 84671790792716) (lf 58280156708874) (lf 58280156708874)) (node (lf 2056437) (lf 8781695104366632828964) (lf 2056437) (lf 2056437)) (lf 123155503644696)))) (node (node (node (node (lf 1335429) (lf 95668786282536) (lf 1335429) (lf 1335429)) (node (lf 11745419427) (lf 1135024768069632086) (lf 11745419427) (lf 11745419427)) (node (lf 6375989263) (lf 9445453618654073847820) (lf 6375989263) (lf 6375989263)) (node (lf 16712114405) (lf 122059079008326) (lf 16712114405) (lf 16712114405))) (node (node (lf 95118293049477) (lf 138553498501216) (lf 95118293049477) (lf 95118293049477)) (node (lf 1071953480082833550) (lf 1044933529370951694) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 123709890978005) (lf 87970459942926) (lf 123709890978005) (lf 123709890978005)) (node (lf 115457138711704186634616894) (lf 9445795936206219739228) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1286173) (lf 9150611967044938924060) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 1071984266676387944) (lf 16711622837) (lf 16711622837)) (node (lf 15504023779) (lf 120956614574106) (lf 15504023779) (lf 15504023779)) (lf 3539325)) (node (node (lf 8191210140077751713934) (lf 9298167914032467279916) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 17114325179) (lf 122054918258696) (lf 17114325179) (lf 17114325179)) (node (lf 68177036656740) (lf 8560181050895361425440) (lf 68177036656740) (lf 68177036656740)) (lf 1008911878976176192))) (node (node (node (lf 90169349832837) (lf 117659287601196) (lf 90169349832837) (lf 90169349832837)) (node (lf 128104447402121) (lf 9150621011627589025888) (lf 128104447402121) (lf 128104447402121)) (node (lf 16376307922) (lf 129751768203276) (lf 16376307922) (lf 16376307922)) (node (lf 2023639) (lf 140753058660456) (lf 2023639) (lf 2023639))) (node (node (lf 783713206178758790) (lf 6420223625954293252120) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 106114751766697) (lf 792721503333777440) (lf 106114751766697) (lf 106114751766697)) (node (lf 9298154428528259072156) (lf 96766553096206) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023611969)) (node (node (lf 51131384602653) (lf 900825489865179176) (lf 51131384602653) (lf 51131384602653)) (node (lf 1548349) (lf 8707493781512778776584) (lf 1548349) (lf 1548349)) (node (lf 1062977070778040484) (lf 8191246166121964421146) (lf 1062977070778040484) (lf 1062977070778040484)) (lf 13087801408)) (node (node (lf 88521357631641) (lf 1008922876441264174) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197728417) (lf 8117459179931387346952) (lf 141300197728417) (lf 141300197728417)) (node (lf 69826438291503) (lf 9445804910420125663264) (lf 69826438291503) (lf 69826438291503)) (lf 1026938375871692886))) (node (node (node (lf 13355901063) (lf 14228553780) (lf 13355901063) (lf 13355901063)) (node (lf 26941055082509) (lf 806234502379896840) (lf 26941055082509) (lf 26941055082509)) (node (lf 8120885273) (lf 8191246158425383026700) (lf 8120885273) (lf 8120885273)) (node (lf 17114816747) (lf 8707863098672456384560) (lf 17114816747) (lf 17114816747))) (node (node (lf 10268893319) (lf 116561655562264) (lf 10268893319) (lf 10268893319)) (node (lf 134702859460773) (lf 12013928496) (lf 134702859460773) (lf 134702859460773)) (node (lf 140202833862815) (lf 8117414147233648443406) (lf 140202833862815) (lf 140202833862815)) (lf 141304224555201)) (node (node (lf 990879889489084556) (lf 9298167911833444024360) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 106115557187765) (lf 6936669400828223897608) (lf 106115557187765) (lf 106115557187765)) (node (lf 66527500755045) (lf 8781713113267584204826) (lf 66527500755045) (lf 66527500755045)) (lf 17046790270)) (node (node (lf 1351717) (lf 1135017069743407162) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 5682236762817187397644) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 1958121) (lf 8117414159328276348964) (lf 1958121) (lf 1958121)) (lf 1144052856904466556))) (node (node (node (lf 756688309476966532) (lf 16644636792) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 130304812884109) (lf 1112477078286237708) (lf 130304812884109) (lf 130304812884109)) (node (lf 14967070931) (lf 9445777877827245113356) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719069) (lf 8560289158177139441734) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 101165808427158) (lf 9150611964845915668504) (lf 101165808427158) (lf 101165808427158)) (node (lf 1564823) (lf 1044933531652653104) (lf 1564823) (lf 1564823)) (node (lf 8657838173) (lf 8781713106670514438158) (lf 8657838173) (lf 8657838173)) (lf 3522871)) (node (node (lf 122606352326811) (lf 8265006130714777223212) (lf 122606352326811) (lf 122606352326811)) (node (lf 7084401006900703232156) (lf 8707583853505326350344) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 16712016073) (lf 127554087092256) (lf 16712016073) (lf 16712016073)) (lf 1134993976845107230)) (node (node (lf 125905424130181) (lf 136353670561912) (lf 125905424130181) (lf 125905424130181)) (node (lf 1679499) (lf 8117261023746805940236) (lf 1679499) (lf 1679499)) (node (lf 2056439) (lf 103365904662576) (lf 2056439) (lf 2056439)) (lf 139648178307096)))) (node (node (node (node (lf 1335431) (lf 14228455464) (lf 1335431) (lf 1335431)) (node (lf 15503515783) (lf 1117015867118256224) (lf 15503515783) (lf 15503515783)) (node (lf 1843405) (lf 7305649320498383061004) (lf 1843405) (lf 1843405)) (node (lf 16980549845) (lf 140750776959046) (lf 16980549845) (lf 16980549845))) (node (node (lf 918828892453707914) (lf 138553766936676) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 1450033) (lf 1152999578522771470) (lf 1450033) (lf 1450033)) (node (lf 139103053766813) (lf 8560009904213916385294) (lf 139103053766813) (lf 139103053766813)) (node (lf 140203773386943) (lf 9445795937305731367006) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 51129505521691) (lf 8264916051025648255006) (lf 51129505521691) (lf 51129505521691)) (node (lf 12416524441) (lf 1153051258992459884) (lf 12416524441) (lf 12416524441)) (node (lf 15504007331) (lf 130852219371546) (lf 15504007331) (lf 15504007331)) (lf 3539327)) (node (node (lf 53328528793629) (lf 9371972904725949218860) (lf 53328528793629) (lf 53328528793629)) (node (lf 1581121) (lf 140746616209416) (lf 1581121) (lf 1581121)) (node (lf 68177036607532) (lf 8560280130087163756576) (lf 68177036607532) (lf 68177036607532)) (lf 14228717707))) (node (node (node (lf 2617319431) (lf 136350985551916) (lf 2617319431) (lf 2617319431)) (node (lf 128105521160357) (lf 9372063005305799114848) (lf 128105521160357) (lf 128105521160357)) (node (lf 6376054867) (lf 8117360102938608271372) (lf 6376054867) (lf 6376054867)) (node (lf 113643749955258445950943288) (lf 8707709976285125509168) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 10403111059) (lf 8412490000317058220056) (lf 10403111059) (lf 10403111059)) (node (lf 864788446912544936) (lf 1112511164489383968) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 53332690001951) (lf 122055320911886) (lf 53332690001951) (lf 53332690001951)) (lf 70926620958785)) (node (node (lf 51131384569869) (lf 9371810772940340330536) (lf 51131384569869) (lf 51131384569869)) (node (lf 33539064504365) (lf 6051171642093026263048) (lf 33539064504365) (lf 33539064504365)) (node (lf 1892455) (lf 9445624763136495632410) (lf 1892455) (lf 1892455)) (lf 1736899)) (node (node (lf 123705863954585) (lf 9371972905825460846638) (lf 123705863954585) (lf 123705863954585)) (node (lf 9445602264933595545760) (lf 8560280116893024223240) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 567514582789767214) (lf 120957285662756) (lf 567514582789767214) (lf 567514582789767214)) (lf 1035951072684589152))) (node (node (node (lf 21991843241990) (lf 138550948364346) (lf 21991843241990) (lf 21991843241990)) (node (lf 59926672416781) (lf 846775145363636232) (lf 59926672416781) (lf 59926672416781)) (node (lf 8053768216) (lf 9445624755439914237964) (lf 8053768216) (lf 8053768216)) (node (lf 16846119099) (lf 8781713125362212110384) (lf 16846119099) (lf 16846119099))) (node (node (lf 10671546503) (lf 1117002668952191000) (lf 10671546503) (lf 10671546503)) (node (lf 1098979476296319140) (lf 14899634270) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1144037465621479638) (lf 8191246159524894654478) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 17248821441)) (node (node (lf 990895282853224588) (lf 9371972902526925963304) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 103916399665325) (lf 8559982879317617229832) (lf 103916399665325) (lf 103916399665325)) (node (lf 65977744932964) (lf 6493992592248802672672) (lf 65977744932964) (lf 65977744932964)) (lf 1008913529116033048)) (node (node (lf 55528894341157) (lf 1117002671636545600) (lf 55528894341157) (lf 55528894341157)) (node (lf 15638012103) (lf 6936615359831718608908) (lf 15638012103) (lf 15638012103)) (node (lf 2105581) (lf 8560181053094384680996) (lf 2105581) (lf 2105581)) (lf 94568200896536))) (node (node (node (lf 900812294652502150) (lf 15034122336) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1062952877965025420) (lf 16577036300) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 16846119067) (lf 6051225688587089690638) (lf 16846119067) (lf 16846119067)) (node (lf 139104664395965) (lf 9445777909713082318918) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3320549056651515281418) (lf 954855490448588828) (lf 3320549056651515281418) (lf 3320549056651515281418)) (node (lf 2023575) (lf 1071960077420576828) (lf 2023575) (lf 2023575)) (node (lf 15101321437) (lf 8560009910810986151962) (lf 15101321437) (lf 15101321437)) (lf 3375425)) (node (node (lf 122606352326799) (lf 1135017068803883052) (lf 122606352326799) (lf 122606352326799)) (node (lf 9298010295745849426076) (lf 6936714436824497684488) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 9150634525732254580904) (lf 7305703374689027883040) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 864785695783780396)) (node (node (lf 6641602578041397330052) (lf 1035945575461994582) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 1794187) (lf 8781343810401557757964) (lf 1794187) (lf 1794187)) (node (lf 2056419) (lf 127555160834096) (lf 2056419) (lf 2056419)) (lf 95667980976156)))) (node (node (node (node (lf 1597579) (lf 126455112319016) (lf 1597579) (lf 1597579)) (node (lf 57727649128485) (lf 8486511197877514797142) (lf 57727649128485) (lf 57727649128485)) (node (lf 14430150867) (lf 8781388846397831544844) (lf 14430150867) (lf 14430150867)) (node (lf 16443416757) (lf 130856648556636) (lf 16443416757) (lf 16443416757))) (node (node (lf 351297264616030214) (lf 139654620758136) (lf 351297264616030214) (lf 351297264616030214)) (node (lf 35737416605737) (lf 16577151002) (lf 35737416605737) (lf 35737416605737)) (node (lf 123709890863261) (lf 90169483231246) (lf 123709890863261) (lf 123709890863261)) (lf 9445881518900173848766)) (node (node (lf 33537051025421) (lf 8412490009113151242280) (lf 33537051025421) (lf 33537051025421)) (node (lf 11585104751533025091634) (lf 6051162634893771505672) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 59930430971941) (lf 8117360110635189665818) (lf 59930430971941) (lf 59930430971941)) (lf 13087506460)) (node (node (lf 35736342732825) (lf 9298023799943902789678) (lf 35736342732825) (lf 35736342732825)) (node (lf 70922862567457) (lf 8560081958509419560968) (lf 70922862567457) (lf 70922862567457)) (node (lf 16980484325) (lf 8560289137286418513952) (lf 16980484325) (lf 16980484325)) (lf 138551888470140))) (node (node (node (lf 4765048839) (lf 14228504622) (lf 4765048839) (lf 4765048839)) (node (lf 6789194545579406164104) (lf 9372081021903331885156) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 122609976533143) (lf 8781442889593360089100) (lf 122609976533143) (lf 122609976533143)) (node (lf 1121531563521933496) (lf 8707755012281399296048) (lf 1121531563521933496) (lf 1121531563521933496))) (node (node (lf 28589181566994) (lf 7084333434206809341976) (lf 28589181566994) (lf 28589181566994)) (node (lf 1482931) (lf 806241101328810020) (lf 1482931) (lf 1482931)) (node (lf 4649011904371877396558) (lf 140747018862606) (lf 4649011904371877396558) (lf 4649011904371877396558)) (lf 141304358969537)) (node (node (lf 103914386186381) (lf 1117002670025932840) (lf 103914386186381) (lf 103914386186381)) (node (lf 35738221977629) (lf 8117206978352254140424) (lf 35738221977629) (lf 35738221977629)) (node (lf 131407277777095) (lf 9445723842328297963546) (lf 131407277777095) (lf 131407277777095)) (lf 15033983072)) (node (node (lf 864779649745649816) (lf 116561655791668) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 1630403) (lf 8707863076682223829000) (lf 1630403) (lf 1630403)) (node (lf 17114718439) (lf 130852890460196) (lf 17114718439) (lf 17114718439)) (lf 1135030264486920288))) (node (node (node (lf 2684551177) (lf 125357211287616) (lf 2684551177) (lf 2684551177)) (node (lf 59927477723149) (lf 1112518859460280328) (lf 59927477723149) (lf 59927477723149)) (node (lf 6241869907) (lf 8781641047976964751372) (lf 6241869907) (lf 6241869907)) (node (lf 70926889361469) (lf 8707854098070271393852) (lf 70926889361469) (lf 70926889361469))) (node (node (lf 2214797321) (lf 1026937273474383896) (lf 2214797321) (lf 2214797321)) (node (lf 1564857) (lf 15839158380) (lf 1564857) (lf 1564857)) (node (lf 1144036915530088606) (lf 9445624756539425865742) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3375401)) (node (node (lf 34636831121423) (lf 9372080988917983051816) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138589) (lf 6051252706886319079432) (lf 106115557138589) (lf 106115557138589)) (node (lf 15638257865) (lf 8560027928508030550048) (lf 15638257865) (lf 15638257865)) (lf 1134990678310223896)) (node (node (lf 450388552992464930) (lf 8486466149786613104704) (lf 450388552992464930) (lf 450388552992464930)) (node (lf 127556839325832) (lf 8559928838321111941132) (lf 127556839325832) (lf 127556839325832)) (node (lf 2105521) (lf 8707854084876131860516) (lf 2105521) (lf 2105521)) (lf 105563317338136))) (node (node (node (lf 221195) (lf 16913170556) (lf 221195) (lf 221195)) (node (lf 61026184060943) (lf 1112516660705427468) (lf 61026184060943) (lf 61026184060943)) (node (lf 53332555816989) (lf 7305604285601620901902) (lf 53332555816989) (lf 53332555816989)) (node (lf 9445872513900345000124) (lf 8560289170271767347292) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 120407194837147) (lf 954857689471877148) (lf 120407194837147) (lf 120407194837147)) (node (lf 8120639541) (lf 1153030368271532102) (lf 8120639541) (lf 8120639541)) (node (lf 15101321377) (lf 8191093043734633545754) (lf 15101321377) (lf 15101321377)) (lf 3539287)) (node (node (lf 122606218076303) (lf 1117009267364134956) (lf 122606218076303) (lf 122606218076303)) (node (lf 4228243487) (lf 8560027915313891016712) (lf 4228243487) (lf 4228243487)) (node (lf 8255299691) (lf 8707655924293503942688) (lf 8255299691) (lf 8255299691)) (lf 963877534318641198)) (node (node (lf 8412526040113556504708) (lf 1035953272043389028) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679501) (lf 6493974566855176880140) (lf 1679501) (lf 1679501)) (node (lf 1859763) (lf 108864268189756) (lf 1859763) (lf 1859763)) (lf 138548935098396))))))
set_option maxRecDepth 524288 in
private def p28846 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1a76315869c8e230afc18682d48e031e4478287c90f711b3e17182df031d1b1e27d84ac8c830e241da463d8c5218f2180c1490769067631487cc83371d1c358873c833318a418a856f0c81064e31486408317066c3a58193031606441b281990771064e0c9818b03221b1c0ce81998602062c0c886bb03321ce2363c30103360fdc1f78ef30ec90c060cd874b0326062c0c886cf033b0c04390419383160644793819d0e3a065c0c98f170e7a1c6427c83131e6d0676793818b033606740c881990e960d9435d83b8833b062c0cd87010e9506661fb84db030a135a0c5c18b033206740c8808501060fdc0c384d701b21c4439e872d034a03bc38c419d83361d2c0ce8199010a06440418187099a1c440c587311bfa1b1c3a38f2b0e311cc63518f0b033f18a475a419d9e6a06660c58191010a02040cf8731033206743b441999bfa066c1fb875f1e4e137c3a786ad0c5e06643a387350e951d7e3b8876f0d5a1db4314873503311cc60cf8dfd03160fdc26d8f270ed61da43578770833f062c1fb819f0322021404087391dee13e40a7419d9e4e13dc78b814f0ec5062e0cd8191010a020c39886b90d821e4c3de819d0ebe062c3b747318e6237f427a8f110f1d1cd618d8eb4833f136c39c4185810a020c1c380d90309066e0cf873d0e6a3b3c0cd87189d9f1ce439a819f03223b3a39cc191010a020c0c38f288337020c0c8808503361c841c3818501b2113439c4ecf86263b3c0774ef3895a3c5a767c01f003a002c00980d11d9d1cd60cf81910e7a1cb478781a50e221c64389c0cd01dd067e389819f0e591c4e38981911e4a3cbc39a8ef30e391cd638e849b0e693cbe0c987189e4b3c940c88f2f1e6f0eec17780ee9e5f3c946fe831506261c4c79387470e321a943a784cb1e57113c39c47138e261c82792c19f0dae1cb278bc08501023cbc5f4812d1a3d1c4e0cf8191010a020c0c384cd0e261ce439683870daa06143a380cd089e1c62389c191033e0c043964711810a020c267c2e305be0612180c08501063c5a0cfc191033e37f43548301099e1d3a180cf2b0e41067e3518f2b1e4a0644042808101061c84267818709661d3c31186431e6a0dec34787190e22067c18087130e3a1bdc0a9832f07453cd6042819101063cce06681851e630b7c0774f2f8226045c61b4f2d8e261c42795cf25072e0644042808102b2053c77b473188321cc2792cf251e5613e46fe81990d521acc3a787470c563b542b787309e573c94794c7211e4f02140418f271a42056c6624f27810a020c0ae816118f53c960c880850106133c0c384f91bfa1aa43a74f218c52184431e831b1e411e4678287909e4718a418c863a9e43002c00986110c7218f41ee831900e93c7e232816301ed3c7617783ba837b06f41dc4f1b8cf212b278cc6110d093c5e1c383bb05c606123e6c5750f993c5606c8f13883e111237dc6fb0dfa1c3a788c191010a007c00e800b0026020c787818709aa0e540c28ecf0e7a069438c4f0f8e42067439e41998e42066438c46f18e261bc23afc7bd034a1d7a77bc71d1dee1c82785c72d0e8e1ab43a7456d8c5215b431d4ef98c523be2784c6150b3e19ea759c387077519fe2fc867e8f2b020478446df86220e2415a83b488671e542194225844a0b6c75986de8f2b3c2c3ca46e9871e3c3a36dc6db0dd13bde0ca872c8e0312840de808501023bda370c7010dc1133e0428083099e061a787c0850582194c1964f0d97fa30a408b8be68f83169429a47958f2a1adc3e042d9857e0b62785c6ab0d5a1e3a784c5a504ed3c1e37287069e0b3c143de86b30f1d3c1635886b70f25062e06683950309061e0c382ef03153c0e30c867e9e031b6c37d4eff9a72316c0898d969dfb18a4309830f0c751b9638686e48dd7194c34e46dd8dba1bac16d4efb842a17042a44ef98c1a18ea77bc36502a53bd630e82d69de70214040814e85a70afc16942d7857e0b5a778c081003a002c0fe81fb06d209da777cdf904ba308a18fc25f1bdd0aee15d831e8f931ad43e442918c8e1a6a147c28f05da0a42769c1c904311a1620f842e8d0311b408342d1857e0b4229ac6850bce1a02192c2c1064914be3148ed2877b18b410885170a8903d629785e90a6903b607a82e301d90ee61de82df077124d649b89310d5624d2776c98508962622775c61b0a553ba64b786ad13213b9e18b82469dcb00b47544ee3810209b4202802d01293b8617683b49dbf0c5432043d3877e0f4a76ec6290f9b0c6432044338f9a1ee4357879084930924177869e885b10b42f584329db7179c2fc842a9db3098c04a42498c56110c2fc8698841b08342a4424384860b841244ed7863218fa767c0cd019613641fb802691c33b3c4704ed586361902769c31b0c7d3b464a1844b12813b3e46e88db8896236a766c08301553b2e27f84dc9d93183c31c4ec7849e022a754c0811d513b1628e85909d870c241db4ec18442016a75fc58107f13af613f80a09d7711cc1fc408b80f6022a75cc21d1d6f00e402d4eb58c1a18f2050c07d014108ee11d80728e071c343814eb38e261baa758c23300e53abe01d80a09d5b08e40394eab81ce0be2754c3ff012907be316820d05f107960f281ef004d3a9e18981b901dd3a9610a854a9d4708342a24ea181a2110a74fc04f07a907ae0f181eb004d) (q (ReplayFast.packedGroup 6 0x40ae0bf87908cc71c14331502984ce0252813c0510a8a0f3a812c0390795408e0ac80a29e9b3d34038500580664012810c523200508f606c8446845f08bc11e501f881a0f9a0aec46502ba13027c2c0a91f0a3b3280ec38b064d406e0968088a03301047cd50178302060c17c4f8587223e1280ac02b00823ac2809c4271d6940462738fc2a01f000c060500d82fa0fe40858655064d402e23384a6a0130b7c0c440f782ba03da7bec17d1ef9401e00b81fca00b103c0b0809ea00715ec2c850018b023aee0428eba9fff0e343264ffd81ca3e727fdc4e509093fe601480929fef1014136802d01313fd62028267012d3f6e3098fda9fe710e47f249f78a7227da7f8c31104813fbe207816301453fb60bb87929fd702ac39887929fd3141c2564fe7886a14dc1ea4fe5881214e41e34fe38b0a160c3014fe182de041a7efc43907913f767bd86030b0a0fe21e5c40907953f6e187863c9fb300840fd4fd788ea180a7eac38b0c993ede08c8fb69fa704cc0444fd186163f3e30f82d49f9b02a402482f89f970f547e4c41f08853f1e01480949f4710447d14fc58446016a07bc46501ed3f0e22e84869d5703a47554fab88ba3eaa7e0c42d10fd3efe21180ba9f7b011c03846938d26135a7ddc0b5023a03da7dcc0d301ae009a7dbc0b501ed3ed60b6810b1f670c9c32685f90bce10bc2574fb1828e100c04b4faf8cb6165a2c6c58d09153eb629f83ce9f57138c2434fa9808e009a7d3c00901513e967c0806e9f4700cc75e47178392009a37ac6f50e2d3e8623183e69f3f04cc04640f988c602d407c43cb8a720f2a7cdc02b1f353e7601980589f3708cc0374f9988723c7a7cbc033013d3e5601980a08df71bec3324f938ca60e3c1934f9184fe3aba385c1630e16000c04f4f8f8af609fc2da4f8d8a7e0f4a78fc03b07913b6602680a891b710d41e4470d84aa3dda385c07f1e3d1bf630f842e849318ac124463781023b62313c45111b510ee313843a8c43188431b468f8c461a3a346c6230d1903e603f80f881ef01fc07b40a380fa028a165c2b90595027603e809c814b01f4052409f80fa027a046c07b01191936160864c8deb1bf437a47058e1a1c2a379c70d0de5178e38285e29f17021404181869df704e404983eb020d3abe205807d1d5d1cd6314873483331b4c0cc4719884e1c62148c62b052115b618c856c9dbf18b477d46df8d861b7a340c0850d013b563148ed49d9318a47644ed78c523b7a752c6291dad0836316820c821302140844105810a0412085c08502150436042810c87ab0efc1ea43cf877e0f3a057c083015d3a7e1df8e9e8d3318ac34c432d85820cb2195c2c106551a8631586a08d3718ac34d4107810a041a04bc081012d0266040809881230204048463f8c5218fa31dc6290c7518e631486388d3f18ac34f40bb858a02ea16ac2bf05a9151e31685469d4718b4752454b8c5a152a2a1c62d0a853a863168ea28a8b18b42a245498c5a15221e8c3bf07a114661e18518839b0b0c0e640a9810602a204ac0810129024e04080928ed318bc75044418c5e1102224c62f0891110e3178442888f18bc22345f58bea1da27c4c07b023202327c3c6330ab53dee2358f7a9f0b0a0417c42258d1216d2102c20504493e0e12e808a9f03010c7c0408980f602227c0c04505f11dc604084030ee13dfe06e81c0860b15ec2da422580b6016418282249e2314e42ab470388ce13ec26c46ed8102100c0a38f1085b7038c02c407984ba36ca03bc077001201e211bc2db0bc61c0c3764201846e0be20fcc201001e07e2055c08300960a1c0554f7d82f60be27bdc4690c0508f611e82f88ddf0b6c37e86ee9ef3196c2c94f69810611cc0bf8f689eef095c6124f75874221627b9c3a11c153dc61d0865b10c93d7601c8f5c9edf095c7034f6d87c2122a7b5c46709513da6083801501513d9e328869c92b7256c4a786ab12bd3d9632f8f349ec7094c0454f6187be106a7afc63318c50ca6160838d06513d7607280589eb719844324f2590ce21743558862815b020c05480ad00323c927acc2c10651111631783c108893d5e32c85929ea700247a94eb784463ada3b7c6610edd3d5600b81fa9ea7005c0fb4f5181ca1f7a7a7c4f1090d3d3606687389e9700641fc4f4986260ecc17780f09e8f039402f4f4585de0eca78ac22300bd1ef63de869309ae18bc78a4f4381c203027a0c4d70c5e03642224f3f84120a32779c22301c6017a3b6c0830eda1364054841f1de50c9e16083268d8f119c3634f138c5e3c4a79ec0df1e7702d40604f39810602b279bc0b5017d3cd62778a189e5f13bc2424f2b87f6141420d4f298d2e136a793c02b01d208d403c4f258b7a0fe2326c64d064d3c5e1e186029e2300a40494f0f87360a8a785c31307653c1627284889def01047664ef380921112767c46f1d6b18bc22247cd81061e3c00480a88f93119c26d47bd88ce1a4c27c84da8f73185c33e479181021e423c9c0830f230104054478f8806020c3b8c14701251dbe12a85928edb18bc31584de8ed718bc31584d68ed30ba42ff85448ecb05240e3476384ae022a3afc261056d1d3e16282c3004d1d1e03d812501111ce60398071062e03ba398c17102ea0be2396c3f509b1131e328862b0d82131c34c47218b760fe238cc0d508851bae315838f0dd5) (ReplayFast.packedGroup 6 0x450e1fc8f1787823c5a8a0c0ed0fc544fe0889032a01b050423683ff0102424c0068011201903de08880f68ca7037c0948652a27b184431c486d8a7221b289dc45d080e0f9a89cc0391fbd4176201905c80bf02f402f5137836e01c280fc45d203d40de127808c8deb09fc147883c8d1b0df432282bb0dea1a32783c6091e0e40da7d3cfa721251c5e1df80510e2d3f7e2038fde9d4b184475251358ae23b72304c60905950b4e30c82d2a26703340795131829244b2005c01d00163cb611981fa8dcb183431c4279810209dc11982788dc70e4c34f468f87160cb21d2c64306f61b8c37286db1e5a1be4387868f074a139c332512f8726419a896c673095944ae30f86849f1b0f5c7c651298c2644a21dbc387076d44a6187863ea24f14142544f1b82923c6a39ec3bf078242e235fc73f0e7a009a320c3150d7e190277dc16b1df6449600a80a8a247184429751218d2a05e426d511f885a21da88eced51dba01da88dc19d1daa01ba88cc361077140f622e903ca22f00ac166823503ed44560a591108133050404c4f978cee180a01bc4671f2d00d601a80369f2f13dc26d440f881e3e5a888c02d2221444e0168269012944461348098a21f012c146510d809a3b641e88159086a1302885c4ff083544260bb87cca20f0c3416841a981c206a2882c04700e5440e1428ef6a203159c07a50ff86363be27aac0091ea943f600b83bd07a543ee3448a36a1f300ec1e550f787b2011c1e950f590de43ce20c888c8a1f143c2a150f181ba13840e250ef80123aa2876c0291d511d961d68764a05b100c8164169816e05a408350eb86160b42874c1450121439e0268f8ca1cb14a429286028b6b3b3413e85b49e3f102c78f50e387fa19e428281490b4e12b429485251ef5072e0fd81f903960b3c30150e1880a09bc04b50df80823d343c950dd87fe18da78fc03b1e3e027c21a9096a1b700cc76050d989ee106a861c3a12185435e0878088a1ab107c869c0d9088510c62f48430a1a305ac76c50cf87fe3e52866c07107a2034439c50cb82ee3b62864c3ff1ff141760a0905ca18f18cc4f746dd88ce135a01bc0370db9431627a84e91b41430e27a81aca18300cc16d50bf877e0fe2452c2c9114942f60898088a17701341e850b981a23ad2803c009200d42de803806ea16b03843f150b38ae6090a858c333109942be2058f1e9f2f058c7cb50ad826242ae12c808ca15310e44f34ca9872a1a7a360c6c11952147465546c18a42148c67544cb89961b042e98248a14f100c0a58098a14b110c470496b84be25aa851c25f1c09312622183d492e7094c18f8df891af25cc62488d692e725cc18f8c2292e727d461e496d82920dd24b4c96312d230bc4b5c2591b7925a64b1825b04be30424b1c96312e625a4198896c92c7258c4b5833912c9258e19a834112c541a612a82511b653d66066818e8197033c06580269c6f00cc01c8a8c9ba72a240198a4e9b83052433984aa9893095c4fa470b881e1c2a194c3291eb2071260dc0b5179d305630f82d693f3097c12e8dc093eb27d471b82591b9127d6129824f1ba5235e60a8c49049a3072469c831105e112c41b47159836148c635409d80660272382c64320d21994382871491a323444fa88d30896235a4fac44f089a27f2468c9f511a211444fc41f383e603d2850c03b0816029284fc223043e2e0260ac25704a2095460a50378c1240da84ec03b00662e6284dc03300b5283602783d28ac7158c31f48e191c2189c504ca0d089a285a313c627089e282284cc17f0f25425e0ac84d88963118c08b8f4e8193032404544ab89560fac258509587220a32849c3ff012542461c8839309b5035e06b80cd00e1423e0149028a11b1a24261508b829642261328096a10f00340495085827a1a02841c47302de136207cc0f9018a0ce42454fbb8cc2122a7dac4631f753e561ec841a82bb101c21c815c86ff05ac054429982d61e4a102cfb5020d03260198f95013e016c02c837f01920a64102508180720f2283fc121011141f606f81111e751936004801508da05040858681013212b41c6835b0c9940a62029028a0f707dc0fd85651df941e634f869905be179c31e4ea58aea3a9283bc5c120eb08542a2464b804e1d3c10782f88c93192432583f8a0e7002400b81fe85130a24838c1751e7141be1ed80471f1941b6201814709513d661c18f58a0d7013476650698c861a32502c6b90726170c14849ff8d520dec1d2493f8e421a6a49ec5e50be610ba194c0fd065124ee4ff893f127a153c49d49ff940a15542a989fe940b28142a88a00a0cf191c34e4f0588ba3c12832c46707f1418e1ca86a0a0c3050404b4637805a18da373c72d09ae0e5434d46e18dc21b9a82fc13d20bb11b4254505b89f21a4a82cc1471fe9415e236810aa0ab0484829c463090d3f862398fe0a0a30464044504f87921134060504d82ee02a2825c5fd0b11412607180c0a08f13e4256504583b6001402d504384a24082820cf8503030604054503f8076102c04f503d8872130281dc27f01453ffe0858fff020d40b6014902c9d7b104475e5039880640b281bc2ff0c4140d6179828ca06702d47a1500da01a1a02329c653018140c625684a90c2e192430146538006016207bc0b501ed0e3e329838f0d3540be236818d071a042a816c1410125))) (q (q (ReplayFast.packedGroup 6 0x2dfa005d0d70bbe0274683800b0a3a0eb4125805b031e16341198eb1056e174c13e8a5b1c2e43e471a4a5b8a3a296c6ee8e1e94b715ec208926d0b66196c33bc5391c19163628e8b971bba2e320c7c3ad0a0a063c0e1865902b249b42e98b9504663ac415b8e1504fa4282005c5dd0bbe01ec717800b021e052409d8e1b1a26196c2c68f6d1f41002e00585dd0bbe38bc12585d31bba38b470d926d0cb2063a005c5dd013a092c28d8fd31c3605248bf8adb15ba0eb4282818f24c2070c3b286770cda3c5c078802b0466002c15b8fd91eaa0e443254a5994b6296417c4d0784be32c42ef8cbf1a0e14741258ddd196a05246eb4ddd8cb604cc9374dd7831e196493685d31979063e1d6850503860fec1ba924d071a14141fd926103861b1c0c74dd181ba031a683c5dd19712dfe28283fb095902762ee85df24be027404549718cb225c48d686b31dfa265244bc5970cb2196c08c8e1f0a0a0fec9268d16813b02741d68078813b01e45bf825d0ba60224087858b01ea21ac04e8ded1fa604642bd8de11a0e163c28283fb0cb2493204ec85f083222240e386b50d6e225c87f889480b700cc7ce805b01ba086c0df809d056d2dfe12f825d0a3a37441d68fd31bba14140a481c7038603740ac8dd71f3a2dfa6ebd161207e375a938c6b7112949be2c6858ea4db15ec2c7526b87ca121278fc4671e3d495e651803924ad49a612f8cb0a4cf148c2cb52658d521a944eb5261a4c2071a931c25d2491498606681c2a4bf3e0c64f448180f60f9c2ca8481011949767c18b72a4b70f6c8824fa59d563e9292cc137011945d609b9174813b056413e809ca4af3f7c6535255852a494e17080f0a4a312b4927c10f0119493623681430959402e1fd84f72015492e0208eac8f9313ec3e44feb808246247f552498af63b12923c51d229546ee09e91baa48b11747dd5243880e4652920c2150a9148fe08c8d1ca47b0524255523b8232352291ccec71b793ab60158eaca46f093c6de50e9805a43a291ac04d07a64876835821521293bee90e8efaa467118c0918fbaa46310348ca522f88c64812916c0e324570474060522989f6119c794522789ca486a8e9c40d23a51dbe2bd876ea44b15ec2d952238592046c062522180620b6a90fc2731f614876004837ea42b148c12d9214a437118c08e8486a43347b405450e984d243a290bc62f0c56137290ac6610b2d484e328869aa4230d441ac81c68d771aec148520f88721e82906c71907a9462601580e92311482e1048240a4130e14146520784b6037c0efc2c9024e481c0ef4f37822a037c1648f36a40f001c05f52058af610241f352038a460944822c21d20893d3e2318f4ea37f0e6c07091bea4030e2434f51ff80720b6a8fec655065515062a083d4a3f709546b351f981c611528fbc2db00063d0a823c467208d47d62bd8592a3e713e425351f189d610e48f7c0e108a947b60ac8fb4a3d7111c470503585de40d28f4c38706c20eca8f3c5fd0a55357e291851d1abd47966b591e39f6a33ca8f0c1290919477e1a08f06a3bb0afc16181fca3b744fc69251d985e60b8407751d785da06228eac23504560be28e9c57b2329474606682f89e1f095478751cf843e15628e6d13f1a11472e1c5828c804300840fb512582fe449408651c788c6471a8e4c57b07cd471e08b8486845b033405b86808133100c04c4201845a08028e2c0b70219470e20191c1828211b425751bf824e06b28dec141237711b408444c188ba139c260519580fe465284aced9212a41aa8dcc387076546de09f8188a36b010402683de99eb0464092813319e93f660068fd8a3670afc16181fea3633a8c1eb8544a35f464408580b91fc5060602481808913118c0908488a35b0eb41bc51ab80963e128d4c2831e71469e0268ed902e23e128d2c62d0c5e01341ea4d85826604c46c251a39b1204dc6cd51a1826202328cfc28302ea02ba8cec46308ba2d528cdc1331b2d466631683d49fbb10047ee5197881242028cac46507cd45fe118917ea3270afc1608376a3230b14160810aa31f05fc054518d8a721a2421c8a28a31704f40b591250d01462611a806e9faf11dc7eb518787d60fd42d351858c6611628c1c61905a946060bb8f38a2ff0b340fc517d8bce17dc2984fcd8e623f328bdd17907aa0f7a8bcc62f01b20be207ec37101fa0de21dbc309076d0af615e82b903b945de200867902921b1a112c40d04490e9635383a4a2eb097c046517380fe3e823b6ced90ed91936201864c8b1b0f942c6423b87ba08ea783c2ff1e0d448628091209f33102c7cc4973865e25ca4fcc25713f10c7e12b831e8c4f0374313407984be01e28a9c40522a5182617f86088ac718442b14dc18a0e3702845c403211545c61ff8096a22b100c88a4c15861a30528b7c0d11e251c6631787188adb183c2b6516d913e219c35988a09d63011c1ec8eb0a2d7092c045516988da04f42565167870a0a4a8b2c23900ed458e22e84c09e5b00ac796516187b23caa8afc46709f612a28aec03900b1456e2368143095d45660949010a2af04ec190816d020945560b784730276041a8a9c26f0129454629c85b2a29f11947db4eb180563ac28a6c793212a3bda8a5c5390ab1452613f8feea19b00a402383d921991fee21687faa28f148440e5145880212a2248c49107f1) (ReplayFast.packedGroup 6 0x17f42174a5f9c263e64712496b92d6381a398c4ef2309144e31984f508b108c60b784ff0385028e1198f5503f23e6c1638dd080bf017c04481250e61017e044851300be39cc02c8fd30262028c72f91610ba6396487c8e64814739cc02f8513021e3f4c02c80a304623ac42e98e6921f23a32118c2330ebe09f41d68eaf1d6214142e98e790386104481140a39ce63f4c2a6805901ea028c6ef8521045310b443c40a3821e0eb402f851300b2458428281c302b240fc709409d813a07da02fc08900be08a4051805921823b02051c08900b2043c8608d0114be2974098811917562d641d6846d02da05a40ee85050ba6070c3af8bc902b209f420880a2845301646df808900b23f4c6718a931522017c08781310232334c64383ad08da05a40b681dd0a0a174c3af9255038d0776118822905f105b60b683212375017e739805903ba017a760c12516dd077602c8b9321b636f202fc54d168a32ac36082211d820224002805f03b90d4e1a9810c9e3f3ed405a921b02b243c40604e738bb239ca765c04707b20f42739c5dd00b238aa731cfd31ad538d605c842e8427192c10982f89bd3038c467429585c20a526dfc747193134067e98bb895cb42fc1ef4add89ee3c7a14ac2df052904de09b8ad78cbe3c12552c43909d21a24511497997623e645df497199b644e4672489789ee3daa398c0591ae117ce33c84010b4d16362f9842a8a27016465d43e3882211940b1908c80b3002c02c808b04be1d1c6b343a99fb618f430781fc81fb0e340c6405981160164005858b04960f8c2c6901520323bdc3c983dd019a0a0c0779117059a0ea48bf85130a56179c30a80fd065a0dc2388c2bf058607da2c6c25d00161d1c6aa43e380b2002c44b87110e8e3ac46b48c8f00760f2c1f144af87b244120d0cfdb03f101663a3858d0e8e225c25780590116002c0d083e38ba635ca0d0c25f0a3a1534005926d204a06848358d688343359c6b48ed915562aa4140827d0cb215ec2ef82ab055a35d432d82251ad635b480b900b01da0b3489e831c80b3225c257851d0a9a162c07a83e3011221ac20c88890342068c02c885f00620ab476644af8e8e1cc20cfc19f0c7a184425748978e8e002c2ee8d6e8e63002c8608c8e8e231d1c1f146fd824a02322c6c00b16c10f8e7c1800b1aa90d363528f06854f19741cf834c84c31a1c79286ad0d5e223210dc13b037d002e2e9808b04c2002c2ef8e348017097c12e8261001615ec153906b230217747668f39006205ac2c685df1c161d7c10d83e3248e34dc9188e728b1b177c6f483cb1bb10a9e2bd826104fa177415383e30b1a10248a8458d8bbe385a1f1c5df1c5d0a9e00582610af63b640b582a7081a46542ef8d18854f432c2ef8e2884c3098400582a70082462480c8ef705021e4c0b88159233e0a648818fed07c61bf48a7858c8dfb09840058fed0082467c77b8281054e406455283e395ae2b6475542a78016098477b827d0532440c7f685dd0b1603d41538d010e22023408789710b2d0a9e12e8dbf1b720a962bd822484c3174c005889707c60a94153851d0b2e1974398865d05020a0c5728ae31c123f341d68261059a2b72153c5dd1c590a961f188970016177415291811e7205ac15382611eda400c28e857b0df90a9e351800b112e0f8c15291811e7205d434f8ecd0096002483590030a3a146c2ee8f55236608c47e68b070d120f7c4bc42a5a006147428d800b0bba0a941548e6301523db41534e6385563d52153c27d0af605ac0b880a71cc60a9c37e4e638af6089458342a7a2fe0eb47c291f5057e0b0432c8370854b0a0c140904d02ee13fc0049217054e08c415291b31f991bf673192311a55108608c8d4087c7097c12588970016177421086fd1c5a14741f187319d9a3ce40258ae515c63824850873087c71a8c140828315ca38545718b951c123f341d682cd15ba163c1f19081086a3b2c89c8e269d9705dc27f8ecb2426136256ec6590cb60de40a48e1e8dfb108412f8897001615ec37e851d24da196432d8add1d9a460479c803102d60f2c68692311c1d2b7613e822515ba383c8128b8e95bb413401883cb1bfe3834233814916fd1bf612f800b0bba1bf47668f39009605d456d8add1c0a3f34850c2310ebd1bf612f824b00161774140828315b62b747028fcd075a45fc166851b24da196432d83790292386a210c00b21963b640ac816b0842389c8a78d168843002c835827d2196097c12585dd0af6428428e926d0cb2196c1128e031c3214141fd923d029212b421086fd235942861128e22912f42842ee8de30e22165c046865d112e38224b8c65d0d4638241d689709bc7296c8014971855225c2680c57b2006148c28e8de324623402850d0a104ba435c6df8b73204a36d286bc25d214717746dd50a184ba002c865906b1b7e2a946dc4f6d8cba47d26dfc25d1b7d379e2728ddd88ba12126ebc5230b292a962bd8aa4854f41340bb84ff23020604004801700963d5414191dd03fa0be4153830d03891d7e1d6875e9a0f13a421c91f8954b09f41124aa38a4614746f44a5b8a4614746dd47118a4614746f3458d95462a9417c45338cb647d20c7c5330aed027630e871080b717e433d400b811617742ef807b04be341c0058e0b214614746ee8e010ba638242bd841124da0f9c32c845b21ae)) (q (ReplayFast.packedGroup 6 0xbf4140805e85fb0ff446b8155045e039c22383fb085a10541ff89f51daa44a42e886c50da627e44e14227927227ac4f689bf0aa2075417e822693f30ff41ff828f04ea1e4c0d78378938709ec4e1897491af08bc0738155088e0fec21684150bba173c4fa88d705320a3a4fac9e913ce112c4f749c393f227d246bc5db0b9e41e411787351fb6159420a8e4b0bba039c0aa844707f610b446b8e53123625064f48941096e24e44f589bf13e637944f849419416250450889c3141e12e46f2c1d50d4e3792729c3911eb1003e00b800f00e5235e074863d0bce1cd47ed83fb085a0ff41ff87930082466c0d781b504ea0cb41bb896911ae382c70084ef12f5392e11780e9082a0ff41fd83ff07d6018410482ab2416176c2e7857105260e141c883930386136c087842d1ca641dc72592a721223182725d0911c954a9e046824f04ae377a848c4e913d141de6ed8e431d8e3162729c9e909de138c6348e53206e37922b8d19b051908be20a815500ee0824155822f20ee15c42e782931fda1e4c0b8844711a141de20a8155045e41dc95382e3088e3fb48488076a54f18bc03b920b005601c40218f810c023ad2848c209045e0aac1455077882a01dc83b85d1226a234283bc22f082a01dc316c2ab1e7d08be1c283910389055602390f707b20f4410a822f082e170483b82ab0ac20a4c316838502a941de87b83d9082e1704117804707a201dc953862d8b82085431683eb20ee17d42fe8eab21221da20aac04707b201c401592c504960bbc16f8391071605540df52c78bfa1da2962d2c5045e43dc2e082a9051d278e35286ab13c54a9e2ee828e82ab0f6402383d107fa0fec1ff83eb00e20714006850909fe043422181550bd617e416b92a6a58b0fec21683d912e908be87b82150c5a0f6402383d11fda1e4c8cd8171088617f43008eab00ee08bc83b47158e2a4b0e28e852118394b06020828aa4170aac90552bf880a4a5a0d4c4eb0351458e271921a8b8f171c10a926e9fd310e427191628ce319c47f45245826a491295ec5110a594aee2398085217d4ae609f8f68a397463c0bf91250096472c79c508582de4212844c14521114ade308863ea56b05fc26d444589ee119c0c080831dee170c2de84d7088a41928efc31301e1444609f91108dc3010405745178422145c2a342cb8d66477a113c2cb0dc2089a959c55d0c72064c2f482e10a8916362f2858c84b309646f740cf819a033c05452b18d4a2192957c2611121494e1799252a55b034c07d8fbe8f7b119c3de519b9d9a0e4405446458c8a466c60446458252049462d42bb8c8a0aea955c42701aa02ea954c6110c794a9e33d8370a54b010417482e725470a3476652a1809a0f4a94fc67924792956110821f14a94a76110881ca52b09ac94a529b828a43828c8c13d23214a662c0840120c94a5e09c8ff8a52b0b0415f867902920dda949cacf049e2aea948c76315bd0e9630583a505954a3e571827f15154a3616182c52517019c0308026a51349dc1298ad2a50f00a42ff85ed05860afc13481ff03ee08e429552858052454a941c39b0e5d4a061268ad2a4ff03943ea527d85820afc426c84d10aa0ce4432527b8a4621aa7d4c0811f5149e612e8ade9f5300a47d4527785ce0b7417582e921013e6e1198f9aa4eb037c3f14fa985860b141df8fa8a24b11cc892519188da4642582cb05183149ce221904b8bf2412a937c5150a89405e80b91a905f10836106850f077a07ea92fc4031f67050481c846d001a041c085838d1f65495609f90e0a48f44fc5ac5223a27e2d3a90bd13f1691397e2008e5ea3e7119c8f942a7824e0b2412d82a6a42711cc0bf8106a40f196c93651f984ca04fc8b851958cc212328c2c5dd07bd45fe2919206a29719848f051178a221622882c42d0fc52886319843914411316204868909d210e426251039daa28ba87fc4eb0872287a87dc5a5095943c651b8ed511d9435e31990faa14301bc1708712932717e433e40bf824e02fa4b3c967123a07544c440bf859202fa068c0d1088d119662891f118c50a0614090ed05523bda140d103050230c44c98fed0bb20a0414c8c2b17ce103403f8465239230ba4c9cef704fa176414090a1132630aa850cc2f0af6177c1128c3294db14842ac4a6b94da29ac17c509998c618cc634508194ee29cc17c5023816a488a7cdc02b0e213e5e89f8bf69f0b14848a545f18be207324c9d09913252c163448c2095c3441c03b499397ce44fc5fe42818116092c2ec8f9b05321e4c0ac8ef7050201644c98ae104663e145828fb515412b864c9808b0bb23e6c77b8283050201647cb8adf15c23aaa4c9c08b049617647cd82991fda1e4c0ac8ef705060a0402c85050556264c7c28b09229e2a824c9c07915be2b847558764923f264c48f85531329406629081e082bb13ac0ae4f9b8bbe177402c85d91ae23e6c84c9015a27e34527cdce2b1c4a38cc27580e123093e5e02c80791c3a0eb4099821b1e3e34527c2c041233e406401587111d552c565898b1505f13e0e8d08e06843705ac10d467f8bd619fa624c6010bea31227b5c68911213b0606681889ccb0434083813b064d397e33c924c9cb319cc9264dd18cda3e5a116c143045936fe33e896b8bd2162203cc07912d5340618980ee99a704c408c8b4e975719648054a939dd6) (ReplayFast.packedGroup 6 0x36ec291881c958717ec2f6867d15e92a7653292d914ad22562e785ff0bda0b7454e85d30b9a17445788aef0c7622546fe4aa78e520284018874e953b0a5c2ff85cf05d24b7c7d485470bda0b742e685d1219218ec295928704822b0c0a2814b027e2a7496e8ada953b2b6c864810f043e2a9c5638f4f15392b0e14b82dd05d209042f6863b0bf60b9c1da867d15ea4b7410f92e725b22b0a943c5ed052e17ec17382dd250e0ed433e8ad325b22b9a57ac29705ba0b9c1da8b1125b22bd2973cb11043e2b3244ac6330a56147444a52df8b9a4b7c56f92e58ec629ca971c2e905ce0b74175851d14b14b8628e8adaa5bf174c56752dd9042207c2a7881c8d1b25544a589570d561a3296dc5cd14b923ae83c82e905ce0b741758a59043e293a42bc02d23b9214e20c88ea8663214c1988856a5b30e7493e52d78232348295ec59925794b5608c812519e54b4e1ee80f4904b1a9441252d1870a0ab41dd52cf985237cc1278db6a5930e2434e4f0d99ea3c32620c2571be523fe620865b187908ae015822a91ef23fc0e988f6982304745f44915922a094460851ab9be609446db46e1870e0e143704f7784ba3e7a4a4c2571c39242e964890a91ff23fc4c0848312f523de4a48943090623da77fc6a50e0933de236846901751cd639a8914845708ac48241179dfe045c5f9812d19ed045e08b8efe9a7300ac7aa8072921f0bd48d54117822e0484604490d964630ec1108c1291fb34e40998bf90c662fca1f9c3e907e6169a47dc8fb11fa243a47dc90d11f2153c47d490d8aa6155448649139bde3ddc70349078d621a9c48948f591ea241a966c54d0a8e24ea964ca130906287269fd2c910fd34e669c86331a7d15061f584da80a301442a052cb8d62382a51fc4030c6d24160e481fa91eb23d42a98904947b1aac3588a3e92231a944a848fd9222154447e4a3b947a28ec3538a2aa593120c43b420b809602a2103c20b040d1bc637882baa58b41d41ea5097805a424a46dc4e91ed51cb646d90828b93170c14644df87ea137c39685c9072613f434d448989de196c2444f058cb63c120edc5210442076a04fc07d07ce027c22d9096a583175c70352a789ee119c0bb9181006e1db4502900aa51b05844a042d383d20b4a103c207004d492e2b38a92a46f193c34c522989de121a8f4c43909d2114a75fc0831d7d3c7e08e8f1e888f3b640548049088d1c1e18a819e8cc7198c3835077a3be371483b8b7aa3bf477c722821d176d477e10f8221173546c66a18161190d469e1df83dea287133411e4d5f8bfa17dc23c43cd9abe0f346d24f4b9e963b321e6c51d0a42358206dc719004e0f3406d844681e7015407941d583aa36ea4dcc5df0bba064a334c6690b3619d48a1498789fe05dc0c08f39130e26e475a41a982c206a289bc6170d09447670590e3816a046c06050d9816a0464060504f87fe442a777c0b5209e486a551c0b5243600ec205904e937317e423782fd09b5261e26c84dd08e20bf2165c55503aa0b2a169c30b05a5260e5518e9a92331b449594917857e0c2c17c433b868e0cec4dc49159dde36c225ec9151306245c25e8990922b261c48a84b51231261e25b84b9130d26ee1998343067a26ea03cc0791849424617082f301e527e64fc9079843a41de1118dba93f32ea410f8b7692e725cc4fc49e38d5a278a338c4010ce109661278258a07706c48f45031842a46c2504d1a5234d189e3138a089f1f10447c74a1189f6284215dc37d0575404e1fd90d8a01f05e49144fe9801240e206ac0d5202516d620685b48b6f10342db4f5984d6438a0e5d1dd03953cb61fa90309e53193c1fc4eab8272424a02bd00f00ad394e87b80290ac212ba725c4071fd137961df85bd0b820fe41ea8469088528063198a0088b3038422c4a1188ce41b2507c0ab05123f32505c4fd1c0527e618f8e0693e3087484d49ed8a72207a218c5fd0861270e12592489283104481d49398bb2017a027c04f016e0f4406c8680879f0f3c5068fc8923707048ef81c292070fec1df86490bb6175433e48d78cb61984705473584ae48da209c15508260fec30ec42d10d118163c98041226d14be12b808c87df1d8c71c422f80161d8c6f8422784ae37c2101c5390af610242d9418f9f3231920aac18f055608bc03083fb085a039c20a815507d6080c1c883932336136c22389f5226a17441474203845e063c1f783e9251a0824755841507f610b4314862f13e9063e0aa8203031e00ac1fd822f085a039c20a83eb00e60104113828f0ba2447429783911e52111c4fa452f808a4b02113c18f00561054007820307fa05541fd822f085a0aa446b8f2d03ee187429585fd217227d2101c18f082a177492585cf051d063e11780e9082a05541fe83eb1c96080c11385db0b9e181431e852f1d46063a297c5fd0bee14ba302c5eb0bce14be85c82fd09ad089e1018fed1c9608bc073841502aa0ff41fd83ff1dbe03d4216855d00be089c75a85eb0a5e27ac52d893b1b763b1c72a455d885a24e217ec5c307261a6a113c3eb09ae27d435e8ed4840708bc0738155088e392c1fd842d01d210541fe83ff00aa0bf44fa86291272176c2e7855d0aca3f6c39a863d0dc625042f6860512360e440d781b51d56080c4f8890313a20d14113493981ea1c544f548d78bba177c76a42fd87fa)))) (q (q (q (ReplayFast.packedGroup 6 0x43b412285df0c760b9c2fd85d30d3617d415f893b08320aec11081d114ca272c4e386ab13910aee02980a104b6177412590dd25c217642f685ff0a5a0ba416e90ed048a177c31d82e70bf6174c34d85f5052e0b0415f8955125a24ac4a9895712960bfc34682bb06fa16bc35586f3124a1be415683a3126502862ee85d90bda17fc86e852d00a6092c17482dd21da09142ef863b05ce17ec2e9869b0bea29740508b0b162e088449d852112aa10644ab86ab129501961d686d280a7014c03285d915bd1c9e2fd85ed0bb2177c33e46d38bf617b416082bf06e20dbc0a4867a80cb014c2ee806525c2400a0eac55103a91b4616e85ed0c7624944ce89b5136e26cc356855316211586356887281434374564406590222b8a029c06500a61b44835406581422b3c02988110ac201920f6c28d1e71019616e82e90baa4a9412385ed0bae18ec0f680650bfe17b417482e705ba0bac29892cd15f2296475c8dba83db0ba417381ec8ac3014c40882e905ce158405085d507bd019603291dc8da30ba4173881105191b1649a895b0d521acc35a8a368143028456f41a59dee0f740aa841a814302849728ace8143014c04188110bfe17ec17482e705d60ffc952828d0b123b3479c8f4b0012424c07f81a50f1e02820d2c05305ce2044174828d1e723b34004909301fe17ec300847902ee13442648aa914a60ffc029841b05ce2044174828d1d9a00248498f3905ba025481d8acf05d61b141238adb0446204c40d81a501d61f52362c5ed05ba1804175856f085603c44704561851a3bda0f6c00925450286233818880a7014c56740658b421c42029c2e905ce204414985fb0bda0b7417580a100ca153494786c500a62c542eb869b0c76158458c405390220284032928f05d20b9c14981ed0142014c87b8ad48d8b2044032924915c507b629c884480a70284032854d00a60ba41738811052617ec2f682dd03da1b145488a470bae088c34d863b15320e94494877f124e106435589228d8b019402982e905ce204414986c504460e9440746c583da0284032854d05d20b9c40882930bf617b416e8a6114ba09fc2eb869b0c7629942b0c77f083209e642088470d5621220f6c0650a9a20440f682790ac2298497190028ac300cc75e872684f3022c53441ed80ca1534408858b00a60ba417382930bfe17b40f6852b10ad07b640881ed04f2147c5658dd31d7909e6408858b0a9a17b42ff852d11d64a3c49241eda4922a52050ca8b102217d42ea853715be2044571827f08224892032c0650bb62b6a032c06505d20b9c408829305ba07b42d685e10ac20f5c1da82790d8a298413f80a08d8b17b42fd867d1f461ca458c45ad8baa2b6a2b0c1ed0832019440885e107ae15bc13c856114ba3e8c589456194a60bac3008eb51f46234c393920304d22b2a13cca471c6e0b6a050ca5d14ca17ec2f682e705ba295c1da867d014107b640882e705d20a4c1d2883c80cb2b6c40883a505ce0ba414983dd1079014e40882e905ba1584029824721ee210c40882dd05d2014c123824100560b9c14985ed05860b140f6841900ca01b431f83a50d7e211c22887d883db09e4174805310220b9c14981ed074b4a3c56741ed85ba0ba412088110ac217b42d685e1074a25844d489a703da1d3a1d2c32f039e0afc36986c50d7a1b444cc899b135a26ac4d182fb074916b62eb8f230efd09e6408856105ba0ba4029824721ee0b9c14985ed04f2175c79185ad10862b3c947877f934e25844d485a10e9f153c4d245ad85ba09e42eb80530bda3c8c40882e90482158412390f7005610640328acf05ba0b9c1da85fb0d360ba4149928f0b5a1d3c3bf8b1915ee0e74792477f8a722bfc546843308222a9a3a7c7830f0a1d3a13cc8110ac20b741748053048e43dc120802b05ce0a4c2ff85ed0c020bac162882708320194295863f1d6a46cc13c81eb112a4a3c3c3878108961dfa44ac89915dd209e029881105ba0ba412082e70526225456781ed10224a3c41348959022014c16e82e9048e158487b8843112a2266579924915e1225644a92491511225617482e705ba0bac58a851d10d5210e57785ad961e2a3c7c88af880a720442b085fb0bda0b9c16e85690ae6176c2ea884300a62bcc58c85ad076a19f4394d2d915ed16b62d6872781162a0a2d6c02d04d246ca1e9c3ff222502861ce865d133d014e56788110ac215cc2ed805307a600c417482e705260b9c2fd869b251e211442485ad01422a2a029c8110ac215a42b985db0baa210c11c82e905ce0a4c17582c500a62b3c94787290e4e07ac413484385d20b7411f90f705ce17ec34d829305d622644218b1524f62b2a421c8431512148c44a4a8995223e4457d489995e62afc57885231087224c42185af113115862b085f4912b2a247c88ac49023173444a85cf0bda0ba416e881125b6174c2e882470c762c5c5858af1044618cc41048118ba622542e792df0ba22b0c1ff82dd05d2091c2ff85ed10222a74889852d157e2954574c51f10392a766fe85fb0bda0b9c16e82c1057e0ed433e8ae90cba0cc493e481185ba17b431d83ff05d2091c2fd82e7057e2bd488983b50cfa2a7411188211022204c41183410d66382a57ac5ff0bda23ac296851d10392b0e96f83ff0ba20b7417488950b9e091c2ff85ed15de2b0c88988eb0a5a) (ReplayFast.packedGroup 6 0x1e04092811919e61314336c3fb0a0a084e1ee841a834b1e04092811919e60694109437d843e3e120d2c50506fa0694262c5d516b10df62ea8c86842704c408c812519e61e0441383fb0a0a021c087837d077e0f148b08a4916ae292c5ac8b35102219b43c2867922ee020c20d804d1db241ac8598b4916fe48f42e685d7233605c410f846b005e44f434c8b5d19ee1b141d5821286fb04c408c812519e61e04413810f06fa2d4463f8d330f263fb433c85cd02b234bc2eb8b7f1a6a103469b845b09d242321bec125023233cc3c0837d16ae321491d87830f2617340ac85d71a9613146a6437d826204640928cf30f02209c1be8c8722ee17346418ff319110df6092811919e61e0409892a706fa350c7f98d4f0ba235442d7c63323d10df628292a7021e19e42e685d716fe48f4234846b227a110434c868b06fa35142d78d528d17152476f82171d990df629c868b16ba351c1be87928d1718cc5208a430d4e28ba1bec539087228a45128a1f144e1a9c34586310c6a11441be88e7036a277a413cb4f18fa381c8b085d51dee1e4c7f685cd0bae34a46958edf0dc608f47018d2d231a382a409c1191a251e0686087808f0b19e47ac83f516fd1e063c080530e4e049408c8cf30262043c3c28813104e4a9c421913925ad210e95385d3204a44e46a248278a0a015463e8c7b075a071c0e1926101e21b3c8bb805e9027204449c8c7a902315341fd850501064a9c3368d1b1a3a013476c906b02e237943dc8b7f095611a421786d70bd24b123dcc6790ce61782336c505254e15342e985df0cda34a469a8d371a5e1d941d6863309d21a2476a81c3146e05d434f466d8bb214140268a0920d6467c1d882a9038e0c3433687878016381a336c36f235a19b419647858e4e0fec092811919e614143c0878708361ee46918785001635223dcc5dd07ae34723c3c1190f021e143c3805f18f51e1e3938125023233cc07192a70f0e44e46a04787824a046467992a70bba176c96b8dfd087213a422a47858bb2175469147818f020b6a3c1c5d5254e35023c0c727024a046467980390f02038c78a8d128f031d8c1fd8505083617541eb8d328eff0464687474f946e28e435989e48e53026c02f4727823204cc687418d85c60b7c0c647118186022a0f0c2c9043a078237dc3e900220252215c61708551be609a866109160f942c746f588ba196c7fd40f9816a118c07c46f38c921ee236bc4d121a51b4e1c3818c8da3119c898468d8ee23ec4309c00905523b32287c473020d0f6e46b8a1c859f095c8014075808e0f6c03a422b84a237ba061c257018635c20e5ca87234a2ac206bc46f07f1030e061824f1aaa17342938d6f01ae3bcc5b040d78a4e35cc14b802b01ae437c37a8c8e81af35bc6b9851b07b235a428785391fca3c4422584191115030e129824f0496398c14b8d551ace035c5b086130cf2050c72f81cb058e038c16d80030185072e1bc81f906ee1b5c188868c81af359c33c85f30b0a2aac6aa8297005608ac30981431cbe035c2f582cf03960de41bb82350dae1a3619083ba81af397c0a183f515562aa47f191af01720c843408ef7083213dc06b818c8c274b54044422b9aaa08ac6b385f30b020a5c147828d0082466a300c4051f8d17fe8cd81888bdb00cc7e245af89d228822d6c45d1f560d14242452d805608e492d43cf8a7e0f3a24ec0cb01dd015e07180c703a2015a248c47b19ea0222241c02d01250ede24e8490874b06d438943a3862a18ea1c8c3891ecd0df60d184830df627fa187c39123a10bfe1b58f0285bb0d7c1db42d78c260c3c16b42c382964382160c0e30fc50aee24c842a83ef096c81040eb82663eaa050c0b52459019631980e50fd5014e16080a10b5a01940298adf04a22aea032c0650baa0bfa032c05301d60df4032805304960ba417382dd05860bac15f81f70ad20aec0ff41f780a6092c17482e705ba0b0c17582bf03ee0aee016908080cb0194029824b05d20b7412382ba86fb014c125802b0e2208e417fcadb0143019417482e70a9a0bfc16085cd0bea0a3457180a121ee3bdc56a8f9115150286029824b05fe019405092930582021c944854d05d20b7415f824703f2167c044810f23250bfe0328acf25220282075c25715bd02862a682e905ce0b7417580a101d64204029806504960ba416e90ed048e0aec55d42c180ca2b3a075c0a115763b8c53940a1814201940299281159d028605092772536153416e80a10bae0b9c2fd85cd0d360194029824b05d20a342fa81cf04820b0415f83bb06e2167c17f80eb07490bfe15f86d103a6075c49040eb8a9a02842e685f500ca0b7417481cf048217b42eb863b05ce0a3477b8a5525b9028656f806500a609445674065814229cc02985d924f2176456f85df0bb217ec2f682ff0cf60bfc2ec85dd00a6092c55d8f9b05760ad43938053049617642ef806505820afc1b784a10ba617ec2ee82dd0bda177c31d82e70d360bac0758a5315ce2aa406f82610fdd0bfe05085d90bba014c12582c1057e2aec15d82b506e229cc12f8ad2857717fc2f682bf0a5607e2050c5dd0bda177c2e980530496180417590ed21ba3aa400480a125c20aec6dd8acb159a293c8128ac5240e49b4624842f17562b1a15dc5dd15b61774029824b21ba028497085d90bda17fc29682e905ba)) (q (ReplayFast.packedGroup 6 0x1eac11dc3c10c2107f62b7913c83ab1e7400f86b50eb21ebc89a81fd03aa1ed4307823a83fb15bc3cd41d58a361dd401280111dfa150c0fe878903aa1eda11dc56d0aca08ea307c5a10c1d191e315864700a63c5a307c3c30c1e159429545698ad203d22bac57503f91e763ce801e8c23184421747bf85660ee22a1c3c3077e150a3d8c56f0e651ebe3d787cf0d5e1efa3d7c6b50d521f0a3c6c78d0f961adc3df42bb8c2e0aea148c39505211e7e2b987328f3b1acc3a4478d8d661ad43dd45438b7e150a3a1c2e11dc1186e31586471e2d08ee1e18025002241ec307853083b31e343ce86b30f3d007e11d87af0e86007c3d885d50476076430d8c730f8a17646fe461b8c3637f43e2ce2f0e861ebc75b8b968f632f2c7ae8dac8c3708ec30d85d91d35186e1df823b0f5e174c2ec89390d16186c74e423b847601640ec8c330ec637f23d7c3bf1c2d1ea612b8e328e871d0c3acc4190e651d0e3a183e908360f743ac871b87820efc3a4845108961c6c85c873a8df71bec5fc4743804a004400c80230d7d1bee89f8c0e8477076461941e1849602320ecc01f03b2078439783e9002202540499029223107860ec801f0df6099c1378dfd1c160e6c6ba41d9847607841f4801103b2025211dc01f03c20fa40089093012a446439741e183c208ec1e98e0a8477007c86e8dfd073608ec5b8801f077e47fc6c941e18476007c3a185dd1bfa1ea4705839b03c209546d641e19bfa0e6c6d68b711ac6148c0f047a98e8617746fe823b003e00443d487af1b5a2f2c3298e8f0296424a3d7d203172d1ea611d83bf1bb247fc5c247a78c3e0b623a1ce2f01ea1d0c3c5ca5b0f4d08ee11d8e0b2192052c15a423b803e35d4864801f21da08ec88c92831bf908ee876824b0022437481482b10032004411d832f00de441c71780f50f16174c3d4478b859214843c541d985661cba003c00703b11ea66f592491bd91e9e2908dea8eb7409463a474580f6022230dc5390e89007e00f87368c2b296c2c843f3828a424a07cc11b01f1007e1e08615003e10b449f810f0292128c217861b0c3e382c012801121560234125825f03fe0fcc6de461580221dc4216401f927e007c599810f085a04f45fc8131816a412200fc01f0a0a10b41e083bf003e13fc2208131002218548498c57241e31a230ac3c1077e007c27f8441002200640dd87a100e201bc3a9819d089e1ea200fc01f07d2106c1ee87590f4a18543d447598022006488d461587820efc228844b0ea642e43d0401f885a0fa420d83dd02620f0c1e083bf0dda315c637801f227a18542e68c750a8614e43db87c708a2112c3ad90b90f61185663783c307820efc6398eeb0a3a1ed43e2845108961d6485c87ae803f31bc542805307e20fa41e1801f094e19a4639851d0f4e0ca630a852a826304c415ac42d0e6d04c6098810f00220f0400c85051e56052415a8329015241340b881af00de067485243299272249c04642b582620524282801909460ad40d780a9126a24e449342b582620f04217861f0c36179c25181491c1604f42828087004a004400c832900de0ad449a824b03fe0fcc4b442b5856a249c49ac3f107d24942098c131127e24d2098c71f0262382c011807b22aa24fc1e083bf088204cc742920f1cd924fe1f883c1085a10bc30b8b7e926b0fc41f49126826304c438f493385c63c72496c5eb132524ae277921a9243110c95d8eb49133248409388988d931b241d1492988e24392493ce0b04a637f2492ce73198d248e9358f788e4f1c9c6088c369243361444c8135180922ce459845112fd24560948c369227186c54948eb8d661ab44af48e78d720a4244cc899024a04a462248999b0a300237fc47325690e1e1c383851e711b6e36d86fe8d97128436587c081970c5c065928b01e10b4e1b482d2837306e478542af86220abc1d9489586120d741d9488b88ce12b242bcf29127d212603d8bee908f0c241ae83b4899f133c8dc454784ca43b228bc5170a8e0f0c01348459dee08248a6482788c634823c1c24b21da1cd63c18735185d1e16489897304aa308a3c1c73512290fae1f5841a8f03148410f8f868eff14742cb45af8db2418c0e141558a0e44b203dc13300f61dfa08cc41b02aa3bda03dc1190f0201ec5a544c58a72287a0d2c1c324c21b3c078407b824a0464679866d024a046467981a50262043c3c284c50f06002c2d7916100f6209c902884388b62dfc32c926c904f34c468e8257249116be8b085af050216a403d851d1a5634c43dc92051027116c5bf4783821e04640928cf3034a1e1426291610b16026c02f8783104e14744094827859e348c7f98d1c8f0b45842c583fb0a0a3fb423386c7112e442c30b924b085e1a141e085f909b2135c0bc86b9127e1d042d7851d15ba34c22d7c51d19091316092811919e645840d2800b098a34346888d170b16021c2e880530b5e2a7c7f58735011516be64285af19151316092811919e645840d287631a3a3e6496b41a5824a04646798131021e069426291610f0a34cc56e8f991a851e168b085cd0f0a19e46948d2d1f2220462ec8dee8f0b14141fd8b7f09560fd4234842f0c3645ac2d347839a5e3e4469044c5898a049408c8cf30a0a1e040878cd316ae2d6433c917716fe48f45aa846b0bae17345ae913d0d322d6c27490d6898b) (ReplayFast.packedGroup 6 0x425490e920d0e2d12ee7c784bb12811ece6dd82c91cb908f611e84468dc341e43d941b98dc206e2389c127114906360c6871293331d8c6154993826a12324c8c1250252317a4c7c07b18be04745fb498ba46e1a6432883f8916722cc4bd4987a4a63b9a487c951064a02141fc445989e211623ccc1390f310aee83c82ba80331acc00c412b8256468a42fcec910bd1ba6174890e87831ba41e044b986c612e2333c08107fe1a742e885c30cce3ce23c2c58b0f0925be03e91c88cd3014c334490f85e6243a4b4d0cb130d258e0dd80768ac327f42b089d492b70e4c79c494d932225bc354898e925301ec626811d17d924466ff8df104a6309a483d12b094d227e0b991d490e317e476d90a490df13bc82a446f88de24a242fcefd1dba07e23a5c85f24e222220cdc19b0e9509867928261255e1adc44f4021801a00821dac3b5037d007e00f8d0090c73f5c85f4825a556009a3f9c29d0fe50fc68b683f12562218a411c823104a208242ac95b122225321cac395077d0cf6198833c909b21c443786a510e5212e3ff89070ff91d3e3a789e3146a1aa44f043418c5e466219ece0b066f09848b64335866a0cdc858433590960cf442a4331909a0cc419a8341109525867eb8106867725844b1833b137a0cdc4e64961872e26ec4b149538252121a4a8c657064d253e5e3821f1bf924d649a893080a30bcc2218050927f0e548334935929e1aa44a845ff8bfe02a2493cfb517e524760ad816119fd22d617083b2913b04d47d5489784b2370c1298dcc90af0964045484589ca3f0a3d9c7b316591f3e16489be8483414c5f84205880204f41024207840e0902062c21f049a0b2480c40078592001c06247cb826a2b5a3e3c3b910091f1607087d48f87138c2d647bfa2fa1efa022c2f305c2011405d864a8f7f357c23c85eb0a611ece3d9821f163d1ef607187d48f7727e46f747b7885202ea3dac63321e91ece83c890c8f6313cc90d47af84ae2e1a3d5c7ab170d1eb602c8b928f57094c5c447a5826638723d0cfe307f104ae096812b1cc115c62b88ecc8e930a7c42e45f384d617ca31ac65f1c0d18c609d83230211145e2c287488423084428b4441884a110211bc6350c6208da283c5071cbd1e7e83f8d088f3b11ac1fc479ba2722f723ccc771001a100c845820588da08123c6c1410806120a3c4ce351ffd0b5616f82d48eeb436c6e4475d8de61b1a3acc297065e0e6c1dc892e8eaf197471047559c8e3b8c6e2475386862cf2049c029080a454c0a8809282c7058c81f475182723f823a6c251049a381a3a4c47107f11cfe1dc873710b11cf67fe8b948e770a0465a45198a323dea39bc7211bfa0e7c6f747338806020436442af8dc20aba397c0d502191cae2c483f88e470b24063472187363dca008c01110ad032e00880ca8de7004437943b780220eda38fc0111f711276008849c840f0044103471b80223afa06dc01101b51b9e00890008d9b004494c46cb80223f72324c0110c911b2600890648c97004432546bf80223aea34ec0110e41079600881e487f300441fc41eb802207aa013c011004d199e1ca84d3077d143e12b8d6486a711cc1a9850e8cc711a423590e5230d191e3888d648c431c446ab461ba1d62b82195c6570655180e13290a68adb119c82d4551a3fe35a2251d1ed1f4d11264eb89d50896274a1f8c6a90d5a22721f4c4351d950f0e2369144878300441c792990dd5085e13b88b4842300441088217004d0efe0088f671e521a7215fc07b01190aee5e2821f170508660228218856b262c4c48551123908ae041828e83ab096c1154025a2b229f200fc2e31e89006630383030cc61882008c7370576112439782b503aa0044251873680230ad40ea83f107d21c7c25486170032007c3398667004a1cac19f8053002100960ea82b50cce19bc33983c307820afc30182e52305006600c873e804709546b8401988921cbc0ea86af0c8e1d42008c0250046004400c86bf03aa0fc41e183c10c36180c3a8876b077e380a224c1d50d9a075402987370c2e186c3a884490eb21cfa15dc1d507820aea25cc6cd0f7d112600f81d50d561d243d8856c877f112425c41d5877e004400c81d500de01cc364856f22461cda364c7490d920efc0ea80250046004400c86bf00de1cf4225873a8d930efc008801903aa106403946bd8a42148c72a41d58e9a07542ed91a70e65112625984b508921cea25cc4b90e450efe3a681d5077e1064281842d0f310efe0ea83e908361b2436586bd077d1b2e3658ea50ea61e8422687a48d971b9c36587ad08a21eca373c7570eba112c3aa43bf87e20f041df84410daf3ad406c84da8d930fa420d879f0d9111261e083bf01b21122368c05507bd1b2e227844d0f751af635e802500220064011871b0d7d1b2603691a68d770fd437341198232437a2e4c3930b911816140884482ab05240aa40d78782035a27cc4f90da10d0e1408b888233181408c433b86860cea308c36d0d950b760d882dc874b0c4c1d2460f87f6225a2b6c60d0d91159621286d687130e2435d41d58cb207522a1c3ed1e59097e27c87bc83b3097c04541d5803e07543ac80250022006401187490d621afa0eac1d903aa1cba1c1c38306120d3c1da423b899a06220ecc19904761e620eac01f072e07540ec81d5003e10643c641d583aa))) (q (q (ReplayFast.packedGroup 6 0xa5c029875d15a9028e05183050d0e2f7c61d8fa316591a1e5e98c230bda2c822abd0c116450c16051830517be30ec8b084579f223142182cbd322c20a5687c8c268147028c14a8bdf21822cb214ac2951636038c8128bd90bb2177c5f08be30a3a18cc16d80310aae3f9c22b42958bbe14142ec85a90d0e0c141d681490eca49840788317052a1d7a343c5df0a0a176496180f5060a0eb43b280dd1daa1d2c7ce8b3281470a5c8b080a317b22f7c204853915be2f842bd85b10d0e177c5668ae6814745845879161052e2b7c6178843082201f428283fb0af614742c883e70496116c2c7865916fe129c08789130145210e8b08843161f31447cc8add18c5210e8b0829715be45849618843161743e46294843882201f451d88431bc6052412d90f9188528ee87c8c16908715ec42183e693872edc51d8ee31dca270c5dc4a3b976e2dec8218a1b177218cc2eb8bbc9437087c290855a942349241258ee520ee0172412c3ff010200a402383d9252e20921a5d0dd06961f245b48c951b2e436c6ad47c9a1ba177c2ec87c91d0e2edc6dd857b14b616441258057021e45c23e4d0dd085a03d486e87c901c6286c924824b22e2051429a8a109437377c74785210c66237c76a8a1a9423038c28e924913d6237c50e84191daa0d1c50992cb14351f2686e8b7b17724924125825b22e205145d3434b805243b415884ae868f0d1c1a58a4a8f330f6475885d90ab91dd62ec85df21ba422c07a83cd0eea36946c38da9150636ea3bac0ed21ba422c3cc877501c6106446a47998bbe4374845808107f61dd407188df227a1bcc4778aab0c664474679477596de2d940fb8b5e8ebb02041fd85a922c21dc47d881470a0a002401683410d9e1d7416186710bae1e1c2d085a51bde262c6fe84ab227a212c3ba87990236348a3ccc6330a4228ea3bac11b19f51d761258de31caa33243ba8ba08d9f14140a38fb101020fec84590590bbe1e6415981c70386498407886cf0eba28423c3c08508da19a48b44305985e104403e850507f615ec924851d07ce49b422d8659060a2dfc8b4810f0f0e038c79d8bea8f0f0d1c5254305966619743c340a58822029418281590d0e1f2257fc29109ad2be6771837d1aa92bde29091ce95eb1bb43b8802d17012bc656f85d9198643e47224adf95be2bc42ec8af31aed2bc66138adf95e2176456f8af31af92b7e2ec8adf15e710043768fb1028e14141ef83eb21f52bc62ec8c3b21f22f52577c6891bf92b9e87c8ff317b92b8e5ed8c5b21f23132569cae31aee2b4c71f4ae3a116437456a8d83079a36446ac857b04b6164256bcad715c635f472a87711f6200b41258de295c7422c86e8ad51b0e36ec6d28ae184b6378a56bcad715b62b7e87c8c9095b71bb47d8824b249240945d04ad7a116437456a8ad721f2326256bd249204a092c8768b5f04b62d9256ac6ed07be3caa561cac318552b4e4e18fb0959f088402e4acd89ee0fec233803709ae05cc7898eb5148624b48054acba2b23182564d2d105c2459a0e6c1cd004d2b1e0998d78958b3b1c6b24aab88062aaa4ebcdef13ae37f2555c46d15552b0e3448c328db7096c2cb41df81c2077a114c0f514b608a221dc6db08752afe32d91e0957744fc6914ab1a27e33ea555c14109592aa63198458846f08dc842816f14520e3c06a84dc954f010405481831d9a3cfc850828c953f33ec0ae8dc6953b18cc6454a999752147c5bb4717a5561c5a54acfcf200d2a4e23983f89523171c1fc4a0d997209fc716453f8a7e3eb45068442951f15e47ab4a8da2e62d22523cfd3166119c6200808108ce0fe42c18517028e13ec33886bb0ed6291a545c07f16952a265ac8f1f17712a1e1648127018d2a165a5913f16c12a0e32e8a828f0f1e1c5924a8384b6499a534c4050102145c0bf92b9224a407479c4a65a27e2d32530c0e32281297681a85fe94b3296c2cb4a57a27e353a52ac28320e1294e89c8c54949f44e45f6456d821e47da12fc403028e1b1c50884fb08ce02043b586f30ada097a525c0e3018d292621689ea8adb100c04086c90b0e051c50884fb0d8e150c379843d0ad9291e21e8542948705248af4a4199563ff46b045c58b8a0f5251cc15b1a2d28de17991d68e3b01ec38e4a3581c61f82514c16f2375289e3448c6e944b0e2c32b472788f61c9a510d2d7187127f6097812319e527e62b289a9a43a0f52083c719088611d4083490f875a26a232ac17f1db10abe32a82ae86df0dbc18681c68caf0c9c32a890e855f195c1fc41b980820abc0dc806e93cb1984291848b07ca16524f1d02b0125277e0a484670d8e13ec3b58dd0808b0bd402249d78cba197c72349d39bde0c7c8d049cd8b3a0fe24e5c2531edd272620f84a6938f009c2fe81cc937f1d8c73449bd84fe30c2386c70d12e630ba4ddc253054526de13f8e1488573b547ed8edd1d9242da02dc42b0c2e016a4dac27f1c3d26ce18f808a935b241c0fc49ab87560e9c17c482587a243f441249a982de10de09d81c2846f1404233816f210a035426c416788c634420b2c4bf02ce059421b8236934f01ec2434927924e316a4d2c13f1bdd25be7cc8df08cdf0504236840320ba19bc256478981c21f4a03ac23900e919be3378788884f1094213810a897712ec4b7499f94b620724cec0e3133703845b748a5809a) (ReplayFast.packedGroup 6 0x7de2018029012a092c81c8603041a36ec71581f71c0908369249014817f49246de40759852028c05f8bd3218201d459040db9642309c8128c2c80eb2f4c06d85d501b60a4487b853d005601d476583dd041a0fec0c885a9046609fc11587690bf211a4147858907f202147c58456845714dc1fd822b04fe104436485790b650a4606d83dd041a0a4411942958a063962148c2951f220a4214ac27f032216a427b85db1d5e315c1d084f513aa2b244d14233841a308a06dcbd3041a00ac0c885a904663b2c87b83bd051e0a5406d808503163e2c13f84578ece05842e3429587b2404a115c5a9031608ac13f877a8467083414a82328523314c1488c4e8467115c61d420d8bb216a42ee8eb1046600ac2328bdf17c22f6429c857b0812492412582030b62083413e82b70bbe3b5c5f184f50c661a2451784f717b911962ee846509b230b2232ceb1052a119226cc02b0bbe10ac27b8eb121f2314c62b851d09ea18cc50b8913145502fe05180bf09b1171e0ad8bf089b32f4c265cffd164107461c7872e817f028c05f8bd303a2175461184cb04fe104487b8537244a30ba265cc2303a20f748098f91251a313a0e8cbd309b2074461685a9099609fc2e3821f184e43dc29b8a6c8b8f0fec0c88c1721ee0f64070913f17ca021423690bf24de171c8ec88c0899730d40708ecb086a115427a85d71bf9074626c84cb21ee0f6429b81d11b7630ec8218c6a83a310440e8827f15ee489460e41d181ea30f460986bd01c215ec46a81d1182a27aa265cc35182e410c62940bf8146132c2ee8bd10b521dd405f8bd88eeb2f7c87b83d90bbe4acc2ec92c317c603d450040bf81c22f7c1fd85a907962b9c7f2913f0006119c27b8435179e02fc2ef81f3249a2f5a3aec4f71115186e9638ea08ab33b2c87b83d921fa404c06d44cb8bba13642ec80f50e2a0fec6138ecb07b2177c20d84cb20262b0c50144d9a1f230b20e8c591138207442ac43a9a1f231aa1a0ca3b1b75077e12d81de814702946b580a3014a13643ae8cb50682186c01690970bb6394c1ee82391e4e4594827800f12c603441d4842d13e90d061a0861b9be63e8c5c6434187ba43240a2861b209e0ffc94b8e530bb61dd421687870f36175469d83411d1d1e6e7cc90431c711e1e3e78e028eeb37143ba8fa316f51dd61ff83dd252e413c6e28ddb229233f23aec5dd01451b3e2ea8c5c89b330a4052c0a3014a2ff426c86ce8de713dc30786f3111513666478e530bba176c2ea827909b244543ae8fa316dd1d767d18b7116ca008c7b644d99f461362367cbfd0bba1b3c64747558c1e222c30b868503e51b3e36790130eaa1b3c80990c921da40b4087824b19e617543ae916501ba3cea3aec75d0eea058c6c890431ab11dd66d090211ab91d766bb81631af51d563aa8fa31aee3e646bd475596ce3e645b546cf87ba2d847d18d6489b32d7c5b7904316c504c613f8c22814b028c33680a50baa16a40a381310ce2425c36784d90eaa1d7492b904312e11d76660913919891d5659b8b3b20862d1226cc4d91f4616a40a381311f62092c33890970eba1d544bc475d96fa3e645bc44d98b52051c09886cf1f62092c33890970eba13623afd05706b62aaa3aecdf90eab104403e857b1bae196440983e689b3371c7cc8dc289772e647cc8b9c868313a41f14291882212ea052c0a5014507ce57f84d8826319c423385db0baa0a4456640a58cda16a42ee8671014a04c45ec80e30f3619c423381f30bb6175460d8acd0522043c0604131826202943388fa318723e6461a4131814a19c42d4846703e6176c2ea8acd0522043c0988bed1f222fa2052c67116362c8c13f83410ce22c9c01d85d5014a2cba3a5c1490cf22dfa338c3d71e550a462828b7f05220e240e1434b81c6438a1a0cb271f322caa102d16920be19d421784230409063e0c78c5283e713ec233813d02d205bc48d40a3814635ac05181f31852386c1a0842d069619c43a58cc301c6088c3f18987102d1d2e33880330bda19c421680e30fc628449298ee70eaa477c40b467193862e6a1a0c7c906822ebc66a85ed1c710d061a08f91204a2cfa1a0d025173507ce0518e1b03e643b42d48825014610b41a0867119aa38e413f8687851e20fa338c24b014619c47c88cb48ce3028c57892491c8d0d0684790ed0496492470e41f3814607cc19ec3d90c3907ce57180a3814607cc19e8c9721822db219ec1f317fa1dd46478279060b17b45b04279a1822d8a0f9cbfd205a33cc86681f31b1e325c0b18add1b3d07ce5fe90cd03e62b7c57c8d6883e743340f990ed049609e41828f9124923262182d2491b2109e68668ad71aed07ce8668297211e2b5c56940a38146051c84b86ed060a090c7d8824b010214141fd85a903e636ec19e834100a6378c34386710bae16944c584ab051e283489e880f04f241e44a74687978627c46754341828e425c3768af307be03d440a886b20f2296c5e1433d860a014c3ae8af315ae38f20f9c147212e1bb418282431f62092c3b88009010214141fd85a90d0e378c3a5834100a607cc33882c30f0e175c2d2898b16fe12ac234832b085e44f42f4861f067a1d0c2a283d50ed215940e041f38496378c0f9909f103a1b04290909b17011d2e0a390970dda2bcc1ef909f10291a1e18280530eba2bcc56d8ad2860b)) (q (ReplayFast.packedGroup 6 0x1a1a0b2c27f00ea0d04821823108ba138c7cc816518d6314487b85370bae289c2db4165882201f410f8521057a0f9c57b8a1b0afa15fc312853b0b560594261423198c608c487b853715ed0d0613f8c1908ba171c1a090f70a6e175c58285b68b8f104403e91c91839075e0eb81f79b62171c6fb41d78b52075c6f981f707fa1d9c87b83d90bae106c21689191bfa431c6fb476792de1ace72690f91c7507de35980f50f0e07da359c0eb1b8d075e208807d00ea30e422e84e307ce3e642bd8c35187a3b2c21a85d715de12fa0cac19503ae1acc3b38fa31d8e2dca3b3cfa3163e410c2ea8b2e8d6709fc27f862187ba106c209883c83af065402b811509fe176c2ea8dfd03ae1884336c4ef223d18866e28e4704ba40820ebc075182623fc61e857b0a46163a0cac057022a06540eb83a987523b1c7e9866c87530ea44f89043165a2cbc50d86330bae2cca1d4cdbb0bda2c7a0ebc1d706bf3b1c7c88fd3085a375412cc3d910d1075e03a81d709fe09641fe841b07b2175c1af8c5118de42bc277921b086a420c5f9435f8f02188212cc1d701ea410c38a83a918a60f6452441d79b761d9c51d419580ae04540ca81d3a1822e1a0cac4ff0eea36c43bd819507fa175c2168dfd09de04cc48481d7142602340e9825883af1e8c2cc83f908b6121a0e9c1d303ae250c4e28edd06d60d7c50b8a190d66276a0cacdb10ef603d40ca878787b210b435e89ea832b10440ca8e550d7a15ec12e84808ef7391429090f91c720f64885842d07fa03d44f54775987643e461a876787b2442c1fe855c8ea709447d7470b89de37f2336cdc507ee2dea31bcb9b0ec62ee202bc93900ad188687c8c568c073e845fc447d9656409462740578bb2015a1d6cf9918ad08c687c8c4e80af045403a847d00ae1774208807d18d615ec90a83e7188e45cc22e83ad17e6318c09d823083a3420c0e884da8ab31c5443c405780ea11f42ac842d00ae436c59740578a9a03d4208807d0af6147c4f585df0832284c6f183e709de11fc02b8b328ab3153487c8c2709b30f642ae447d8bb2428c60e857b082201f42a6842d01ea157428e84190b1e0f9c23e8a12877b196c6ee41f3879a07cc7638d7f04ba378a0fbc1951c9a3e6471e4195a4c60ef208ad0c108f602940ca81f7022a2e1c3b182cf8baa2e4a0fbc47b014a04540ca866d158a35520f9cd57059e35820cac5dd022b065408a81f303ed0fde83c909a83e7430423d80a5032a04540f983f716c2090c2d4850510ae05248bb8e5f00f6136413f821f051e23ca26cc07b173a1c2c5a643f796ea2d7c13f850507ee45dc72f8b7d1fde2d221fbcb7713760e742eb8b8483e707cc2f68db124c637e20f9c1f324c62e4a0f9cb750ec62e020cac47b014a04540ca81f308f62b1405241f38b5245841fb860307f6141471e90ad1bde05247cc90af1c9a10d423384f903e61b1a1fbcec710ae05241fd85050b52498c1de8679253e45dc72f85d716fe44f46fe83f7131601ec42543bda1f238fa0cacdbb032a45843104195877a43e46e1411588f624e40524091814601d408a855921820a440c880ed0ea616a45c384d9051e09fc0a080e1114625040ac8195237a1a0445f800d06a2024226cc19101da18dc0a084d917111d4e86080e10b522dd4147827f0fb10e161c288b48ab3026408a85dd0ab11c4e070891d0fa518de20182d90c32187c8e044d981c21c4a08ac0991ca60f74864902d0bba404c0a585d50322061c08a84d90c6e46c4403463782b6201a26cc2a1251a380a150c27f1e1d045626c8a9f1b85026608a82a119720a8451f86371dc61d4c88a802d197615ec762824b0132095489f8c7c8ea744546f78b3b068e33247fb8141227e31ea1a3c51d24920d1c9364637a1da3b8c125924919750a8615090dd0c6e07da397c15b128118de15090dd222a00b42d48637028202647fb824b051e0644076875304fe3e8c924899b0e5e381a3a9d2491bf11cbe09388a28c6f43742acc4571f4644fc5a54457a27e43045a642a1805a100c04085a90c6e43b48168ee30ab2092c15084568c073e4470842a185423e44924913f1a650a8689f92491a49045608a82a11972180c1218c9f0e5e087c0c880ed0f891cbe64f81910c06090c59d80e50442148407688b1046603d41618dee8c0732e401480810b5243242ac814b193e13641be8233199913661198dee8543045415084d903ef07dc6fb44d98322090c2d484d90c0609fc10f80ed051e038445746039ffa2e1a26cc4d91b61171e86d8b868a7b088457444d99f462dca232c25524910a8608a80810b5200a4876902d0ab2092c150845795763e444a0815b1a610a8622b91cd04fe087c150445795620ef67c88db48467038454341f79f462e4208ac5d903ee08cc8458291077a2d0c6688c8501ca04521dec233193e03d4360908b032203b414883bd01ca088445888d50bbe06744778633153a382c08ac1151e750ef65a28ae10ea508ce20180291ff240e404a824b021e378c8198c86845703843f441f783ee0a44845819101da08ac1194291a116497a115c0f5045638ac5c880e514b61fa2115c22b1ffa491a115c2910456488c15385df172d0a4628f883304b6488c07287e88467422c0c880ed08063ecc07a8191242e03943f48a5b148108ae072822105621f52106c0e111a9) (ReplayFast.packedGroup 6 0x3eac701857f1f76118c67f90dd0ede34820b6c1d302da063c7d18b92831f074c6fc872903a630ba0b6c16d1fa6063a023c02b0a5a011a0c7c1d30322026c02b803318ca063c29681d8831f074c01981910136015c01585a9008e12020b6c18f03a6064404d8057006616a405183db07c609fc7c884c307ba14b47568f27137e2bec57e8f631fde3e04703816d1a65130e01580471c250f8e72391611f3238fa1edc0331c9e3a048b08f911ce1063e0e981910136015c0198eb100be063a0eccf9918a5074e019807d0af607641ed81d307c6407c1f3c7631be90f8e0ec83db03a615ec019807d203e2cac7d18c3883a7064404d80a30ec6074a1edc57b0322026c03e800b0146407c0058033185507660c8809b00ae00cc01583e703b20f6c1ee847b0c390f6e2bd807d0b52011c80f859307b507661f381910136015c01980a30986176c1ee852d22ca3ab479380dd00a61d8c6fe81d909d20f8c4d98f991c722bac68e816d1f0107667218aed03b23e04701816d21b23482261c09b0322028c1f38057005600cc2d480470b26026c0c880a30ec63e642618e3c8b271d8c35943e78af6064404d8057006601f4758800b0bba028c80f83db989e43e463143ab828a07ee132917082df0f748b2404787b2011c76590f7095e186c03840db8a46096c2ca40338322026c2d481fb01b6021c051847b006613fc82785d91dc6175c85985d502de09fc14783ab085a2e5c27789ae875741e4407416f8136064406d8087014600cc2ec929b1bde175c6fe865f09de264a019c09b0322036c04380a308f607ec0b480331f4605bc5ac8a890756486c70384ef075e2f2a0b7c4110af6410c0b783d3151905be1d4876f169d00ce06d81fb02d20ffc04d8191010e028c0b78033028a025c1328df88067381c1d58033014234942ee90dd01c635245678d02875703e45ac416f81b60ffc04d8191010e028c0b783d3028a025c12582651bc6176c2998dfc82df15ec06d809b0322021c051847b085a07ec0b4841100fa0f9c23183ab02de37ba1d5c47b0bba43742ef80f5046314d41d5416f8cc2485437c85930a3a092c77290a319f505a627f816f08e604e40b4891a81b7064404d80db1fa608c47d183db0462064404d80db03f6168c8bb8b8c8b473d8c5c443db8322026c06d823103f643043b18b928463026c0c880db03f624e40e941fb8322026c2d481fb0dda0f6c14b827f04610f6e04d819103f6021c051802907b63b8c8748ea909fe433c755904f21ba092c1ee8def02ca03e4330877f1a450f6e04d819103f6021c05180290dda3aa427f90cf07e6413c21683dd07b637bc2d181650bae16947b28dfc8b4737bc2bd8a5b0cc2163a1edc191013607ec82783dd0dda10b401483f309fe433c04380a30bb2177c96985350756384c87c8e2a8757296c1ed41b986c206e2003c135000d0dbe1d5836e8aff096c4f2442b805610aa2bec407207911161fd84448aaf0a5c386453b85c21ba226dc3fd0e3511fe1fe86e6849315ec618423783221d620ffc5a30cd107ee06d80c903f609fc27f8621052e09fc2d481ef03fe11ec21684ff082201f42d4883f10ee490443d80891a7e11fc50283e70b5622020ffc5a9052e07fc0f7c4ff0056011c25783d91d9643dc8c4841b07d610fc1fe85e1224217d40f741ff9f221d8c27f85a903fe175c0e882371252022211bd1771ec637fa0ffce69046e1d120fdc0db019207ec124847b03fd092611c802b0b5213fc2ee83dd0bb612bc795916503a2037486c8d1e83f7014c064802b01b616a40fd84ff1272092449c84ff0b52136c0b285d703a21e7a26dcdf70987492487c82268493011c12441fb81b603240fd91611d6237ca0fdc939068207ec8bb84c321f237da261cdef122246820fdc1fb02c90d0672290f91c7107ee2d483fb0bc213e44e941659c7e43e472a40db8192036c0b2827f00ea11ec27f81fb07ba106c209842d134107ee2d481fb068217d487b41fb852e13fc03a85a9051e07ec0b784732106074426d80d522421a4473241fb89fe09fc23d842d03f626bc27785d7186507ee0fd83a909032c2c63543a988220d7e2bd917283f72fcc87c8bec81b707ec1af80db184613fc1d4816f08e6420c26d843f1236043c09d8f93021a02c48248b208753176461780750af6104403e83e708c62fcc28e92070bbe180a06dc0db06bf17742ab41fb80a603240fd83418a5a011c01585a909fe3ac4124c3d91d9643dc257918922160fac21f81ef07fa44842f041fb80ea11ec0fd81ff89fe17742ed866d1bf907ee61180750bb213fc616841121f2314c2bd851d22e61be45f6890f188507ce277874e83af07ec7e881fe83a305bc23981d0832b11dc31840c980ae032408a85dd0c8d045602b8bfc8193015c0648195022a17645624195822a1c442ec8d56822b017c0f940c980ae04545fd8c0921f2300c06490db1639032660490f70a6e1e6457b8bfe80af045402b80c904fe16a411841659f462c82064c11500ae06540b2854d0822308c6f981d7019217542088df90af60974291848081932dd45608abd0191075e0b28c231be610442ed8dfd09de075c1248ecb0baa10d415e845d0d1212fa15ecf771c9d09264b78df483af176c6fe83dd0b52371c3448f991b863b2c124842d13e505960eb83a903ae0d7c0b24231885a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x26c2d4803300ea0244098842d008609fc1ff9113219a015c147801902da43e44d083dd0ede361a0b6c76f1b0504c601980191ae200cc02b8019012201d486490ed04e604fc1d48cf281230064860816c80eb0064019804317fa00640198710808700cc00c80571ac9006604d80430032024404383db052601d2048c01901360d0203ac0190086015c04d874700ea0f6c6f9401984d20244021858b2182015c0198b87219a3b8c6f88db100760f2c00c40d188f604b448a409188f610b404885a900ae026c343409180ae406c098407d8542210427e87368087015c2d4809b00fa09fc06883ad010e0c9423d8099012200b488a8e070736104411c828f21920f74039883b22ca010c7534411a18201f406883ad064a11ec043809b012202043978b59251a12045df43ad81360c9423d83418e8e01d2150c841107613f41dc40d180fa09fc02b80330b52026c0688087064a11ec04c8091222a0a841a0902d07ba404c14781871c060584401434180fa034404d832508f60a84860808701224454016913f20722d3a192c07d052709fc02b80330b52026c21680e10525034603e809b01a211ec3b1807481a301f413f90c100ae104404d832500ea3e440688636864b01f4134c27f00ae00cc2d4809b0759059607690b481a326fc912853721ed01f6860805700fa03445d08165205a476a0b2c05700fa03448608ba1219200cc72384f10962349409f90cd23c205942ed89d681a301f40438057031600cc04d826908f60264048802d222a37bc1a090cd219240b41ee823920264594756800f01a2010c24e85db1d4e0b7c18d830d0e6e0c9422484a106610d0603e826900ae11ec043809b0122062c8608341173a2994240c4f7222a100c0a0845f8cde1bca1a0c05708f6021c04d8091222a37bc09381a884d301f48608057006609a45cd90cd21da43241a0824b227e347c2ed813f13ae47d2134c12909e2015c8e3807d085a43040198fab08be11848768269229637ba230c4f107fe2e745a680ed222203846f788dd0cc213f429a88e288bf015c2bd84f1238e430401980c90877432408a8def027e3422064c42d169a03b45ba80e10a4622a409f80c887c73b6c218858880fb026c03e847b00ea049403e809b08f6022403a407d80ae00cc04d842d07c601d4070807d0b5209f41be43e380ae406c6f943db9dc602421d6c0e106fb11ec2168293907e07543f141d9825206a20ead1d905260bbc79840c99bde0754330859480af015c3a390c100ae39cc02b80870136032401981d91d622d820ecc03321f235a20c7c2c91495015e02b80e31f3a015a059c7e108321f9a02bc0b300ae43740c785d9165d063e04d805721ba01d40c784f1006602cc076847b085a038446e81291f562cac27e8abf166502ce2ee85d900ae3ac486e848100ae43740ec818f013601d40e78129013601d47d584f101c247848f784871e86031c32d845f01661164783860921f210ea0ecc5dd0136015c86e8075031e13c4758914b0901063e02b90dd00662ff208ac4f12295015e2ee8056817f282c705401982520384278848723c2031c23082c908b200640d6405780ae045405f85d9006603b423d842d01ea05b427881d906fa2f0c070818e86fb1484509841913d5076607a80e11702063e52d88de82db00cc5b040bf806643342a3908f21da4324125810f02da13c405f848d1c56198470240bf82da02fc6f182331c0d05b601983cd1ade00cc80190f91b21045602b80330136028c048842d022a03b45db8b7b01c21484119913f11be2e9c5a9925501e904562a3908f21da4324125810f01c2387492487b3018d015e2ec809b00ea11ec21680c909e203d438a8a1308321572019c0331fa6015a03ec131107d00ce860807d022a3b8c08a807d0066026c0c78b2100ae138c23d809b085a01f41fe816d006616a4023828f02621df44d7850913160eb434489b0831f16a459580470baa313c5738c62822b05b402b807d0322026c08a929b031e07641be813908f610b42d4809b051e2e1c5c4827f026a24021bec18f03b2026c03e8191022a015c94d8b89046303e45a541d98136064408a90c9021e3eac02b418f80662e3c2d4816d01360a3c0c881150066015c23d81d9085a37d413f818f07ba26820c7cdb91c1e0df47114057a182063c02b8b8c831f4304282816d00ae064404d80a300fa0224045807b1cbe1eaa02bc5a900fa064404d80a3010e015c2ec85d50066011c0c783411f2238320c7c5a900fa064404d80a3010e015c2ec818f0066011c282823104fe3e44147884109d2385c0438089011601ec2838910846316a403e81910136028c04380570bb200cc0238df11f32063e0b6807d0322026c051808700ae17542d48033008e1acc7c88e0e82db176403ec07d031e05b45c98fa31bf105b604d819102da021c051823100fa0ffc271845d090e043c09a809704ca381a118c07d0066389203ec09b032205b404380a300fa15ec80f818f013606440b68087014600cc118802d212e43741e98eab021e380c5c78fbb1f46209a118c18f006608c47d1904316f908c60b6809b0322021c051847b085a00cc6fa83ff0bba177c84480f508f608c20c7c09b032205b404380a307fe00cc01490c9252e0fcc087818f1c0e074e7d581d283b3394c41241d381f2350a0c7d0c9021e) (ReplayFast.packedGroup 6 0x31c46258c6d04aa3b120b0c4eb052e007c0b28e0280fb024414b8021003e026c02181d502c213dc03e901310ba01b414e881a82c30084048809b031a0a540b091bf1c050a5614b880b0a061c843e3427f8032387a030c3d91f79008601080e1220a0084030804301363ccc00c842d14722022116c129022234f205bc42d1151019e0a787fa80c300840218091010a08b403083ff027e2a4c1f190c901c203b414b809b051e22a446181291369018601080e1220a00640488043004208b404d829703aa02dc4c887fb08e610b4076885b107e0a6c14e882d102e0d64033806d00c23d348e28738816f0e9468080b706a508b601080430032387c0ec8e268457061c0d687d28043010c010814b2192057e00c873c825f006413f8c66804300840218019025e08ac638412f80860084097839701221d8c0d34021825e0fec0218091052e00642368143035224cc3838d0102be0384010415f8352050c23683fb021313dc3aa40219266050c236847b065e026c90086d302121a04190835106aa0d3c1dd831100421cd445c88ab117622f4303815f1dfd08ae85e8d4e825f04bc021874703bf00647cb41a7803206140708bf702b6069a0d6c15b02c235120c2c12502222fda097c0430122006404d80e1025e0e840d48c75024a06120d4c3fb052906160a182970fa208b40ea80ef0fee0c5c3f9412f80860244070812f024a0a5c04d87df03aa26f441d412f82861fe2068c12f09e2038406841658736059203ac0750c69059614b8164806700cc20d416d8b9e0f7c809416584ee155c414413189ea02ca083c3fb0c1e44dc3ae409f89ee119c7a080368087027c021842d02c9010e2e7913f013e041c02190c116b1010e08380430806027c07680e10122050471582970906090c84f87d4820f44fc04f80e11ffa041c5ab85130ba22d72083cffd0086100c04f80ed01c2020423683f90b0e077c5c8851d0fd1027e2e7809f0086024421690c9021e43b407087e3219a00a4040829710d23d0c03680630162205c108887b0ba2446476a885b10fa0a742a98eaf1c2103461cd81ac813f024404f80428193087c29088b0813f027c070913f219240b48668add021e17448618d36813f4324816810f035244fc6884043808610b407091410086027c21680c787ba21a204fc7470086031c07080c918b6191463584f123c2121c7a184550cb60f841f28003086a31bc27e809e8193038428985d11865031e0638c5b22b2318a063c0e10a26174405fcacb18d1010e02180ed0122173c07087470ba202cc27a8b330bda31ba021c747017e13dc1fd913f018e0f6487b8ecb087e10f402185d1124216fc3648bf9006e1e5c79081850865031e56e8c26817f02fc07680c7019203843f18ffd1f3206a409280d1164d031e07087e312261fa406380c98e8e430459540c79ffa06a40928b2f0a3a04c205fc091017e03240d480c7024a044421a84391d962fb2064d13f17e21d8c6a140c789d647ba05fc091017e26643a38c64817f026c0d4810f024a013c7cc8c26809f0f64765804f0e3240bc0834091812202fc06380c9003203f48608ba281fb0064816913f1a4d03262e780fd0192031c05f818b0122115c20186c9028205b427b845e82db05040768467080613dc307875d0c9a19cc30b86390d0a234426b85c507bd03f605f80c908ae02fc06480c70122026c0a0816d04560f5c29f8fad009e109c07e81068457427416d84ba82db02fc0b68def024e06a48fb8b9c83bf244c19491c282db02fc0ef80c70122445407a816c83bf3ff45d0416da22a296c076822a8193024406380bf0b9e4324876902d02962aec06484f70ba237f488c873704e613d4319842b13c1032605f8091018e4334816913f1a423e6468e40c78e8e02fc00c8c3f0b9e032461d40bf8122174c05f8081080605b486e908b0522177c06386f282db02fc2e980910032026c0ef90dd21160a4407681870e2605b47fe8bc883bf100c51f8ff9211640b4063c10f0032038479d80c71a5a0b2468240bf8ba602443a380bf03bd0a4e7fe8b30817f006463884f70bba177c6368c750a3a13d431980be84ff3e6462a41df8032319c00c8ffd166213ac7cc91ef07d231520b6c5231ffa44fc0ef8b4e82633ff459640d187ae0f3a048c747003205b40488e571c9230fc00c8ffd1746432427884b123c2349c33089a4812305b404885cf1c8a032607085130261024606484f10e8e05b404884b101a2349486491e1027e17444eb40d1896210ea064c74702da02440b68ffd025210b45d084f109624564243846107ca0322048cc3701c20344278915923c211542438c3911fe10d422d809082db00640b685d31c3d05b63a3816d003209fc2e98e3109e200642a390c9021e4654704427f8e8e00642e98c71003213c48f0865b0bbe31d2119cc4f0dea315a0b6c16d04fe03b486e829316f644fc5a9823323f22e9a149c42d24e909fe8608b2882db00647fe84cb0ba605b2134d159177d05b65e490dd170603b421680e1242a44fc0948bad16b604fc45441318ba237f205fc88d1d922222048c4fd0d2501d6330865b017d015e36480438b7243da019c5d10a15006604d80330032015c05187110085015e00c8057006601d40988091219a05b41348d6915f235ba134cd7721f235f20b6c5d5026300640198d7108f6)) (q (ReplayFast.packedGroup 6 0x6361ff801f028a432404b82650b9e07da0c3c50507fe051404b90c924220d6c1a886c7034906161ff8139012e3aac00685050ebd049e009801f07a600b475587710ba214d42168127030a13fc0c68186830b06140c6c66110fd061e705865b1e6906167018e0b09d2486c68541278026007c1e9802d0ee21744772824b024e173c3bf8e1a82c347f419583f8824f1d5c700410988c6048c24540c7903620842258451102e20648b787d48043196c44786e51119004e860801300422e4c063801300424972073c3fb0d91031e0098b2100430084063810901ce026c02f81271d8e3f4c6ef4127803e057c27f85d102c1039e00f8f2b0ba24b4c91c801f0b9e174c71f8dc90d7a1d040c380e68213007c8b0833c818f008406385cf01ea049c00f800b0ec6042427f85d11bfa0614205803b079210d4841818d034e39142448d22834f09743b1801f001637f43bf865b1be506366e2848919f506163b1801f0016370c71e83ef04ba196c3bf4109803e1d8c00581091f32390c15e8dc6824f296c3a0801f0ba2061c09340c7803e458483783d901ea296c5244021803e031c0c2802109fe17442e7871501ea0a5c613878304ea102c01d83c91312112c4be913d1329061e1fd84670d3a2b32010c01f018e00820c2c5d31845031e8b0906f09b1004e00980c7172505ce32d84ef1245031e00980c70ec6007c0058b868027004c0634161803e38fc7238dfd081600ec27790550e5a34920afce3f01cf3e64727401382c2004c00ec7a50111004e00f850522c2174c1fd85d100a6297c5668467201e18ac2e185bf0d3a004c00e918902be039c0b981c1060207120b0c5cf02c2007c005842d04b21d8c09384ff0ba210ac6fe8185081600ec1e484352106189c0c384890e62348a0c3cc41057d06161138f9f1c71058600f802b0a0a45841fd85d100a6049c5668467201e18ac2e185bf0d3a004c00e918902be0bcc07381731f4a07040e281490dbd057e8ea821905f1049e084801f00163e641f34109845e007a063c5d3164200ac0638277021210b409383dd0472003c8b2809d1a71049e13b801f1846155c4ba83d90042309c27f85d1081600ec1e4897b0856112c4bf4109818e09dc015801f22c2173c1fd85d1184600842ab8acd08ce1a7400e87791226075a063c109085a031c216801f04b230a401084ff0ba210ac613840b00760f2421a90830c4e2f9c05a922a8213007c8b085d1021200843158acc8213007c02983fb0ba205242e791610212244c0108acd08ce403c36381070d3a1c0c44f8ef08213007c0a4860f0043309c7cc8c2a803f007c00c80211ae502de8798a068043008400f85cf1add0086010801f060a00842e9801f04f102460718b708043173401090ed0496007c0488d710a3a17447d78d748123007c6b58019003e35cc8608091016e007c5b084f701021b342338403219243340a580fd8ba21a7404f84d7125a107c80540b7a182024400f80b7003e35b400f8f991ad102de8668b608123006400f80211ae5010e042846d07f1008600f85d317fa191c00fc0190086008400f8b9520fa345a00fc0b70122010c00f80fd250a054207ec0b7003e423c2028081004203f4876810908ce2732084c0430042024405b814b0032026c0c381ad03aa0a5205bc0430122043c010808903bd024601080430032024486480ed021208b405b41098032008400f80910086432407080ed013604241154091803e0084021809100fa04261fe84670bae0422048c0430042026c0c38019035a06143f8407d9e1a1fea033cf0d00cd010e010815f003e010c2028021010a423c03e90ed219a02442ce8a928123026c147842d0032024441f89b71f32389a048c0191c823e64728407da05a010a027c0191861010e01080430e8e069a021c021008600644c88089003200840218c5f01c2007c00c809b0bb230fc4de837c8087010c01081270032022461840438042007c00c804309ee397c3a38c4a80871d1c01080190136312c0978143009d00862e6801f8122010c1cd807d00420a5c070842d220a007c42d40438042010c095407d808601f4860815b80322e52095c0191c1101f603e8043003240b452b809b01220a5c010807d205a0584021901307ba17840c6846707fe02041fc857902560e6c876824b003207640ad88051e66085e07087de83b33b146a5418d899e1b0c01b41618122010c010807d205a04ac1cd82970032026c0c381ad100a007c3c4412b803244fc696407d8122010c010816100fa0064095818c80fb01f402181a780320a4a0b0c161012200840b2418d939602320b2c9cb01150586048829700fa008402180191662312c072839b200a319c27b816109ea31d42ed8f1518d9058642e8f490fcd01f60488043004201f40c6801918960e6c0d3407d804201f40b0889902ae02de07080b682c300640108043012201f40b08747010a0fec549857901c2076427a8c750bb605920eccc711896095427b8297042d0586021801902c207562758e2682c30084048818d0042010c0488019237e312a03ec07d09e211ec0108091052e007c094815702c21ff43fc84fd0e4105860ec80d181a2380a03ec0210086024414b8019003e01f4730815711320e6c3fc407d87f6021401080430122006403e81611526404c2bc83dd02ca06364e586fc82cb) (ReplayFast.packedGroup 6 0xa6e0098c968533004c655429580263232149c01319590a3e0098ca28517004c652427f802633c213cc0131975097e0098ca684bb004c54d425980262a5a06ac0d5138e3ad212ac277097908be339915b23e60622116c87510fa113c3f1422b802632ba022c0451be62e34009873a845310644fd42278082466c77b80290c0a089a0fbc7930082432401481af0c0a01ba022cb8d03ee086402082290056162c14b85a91dee466c81a828d010601048cd8ef705ea0b84325860500de03bc14c8413008a17e42fe84290e5508a68218db683ef2e340fb82291c3a086402082970b523bdc8cd828d042a43dc11588350cee386a115c5a10b520a5c77b804123360a3410a90f705c218142eb8e1b1c1a14e440f88930aaa064c44d42298baa3872113c06f23b20a32102c3d7246907de0fb8b8d040a092c14f82190c020a5c96785a90056181477b85d5095e386c92089ed1c1908660098cb483ef004c5c68cb503ee08164a4824b21da30a20fbc041052e16a42ea87931dee07dc102802b00de12bc9208e1b1c1a14e41d28860840b092c30092ce83ef16a430241d783ae0fe20f7c65d0db5077e2bd85390b61076604c80a283af1aec0e984d6809f162c14b819108f614d41dc87371ee2013a0eac5f908e2074c36b84d683a711c432783f8838317f42c480d6830f14749364185875643742ef81631c0e34b446b8463023a122a0b1c0f9026a353c2bf8d04827304e48438750817319246df401b858a006c05c8fd70f41056e0428862829f409c1e8413d87f6129a097c01319d504ae3a1920881370d64892814e80c30134865906b1db2357c2b292c480af04fc864404f9eb6382a023c6e1121900ee0a39096803f0fec02b401980c24332009d0c100260064027804700762e0c523812b0026007c00c929b175a026c5d180c50baa2f1204dcff5027203e45ad403b9fa6058c00f812b0026006404d803b2192043c095801f250a4afc00980190382061a04dc06121ee175460f8c3f0a6e2bdc6364047809e04ac00980191dc6291c00f812b1dc6004c2ec85d5008e3f4c01dc47b0026007c00c812f00763152023c1ef008d013e0b1804f085a00640098e4901360a3c4da883e809f06140b1815b009e1d1400f9161009e074c282812b07fa464409e83c322d224f430b842f0bfa108c4b08159011640fc44b41d3803e14140958e5f0e89013e00f86ed009d061600980191c3e061400f812b034e14141fe82050e89069e282867904d64a540a4923d16fe24f4331418582563b8c02741638bb204ae0d38163030a007c0148eab07e604aa0c3c0130032396c5518d2c8257004c00c81870256070607c8d168257004c09541ad97762e0c90a8bac834f058c00f86ed030b43040adc01302b5058e0b1804f002600640e981ac82c7013c0b1809b00be06120b1c01f22c2004c00c81631cf23e6456e8e9482c7013c04d805f02c6007c8b08659002600640e081a720260f743dc831f0efe2b7473a41a7802600643b18e50807713fc01d41698d72135a0b1c04f02d2004c00c81d3035a004c00f8019034e45840b18e78834f006400981a683a7013c3b1801f0016004c00c8dfa8383007c005876312dd00ee009801918be00ec205801f215e10d48418bf7131e3bba027c013009d06b67e98e8c82c7004c00f801907f645a456e8d4f02c63a520d3d0c11791061e009827e82d3007c27f80190026007c2848505030e05a47e9801900263a343b18e48830f004c00c809b00be05a20c2d0c1002600645d18763179105a662f8c7118ce1bd463a40138b9a004a0afc521043e2512028cfdb0ae9004e009801f0ba201440c2815f09fe174c2e781a708f610b40b48e070a6a061c7b28deb018a3a6a0b4c01f028a43240b490c1179624ac5ac41a780a2004c00f815f0b9e014c2e981850ba2069c12f8e8f1bbe391c3c08e86834f0144009801f02be0ffc27f8081028a3874233818d820e1a7436e415f80261744028818d02be381c0d390c10359057e0af818d0026007c0a290c90ba201448608bcb16b2489c5df41ad97961f2c5df415f8ba606340c2801f00263aac02881ad02be426c10e8dbc82bf00242e880511bfa057c0718f8d0e6239520d6c01f00260ffc94b80511725069e864810f07fe007c94b81d2831b014470e85d3030a004c00f85d100a21bb428285cf01ea06341fb81a58dda2bd45e58781178506361218e4f1bfa37245d08e5509d21af4110894a830b004c00f85d100a200b41e987711c0e14d42168e1d030a13fc7b28e32830f14d44eb8f351bf906160288013003e17441e9802d1d561dc470e8e07212e043c07c8d51108a350a093c565084a110c3b482e305de0ed2028c051024e173c23d822880a3049c2e8818d00a206142e7853501ea296c0c381a51506031474540618052432403081bb219d069670587811cb9061e2168de11b9e197450e418580a2049c00981a5003d01460c681270026007c0a290c900a2173c07a829720ee090c4cf405180260ffc00f8145012e092c86481270ba2020404d85cf1e5606140c383df003e141414b809b0c2a296c2bc83f901ce11a402885970cb248f4217861f06e60e9c1c8828b0b9614dc0d38af71a26388c2078b90834f36ec2f68b72831b049c009801f0ba206340d2842d0a6a174c8d5827313ae26020d2c5d3243d))) (q (q (ReplayFast.packedGroup 6 0xee43dd8f190eda135436240d7818a035c0a785d503ee089c15d85d712d10aee6b38e011dc617643dd8243102a175c20c8e0b07720d520fbc5d5029e031406b8581052607da113c59d21d907de2c0858303ee03147718227009a41ac76c907525420f5406c8443102217ac14b909504861eec2eb82e10e86382c33f863d08321b12113c1f71c06031411e82ba83ef031484781f7044d0aee1ef842d215237fa149d06312b61a820a7c0c501ae160494d90e122a604fc0048ecd029e17fc2ec9034829f035c0629153001202a4766919b250a4a6c1378ee30b0616040a785d520ea10b407683d5099a13542ec90951e7e175c2cd82e11d66064c14782611bf90a3e14782930d8a35d2149d07720f207cc5b8428f902e41dc45984f10e91053e06b80c522a60024054815921c204fc766868f23364a1494d826f1dc6160c2c083f5080a0204751814f0bb215c479f859905c244cc2eb85d50b360044968837105ae0a3c14982bb060e0e8419e86c4860f49fc5e6428f9c920c1c6c0414f818a454c0048ecd01ae438409f868f0bb203148a980091d9a160c2c08ea3015205648cd90e1027e4a1494d826f1dc60fd420280810ae23cfc17091330b32175c2ea859b00224b441b882d7029e0a3c18383f106550cf620c892e86570cac7da8d4c86572e5c83c92dc860f37f418384f3127610643a7428f82b2478a0a7c04520ee49fc14740d7880a02041fc832b01ae11d419e85d9029e38021c0c04d1351053e70184250bfa17ac0628ee30bae17342ea867f1c160d4434c82430f7614c42728e05070210640a7868b0c7224ea1c0c855074624d20f6c571009206240f6433d818a4a6c8a980090bfe0bcc2ec85cd0ae10cae202808107f217341958e010baa101404083f90b9a0d4419e85d9018a0cac6ff804d13f23b621a8c0c50f22432484780411dee07dc4f180ff14b90cf6202808107f217341958ee30bb2090c3dd833d0bae382c1a883b906aa36245b290251b0d0d5639b84f312610d460628efb12d211e219ec0c5080a02041fc85cd0656176419e8efb09fe11e219ec405010203141fc85d71c16131c77187bb0486142c26480a91e72082c004828d21263aa416f86110326208a195c0c5080a4a148709153027e002423c80a90992134420d85d90baa0a2c1ef43079f6a348a14ec04517750a4e0ac8cf31f6a0a3e5b48d971b3640946c5428b935203120ecc5cd06b503162ec80c4831f10b48a040c583b2031494d834105860a2a062c28f018a07642028097021e0fbc0c783da851f0314772428b8ca60862136c08101060e9a12fc5d520f1076606290ed053d0316115826d07b609bc2ea83ef018a0d3a0b7c47b010e0762051c16f0146194c04c416f801e0a7a051c16f014602641ff825f052a437488883c30ede0d4a12fc16f0132028c8219215078647e41a9416f81460264755802d02de0eac1ed921507dd05be051822b1d5600b418340a38132028c215825f246605ba12fc099014610ac23183c3023a122c32d85df079d05be04c800f02de02841f3416f8756028421f40a381460264007904307a2028420940a387a6026400780a307ce028421940a38ede026612f800f010e028c10c809907a2425c0a0913f0845026604380a302de086404c828b04be0c1c1f4428b81ca44540c8800f05160f5c2ed83b90e6e03b4464428b9eba0cf2131c4eb09ea0c7a12fc16f208608aa0b7c16f21160eac8fc8351227e11c20b7d0dd010e028c0b78045051645fc1fb416f810e028c2ee8098801f43b4125857b0b2201540b7804507fe43b42c5800f07ba130c13191130a3a102c3b78354801f05bc876824b07fe00a4040825f209e106c27e85230a360154022851d0a660a4c007829c84bf05bc12f851b00aa0114864810f003200a42bd80810a3a148c1478eab052a003c14d428f851e3eac195428f88123eac8b9840e84bf146c02a816f008a0ffc00c802901020644291825f2226003c278851d22960d520b7d0ed049600640148081010e11ec3b880a301320f7480990030a36003c291825e801f0f7411c816f1d5a003c24e830d200d097e14791f104bd0c1e82183da807f0e9c0ec83a8807b17ac8f34003a27a1b9480540018872101c271845d1fbe0f1c2be84bf08a611542428001000600f401f83810c86181c183913b083a1bbc28685e28a5b095c115450785ea17c21c2c3852411136604186c8899f100c8304013802649a2265c0131249072e00981ca8987004c36044bd8026322a25dc013168912be0098b468913004c671447180263202230c01319b5117e0098cc888af004c64c44498026330a21fc013167510ee0098cdc8867004c63e442b802631e2214c0131911109e0098c7a8847004c59a4413802631da208c0131909103e0098c828817004c66343f78026333a1f7c01319610fa60098ca087cf004c59e43db8026327a1e8c013166d0f3e0098c9c8787004c64843b580262c6a1d6c013190d0ea60098ce0874f004c5e943918026339a1bec01319950d6e0098cbc86b3004c64d4355802633421a9c01319250d460098c94869f004c65c43418026323a19ec01319650cae0098cd68653004c65b432580262d02190c01319c90c7e0098ce8860b004c660430180263362162c01319bd0af60098cee8543004c65f429f80262ce214ec01319d9) (ReplayFast.packedGroup 6 0x13dc35d859b0b3a241c4b240b5810e0ed42e6829d016a3bec5348b6122b22e3a05ac5cd053a08c406b401388f6004c0058cf308f6175c786800b0112303c23192288027013404183fd0a2e153400589e31dc6035c1458a69246a41ac76c8243065e10f484a80af099a134426a838505d20b848488ae50bae166c2ce8fe303260cec07d861f051d002e0098177001600de062800f9fa60e9a005c00b002605dc007845f006e109c05a83a701460df490d85d10e1502d6090852d011900de0bb800b001e02d41d3845f011605dc05a83a7001614b2007c177006e02d41d3800f011102d61ff8138806f00dc0bb842a806f13fc0098177006e047405a811f074e03e47da8e0702b205147bf80c0823f41fc00940858ec60e9a01bc01308f610b400980b5023a05dc01b83a7209e486c78f81990182114443e4037823a14ba007c1330025002e2e9811f0bb205dc007800b08a60e9a007c4ff006e106c2e985df0bb2004c23d81771f2a074404283a70a8e10b429a81850146003c7b28e06806f05dc2ec83ff006d002e00584ba823f004c0bb8085074e0ffc09c80a1085502160bb8938806f017c1d34013802600dc0bb8085074e100c27c80c50bbe0d52042c165023e004c0bb85df010a117a0b2c11f006e004c1fd84f90bbe274a08fc085006e004c1fd84f902c902162eb8012806f05dc10c401382ee08640bb846709f6004c13683a7018a41b42018147095a185c7d886f306c6070c0bc80110d0a135a009c19b001605dc0cd852d0026021401b80870e4a09dc0a4871c80270fec27d82ef05d60e2421e846707f2161c0cd817700a6277c08f8013249d0bae1c483fb08ce0fe4177858709f600dc17584c70b76027a1c4c3fb08ce0bbc27d869d09ad0bae1fd84fb0292290c08f82eb1e250bbe27d83fb006e119c0eb83f9071216242f482ef0cfa0524083438987f6179c32482ef8d0a402a0ecc3fb08ce075c0ea81c105dd066e01b817704f1047e233876b07d500de0bb81d9078245dc0bb83ef09f617641158253071a28a4215811f05420e7423385a9099200dc3bb85d50f2a000c380403789f606c401b83890c82066a264cb7f0b4a1d821e0d17702ee0fbc27d85d90456094c1e043eb8c1e107c2a143c188ce1dac0ff83ea871b0fec1e08657071a00da177ceb5013e0bbc34d44c7925a272221fc14906dd05de4b484c72196060476791210bbe46040bb820b087e0a32263c5df209a14040bb84dd0d2a10fc8879180887f17444b44323818a381c09a8488812301540728090863f168488042c5805a437404188a484bb15bc470425987ea0dfc0b580151e7204341c58e64801f0f64162800f074e096412e85a900020c7c27f81d120fe12f2007c00f018a09fa0cfc3fb08f6114c21f81111696010c236900d02823fa481c829105863b348cd800d0bc215c479f810b05c20854191819f222e15da088c3fb08360644076811101c2233c24d88a688a712fc05184ae887f174414e83fb0a06106a212c58b059f0b3c21285d71725109614f8453084a2d2c21f90bd165d10fe5a5819107fa173420d823b0d1610fc5e38bcd10da2eca21fc5cd0d1606441d08859070e0eec18a8311087e42f4596443f87fa106c2e68083127616642cf83f9098e2132212c191087e2e7c5d083fd0b9a106c5d1823b084a2e62229cb4b07fe106c22984e10a06174490d829c897f031425d44539726064406b832f0e7d08ee0268ed92176466c06c823a826f462c14e816b1e720dfc02580150bae176409b84bf22ae0a3209bc68b096608f42718137178e2ecc2298bcc897f2ea45d28ff3175911e65338a6308eb13a41e3413d810607fc09e44718a0a3c6a229c5390872287c20c89f686570cac130416d8b7a41ac0b643c78d120f1a212c68b10d9108e2ed815485e70bcc0248570871f44941c786fe883b14e45194183830646a21dac0c507690fde1ff817f224a4ae45128f3887d70fec23384f724a10f9e34d818312b50f1e448841910e50ea623080a308750e8e06280a306410d5601d921e82ab05241fd85050bc21ee40aa9047075e11ac1f5832b0b5d0d461058f392412070a19ed23f18690cae0a48199038e3b548918dc0860f2efc7488e71204a3a5215dca7d14f244e45224267988e2c946259025188507de02a80ec81f7090c6fe86c503e641da053d035014e17fc2b880fb041e009a0a7c393077d035e06284050b16020406b85e70bee16140a785170576380c771864907f219440fb85a704ce4b042e685d51c160d4412187bb1c0a38243448957060e04ac3a183a320d6152c4ae854f12b10c1e49b88eb0c7225720fbc1f701ad0aee2c2840504de19ac2d381f79dc617548be414f81ae17dc2f385fb0bf217bc04086ca815f1a3c196838d015d035e2ec80c501ae0b0c806814f005201042e686ed154e089a0a7c0d7018a0b0c2eb8e0b1dc6053c0fb878f0f9a3ec47958505028e00242e685d52166418c2d28ecd0ae21eec255812b05c24aa436241f78baa17340628ee301ae0b0c3dd82430bae0ee40a78e031c1640342028081052607dc1fc82270012424c24b8493126a13b46b3422794ba3b320fbc7bb0486382c1dc81f70832359c39b892e83ef0fd42cd86c5227a129a0a7c0c505863b8c20280810d9a1ccc88484f708ce404c2eb85d50b3642cc25381d71c16)) (q (ReplayFast.packedGroup 6 0x1a7426b809f020e052c26340198e8e0e9c27b83fb031a0064023819b007d006600c82130601066e2e985cf0e8e0e9c0c680c504da04bc2059203227e36ec2408410831b1d1c1d380c50016063423090cd008e00fc4ce85d31e2a117a0c6c46707f61d1c13683f90af20e9c27b80a30386066c087818c838700fc00c843a8337066c876824b1d8906b61fd8cf7095106a607a85990f7e0fe20d2c60d0c7d062e2fe85e9085d021638883c2807f00fc2a6800f06b602141d380c5013205bc244408580161d1c1a0403f801e0d6c04282970bba132c01f40858016003c1ad808505361d1c01f40858016003c1ad8047010a11241e1818b07f613dc23390130bb6075c1eb8435232e0c12042c35b0baa06940518084834b002c00780470912115c1fd84f701ca106c1eb915d08c1067e04583a6801f003c1ad80a3018a09e20cdd1f7008d06668cd864b1d9904562828f3904160d4422385c902920952023c047022906560b584368103173c79591b507be3b3405485c102e23f2a023c08b0102011c3d78b92830b179c4b5417989ee176c0ec417794621b945174165931a1b944a64139855e0cb2098c5df09ee174c0ec408181022c843d68047808e04c209bc585023d011e14f85d701060ff400585cd131602040238b31166611d459540478b9a175c04183fd0016262c023813702722eb423a8e0a827317647b18b86826f002c5c7411189de1232023c1110016011c5be8325034e2ed40408b2b0266175c71483fd09de486c2438b5508b605ac0ca8259023d044600583fd0bae044423883f508d211ac2e68699026e4a542f9847921c904de0238b728223175c0238111170a2dec272845d14a229340408b1f07a200044d390d116f104462e683fd02720a7c2cd811f0baa04dc0268110826f059414f85d502ee04dc08a4177853a139422e89a7022905962eb8b96827309ac2eb83fd027217342d385790baa0a7c5cb8b950d1216d45c88031009a0f2c5c5413981022c842eb85cd07fa176414e829f0b32047c02985290a4a2e5c09c816b1fae082c79c82f1051904e62728138808f17540408b2102ca011c5c68133206d05962ec8b86808f175c0e785d904862e1c0238b61022a093c0b28b91043e05e20b2cb61170e0ff42ce816502ee010c03d417981c203b44564047853e073c1fe818508e2176412185cd170e141494f846b0cf2002c04085d71e560a4c0fe8179165a2cc459580471666286c344895f0d6221520c2c18501022c940bcc5d902f10616856811482f33b1c5c341778b9a16740bc8b9707fa2d840c284af1782020c27683f902ee1064212846d0a1506162e68179172e02040f08b2b0d120ff4136898b10ce44644004179972e0ff42ce817909b20a7a0bcc00b16c20ff42ce86bf084a10642e6829d09e6002c0bbc85d22321ff20b2c3a1172d04e622e89a682632d843a38114823f020c1fc411581022c82088c37f00c1036e344841c81a311fc8e540c98cae05f41c58f38810302045c385d9172602045c380d1053e0204088829d01b603248fc82651d522d2c004921881b7044486e80d1053a0cbc0d68b730af6198406d411185220a7c3468a84817302e41db40d18102174c5c340c9868637ba05ac1a90cdd02060408ee3019102065c98081019200ec5c680c9010200ec1ff80b50ba2444c29a88d71f8102d605a8b730102114c77d8a8b001643a401d82c5053a46745c980d1175a48145d240d18ede2e52040c081171a044408f808107fe0454241815101a20fdc2e8845281a3047c5b080d122b22d8208ac081023e2d8405a8b8116f604545bb411f87fe02d408f411187fe02d4088811fa2262dca088c0ed01022d8414b8721077210b4088408196c20ffc14b80ed01021744064848322263b9488c8721042d044607088ca819302d45b9408196c202d4229808117022e0c070819f227e2d2426783f704962df46f184eb07ae44fc22a8b79169210e41fb8b7c81030a5c5b0845301da02041e9802d0f1a2d2c06080c90222176c20c85670ae615bc0ec823d044e2384025900703da187c16a40c987be067a060d0950e2e0e0205ac2970182047c05a8139039e12fc0648b6121663ec418f918b16b2051c28287cd0016100c04081311786069410f85210ba223e4211811b1c0d04c65df83d70bb6173c5d8823d17960e545528bc88193047c05a819101da267406485db02622f2a064c1cf052e2f0c12180f5019104e625f84031e562d84167819f00863fa42de8ecc823f047c06080b5039e148c79580ed16c2067c2e780f50419047e0b28523053e02d408f81cf01ea09442e88b971722087c933855b0832199c32c8a3d0d4a28b208fc5cf02c903065c680c1016a047c25f8b6102720fdc134413989622d2a08fc2510a46410c7d78b970ba22e52060c0c1171a0a7c05a8efb023e2d6470381450945047e0058efb023e2d3c701811d02723c14705413984a2073c2e885db175a2a64801411f9df605147d38159023e04e42e88165a0862e5209ccfb516b9047e291875281832e3405a9215172502d606b824d065e101404383b5010202d42eb900d16962e5c164811b0182002c7d887cd1e5614140a383950b4a12ac07dc1fd1095030606b85d7065e2e5c1ce829716c20ee42e68087076a175c06b832f201a2d2c202808101ee2e3c28b84d908ce) (ReplayFast.packedGroup 6 0x36bc7ae8e7c831f0014026927307a9063662b8c6f181e10e429c89f7083243fa0b4c00523161774140804702d236a48128d9282d300140428e2923160a0402380e509d605a20c1c689087208a4552416d81da236206ac0050bba0fec021918b020e021434f85d901aa43140b680050c6643142ee853b24de0a0402381831b5603947ae80b3031a39e20c1c0050c6643142ee853b24de0a0402381831b42039481280b31ce2063676a90f32541060e86283c682db3a641e38e9081ab00140b684e90522462c2ec8281008e11d406a80e502d105b62ee8291010a05b40bdc05918c505b600282912316021402c803f180d05a607680b282bf1a2455288ed01ca364206ac0d51819053600282812272011a09bc005009205ec054410d806e04341578e64826346d40024025804a29ea08cc00507fa11dc09b4107800a0a0c0be8f3880070fec27b8037000a177c02981190302060c29d80850016119c26c813100061dac0eb818520d60be40838685055a0aac0a6900b06d60c7208cc037000a06040c1853b07fe43742ef80930006119c27b84d9211604c43b58119030a014c83582f905b20ab418e41438f16260a097c0050502386c0238e1f204a3832077c00507fe03ba08cc00505560ac48778ecc81df424c309809681ab01646d54093806e0014088804100ce002c86680290302027c864815107a60a0455380ab01aa174404990ed06ce0db40dc800502324b4c216804101de01bc0ce822c81df10b4077831b062e216c09788871032221444182cb10a104be216841910fa112c43b4111808e038c005818e80cf002c04f806682030fdc00240c58e8e002c044871119ea0214563409f813e02d604291cb000902c64b98785185d029632a80048147060475a409f800a027c23980a30b7a047a051c005010a027c14384170b921bfa04fc00502fe3ce204ccd710a1e2ff2042c5df000a01b40bf8f39050a17640428417071d0216002803702fe11cc00a810d0092013408f82af00be3ad426f408398ae1d6c6374081800a44947b48101000a484c0a1817f08e604340648f93093e1502036d18f00090176005801f00ba35945fe87631ae101a627b83fb08ce002c0a6875d020e05a2031c005006e060480984f707f6119c1eb85db03ae131c75a405d800a00dc00583fb09b235cc0c2805f1aca35c402e8465085e0cbc6b7900b120600ea02fc0370bf2070202ec03709ee0fec233805d02961d74083867303ad0176002800b07f613642bc8e071bde00ec8fd820500bd00ee01b800507f6136427b81d503b216240e0818b013e402c34a88e6803f017401d8005006e007c0b680e680bf381c7628d86803f001401b801f088900ee01d8d6d0ba6173c2e885cd1c52017c4b98e031c4a388c32e877e80bf00dc002805f015205c41fd85d11c520a241df8f2b0a0a02ac2e78ad900a626ac195405f800a3cac2e791b48077174c2e68c2b1bea00146b685cf1e5600ec37680f51c4642cc6dc808102bd017670c800b1ad5015e1328151212500de0418004801f0f640234005810a017c00280470016194c1a04005806e001421680570ba2017c27e800f00160d3c02e806308ae0d6404480a3074d018e27880e11e8647bc22c87a313d22374058843507b201a4031806d1da208442a98a1480af017c005800f00ae017408883cf09e2123202bc05d013244fc052865b11ae12f402b8089074d0296097803f04fd026622b865b079d017e02f8085001f173c007405f800a10b40428099074e017c7d5832880bf043c09a805d008e003c07180a50ba2043c02f81fb0646380c37a8e0a80bf017c20540a5808e031414b909701ea130c1219079128902667e98085800a086202fc7311bf90176087813321920e9a00cc057027e03b44544005800a176400285d3000a026423d805f014a0d6a002c099010a02d400c83c308be06341d386ed028e00ec051804707d20df429185cf081603d4121822103b6406447c8005017a01720c6c0850132063200cc099010a063400c408d811a01ec8b48a8f0085063605a808a80330264042801908f60e9c0c6845706421bb401d8047053208740cd80a50579066e01d86ed0a0a173c2e884c301ea090c13f84e91295063604c8085016a028c1a085050dda051c01d804706b6173c2e884c301ea090c83c894b14b21964255913d12aa1ac415040b5849602d40c683a71f62115c011825106a6445414a418d816a095c13c40b584960f0c22f8fb10a5a0e9a042c22b018a0e9c05a824f04a6026404283ef034e0f6a042c0c5010a0e9a05ac0c5033d02660c880190132011c07680df016a0d6c3a383a7074605be27580b2816b0264023819101da00643a383a702de02d406f8263016502d628180b482df05bc27580f70336109c2ee818c83371d1c1d380c5075a46fc9018433222a104a04cc01901321d1c1d3902d0b9e06362e8816f01ee104401f84bc82df44fc2074099813203140cd4099803205bc3a383a71ca606348168e5308f602641d1846102ba0eb20b7c16f03371d1c1d3416f832205ba0c6c18d087505be06290cd02de0ea40c6d1f1072100fe07085128033002c1a084f707f61d1c13683a7018a00641e2803f042640b4864816f029603f489f842881fb13dc23383fb01f900fe23383fb0e8e09b401f8019078a0e9c06284f70ba2)))) (q (q (q (ReplayFast.packedGroup 6 0x20c2e9865d23ea30c20c1c00500ce41ac2e9800b0bba053406a865b1e0a023a0b6c0670ba6002c2ee8505029a035432d8de7011d03562ee85d301aa316a05bc0b70d5a27620b4c0051e7241ac76680670016045c2e985df0d3e1774029853b050206dc0d781b501de0aec7e6831b236a21cc0a6856109d21a9c047411794aa0012086c0050ba6002c00a8281236a0f7c766806102be063c08f40c9806e17e42fb80bb0399023e633818718c5019e01b8005022e17742e980c90336019c1fd85df02d2262c0478281008e060c52980470d1244e460184e90c660394878841902d90326002819b02d2174c2ef8053011e14ec00a804d1db241ac8cd85ff026e09f48bc8e9f0a6e043463a857b0191043601b800500ce0fec29d85dd0ba605a400a804d0bfe3b640298137233645e474f926f023e42ec20c89b9234a41ac187810d0336177c4c584e90e9e1254470419b800a05a42ee85df00a6023c29d80150502011c53e8c071c52066c0268ed920d6466c09b830f13723d7c8bc80e509ea214c85d419b800a023c0b485d318ce1774631828108f9065600280150502011c527818da48648c462a418398c631b423a8c6e82d300dc002806707f6174c14085df09ee119c0eb8435011e045c5fe804701ca13d422a41178bbe023c00a86fa80cf023c0338116829b00142e985dd0bbe0a040418046822f174c2ee85df011e005408b8177030605340b44183800a174c029853b002a013476c906b233617fc09b917921763a7c20a815e82ef174c2ef8e2918ce316432d8186822f318c6378c5b022e3c120b4cbed189a31542bd840d22e504ee60c9139182d023e00280370b1614ec00a828107fe437409d85df0bba174c07780cb1b7605dc20d823b0d16060c049805702a206a409b8009011e0914766919b12760ab409c8168830700142ee85d3002a0ffc20d823b0d16032c86e853b050213dc09b80f5048a26e449d4177806e437406580ef0ba6177c1ff858b002a05dc13282b31b6605840a8817b03060cc20bbc005006e032c07785d30bba177c02990dd07fe005475480091d9a466c156813902ee36cc0a8817b0676060e16887a7201604da0bdc037000a192424b867d030a047a0bbc005002a0ffc754800923363b3429d82812116024c0af813722f505a616b8ef906e1057e00290310a2a357c08f4057802a015c754413b800a00dc86e83ff0a76005414080470bbe1774065813b012604dc0d482450a7a00547178e1b1ade1ec4689413b800a17742ef80150502011c845813b02be35bc79b8e0482bf147c84585df02be35d40f78d6682bf001400a85df0bba174c845813b0b160a040238f3701ee380c001c0ed000504ee6798d19054e342a09bc2e3201104be01b86a10c9e1e72086c005055a41aa083c159020b3b6400241038fa21f9c0d187de81ab0014140804700b2317c8128c4c819700140548f3900120aa475440c9881a16ca042c187186101e6633847d18c501d689c8c2a80430be4584913915f900562ef85d301aa177408380850d3e1764065813b002a17942f7867b00ea01e4002823d0bba0a040238021020501e6002853b0a922c1c0b48aa9160501d6002816b1e720ab431483f0802b001409b853b00a6041c17c8085027608f406580d50bba1a7c2ec8281008e01d4274802102063bec0b583b11e720aa40af8419082e005410d853501920fc4894913d10be0cec03c8974802b00140838281008e1764042869f0bba0354065813b047a01d4010810302d60dfc00a84e90762057c20b810d08b63ce4154830d037604144a891ad0cb21214097415f800a05ac0ca81c50a6a3b543a7410389d2142c6b986890306040c6c7863321e1040e06e84e90306057c1de8d8a804300142748281008e0644072850b020618cc89c90f10d1239ac0108e7882070014140804701ca064427481031ed639d2081c00509d208f4140843901da239203ac0050bba14ec09d85490196035404285d90502011c03a850b02d2039427a810315523d7473741039cfe399c74186330a72440c4744075810a035470c800502d63ce4154837f002a0ec42ee808501960354083869f0bb205dc20c8417021a05ec0df821b020614d4701807513b225dc19989ce82f70014083816b06fe005420b810d08ee106479c82a905563bec2ee853b0276152406a80850bb20a0476a830d037604141838951235a3c2449d817a82ef00140b58195038a14d476a81f282d3142c6ca8d8d1b42368c6cf865b09de18cc29c81768277001406a85dd010a04dc2ec853b050204ea065c00501aa177404281370bb214ec14080cb027743448358169088604ea0b4c005234a014c2f585f90bfa15142c492a102b710540ad413b800a142c02683d5217640c495985fd086203b485240cb800a021471480d50bba14ec1408549047a05a4065813b0322142c0c683ff1ec104ee002823d0276315c77d8d9282770014714813b1df63fcc637413b9c5210e42858d9d1b52138c26240cb800a03540428e290502011c0cd9139000a00dc2ee853b0a92035402981370bb2041c5808e6d1cf6364c73b82f922ea0dfc1d88e0b002a002400b81950276086c065813308323b5447a419b9eba406c7364169800a0a0402391391cf9035600285dd010a04dc2ec853b0502011c8c583fb008649bc06a818f02d2) (ReplayFast.packedGroup 6 0xdc28b413d827a00120ecc03703b105e601b817881a3000c068800483ab00dc0ea41d3806e074a11ec23d0009018603080048257000c095409b81360012093c003024d039e01b80e6856700dc37942b1806e1b22156c0032411081e01b8003040d0aae00187268553000c7f842a7806e262a152c003243a0012150ca0f00090a7e2ff8004853b000c39b429b80061af214cc00307050a5e0018742852b000c499429180061cd2147c0030f71004601b8010851b000c423428b80062252144c38700090a1e01b871e850b00dc24e428380063102140c003259d09fe1bf800484f7136c00241ff806e07fa13cc4470009082e105800484ef000c83b4275800637ba139c0031bf9033e067800484e34a84002426da3360012135c0370d9909a600192350009099e8d2800484cb000c84a800484c73f34002425b9efa001212cd18b0009095601b90be84a73bec002424fa0d60012123d0e700090916001911884874434002423f800642ca11dc5b5000908c601b8648815702ac00240ad815a0012116cf69000908ae3e68004837b000c0de417d82fa00120f2c03703c908a600185e0844b000c556421b80062aba10cc0031a41012e0258004842f000c68e421380063952108c0031bf108360018d7c8407000c72141fd800635ea0fdc0031be507ce0018d2283df000c72441ed800630da0f5c0031af1078601b83f883bb000c14641db800634920ebc0031a1107460018d1e839f000c69341cd800633ea0e2c0030765070e00183b88383000c1dd41bf800639120ddc03703d506e60018276836f000c13841b5800609ca0d9c00304f506a60018df4834f000c6fb419f800638e20cec0031c75066e0018d768333000c6f841958006091a0c7c003047d010602080048307000c12141818006304a0bfc0031b9105de0018dc682eb000c6e241718006372a0b6c0031aad009e01b802682d73ce400240a9815200120b4cecd0009058e0bf800482c305ac002414f82e200120a6c175000904ee0018c3e823f000c61a411b80062ffa08bc00318750136026800481470014051823c821b000c6b240ef8d160012065c0050006032a076c005006e066206ac00500060b8416690070ae1032e4828f550ae102e600280b9152a466a064c00500060bca05cc005006e0be4025820b1da64ab4325408f800a012c1048ecc810b000c568408389d6138c602407980060b8417683ba80cf00dc0028395029e3ce2032c7eb0fce112c3f2405980061ea46fe4057800a3b7c766404984ea000e2ec8002802b001401b90bb254241ac76c85651521000e00180590029008601b84f708ce075a00ac005002a014c02480570a76174c0108aa11a76353c2ef8d5100ca34cc0338d430302405a033c005006e177c1fd80150502011c25984e90d1210e47ae823d1316288c2828cf280cb001401080150bbe354402980570ba6353c550853b0502011c0268a0920d63b64032904119e61b8c187868901ca1fba032c00500ae014c50485dd20d6174c026919b0a763b648bc83d520ea17a431f91a5061e410414080471b423a5c0328e9080af0b7c00185d30bbe015c005869f20a2002c2ef85d30092005469d8d4f1aa2350c28288da80af00142ee85df0502011c00a802119e635446a480e509ea18cc059831b21e9012600a8003092200840058003002a350c03d8faa80434144001c5d300ce01e402b802105c6000c00285d907fe14ec00a85dd00c2043408f926f2541000e002806707fe0a0400191850835000e03384e1002a01242ec807900ae0eac0418003010a414c70e40859a863eac69d40839c0e04d408d8d3a8043001402b811700a6000c2ec80490a760a040238a0900420bdc7e64057800a01e40338003002a0a040768057085a002405485ff026e036404185df0a15020e4dc88e080f3001403380030bb2012400a868d1c4a01e46a780f71b5501e6002804900ce1a342ec80032116389414080ed008e038c2ef83ff002a38cc01b800502c2381c4c590c50d1223b446380b91ae223c41cf8339119a23141c38ec2800700142ec82810016024c2ee800280cf01242ec8c2e80b7294c6334049800a019c2c585dd00920ffc34680ef019606cc0b8810d0835012603385df0ba6002c00a8249009231d45fc923118d1012602480670ba6092413e85dd0016016c024827d00ce174c0418079010a196c32e82a51896052462f407980f202162e9808480f3001403380791db205c40298a09009a012415482ad0a76196432e8c25000a005414091ad06ea0b34347802f0191020e002803700ce014c03c8a09022e012415485dd0ba6002c00a808f02ee19741fd85051c0604e421f4079800a012403385d3049209f42ee85df00160a04023808300b60654627820318cd016e636822518c501260028067022e17742ef858b0ba6014c005853b0502011c766906b001201240b4818302c60ac475482bb02da077448b856902761c5403c825b04ce016c0878149029a3c1406a405b838e0de420c850500b627aa0c1c0051e7241ac033811700a6002c29d8281076206c47e680ef0575058e00280670016174c2ef85dd056e092c0b690dd0d1a0eac077810f02c6378c70f8f051c4d058e86e80151c16162c6f181631c3d05b6002816920d6019c2ee85df0ba60a04023816d038e043c0c1876504ce)) (q (ReplayFast.packedGroup 6 0x34c2e79013023a1b420c0c05d1c3a0604712800b203602620c0c0eb00b905be029814904b214141fd8041033209b40aa813906de0a8208bc3fb056213dc0ea81810b1219cc0c5900a81a70fec1588041037e0664015826d0b7a061408b819c80bb034c23d816f1856027c02e913f17cd05be06983fb14ee29cc0018291049605bc0208199032a09b46168c2723e23fcc04c8c3104fe14141508139087d05be069800301c644e461381d1013207dc0b741d18ce202940aa40d39852024c615845d09c6034c89c80a122b2309c5f38099009a09fa069c041015205647da895317ce09fc04c40af855e02ba066c2e301a60334143806f03c6081a0e7c1e1052616f4114415782ae22643fa41c5838a0c9c19d4161808202a40b081a5a3b2106403b4063834a4adc8054037a02600dc36885d500c5073617082df03b906660158199030e01ca0dfc04102d1067631680ca832b003c00a40f1801614142e6819d0335015602a80f0805f0154017418f80aa06520c1c055031d01c602a8182808f01c4023407380e6011a037c06f008d01de03b804681d303a4023419f846a011a0ccc239008d01ae0358046830f0f7402340298052011a015c02b008d010602080468033094c00c41659dd205920bdc4a502f5060627b81d8806f09ac01b409b8136055a028c56b00a1049e005812682ff0fec15941779f8a01a20bacf1500d103be07782a680af157c02b402187f600820b8c1111e8d05b62eb82c482c7091c102413b87f61d72038c04100e101ce020807280df0104037411f8016058c6794111844601a206cc04d07a902d618881c080db0614825842e80d300e409d8579023e09c41eb816d00da19642cd829b00d2163c109406980da00e408f827107ae04ec2cd816d053601a40888055047e4a72036c039023e09c420c83d702760fd4127804d01b201b414985d70b0a0b8403c827305fa064c19b406d80d204ec01c811f04e20f5c088806d08f603640b68055047e02d414d817104420f8c4a24171807201341ea843504e20f5c10680e509e21152088c59901e901b606c816d00d2015401c811f04e208fc20c83d7009a0f5409d83f507da0414088806d02e214840f9913f041905c601c811f04e2106409d83f507da03640b884ad021e01341ea8055020a01a41eb823f02da0444036817503e63cf410641758072047c138805500d208fc94e816c82e305b401c811f00d20154138823f07ae06fc13b91468223435425381bf04ee080c0f5852109d6252a06cc16d00720414026811f07aa0364034805504e208fc20c83d702760fd41f6800b088643542f584a7257a04440df82770a422512088c00b0072041405a804d023e0f5406c84430bf2418c034813b04e20f5c2f592bd083243540b68055047e412c2eb859d0c7204440d888f7121505b603480550072047c138823f08320f5c09d83f5049e04140268dbb02da0a4c2eb859b0b0a166417082fd0326044403c8297036209fc5bf929b11f607340ba8121030105b605a806902e200e408f827107ae36ec20c804d07aa04ec1fa83ed0af204140bf81870cb206640bb800b00da05b489f81cc833310d40ac84b3081a48c486a81cd094e09fc0ba84c102d904ee01c81050216047e05a82a50071042e026811e816b00e4052c24f0b7a04ea034c03900d204142e682e9007201a40cc819f07fa175c13985cd0baa3b8c082804d04da093c1498255002218b4170859d0b32166c0c98fd903f20cdc16e8299014a042c05a419f87fa1734026826d049e099c0ce81ff04aa0b64316859d0b3226b20cec2e90209066e2e68267027a0b640648fc8833301a41fe80390baa056e20c801480d300e402680691f1a0812034c0690072093c2de803900d204ee1278105009a170408fc27107aa10542b28254823b093c1fd85bd0561029600580a482231b6419b8272816b02d40f6905103a102d61558fab01420862052c055085a2982034c03904ce014c13482d9019201a405284430bd617f4825815a80d300e41348415007202d408282d90aca013413680c900aa09540c286852096110c0058229022208bc03440b5805a0aec05a80c0822f144429540ef83a60b52040c689047500e68ff80ef007206740cf800b0336020489f821681df44e40cc40db822e03bc06d813a81f332a4371816a807300e410d803908f6015407c8111033903e623d8f5d012607f201cc00b007247fc0ce4039823e094c01c8217023a03e478f884504ea0ebc1394039823e094c22e8039080e0f240eb8845090e09cc25b84b50bae17447da81db0bb6073c0ef81f2823f44e47e9811e843745640cd821b044a00020ebc11d03ad0bae206824285d3159416c424787ae091a07dc14901f648f2149c27b0591065e0c882e9032e217414987e685d320143e9829385120c4c0e040b790e6499405b41158526193c23b81e081fb41e493f40b188ce1102001c00301610266001809880bb000c02e4037806e03f2002c00500060452053c003000a00dc05342278006089c00242938526001216cc00307020012157c037055d04e601b813885af0e3c00242d587ce0012167c00314410816001820500090b2e001833c8593000c2b88004818300dc00280030181004e0018013000905560018154815f02bc00242c58006108a15ec00306a90aee1628004856f) (ReplayFast.packedGroup 6 0x13e027800b17f9013e005871100d100fe42780bd0fc500ee047818e800b00b40024037802e06e4005813102d209b4164862d039200cc368802b00de02740ce403382d20b2410a80a901920b64939810a800b3cac00b8005014a173c02986d1003229dc15040058066005c0dc82490016000c01b8c2b000a053489c81bf0056164428d819c806f09247628c2d02c6309a019c0c9002e092479582590a0a0fec00581d102aa06642b785730ace08f406a805511c201b40f0845b0066313c0c68bec806744e45f88c6700fe481200cc02b003100b6001808a803b170c097401981d2016200bc0330b9e00cc01b8163003a154401985db006600dc034801d002e03240048169039a03cc136862d005a058c0e08f51074202443ea821d23fe376200bc03300320ffc8498095002e00ec01f814b027e024c70c80f71a1d00fe0198037002e0074064909307fe02542ed80ef03860a7401f80e509ea1f7c42e80f3063618441f8403f87fe025401980170032424c01d85db02c6388470b903902f238a40ae8d18807700dc034803b0bb6013a01dc47b006e01a41b0836d01263dc42ed91591c51005e01d816b02b2424c00e8017007e04fc8f2403f807e005c00e801900a201fc6b5922f1ae501461ff8095036a00fc00b801d006600ec0b581692126032401b80690032000c08f8cf301fe05f40f0857900a244e4701405180a249143b78da280a3043c5598ab50402164428d9007058e292a01fc01d0066058c6b44017807605ac00e80c9207200cc0b1817903120b9c178813707fe0254849814b036a176c11e803703ee05a400b803f00a2017a01fc01d007605ac81c803302c605e409b83ff0bb6019c849814b038600dc0fb817b08361f8427084930122078405b81850c7900ee1ff8095212600cc00e81cd0076012c15681dd072600fc20d85db09c2184404b80b9092607840c2863d016e35d205cc097212600cc2ed810f003a02e467981011ad635b44228d74817300740198163003235cc6b4840906be35aa04bc3ff212600fc20d80330bb600ec02582ad003a025c056c0930a15025e1ff841b0bb6052c24d829d10b500fe01d804b03ba0b9c1788017039a0ffc04a90930066058c00e803f0bb6052c0bc81b500a2058c11e90930296032401b80f300bf10642af85670ae602e4470403f819200740198037039a03cc0b18093085a08f420c825c8077073484983ff0192007405482c9014e0bd4080805f017603b201bc041037e00a40c3826d0b9e18b40394033803a0ffc0198037008206fc01480a92126025481c80cd02960a7c04b82b1018216f401d4037806600741ff803f212e0f4c3c680c5018200dc368841b09c2140c2508493037a08a40338d75015a04dc0c980b681831e3401680c0818b00cc01f878d07a6425c01680c50183029406040c587fe1b4420d8503037a0a7442c403f803a01c4034907901ea07dc01f83cd01c622c201fc07101fa01a2019c01d0066025c049803f00d241e4038809901ca10b407a83cd128902660fb87d48067007404c80c501260ffc01980a50da1031604c801d01260aec21681f70da237a204cd097005a007402081bf0152026404980a6813300742e880ab07a6425c0a88041015206fc1ff80ff039d025e00181b51d5200a404b8068807f0ffc0208029015209b48498095019a46da00ec0190006007401f80c5005200fc12980d3013103161ff80c481a701a40b980a119f2346482185d11a2d026601f825303f636dc6878523204638041f99045005100fe1ff82530016120c1e98099007e043c06980e11c3238846838e0c81c3235c245845d02cd034e1ff85090836176c368403f87fe120c0168041037e0664054826d007e0212062c09507e606d204cc00b014a0aea042c62d035e01ba01fc3ff0ba202ac7728483005a094c02081bf0152053c0d7806f03761edc0e7401d80060af40a587710a0a08ac79581d1001200a40a786d102d2173c13e81cd00aa071c1cb82a300d10066042801900160fcc1298e25005234540508e1d03a200fc70985db1a0e38ca00ccd71010a038400e8e1d085a44fc09480191a29007604283d31b7a08440a590930052087400e803c810b03140428d7101ca07dc04c81751c550216042810f00160af47128fab1c3903160428029018a35c4005877104a6389470e91631a290316087913f1a2a04040a08e252022387204cce070bb6070c6b8806907361f7a04bd07900e22032042c3ff012e425c0da4059833e01ba01fcf2b03a21b4201ec1f70f7900761e9808f00e20074216814b212600242e782c8803b0f4c0478183062e0b02001c24b00060ffc7548ee5012e00a4034801d04a241a40a58145027e36dc6aa84b119f10076001824b1d5200a403483ff012e3b946de874d028a052c6b88e1d01264564712400380ba000c148824b003a095c04280d3033200f40d380c502de174404c803f00b1031612b8283018a03ac0d440d384ae01a200ec05d01a6007201ec041037e066401582c904da03240e6819d05ea082410780ed007a01bc05d827f0509034e06980030522092c08e8041037e00ac16481cd05ea0824107816f050a01ba08ec05d000601a4718811d0186002c0b68e2501f211d4719411d8e8e0172069c05d0302174402c824b0522034c71284e90b9e217c3da8e2a81a7))) (q (q (ReplayFast.packedGroup 6 0x176025804120e63d54185818e80af05a4054802921263aa405380cd04f603fc14f4037800a00540618060806302941fd86d1026206fc2de80e700860a7a00fc28903810076029826d22f202a200cc28901690016000803100ba00cc02080a902b209b41fd800b037e007479581870a0a096423d819100a600dc05585d1003e073c001845b00ae001404b807b09d20a84074801900de01241548164800b0004018805d006e17441fd8041037e3cac0c380ab039e116c01980a902b20964029806b003200141508aa11f6e2a02035c0310082000412c80a9029e017401b85d107f606fc79581870156073c3db8057004e09b409c80330006002c007823d0a0a014c024850700ea10fc1504057806600c40df800100ba00dc001819108f6007c2e88f2b0082003c02b800b047a09b41fd801d030e1414015806b2202012404282b5011a13a40a1408d930a12d44cb4085800200c402e81bf006e00cc01580491e56440403585d107f601040c380ab039e116c0018259032211ec00f80a902b209b4005801d0a0a014c04b807b1b7613a415081650612259a02ec0290ee100de0008f2b04b200c4019818702aa00dc001805d057e31ac6f18c6c80f72c340468a7e806f061c01b405d80023cac018818700660554020800f00ae09b402e81be80eb44040d9807513122614776844d132a25f489188b680bb073431681b9006e440402e80758a3a3e0c38a405d923e4adc4be40338062010413681bf0b9a18b400085050b9a00c402080a9029e06fc12c82c9041e00cc015806f004e06bc7df81ac8067000479580310082003c02b85050b9a0b2417a81bf041e01d42eb8187039a064c1fd826d04b204e4005801d0066017419b896d1c160b4419d40338066000479580310082003c02b85050b9a0b2417a81bf041e01d42eb8187039a064c02a80a902b209b41fd800b003a09642d081b702921d2c22d8085012201ec04bcc6f1f6e353203dc8fb043e01ec6104091801603ec0488097043e01ec60c40978842318a048c09100f630b2048c21f00f6307c7f98c16810b00041fd85050062173402a81b700820b2417a8f2b001e015c0df820f00ea175c0c3800b04da007412c827301f60b3c16584e900f6036a03ac0530cea166c2cf851903fd01761fd804104da096409c81bf0b9a07342eb80a9036204ac5bf83771dea461a019c0310bae00047958187037e14142e681cd0326003c0634031800200c42ea8f2b01e21b42018c191002e00b400a4001801600041fe85d7006201042ea80a904fe06540ac85cd00aa00cc02e892700ea38a44378d4080eb138c72590551a6101760228e8880670004018800b008209fc2e680550152056401980451d0634f48a78c5e80670004018800b008209fc2ea83fd0bae06542e68055015205640df827d006613bc02e8073131e24a47f98fb517e101ce7d5824080bb13bc82a81331f56121c6978d4507c20f948a840339c5200cc7258c568067138c72590551a6d00c60c8805d002a00c40399051006501ce910827e8067212404440318322017400a8001006604442a6842d0bae02240bb8817024200c401d831904fe23f443e405d8002175c005825301ae3b8c02e80730212048c32f8fab1c5101ce44e80e3026a1c8c67f405d84a6343c000834b01ad000600b80010322002c0168c5d002a319402084e304fe486c5fa4055808202a413681bf00520214849400180aa0004034807500d20104054815904fe002c7da821880031d8c0c880550b16017400b8081008202a40a7827f04da006400580530002023c1318a6b22c629f2000c763032201542c5805d002e0204015800b00e6003c53a8a71184e0004615405d80aa064402e807f00ea020600a825700c101d602a807f08ba138c02080a904fe05640408e4b125201d400782ea81033eac02a407f8b16005a03ac929014a263a02ec58b00160174128807500fe01040548159002e3ed47cf8bf080ff09442c581910116017a03ac19104a609fc02080618116005202ec00b00ba33fc129876318310176050804123da02a202ac58b0322015402e805f802e005202ec0550ec601a202ac04104fe162c00b80031a1e3e2461440518aca09e2019c04f002a175401980550da204c4082827f00ba017c28285cd00a1017e2e68e8880bb02240908d1280ab17341348e93227239d2019c5d507fa175c0338e2308ea38ba00ac04f17fa01546168033002a4094613405b98a644e46324015802a30bc00a804d04fe00cc02a805b00ba492202dc57b18c648c45f94015820a00cc2d480150a0a0146174819a802b0ff402a80150bae013413f826d049e041401985a902be018406c81e121aa073431685790326014461681110ee6251c80f909880a331640408c60806700cc05280511852015402d403380a2015462f803300b71b44795403380a2317c282804d020a0b64019856503350146028804d020a09fc0ac80a51f6a2fda028c05f2272016c2e680510ba238a202fcc550b9a314c2e8823280ab01d402a805f08ba138c242807f012217541238c710bb6196c63a407f80ea015402f84e308ba103461383d70485017e02f807f23a60244338824718bd02462e78c5480ff01fc2ea8c5280ff19c4367405f80be0134338827f17dd017e626825917d9015603a8163189d0146632805d02e5) (ReplayFast.packedGroup 6 0x92c018800300b202ac04780350b3e032a01ac0470d4601641708ef9000a01e4005800307fa004401a824b00623b94015806904c210647ba8bfc80b30084023800b00060ff411886a3049600c478480558b9a017416440478016175400140358112002c01a8069000a049406140458042142a01ac00b008e00d402285cd000500d60058005008e01541d086a3006a13d402c4035804200d42c6885a80b300c4023800b000a01541d08021008202a40ac802b00a6022408981ab01ba01bc017808f04b6343a02ac021018607aa023c0410152002c0028659008e030c27790551bce047c0fe40478cb213cc096848c80630084018800b0502000c1fe86590b36078422d8f2e80630084005800307fa08c4002824b0d463aa48b880d7001200c417f832f02d23f5419a4045804201140f7403f803e00641898076801700840008047007e002c010809300420ffc03286a30a16019c046806c8017008401f80470d46002c03d850b010a023402a806900fa217202ac05500b1023601087c0810b13bc01084f509d2365203ec6a3053a00da03dc021013e054c03e400b807e011c03d8085001602340fb805580aa06fa046c07b0d460214005806701f2170c20a8a35037d0216042807b0d4601f403386eb07fa0dcc02481f103ce07a41668285082a28d4037407d804201f2042c02100f61a8c1b6808500fb08b403e4085a25e24fc0b5407b80421a8c0568021085a220442d86af10ed016601086a300b201d6285806d80da219c43286a710b901b603688a10d6a2242036c6a90d5e223a02cc021001608b478688010ff21aa43ff403f808e1a8c12282890386007c1468363062a0c4c02c8063007d01961378016807f008421686a30a1600fc42540638042024a02cc0210126008400f8313062a0a5428588712591015635185c301f101460108f0c808f014441c805510521abc023883080ab014441c80050d46007c18a882b106e1aac20c883080a31a8c02880118022019a028c4151055004607786970022170c269816a808f1064415400b8042002c04d403585ca0bc40e0403186ca070a010c021006215b401a4021800a00840238bfc80430084016404d815e0dda01ac005006207dc02a804d04960fec00280310042016401a8659046201443ed836905a618643ea867d0222176c2e88da523ea369a028c0350fa201340028051067e12e43ef4051806a0164026802100a2018c0bf8e0b1c0613a4059406380c6153402883630fbe1f84032856f0fd501963f0803100d2001401080b300861adc6d78dad20863c1a031c051000a1b943f5806300621f84021828e80c7382c3198d8680a3001401885db0ce605d46c3403580b21f4402683fb000a00c43f6813b00c61f6c1a480350a06176c20d84ad095604c4368846d00a202a406c81370ac6019201ac3fb000a00c403387ef006a1f7c03d81c2806b188c15c803105f60dec4ff86f7006a0b6a031c13b0fda01643e8804d07f6001423d806d00c60cbc1a281c30fbd01b609d83fb000a140c2ed85d1083612b4098912908d609b4054906305161b62031c0671fb61fbc3f586a50c86181c705866506ba1c3c3ef8f01060627fa02cc04d006201a41fd800508f6018c02c832f00ea1f9c27b80670fde01ec3ef83a1010a1fb4321806d06ae3f6c3ee87eb0c0e1994378870880db0fec03a87e7010a1f8c247806d03c1021603a87e709321f8a036c06307f601d43f384f700ce1fbc3f6803100d20014026805900f61f7c1cc83a1065e008423d87db0c161c142d4806c80f70cbc0348019003e0c541ae83630faa1fac3ed87ed022208741a64075800a018c02c87d1009a0fec27081a30206065c25c801f1116493409b4063809a0fec00285030bb6174420d8103026212e4256888b08da089a02cc1c3053a1f7a026c04d00ab038c018404d8fae008400140478042005a021c0a50b9e1b42018c0050062010413681bf030e173c164862d00f500c602083fb008e033c021841b006247641644047809a010e28184f7008209b405481bf07f6008420c8047045216f4021404d837e010413680a907f6008400b841b032a013411e8055009200ac066806f006218b202ac00310621f5c226882e809b0fec0108003002e0ac42de904b039a045c05180630372234a019c04101ea0794015806e805f00ac02c4021804200bc2ea86d1000a07dc51a402f8baa01d41338021009a173401782d8804300cc20080210baa0652010c0410b9a01542eb81bf04da0b24010862d034a397a03dd1d900ed015602a85d70386034423680410b9a10040df8061023204540f0829304da07342ce859b011e47640b0833700de382c01582d10389015602085d700431734010404d8b9a10042eb85d50586497c026804100aa0654010c0a9044e01ec010404d858617542eb8ee301ae01a40389079010a070c02686d1046e24bc1ce8d74809b0b0c92f8ee301ae1734200804d04ce093c08282d9054a09b411381cd0aca042c15b82d103fe16740e24085858617542eb85cd1f62051c79585a516fe049c16c86d0808f3b0409b804700ee00ac905407b8c5e450c05880a3083e04f2017c04d04da041412785cd080215940f081ff120e16642ce82650c5a12b425381f9041e4ab4017802680eb10040ad40618baa01840df406b862a007a030c1cd0325)) (q (ReplayFast.packedGroup 5 0x13c407281070059004e0098019003e009c0b88014803347fc0b18028802701fc003c013003e001c3298018800f006400a80051dc6035c0348d55043a0934003402180420092023c021010500260048e288087014c12d403d804210b201dc009181d0006000885a806f000442e403580022772018c00113a100b600081aa8053008470640278042316a00cc5d5004e001400c8bfd1dc601c401e4027804201a408890791dc6316a00cc0e5000a0064011c021185100667718018803f021c3a3803700d1004e0168017002600840008c5d002a319427380e500b604140ac81aa8027008400b801518ba027c2588bf4800300840008013085a06440fb9274803301a403890790131004e00081910082018c0098019002d004e00985d7003e00842168003009220b200fc001032200ac0df80130ba2010413682c90c5a476403740138042000414e80110026008c0498021001202fa009c021001200040c880df012610b428581f71c5213ac46e40119fa600240108e20800300840008013065e007c0088bfc803f1c440098069003e046c011c3ff0052019404a401f805a00242eb82728027043400f8d670026138401180210b5a35aa011c02309fa35b2011c021001213846ce850b009e04044fe905319e5004e00f8013006e0ffc021841a8027007c0118397004e359c01080091b5e367401b83ff08361dbc3e18dad1c52175416b86d1002636a2011c01f0042359c2eb85d10bb6008c6cc8d9b068e365a011cd670046496402f4027801200842f285ef0c5218ac55c80270db2175c34140278012072c55c84fd22722ada00fc0211ace006c00f8087004606e40ab401f8042007c00b8c04803f008c00b8c0b0cc248545fd81990efe302200dc0090bae35d200cc5d500ad004606b801680170c540e040098d46002c00185cd001201840028009003e06fa004c06300d21a8c005800307fa00440188009000a006c00c806b04be208a00dc0210d46002c00183fd002200c40028074801300840008027003600240b4801f8062002c351800307fa173400881cd003e0fc200dc01b0016092c00185cd0baa032c0478054804f006c005824b0d4644d40d0401b8016092c01886a300060ff42e685290a4e004401a801b001207d40b480a9059207340138079052e06c413f804c804f1a8c31d8026806b1a8c005800307fa004401885cd011e3c8c164804100760c441f8401b8042002c12580030b9a149c1fe86a300360b247a98efd006a0c24000801e806b1a8c008802780620fc200dc0210016000c1fe85250a52012c17a81c9004e006c000820b05ea0ff40298a3708de16640f040318016) (ReplayFast.packedGroup 3 0xc04580008007002c001400180c600140008c2a800b002c00b4001800a011c0038015001200440c3803d000a003c00683a500010036003800b002601bc006802b00661562009c015000e002c0478043005e0c4407a871500690046002802300a201ca007c02114dd00260048015000e004c01e803113d21b541d289ef00ee233c0478311089e00744f3400b8bae00260028011001200ec00d8016801300640038005007a018c004804509d600dc01f82950016340400791ea8033004c13640158152004e0208007800e162c00b8015007202043298012802b01a400a80070b161d8c02f40158026))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28846 : (runProg 6 (evenMask 217) (s28846,get4 s28846 0) p28846).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z578 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z583 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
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
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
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
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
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
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2244 := (m.lowC 43 0 [42, 41, 47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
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
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2441 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2447 := (m.upC 47 0 [45, 43, 63] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3069 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4277 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 41] [4] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 41, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 28, 49] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 31, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 49, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [42, 50, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6167 := (m.poolC false [6, 63] [58] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6350 := (m.poolC false [17, 20] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6355 := (m.poolC false [17, 23] [58] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 29] [24] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 51] [24] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 51] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6692 := (m.poolC false [51, 53] [58] 0 1 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [12, 20, 29] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 20, 45] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 29, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 29, 45] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 29, 46] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 45, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 46, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h10 h21 h34 h36 h38 h44 h72 h74 h85 h98 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u34 (R u10 (R u1 Z44 1) 10) 34)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u42 := (R u44 (R u34 (R u10 Z2132 10) 34) 44)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have u162 := (R (R (R (R u34 (R (R Z1734 u2 2) u33 33) 34) u36 36) u38 38) u42 42)
  have u194 := (R u162 Z3632 162)
  have u195 := (R u162 Z3633 162)
  have u197 := (R u162 Z3635 162)
  have u199 := (R u162 Z3637 162)
  have u201 := (R u162 Z3639 162)
  have u202 := (R u201 Z3756 201)
  have u180 := (R Z3799 u202 202)
  have u182 := (R Z3816 u202 202)
  have u200 := (R u199 Z3823 199)
  have u183 := (R Z3824 u202 202)
  have u198 := (R u197 Z3854 197)
  have u193 := (R u194 Z3866 194)
  have u196 := (R u195 Z3868 195)
  have u132 := (R Z3352 u196 196)
  have u134 := (R Z3375 u198 198)
  have u135 := (R Z3382 u193 193)
  have u138 := (R Z3417 u200 200)
  have u141 := (R Z3441 u193 193)
  have u144 := (R Z3470 u196 196)
  have u146 := (R Z3495 u202 202)
  have u152 := (R Z3546 u196 196)
  have u158 := (R Z3601 u198 198)
  have u163 := (R Z3642 u193 193)
  have u165 := (R Z3661 u193 193)
  have u169 := (R Z3697 u193 193)
  have u172 := (R Z3726 u196 196)
  have u174 := (R Z3745 u198 198)
  have u175 := (R Z3750 u193 193)
  have good : Claims4 f s28846 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z4767 u8 8) u72 72),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z935,(R Z5776 u36 36),Z935,Z935⟩,⟨(R u101 Z1939 101),Z6935,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u121 Z2944 121),(R (R Z7582 u21 21) u85 85),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),(R (R (R Z4875 u8 8) u42 42) u72 72),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1180,Z6092,Z1180,Z1180⟩,⟨Z2339,Z7062,Z2339,Z2339⟩,⟨Z3208,Z7834,Z3208,Z3208⟩⟩,⟨⟨Z650,(R Z5106 u42 42),Z650,Z650⟩,⟨(R u27 Z1400 27),Z6600,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2471,Z7316,Z2471,Z2471⟩,Z3830⟩,⟨⟨Z768,(R Z5479 u42 42),Z768,Z768⟩,⟨(R u27 Z1572 27),Z6803,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u101 Z2729 101),Z7432,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z4396⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z4796 u8 8) u72 72),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1005,Z5820,Z1005,Z1005⟩,⟨(R u121 Z2096 121),Z6958,(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 (R u27 Z3003 27) 57),(R (R Z7622 u21 21) u85 85),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R (R Z323 u8 8) u135 135),(R (R Z4903 u8 8) u72 72),(R (R Z323 u8 8) u135 135),(R (R Z323 u8 8) u135 135)⟩,⟨(R (R (R Z1224 u8 8) u56 56) u152 152),Z6284,(R (R (R Z1224 u8 8) u56 56) u152 152),(R (R (R Z1224 u8 8) u56 56) u152 152)⟩,⟨Z2371,Z7083,Z2371,Z2371⟩,Z3263⟩,⟨⟨Z680,Z5327,Z680,Z680⟩,⟨Z1476,(R (R Z6718 u21 21) u85 85),Z1476,Z1476⟩,⟨(R u34 Z2557 34),Z7338,(R u34 Z2557 34),(R u34 Z2557 34)⟩,(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z790,(R (R Z5542 u36 36) u42 42),Z790,Z790⟩,⟨Z1626,Z6826,Z1626,Z1626⟩,⟨(R u120 Z2792 120),Z7480,(R u120 Z2792 120),(R u120 Z2792 120)⟩,(R Z4592 u42 42)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4819 u8 8) u72 72),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1037,Z5866,Z1037,Z1037⟩,⟨(R Z2217 u108 108),Z6981,(R Z2217 u108 108),(R Z2217 u108 108)⟩,⟨(R Z3103 u108 108),Z7658,(R Z3103 u108 108),(R Z3103 u108 108)⟩⟩,⟨⟨(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R Z4969 u36 36),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z481 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6355,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2404 u175 175),Z7109,(R Z2404 u175 175),(R Z2404 u175 175)⟩,(R u120 Z3298 120)⟩,⟨⟨Z706,(R Z5382 u42 42),Z706,Z706⟩,⟨Z1513,Z6743,Z1513,Z1513⟩,⟨Z2639,Z7388,Z2639,Z2639⟩,(R (R Z4026 u8 8) u72 72)⟩,⟨⟨(R Z825 u72 72),(R Z5611 u36 36),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6876,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u120 Z2839 120),Z7501,(R u120 Z2839 120),(R u120 Z2839 120)⟩,Z4670⟩⟩,⟨⟨⟨Z175,(R (R Z4854 u8 8) u72 72),Z175,Z175⟩,⟨Z1132,Z6022,Z1132,Z1132⟩,⟨(R u37 Z2284 37),Z7026,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3178,Z7721,Z3178,Z3178⟩⟩,⟨⟨(R u44 (R u10 Z578 10) 44),(R Z5026 u42 42),(R u44 (R u10 Z578 10) 44),(R u44 (R u10 Z578 10) 44)⟩,⟨(R u91 Z1380 91),(R (R Z6440 u21 21) u85 85),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2435,Z7159,Z2435,Z2435⟩,Z3512⟩,⟨⟨Z733,(R Z5421 u36 36),Z733,Z733⟩,⟨Z1540,(R (R Z6780 u21 21) u85 85),Z1540,Z1540⟩,⟨(R u120 Z2680 120),Z7408,(R u120 Z2680 120),(R u120 Z2680 120)⟩,Z4130⟩,⟨⟨(R (R Z909 u2 2) u146 146),Z5735,(R (R Z909 u2 2) u146 146),(R (R Z909 u2 2) u146 146)⟩,⟨(R u37 Z1879 37),Z6898,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u120 Z2907 120),Z7556,(R u120 Z2907 120),(R u120 Z2907 120)⟩,(R (R (R Z4741 u8 8) u36 36) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4775 u8 8) u42 42) u72 72),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u91 Z967 91),(R Z5789 u42 42),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1970 37),Z6942,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u57 Z2950 57),(R (R Z7586 u21 21) u85 85),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R Z4883 u8 8) u72 72),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z269 u2 2) u8 8) u38 38) u134 134)⟩,⟨Z1194,Z6114,Z1194,Z1194⟩,⟨(R (R Z2353 u38 38) u174 174),Z7066,(R (R Z2353 u38 38) u174 174),(R (R Z2353 u38 38) u174 174)⟩,⟨Z3219,Z7838,Z3219,Z3219⟩⟩,⟨⟨Z668,(R Z5158 u42 42),Z668,Z668⟩,⟨(R u91 Z1421 91),Z6680,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u104 Z2481 104),(R (R Z7320 u21 21) u85 85),(R u104 Z2481 104),(R u104 Z2481 104)⟩,Z3873⟩,⟨⟨Z773,Z5488,Z773,Z773⟩,⟨(R u91 Z1586 91),(R (R Z6807 u21 21) u85 85),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2748 u85 85),Z7442,(R Z2748 u85 85),(R Z2748 u85 85)⟩,Z4444⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z4802 u8 8) u72 72),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1016,Z5831,Z1016,Z1016⟩,⟨(R u121 Z2109 121),(R (R Z6965 u21 21) u85 85),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R (R Z7626 u21 21) u85 85),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R Z4912 u42 42),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u120 Z1231 120),(R (R Z6298 u21 21) u85 85),(R u120 Z1231 120),(R u120 Z1231 120)⟩,⟨Z2377,Z7091,Z2377,Z2377⟩,Z3268⟩,⟨⟨(R u10 Z684 10),Z5339,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨Z1496,Z6725,Z1496,Z1496⟩,⟨Z2585,Z7344,Z2585,Z2585⟩,(R (R Z3996 u8 8) u72 72)⟩,⟨⟨(R (R Z799 u8 8) u144 144),(R Z5548 u36 36),(R (R Z799 u8 8) u144 144),(R (R Z799 u8 8) u144 144)⟩,⟨Z1643,Z6835,Z1643,Z1643⟩,⟨Z2806,Z7485,Z2806,Z2806⟩,(R Z4612 u42 42)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z4825 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1041,Z5966,Z1041,Z1041⟩,⟨Z2222,Z6989,Z2222,Z2222⟩,⟨(R u121 Z3136 121),Z7676,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u27 Z518 27),(R Z5002 u36 36),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u10 Z1324 10),Z6390,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2412,Z7115,Z2412,Z2412⟩,Z3303⟩,⟨⟨Z713,(R Z5388 u42 42),Z713,Z713⟩,⟨Z1519,Z6765,Z1519,Z1519⟩,⟨Z2645,Z7392,Z2645,Z2645⟩,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨(R u65 Z859 65),Z5640,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R (R (R Z1787 u33 33) u36 36) u163 163),Z6881,(R (R (R Z1787 u33 33) u36 36) u163 163),(R (R (R Z1787 u33 33) u36 36) u163 163)⟩,⟨Z2847,Z7509,Z2847,Z2847⟩,Z4722⟩⟩,⟨⟨⟨Z182,(R (R (R (R Z4859 u8 8) u36 36) u42 42) u72 72),Z182,Z182⟩,⟨Z1138,Z6030,Z1138,Z1138⟩,⟨(R u101 Z2307 101),Z7030,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3192,Z7784,Z3192,Z3192⟩⟩,⟨⟨Z608,Z5037,Z608,Z608⟩,⟨(R u91 Z1384 91),Z6450,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u44 Z2441 44),Z7166,(R u44 Z2441 44),(R u44 Z2441 44)⟩,Z3570⟩,⟨⟨Z751,Z5441,Z751,Z751⟩,⟨Z1544,Z6787,Z1544,Z1544⟩,⟨(R u120 Z2686 120),(R (R Z7414 u21 21) u85 85),(R u120 Z2686 120),(R u120 Z2686 120)⟩,Z4210⟩,⟨⟨Z920,(R (R Z5754 u36 36) u42 42),Z920,Z920⟩,⟨(R u101 Z1890 101),Z6920,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u121 Z2932 121),Z7563,(R u121 Z2932 121),(R u121 Z2932 121)⟩,(R (R Z4745 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4786 u8 8) u72 72),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z977 91),(R Z5795 u42 42),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1974 37),(R (R Z6946 u21 21) u85 85),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2975 121),(R (R Z7601 u21 21) u85 85),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨(R Z294 u72 72),(R (R Z4888 u8 8) u72 72),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1198 u85 85),Z6158,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2358,Z7070,Z2358,Z2358⟩,⟨Z3240,Z7843,Z3240,Z3240⟩⟩,⟨⟨(R u10 Z672 10),Z5184,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R u91 Z1425 91),Z6698,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u121 Z2519 121),(R (R Z7327 u21 21) u85 85),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3880⟩,⟨⟨Z777,Z5493,Z777,Z777⟩,⟨(R u91 Z1596 91),(R (R Z6814 u21 21) u85 85),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R (R (R Z2776 u38 38) u56 56) u182 182),Z7458,(R (R (R Z2776 u38 38) u56 56) u182 182),(R (R (R Z2776 u38 38) u56 56) u182 182)⟩,Z4542⟩⟩,⟨⟨⟨Z88,(R (R Z4806 u8 8) u72 72),Z88,Z88⟩,⟨Z1026,Z5845,Z1026,Z1026⟩,⟨(R (R Z2168 u74 74) u98 98),(R (R Z6969 u21 21) u85 85),(R (R Z2168 u74 74) u98 98),(R (R Z2168 u74 74) u98 98)⟩,⟨(R u44 Z3066 44),(R (R Z7630 u21 21) u85 85),(R u44 Z3066 44),(R u44 Z3066 44)⟩⟩,⟨⟨Z406,Z4946,Z406,Z406⟩,⟨(R u120 Z1240 120),Z6316,(R u120 Z1240 120),(R u120 Z1240 120)⟩,⟨Z2381,(R (R Z7096 u21 21) u85 85),Z2381,Z2381⟩,Z3276⟩,⟨⟨(R u10 Z688 10),Z5366,(R u10 Z688 10),(R u10 Z688 10)⟩,⟨Z1501,Z6729,Z1501,Z1501⟩,⟨(R Z2591 u98 98),Z7366,(R Z2591 u98 98),(R Z2591 u98 98)⟩,(R (R (R Z4010 u8 8) u36 36) u72 72)⟩,⟨⟨Z806,(R Z5558 u42 42),Z806,Z806⟩,⟨Z1649,Z6853,Z1649,Z1649⟩,⟨(R (R Z2827 u56 56) u183 183),(R (R Z7489 u21 21) u85 85),(R (R Z2827 u56 56) u183 183),(R (R Z2827 u56 56) u183 183)⟩,Z4632⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4830 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1108,Z5975,Z1108,Z1108⟩,⟨(R u44 Z2242 44),Z7005,(R u44 Z2242 44),(R u44 Z2242 44)⟩,⟨(R u121 Z3143 121),Z7680,(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨(R u91 Z548 91),(R Z5013 u36 36),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R Z1354 u74 74),(R (R Z6404 u21 21) u85 85),(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨Z2421,Z7124,Z2421,Z2421⟩,(R u120 Z3307 120)⟩,⟨⟨(R Z720 u74 74),Z5402,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1528,Z6770,Z1528,Z1528⟩,⟨Z2651,Z7396,Z2651,Z2651⟩,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z894,(R (R Z5708 u36 36) u42 42),Z894,Z894⟩,⟨(R Z1813 u103 103),Z6887,(R Z1813 u103 103),(R Z1813 u103 103)⟩,⟨(R u120 (R u104 Z2893 104) 120),Z7518,(R u120 (R u104 Z2893 104) 120),(R u120 (R u104 Z2893 104) 120)⟩,(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R (R Z4866 u8 8) u36 36) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1142 u85 85),(R (R Z6049 u21 21) u85 85),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u101 Z2316 101),Z7034,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3198,Z7788,Z3198,Z3198⟩⟩,⟨⟨(R (R Z615 u74 74) u108 108),Z5056,(R (R Z615 u74 74) u108 108),(R (R Z615 u74 74) u108 108)⟩,⟨(R u91 Z1389 91),Z6482,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u44 Z2448 44),Z7171,(R u44 Z2448 44),(R u44 Z2448 44)⟩,Z3589⟩,⟨⟨Z755,Z5458,Z755,Z755⟩,⟨Z1548,Z6792,Z1548,Z1548⟩,⟨(R u120 Z2691 120),(R (R Z7420 u21 21) u85 85),(R u120 Z2691 120),(R u120 Z2691 120)⟩,Z4250⟩,⟨⟨Z926,(R (R Z5759 u36 36) u42 42),Z926,Z926⟩,⟨(R u101 Z1898 101),Z6927,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u121 Z2936 121),(R (R Z7569 u21 21) u85 85),(R u121 Z2936 121),(R u121 Z2936 121)⟩,(R (R Z4751 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4791 u8 8) u72 72),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z985,(R Z5800 u42 42),Z985,Z985⟩,⟨(R u120 (R u104 Z2054 104) 120),Z6954,(R u120 (R u104 Z2054 104) 120),(R u120 (R u104 Z2054 104) 120)⟩,⟨(R u121 Z2979 121),(R (R Z7618 u21 21) u85 85),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z298,(R (R Z4893 u8 8) u72 72),Z298,Z298⟩,⟨Z1202,Z6166,Z1202,Z1202⟩,⟨Z2367,Z7079,Z2367,Z2367⟩,⟨Z3258,Z7849,Z3258,Z3258⟩⟩,⟨⟨(R u10 Z676 10),Z5221,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u91 Z1429 91),Z6710,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2537,(R (R Z7331 u21 21) u85 85),Z2537,Z2537⟩,(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z783,(R Z5511 u36 36),Z783,Z783⟩,⟨Z1614,Z6820,Z1614,Z1614⟩,⟨(R u120 Z2780 120),Z7476,(R u120 Z2780 120),(R u120 Z2780 120)⟩,(R (R Z4556 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z4812 u8 8) u72 72),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1031,Z5852,Z1031,Z1031⟩,⟨(R u44 Z2175 44),Z6977,(R u44 Z2175 44),(R u44 Z2175 44)⟩,⟨(R Z3099 u108 108),Z7654,(R Z3099 u108 108),(R Z3099 u108 108)⟩⟩,⟨⟨(R u65 Z450 65),Z4963,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6348,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2392,(R (R Z7103 u21 21) u85 85),Z2392,Z2392⟩,(R u120 Z3292 120)⟩,⟨⟨Z699,(R (R Z5373 u36 36) u42 42),Z699,Z699⟩,⟨Z1507,(R (R Z6735 u21 21) u85 85),Z1507,Z1507⟩,⟨Z2600,Z7384,Z2600,Z2600⟩,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z815,Z5587,Z815,Z815⟩,⟨Z1656,Z6871,Z1656,Z1656⟩,⟨(R u120 Z2833 120),(R (R Z7496 u21 21) u85 85),(R u120 Z2833 120),(R u120 Z2833 120)⟩,Z4662⟩⟩,⟨⟨⟨(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4849 u8 8) u36 36) u72 72),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z163 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1112,Z6014,Z1112,Z1112⟩,⟨(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),Z7022,(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2249 u36 36) u42 42) 44) u172 172)⟩,⟨Z3158,Z7702,Z3158,Z3158⟩⟩,⟨⟨(R u91 Z557 91),(R Z5020 u36 36),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1358 u74 74),(R (R Z6432 u21 21) u85 85),(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨(R Z2430 u103 103),Z7141,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3313⟩,⟨⟨Z724,Z5411,Z724,Z724⟩,⟨Z1534,Z6776,Z1534,Z1534⟩,⟨(R (R (R Z2670 u36 36) u56 56) u180 180),Z7402,(R (R (R Z2670 u36 36) u56 56) u180 180),(R (R (R Z2670 u36 36) u56 56) u180 180)⟩,Z4100⟩,⟨⟨(R (R Z904 u2 2) u146 146),(R Z5715 u36 36),(R (R Z904 u2 2) u146 146),(R (R Z904 u2 2) u146 146)⟩,⟨(R u104 Z1851 104),Z6892,(R u104 Z1851 104),(R u104 Z1851 104)⟩,⟨(R u120 (R u104 Z2901 104) 120),Z7538,(R u120 (R u104 Z2901 104) 120),(R u120 (R u104 Z2901 104) 120)⟩,(R (R Z4737 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R (R (R Z4870 u8 8) u42 42) u72 72),(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R Z1146 u85 85),Z6068,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2325,(R (R Z7055 u21 21) u85 85),Z2325,Z2325⟩,⟨Z3204,Z7794,Z3204,Z3204⟩⟩,⟨⟨(R Z643 u141 141),Z5082,(R Z643 u141 141),(R Z643 u141 141)⟩,⟨(R u91 Z1393 91),Z6586,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2464,(R (R Z7307 u21 21) u85 85),Z2464,Z2464⟩,Z3615⟩,⟨⟨Z760,(R Z5472 u36 36),Z760,Z760⟩,⟨Z1552,Z6797,Z1552,Z1552⟩,⟨Z2700,Z7428,Z2700,Z2700⟩,(R Z4334 u42 42)⟩,⟨⟨Z931,(R Z5765 u36 36),Z931,Z931⟩,⟨(R (R u101 Z1904 101) u103 103),Z6931,(R (R u101 Z1904 101) u103 103),(R (R u101 Z1904 101) u103 103)⟩,⟨(R u121 Z2940 121),(R (R Z7575 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩,(R (R Z4757 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4770 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z936,(R Z5778 u36 36),Z936,Z936⟩,⟨(R u101 Z1940 101),Z6937,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R u121 Z2945 121),(R (R Z7583 u21 21) u85 85),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),(R (R Z4877 u8 8) u72 72),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1182,Z6094,Z1182,Z1182⟩,⟨Z2345,Z7063,Z2345,Z2345⟩,⟨Z3209,Z7835,Z3209,Z3209⟩⟩,⟨⟨Z654,(R (R Z5148 u36 36) u42 42),Z654,Z654⟩,⟨(R u27 Z1401 27),Z6656,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u104 Z2475 104),Z7317,(R u104 Z2475 104),(R u104 Z2475 104)⟩,Z3835⟩,⟨⟨Z770,Z5481,Z770,Z770⟩,⟨(R u91 Z1580 91),Z6804,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u101 Z2732 101),Z7435,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z4402⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4797 u8 8) u72 72),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1008,Z5822,Z1008,Z1008⟩,⟨(R u121 Z2100 121),(R (R Z6959 u21 21) u85 85),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7623 u21 21) u85 85),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R (R Z324 u8 8) u135 135),Z4907,(R (R Z324 u8 8) u135 135),(R (R Z324 u8 8) u135 135)⟩,⟨(R (R (R Z1225 u8 8) u56 56) u152 152),Z6286,(R (R (R Z1225 u8 8) u56 56) u152 152),(R (R (R Z1225 u8 8) u56 56) u152 152)⟩,⟨Z2374,Z7086,Z2374,Z2374⟩,Z3264⟩,⟨⟨Z681,Z5333,Z681,Z681⟩,⟨Z1483,Z6719,Z1483,Z1483⟩,⟨(R u34 Z2560 34),Z7339,(R u34 Z2560 34),(R u34 Z2560 34)⟩,(R (R Z3984 u8 8) u72 72)⟩,⟨⟨Z793,(R Z5544 u36 36),Z793,Z793⟩,⟨Z1628,Z6827,Z1628,Z1628⟩,⟨(R u120 Z2793 120),Z7481,(R u120 Z2793 120),(R u120 Z2793 120)⟩,(R Z4594 u42 42)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4820 u8 8) u72 72),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1038,Z5867,Z1038,Z1038⟩,⟨(R Z2219 u108 108),Z6983,(R Z2219 u108 108),(R Z2219 u108 108)⟩,⟨(R u57 Z3106 57),Z7673,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R Z4970 u42 42),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z483 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6358,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R Z2406 u175 175),Z7112,(R Z2406 u175 175),(R Z2406 u175 175)⟩,(R u120 Z3299 120)⟩,⟨⟨Z707,(R Z5383 u42 42),Z707,Z707⟩,⟨Z1515,Z6744,Z1515,Z1515⟩,⟨Z2641,Z7389,Z2641,Z2641⟩,(R (R Z4028 u8 8) u72 72)⟩,⟨⟨(R Z827 u72 72),(R Z5617 u42 42),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6878,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u120 Z2841 120),Z7503,(R u120 Z2841 120),(R u120 Z2841 120)⟩,Z4672⟩⟩,⟨⟨⟨Z176,(R (R Z4856 u8 8) u72 72),Z176,Z176⟩,⟨Z1133,Z6024,Z1133,Z1133⟩,⟨(R u37 Z2285 37),Z7027,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨Z3180,Z7723,Z3180,Z3180⟩⟩,⟨⟨(R u44 (R u10 Z580 10) 44),(R Z5027 u42 42),(R u44 (R u10 Z580 10) 44),(R u44 (R u10 Z580 10) 44)⟩,⟨(R u91 Z1381 91),(R (R Z6442 u21 21) u85 85),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u44 Z2436 44),Z7160,(R u44 Z2436 44),(R u44 Z2436 44)⟩,Z3563⟩,⟨⟨Z739,Z5431,Z739,Z739⟩,⟨Z1541,Z6781,Z1541,Z1541⟩,⟨Z2681,Z7410,Z2681,Z2681⟩,Z4146⟩,⟨⟨Z910,Z5736,Z910,Z910⟩,⟨(R u37 Z1880 37),Z6900,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u57 Z2929 57),Z7557,(R u57 Z2929 57),(R u57 Z2929 57)⟩,(R (R (R Z4742 u8 8) u42 42) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4777 u8 8) u72 72),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z970 91),(R Z5790 u42 42),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1971 37),Z6943,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u57 Z2953 57),(R (R Z7587 u21 21) u85 85),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R Z4884 u8 8) u72 72),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134),(R (R (R (R Z270 u2 2) u8 8) u38 38) u134 134)⟩,⟨(R Z1195 u85 85),(R (R Z6118 u21 21) u85 85),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R (R (R Z2354 u38 38) u42 42) u174 174),Z7067,(R (R (R Z2354 u38 38) u42 42) u174 174),(R (R (R Z2354 u38 38) u42 42) u174 174)⟩,⟨Z3225,Z7839,Z3225,Z3225⟩⟩,⟨⟨Z669,(R Z5159 u42 42),Z669,Z669⟩,⟨(R u91 Z1422 91),Z6690,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R Z2484 u108 108),(R (R Z7321 u21 21) u85 85),(R Z2484 u108 108),(R Z2484 u108 108)⟩,Z3874⟩,⟨⟨Z774,Z5489,Z774,Z774⟩,⟨(R u91 Z1590 91),(R (R Z6809 u21 21) u85 85),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2753,Z7455,Z2753,Z2753⟩,Z4448⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1018,Z5840,Z1018,Z1018⟩,⟨(R (R Z2164 u98 98) u108 108),(R (R Z6966 u21 21) u85 85),(R (R Z2164 u98 98) u108 108),(R (R Z2164 u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),(R (R Z7627 u21 21) u85 85),(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z4922,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u120 Z1234 120),(R (R Z6300 u21 21) u85 85),(R u120 Z1234 120),(R u120 Z1234 120)⟩,⟨Z2378,Z7092,Z2378,Z2378⟩,Z3270⟩,⟨⟨Z685,Z5346,Z685,Z685⟩,⟨(R Z1498 u85 85),Z6726,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2588 u98 98),Z7349,(R Z2588 u98 98),(R Z2588 u98 98)⟩,(R (R Z4000 u8 8) u72 72)⟩,⟨⟨(R (R Z802 u8 8) u144 144),(R Z5549 u36 36),(R (R Z802 u8 8) u144 144),(R (R Z802 u8 8) u144 144)⟩,⟨Z1644,Z6836,Z1644,Z1644⟩,⟨Z2817,Z7486,Z2817,Z2817⟩,(R Z4616 u42 42)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4826 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1095,Z5968,Z1095,Z1095⟩,⟨(R u44 Z2229 44),Z6990,(R u44 Z2229 44),(R u44 Z2229 44)⟩,⟨(R u121 Z3137 121),Z7677,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u91 Z541 91),(R Z5003 u42 42),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1329,Z6394,Z1329,Z1329⟩,⟨Z2414,Z7116,Z2414,Z2414⟩,(R u120 Z3304 120)⟩,⟨⟨Z717,Z5397,Z717,Z717⟩,⟨Z1520,(R (R Z6766 u21 21) u85 85),Z1520,Z1520⟩,⟨Z2646,Z7393,Z2646,Z2646⟩,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨(R u65 Z866 65),Z5642,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨(R (R (R Z1788 u33 33) u36 36) u163 163),Z6882,(R (R (R Z1788 u33 33) u36 36) u163 163),(R (R (R Z1788 u33 33) u36 36) u163 163)⟩,⟨(R Z2858 u103 103),Z7510,(R Z2858 u103 103),(R Z2858 u103 103)⟩,Z4724⟩⟩,⟨⟨⟨Z183,(R (R (R Z4862 u8 8) u36 36) u72 72),Z183,Z183⟩,⟨Z1139,Z6038,Z1139,Z1139⟩,⟨(R u101 Z2310 101),Z7031,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3193,Z7785,Z3193,Z3193⟩⟩,⟨⟨(R Z612 u74 74),Z5039,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u91 Z1385 91),Z6460,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u44 Z2442 44),Z7167,(R u44 Z2442 44),(R u44 Z2442 44)⟩,Z3572⟩,⟨⟨Z752,Z5443,Z752,Z752⟩,⟨Z1545,Z6788,Z1545,Z1545⟩,⟨Z2687,(R (R Z7417 u21 21) u85 85),Z2687,Z2687⟩,Z4226⟩,⟨⟨Z921,(R (R Z5755 u36 36) u42 42),Z921,Z921⟩,⟨(R u101 Z1891 101),Z6921,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u121 Z2933 121),Z7565,(R u121 Z2933 121),(R u121 Z2933 121)⟩,(R (R Z4748 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4788 u8 8) u72 72),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z979 91),(R Z5796 u42 42),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u104 Z2048 104),Z6947,(R u104 Z2048 104),(R u104 Z2048 104)⟩,⟨(R u121 Z2976 121),(R (R Z7602 u21 21) u85 85),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R Z295 u72 72),(R (R Z4889 u8 8) u72 72),(R Z295 u72 72),(R Z295 u72 72)⟩,⟨Z1199,Z6160,Z1199,Z1199⟩,⟨Z2359,Z7071,Z2359,Z2359⟩,⟨Z3245,Z7844,Z3245,Z3245⟩⟩,⟨⟨Z673,Z5191,Z673,Z673⟩,⟨(R u91 Z1426 91),Z6702,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u121 Z2523 121),(R (R Z7328 u21 21) u85 85),(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3881⟩,⟨⟨Z778,Z5494,Z778,Z778⟩,⟨(R u91 Z1597 91),(R (R Z6815 u21 21) u85 85),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R (R Z2777 u38 38) u56 56) u182 182),Z7460,(R (R (R Z2777 u38 38) u56 56) u182 182),(R (R (R Z2777 u38 38) u56 56) u182 182)⟩,Z4546⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z4807 u8 8) u72 72),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1027,Z5846,Z1027,Z1027⟩,⟨(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R Z6970 u21 21) u85 85),(R (R (R Z2169 u74 74) u98 98) u108 108),(R (R (R Z2169 u74 74) u98 98) u108 108)⟩,⟨(R u44 Z3069 44),(R (R Z7631 u21 21) u85 85),(R u44 Z3069 44),(R u44 Z3069 44)⟩⟩,⟨⟨(R u10 (R u1 Z408 1) 10),(R Z4957 u42 42),(R u10 (R u1 Z408 1) 10),(R u10 (R u1 Z408 1) 10)⟩,⟨(R u120 Z1242 120),Z6326,(R u120 Z1242 120),(R u120 Z1242 120)⟩,⟨Z2382,(R (R Z7098 u21 21) u85 85),Z2382,Z2382⟩,Z3277⟩,⟨⟨(R u10 Z689 10),Z5367,(R u10 Z689 10),(R u10 Z689 10)⟩,⟨Z1502,Z6730,Z1502,Z1502⟩,⟨(R Z2592 u98 98),Z7367,(R Z2592 u98 98),(R Z2592 u98 98)⟩,(R (R (R Z4012 u8 8) u36 36) u72 72)⟩,⟨⟨Z807,Z5572,Z807,Z807⟩,⟨Z1653,Z6855,Z1653,Z1653⟩,⟨(R (R Z2829 u56 56) u183 183),(R (R Z7490 u21 21) u85 85),(R (R Z2829 u56 56) u183 183),(R (R Z2829 u56 56) u183 183)⟩,Z4640⟩⟩,⟨⟨⟨Z139,(R (R Z4836 u8 8) u72 72),Z139,Z139⟩,⟨Z1109,(R (R Z5978 u21 21) u85 85),Z1109,Z1109⟩,⟨(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),Z7006,(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2244 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3144 121),Z7681,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨(R u91 Z550 91),(R Z5014 u36 36),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1355,(R (R Z6406 u21 21) u85 85),Z1355,Z1355⟩,⟨Z2424,Z7125,Z2424,Z2424⟩,(R u120 Z3308 120)⟩,⟨⟨Z721,Z5403,Z721,Z721⟩,⟨Z1529,Z6773,Z1529,Z1529⟩,⟨Z2656,Z7397,Z2656,Z2656⟩,(R Z4088 u42 42)⟩,⟨⟨Z896,(R Z5709 u36 36),Z896,Z896⟩,⟨(R Z1814 u103 103),(R (R Z6888 u21 21) u85 85),(R Z1814 u103 103),(R Z1814 u103 103)⟩,⟨(R u120 (R u104 Z2895 104) 120),Z7519,(R u120 (R u104 Z2895 104) 120),(R u120 (R u104 Z2895 104) 120)⟩,(R (R Z4734 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R (R Z4867 u8 8) u36 36) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1143 u85 85),(R (R Z6050 u21 21) u85 85),(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R u101 Z2317 101),Z7035,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3200,Z7790,Z3200,Z3200⟩⟩,⟨⟨(R Z616 u108 108),Z5074,(R Z616 u108 108),(R Z616 u108 108)⟩,⟨(R u91 Z1390 91),Z6486,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2451,(R (R Z7294 u21 21) u85 85),Z2451,Z2451⟩,Z3591⟩,⟨⟨Z757,Z5462,Z757,Z757⟩,⟨Z1549,(R (R Z6793 u21 21) u85 85),Z1549,Z1549⟩,⟨(R u120 Z2692 120),(R (R Z7421 u21 21) u85 85),(R u120 Z2692 120),(R u120 Z2692 120)⟩,(R Z4277 u42 42)⟩,⟨⟨Z928,(R (R Z5760 u36 36) u42 42),Z928,Z928⟩,⟨(R u101 Z1899 101),Z6928,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u121 Z2937 121),(R (R Z7572 u21 21) u85 85),(R u121 Z2937 121),(R u121 Z2937 121)⟩,(R (R Z4752 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z4792 u8 8) u72 72),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z989,(R Z5804 u42 42),Z989,Z989⟩,⟨(R u104 (R (R Z2059 u72 72) u103 103) 104),Z6955,(R u104 (R (R Z2059 u72 72) u103 103) 104),(R u104 (R (R Z2059 u72 72) u103 103) 104)⟩,⟨(R u121 Z2980 121),(R (R Z7619 u21 21) u85 85),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z300,(R (R Z4895 u8 8) u72 72),Z300,Z300⟩,⟨Z1203,Z6167,Z1203,Z1203⟩,⟨Z2368,Z7080,Z2368,Z2368⟩,⟨Z3259,Z7850,Z3259,Z3259⟩⟩,⟨⟨(R u10 Z677 10),(R (R Z5268 u36 36) u42 42),(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u91 Z1430 91),Z6713,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2541,Z7332,Z2541,Z2541⟩,(R (R Z3976 u8 8) u72 72)⟩,⟨⟨Z784,(R Z5532 u36 36),Z784,Z784⟩,⟨Z1620,Z6823,Z1620,Z1620⟩,⟨(R u120 Z2781 120),Z7477,(R u120 Z2781 120),(R u120 Z2781 120)⟩,(R Z4564 u36 36)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z4815 u8 8) u72 72),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1034,Z5860,Z1034,Z1034⟩,⟨Z2196,Z6978,Z2196,Z2196⟩,⟨Z3100,Z7655,Z3100,Z3100⟩⟩,⟨⟨(R Z455 u74 74),Z4964,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6350 u21 21) u85 85),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2398,(R (R Z7104 u21 21) u85 85),Z2398,Z2398⟩,Z3294⟩,⟨⟨Z700,(R Z5376 u36 36),Z700,Z700⟩,⟨Z1509,Z6736,Z1509,Z1509⟩,⟨Z2601,Z7385,Z2601,Z2601⟩,(R (R Z4020 u8 8) u72 72)⟩,⟨⟨Z816,Z5596,Z816,Z816⟩,⟨Z1657,Z6872,Z1657,Z1657⟩,⟨(R u120 Z2834 120),(R (R Z7497 u21 21) u85 85),(R u120 Z2834 120),(R u120 Z2834 120)⟩,Z4664⟩⟩,⟨⟨⟨(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R Z4850 u8 8) u42 42) u72 72),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z164 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1113,Z6016,Z1113,Z1113⟩,⟨Z2276,Z7023,Z2276,Z2276⟩,⟨Z3172,Z7703,Z3172,Z3172⟩⟩,⟨⟨(R u91 Z558 91),(R Z5021 u42 42),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1377 27),(R (R Z6434 u21 21) u85 85),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R Z2432 u103 103),Z7142,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3339⟩,⟨⟨Z726,Z5415,Z726,Z726⟩,⟨Z1535,Z6777,Z1535,Z1535⟩,⟨(R (R (R Z2673 u36 36) u56 56) u180 180),Z7405,(R (R (R Z2673 u36 36) u56 56) u180 180),(R (R (R Z2673 u36 36) u56 56) u180 180)⟩,Z4104⟩,⟨⟨(R (R Z906 u2 2) u146 146),(R Z5718 u42 42),(R (R Z906 u2 2) u146 146),(R (R Z906 u2 2) u146 146)⟩,⟨Z1854,Z6895,Z1854,Z1854⟩,⟨(R u120 (R u104 Z2902 104) 120),Z7552,(R u120 (R u104 Z2902 104) 120),(R u120 (R u104 Z2902 104) 120)⟩,(R (R Z4738 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),(R (R (R Z4871 u8 8) u42 42) u72 72),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1147,Z6080,Z1147,Z1147⟩,⟨Z2329,Z7056,Z2329,Z2329⟩,⟨Z3205,Z7795,Z3205,Z3205⟩⟩,⟨⟨Z645,Z5083,Z645,Z645⟩,⟨(R u27 Z1395 27),Z6590,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2465,Z7308,Z2465,Z2465⟩,Z3619⟩,⟨⟨Z761,(R Z5474 u42 42),Z761,Z761⟩,⟨(R u27 Z1560 27),Z6800,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u37 Z2703 37),Z7429,(R u37 Z2703 37),(R u37 Z2703 37)⟩,(R Z4382 u36 36)⟩,⟨⟨Z932,(R Z5767 u36 36),Z932,Z932⟩,⟨(R u104 (R u101 Z1933 101) 104),Z6932,(R u104 (R u101 Z1933 101) 104),(R u104 (R u101 Z1933 101) 104)⟩,⟨(R u121 Z2941 121),(R (R Z7576 u21 21) u85 85),(R u121 Z2941 121),(R u121 Z2941 121)⟩,(R (R (R Z4759 u8 8) u42 42) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4773 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u27 Z941 27),(R Z5780 u36 36),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1941 101),Z6940,(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2946,(R (R Z7584 u21 21) u85 85),Z2946,Z2946⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),(R (R Z4880 u8 8) u72 72),(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1184,Z6100,Z1184,Z1184⟩,⟨(R (R (R Z2350 u38 38) u42 42) u174 174),Z7064,(R (R (R Z2350 u38 38) u42 42) u174 174),(R (R (R Z2350 u38 38) u42 42) u174 174)⟩,⟨Z3210,Z7836,Z3210,Z3210⟩⟩,⟨⟨Z665,(R Z5152 u36 36),Z665,Z665⟩,⟨(R u27 Z1402 27),Z6664,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u104 Z2476 104),Z7318,(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3841⟩,⟨⟨Z771,Z5482,Z771,Z771⟩,⟨(R u91 Z1584 91),Z6805,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u101 Z2734 101),Z7438,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z4404⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R Z4798 u8 8) u72 72),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1011,Z5829,Z1011,Z1011⟩,⟨(R u121 Z2102 121),(R (R Z6960 u21 21) u85 85),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7624 u21 21) u85 85),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R Z326 u135 135),Z4908,(R Z326 u135 135),(R Z326 u135 135)⟩,⟨Z1228,Z6288,Z1228,Z1228⟩,⟨Z2375,Z7089,Z2375,Z2375⟩,Z3265⟩,⟨⟨(R u10 Z682 10),Z5334,(R u10 Z682 10),(R u10 Z682 10)⟩,⟨(R Z1494 u85 85),Z6720,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2574,Z7340,Z2574,Z2574⟩,(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z796,(R Z5545 u36 36),Z796,Z796⟩,⟨Z1629,Z6830,Z1629,Z1629⟩,⟨(R u120 Z2794 120),Z7483,(R u120 Z2794 120),(R u120 Z2794 120)⟩,(R Z4596 u42 42)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4821 u8 8) u72 72),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1039,Z5956,Z1039,Z1039⟩,⟨(R Z2220 u108 108),Z6986,(R Z2220 u108 108),(R Z2220 u108 108)⟩,⟨(R u57 Z3118 57),Z7674,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),Z4990,(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z484 u2 2) 10) u42 42) u138 138)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6366,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R Z2407 u175 175),Z7113,(R Z2407 u175 175),(R Z2407 u175 175)⟩,(R u120 Z3301 120)⟩,⟨⟨Z711,(R Z5384 u42 42),Z711,Z711⟩,⟨Z1516,Z6745,Z1516,Z1516⟩,⟨Z2642,Z7390,Z2642,Z2642⟩,(R (R Z4032 u8 8) u72 72)⟩,⟨⟨(R Z828 u72 72),(R Z5618 u42 42),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1765,Z6879,Z1765,Z1765⟩,⟨Z2843,Z7506,Z2843,Z2843⟩,Z4684⟩⟩,⟨⟨⟨Z177,(R (R Z4857 u8 8) u72 72),Z177,Z177⟩,⟨Z1135,Z6026,Z1135,Z1135⟩,⟨(R u37 Z2291 37),Z7028,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z3181,Z7730,Z3181,Z3181⟩⟩,⟨⟨(R u44 Z583 44),Z5029,(R u44 Z583 44),(R u44 Z583 44)⟩,⟨(R u91 Z1382 91),(R (R Z6444 u21 21) u85 85),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2438,Z7164,Z2438,Z2438⟩,Z3564⟩,⟨⟨Z742,Z5432,Z742,Z742⟩,⟨Z1542,Z6782,Z1542,Z1542⟩,⟨(R u120 Z2684 120),(R (R Z7411 u21 21) u85 85),(R u120 Z2684 120),(R u120 Z2684 120)⟩,Z4182⟩,⟨⟨Z913,Z5737,Z913,Z913⟩,⟨(R u37 Z1885 37),Z6918,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u121 Z2930 121),Z7560,(R u121 Z2930 121),(R u121 Z2930 121)⟩,(R (R Z4743 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4784 u8 8) u72 72),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z971 91),(R Z5793 u42 42),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1972 37),Z6944,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2973 121),(R (R Z7599 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R (R (R Z272 u2 2) u38 38) u134 134),(R (R Z4886 u8 8) u72 72),(R (R (R Z272 u2 2) u38 38) u134 134),(R (R (R Z272 u2 2) u38 38) u134 134)⟩,⟨(R Z1196 u85 85),Z6134,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R (R (R Z2355 u38 38) u42 42) u174 174),Z7068,(R (R (R Z2355 u38 38) u42 42) u174 174),(R (R (R Z2355 u38 38) u42 42) u174 174)⟩,⟨Z3233,Z7840,Z3233,Z3233⟩⟩,⟨⟨Z670,Z5178,Z670,Z670⟩,⟨(R u91 Z1423 91),Z6692,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u57 Z2499 57),(R (R Z7323 u21 21) u85 85),(R u57 Z2499 57),(R u57 Z2499 57)⟩,Z3875⟩,⟨⟨Z775,Z5491,Z775,Z775⟩,⟨(R u91 Z1591 91),(R (R Z6812 u21 21) u85 85),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2762,Z7456,Z2762,Z2762⟩,(R Z4516 u36 36)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z4804 u8 8) u42 42) u72 72),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1019,Z5842,Z1019,Z1019⟩,⟨(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R Z6967 u21 21) u85 85),(R (R (R Z2165 u74 74) u98 98) u108 108),(R (R (R Z2165 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),(R (R Z7628 u21 21) u85 85),(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z4937,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u120 Z1236 120),Z6301,(R u120 Z1236 120),(R u120 Z1236 120)⟩,⟨Z2379,Z7094,Z2379,Z2379⟩,Z3271⟩,⟨⟨Z686,Z5357,Z686,Z686⟩,⟨(R Z1499 u85 85),Z6727,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2589,Z7351,Z2589,Z2589⟩,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨(R (R Z803 u8 8) u144 144),(R Z5550 u36 36),(R (R Z803 u8 8) u144 144),(R (R Z803 u8 8) u144 144)⟩,⟨Z1646,Z6837,Z1646,Z1646⟩,⟨Z2823,Z7487,Z2823,Z2823⟩,Z4624⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4827 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1106,Z5973,Z1106,Z1106⟩,⟨(R u44 Z2230 44),Z7003,(R u44 Z2230 44),(R u44 Z2230 44)⟩,⟨(R u121 Z3138 121),Z7678,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u91 Z544 91),Z5011,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1344,Z6398,Z1344,Z1344⟩,⟨Z2415,Z7119,Z2415,Z2415⟩,(R u120 Z3305 120)⟩,⟨⟨(R Z718 u74 74),Z5400,(R Z718 u74 74),(R Z718 u74 74)⟩,⟨(R Z1526 u158 158),Z6767,(R Z1526 u158 158),(R Z1526 u158 158)⟩,⟨Z2647,Z7394,Z2647,Z2647⟩,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨(R Z878 u85 85),Z5661,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1811,Z6883,Z1811,Z1811⟩,⟨(R u120 (R u104 Z2888 104) 120),Z7513,(R u120 (R u104 Z2888 104) 120),(R u120 (R u104 Z2888 104) 120)⟩,Z4726⟩⟩,⟨⟨⟨Z187,(R (R (R Z4863 u8 8) u36 36) u72 72),Z187,Z187⟩,⟨Z1140,Z6040,Z1140,Z1140⟩,⟨(R u101 Z2311 101),Z7032,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3194,Z7786,Z3194,Z3194⟩⟩,⟨⟨(R (R Z613 u74 74) u108 108),Z5041,(R (R Z613 u74 74) u108 108),(R (R Z613 u74 74) u108 108)⟩,⟨(R u91 Z1387 91),Z6476,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2445,Z7169,Z2445,Z2445⟩,Z3574⟩,⟨⟨Z753,Z5452,Z753,Z753⟩,⟨Z1546,Z6789,Z1546,Z1546⟩,⟨Z2688,(R (R Z7418 u21 21) u85 85),Z2688,Z2688⟩,Z4242⟩,⟨⟨Z922,(R (R Z5756 u36 36) u42 42),Z922,Z922⟩,⟨(R u101 Z1892 101),Z6923,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u121 Z2934 121),Z7566,(R u121 Z2934 121),(R u121 Z2934 121)⟩,(R (R Z4749 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z4789 u8 8) u36 36) u72 72),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z980 91),(R Z5797 u42 42),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u120 (R u104 Z2049 104) 120),Z6948,(R u120 (R u104 Z2049 104) 120),(R u120 (R u104 Z2049 104) 120)⟩,⟨(R u121 Z2977 121),(R (R Z7603 u21 21) u85 85),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R Z296 u72 72),(R (R Z4891 u8 8) u72 72),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R Z1200 u85 85),Z6162,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨Z2361,Z7076,Z2361,Z2361⟩,⟨Z3247,Z7846,Z3247,Z3247⟩⟩,⟨⟨Z674,Z5214,Z674,Z674⟩,⟨(R u91 Z1427 91),Z6704,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u121 Z2525 121),(R (R Z7329 u21 21) u85 85),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3882⟩,⟨⟨Z780,Z5496,Z780,Z780⟩,⟨(R u91 Z1598 91),(R (R Z6816 u21 21) u85 85),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2778 u38 38) u182 182),Z7474,(R (R Z2778 u38 38) u182 182),(R (R Z2778 u38 38) u182 182)⟩,Z4550⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z4808 u8 8) u72 72),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1029,Z5850,Z1029,Z1029⟩,⟨Z2170,Z6973,Z2170,Z2170⟩,⟨(R u44 Z3072 44),(R (R Z7632 u21 21) u85 85),(R u44 Z3072 44),(R u44 Z3072 44)⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4959,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨(R u120 Z1245 120),Z6328,(R u120 Z1245 120),(R u120 Z1245 120)⟩,⟨Z2388,(R (R Z7101 u21 21) u85 85),Z2388,Z2388⟩,Z3280⟩,⟨⟨(R u10 Z690 10),Z5370,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨Z1504,Z6732,Z1504,Z1504⟩,⟨(R Z2593 u98 98),Z7368,(R Z2593 u98 98),(R Z2593 u98 98)⟩,(R (R (R Z4014 u8 8) u42 42) u72 72)⟩,⟨⟨Z809,Z5574,Z809,Z809⟩,⟨Z1654,Z6869,Z1654,Z1654⟩,⟨(R (R Z2830 u56 56) u183 183),(R (R Z7492 u21 21) u85 85),(R (R Z2830 u56 56) u183 183),(R (R Z2830 u56 56) u183 183)⟩,Z4652⟩⟩,⟨⟨⟨Z141,(R (R Z4838 u8 8) u72 72),Z141,Z141⟩,⟨Z1110,Z5982,Z1110,Z1110⟩,⟨(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),Z7007,(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2245 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3149 121),Z7682,(R u121 Z3149 121),(R u121 Z3149 121)⟩⟩,⟨⟨(R u91 Z554 91),(R Z5015 u36 36),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R Z1356 u74 74),(R (R Z6414 u21 21) u85 85),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨Z2427,Z7139,Z2427,Z2427⟩,Z3309⟩,⟨⟨(R Z722 u74 74),Z5405,(R Z722 u74 74),(R Z722 u74 74)⟩,⟨Z1530,Z6774,Z1530,Z1530⟩,⟨Z2662,(R (R Z7398 u21 21) u85 85),Z2662,Z2662⟩,Z4092⟩,⟨⟨Z898,(R Z5710 u36 36),Z898,Z898⟩,⟨(R Z1817 u103 103),Z6889,(R Z1817 u103 103),(R Z1817 u103 103)⟩,⟨(R u120 (R u104 Z2897 104) 120),Z7533,(R u120 (R u104 Z2897 104) 120),(R u120 (R u104 Z2897 104) 120)⟩,(R (R Z4735 u8 8) u72 72)⟩⟩,⟨⟨⟨Z191,(R (R (R Z4868 u8 8) u42 42) u72 72),Z191,Z191⟩,⟨(R Z1144 u85 85),(R (R Z6051 u21 21) u85 85),(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R u101 Z2320 101),Z7036,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,Z7792,Z3201,Z3201⟩⟩,⟨⟨(R (R Z617 u74 74) u108 108),(R Z5078 u36 36),(R (R Z617 u74 74) u108 108),(R (R Z617 u74 74) u108 108)⟩,⟨(R u91 Z1391 91),Z6518,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u44 Z2454 44),Z7301,(R u44 Z2454 44),(R u44 Z2454 44)⟩,Z3596⟩,⟨⟨Z758,(R (R Z5464 u36 36) u42 42),Z758,Z758⟩,⟨Z1550,Z6794,Z1550,Z1550⟩,⟨Z2693,(R (R Z7422 u21 21) u85 85),Z2693,Z2693⟩,Z4288⟩,⟨⟨Z929,(R Z5761 u36 36),Z929,Z929⟩,⟨(R u101 Z1901 101),Z6929,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u121 Z2938 121),(R (R Z7573 u21 21) u85 85),(R u121 Z2938 121),(R u121 Z2938 121)⟩,(R (R Z4753 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z4793 u8 8) u72 72),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1001,(R Z5805 u42 42),Z1001,Z1001⟩,⟨(R (R (R Z2086 u33 33) u42 42) u169 169),Z6956,(R (R (R Z2086 u33 33) u42 42) u169 169),(R (R (R Z2086 u33 33) u42 42) u169 169)⟩,⟨(R u121 Z2981 121),(R (R Z7620 u21 21) u85 85),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R (R Z321 u8 8) u135 135),(R (R Z4901 u8 8) u72 72),(R (R Z321 u8 8) u135 135),(R (R Z321 u8 8) u135 135)⟩,⟨Z1206,Z6238,Z1206,Z1206⟩,⟨Z2369,Z7081,Z2369,Z2369⟩,⟨Z3260,Z7852,Z3260,Z3260⟩⟩,⟨⟨(R u10 Z678 10),Z5320,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨Z1446,Z6716,Z1446,Z1446⟩,⟨(R u34 Z2553 34),Z7334,(R u34 Z2553 34),(R u34 Z2553 34)⟩,(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z787,Z5536,Z787,Z787⟩,⟨Z1621,Z6824,Z1621,Z1621⟩,⟨(R u120 Z2783 120),Z7478,(R u120 Z2783 120),(R u120 Z2783 120)⟩,(R Z4580 u36 36)⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨Z1035,Z5861,Z1035,Z1035⟩,⟨Z2207,Z6979,Z2207,Z2207⟩,⟨(R Z3101 u108 108),Z7656,(R Z3101 u108 108),(R Z3101 u108 108)⟩⟩,⟨⟨(R u10 Z471 10),Z4965,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z6353,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2401,(R (R Z7105 u21 21) u85 85),Z2401,Z2401⟩,(R u120 Z3295 120)⟩,⟨⟨Z701,(R Z5377 u36 36),Z701,Z701⟩,⟨Z1511,Z6737,Z1511,Z1511⟩,⟨Z2623,Z7386,Z2623,Z2623⟩,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z819,Z5606,Z819,Z819⟩,⟨Z1658,Z6873,Z1658,Z1658⟩,⟨(R u120 Z2836 120),(R (R Z7498 u21 21) u85 85),(R u120 Z2836 120),(R u120 Z2836 120)⟩,Z4666⟩⟩,⟨⟨⟨(R (R (R Z165 u2 2) u36 36) u132 132),(R (R Z4852 u8 8) u72 72),(R (R (R Z165 u2 2) u36 36) u132 132),(R (R (R Z165 u2 2) u36 36) u132 132)⟩,⟨Z1114,Z6018,Z1114,Z1114⟩,⟨(R u37 Z2278 37),Z7024,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨Z3173,Z7719,Z3173,Z3173⟩⟩,⟨⟨Z565,(R Z5022 u42 42),Z565,Z565⟩,⟨(R u91 Z1378 91),(R (R Z6436 u21 21) u85 85),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2433 u103 103),Z7143,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3341⟩,⟨⟨Z728,Z5416,Z728,Z728⟩,⟨Z1537,Z6778,Z1537,Z1537⟩,⟨(R u120 Z2678 120),Z7406,(R u120 Z2678 120),(R u120 Z2678 120)⟩,Z4112⟩,⟨⟨(R (R Z907 u2 2) u146 146),(R Z5719 u42 42),(R (R Z907 u2 2) u146 146),(R (R Z907 u2 2) u146 146)⟩,⟨(R u104 Z1863 104),Z6896,(R u104 Z1863 104),(R u104 Z1863 104)⟩,⟨(R u120 (R u104 Z2904 104) 120),Z7553,(R u120 (R u104 Z2904 104) 120),(R u120 (R u104 Z2904 104) 120)⟩,(R (R Z4739 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),(R (R (R Z4873 u8 8) u42 42) u72 72),(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1148,Z6084,Z1148,Z1148⟩,⟨Z2332,Z7057,Z2332,Z2332⟩,⟨Z3206,Z7796,Z3206,Z3206⟩⟩,⟨⟨Z647,Z5085,Z647,Z647⟩,⟨(R u27 Z1396 27),Z6592,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u104 Z2469 104),Z7314,(R u104 Z2469 104),(R u104 Z2469 104)⟩,Z3620⟩,⟨⟨Z764,(R Z5475 u42 42),Z764,Z764⟩,⟨(R u27 Z1566 27),Z6801,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u37 Z2712 37),Z7430,(R u37 Z2712 37),(R u37 Z2712 37)⟩,(R Z4386 u42 42)⟩,⟨⟨Z933,(R Z5771 u36 36),Z933,Z933⟩,⟨(R u104 (R u101 Z1934 101) 104),(R (R Z6933 u21 21) u85 85),(R u104 (R u101 Z1934 101) 104),(R u104 (R u101 Z1934 101) 104)⟩,⟨(R u121 Z2942 121),(R (R Z7577 u21 21) u85 85),(R u121 Z2942 121),(R u121 Z2942 121)⟩,(R (R Z4761 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z4774 u8 8) u36 36) u72 72),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u91 Z964 91),(R Z5786 u36 36),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u37 Z1969 37),Z6941,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u57 Z2947 57),(R (R Z7585 u21 21) u85 85),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R (R Z4881 u8 8) u72 72),Z247,Z247⟩,⟨Z1193,Z6112,Z1193,Z1193⟩,⟨(R (R (R Z2351 u38 38) u42 42) u174 174),Z7065,(R (R (R Z2351 u38 38) u42 42) u174 174),(R (R (R Z2351 u38 38) u42 42) u174 174)⟩,⟨Z3211,Z7837,Z3211,Z3211⟩⟩,⟨⟨Z666,(R Z5154 u36 36),Z666,Z666⟩,⟨(R u27 Z1404 27),Z6676,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2477,Z7319,Z2477,Z2477⟩,Z3859⟩,⟨⟨Z772,Z5487,Z772,Z772⟩,⟨(R u91 Z1585 91),(R (R Z6806 u21 21) u85 85),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u101 Z2738 101),Z7440,(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z4412⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R Z4799 u8 8) u72 72),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1013,Z5830,Z1013,Z1013⟩,⟨(R u121 Z2106 121),(R (R Z6962 u21 21) u85 85),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 (R u27 Z3015 27) 57),(R (R Z7625 u21 21) u85 85),(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨Z343,(R Z4911 u36 36),Z343,Z343⟩,⟨Z1229,Z6294,Z1229,Z1229⟩,⟨Z2376,Z7090,Z2376,Z2376⟩,Z3267⟩,⟨⟨(R u10 Z683 10),Z5337,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R Z1495 u85 85),Z6722,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2580,Z7341,Z2580,Z2580⟩,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨(R (R Z798 u8 8) u144 144),(R Z5546 u36 36),(R (R Z798 u8 8) u144 144),(R (R Z798 u8 8) u144 144)⟩,⟨Z1635,Z6833,Z1635,Z1635⟩,⟨Z2804,Z7484,Z2804,Z2804⟩,(R Z4600 u42 42)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4823 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1040,Z5958,Z1040,Z1040⟩,⟨(R Z2221 u108 108),Z6988,(R Z2221 u108 108),(R Z2221 u108 108)⟩,⟨(R u121 Z3132 121),Z7675,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),Z5001,(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138),(R (R (R u10 (R Z485 u2 2) 10) u42 42) u138 138)⟩,⟨Z1307,Z6378,Z1307,Z1307⟩,⟨Z2411,Z7114,Z2411,Z2411⟩,Z3302⟩,⟨⟨Z712,(R Z5387 u42 42),Z712,Z712⟩,⟨Z1518,Z6746,Z1518,Z1518⟩,⟨Z2644,Z7391,Z2644,Z2644⟩,(R (R Z4038 u8 8) u72 72)⟩,⟨⟨(R Z829 u72 72),Z5632,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R (R Z1786 u33 33) u36 36) u163 163),Z6880,(R (R (R Z1786 u33 33) u36 36) u163 163),(R (R (R Z1786 u33 33) u36 36) u163 163)⟩,⟨Z2845,Z7507,Z2845,Z2845⟩,Z4700⟩⟩,⟨⟨⟨Z181,(R (R Z4858 u8 8) u72 72),Z181,Z181⟩,⟨Z1137,Z6028,Z1137,Z1137⟩,⟨(R u101 Z2304 101),Z7029,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,Z7782,Z3187,Z3187⟩⟩,⟨⟨Z596,Z5031,Z596,Z596⟩,⟨(R u91 Z1383 91),(R (R Z6446 u21 21) u85 85),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2439,Z7165,Z2439,Z2439⟩,Z3568⟩,⟨⟨Z744,Z5436,Z744,Z744⟩,⟨Z1543,Z6784,Z1543,Z1543⟩,⟨(R u120 Z2685 120),(R (R Z7412 u21 21) u85 85),(R u120 Z2685 120),(R u120 Z2685 120)⟩,Z4198⟩,⟨⟨Z914,(R (R Z5753 u36 36) u42 42),Z914,Z914⟩,⟨(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R Z6919 u21 21) u85 85),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165),(R (R (R u37 (R Z1888 u33 33) 37) u38 38) u165 165)⟩,⟨(R u121 Z2931 121),Z7562,(R u121 Z2931 121),(R u121 Z2931 121)⟩,(R (R Z4744 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4785 u8 8) u72 72),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z973 91),(R Z5794 u42 42),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1973 37),Z6945,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2974 121),(R (R Z7600 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨Z290,(R (R Z4887 u8 8) u72 72),Z290,Z290⟩,⟨(R Z1197 u85 85),Z6154,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨Z2356,(R (R Z7069 u21 21) u85 85),Z2356,Z2356⟩,⟨Z3234,Z7841,Z3234,Z3234⟩⟩,⟨⟨Z671,Z5180,Z671,Z671⟩,⟨(R u91 Z1424 91),Z6694,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u121 Z2516 121),(R (R Z7326 u21 21) u85 85),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3879⟩,⟨⟨Z776,Z5492,Z776,Z776⟩,⟨(R u91 Z1592 91),(R (R Z6813 u21 21) u85 85),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R (R Z2774 u38 38) u56 56) u182 182),Z7457,(R (R (R Z2774 u38 38) u56 56) u182 182),(R (R (R Z2774 u38 38) u56 56) u182 182)⟩,Z4526⟩⟩,⟨⟨⟨(R (R Z87 u74 74) u98 98),(R (R Z4805 u8 8) u72 72),(R (R Z87 u74 74) u98 98),(R (R Z87 u74 74) u98 98)⟩,⟨Z1025,Z5844,Z1025,Z1025⟩,⟨(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R Z6968 u21 21) u85 85),(R (R (R Z2167 u74 74) u98 98) u108 108),(R (R (R Z2167 u74 74) u98 98) u108 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7629 u21 21) u85 85),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R Z352 u103 103),Z4938,(R Z352 u103 103),(R Z352 u103 103)⟩,⟨Z1238,Z6303,Z1238,Z1238⟩,⟨Z2380,(R (R Z7095 u21 21) u85 85),Z2380,Z2380⟩,Z3274⟩,⟨⟨Z687,(R Z5363 u36 36),Z687,Z687⟩,⟨Z1500,Z6728,Z1500,Z1500⟩,⟨(R Z2590 u98 98),Z7365,(R Z2590 u98 98),(R Z2590 u98 98)⟩,(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z804,(R Z5552 u42 42),Z804,Z804⟩,⟨Z1648,Z6850,Z1648,Z1648⟩,⟨Z2824,Z7488,Z2824,Z2824⟩,Z4628⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R (R Z4829 u8 8) u42 42) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1107,Z5974,Z1107,Z1107⟩,⟨(R u44 Z2233 44),Z7004,(R u44 Z2233 44),(R u44 Z2233 44)⟩,⟨(R u121 Z3142 121),Z7679,(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z5012 u36 36) u42 42),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1351,(R (R Z6402 u21 21) u85 85),Z1351,Z1351⟩,⟨Z2418,Z7122,Z2418,Z2418⟩,Z3306⟩,⟨⟨(R Z719 u74 74),Z5401,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨Z1527,Z6768,Z1527,Z1527⟩,⟨Z2649,Z7395,Z2649,Z2649⟩,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z883,(R Z5670 u36 36),Z883,Z883⟩,⟨(R Z1812 u103 103),Z6885,(R Z1812 u103 103),(R Z1812 u103 103)⟩,⟨(R u120 (R u104 Z2891 104) 120),Z7516,(R u120 (R u104 Z2891 104) 120),(R u120 (R u104 Z2891 104) 120)⟩,Z4732⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R (R Z4865 u8 8) u36 36) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨Z1141,Z6044,Z1141,Z1141⟩,⟨(R u101 Z2313 101),Z7033,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3196,Z7787,Z3196,Z3196⟩⟩,⟨⟨(R (R Z614 u74 74) u108 108),Z5044,(R (R Z614 u74 74) u108 108),(R (R Z614 u74 74) u108 108)⟩,⟨(R u91 Z1388 91),Z6478,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u44 Z2447 44),Z7170,(R u44 Z2447 44),(R u44 Z2447 44)⟩,Z3579⟩,⟨⟨Z754,Z5457,Z754,Z754⟩,⟨Z1547,Z6790,Z1547,Z1547⟩,⟨(R u120 Z2690 120),(R (R Z7419 u21 21) u85 85),(R u120 Z2690 120),(R u120 Z2690 120)⟩,Z4246⟩,⟨⟨Z925,(R (R Z5758 u36 36) u42 42),Z925,Z925⟩,⟨(R u101 Z1893 101),Z6926,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u121 Z2935 121),(R (R Z7567 u21 21) u85 85),(R u121 Z2935 121),(R u121 Z2935 121)⟩,(R (R Z4750 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R (R Z4790 u8 8) u42 42) u72 72),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z982 91),(R Z5799 u42 42),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u120 (R u104 Z2051 104) 120),Z6950,(R u120 (R u104 Z2051 104) 120),(R u120 (R u104 Z2051 104) 120)⟩,⟨(R u121 Z2978 121),(R (R Z7604 u21 21) u85 85),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R Z297 u72 72),(R (R Z4892 u8 8) u72 72),(R Z297 u72 72),(R Z297 u72 72)⟩,⟨Z1201,Z6165,Z1201,Z1201⟩,⟨Z2365,Z7078,Z2365,Z2365⟩,⟨Z3257,Z7847,Z3257,Z3257⟩⟩,⟨⟨Z675,Z5215,Z675,Z675⟩,⟨(R u91 Z1428 91),Z6706,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u121 Z2529 121),(R (R Z7330 u21 21) u85 85),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3886⟩,⟨⟨Z781,Z5498,Z781,Z781⟩,⟨Z1606,(R (R Z6817 u21 21) u85 85),Z1606,Z1606⟩,⟨(R (R (R Z2779 u38 38) u56 56) u182 182),Z7475,(R (R (R Z2779 u38 38) u56 56) u182 182),(R (R (R Z2779 u38 38) u56 56) u182 182)⟩,(R (R Z4554 u36 36) u42 42)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R Z4810 u8 8) u72 72),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1030,Z5851,Z1030,Z1030⟩,⟨(R u44 Z2171 44),Z6976,(R u44 Z2171 44),(R u44 Z2171 44)⟩,⟨Z3074,Z7640,Z3074,Z3074⟩⟩,⟨⟨(R u65 Z443 65),Z4960,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R Z1248 u72 72),Z6332,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨Z2389,(R (R Z7102 u21 21) u85 85),Z2389,Z2389⟩,Z3283⟩,⟨⟨Z691,Z5372,Z691,Z691⟩,⟨Z1505,Z6734,Z1505,Z1505⟩,⟨Z2594,Z7369,Z2594,Z2594⟩,(R (R (R Z4016 u8 8) u42 42) u72 72)⟩,⟨⟨Z810,Z5576,Z810,Z810⟩,⟨Z1655,Z6870,Z1655,Z1655⟩,⟨(R (R Z2831 u56 56) u183 183),(R (R Z7495 u21 21) u85 85),(R (R Z2831 u56 56) u183 183),(R (R Z2831 u56 56) u183 183)⟩,Z4656⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u132 132),(R (R Z4847 u8 8) u72 72),(R (R (R Z162 u2 2) u8 8) u132 132),(R (R (R Z162 u2 2) u8 8) u132 132)⟩,⟨Z1111,Z5986,Z1111,Z1111⟩,⟨(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),Z7008,(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172),(R (R u44 (R (R Z2247 u36 36) u42 42) 44) u172 172)⟩,⟨(R u121 Z3150 121),Z7685,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨(R u91 Z555 91),(R Z5018 u36 36),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1357 u74 74),(R (R Z6430 u21 21) u85 85),(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨(R Z2429 u103 103),Z7140,(R Z2429 u103 103),(R Z2429 u103 103)⟩,(R u120 Z3310 120)⟩,⟨⟨(R Z723 u74 74),Z5407,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1531,Z6775,Z1531,Z1531⟩,⟨(R (R (R Z2668 u36 36) u56 56) u180 180),Z7399,(R (R (R Z2668 u36 36) u56 56) u180 180),(R (R (R Z2668 u36 36) u56 56) u180 180)⟩,Z4096⟩,⟨⟨Z901,(R Z5714 u36 36),Z901,Z901⟩,⟨(R u104 Z1850 104),Z6890,(R u104 Z1850 104),(R u104 Z1850 104)⟩,⟨(R u120 (R u104 Z2899 104) 120),Z7535,(R u120 (R u104 Z2899 104) 120),(R u120 (R u104 Z2899 104) 120)⟩,(R (R Z4736 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R (R (R Z4869 u8 8) u42 42) u72 72),(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R Z1145 u85 85),(R (R Z6052 u21 21) u85 85),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z2322 101),Z7054,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z3203,Z7793,Z3203,Z3203⟩⟩,⟨⟨(R Z640 u141 141),(R Z5079 u42 42),(R Z640 u141 141),(R Z640 u141 141)⟩,⟨(R u91 Z1392 91),Z6526,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u104 Z2463 104),Z7303,(R u104 Z2463 104),(R u104 Z2463 104)⟩,Z3614⟩,⟨⟨Z759,(R Z5471 u36 36),Z759,Z759⟩,⟨Z1551,Z6795,Z1551,Z1551⟩,⟨Z2697,Z7425,Z2697,Z2697⟩,Z4326⟩,⟨⟨Z930,(R Z5763 u36 36),Z930,Z930⟩,⟨(R u101 Z1902 101),Z6930,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u121 Z2939 121),(R (R Z7574 u21 21) u85 85),(R u121 Z2939 121),(R u121 Z2939 121)⟩,(R (R Z4754 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z4794 u8 8) u72 72),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1002,Z5818,Z1002,Z1002⟩,⟨(R u121 Z2093 121),Z6957,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2982 121),(R (R Z7621 u21 21) u85 85),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R (R Z322 u8 8) u135 135),(R (R Z4902 u8 8) u72 72),(R (R Z322 u8 8) u135 135),(R (R Z322 u8 8) u135 135)⟩,⟨Z1212,(R (R Z6244 u21 21) u85 85),Z1212,Z1212⟩,⟨Z2370,(R (R Z7082 u21 21) u85 85),Z2370,Z2370⟩,Z3262⟩,⟨⟨Z679,Z5321,Z679,Z679⟩,⟨(R Z1469 u21 21),Z6717,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2554,Z7337,Z2554,Z2554⟩,(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z789,Z5540,Z789,Z789⟩,⟨Z1622,Z6825,Z1622,Z1622⟩,⟨(R u120 Z2790 120),Z7479,(R u120 Z2790 120),(R u120 Z2790 120)⟩,(R Z4584 u36 36)⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R (R Z4817 u8 8) u42 42) u72 72),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1036,Z5862,Z1036,Z1036⟩,⟨Z2214,Z6980,Z2214,Z2214⟩,⟨(R Z3102 u108 108),Z7657,(R Z3102 u108 108),(R Z3102 u108 108)⟩⟩,⟨⟨(R (R u10 (R Z480 u2 2) 10) u138 138),Z4968,(R (R u10 (R Z480 u2 2) 10) u138 138),(R (R u10 (R Z480 u2 2) 10) u138 138)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6354,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2403 u175 175),(R (R Z7106 u21 21) u85 85),(R Z2403 u175 175),(R Z2403 u175 175)⟩,Z3297⟩,⟨⟨Z705,(R Z5379 u36 36),Z705,Z705⟩,⟨Z1512,Z6742,Z1512,Z1512⟩,⟨Z2626,Z7387,Z2626,Z2626⟩,(R (R Z4024 u8 8) u72 72)⟩,⟨⟨(R Z824 u72 72),(R (R Z5608 u36 36) u42 42),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6875,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u120 Z2837 120),(R (R Z7499 u21 21) u85 85),(R u120 Z2837 120),(R u120 Z2837 120)⟩,Z4668⟩⟩,⟨⟨⟨(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R Z4853 u8 8) u72 72),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132),(R (R (R (R Z167 u2 2) u8 8) u36 36) u132 132)⟩,⟨Z1115,Z6020,Z1115,Z1115⟩,⟨(R u37 Z2281 37),Z7025,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3174,Z7720,Z3174,Z3174⟩⟩,⟨⟨(R u10 Z576 10),(R Z5023 u42 42),(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1379 91),(R (R Z6438 u21 21) u85 85),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2434 u103 103),Z7144,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3508⟩,⟨⟨Z732,Z5417,Z732,Z732⟩,⟨Z1538,Z6779,Z1538,Z1538⟩,⟨(R u120 Z2679 120),Z7407,(R u120 Z2679 120),(R u120 Z2679 120)⟩,Z4114⟩,⟨⟨(R (R Z908 u2 2) u146 146),Z5727,(R (R Z908 u2 2) u146 146),(R (R Z908 u2 2) u146 146)⟩,⟨(R (R Z1868 u98 98) u108 108),Z6897,(R (R Z1868 u98 98) u108 108),(R (R Z1868 u98 98) u108 108)⟩,⟨(R u120 (R u104 Z2905 104) 120),Z7554,(R u120 (R u104 Z2905 104) 120),(R u120 (R u104 Z2905 104) 120)⟩,(R (R Z4740 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),(R (R (R Z4874 u8 8) u42 42) u72 72),(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1158,Z6088,Z1158,Z1158⟩,⟨Z2333,Z7059,Z2333,Z2333⟩,⟨Z3207,Z7833,Z3207,Z3207⟩⟩,⟨⟨Z648,(R Z5093 u42 42),Z648,Z648⟩,⟨(R u27 Z1398 27),Z6598,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u104 Z2470 104),Z7315,(R u104 Z2470 104),(R u104 Z2470 104)⟩,Z3724⟩,⟨⟨Z765,(R Z5478 u42 42),Z765,Z765⟩,⟨(R u27 Z1570 27),Z6802,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u37 Z2714 37),Z7431,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z4392⟩,⟨⟨Z934,(R Z5774 u36 36),Z934,Z934⟩,⟨(R u104 (R u101 Z1935 101) 104),Z6934,(R u104 (R u101 Z1935 101) 104),(R u104 (R u101 Z1935 101) 104)⟩,⟨(R u121 Z2943 121),(R (R Z7579 u21 21) u85 85),(R u121 Z2943 121),(R u121 Z2943 121)⟩,(R (R Z4766 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28846 ok28846)
