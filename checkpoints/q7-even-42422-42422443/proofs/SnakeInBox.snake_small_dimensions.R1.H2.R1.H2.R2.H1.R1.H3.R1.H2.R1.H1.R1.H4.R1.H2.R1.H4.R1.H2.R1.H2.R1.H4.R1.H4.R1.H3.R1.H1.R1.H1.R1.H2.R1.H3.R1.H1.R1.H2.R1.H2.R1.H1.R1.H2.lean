import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s34658 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408183) (lf 999880487445594132) (lf 57349)) (node (lf 10625756967207516225564) (lf 963875882702389312) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 106115288670369) (lf 9298185920734395400222) (lf 106115288670369) (lf 106115288670369)) (node (lf 132507057823917) (lf 122057803939920) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 900812294652502148) (lf 3178861) (lf 1153009474127577120) (lf 900812294652502148)) (node (lf 164933992316973) (lf 131956831969382) (lf 164933992316973) (lf 164933992316973)) (node (lf 14430134419) (lf 8486511196778003169364) (lf 14430134419) (lf 14430134419)) (node (lf 8389566565) (lf 96766150443016) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893331) (lf 1966219) (lf 1062971565098647622) (lf 10268893331)) (node (lf 1387172460461703188) (lf 139649520484396) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 16846119067) (lf 999897532962947084) (lf 16846119067) (lf 16846119067)) (node (lf 17249050861) (lf 8781370831999322030092) (lf 17249050861) (lf 17249050861))) (node (node (lf 10537361557) (lf 1134993976845107230) (lf 10537361557) (lf 10537361557)) (node (lf 12953542837) (lf 16644964472) (lf 12953542837) (lf 12953542837)) (node (lf 17248821471) (lf 10738393120) (lf 17248821471) (lf 17248821471)) (node (lf 3252619) (lf 130851414065166) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1335435) (lf 3547567) (lf 10335338522) (lf 1335435)) (node (lf 1859747) (lf 123158725222496) (lf 1859747) (lf 1859747)) (node (lf 745551) (lf 1080987067146305576) (lf 745551) (lf 745551)) (node (lf 69826438291503) (lf 1153057309057876060) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 918828892453707914) (lf 3375481) (lf 120958090969136) (lf 918828892453707914)) (node (lf 61026184060943) (lf 16107372568) (lf 61026184060943) (lf 61026184060943)) (node (lf 1761367) (lf 9372081019704308629600) (lf 1761367) (lf 1761367)) (node (lf 9298276040562678857908) (lf 1071931485487497224) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 10330428896601853558792) (lf 963853892469833752) (lf 8707863122861712195676) (lf 10330428896601853558792)) (node (lf 974871) (lf 123157785346106) (lf 974871) (lf 974871)) (node (lf 139103322218653) (lf 78073312100366) (lf 139103322218653) (lf 139103322218653)) (node (lf 141304358756543) (lf 999876089399001100) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 1302559) (lf 131952670761000) (lf 1302559) (lf 1302559)) (node (lf 16980025517) (lf 1135039057694261272) (lf 16980025517) (lf 16980025517)) (node (lf 893029) (lf 11811577904) (lf 893029) (lf 893029)) (node (lf 3244301) (lf 8707854072781503954958) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10000375941) (lf 3342667) (lf 1071941381092065306) (lf 10000375941)) (node (lf 1026919682631024772) (lf 1008922877850550356) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 1925339) (lf 1080966176827719726) (lf 1925339) (lf 1925339)) (node (lf 9372022478413690945710) (lf 9445363544462503018504) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 10134659219) (lf 3506559) (lf 122060555403356) (lf 10134659219)) (node (lf 35737416622125) (lf 94568603549726) (lf 35737416622125) (lf 35737416622125)) (node (lf 16711868617) (lf 720650710592782344) (lf 16711868617) (lf 16711868617)) (node (lf 8523849851) (lf 8117206980551277395980) (lf 8523849851) (lf 8523849851))) (node (node (lf 12416393353) (lf 878300893853155356) (lf 12416393353) (lf 12416393353)) (node (lf 9076653869361316282518) (lf 15302459492) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 69825364418591) (lf 81369229582356) (lf 69825364418591) (lf 69825364418591)) (node (lf 70926889590849) (lf 8781713105571002810380) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 105014166282395) (lf 1135002772938129454) (lf 105014166282395) (lf 105014166282395)) (node (lf 4228243487) (lf 1080966175619760156) (lf 4228243487) (lf 4228243487)) (node (lf 8121016421) (lf 15839158380) (lf 8121016421) (lf 8121016421)) (node (lf 3424537) (lf 8781343814799604269076) (lf 3424537) (lf 3424537)))) (node (node (node (lf 1122313) (lf 3178845) (lf 10738073632) (lf 1122313)) (node (lf 1384489) (lf 1144031962425442390) (lf 1384489) (lf 1384489)) (node (lf 7449862223) (lf 1135039060378615872) (lf 7449862223) (lf 7449862223)) (node (lf 2007251) (lf 8781316786604770230280) (lf 2007251) (lf 2007251))) (node (node (lf 83418980840616371656237060) (lf 13087703092) (lf 1071953475720052784) (lf 83418980840616371656237060)) (node (lf 1080969475564880040) (lf 13423149096) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 1117010369560772760) (lf 806225706555179020) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 70926889558109) (lf 5903651734897633214476) (lf 70926889558109) (lf 70926889558109))) (node (node (lf 1286173) (lf 1135014318951071772) (lf 1286173) (lf 1286173)) (node (lf 16711622837) (lf 136353804124246) (lf 16711622837) (lf 16711622837)) (node (lf 53332690051153) (lf 10335182874) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224751841) (lf 693632412638461966) (lf 141304224751841) (lf 141304224751841))) (node (node (lf 8191210140627843104910) (lf 1135014320561684532) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 35737953509409) (lf 9371954881531346681884) (lf 35737953509409) (lf 35737953509409)) (node (lf 16846266603) (lf 16576544838) (lf 16846266603) (lf 16846266603)) (node (lf 3457321) (lf 129752305074196) (lf 3457321) (lf 3457321))))) (node (node (node (node (lf 155655) (lf 3522871) (lf 8191345242015231868948) (lf 155655)) (node (lf 123708011454623) (lf 1035933476740448320) (lf 123708011454623) (lf 123708011454623)) (node (lf 1728707) (lf 1135039058096914462) (lf 1728707) (lf 1728707)) (node (lf 139104127590605) (lf 130853897093200) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1155211) (lf 3342701) (lf 1071944679627030560) (lf 1155211)) (node (lf 15906250925) (lf 138554572824700) (lf 15906250925) (lf 15906250925)) (node (lf 6241820755) (lf 1117024663211278420) (lf 6241820755) (lf 6241820755)) (node (lf 7852564533) (lf 122054918258696) (lf 7852564533) (lf 7852564533))) (node (node (lf 14429642899) (lf 16912572540) (lf 1153051255569743942) (lf 14429642899)) (node (lf 1482901) (lf 123156980039726) (lf 1482901) (lf 1482901)) (node (lf 68725718605909) (lf 1071955127001006092) (lf 68725718605909) (lf 68725718605909)) (node (lf 16980549853) (lf 9395896332) (lf 16980549853) (lf 16980549853))) (node (node (lf 14832345243) (lf 783718703467708456) (lf 14832345243) (lf 14832345243)) (node (lf 12550840493) (lf 139654620758136) (lf 12550840493) (lf 12550840493)) (node (lf 15101304993) (lf 135800424022048) (lf 15101304993) (lf 15101304993)) (node (lf 3449251) (lf 8117360104038119899150) (lf 3449251) (lf 3449251)))) (node (node (node (lf 1597603) (lf 3260741) (lf 129752707727386) (lf 1597603)) (node (lf 15369412771) (lf 126457260105830) (lf 15369412771) (lf 15369412771)) (node (lf 1486246157188972554) (lf 1080962878158569516) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13503584176538181550126) (lf 1112519965682810988) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 9961593097067773902854) (lf 3473785) (lf 140749300564016) (lf 9961593097067773902854)) (node (lf 105015240155279) (lf 95667980976156) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104419007622332438) (lf 1135039062928752742) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 974935) (lf 8781641045777941495816) (lf 974935) (lf 974935))) (node (node (lf 10268893333) (lf 131951597019160) (lf 9445804943405474496604) (lf 10268893333)) (node (lf 1515687) (lf 136351925076026) (lf 1515687) (lf 1515687)) (node (lf 9298167940976811344028) (lf 1153019920428040206) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 9445881521099734106302) (lf 990868890010124300) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 52229017165839) (lf 864785695783780396) (lf 52229017165839) (lf 52229017165839)) (node (lf 1135012671697354924) (lf 8412426952121298173980) (lf 1135012671697354924) (lf 1135012671697354924)) (node (lf 134156258156770) (lf 1466438) (lf 134156258156770) (lf 134156258156770)) (node (lf 3162383) (lf 9445732842930482954254) (lf 3162383) (lf 3162383)))) (node (node (node (lf 1006706695) (lf 3260753) (lf 1071941381092147226) (lf 1006706695)) (node (lf 6912548903) (lf 131955624009812) (lf 6912548903) (lf 6912548903)) (node (lf 15906611405) (lf 131954818629690) (lf 15906611405) (lf 15906611405)) (node (lf 141303419347121) (lf 78074452492296) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 14161207443) (lf 13087473688) (lf 129757271130206) (lf 14161207443)) (node (lf 1369129474381430828) (lf 116558836432926) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711950549) (lf 135798813409288) (lf 16711950549) (lf 16711950549)) (node (lf 8523833403) (lf 9445372553860781031436) (lf 8523833403) (lf 8523833403))) (node (node (lf 85231410240267290920763402) (lf 109961632899100) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3825639449) (lf 16913072252) (lf 3825639449) (lf 3825639449)) (node (lf 140202833862871) (lf 990890334245060628) (lf 140202833862871) (lf 140202833862871)) (node (lf 14167680482238421270592) (lf 5903624714399380570126) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 105014166282383) (lf 954862086377865268) (lf 105014166282383) (lf 105014166282383)) (node (lf 12953575599) (lf 1035937875927810076) (lf 12953575599) (lf 12953575599)) (node (lf 197920146899044) (lf 16577839214) (lf 197920146899044) (lf 197920146899044)) (node (lf 3195163) (lf 720657308937617428) (lf 3195163) (lf 3195163)))) (node (node (node (lf 1188972293469052932) (lf 3162463) (lf 130852622024736) (lf 1188972293469052932)) (node (lf 3825541129) (lf 1035951072684589152) (lf 3825541129) (lf 3825541129)) (node (lf 14966972559) (lf 131956429357152) (lf 14966972559) (lf 14966972559)) (node (lf 2023635) (lf 8117261021547782684680) (lf 2023635) (lf 2023635))) (node (node (lf 99516071190661) (lf 13087801408) (lf 8707863098672456384560) (lf 99516071190661)) (node (lf 483379) (lf 16107503656) (lf 483379) (lf 483379)) (node (lf 6376104027) (lf 806232303625043980) (lf 6376104027) (lf 6376104027)) (node (lf 14020102025499227619420) (lf 693631313797922828) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 15944730714125) (lf 810734803673841694) (lf 15944730714125) (lf 15944730714125)) (node (lf 12416524441) (lf 126458870415456) (lf 12416524441) (lf 12416524441)) (node (lf 53332689952801) (lf 84667093377050) (lf 53332689952801) (lf 53332689952801)) (node (lf 141304224555201) (lf 87970459942926) (lf 141304224555201) (lf 141304224555201))) (node (node (lf 18144022470681) (lf 109963646165050) (lf 18144022470681) (lf 18144022470681)) (node (lf 11806492703664705568800) (lf 9298185919634883772444) (lf 11806492703664705568800) (lf 11806492703664705568800)) (node (lf 68726792478821) (lf 122057803939910) (lf 68726792478821) (lf 68726792478821)) (node (lf 3457325) (lf 792714903646765076) (lf 3457325) (lf 3457325))))) (node (node (node (node (lf 1204357) (lf 3440955) (lf 8707863083279293595668) (lf 1204357)) (node (lf 864779649745649816) (lf 1135012668542779456) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 21744091140) (lf 900822191330246696) (lf 21744091140) (lf 21744091140)) (node (lf 9298240007368016167084) (lf 140754065293392) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 24740957888517) (lf 3482023) (lf 9445723845626832846880) (lf 24740957888517)) (node (lf 1417357) (lf 1135043458626453624) (lf 1417357) (lf 1417357)) (node (lf 14832804051) (lf 1080989269927690336) (lf 14832804051) (lf 14832804051)) (node (lf 16712114389) (lf 792708306576998408) (lf 16712114389) (lf 16712114389))) (node (node (lf 7895918115861830975622) (lf 878287699444989976) (lf 1071977664975962192) (lf 7895918115861830975622)) (node (lf 466995) (lf 139649654702126) (lf 466995) (lf 466995)) (node (lf 68725987057693) (lf 666610813599121422) (lf 68725987057693) (lf 68725987057693)) (node (lf 70927023726687) (lf 130851279847436) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 10805813389) (lf 864783496760524840) (lf 10805813389) (lf 10805813389)) (node (lf 16980074653) (lf 1080949682676662296) (lf 16980074653) (lf 16980074653)) (node (lf 1859683) (lf 1112510064977739808) (lf 1859683) (lf 1859683)) (node (lf 3383707) (lf 1062927584633339918) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1409359877) (lf 3211591) (lf 792718202181648410) (lf 1409359877)) (node (lf 12148088965) (lf 136352864755832) (lf 12148088965) (lf 12148088965)) (node (lf 1925325) (lf 1035937877001551916) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 5460866824533992112136) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 783713206178758790) (lf 3375485) (lf 15838576710) (lf 783713206178758790)) (node (lf 131404458745999) (lf 116558702215196) (lf 131404458745999) (lf 131404458745999)) (node (lf 1108007568553951382) (lf 1144052859924365436) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 2023639) (lf 9445795890026731372552) (lf 2023639) (lf 2023639))) (node (node (lf 88520954912905) (lf 1143997877564981272) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466535) (lf 125357211287616) (lf 1466535) (lf 1466535)) (node (lf 1826911) (lf 1112477078823108628) (lf 1826911) (lf 1826911)) (node (lf 2105473) (lf 1152998479011381260) (lf 2105473) (lf 2105473))) (node (node (lf 52228882915343) (lf 1144008872681259052) (lf 52228882915343) (lf 52228882915343)) (node (lf 1135012671294636188) (lf 8264898035527627112476) (lf 1135012671294636188) (lf 1135012671294636188)) (node (lf 6912794663) (lf 974928) (lf 6912794663) (lf 6912794663)) (node (lf 3326223) (lf 5903651739295679725588) (lf 3326223) (lf 3326223)))) (node (node (node (lf 4764917767) (lf 3391829) (lf 9445723842328297963546) (lf 4764917767)) (node (lf 11745435815) (lf 1144030866671910996) (lf 11745435815) (lf 11745435815)) (node (lf 1695823) (lf 1117024661466447930) (lf 1695823) (lf 1695823)) (node (lf 140753663541424) (lf 5682263782215928414216) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 46731190509587) (lf 13087522846) (lf 96762392526896) (lf 46731190509587)) (node (lf 132504104607919) (lf 126454441230366) (lf 132504104607919) (lf 132504104607919)) (node (lf 16711852185) (lf 999897532694511624) (lf 16711852185) (lf 16711852185)) (node (lf 16980598971) (lf 6493920523659648335884) (lf 16980598971) (lf 16980598971))) (node (node (lf 102815008792731) (lf 963877533110681628) (lf 102815008792731) (lf 102815008792731)) (node (lf 8120705081) (lf 16107864148) (lf 8120705081) (lf 8120705081)) (node (lf 140202699579551) (lf 1062947928283119636) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002353) (lf 666610815545278478) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 122606218076311) (lf 1008905281906409524) (lf 122606218076311) (lf 122606218076311)) (node (lf 12819325087) (lf 1080980469271134236) (lf 12819325087) (lf 12819325087)) (node (lf 1925227) (lf 135801497763888) (lf 1925227) (lf 1925227)) (node (lf 3440927) (lf 8707583860102396117012) (lf 3440927) (lf 3440927)))) (node (node (node (lf 92919001325701) (lf 3375457) (lf 8117360113933724549152) (lf 92919001325701)) (node (lf 97318121824393) (lf 1135030260728823904) (lf 97318121824393) (lf 97318121824393)) (node (lf 184724396580942) (lf 1135032463845720164) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056371) (lf 6493974564656153624584) (lf 2056371) (lf 2056371))) (node (node (lf 7822230220957885309074) (lf 14228676692) (lf 122052099571782) (lf 7822230220957885309074)) (node (lf 1532083) (lf 102266124582956) (lf 1532083) (lf 1532083)) (node (lf 14967087323) (lf 9396215820) (lf 14967087323) (lf 14967087323)) (node (lf 141304224768221) (lf 8781343810401557757964) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 51129505521685) (lf 109961767116830) (lf 51129505521685) (lf 51129505521685)) (node (lf 1531963) (lf 139653010145376) (lf 1531963) (lf 1531963)) (node (lf 70925010313249) (lf 98416626106394) (lf 70925010313249) (lf 70925010313249)) (node (lf 9482770506747171700960) (lf 8781370833098833657870) (lf 9482770506747171700960) (lf 9482770506747171700960))) (node (node (lf 53328528793625) (lf 963877535123947578) (lf 53328528793625) (lf 53328528793625)) (node (lf 106115691323553) (lf 1135039057962696732) (lf 106115691323553) (lf 106115691323553)) (node (lf 1639378441399517284) (lf 130849870561350) (lf 1639378441399517284) (lf 1639378441399517284)) (node (lf 3211569) (lf 8781442893991406600212) (lf 3211569) (lf 3211569))))) (node (node (node (node (lf 1204359) (lf 3350935) (lf 87971265249306) (lf 1204359)) (node (lf 1008911880453079192) (lf 116561655455828) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1468229558850871302) (lf 1117002670025932840) (lf 1468229558850871302) (lf 1468229558850871302)) (node (lf 9298240007367613317292) (lf 1112518865097424988) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 9887652997285959254020) (lf 3473779) (lf 8781713116566119088160) (lf 9887652997285959254020)) (node (lf 1433647) (lf 1144052856904466556) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 1135039062526099552) (lf 14832803989) (lf 14832803989)) (node (lf 16980549813) (lf 1071931485487415304) (lf 16980549813) (lf 16980549813))) (node (node (lf 18143619751945) (lf 864774700667502616) (lf 1153043558988234832) (lf 18143619751945)) (node (lf 516147) (lf 16107601972) (lf 516147) (lf 516147)) (node (lf 12839492374438441861148) (lf 9529876494) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 141304358985967) (lf 8117360102938608271372) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 121506572181645) (lf 1008898684836642856) (lf 121506572181645) (lf 121506572181645)) (node (lf 12953428125) (lf 8265006119719660945432) (lf 12953428125) (lf 12953428125)) (node (lf 15504007331) (lf 1112518861070893088) (lf 15504007331) (lf 15504007331)) (node (lf 3227913) (lf 999877188910710798) (lf 3227913) (lf 3227913)))) (node (node (node (lf 172037) (lf 3162443) (lf 84667764621338) (lf 172037)) (node (lf 810742502202294404) (lf 139651400097918) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 1925327) (lf 9150593961442522431532) (lf 1925327) (lf 1925327)) (node (lf 9372026984762366017710) (lf 8117197971152999383048) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 7600842271574514024582) (lf 3539325) (lf 14898937936) (lf 7600842271574514024582)) (node (lf 1071961176731410574) (lf 16107405340) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14430150809) (lf 666607515064238088) (lf 14430150809) (lf 14430150809)) (node (lf 17249018101) (lf 78074720927756) (lf 17249018101) (lf 17249018101))) (node (node (lf 12416393365) (lf 756690508633669660) (lf 12416393365) (lf 12416393365)) (node (lf 2023615) (lf 138551351017536) (lf 2023615) (lf 2023615)) (node (lf 53332690001951) (lf 806241100255068180) (lf 53332690001951) (lf 53332690001951)) (node (lf 70927023808609) (lf 9445723834631716569100) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 86441664369572614550798358) (lf 1008901983371526190) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8523358271) (lf 9150341751067296202780) (lf 8523358271) (lf 8523358271)) (node (lf 1108016365720846502) (lf 16577691740) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3277077) (lf 693635711844433940) (lf 3277077) (lf 3277077)))) (node (node (node (lf 10134560903) (lf 3408215) (lf 9445795899922336022554) (lf 10134560903)) (node (lf 11745419399) (lf 131955757768790) (lf 11745419399) (lf 11745419399)) (node (lf 5436465167) (lf 9150593972437638709312) (lf 5436465167) (lf 5436465167)) (node (lf 111830139851395718072385586) (lf 666607517010395144) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 46732801187861) (lf 13087637548) (lf 1071953475719970864) (lf 46732801187861)) (node (lf 864788446912544936) (lf 139648580960286) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 16711753881) (lf 1153057303420731400) (lf 16711753881) (lf 16711753881)) (node (lf 16846119099) (lf 8191020978444014092300) (lf 16846119099) (lf 16846119099))) (node (node (lf 8043492070650799079562) (lf 131954482839580) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 94300641436780481642561560) (lf 123159664394326) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 9371954918371161129118) (lf 1153019920830693396) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358904033) (lf 8781316789903305113614) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 122608365592719) (lf 131953476067380) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325151) (lf 9371909845535072895004) (lf 17114325151) (lf 17114325151)) (node (lf 7449960547) (lf 1071955129416925232) (lf 7449960547) (lf 7449960547)) (node (lf 3277089) (lf 9932685332) (lf 3277089) (lf 3277089)))) (node (node (node (lf 900803497552822404) (lf 3408231) (lf 87966299504672) (lf 900803497552822404)) (node (lf 101716705222793) (lf 131956697751652) (lf 101716705222793) (lf 101716705222793)) (node (lf 5839167571) (lf 136355549610104) (lf 5839167571) (lf 5839167571)) (node (lf 9224480056518695862450) (lf 8191075019440519381000) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1237015) (lf 15033983072) (lf 999920069864292422) (lf 1237015)) (node (lf 1387139475112869908) (lf 117659287601196) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 14967070931) (lf 98415686582284) (lf 14967070931) (lf 14967070931)) (node (lf 16980599005) (lf 720652911562194956) (lf 16980599005) (lf 16980599005))) (node (node (lf 88521223397517) (lf 1008893187278503966) (lf 88521223397517) (lf 88521223397517)) (node (lf 1414197357163462682) (lf 16108011622) (lf 1414197357163462682) (lf 1414197357163462682)) (node (lf 12987084341976316379168) (lf 1112511164086730778) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9482761497348356702400) (lf 9530114062) (lf 9482761497348356702400) (lf 9482761497348356702400))) (node (node (lf 53330676293661) (lf 131954483085370) (lf 53330676293661) (lf 53330676293661)) (node (lf 17248559289) (lf 8486511167091189219358) (lf 17248559289) (lf 17248559289)) (node (lf 1639378441399468076) (lf 120952453726259) (lf 1639378441399468076) (lf 1639378441399468076)) (node (lf 3424565) (lf 1062930883168223252) (lf 3424565) (lf 3424565)))))) (node (node (node (node (node (lf 90117) (lf 3424567) (lf 1062930883168305172) (lf 90117)) (node (lf 10625756967207516209176) (lf 1008911878976176192) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197695649) (lf 9371972897029367824414) (lf 141300197695649) (lf 141300197695649)) (node (lf 139104396091597) (lf 135804584968272) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 106507) (lf 3195245) (lf 990879885126402080) (lf 106507)) (node (lf 164933992292364) (lf 1135033559263707238) (lf 164933992292364) (lf 164933992292364)) (node (lf 14698569875) (lf 1080987070099095636) (lf 14698569875) (lf 14698569875)) (node (lf 8389566549) (lf 9127378952) (lf 8389566549) (lf 8389566549))) (node (node (lf 10671562903) (lf 1966275) (lf 1071978764487606342) (lf 10671562903)) (node (lf 1515701) (lf 102266258800686) (lf 1515701) (lf 1515701)) (node (lf 9224371956933029675162) (lf 1112511163147206668) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 17249050845) (lf 9445453618654073847820) (lf 17249050845) (lf 17249050845))) (node (node (lf 121506572230805) (lf 1144001176099864606) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953542829) (lf 16913399932) (lf 12953542829) (lf 12953542829)) (node (lf 15101321377) (lf 16577200160) (lf 15101321377) (lf 15101321377)) (node (lf 3318163) (lf 140747018862606) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1597579) (lf 3178821) (lf 10335420442) (lf 1597579)) (node (lf 11611218083) (lf 123158725681248) (lf 11611218083) (lf 11611218083)) (node (lf 876623) (lf 1080989266169593896) (lf 876623) (lf 876623)) (node (lf 13503584176538450182222) (lf 1062971569863491678) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 7527046286980775231620) (lf 3408249) (lf 122057602613296) (lf 7527046286980775231620)) (node (lf 11142328850567662002214) (lf 86871887822876) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 52232641470535) (lf 1080990369707769956) (lf 52232641470535) (lf 52232641470535)) (node (lf 991351) (lf 1152996279988125704) (lf 991351) (lf 991351))) (node (node (lf 10330428900450345598984) (lf 1008889888743620632) (lf 8781650099156684619868) (lf 10330428900450345598984)) (node (lf 93696104730989123072213014) (lf 125356808634426) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 139103053717661) (lf 135799216062478) (lf 139103053717661) (lf 139103053717661)) (node (lf 140204578824415) (lf 1062926485121712140) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 18144022454295) (lf 131954482937896) (lf 18144022454295) (lf 18144022454295)) (node (lf 16980025501) (lf 1144046256949018648) (lf 16980025501) (lf 16980025501)) (node (lf 958565) (lf 12013928496) (lf 958565) (lf 958565)) (node (lf 3260685) (lf 8781641049076476379150) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1155205) (lf 3178833) (lf 990876586591518746) (lf 1155205)) (node (lf 1026919682631073924) (lf 1026937276360065108) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 1794187) (lf 1080969475362652206) (lf 1794187) (lf 1794187)) (node (lf 141303419363565) (lf 5460875831733246869512) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 10403094675) (lf 3539327) (lf 129757136912476) (lf 10403094675)) (node (lf 35737416622121) (lf 95668115193886) (lf 35737416622121) (lf 35737416622121)) (node (lf 14430052505) (lf 12013600776) (lf 14430052505) (lf 14430052505)) (node (lf 8389615723) (lf 8190993956846249820172) (lf 8389615723) (lf 8389615723))) (node (node (lf 6789122479188201341064) (lf 837755301926486044) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1515577) (lf 15436677222) (lf 1515577) (lf 1515577)) (node (lf 105785658228184424664186958) (lf 98416223453204) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (node (lf 70926889394241) (lf 9445795892225754628108) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 122606352326811) (lf 864790093830291508) (lf 122606352326811) (lf 122606352326811)) (node (lf 8523341871) (lf 8265006121918684200988) (lf 8523341871) (lf 8523341871)) (node (lf 6913040425) (lf 16577822828) (lf 6913040425) (lf 6913040425)) (node (lf 3490073) (lf 9445426601454356086804) (lf 3490073) (lf 3490073)))) (node (node (node (lf 1188963496369373188) (lf 3195229) (lf 120957017227296) (lf 1188963496369373188)) (node (lf 2751782921) (lf 1026943869671735392) (lf 2751782921) (lf 2751782921)) (node (lf 6375989263) (lf 1144046259633373248) (lf 6375989263) (lf 6375989263)) (node (lf 2007219) (lf 84671522357256) (lf 2007219) (lf 2007219))) (node (node (lf 99516071190675) (lf 12483387450) (lf 8191345257408394657840) (lf 99516071190675)) (node (lf 1080969475564863656) (lf 116559507521576) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1117015867253129368) (lf 1112470481216372748) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 70926889492573) (lf 84671790792716) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 18143888236565) (lf 1144000076588236828) (lf 18143888236565) (lf 18143888236565)) (node (lf 12953526441) (lf 138552827412566) (lf 12953526441) (lf 12953526441)) (node (lf 70925010329693) (lf 12013748250) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224751809) (lf 693632413309550606) (lf 141304224751809) (lf 141304224751809))) (node (node (lf 8191210140627843072142) (lf 1144013270727770164) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 70922862469153) (lf 8486529180390187106332) (lf 70922862469153) (lf 70922862469153)) (node (lf 16040943843) (lf 120958292295750) (lf 16040943843) (lf 16040943843)) (node (lf 3506473) (lf 130851816718356) (lf 3506473) (lf 3506473))))) (node (node (node (node (lf 9518673074317735018500) (lf 3309881) (lf 8707854076080038838292) (lf 9518673074317735018500)) (node (lf 106113677893785) (lf 131954281373760) (lf 106113677893785) (lf 106113677893785)) (node (lf 1859779) (lf 1144046257351671838) (lf 1859779) (lf 1859779)) (node (lf 139104127590573) (lf 135805658841168) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 1171595) (lf 3211631) (lf 8191345248612301635616) (lf 1171595)) (node (lf 11879686285) (lf 139654083887115) (lf 11879686285) (lf 11879686285)) (node (lf 7852499029) (lf 1135039061720793172) (lf 7852499029) (lf 7852499029)) (node (lf 7852433461) (lf 129751499767816) (lf 7852433461) (lf 7852433461))) (node (node (lf 10671546503) (lf 16913031292) (lf 1153052355081388102) (lf 10671546503)) (node (lf 2007221) (lf 16107552814) (lf 2007221) (lf 2007221)) (node (lf 51133398294557) (lf 1112519959240359948) (lf 51133398294557) (lf 51133398294557)) (node (lf 16980484317) (lf 120955675049996) (lf 16980484317) (lf 16980484317))) (node (node (lf 88521223348365) (lf 810740301231980584) (lf 88521223348365) (lf 88521223348365)) (node (lf 16980074677) (lf 139654889193596) (lf 16980074677) (lf 16980074677)) (node (lf 141302345474209) (lf 87966299349024) (lf 141302345474209) (lf 141302345474209)) (node (lf 3514795) (lf 8191147080333092323342) (lf 3514795) (lf 3514795)))) (node (node (node (lf 7158066364012550996100) (lf 3293509) (lf 130852219371546) (lf 7158066364012550996100)) (node (lf 12148121769) (lf 126457260564582) (lf 12148121769) (lf 12148121769)) (node (lf 1695949) (lf 1080966176693501996) (lf 1695949) (lf 1695949)) (node (lf 140203907735787) (lf 1153057310131617900) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 9961593105863866925062) (lf 3506553) (lf 655430) (lf 9961593105863866925062)) (node (lf 131404458762415) (lf 102265050841116) (lf 131404458762415) (lf 131404458762415)) (node (lf 14967038163) (lf 1144046262183510118) (lf 14967038163) (lf 14967038163)) (node (lf 2040055) (lf 9445723832432693313544) (lf 2040055) (lf 2040055))) (node (node (lf 88520954929289) (lf 131954482806808) (lf 8781713150650979549278) (lf 88520954929289)) (node (lf 1515671) (lf 138550948364346) (lf 1515671) (lf 1515671)) (node (lf 9298167940976811278492) (lf 806229005626982420) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 9445881521099733975230) (lf 999876089399083020) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 17044242358287) (lf 1008900883859898412) (lf 17044242358287) (lf 17044242358287)) (node (lf 1135012671697354908) (lf 1080950782456741916) (lf 1135012671697354908) (lf 1135012671697354908)) (node (lf 1892455) (lf 2023494) (lf 1892455) (lf 1892455)) (node (lf 3211535) (lf 8781713106670514438158) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1543577607) (lf 3293521) (lf 1153006175592775706) (lf 1543577607)) (node (lf 3154436131) (lf 1135023663659057236) (lf 3154436131) (lf 3154436131)) (node (lf 14832738445) (lf 1080980471284400186) (lf 14832738445) (lf 14832738445)) (node (lf 140753663541484) (lf 6493893499862860808200) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 14161240211) (lf 10470121500) (lf 130856782774366) (lf 14161240211)) (node (lf 1369129474381430824) (lf 117658348077086) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101239449) (lf 74772159815688) (lf 15101239449) (lf 15101239449)) (node (lf 17114833147) (lf 5682263784414951669772) (lf 17114833147) (lf 17114833147))) (node (node (lf 85232590831888008332066826) (lf 109964250284060) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 8120639541) (lf 17047289982) (lf 8120639541) (lf 8120639541)) (node (lf 140202833862863) (lf 1112510064172433428) (lf 140202833862863) (lf 140202833862863)) (node (lf 14167680482238152835136) (lf 81373390077966) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 122606352326799) (lf 954870335466537012) (lf 122606352326799) (lf 122606352326799)) (node (lf 12953575583) (lf 131954818383900) (lf 12953575583) (lf 12953575583)) (node (lf 197918938923048) (lf 17181335680) (lf 197918938923048) (lf 197918938923048)) (node (lf 3277083) (lf 720657309608706068) (lf 3277083) (lf 3277083)))) (node (node (node (lf 92919001325703) (lf 3211615) (lf 140748226822176) (lf 92919001325703)) (node (lf 10920724719606218145800) (lf 131956428857440) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 16040714383) (lf 1035953272043389028) (lf 16040714383) (lf 16040714383)) (node (lf 2023603) (lf 8191047997842755108872) (lf 2023603) (lf 2023603))) (node (node (lf 117110136316053) (lf 1638539) (lf 8781650074967428808752) (lf 117110136316053)) (node (lf 417827) (lf 136350717116456) (lf 417827) (lf 417827)) (node (lf 6241869851) (lf 1112477078286237708) (lf 6241869851) (lf 6241869851)) (node (lf 14020102025499227553884) (lf 8117261023746805940236) (lf 14020102025499227553884) (lf 14020102025499227553884))) (node (node (lf 51129237069845) (lf 878300893987373086) (lf 51129237069845) (lf 51129237069845)) (node (lf 16711622825) (lf 16107962464) (lf 16711622825) (lf 16711622825)) (node (lf 70925010329633) (lf 98416626024474) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303956250849) (lf 720654011073822734) (lf 141303956250849) (lf 141303956250849))) (node (node (lf 35736342749213) (lf 109964250529850) (lf 35736342749213) (lf 35736342749213)) (node (lf 12953575601) (lf 1080990364875931676) (lf 12953575601) (lf 12953575601)) (node (lf 59930565189677) (lf 135804584968262) (lf 59930565189677) (lf 59930565189677)) (node (lf 3522861) (lf 8117360107336654782484) (lf 3522861) (lf 3522861))))) (node (node (node (node (lf 1335429) (lf 3473723) (lf 8781650059574266019860) (lf 1335429)) (node (lf 1008894837821505688) (lf 1135014321366990912) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 178127595274244) (lf 1026930677478359080) (lf 178127595274244) (lf 178127595274244)) (node (lf 8855504637150434525356) (lf 999920075568562268) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 1206980094170578948) (lf 3359091) (lf 8707863089876363362336) (lf 1206980094170578948)) (node (lf 1941677) (lf 1144050654123114616) (lf 1941677) (lf 1941677)) (node (lf 14295916693) (lf 1080990369439334496) (lf 14295916693) (lf 14295916693)) (node (lf 16712114357) (lf 8707655911099364409352) (lf 16712114357) (lf 16712114357))) (node (node (lf 1253401) (lf 756688309610414104) (lf 1153042459476590672) (lf 1253401)) (node (lf 516153) (lf 13423247412) (lf 516153) (lf 516153)) (node (lf 68725718556701) (lf 806225706689396750) (lf 68725718556701) (lf 68725718556701)) (node (lf 69826438225983) (lf 140746884644876) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 121506840682637) (lf 109962438205480) (lf 121506840682637) (lf 121506840682637)) (node (lf 12953493677) (lf 6641539518842936737816) (lf 12953493677) (lf 12953493677)) (node (lf 6913040483) (lf 999887084515123232) (lf 6913040483) (lf 6913040483)) (node (lf 3424519) (lf 1071934784022298638) (lf 3424519) (lf 3424519)))) (node (node (node (lf 73733) (lf 3227975) (lf 8117360110635189665818) (lf 73733)) (node (lf 15369412777) (lf 136352865214584) (lf 15369412777) (lf 15369412777)) (node (lf 1679499) (lf 1117002670294368300) (lf 1679499) (lf 1679499)) (node (lf 140203907735759) (lf 5682227753418909384712) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 927828394254614662) (lf 3391869) (lf 15972810822) (lf 927828394254614662)) (node (lf 855780697969049742) (lf 123155772080156) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 15101255893) (lf 135800021213210) (lf 15101255893) (lf 15101255893)) (node (lf 2039929) (lf 9445804897225986129928) (lf 2039929) (lf 2039929))) (node (node (lf 10805780629) (lf 1144021517937393688) (lf 10805780629) (lf 10805780629)) (node (lf 1466519) (lf 126456722931776) (lf 1466519) (lf 1466519)) (node (lf 53332690034775) (lf 9932529684) (lf 53332690034775) (lf 53332690034775)) (node (lf 70927023841401) (lf 8191345237617185357836) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 52228882882575) (lf 837765197531136046) (lf 52228882882575) (lf 52228882882575)) (node (lf 4362592315) (lf 8412471988117571960860) (lf 4362592315) (lf 4362592315)) (node (lf 108203214782563297027211302) (lf 2023504) (lf 108203214782563297027211302) (lf 108203214782563297027211302)) (node (lf 3178773) (lf 84672327663636) (lf 3178773) (lf 3178773)))) (node (node (node (lf 4765048839) (lf 3424597) (lf 8707863086577828479002) (lf 4765048839)) (node (lf 11342766215) (lf 1008923973604081750) (lf 11342766215) (lf 11342766215)) (node (lf 5436465223) (lf 1135039059975962682) (lf 5436465223) (lf 5436465223)) (node (lf 140753663525040) (lf 5903624711100845686792) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 29139004497941) (lf 11275427880) (lf 990888681219342384) (lf 29139004497941)) (node (lf 132503030833321) (lf 16107421726) (lf 132503030833321) (lf 132503030833321)) (node (lf 16711950537) (lf 1062947927477813256) (lf 16711950537) (lf 16711950537)) (node (lf 17114816747) (lf 666609715362562060) (lf 17114816747) (lf 17114816747))) (node (node (lf 102815008776339) (lf 1008892087766876188) (lf 102815008776339) (lf 102815008776339)) (node (lf 3825541145) (lf 136353669906516) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918371161194702) (lf 1062930883906732052) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304359002337) (lf 8117234003248553295886) (lf 141304359002337) (lf 141304359002337))) (node (node (lf 105014032031887) (lf 1008913530995081268) (lf 105014032031887) (lf 105014032031887)) (node (lf 17114325179) (lf 9298113862040845713436) (lf 17114325179) (lf 17114325179)) (node (lf 7449976939) (lf 135801497845808) (lf 7449976939) (lf 7449976939)) (node (lf 3490079) (lf 8781370836397368541204) (lf 3490079) (lf 3490079)))) (node (node (node (lf 110511187370117) (lf 3440993) (lf 8191147090228696973344) (lf 110511187370117)) (node (lf 12416589993) (lf 1135030264486920288) (lf 12416589993) (lf 12416589993)) (node (lf 22549241934) (lf 1144039663100477540) (lf 22549241934) (lf 22549241934)) (node (lf 1859795) (lf 720650711867850760) (lf 1859795) (lf 1859795))) (node (node (lf 7822230218758660702340) (lf 14362435670) (lf 129749620490310) (lf 7822230218758660702340)) (node (lf 1466531) (lf 105564659515436) (lf 1466531) (lf 1466531)) (node (lf 14832853203) (lf 16577036300) (lf 14832853203) (lf 14832853203)) (node (lf 17249050875) (lf 9445426597056309575692) (lf 17249050875) (lf 17249050875))) (node (node (lf 51129505521677) (lf 954849991749959710) (lf 51129505521677) (lf 51129505521677)) (node (lf 1414164371814629402) (lf 16107995236) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 70925010214945) (lf 135800021450778) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171569856) (lf 9445453619753585475598) (lf 9482770506747171569856) (lf 9482770506747171569856))) (node (node (lf 53330676293663) (lf 1008908580441292858) (lf 53330676293663) (lf 53330676293663)) (node (lf 141300197744801) (lf 1144046257217454108) (lf 141300197744801) (lf 141300197744801)) (node (lf 1639370194860933164) (lf 135805658841158) (lf 1639370194860933164) (lf 1639370194860933164)) (node (lf 3309873) (lf 81369229738004) (lf 3309873) (lf 3309873))))) (node (node (node (node (lf 1335431) (lf 3408193) (lf 8117288053041151606810) (lf 1335431)) (node (lf 1008911880453062808) (lf 116561655914580) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1468229559387742214) (lf 1135017068535447592) (lf 1468229559387742214) (lf 1468229559387742214)) (node (lf 1957999) (lf 1071977669606621276) (lf 1957999) (lf 1957999))) (node (node (lf 774704907278172292) (lf 3506547) (lf 9445795903220870905888) (lf 774704907278172292)) (node (lf 26941189316623) (lf 13423018008) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416725) (lf 1144046261780856928) (lf 16443416725) (lf 16443416725)) (node (lf 16443547861) (lf 1152996279988043784) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 109961364463640) (lf 1071986461069115472) (lf 31337759285257)) (node (lf 417831) (lf 138550545711156) (lf 417831) (lf 417831)) (node (lf 12839492372788973043740) (lf 12013649934) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 141304358985951) (lf 8191147079233580695564) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 14832345237) (lf 1008913530189774888) (lf 14832345237) (lf 14832345237)) (node (lf 16980123821) (lf 1080981568514342936) (lf 16980123821) (lf 16980123821)) (node (lf 8634112179769926238370) (lf 1071955128343183392) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3326217) (lf 1062927584633421838) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9463472261) (lf 3195211) (lf 990876586591436826) (lf 9463472261)) (node (lf 1026919682631073954) (lf 963886877818667092) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 1695883) (lf 1135039059036438572) (lf 1695883) (lf 1695883)) (node (lf 8855513644349823500462) (lf 8190984947447971807240) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 1204243) (lf 3359103) (lf 15838576720) (lf 1204243)) (node (lf 1071961176664227982) (lf 136349911810076) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255881) (lf 806225706286743560) (lf 15101255881) (lf 15101255881)) (node (lf 16712114361) (lf 6493893502061884063756) (lf 16712114361) (lf 16712114361))) (node (node (lf 101715631349897) (lf 878294296783290396) (lf 101715631349897) (lf 101715631349897)) (node (lf 1368215) (lf 139650862661696) (lf 1368215) (lf 1368215)) (node (lf 69825498701855) (lf 81368558493716) (lf 69825498701855) (lf 69825498701855)) (node (lf 70927023808577) (lf 8707863078881247084556) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 86441664369572064459407374) (lf 1008913530592428078) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4228341807) (lf 1080958479038251036) (lf 4228341807) (lf 4228341807)) (node (lf 135255434215590) (lf 14898937907) (lf 135255434215590) (lf 135255434215590)) (node (lf 3326229) (lf 8117261028144852451348) (lf 3326229) (lf 3326229)))) (node (node (node (lf 11208302727) (lf 3424599) (lf 9445804907121590779930) (lf 11208302727)) (node (lf 15503581351) (lf 131955758227542) (lf 15503581351) (lf 15503581351)) (node (lf 6375989319) (lf 9298167925027583557696) (lf 6375989319) (lf 6375989319)) (node (lf 2023669) (lf 8117233999950018412552) (lf 2023669) (lf 2023669))) (node (node (lf 83417800140907063963435012) (lf 11678081070) (lf 990888681219424304) (lf 83417800140907063963435012)) (node (lf 8855301943827497320616) (lf 94569274638376) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 1117015867253227720) (lf 806222408020246540) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 9372081034554964132026) (lf 8707529812508821061644) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 8043618172539944263818) (lf 1116978478823964700) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 12953526453) (lf 125358687682646) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918370892693662) (lf 1153057304226037780) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358904001) (lf 9445399576558056931342) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 7010483411371519295630) (lf 131954483036212) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 1581121) (lf 8412724189696705167388) (lf 1581121) (lf 1581121)) (node (lf 8255299691) (lf 1112519961656279088) (lf 8255299691) (lf 8255299691)) (node (lf 3326241) (lf 9932767252) (lf 3326241) (lf 3326241)))) (node (node (node (lf 900812293645844612) (lf 3178857) (lf 990879885126320160) (lf 900812293645844612)) (node (lf 828759099802173576) (lf 1117018065000661092) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14698586323) (lf 138554572865660) (lf 14698586323) (lf 14698586323)) (node (lf 8389599349) (lf 8707583853505326350344) (lf 8389599349) (lf 8389599349))) (node (node (lf 2080579607) (lf 15301959780) (lf 1062970465587003462) (lf 2080579607)) (node (lf 1387172460663054386) (lf 123156845821996) (lf 1387172460663054386) (lf 1387172460663054386)) (node (lf 16846151899) (lf 135799081926668) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 8117288045344570212364) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 10805813403) (lf 1008913529518686238) (lf 10805813403) (lf 10805813403)) (node (lf 12819325083) (lf 136354877866086) (lf 12819325083) (lf 12819325083)) (node (lf 15101321437) (lf 1062947928685772826) (lf 15101321437) (lf 15101321437)) (node (lf 3162371) (lf 120955809267726) (lf 3162371) (lf 3162371))) (node (node (lf 53330676293657) (lf 1144021520219095098) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953460897) (lf 1080987066475216926) (lf 12953460897) (lf 12953460897)) (node (lf 139104396091627) (lf 120954265763920) (lf 139104396091627) (lf 139104396091627)) (node (lf 3506485) (lf 1071938082557181972) (lf 3506485) (lf 3506485)))))) (node (node (node (node (node (lf 155653) (lf 3473719) (lf 1071938082557263892) (lf 155653)) (node (lf 88521357631641) (lf 1008913531800387648) (lf 88521357631641) (lf 88521357631641)) (node (lf 141300197630113) (lf 1080990365010149406) (lf 141300197630113) (lf 141300197630113)) (node (lf 139104396091565) (lf 129754385449040) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 122891) (lf 3244397) (lf 999887084515360800) (lf 122891)) (node (lf 1450157) (lf 136355549569144) (lf 1450157) (lf 1450157)) (node (lf 8043744303020015894674) (lf 1080989269122383956) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389566517) (lf 9127460872) (lf 8389566517) (lf 8389566517))) (node (node (lf 10268893319) (lf 16644137080) (lf 1153043558988234822) (lf 10268893319)) (node (lf 12416622741) (lf 105564793733166) (lf 12416622741) (lf 12416622741)) (node (lf 1810525) (lf 1062947927746248716) (lf 1810525) (lf 1810525)) (node (lf 139104664527069) (lf 96766418878476) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 10537361549) (lf 1144021518340046878) (lf 10537361549) (lf 10537361549)) (node (lf 12953542813) (lf 17047617662) (lf 12953542813) (lf 12953542813)) (node (lf 141302345490593) (lf 792721498770374688) (lf 141302345490593) (lf 141302345490593)) (node (lf 3326211) (lf 792711604440793102) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1335443) (lf 3195205) (lf 120956614574106) (lf 1335443)) (node (lf 12148088995) (lf 125357748478052) (lf 12148088995) (lf 12148088995)) (node (lf 647179) (lf 1080990365681238056) (lf 647179) (lf 647179)) (node (lf 13503516619794991923246) (lf 1153057309192093790) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1171471) (lf 3424633) (lf 129754184122416) (lf 1171471)) (node (lf 97318524477583) (lf 92369446043676) (lf 97318524477583) (lf 97318524477583)) (node (lf 52232641372183) (lf 1117024664285020260) (lf 52232641372183) (lf 52232641372183)) (node (lf 1040503) (lf 8191345235418162102280) (lf 1040503) (lf 1040503))) (node (node (lf 10330428900450345582600) (lf 1008913529116033048) (lf 9445732885811436437596) (lf 10330428900450345582600)) (node (lf 1515699) (lf 126456320278586) (lf 1515699) (lf 1515699)) (node (lf 9298167940976811344076) (lf 990890333842407438) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 140203773386943) (lf 1071933684510670860) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 18144022454287) (lf 1134999474403246120) (lf 18144022454287) (lf 18144022454287)) (node (lf 16979959965) (lf 7895918118056491204636) (lf 16979959965) (lf 16979959965)) (node (lf 15906676963) (lf 16577331248) (lf 15906676963) (lf 15906676963)) (node (lf 3293453) (lf 9445723835731228196878) (lf 3293453) (lf 3293453)))) (node (node (node (lf 1220741) (lf 3211601) (lf 999883785980477466) (lf 1220741)) (node (lf 1368103) (lf 1035944471856726100) (lf 1368103) (lf 1368103)) (node (lf 1925259) (lf 1080987067548958766) (lf 1925259) (lf 1925259)) (node (lf 132507192107185) (lf 5682236760618164142088) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 14161191059) (lf 3309953) (lf 130856648556636) (lf 14161191059)) (node (lf 35737416605737) (lf 98966650126366) (lf 35737416605737) (lf 35737416605737)) (node (lf 16711868569) (lf 16577003528) (lf 16711868569) (lf 16711868569)) (node (lf 8389615707) (lf 8707502790911056789516) (lf 8389615707) (lf 8389615707))) (node (node (lf 1269787) (lf 878304192388087836) (lf 1269787) (lf 1269787)) (node (lf 4362543157) (lf 1966280) (lf 4362543157) (lf 4362543157)) (node (lf 105785658228184424664121374) (lf 135799618797588) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926620958785) (lf 9445804899425009385484) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 88521357582479) (lf 109963243511860) (lf 88521357582479) (lf 88521357582479)) (node (lf 8523341855) (lf 954873082634993692) (lf 8523341855) (lf 8523341855)) (node (lf 8121016361) (lf 15972810803) (lf 8121016361) (lf 8121016361)) (node (lf 3522841) (lf 87970862596116) (lf 3522841) (lf 3522841)))) (node (node (node (lf 1188972292462395396) (lf 3277149) (lf 122056528871456) (lf 1188972292462395396)) (node (lf 3825606697) (lf 1026943873429831776) (lf 3825606697) (lf 3825606697)) (node (lf 7449731087) (lf 131955624050772) (lf 7449731087) (lf 7449731087)) (node (lf 2056439) (lf 6493947543058389352456) (lf 2056439) (lf 2056439))) (node (node (lf 99516339658901) (lf 13087752250) (lf 8707854091473201627184) (lf 99516339658901)) (node (lf 1466419) (lf 117659019165736) (lf 1466419) (lf 1466419)) (node (lf 1117015867118911640) (lf 806229005090111500) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 68727329366109) (lf 6493947545257412608012) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 18143888236557) (lf 1144021518205829148) (lf 18143888236557) (lf 18143888236557)) (node (lf 12953526425) (lf 139652339056726) (lf 12953526425) (lf 12953526425)) (node (lf 53332690051105) (lf 16577151002) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224686305) (lf 8707556835206096961550) (lf 141304224686305) (lf 141304224686305))) (node (node (lf 8191210140077751713934) (lf 1144021519816441908) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 11806208975238511067168) (lf 1080989265364287516) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 16846282987) (lf 135804450734150) (lf 16846282987) (lf 16846282987)) (node (lf 3375405) (lf 140747421515796) (lf 3375405) (lf 3375405))))) (node (node (node (node (lf 1106053) (lf 3359035) (lf 8781641052375011262484) (lf 1106053)) (node (lf 123708011454621) (lf 1116998270033264704) (lf 123708011454621) (lf 123708011454621)) (node (lf 21744091220) (lf 8264916056523206393896) (lf 21744091220) (lf 21744091220)) (node (lf 130307497500845) (lf 140746078945331) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1269899) (lf 3285391) (lf 8707854082677108604960) (lf 1269899)) (node (lf 15906250925) (lf 139654084452478) (lf 15906250925) (lf 15906250925)) (node (lf 6241820693) (lf 1080987070233313366) (lf 6241820693) (lf 6241820693)) (node (lf 16980582645) (lf 130851011411976) (lf 16980582645) (lf 16980582645))) (node (node (lf 14429708439) (lf 17046790270) (lf 999920069864292432) (lf 14429708439)) (node (lf 16443154581) (lf 136351119769646) (lf 16443154581) (lf 16443154581)) (node (lf 68725987057749) (lf 1153019920293822476) (lf 68725987057749) (lf 68725987057749)) (node (lf 9445872513900345131228) (lf 122055186694156) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 10805813397) (lf 878300894658461736) (lf 10805813397) (lf 10805813397)) (node (lf 12550774941) (lf 7084252369413516525592) (lf 12550774941) (lf 12550774941)) (node (lf 17248821409) (lf 98417028759584) (lf 17248821409) (lf 17248821409)) (node (lf 3547567) (lf 990869989521670158) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1089541) (lf 3342661) (lf 140747824168986) (lf 1089541)) (node (lf 11611218053) (lf 16107765899) (lf 11611218053) (lf 11611218053)) (node (lf 1679555) (lf 9371783753541599313964) (lf 1679555) (lf 1679555)) (node (lf 140203907735783) (lf 1153052355081461870) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 9961593105864873598986) (lf 3187075) (lf 14764703814) (lf 9961593105864873598986)) (node (lf 131403519221903) (lf 105563585773596) (lf 131403519221903) (lf 131403519221903)) (node (lf 14967038103) (lf 1135043461646352504) (lf 14967038103) (lf 14967038103)) (node (lf 2089207) (lf 8707863076682223829000) (lf 2089207) (lf 2089207))) (node (node (lf 10805780631) (lf 1134990678310223896) (lf 9445804944504986124382) (lf 10805780631)) (node (lf 2023609) (lf 13423345728) (lf 2023609) (lf 2023609)) (node (lf 9298154428528259072156) (lf 1112473780288176148) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 9445881518900173848766) (lf 1062926485121794060) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 52228882915351) (lf 1035922481624170540) (lf 52228882915351) (lf 52228882915351)) (node (lf 1135012671697289372) (lf 9371657643955939688476) (lf 1135012671697289372) (lf 1135012671697289372)) (node (lf 6913024071) (lf 655411) (lf 6913024071) (lf 6913024071)) (node (lf 3244303) (lf 9445795893325266255886) (lf 3244303) (lf 3244303)))) (node (node (node (lf 4764803079) (lf 3342673) (lf 8191345245313766752282) (lf 4764803079)) (node (lf 6912598055) (lf 1135023667417153620) (lf 6912598055) (lf 6912598055)) (node (lf 15906480269) (lf 1080987068354265146) (lf 15906480269) (lf 15906480269)) (node (lf 132507124990128) (lf 639585919246123016) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 7748434236364146507923) (lf 13087506460) (lf 130857722298476) (lf 7748434236364146507923)) (node (lf 1369129474381414440) (lf 123155906297886) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711852233) (lf 990890333439754248) (lf 16711852233) (lf 16711852233)) (node (lf 16980599019) (lf 5903624713299868942348) (lf 16980599019) (lf 16980599019))) (node (node (lf 85232590957989897477251082) (lf 954848892238331932) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4362543145) (lf 123159530176596) (lf 4362543145) (lf 4362543145)) (node (lf 140202833862815) (lf 999897533499818004) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680481138641207360) (lf 6493920524759159963662) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 122608365609119) (lf 963869285632622644) (lf 122608365609119) (lf 122608365609119)) (node (lf 17114341567) (lf 1117002669220626460) (lf 17114341567) (lf 17114341567)) (node (lf 197920146898984) (lf 17181892736) (lf 197920146898984) (lf 197920146898984)) (node (lf 3326235) (lf 8117288049742616723476) (lf 3326235) (lf 3326235)))) (node (node (node (lf 110511187370119) (lf 3277151) (lf 792721500045443104) (lf 110511187370119)) (node (lf 11879653543) (lf 131956429316192) (lf 11879653543) (lf 11879653543)) (node (lf 130856783569038) (lf 131956697792612) (lf 130856783569038) (lf 130856783569038)) (node (lf 2056419) (lf 8707556831907562078216) (lf 2056419) (lf 2056419))) (node (node (lf 6641530511650192507012) (lf 1638595) (lf 8781713125362212110384) (lf 6641530511650192507012)) (node (lf 417811) (lf 138549740404776) (lf 417811) (lf 417811)) (node (lf 8255168603) (lf 9395658764) (lf 8255168603) (lf 8255168603)) (node (lf 14020088513050675347548) (lf 8191048000041778364428) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 51129237069837) (lf 837756401438113822) (lf 51129237069837) (lf 51129237069837)) (node (lf 16711622809) (lf 136354475212896) (lf 16711622809) (lf 16711622809)) (node (lf 70925010313297) (lf 135800021368858) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303956250817) (lf 8117288046444081840142) (lf 141303956250817) (lf 141303956250817))) (node (node (lf 53328528793629) (lf 954865384912748602) (lf 53328528793629) (lf 53328528793629)) (node (lf 12953575585) (lf 9150620974244193681436) (lf 12953575585) (lf 12953575585)) (node (lf 68726792478765) (lf 129754385449030) (lf 68726792478765) (lf 68726792478765)) (node (lf 3408175) (lf 8191147083631627206676) (lf 3408175) (lf 3408175))))) (node (node (node (node (lf 1597573) (lf 3506491) (lf 8781713109969049321492) (lf 1597573)) (node (lf 8265006124671624773784) (lf 1144019867797536832) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 1468229559387799623) (lf 1035937876733116456) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 9298240007368015970476) (lf 1112511168515915868) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 1206988890263601156) (lf 3391859) (lf 8781650066171335786528) (lf 1206988890263601156)) (node (lf 15906218125) (lf 1144050657881211000) (lf 15906218125) (lf 15906218125)) (node (lf 121510330785941) (lf 9298194964217533874272) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980549861) (lf 74772159971336) (lf 16980549861) (lf 16980549861))) (node (node (lf 13745439023113) (lf 774702708119928856) (lf 1062971565098647632) (lf 13745439023113)) (node (lf 466967) (lf 123157382692916) (lf 466967) (lf 466967)) (node (lf 12839492374438441861204) (lf 666610818162524174) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634747966) (lf 792710504929165324) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 14832378013) (lf 109964250382376) (lf 14832378013) (lf 14832378013)) (node (lf 12953493661) (lf 1080958478769815576) (lf 12953493661) (lf 12953493661)) (node (lf 6913024035) (lf 1112511164489383968) (lf 6913024035) (lf 6913024035)) (node (lf 3178761) (lf 1152999578522927118) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1409392645) (lf 3260743) (lf 8191147086930162090010) (lf 1409392645)) (node (lf 15369314437) (lf 138551888470140) (lf 15369314437) (lf 15369314437)) (node (lf 1695939) (lf 8265096202707324796972) (lf 1695939) (lf 1695939)) (node (lf 140203907735727) (lf 76974940848136) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 927837190347636870) (lf 3416479) (lf 17180917830) (lf 927837190347636870)) (node (lf 1071961176731410598) (lf 125354795368476) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14430150857) (lf 806221308240166920) (lf 14430150857) (lf 14430150857)) (node (lf 8658034745) (lf 5460875833932270125068) (lf 8658034745) (lf 8658034745))) (node (node (lf 101715094446217) (lf 711654512359882780) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564839) (lf 16107700288) (lf 1564839) (lf 1564839)) (node (lf 53332690034719) (lf 12013699092) (lf 53332690034719) (lf 53332690034719)) (node (lf 70927023841377) (lf 8707854071681992327180) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 52231030431759) (lf 954858787842981934) (lf 52231030431759) (lf 52231030431759)) (node (lf 4362592303) (lf 8486258964412544385052) (lf 4362592303) (lf 4362592303)) (node (lf 131407143526567) (lf 14764703795) (lf 131407143526567) (lf 131407143526567)) (node (lf 3195157) (lf 6493947549655459119124) (lf 3195157) (lf 3195157)))) (node (node (node (lf 79187223900077411688054791) (lf 3490133) (lf 8781650062872800903194) (lf 79187223900077411688054791)) (node (lf 15503532199) (lf 1008923977362178134) (lf 15503532199) (lf 15503532199)) (node (lf 6376005711) (lf 1026930679088971840) (lf 6376005711) (lf 6376005711)) (node (lf 1007733) (lf 81372987424776) (lf 1007733) (lf 1007733))) (node (node (lf 46731190542357) (lf 13087604776) (lf 999895880608301104) (lf 46731190542357)) (node (lf 132504104607917) (lf 136350046027806) (lf 132504104607917) (lf 132504104607917)) (node (lf 15101141145) (lf 1112518859460280328) (lf 15101141145) (lf 15101141145)) (node (lf 17114816731) (lf 666609716033650700) (lf 17114816731) (lf 17114816731))) (node (node (lf 120407194820755) (lf 1008913529384468508) (lf 120407194820755) (lf 120407194820755)) (node (lf 8120639529) (lf 138552693194836) (lf 8120639529) (lf 8120639529)) (node (lf 8265145767599913156766) (lf 1112518860265586708) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304359002305) (lf 8191020979543525720078) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 122606218076303) (lf 1026919680415924276) (lf 122606218076303) (lf 122606218076303)) (node (lf 12819226783) (lf 8265105201110486532124) (lf 12819226783) (lf 12819226783)) (node (lf 7315742819) (lf 990890336124108848) (lf 7315742819) (lf 7315742819)) (node (lf 3178785) (lf 9445453623052120358932) (lf 3178785) (lf 3178785)))) (node (node (node (lf 110512261243017) (lf 3514795) (lf 8707655924293503942688) (lf 110512261243017)) (node (lf 11879653513) (lf 1144037459983581280) (lf 11879653513) (lf 11879653513)) (node (lf 184724396580942) (lf 131956832010342) (lf 184724396580942) (lf 184724396580942)) (node (lf 1859763) (lf 720650712538939400) (lf 1859763) (lf 1859763))) (node (node (lf 7822230220957683957892) (lf 14362894422) (lf 130849266335814) (lf 7822230220957683957892)) (node (lf 1466515) (lf 13423181868) (lf 1466515) (lf 1466515)) (node (lf 16846135515) (lf 98415686500364) (lf 16846135515) (lf 16846135515)) (node (lf 139105067180253) (lf 87970325725196) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 51129237020685) (lf 954870333990141982) (lf 51129237020685) (lf 51129237020685)) (node (lf 1414197357364863026) (lf 136354743648356) (lf 1414197357364863026) (lf 1414197357364863026)) (node (lf 12987084341976450695200) (lf 990890334647713818) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482770506746634698944) (lf 96766553096206) (lf 9482770506746634698944) (lf 9482770506746634698944))) (node (node (lf 35736342732825) (lf 1008913531397734458) (lf 35736342732825) (lf 35736342732825)) (node (lf 12953526449) (lf 9298275991627431346204) (lf 12953526449) (lf 12953526449)) (node (lf 1639378441399517228) (lf 140749501890630) (lf 1639378441399517228) (lf 1639378441399517228)) (node (lf 3375413) (lf 990873288056553492) (lf 3375413) (lf 3375413))))) (node (node (node (node (lf 1597575) (lf 3440961) (lf 8707583863400931000346) (lf 1597575)) (node (lf 1306097771362959395) (lf 117661167083606) (lf 1306097771362959395) (lf 1306097771362959395)) (node (lf 12027736550504854511622) (lf 1144024267790204968) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 61030076833839) (lf 1112519964609069148) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 918820095354028164) (lf 3539315) (lf 11811733552) (lf 918820095354028164)) (node (lf 34637904994319) (lf 123155503644696) (lf 34637904994319) (lf 34637904994319)) (node (lf 134705007206549) (lf 9298276029010826690656) (lf 134705007206549) (lf 134705007206549)) (node (lf 16443547829) (lf 990866690986868744) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330320810210796666888) (lf 109964250251288) (lf 1153051255569743952) (lf 10330320810210796666888)) (node (lf 417815) (lf 13423296570) (lf 417815) (lf 417815)) (node (lf 12839492374438441811996) (lf 806241099852414990) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 141304358887647) (lf 76971183226892) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 14832345229) (lf 1026913083346157608) (lf 14832345229) (lf 14832345229)) (node (lf 16980123805) (lf 8486511163792654336024) (lf 16980123805) (lf 16980123805)) (node (lf 1876069) (lf 1112519960582537248) (lf 1876069) (lf 1876069)) (node (lf 3178765) (lf 1071934784022380558) (lf 3178765) (lf 3178765)))) (node (node (node (lf 10000343173) (lf 3244363) (lf 999883785980395546) (lf 10000343173)) (node (lf 1026915284316078212) (lf 963886881576763476) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 1794243) (lf 1144046258291195948) (lf 1794243) (lf 1794243)) (node (lf 9372026984762365821102) (lf 8707493781512778776584) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 1812111379) (lf 3383707) (lf 15972810832) (lf 1812111379)) (node (lf 1450033) (lf 138548935098396) (lf 1450033) (lf 1450033)) (node (lf 16711950551) (lf 693629112828510216) (lf 16711950551) (lf 16711950551)) (node (lf 1153058410315284664) (lf 639588117598289932) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 10805780617) (lf 774704907143184412) (lf 10805780617) (lf 10805780617)) (node (lf 2023591) (lf 14362935382) (lf 2023591) (lf 2023591)) (node (lf 69825364451415) (lf 98416223371284) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023611969) (lf 8781650055176219508748) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 88521357615255) (lf 1035923581135798318) (lf 88521357615255) (lf 88521357615255)) (node (lf 4228341791) (lf 1080959578549895196) (lf 4228341791) (lf 4228341791)) (node (lf 135255904018598) (lf 14899634270) (lf 135255904018598) (lf 135255904018598)) (node (lf 3375385) (lf 8191048004439824875540) (lf 3375385) (lf 3375385)))) (node (node (node (lf 10134610055) (lf 3490135) (lf 96767761055776) (lf 10134610055)) (node (lf 15503515783) (lf 1135024763170685014) (lf 15503515783) (lf 15503515783)) (node (lf 7449731143) (lf 9371954901322555981888) (lf 7449731143) (lf 7449731143)) (node (lf 2056437) (lf 8191020976244990836744) (lf 2056437) (lf 2056437))) (node (node (lf 83418980732527781374738436) (lf 13087653934) (lf 999895880608383024) (lf 83418980732527781374738436)) (node (lf 1080961229026328744) (lf 102265856147496) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 1008923978503880856) (lf 1112467182681440268) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 2072701) (lf 8781316788803793485836) (lf 2072701) (lf 2072701))) (node (node (lf 8043618171440365453450) (lf 1116999920441557020) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12416622761) (lf 126458199326806) (lf 12416622761) (lf 12416622761)) (node (lf 9371950412022486253726) (lf 720660606197432346) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304358772929) (lf 84671925010446) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 8191075032088930599054) (lf 1116999922052169780) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 35738356162593) (lf 1080987066340999196) (lf 35738356162593) (lf 35738356162593)) (node (lf 16040960235) (lf 5369282611) (lf 16040960235) (lf 16040960235)) (node (lf 3359011) (lf 120956211920916) (lf 3359011) (lf 3359011)))) (node (node (node (lf 7379454317793297612932) (lf 3211625) (lf 1062937480237989920) (lf 7379454317793297612932)) (node (lf 1417261) (lf 1135032459752079460) (lf 1417261) (lf 1417261)) (node (lf 14295916691) (lf 139654084493438) (lf 14295916691) (lf 14295916691)) (node (lf 8121131093) (lf 8781370829800298774536) (lf 8121131093) (lf 8121131093))) (node (node (lf 5838675991) (lf 15302418532) (lf 1071977664975962182) (lf 5838675991)) (node (lf 11363716797751741530132) (lf 136350985551916) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14967070875) (lf 990890333708189708) (lf 14967070875) (lf 14967070875)) (node (lf 17249050869) (lf 8191075021639542636556) (lf 17249050869) (lf 17249050869))) (node (node (lf 121506840682651) (lf 1035914785042776094) (lf 121506840682651) (lf 121506840682651)) (node (lf 16845856923) (lf 138553901154406) (lf 16845856923) (lf 16845856923)) (node (lf 141302345490653) (lf 10737836064) (lf 141302345490653) (lf 141302345490653)) (node (lf 3195139) (lf 122055320911886) (lf 3195139) (lf 3195139))) (node (node (lf 10625612834976808796184) (lf 109964048818240) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17248559281) (lf 1080989265498505246) (lf 17248559281) (lf 17248559281)) (node (lf 139104396091621) (lf 135804450734160) (lf 139104396091621) (lf 139104396091621)) (node (lf 3522869) (lf 1153002877057810452) (lf 3522869) (lf 3522869)))))) (node (node (node (node (node (lf 90119) (lf 3506487) (lf 1153002877057892372) (lf 90119)) (node (lf 106113677910169) (lf 1026926277485690944) (lf 106113677910169) (lf 106113677910169)) (node (lf 9445602264933327044768) (lf 1117024659587399710) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 132507057627309) (lf 135805524607056) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 221195) (lf 3309933) (lf 1062937480238071840) (lf 221195)) (node (lf 11879686285) (lf 138554572365948) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 1080990368634028116) (lf 1744981) (lf 1744981)) (node (lf 7852564565) (lf 120955406614536) (lf 7852564565) (lf 7852564565))) (node (node (lf 10671546515) (lf 16644595832) (lf 1071986461069115462) (lf 10671546515)) (node (lf 12416622741) (lf 13423198254) (lf 12416622741) (lf 12416622741)) (node (lf 68725987057755) (lf 1112518859728715788) (lf 68725987057755) (lf 68725987057755)) (node (lf 16980549869) (lf 9395814412) (lf 16980549869) (lf 16980549869))) (node (node (lf 121506572230797) (lf 774711504212951080) (lf 121506572230797) (lf 121506572230797)) (node (lf 16980123835) (lf 138555109113976) (lf 16980123835) (lf 16980123835)) (node (lf 17248821469) (lf 87965628260384) (lf 17248821469) (lf 17248821469)) (node (lf 3416479) (lf 792711605111881742) (lf 3416479) (lf 3416479)))) (node (node (node (lf 1597587) (lf 3227973) (lf 122056126218266) (lf 1597587)) (node (lf 15369314467) (lf 125357748936804) (lf 15369314467) (lf 15369314467)) (node (lf 876635) (lf 1117024660258488360) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 1071986465699643500) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 9961448981879698046982) (lf 3449251) (lf 130853695766576) (lf 9961448981879698046982)) (node (lf 131403519221927) (lf 94568469331996) (lf 131403519221927) (lf 131403519221927)) (node (lf 12618104422856248672278) (lf 1117024664419237990) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 974951) (lf 8707854069482969071624) (lf 974951) (lf 974951))) (node (node (lf 84122774184073) (lf 1035911486507892760) (lf 8781713149551467921500) (lf 84122774184073)) (node (lf 1564857) (lf 16107651130) (lf 1564857) (lf 1564857)) (node (lf 8265136760400524181660) (lf 999897533097164814) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 9445881521099734106334) (lf 1152998479011299340) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 52229017165851) (lf 810742500255236140) (lf 52229017165851) (lf 52229017165851)) (node (lf 864793395117523100) (lf 8264852999531353325596) (lf 864793395117523100) (lf 864793395117523100)) (node (lf 16443613413) (lf 573491) (lf 16443613413) (lf 16443613413)) (node (lf 3326221) (lf 8781650056275731136526) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1105927) (lf 3244369) (lf 1062934181703188506) (lf 1105927)) (node (lf 3154452519) (lf 131955623551060) (lf 3154452519) (lf 3154452519)) (node (lf 8634058124478226382986) (lf 1135039059573309492) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 141303419363505) (lf 5903597689503081414664) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 10403111059) (lf 10201686040) (lf 140752253354076) (lf 10403111059)) (node (lf 1369121227842879528) (lf 13423067166) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15101239497) (lf 98415418064904) (lf 15101239497) (lf 15101239497)) (node (lf 8389615675) (lf 8781289767206029213708) (lf 8389615675) (lf 8389615675))) (node (node (lf 32437673631771) (lf 864776899690758172) (lf 32437673631771) (lf 32437673631771)) (node (lf 3825639465) (lf 16644636792) (lf 3825639465) (lf 3825639465)) (node (lf 140202833862875) (lf 990873288056397844) (lf 140202833862875) (lf 140202833862875)) (node (lf 14167680482238421467232) (lf 5682263785514463297550) (lf 14167680482238421467232) (lf 14167680482238421467232))) (node (node (lf 122606352326807) (lf 109964250480692) (lf 122606352326807) (lf 122606352326807)) (node (lf 12953575611) (lf 1026930676673052700) (lf 12953575611) (lf 12953575611)) (node (lf 8120999977) (lf 15973376110) (lf 8120999977) (lf 8120999977)) (node (lf 3162395) (lf 6493974571253223391252) (lf 3162395) (lf 3162395)))) (node (node (node (lf 1188972293469052934) (lf 3342685) (lf 129753110380576) (lf 1188972293469052934)) (node (lf 3288670217) (lf 1035951068926492768) (lf 3288670217) (lf 3288670217)) (node (lf 16040845519) (lf 1135023667752697940) (lf 16040845519) (lf 16040845519)) (node (lf 2023651) (lf 693629114774667272) (lf 2023651) (lf 2023651))) (node (node (lf 117108525703317) (lf 12886040640) (lf 8781641067768174051376) (lf 117108525703317)) (node (lf 434227) (lf 123156577386536) (lf 434227) (lf 434227)) (node (lf 1794139) (lf 1112473779751305228) (lf 1794139) (lf 1794139)) (node (lf 14020102025499227619436) (lf 693631313126834188) (lf 14020102025499227619436) (lf 14020102025499227619436))) (node (node (lf 51129505521691) (lf 756691608145297438) (lf 51129505521691) (lf 51129505521691)) (node (lf 16711688377) (lf 125359358771296) (lf 16711688377) (lf 16711688377)) (node (lf 70925010329681) (lf 806241100657721370) (lf 70925010329681) (lf 70925010329681)) (node (lf 141304224686273) (lf 8781343811501069385742) (lf 141304224686273) (lf 141304224686273))) (node (node (lf 1318945) (lf 864793392365174842) (lf 1318945) (lf 1318945)) (node (lf 11806492703664705568816) (lf 9150611967044938924060) (lf 11806492703664705568816) (lf 11806492703664705568816)) (node (lf 1941613) (lf 122052099489843) (lf 1941613) (lf 1941613)) (node (lf 3440941) (lf 792714902975676436) (lf 3440941) (lf 3440941))))) (node (node (node (node (lf 1138821) (lf 3391803) (lf 9445723839029763080212) (lf 1138821)) (node (lf 123708011454617) (lf 1116999922857476160) (lf 123708011454617) (lf 123708011454617)) (node (lf 21743960068) (lf 8264925063722461151272) (lf 21743960068) (lf 21743960068)) (node (lf 9298240007368016167116) (lf 140749501890640) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 1155085) (lf 3309935) (lf 8781641058972081029152) (lf 1155085)) (node (lf 130304007577741) (lf 1135043454868357240) (lf 130304007577741) (lf 130304007577741)) (node (lf 12544308438262509879316) (lf 1080990368768245846) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 16712114405) (lf 140746616209416) (lf 16712114405) (lf 16712114405))) (node (node (lf 14429642887) (lf 17047249022) (lf 1062970465587003472) (lf 14429642887)) (node (lf 16443154581) (lf 138550143057966) (lf 16443154581) (lf 16443154581)) (node (lf 53332555767837) (lf 1153057303689166860) (lf 53332555767837) (lf 53332555767837)) (node (lf 2089087) (lf 129751768203276) (lf 2089087) (lf 2089087))) (node (node (lf 121506840682645) (lf 837761898996252712) (lf 121506840682645) (lf 121506840682645)) (node (lf 16980074669) (lf 8264843990133075312664) (lf 16980074669) (lf 16980074669)) (node (lf 1153045214564941984) (lf 135800424103968) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3358983) (lf 999877188910628878) (lf 3358983) (lf 3358983)))) (node (node (node (lf 872488965) (lf 3162439) (lf 792718201510559770) (lf 872488965)) (node (lf 15369347241) (lf 16107765955) (lf 15369347241) (lf 15369347241)) (node (lf 1794253) (lf 1026930677746794540) (lf 1794253) (lf 1794253)) (node (lf 132507192058063) (lf 5239505895649074839560) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113811198828687) (lf 3219847) (lf 14898937926) (lf 113811198828687)) (node (lf 131403384938639) (lf 13423050780) (lf 131403384938639) (lf 131403384938639)) (node (lf 122609976631447) (lf 1144050660901109880) (lf 122609976631447) (lf 122609976631447)) (node (lf 2023655) (lf 9445732839631948070920) (lf 2023655) (lf 2023655))) (node (node (lf 10268893321) (lf 1135014318682636312) (lf 10268893321) (lf 10268893321)) (node (lf 1564851) (lf 123158187999296) (lf 1564851) (lf 1564851)) (node (lf 9298167940976408625308) (lf 720657307662549012) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 9408965512754617893054) (lf 1071933684510752780) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 34636696870927) (lf 131952939196460) (lf 34636696870927) (lf 34636696870927)) (node (lf 1135009372759752860) (lf 900812294920142876) (lf 1135009372759752860) (lf 1135009372759752860)) (node (lf 7449927751) (lf 1466448) (lf 7449927751) (lf 7449927751)) (node (lf 3260687) (lf 9445804900524521013262) (lf 3260687) (lf 3260687)))) (node (node (node (lf 4764852231) (lf 3375445) (lf 8707854079378573721626) (lf 4764852231)) (node (lf 11342766243) (lf 1144030862913814612) (lf 11342766243) (lf 11342766243)) (node (lf 129757137707148) (lf 1080990366889197626) (lf 129757137707148) (lf 129757137707148)) (node (lf 1153054011731837104) (lf 8707502788712033533960) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 1220629) (lf 10604339230) (lf 140753327095916) (lf 1220629)) (node (lf 106114751783081) (lf 125354929586206) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295834777) (lf 999873890375589896) (lf 14295834777) (lf 14295834777)) (node (lf 16980599003) (lf 81373255860236) (lf 16980599003) (lf 16980599003))) (node (node (lf 85232590957988797898440714) (lf 954870333855924252) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 4362543129) (lf 125358553464916) (lf 4362543129) (lf 4362543129)) (node (lf 140202699612375) (lf 1062930883168067604) (lf 140202699612375) (lf 140202699612375)) (node (lf 141304359002361) (lf 666610814874189838) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 87421577519247) (lf 963877534721294388) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 1144024266984898588) (lf 12819325103) (lf 12819325103)) (node (lf 197920146882600) (lf 98418102419504) (lf 197920146882600) (lf 197920146882600)) (node (lf 3408159) (lf 8191075026037589147668) (lf 3408159) (lf 3408159)))) (node (node (node (lf 110512261111943) (lf 3318163) (lf 792721500716531744) (lf 110512261111943)) (node (lf 11342766217) (lf 1117015865977405536) (lf 11342766217) (lf 11342766217)) (node (lf 184724396580942) (lf 1117018065336205412) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056403) (lf 87970057289736) (lf 2056403) (lf 2056403))) (node (node (lf 7822122132367603810436) (lf 14228217940) (lf 120952453726278) (lf 7822122132367603810436)) (node (lf 1482931) (lf 139649252048936) (lf 1482931) (lf 1482931)) (node (lf 6376087579) (lf 12013633548) (lf 6376087579) (lf 6376087579)) (node (lf 14020102025498824900700) (lf 8707556834106585333772) (lf 14020102025498824900700) (lf 14020102025498824900700))) (node (node (lf 18143888187405) (lf 864777999202385950) (lf 18143888187405) (lf 18143888187405)) (node (lf 9150449853405299277976) (lf 138553498501216) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 53332555735073) (lf 84667764465690) (lf 53332555735073) (lf 53332555735073)) (node (lf 141303419248833) (lf 8707583856803861233678) (lf 141303419248833) (lf 141303419248833))) (node (node (lf 35736342749209) (lf 963872584167505978) (lf 35736342749209) (lf 35736342749209)) (node (lf 17248559295) (lf 1117024659453181980) (lf 17248559295) (lf 17248559295)) (node (lf 68726792429613) (lf 130853897093190) (lf 68726792429613) (lf 68726792429613)) (node (lf 3178801) (lf 8707655917696434176020) (lf 3178801) (lf 3178801))))) (node (node (node (node (lf 1138823) (lf 3522875) (lf 9445795896623801139220) (lf 1138823)) (node (lf 1008911880453079196) (lf 1144021520621748288) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 1468220762757849094) (lf 131954818482216) (lf 1468220762757849094) (lf 1468220762757849094)) (node (lf 9298226494919463764140) (lf 1062970470351863900) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1206988891270258698) (lf 3424627) (lf 9445732852826087604256) (lf 1206988891270258698)) (node (lf 15906218125) (lf 1144052853146370172) (lf 15906218125) (lf 15906218125)) (node (lf 16443482325) (lf 1117024664016584800) (lf 16443482325) (lf 16443482325)) (node (lf 16980549845) (lf 1062924286098456584) (lf 16980549845) (lf 16980549845))) (node (node (lf 18143619768329) (lf 878300893584719896) (lf 1071978764487606352) (lf 18143619768329)) (node (lf 974905) (lf 125356405981236) (lf 974905) (lf 974905)) (node (lf 12839366271999406669852) (lf 806229005224329230) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 115457138711704186634616894) (lf 792710505600253964) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 10537312397) (lf 954855489308098600) (lf 10537312397) (lf 10537312397)) (node (lf 16980123829) (lf 1080959578281459736) (lf 16980123829) (lf 16980123829)) (node (lf 15504023779) (lf 1062947929088426016) (lf 15504023779) (lf 15504023779)) (node (lf 3211529) (lf 990869989521752078) (lf 3211529) (lf 3211529)))) (node (node (node (lf 106501) (lf 3293511) (lf 8707655920994969059354) (lf 106501)) (node (lf 15369412741) (lf 139651399639166) (lf 15369412741) (lf 15369412741)) (node (lf 1794255) (lf 1080980470344876076) (lf 1794255) (lf 1794255)) (node (lf 9372026984762366017742) (lf 630578719991365640) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 927837191354310794) (lf 3441021) (lf 14764703824) (lf 927837191354310794)) (node (lf 1071953480082833550) (lf 126454307012636) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 16711868629) (lf 1112466082901360648) (lf 16711868629) (lf 16711868629)) (node (lf 13872528070710259515448) (lf 5682236762817187397644) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 10268876937) (lf 878288799225069596) (lf 10268876937) (lf 10268876937)) (node (lf 1564823) (lf 136352327729216) (lf 1564823) (lf 1564823)) (node (lf 69825498701911) (lf 16577101844) (lf 69825498701911) (lf 69825498701911)) (node (lf 70927023841345) (lf 8781641047976964751372) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 86440483642843358226989070) (lf 963865987097739310) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 4362592287) (lf 1080956280014962716) (lf 4362592287) (lf 4362592287)) (node (lf 135255904018658) (lf 14765416540) (lf 135255904018658) (lf 135255904018658)) (node (lf 3227925) (lf 693635711173345300) (lf 3227925) (lf 3227925)))) (node (node (node (lf 9597689991) (lf 3359063) (lf 8781713113267584204826) (lf 9597689991)) (node (lf 15503515811) (lf 1035945571368353878) (lf 15503515811) (lf 15503515811)) (node (lf 7449747535) (lf 1080987068756918336) (lf 7449747535) (lf 7449747535)) (node (lf 1007699) (lf 6493920521460625080328) (lf 1007699) (lf 1007699))) (node (node (lf 46732801155093) (lf 11543863340) (lf 1062946276331012144) (lf 46732801155093)) (node (lf 132504104607913) (lf 138549069316126) (lf 132504104607913) (lf 132504104607913)) (node (lf 16711950489) (lf 1153019920025387016) (lf 16711950489) (lf 16711950489)) (node (lf 17114816699) (lf 8117234002149041668108) (lf 17114816699) (lf 17114816699))) (node (node (lf 6862900449933387776138) (lf 1035913685531148316) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 8120639513) (lf 139652204838996) (lf 8120639513) (lf 8120639513)) (node (lf 9371954918371161194654) (lf 1071938083161489428) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358969585) (lf 8707529813608332689422) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 122606218043535) (lf 1035926879670681652) (lf 122606218043535) (lf 122606218043535)) (node (lf 17114325167) (lf 1080981568782778396) (lf 17114325167) (lf 17114325167)) (node (lf 8255283307) (lf 1112510066051481648) (lf 8255283307) (lf 8255283307)) (node (lf 3211553) (lf 96766955749396) (lf 3211553) (lf 3211553)))) (node (node (node (lf 756688309476966532) (lf 3539297) (lf 8781442900588476366880) (lf 756688309476966532)) (node (lf 12416524425) (lf 1144037463741677664) (lf 12416524425) (lf 12416524425)) (node (lf 22549364817) (lf 1117019164847833190) (lf 22549364817) (lf 22549364817)) (node (lf 1728691) (lf 8117288043145546956808) (lf 1728691) (lf 1728691))) (node (node (lf 7822230220957885309060) (lf 15033524320) (lf 140746078945350) (lf 7822230220957885309060)) (node (lf 1482805) (lf 116559775957036) (lf 1482805) (lf 1482805)) (node (lf 14832853147) (lf 135799081844748) (lf 14832853147) (lf 14832853147)) (node (lf 16980599021) (lf 6493974566855176880140) (lf 16980599021) (lf 16980599021))) (node (node (lf 88521223397525) (lf 963857191004717086) (lf 88521223397525) (lf 88521223397525)) (node (lf 11585104751532957909018) (lf 138553766936676) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 12987084341976450596896) (lf 999897533902471194) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482770504547611443392) (lf 9530032142) (lf 9482770504547611443392) (lf 9482770504547611443392))) (node (node (lf 53328528777241) (lf 1035930178205564986) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953526433) (lf 900812295054360606) (lf 12953526433) (lf 12953526433)) (node (lf 13429788191944845590572) (lf 140754065293382) (lf 13429788191944845590572) (lf 13429788191944845590572)) (node (lf 3391797) (lf 999880487445512212) (lf 3391797) (lf 3391797))))) (node (node (node (node (lf 1204363) (lf 3522881) (lf 96767358402586) (lf 1204363)) (node (lf 1368227) (lf 117661167542358) (lf 1368227) (lf 1368227)) (node (lf 1646728) (lf 1080980470076440616) (lf 1646728) (lf 1646728)) (node (lf 69826438324271) (lf 1153042462899437660) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828891447050372) (lf 3252619) (lf 11811815472) (lf 918828891447050372)) (node (lf 61027123601455) (lf 126454038577176) (lf 61027123601455) (lf 61027123601455)) (node (lf 1098999269653364884) (lf 9372063005305799114848) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16443416757) (lf 1062924286098538504) (lf 16443416757) (lf 16443416757))) (node (node (lf 10330428900450345598996) (lf 954870333587488792) (lf 1153052355081388112) (lf 10330428900450345598996)) (node (lf 516119) (lf 116560715481146) (lf 516119) (lf 516119)) (node (lf 139103322218709) (lf 98415820718094) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358887615) (lf 990868890010042380) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 8117288054694580748428) (lf 1035920282600914984) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12148121757) (lf 1080987066072563736) (lf 12148121757) (lf 12148121757)) (node (lf 827491) (lf 1153057305031344160) (lf 827491) (lf 827491)) (node (lf 3195149) (lf 8191345238716696985614) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122437) (lf 3260747) (lf 1062934181703106586) (lf 1122437)) (node (lf 1026919682362589316) (lf 1008922874092453972) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 1925315) (lf 9372062976718496792620) (lf 1925315) (lf 1925315)) (node (lf 9372026984762097385646) (lf 8781280757807751200776) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 1812127763) (lf 3408255) (lf 17180917840) (lf 1812127763)) (node (lf 26941189365801) (lf 139648446742556) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101255833) (lf 806229004821676040) (lf 15101255833) (lf 15101255833)) (node (lf 2056315) (lf 639588118269378572) (lf 2056315) (lf 2056315))) (node (node (lf 12416458905) (lf 810733704162213916) (lf 12416458905) (lf 12416458905)) (node (lf 2023575) (lf 15034024032) (lf 2023575) (lf 2023575)) (node (lf 52232909938719) (lf 135799618715668) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889590881) (lf 9445732841830971326476) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 88521357615247) (lf 131953073414190) (lf 88521357615247) (lf 88521357615247)) (node (lf 8523341883) (lf 900822190524940316) (lf 8523341883) (lf 8523341883)) (node (lf 1108016365720846502) (lf 16577708126) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3408153) (lf 8707556838504631844884) (lf 3408153) (lf 3408153)))) (node (node (node (lf 11208351879) (lf 3539287) (lf 10737991712) (lf 11208351879)) (node (lf 8486285992611741450374) (lf 1135024766928781398) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 5302181903) (lf 1117024661869101120) (lf 5302181903) (lf 5302181903)) (node (lf 2007267) (lf 8707529810309797806088) (lf 2007267) (lf 2007267))) (node (node (lf 83418980840616371454885892) (lf 12080734260) (lf 1062946276331094064) (lf 83418980840616371454885892)) (node (lf 1080969475564880044) (lf 105564391079976) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 1117015867253227672) (lf 666609714087493644) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 70926889607261) (lf 9445399575458545303564) (lf 70926889607261) (lf 70926889607261))) (node (node (lf 8043618172539877081226) (lf 1134992877333479452) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 12416622745) (lf 16107880534) (lf 12416622745) (lf 12416622745)) (node (lf 1843297) (lf 1112477079225761818) (lf 1843297) (lf 1843297)) (node (lf 141304224751857) (lf 6493947546356924235790) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 8191210140627843104918) (lf 1135006071473012788) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 70922862583841) (lf 9150593952646429409308) (lf 70922862583841) (lf 70922862583841)) (node (lf 15906726115) (lf 12013142086) (lf 15906726115) (lf 15906726115)) (node (lf 3457315) (lf 122055723565076) (lf 3457315) (lf 3457315)))) (node (node (node (lf 900812294652502150) (lf 3309929) (lf 1071944679626948640) (lf 900812294652502150)) (node (lf 59926672416781) (lf 1144039662764933220) (lf 59926672416781) (lf 59926672416781)) (node (lf 14698602707) (lf 1135043458961997944) (lf 14698602707) (lf 14698602707)) (node (lf 8121131061) (lf 9445453616455050592264) (lf 8121131061) (lf 8121131061))) (node (node (lf 5838725143) (lf 15436636262) (lf 1153042459476590662) (lf 5838725143)) (node (lf 11363716797751741530132) (lf 138550008840236) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 14698569883) (lf 1112510063635562508) (lf 14698569883) (lf 14698569883)) (node (lf 141304224653533) (lf 8707583855704349605900) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 86322065875085) (lf 131954482855966) (lf 86322065875085) (lf 86322065875085)) (node (lf 1126004372998078618) (lf 139653412798566) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025212065) (lf 12013797408) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227907) (lf 129751902421006) (lf 3227907) (lf 3227907))) (node (node (lf 10625756950164884652056) (lf 954868683447631936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 17248559265) (lf 9150611968144450551838) (lf 17248559265) (lf 17248559265)) (node (lf 132507057823949) (lf 122052099571763) (lf 132507057823949) (lf 132507057823949)) (node (lf 3359031) (lf 990873288056635412) (lf 3359031) (lf 3359031)))))))
set_option maxRecDepth 524288 in
private def p34658 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x29f44f98a82943b040c50cc3d903b507861e581da83bb077419b81e093e7165c4f949d593aa05d44efc16b1dc12766046808913be2762500c6ad236927ce010800f13e51f5e3cf88af0fad27fe34a85fd0b5219b4386492187b224824f1c78d103d2766046808913b1277e8ce919e93b346747dd49d5811a022477d8fcd02d2406a4b9c44308660234044819f07461492494c5970b511f0645387c092430234045810d23290bee17d8904868f01dc20f42fb868e0d8417d84cd13890bee1b0834705f6128435588d3088610ec046808b12422744494868f0d7a0c9c19583671386468439e89d913c617f4365870d0e561f0c8d3492986c227442508023003e110c24286ab088a00844ea89290d7a0c9419383671386468439e89d913c61b2c33c87290c5a166a494c6ab0cba1a348d089df0e6a27644f183cd0e5218b42e189d692430d8426989c48d271aac34789cd06521af21b0c6ab0d260d8435e43478d56008400782f7068e286435e485793d2047a1a3c8eb10ae0d1a449c7911126196242bc061083d1f0e221843312410d1e17d84a10046007c22188eb099a1214269836d0d760d9c1958327064a234c1a386ab088a10ec219808d0116008450088570f862a4c491873d125224c436586790e56166c2aa85fd03b61c34490c1950a4d1f0e1938325068e0b9c354808d01fa1f0c51f892112e6292c39e8123149e1ef4365879106fe1ffc4f683b306451f0e07e82e70d16035c3e1812090af1aa44ff8a03123211e434580d701fa04843de87bf0f221e1c42b8851226e158c2474a0186520bdc3558021001e273411f49e9936e1efa4e6c5970b7526e640d89b7916a1fda4dac6d70e5525ce1958327011a022c0f381ef03b625ca490c249048e29144da91b9148d0bfe1a382e704c6453417f491b8f221ffc19142fb85f612f44f442fb8d56287435e82fb063e0c741b0836d06ce0d0c19388d3123613342608a3b139a28044908a530d16035c3a1873d03f6297452c8a6105fa1b2c3fb87290f0e18d440d89b692371aac50e86bd05f626e451086ab0d7a0db426e836706560c9c8dd86ab0d7a0d9c4fe86ab0d7a0c9c39e91bd06da246a8dec0fb146e1b2c395855112e146ee046808b152603ec8dd8a1113021cf40f28551152d46ee3a189fc9497292c3a189fea343277c3a189c2943b0084349800f14331a3c11f49ef8042005c394872b0c6a18b425691a093d3134c50e42fb85f613344dcc4b7143926de4f489b685f726e417d8a3b098228624f4c2c307c926e61b089cd0982271217dc3670d160bec35391bb01ae26e426088ea93730b9c1a1832b064e02340458a0105fa1fdc3c387bf023e079c0f781db12ed0bee1b38329064e234c04589e9137228044f782fb048e26dc15d863114b126e61b384c1137227f24f9c5a90c0208e24dcc8d313d20ca435589b90cda16ea4f4c9e9237926e61938325011a0dfc25e88d313d246ec06b868b06860ca404591bf13e60bec5358247137218c415d51bf85ce07ec08f87c38f860bf43c587faa3770db41b383270d5624644938921097a248c549873d125224c4365862d0e5127a612491bb05f627a44f7c327064a02344f7837f0dae1b44530873714b946f652b84c1145127a61938325011a130425e8a2113d21cf41bf86d7146d46ee1b38a01098227f217dc68b05ce0d0c1d983230ffe1e443fa82faa297047c191914b0f7946e612d86310b7946de34686bca36b0f3436591b10e5546ce0b98fb0a34723bc463801f001e232c07791a301aa160c10491ad119d46c6221843b011a022c0118021002e003c2aa916f040e076a8d7c08d0112007c007839501e6067a8d6c08d0116390c72e81b11ca146ae35683d70e561cb433882a7068146a626b8904a34f076c2aa51a582220d028d1c0d52331468612f8340a33f3ec40b98ecaa33b466c76681671dad466e0b681651f99466604680891ca2394c0b28e30a32f1e2c3e151958aa207928c9c2f10d5a1b5c33c4a93924624b43a18918951f04dc03e4a0d951e2a4c39b8a0ca3230eec8c7c6c706eb0ba41ba518d917a215a15cc6cb0e510ade15b8335057146268c480dca317087c12f518990521ee644687b8a30f13dc0ac4cad8d5e095c2cc85b898bf317c6568737195d461634d85a8a3071d741e6872aa303062c8bfc0890082027243fc82b0b961e0e3c1887ea2fb022414a844d0086027a8bdd16522d245e64428827913e209a8bbc44b0082066404e5175914e200a8b9c287013d45c612a85bca2df040c0808555088600aa4d6c08b0169264e4c985c51451261e4d685c5130d45b604a916b858e1e7c45787f0a2d316840198410a2cf02543c0c7a10f02209c20851658b4217ca8b1c7a322c32234432515f8bba111a8aec13101d9456e246851aa2b313e433c5157854202aa8aac4fd088d02560418094a2a7013403240ab810a02aa8a8c4a70cb221648a7c8b5112920be456882ea29b0c8c3fa914b917a1ffa8a4c27500f5451e02780aaa26b0f643659134a28b1e748a1c8ad0f5145060958340a27f22b43e3513d8f9222bc3d5513b910e21bc3d25139862a0c7c1f4513788f2129a89ac6ad0a9a1d4c39551338d5e09541a0437385d20dca653c46b017108d61138235005516fe12d85be984f329c2e18c26a2630d14897c2e705f508b6111822d0055) (ReplayFast.packedGroup 6 0x148e0f588e68a3f22d442842ff819e023404489d5011a022449342c385860bfc48643a1922a048217fc2fb05fe1ccc48442ff918e0e84489839d05860bec351851f072e148c10488df0cfe234c465890d119e034c1e282fe8a47244c291839707420e74046808b11961e1c2bd81dd11be034c3c488ce8f0f244c1ce88cb0a460e5c3c389210f151e1e4898523072e0e841ce84c7138a24844a4452392260e7400f800f01da0e5c489451f9226007c007839d0a3e0e5c076451f8742244c17d83570a3e1e1c1ce808d01160e5c3fb812101f203ec29181e11269148e046808b002e003c4ec91990af601f40ee84bb0a451fde1d0891305f60d5c28f8787073a023404580890fee07741e5857b03b603e409187ff124f05bc0b181711dd51ffe4bb893e8fef0d5c46580d312d203ec0f481228f0f079c1068209024a048c07d8397126a034c4b4451f85f6244c1d08017001e1efc3c387f70a3e121c3ff820d00ee468a3ffc67d06ae0e741cb8487003e003c077808d0116249c2bd81dd123224fc3ff89688f1307a43c44927890e1e2c48cc2e701ae0bf228fc9131232147c1ce801f002e003c077894d072e272406980772331147e48c891307420e742638949098e147c00f800f072e03b449089c492330e844898017001e01dc104820d0b06007c47784c7072e27144b8894901da034c8d6491385860bec47388fb8e762432479c6af1399201e00f800f01de0e8c0794791811202340cf873b1262258c0fa87908fff07a43e1c0d50f110b0e17d83a1058623ca3c8c9d513b11e2e4e489d7127d0b0e48086cb0d5a0b0c2c1872b0e4e0cbc31685890f161a543c8899f0b8226723c8c69511f51e2e2a484450886008c010801f0e1a17f42cd8679123212122a4c4c711d50b0e40389c30d961ab400f800f058615ec290851f0e561c9c07783d30c5a1524493897d0f1607bc0f489468f171e243c5894301aa27b23c5c08d148e17144ab4789811a022c7a48fcf03623ec22a4c01f001e03bc04689131322263c4b38939132e07bc0a380d51f610b0e1618789100e15223c4c7250b1d15261eb86510c96181416c42c3900e270c36586ad0d4626a4394872b0c5a18d42988549149e0d5c29187890f160b9c17487c313ce26cc4b68699058607bc38686451b091e2604680891322263c4c48967133e0ba41d981ef049a0c8c3ff88030f221e243de87d1023e06e40678147033e232a403c9c30d96234c35691830a9222a41e689a90a621ca43168a4f0a460d5c3c582e505ce26c41ad87c28f171a8c2e289bd13ee295c12383bb0646201c3c5885d226e29142638992949722f445048f391e6292a527c913124f1714493497d8b8a25f2525c2fb147f24243a088e691e7240447988a911b528262038329056523ce1d082fb11e6231a4ebc0d513b123ce1e689a906ae1a8c469890911c6091c17486c707760dd4407878710020c8c07e88eb097623ca4e1c08d011615340ee49b18d5a007c00b87290e5627bc4d5854d234926a6046898b85e21b5c1bf49879dea3c2c0b38ee292ef035c4a684c71291248606989d8923312ec475452381fa03ec4bb43a191ee262c17d87390742148c4e1839b1361148e17d873f12120e844c58523073626ba291c3a1079a1ab4365872913160bec316839b130d0e8617d87450e72262c29186b3003e003c51089a91416264450a860506aa1b2c38683a507421a5c07684df1232248410a498b85f6262c49189d7140f28543a28a7493af0bec4c58a071332275c535481d903a229645388a4940f0bec51086cb0e8a282c501c9910d5a17142e38a09140e270631685970b720cd4394498b8a460bec4c589d114061cfc51f83951382257a501c2fb131627444d389a513af1ab42e285c714ce298c31685970b6d27464e18a750e6629c24e1c73f0e722a5a4e0c9a7134a023404488f70e7e24b40fb88a91382270c1fd9063203205b477a48a981160b4445449c3811a022415f90a1203e05b478249ab8042005c316863504bd269e535873f150d262e13e8021001e0e5c11c47c38b8a275a291c4430866148c293819b0f8525ce47b873912191f0e17d85230866110c29285270f860e741d28a588f87148c21984430a4e0084007827d0f8625cc11c42ff81f60bfa49ec123122b465c45548fb8b8e23ea291c2fb0922126424b8523032a28ec37c8915042a248c49e87451322282c50a86ad07b21ca43168a4a927b0bec491899914ea1ab41ec8a6b0e5218b452949238e721cec50149158042003c1cb839b047122a631a82b68fc31f8444888a88a4728ec29186f9122a244c4cc89390e8a07dc4c883971386262a48aca4f074224544e889231356254c069839b140607d47e2491586aa1ce43a28919073624f448a89a703ee270e0698fc49233023404589c31352285448c894705ce19fc1c780d303ee279c17e8fb10fee051c3c3896f0f7e0f640ed80f9023d0e861cb83a114b326a43a289aa949f09f451f82ef072e293c501873b14ea1ab433c8021001e08f42cb8a538b8a299a527c2ef04fa008400787390e8a28543568679047a165c525c5c51411291e0a39018947f09f4010800f047128ee22184330a5628844d2839513e526964cc873f134928865108a710e82280a510c73f0e8a28424f9c5c50b8e288439f8a6314d627cc5334a21950e)) (q (ReplayFast.packedGroup 6 0x4174073c4b3121207841ce80e683c30bfc07381e70ed2148c3b080e703ce1d540f0897c8ed31f0c3b0c4b312120bfc07381e70ed2148e4ab88ce85ff262417f88cb03da264c2bd88f685ff039c259839d12110b4e52588ba81cf239c04681e70116039c0ee844305a610ec17f85530a461ffc463452383f623da1f3c8af11050b0e39882c285ff02340f3808b01ce077425989090b020b0c85440e785a612cc0f380e721520f9c29182ff1421148e85484b3088610ec29189890aba12fc3c5452383ce0bfc4c043e781ce42a41698443087615644c4897912de1cf44c140e785a6110c21d80e70ab225f2073c8e70f161cc425981e7011a02244be88cf0a4624242be83b7033e1d8406780e701ca241447788df06a219f41f342d3920212cc0f3808d0116265c3a88759142229c40f982d3143a26024cbd0a909660b0c484498f89c613743ab86910d790786221808d0876022c2ac8553095a07823c8c3cd0eb6101a259c4b303ce110c046843b011623dc3c8897d131e231c0f888cf0796255c0ed84ad0aa61d6c480498f92fa1e4425987ff088610ec8d883cd0aa525f60f3808d011607744c747c3888610cc465852b13251e46259808b03ce23dc36e8443011a10ec47387430f861e440fd90a90ee6077446384c50aa512ce4be88e7134e26244ce899703ce110c21d89a9080e0f342ae89b3137215ec46584b3235d26e60f488c69367265c22189a7131210ec4ce81e71352101c1e689b1897e15724d5c9050e6624324d4c99d21520d8c10549a7932e233a4d2c08b079228224cec97d133a239a4c9c08d0112264c772899f82e640ca4cec76f12010dde174814706ed26661748376932f079c046808b03ba16040f3897d11ce255e046808b12ad25f60f3899721521cdc4be89c3121925f64be88ce932f25f40f3808d0116233c2c081dc932705940b38f18932322f445d497d92fa0f6c0f3808d011206841db89910e621e2c291819f019e039407388df11de0d1434583e785fa26e41f34991a1521d040d091a90f1525f62bd897d131f233c4c4c08d0116262481a81a51f152626046808b034e06a47af497d83ce023404589c303ba15f48548737121925de27781b1029525ce19b840692e302f40a5496d903e02524b4c7ab104b22bc4124967a2f210424b1c70b0a55255e1e584070656076a4a3c14b126b44fc3ce492d91f6024a493c4990a4d23ee207881f8f4e2064416480d9066227c3d6480790d222b442147f9903e208445c47c383ce02340118021001e005c21d808b0f2207742a883d903b645bc47b81fb118d1e4646781f311ed1e2e46781ef118d152645387f88a4322f440642d394e207ec49642c391d6082c3c589010a920bfc29085830b12244c2218023003e12ec242879111f60b4c010800f0d5a1b2c3c3862d0586249c34a82408f231524011801f08861e2c25d848512020bfc2c48021001e194432985fd0c0a1e4435686cb0c5a249c12047919202082c290891311f51e261ea82b28a43008400782d7072e194c2fe860504810bfe2a4820b1202244c3c587c30f2214843c482fe8a43023404581dd0b1e148429142ff811a02242bd82ff100e06840cf85228f87110c21d839d06c60b5c2038969079a0f2c2c789670aba12ec4a44791841624042a489130f161f0c2bd879113fa28c44ff873b144a28dc4b185c114511e462bd808d01121354403819f12b50bfe2bd808d01121e4426a8807033e0bfa3c8c9fd146225c439d9135146d0bfe2bd880712ae0bfc4a38935226a1e423e1c08b011a0774467878b0b1e14842a4801f001e232c47788eb09aa03bc3e188c68a47148c465496985ae1c2c32945238a46233a4b3c01f001e0bfc1cb80f4924f1114011802105de1a64493870c92c71ab4316917085871b2c16187868a9315243c548fb91ce23ec482481b84aa16ea1f2c81b07c9257e00f800f026603ba4a6c3c91299256e17f88ca895303fc23c84a892af0234044857b0b06201c17f819f12b5215e069885705f9253612882cf05651e2e3c58900928704f403c493f8d5646da3c5c78b072e0e6c010800f127e17f4120493f8f16082c16b8652927304f410a49278cf217f42cd478b8f16249a498c4910cf1249e10589131209248e09980ec92430f5c31a82510575244e355836b236d22a61eb863a8ffb0cd4193827a8f1723dc3a288e68d7b1aac1b586bc85f71aac35e42c38c8a1c32105c20b0f160bec16187fd0d9622a44cc8a6b0d5a17142e38a671382298a454c2fb0e8a0b0c3c5820b0ffa282c3658a0290a306e419191750fa11ff64918a0685870b0c105878b05f61ff43ffc4c311d51ff6500897284171e2c16182fb144226944d389d106ca1ab41e687fd041621444898927040e1ffc454834105de27ca454c78b05f6269c4e88a21079a22a43568021002e2482493c2c30ffa0bec3c5820b10a2244c51089a713a20f344d488a90d5a0d940108017080e0b541d782ef0682248612f89ab0e5219b42db4913825a04a417f485192a61cfc4af42ff85fe2762105c7fd05f61e2c51089d1079a0b0c1b289a7134a023404580890416067c1ca812903b627cc3ffc6ad088610ec32e86630e5627bc2aa47fd85f61e2c22184330a4a125c51d47f787a626a23c6c78d0ff90bf617382fc8f170b0c3c4c4d511d51e1e35686cb0e4d) (ReplayFast.packedGroup 6 0x225604491728b671a9c2d944a78d52129a448c6a9226d1ade35186b68e2f1a9438b47158d4a1c521bcc2e906f105260438148829f021c0a7414d810e053243ac5c118f1052e043814a815b0214056430185ce0c0217cc2e705f1029e04280a681530214054437387760dca049c0830125025e04180968133020c04c486f90422872429c4691e3120862298a14902f208440b47eb90421faa3e2c8210f89202e453880a8fbb229c3ee477d914e1df240cc8a710a51e1640c87848f9b20643e647bb90321eea3d8c8190f6120064578800801722bc005485d90ea217242ac87510a90876448821c8fd322443f44869916a225241fc8b51165203e45a880e8f1f22f43c74055917a01521acc86f06b120f643788c48eff227c3bf4833913e20ca3efc8ad0fbd1dee456877a907722b44344659913a196241cc89b0cb1202e44b8658900b226432c4429907e10a2401c83d0851200641d84288fbf20e4214435990160d62191c80506451f7640183228f272004191421d8fbe08723c7c7dd043901563c780548efb1e4c02a400b8efa002a3c2c78500151dfe3bf800a8ef71dec005518782f202742178158a28f117c042914690371abc40d42b98d5a0ae28c1c6af237145c63569182a26302348c34ca78d5e45c20adc08d02b5055e046815682bb02340ae415f811a057a058c08b01611cbe0458ca68173022c05c47278d5a1c9a1bfc2f106fd1cb6356872e8e531ab43944159811a0562242c4090909028604480a081470224051409b8112026a344c6ad0e59033617a80cc8b771abc2dd45bf8d5e16fa2dbc6af0b6d19ae34491308b7b1abc2de459b8816166a059c08b0165027e044809e813b022404e44b18d6212c205ac46b016916e633585b8a35f1d7c489420b8e62082a8bbc08922ed2236243852690db22344364947810605a405e8947013146b64128796a2db13d48b651a9885610dc293518b854a462a8d3c2a50681223e437888e92df11a4278857f12dd4696200919ea34702143cb87ab00c602a408981a10425467e02c919ea3430fc415582e0a32b020c8ca519f80b60d028cec46709e215fc2aa5179882245e42f951998112112c0c9803b0139020601b8080a32b00bc040479b90321e6a040c08108e545d63258b44810321143cf809280ff01fc0068080a29f01344d34243864619648a788008477090c009823a816b022c02f82af016945be0e78340a2db13cc33c4a1d943a116c22e911690130c8c41088088f9322bc3e45167804a03ca78cc08b09fa075478c515b84ce019a89dc7970f3f22bc3cf4fb18f3e22bc3cb8f8b805e29824e2c08d1389283e5028a170e72283a432c865111a20a278cc159003202ca770c6d50e5536161eb82b4952f015c01e80768e3f1c7c158863c952719b42f285bb0c812a1e59d8b2f0e722cda541c5710a311f1e19482b48f671f1c06e88ad0f6529f6133803322a529d6391855294e304f410c4a6b831604cc1094a67801a295a493c57b124d298e13b813500ed29861339152912b225432c4a5d808205fc06180f494b3006c11e4a57803608e23e9c8750fa5294e24389ee949f00dc2d091669497145c43188449107220c45788448f6b121c2964069915e1ed2033c0690002019a523c50d16d5259e8b285a112cd291606f87b7913e1eda508c7c7115a208a42dc8a710b5221e4378887142128ee0fe8a378f8e22b43ea49d98e3a2762420c4f1108128c602b803b00f528a62c3852a8fb720643ed4a258bca178c33c40b7811602da510c1a10401287650a90f508c243c250ac45708aa440a508c42322c928360c7852694172234432915a9413009c2234a07822603ba501c7250ab1280638e863c93ff111c4fec40b0cf127de2b1851893e70c1c079497187e60862212c425084225c23d3c8190f4d27be019840e93db044c03149e780ae26b23ecc88d0fb1218e457886293b316042ac49d789e215624e4c089139127562b9847693a302340619186939b022c4e4c0570165271606184fd02b1270e225808b032602724e0c02f012926f63f9884a93731ac4356855c936b10bc21589b38d621ab42a945b9866219d42dc487f90fe10424d5c195043526a6219842b0165269e0178064933b059448680bd128d1f2e44687ca8de71bcc37e8678932f0acc3204981930202524c9c45308aa42ba201c28505b10fce1f9840306812626216843313070bd4179802a930344ec2fa497d805e099c8b6497984c20b323f9c86f0fe525be0e5855492af213443384710842145a496c03712592436041803502de024a477c1c503920d02473c56f08ed156e43788868aaf156c21b855691c710e422085548c5718cc315844691bf1ab41e989b48e571ab439548cf941a233c50887331429233e39d8741152d232e03187a98f5222b43ca48c79dee05b483848bb947e2412420c57f0a551ffe42084288f8720944224799806e02543c5c4710ed31e9c40c884c8967162429541e183c212cc85489090f1608341078209119e1624465808d0ed2144c477879911c6051c80f47998fee243439984c912091da6465808d0112003c00f8f19206605a40a387691fd51e2e48484b321520784221843311ee1e2c29588cb0a2242823c5c195213e15b4850476991c60e040764761913e1e62291c9050e7e23da259c3ff03c10bfe4d5890883c3))) (q (q (ReplayFast.packedGroup 6 0x13dc2934199808206640515265806249929a9c491092e49029a8c4fd269f05fc8cd534da6961da4993534b805e4d260b98092827f4c8c238412d827e04b41a05347895a04429a2c46723c14d0e8ec8794a68313ac28b533f82ee070c8cd523f89fa48fa99ec39704754cee3bf87a0a67311a40e580b2a66f070c10b5335880a0b8a999d1d910854cc62b781a5265f11649958470a65b1ec4426532b9086450c89b5329834a02a2993c56f08e1200e8d885d310054c9644e93238f362132980d30108314c86202821aa63f013490ec02f24394c7637f8524a63711bc98cc833108d4c5e2ee8645055a11ac05a92330c254c563b48092a6234c448b9531388d21552988c05f26094c3e017930d913a4c2e3b48094a61313ac4005307839628728fac1cb23e94c1650e82ad11de100413982d8a60700d404a53018b86454a3f7d1430fdd4bfe00c807ca5fb13f40f152fb8f56209420749698066117c89b8969082127160ea89c4a5f303041a0529585324a5297bc6dd0c2d4bd609b8a96a5e71e6c03252f1a34e4bbe0eb80b2a5db209420852eb809e117c05448039066200a974c82522d1281e019840f00c6121c50352e786c2137a493c4f10332249a972c9c907aa279a971c46903b22722970c2a10159455e2329156a5bf1234907886523e54b7615092dba28e4b663d6883323614b5e37185710a394b5619d82b4a5a720a441687b90f364b4696880dca59300e402692c8a5a3002403152cf817a4a32966c6d707a61ca2965c04900724b2693291ad241d4b1e1e8815ca41f00e490752c588d207544e452c3851e027a960c04d0062499495fc795105e46c295ed1f324f61ec443352bb8062012493287970f2a1f248a18424a57319345de52b78af6149295ac1a1233517ce2e985f2a5670504097834093ff1e7c48646f58dea49044ff51cf89d64a342b2913f239d4ac62d39240a55f11843ef51a78166469c4d652ad890a19e2955c7bb10cd4aa615782b106814a9e24a9240a54b04dc951c05723494a86278857b0a4d4a7e0eb81d90681469e1ea91a6a29300fc02b9148a3e715948f9529d83064a6e061815ca5331e5c94bc79f23294a560d080b8a52708a401548ad834e13bc45652918272087c1a0528f82720d02946c1a7251713bc0a552898b0e149290ec16f243a49924f9c13913e545be02e805f068121660e9916e9073215441c451f88f2129c247851f10b128de51b81fea50f13ac0d291d702954a1600d823ea50728948aa5281890e22ba4cec13713392a3e01e8a8ea4ff00fc03c527b88c649ea212c1a5084a02a293ec0bd01b949ee0d480a8a4f3030c93bc03d093204dc077527589561212939c16f24d149c6027845f034a0594937c0a9228a024a24ec4490e0a1274296526d8bba45560469154a4d701240315269806e1684933c7810125499608c8062a4c7158c28a52618076027292fc44d052a028292ec44d051e028292dc81f2371496604992578f721e8a92ad243228d494e23181b101594946112802aa49f03b434f80eea49b072c23489cca49711ac05a88ef139949262c5852aa2e711ac8b9524788ba16bc20a5245827a4692921c7ab0f3e0252920c5e10bbe19e291fc1c302b148f605e8169113148ee20c82990b5618ea91cc01b00ed48de2ce8410a46b2004435523391e618ea918c26100c948be268821aa42f118c90b522d818a1212915c025047903de20c880d228d03c607b801101e148a613e8094a44311242d385a52441489e37a867889ff13fc33c5225837e4702911c045047a00940775221a2da14ac29386f51261486e90d8f8aa43f3e2c90ed13b0125480e2ee82892405486e89d89c0a43305d424688aea42f06c4054521588d62722909c48d01b9484622486ff0c1d483e246840e9e330a2478c520d8f3a0262905c3d30dae1cb28d8c45d2361482621584390c25481e059805d068148162ee92038c8a184a8e4c465239148063e58428a3ff01343c2882d081d47f61338065235a103a8fdc03f00ae47e613a91f7827a01da8fac4690ab1053e275814e9e3300fc322827505ba468417182a722823c628f9c4e90a2d450609d9140a3e320b48f7c7a7012547b64178822a3d720bc20c51e9843e0aea8f3c8310f3e024a8e9d1d323bd479602191e3850e026a8f0c71d0aa5477e05e816b029547761a091db820e042c01551d9a28602a28ebc7cb0f5e02a28eac69b093d17b62f4851a8bd7123401c85ed0bd6146c43291b8a3a728448dc515588ce45522fac6e30be947468d68410a39f218428b51cda33e01da8e5c2b7155147260249156a38f101410851c5880a08628e1c725068147060bb919a883b16ac250841ca37f13ac0a648c3902e230a8dec175006a02628ddc177133946e62468412a36f1c743ba51b5911e18928d8c5af083120de4478836a34b00fc13a8076a337030c0ac43f187e246928cac02f012545ce15689aca26f01240544f19a34a01da549c27f138128761568a1588d602da501c0490155267606180ee92ef087419149478542451a496c1b11132231600480a8917b009407646278ba60a84313427984e209e41a048b580921e748a180aa9167199454948af810624b2456c0871339229e01a8946913f114c8ca489d88a611ca38fc46b0e3d226e2338a0289531aa42544899810e25da44bc1692335) (ReplayFast.packedGroup 6 0xfa61a8867b0d8e0fa43fcc7f90dcd0d2e33f834aa96b09d411e54b387ae1a22a58c6c10e2d476622c91d9232952be41f88a28fbb09143ee537b8cf64deaa56c52d295716742438412a9531c0c29549ff93fe2112a53c6c90e2d4a66017804925320192a02c645280952962ce9266a477117c91d54a38c921c0430a54a18e16185292cd25901b5461e47c88f7005526a60df8179230e027400c89a8a93f2dac5b984d30b822e02a4ec68f0d79526e44e93a3108552660b98096a92f00fc18182770471525601d9466a6d74dac44e5493858e0d341645491833a5222a47c1870145523622c804904ce51b20a5c7090cf102fe05f80fb0295522e0bf917e8fdf1fbc163548980860272a43c679144a102c9b8548580860a4404f5483887e1902a40c05f056951be026946f113951fe02791b0a8fb14b4263852aa8f710fc0155343a686018aa3cc00d013551de3888b4a94b3003452c54758b2e16daa39c1130abe0862a38c459009211cca37d32300c951b62399323134d4afe44e9323229d454e02692bf22a526ae1fd89aaa3c706448f1546b8896061c9305469818e06f40ac54678322026aa32c3090471518e0c089c4a8c306341ff83b0a8bf09bc10f8238a8bb030409380f2a8b709d417154598b4e169433c45c98d660d842e685c904c2167411d54578f164e4aa2ac56108aa11d29acc3ff07f6194208bc453022d204e217935886e70b041b982810fd2204a9b0c457241e1f0c9b0545385d20ef440454038352500a980c033108a210c4238825105e1d849808410a8a305849334a09811a14041be8a08a747117c9d153dda7ba4fc291dc04f228620bc91d80aaa89f08f411d8221061619e2a26c4eb02ce052a9d7c9e725ca4ebaa25c037081d4e8e4179143009e4e8c05484a12779512622484410bf614b2a23c04d0831511613f8094911b0584446521f82e6487aa21c40f10ca1452a20c0b30432017402f83f2a87f453463b51ef82e6219e28c91ef10cd50f649a8092a8771c04308543989e24c76224931c982b115c7f1431586923052092c0ff11210476092831502390d2e1a586b6a86f00bc09f5435806a024c3b4889ca6ab061c9aa5433867609eaa18c92d0f3950be0ea815ea85b012422c879d0f42450c3b0942b815602a403293fd01f60f041238353229504fe0248459027e018aa14c04d00c5509e012801301e5459e02291670481509623c848ea4531e7c91454238f16024a121c593048550860b2938ca83f2ad42e38aa4941328240ae5285801a4a12a0ec1a10e5d506e02280f3004a08faa0cc45f2745505e22c8470a82b17045a15413833603c2a08c67d0d6d503e2a683d90d115036225819d0145502e12a807aa8131a8c1ab80fb0fb9501e10f843d088600fc02d802aa80b0a249ba540380924d0c0325401832a0eb29ffc03323a24ff2082c105020200aa9fec03300c54fee01b8094a7f3116405553f788b2232e02488cb01554fd60ca93f38e0614a2496d13f2286118c49653f18b4210429f7c64326e94fb68d69152a4cf00dc93353eb821200aa9f4c441086e4f9e35786ad0c81029e02480a6917f20fc45f53e58f1a19629f1c53711214f864c88870a7bf116423953dd8f8611ca9edc039081d4f66239803927214f5e3c688b8a7ab17145f54c4f8b8a313a9e9c52111614f4601b896d081d4f3e22c8f84a79b110421b93cb8d5e1ab431b53c9809201929e3c04501d947f601991fca78b494c89ed13d11314be602280f101de0bbc97c53c3a33e01f29e0cc1718da171c63c53bf8ba6115c3ef51d9809247643ce53bd834215529ddc79f271d458e0ba939322c6145a9dcd327108a209490753b789d2115440053b5880a04f410d53b38f421e7c4138845081e11c4243855f0a5114be02784188a5314a4217852ea577058c95d53958f3e450c9ca8092a76300dc9a453af80f201ec12892b28a3b458428e53ad80764b0a9d5c7110a8902860ce828b01414ea6008809ca74f0fec16f53a582fa44c29d1c04f082d4e8627e81c30aa9477e27591dea73f219428d539d8b1a0ffc10d47cd8f9a219a9cdc1cd04314e66207939790ca145a09ac135060b0c140765395800202a29c9c03502ea024a9c8c7c3081d4e3e0b6938d806e024a9c5c037091a05d4049879d0f421e8c3ef882722c217b420952c3889a4b0a9c4c46b13cd18c617e89e9024118661b082388c23184421886188b7f18c42df5387824615dc3e288768d9f13f40ad46cd8d9a1b3c22343c387861c529c2c00d003609029c1c2b1039202da9c0c6c913314dfe34185130dd14df6360871498ef1a0c1a78918922b19f408f89150d6d31be39b83b907d131ae3168688983318ac3944c1581ae047a609cc6b183230542e08c1298d731bc2e385c518d531be63b85c318dd4dee3a083510d6e207640e83e8a6f345a48bd88270846211c239537788b211cc99680aaa6eb177430a53738d961caa4fbc4e913ed4dc62788467088d4dbe322846b0c754db622b8472a6d74cb48a35369809a4d9e8d89365a63222729b1c3d90e594d862b6846ea63b161c98e45078a0e17c29afc0431129238e471855307b21ca29aec761140d4b1e963919a822f013490e80330f2e20c44228063082e11c408b856903ee024c45787a10a3e209c3438410a6b7072c10c53598882184a9abc17d26ab)) (q (ReplayFast.packedGroup 6 0x11465c405580aa36b20a4c50109fd01560a480550b3a00dc0dd84490e160654420952108aa36ea0ddc0550b3a052401b8411104e211c0dd8d61126a36d20ddc311267e06ec6da4149829201546d6859d006e29143c08037012605842ce870b08921044413884708ee157c29584f309e213d4172816508e611546c94a458b3a1c2c2248037031213dca86852b090e157c18e8412829301542ce80370f0236d49d88d7c80ab01540a484490e16065430b844109651df6207831d8f8611da0a4c05502920c466678db48293063402283090482009409993c680ab015418884490e16185c6d685dd063a1df46be8d331b8a35840b2814924b2243422b81f10f151df60cd849928910c7638584492a1a121c24c8d33148a05bc6be4311862236b218dc42f0633110430b43119b6a24d418c83111aba4ec43cf88451ad10c66a888d2f27621e7c422945f1a750c460c089c51afa4ec43cf8845037751546dd40558c22015440981bb126a54446b092251a6506eea9e861080ab1c0438586dd00aa38346fc8d8b126a54449d881731ade35043d1818122c227144fb8dfe80ab1b743bf953d1afa4ec40b9856f00aa1e8c9a691610842146202ad511126a0c74188831b0632020c9d881730ade1e8c3cf933b0fb24584422851928be13a43be80550fa21ef40dd812103fd54f63858db4a87b11a40e580b682930bb4174803702ca50f40a4553b88d202e2a9cc303047554de061815eaa6b10ac21c861693ff27fc23b553387524dbe0bd837ea40f23bc903410b855a11ac2ee936f22e60b7416f80b702160d8c1f59132aa63211ca2a552f892214b2a96c6b1021a0d02a95c3a902a20ec26b4d45f1ad154a6224870b032a2102a93c127152d54963888b84aa4700dca8f889caa0704f410854a788221f0ca2a5491861208ea30fc4230c3d1fe639b87f88c630d24318442582c610928ffc03323fd4a1e0b39286a3a700e48e943e98e820fa2a01c4632805517e2299326922b0d5c48a51cf82ce473a2f5c4270bd504d601e8134a6df0ab49b7421d85d608723c7c2eb0f1d46e601c91b8a8bb1134a8153f5807a51729c1c03f28bd14be22f852ea7030efca5352758b164fd2050c44b014136861df93809b0f11ac9c14cb389f249d2493c44b124d06662258198940f112ca4847b5887218523bfc2930efe167401b8b8b1b591dfe503870b0892185c3da80370bba37146c3877e8f6b281c65985dd1b8a110438584491b5a4db4422879f104a4e34a2581610f6932ce3858449051a00dc30b86150b3a19146e28ddd1b591dfe3bf8da097171164a9042e585ca32cca2c4b3b97122cec3a08b8aaa43547c23954a188925282a8fc7c3082154760c19278aa3709f42ce8616940f281c6da4a45806e0bb41738a4527194eae1f182c89bcf1c2ca864ddd8822369e3e1936c8eff021417682eb0efd361e0278da6999f544469948079076151230fc4e90ac2187ca2a88070a89332e2b193aa8eff1dfc3d69156860b05b4a8c413982720c12660c3f7043532f62438cb9861203d249ac16d271e24d4a8c4a079bba281c0b9816d02ea058401b808505da0bac6d68cb92896121c2879417108a002c0278d3b1ad2267601e899c9973021417682eb1046209c3bd8847009e515469d8d690186361ca838de6940f05cc0b6817502c200dc04282ed05d632e43bd87951046210ca25850f282e35046b78ccb018601145034cb98092332c65c8cc1197a4cfc667813328aa2114412944b090e545e18480f09bbb02146ee933b271a5444024879d0f3e332c65c913f108a1164a2a93272a32333c660933f19793776a8b951b27621e7c42294d51bb9546e457938d2a22121c3ce913f2a3235a469d8d87237700f409891baaa330bb4174814eaa2f0214027933b85da0bac01b933b271922a64548636a96b00fca5a55158b1204f44d555138afe149aa88c03705da0b9c9c9848d2a2151960229464a4b700dc92d9392aa2305d4522ca450f412236a25888d27191e1622c808505da0bac024803308e61e1442649d18306274292cc2ed05ce00d492c53fd809a4ff2a23c453288d543e224870b2a1a077c95bc4f1256d543627b81890a59542e3e1846ea5bf05c496f550982f60dec0e08156aa0f070c27e950582f60562a81c297013d54062749162a5bb013c96e54ff903e46f2a7ec057128553ee2d7887ea9f316bc5bc54f782622a5c13b924aa9eb0564a79c437016553c631f8544a34701248d154ef81c600aaa76c48727a1535e22a94d6a9d7012493d54e9912622c437454e784fe293a4fec40913f953962e19446a5e7099c9799168a9c7012493252cf82c64b3a97bc17f0186281a968c5190ba24bda4abc2950c2d1eee2b78033091a04640b889570f361eec96854e182fe271293ec16324f9537e2d78b42a9bb1534395533f89fa4cfa995c45926564c9aa6dc82d0f36456a9aac44b26a95366907811ea9af15a423854d588b24c9aa69c4630151534602080a2a5e74bcc41652af89d24aba461c05722e518fe1df86c906ea230c38a46398c7e10e431c54cf889a028aa66c4ad0aa931be2d48449093d1fe636087f918dd532e36386e8a99314e409254c78bde1b9aa62c3572821530e3648374a983229435b54bfa31a22c2a5ec4d101d952ee34286c70dce4f4c1ba54b9879e0acaa5bc68505f9) (q (ReplayFast.packedGroup 6 0x9f4a4984370a4a1b742d085f8a9274b940ef89c8a7eb11a49d793f50076015c895898929094fd623489e725de4b8c01d938980ae4be419882af0c9a4e228bfc473108a2094883c03927e118c6318850894c700ec02b8a6302fe26248bf510188ae114c88350ed889626f60ce92608c63419c3188827108e26f4a6b889d220126f631889bd214a11a44f38261053200ec413884710561fcc23982c711ce114c13e940d21f526f623489e725c600ec02b8a3125f20abc32693f48c6318c4833803b139210ac04f827d00ae02c414c92150c9a11a4228949304c2329c4de90d729f243b24dec473137a0b1aa49c64d0076524a318d0670c6242c2895c46925c64bbc94546318c621934229803b08e62d1442287c927ea524c6538b7900ae00ec0458903130609dc13788590b5e415c89592cf0ad24054a4f822f2a4f065c04d5493968a015c03b92f515d2135426c8b6b170215a480885c72b054fd602b803b0116240c4c1846925c64bbc9c489e6a7b7171c5c05389a51601dc97c8ae909b2096c827cb810b8a2de2318c6312149388e112822b005610b404f4631a7ea11ac9d7938905324b9405a803b00ae018404592f904ee01d482781cf10b20bbc33b86630cea260c71184b10b5223f447088f51192168c252863101ae4f6a827c2610342077c083904f000a40a444e884510961f243f9944d058e09f404d809f02c2112c9469120a09f103c243826108a62274422884b0f921fcc163827d013e10b4225802b044a509c82794931fc1413e7df93b9209d524e9dc92cf22414fd623592e5016a015c97793f4a75f00ec02b808b275e23b44c153f580764be46e0928aa5f301dc95982ef05e6198c33a85a9047d049e01e8127018203ba945c27704de0d02284c5091e1d47ae0c0815ca3c355fc5319526981f0b141608c0e9727040c1a045098a123c12427c5af08a622749ee8843000247aa2d8c12701820442284c5091de9054e08381528a1316842848f0708a622749ee88451096210c000800500720f9c3e488250fe620bc8d8840d082e106424385ad0b62213c243829919de3b3c7888137055e0ac45c9827d06124fd4a13949706812e4e7678ced08f21aa42d091650bf20b24a4985d70d060f7443488930f261fd418480ff01fa0bf45c9484f87aa06846778ecf1e2204dc97a82af04ee55fc53192f91e1a3b8c362c1612515142602b8509016e1cbc228847327ba210c000882f1e0e46c478845098a12157c2b985690ade3c1c229889d27ba210c000882f2362105c2508f0b1e263c34788846909e24782284c5a108ee211442183e7104a20bc41d93f1081a000400180391e0e114c8d8841708321aa423c85ab0b5a56142f888010d061b142849425109e33b44495585834217442138f1108d6190431d870f0ca6151438e8f0cab0700e42085527aa4e077aabfc03f00ae075cabf4a63807e015c5318858aacf00fc13b9566ab03009411c54138612504aabfca630681484e0b38033023202f4909557d89d2159428a557589d655d2abdc2910612065c1d7557982fe55de0218291013555d60b38516a69f030c021808b085a10bc015934f043e2162a47c44b291d55ce15881d90e5d55c61f1856b040155be9df8842aadb0a44a32556b818e057aab4c4f70a59559e1838238a403021c2779201259d47ce0b891f2aacb030c0bf80eeaac7030c0c093c6aac30a44a9c51f3891a47caaafc4f702b5364e0438d92aa6f13f4a9b415387a2054c0ef53af80ae00ec9d7555d830a077a384d55b0a4e1c248b6555b8a5614a424b916ca53b13dc94e55598116015c01f8982a8fb10dc215947ca3670aa405b83cb05bd406e44b91b302de05d480d51b3912e46cc7dd5293846e4a4a915c0112455555e83090b91fb64b7c85b555585de0bcc1205231808e48c452c5553997a05740659240a5df0174977555189d605b428c554f8d5a1ac40e5855caa9b0c240c69548aa97107c476554987f60ec2aa3c42f08821852aa2c05f234d550e15480b6aa8306fc0ad544988921844a248616a72f12349cb920ea0b741542b3905a91f723ec04c553f855207240584a11a41e28448ef553d88ae11548914e9988ae114c74c551f8ac215b475755118ac215b471254ff8ace430254bc131152d042e156943d1b0e177423586450c7a042c16f8671080a1caaa72c28d0e16184299dd4ff241d4c2e01b92f1a61611ca73fce7f0ada39da83fc45708a641fa094c05d03ae12b406081290221425e2b0856d212d367614694a09b37366c6ce92b2a56b112430784410a4949666c18d7f25651ed621587b4a44b115c237512588a6383602693009bff32b411e8273226528063248469055a17745004dbbaa3e535a6dad023259e42e26c9c4ef0fbd362e1849167047635f6089826100cd036e08c92650012036a6b7c7a10ec21e74417845b29ca453a6b4c04d2361358613995389abb4a8c0a08d3a9a8313ac27490449a7711a402b92f09a6713bc0d3814c9a5f146421084709a3315bc2b490c0999f0bbc17883ae997b0bd4178815c9973041c08193c6948b011411d824104c200949e380f50226121c03391ad13dd24d62b4857322491dfe2b3847080ab0a4c3bf80551a3121060be81bf2262006405944ff84ee01da172c0c303020b92188c181256906ee061818103750b960228cbc8377) (ReplayFast.packedGroup 6 0x42da94dce85253642ea8d6d2e90f2d28ee0d38a3b259d05360a6906086e300cc71191ad00ca018c1308113275d05360a6837129c2408a1b8ce852176281c8b4882d0f360dc49698fda86e33a647ff414d9d0a42ec234929b2602059c8b48823105220b489f91610f3613ac0a28291032e0c2496a9489090e10bc28b851b0abe1b74abd83b106e20f1c0a6837f03421b5c2ac53019d0a42ec98090b6a75f065c184956d269f00949e3529ba5363f6a980c9271fb645a4416879b24ca01348555151891612248a852d380660464907848d02e24b4a96ac309032e010c07880f50226009403382612ad9388e208840f0b3a121c71152c5879a1a22895c06300ca044c130941a8927124c96a4d938932504a318cf09020303e408086308df7438c6c990328de3211447342f98de21beca434101a58a44ac08082f8a5f3208c8b442f985f24b8e01993dca58b0404740451da41e12340b8851d105144ae08090a4896f149425b87708f8f11549ee4101a58a44ac08087c7113a417a96ac0c519654b168959066a5370464a6d9168a51f08842cd512ba256040450387c711ce42b48f0c45307b944ae0808a07225545e62559344a25744ac47390c2a25744ac422882513de00cc208859d090e388c8928ff8a257211c3b08e998232456a080ccc5020239ba410c0431041142604385088e930f8c3888748907311e441c942482033a2c0808e9926da239c5038ea89d333a648f08003007221145038e5522f2065c8958e86a3c3211450388250822167420784871c4639549078e86a2f3174c7464101820245e423941019d1604048bcc4531d05040642293dd0006001401c8e55140e3a1c2b78cc30f92010c0cb83092256145424380f101ea45e408082b1055e4a3a28ac427104a218c20685e90a2945e618481bb01ea398c00c941d289944ae40093b709d643b674489c51cc5388e02182911c453fae2ce840c9c47065c1848c2181ea00941204b1b82fe4a6a531c0331463114c9ee43dd809a0f72427c89d08a64c02318c0f91e1e18c471a47c7a5d22112318c03327ba114c78343dda602227207cc0f91b6603e41ee8d83007618c42298daa8c63281c1488db901364ee40cb8d3687bb33cc07c42c7a56601da07cc0f90c6228c458d83dd0c9a00ec61082c70f8e10ac531809e8f8f1efc97287c7109d0b1e7ed8e2308560b1c4e44e23807200ec04f827d1a33259c2e990bc94c7298c97a4c2193ce10aca424b1b88d2279c4e481a125c64b141ee82b504a24bd458d43dd984234646d7846b25ca02d490a803b00ae022c1ee91e1020e388c0cb8cb89a3343b4aab42c7aaae51ac2d0949302060b1a610c46b25ca02d490a8c211b5e55fa610d215258a068458dd0ed216e3f6c5089022962f4a2c97c4b158b5e16842e9841122f221fc41582bf236928c607c8f088c6303e485d450989d64efa07cc50901f218c2427c05725ca524c15a817f06624d3c93047bf866e4b521f3c55b0bf103e63df80f91462050409783e720d2213c82f43e79afe0f9a3dfc057007601dc07c826f0f7e193458a82b5194e00ec972842b013e08bc2d08ca320d216bc82f4b158076279c215809f14c708bc2d08b728f7f015c01d807704de09dc045846b242a4b940d08d7f251621640838e23140e1efc0cb80ec9463298c09b8a3094c700ec02b80771afe44aa518c4691392068496290ed0f7f418c80c8a111f890f9e2359215016a2164a4943dd88d6485405a8a63292508fe6c9901e818f031c015412185de0bcc11f40f981f204841f083dd026e0f841f387bf108a20949f880391fad0f9e09b812f0076112c930809f030e09f4a49843708d619342d083e70dba2214518822f18d9221626a84cf0a490f9e2fc88850ab6209c425841129ae00e47f643e188a6115486a43dd81f204841ee87bf108a0f9c3e4882507c12086148952687c300ec2d08411081a001401c848710420f84215846b013e09f48b289938ba6429a410c2f505de03cc69c47bf88de535c2b790e287c327240d092e500ae00ec03b827704de022c42c928b020e388c0798feb289a3ed21eec5a100ae00ec03b844b013e08bc163846b0c9a2dca163c057007601dc225809f045e49840c3808b1392524c08388fd0459048616381211462136426a813708d227240d089e725c64b1487683dd1ace37545088d3887bb4acc157825b0c9a42842b78c931842171464b42f988a64272090c0570076048403b42c79b4644aa090c03b00ae44ac0908989013d048601d8057011644ac11789830b4223f207cd3f51042264c07c8075275e2d14235864c81f3208413090ed00ae00ec03c93f508e6212c3f980f9085611ac930809f0c9a329c13e8aa116f20b1c16681fb0d4e09341f083dd07c62dac26384d309762d445c08b5f298a03f4450891b05ce0e7c58c40f988e6212c3f9826100ae022c97289c913ce0a6416382cb07c200ec13e809f131210b404d8161034211cc42687db00c24a2c07c81071c4608d468c81ff22fe04843df89b705f22c6458a8b170ca61d942f78b1aa713161c5b54821a7ea00ec02b807727121144229845510424b946f480b525654e265188057007601dc26784d5025e4fd4239884507ce560c9c4846b0c9a2dac2b4856f21f2213c89153899462015c01d8077025e4b949c489e6ab0700ec2259355013e))))) (q (q (q (ReplayFast.packedGroup 6 0xf7623481cb0171000e0018f08861f00cc8b4826727d908fe24d830f01e5040644187cd23bd012e2e98624800703e408080030086012c1ee83f30f8e11544d48993047e264c22a8531138626a428a47c79352012c1ee83f30f8e429c22b897108de157c851899308d2072c99c943d00be0ad41eb8559085e027c13e917a92e3211442188250a12483c81a8fb50396160c535484f8ac21bee90788651105172e0068011037e05e4a7a43dd8b960f7485845cb87e600cc86481cb0b064ce4a1e9101008e017c15a84730792211c10c876113d90fce235804b07e6003402080b3034206fc80f8da51b463f5c2e58a112141172e05a8d8708d6260a1f9c5cb00960fca28ac6fb25f10fce1f98047109e42721f9c9a9016a361c23593390166068485187c70ac2115411f846f108a407c6d28da30a2a28440969207090e0fcc7eb47c793864282025c0430b961f1c0f39169105620b441387830f36211c23984770846012a3e3c9c312e200cc3e390c092e3270c99c8047109e42b2441c4eb091a05ac28b487b8b1a25c22e5d1e121610fce0c58b14800703e408080031d0203e40808003214a0fcc02b924d027a00ec8cc89a900ee09841f0899310f608fc2e590d4847f515411f88428b9740d487585090b9521ee86990e70df6172e2d085af10f6172a1f9ce811b0e015c09e803b242a01dc0e283f29007211423743f39b4a368c945400390060fcc8588e83249a466485790ad28aa21144218825000642ca1f9c04307e521f6148946687e7270c43e8883016a361c23583f319823a221f9c87d1106270c29883f290fb2c5c745480390fa200c52180431352270c69b8e891d0e51544218e8d0a12398a69bc1cb0b064ce4a1e805f056a0f240c88216998b1ac435685569487290c05a8d8708d621f440183f319833a1ca2a8845104a483c6628cc31caa481c09685a1031610342438b15860e03c21f9c41f1d0e3a2405a8d8708d6072c2c192ef198a330c096821907e6194c747856d18d1290e02189c29307481c0968cc09007015c09e803b00ee220c01d89a92332493402b84531306200ca2a884510862094907823504de000c6e48a428007174c957800327e1290e6e38fe311de460421589cc9007114c81290c5010e13bc4018b14930743048659027162a021c27588038002200a441c057027a00ec03b89a9233248540d08883130636e4a2a88451aca15840438a11276e34dc28a818b090e026c11580f09307220c01d89a92332260c8129455108a20949078d6329ee3eca4c1d2150342015c8cc803b148626248c08d35142236da441d215034200ec4d49199249a43046de9027142236fc02b813d007601dca7e924d24960d8c1ae88831fbd21f643e89831d1533062c481931981260e58b864d00ae04f401d8077162e329c8cc89830d5a38a470c85af0ac2324c655858d0e2238aa4c1c08b00ae00ec65391071306389c8adc5af1501441e8cc8057218651544228825241e08d413788ef139a10ac8c08fe0962f015c01d9199135248540d08b171b86290a58bcd7b1c2e262450891811aa1290e90a81c51b0e015c09e803b251601da441c18b110521f6745924d219104060808f048dcb063c077410181f204045218f0f162e108c0f392e90f2e211443e84771e16012e2b6803322d21684133882b1052173c03280670ab61ee41ab8009009617c437285110a1a1adc45188ab136e465c89780df023d388e0998c91831a545a58bc10125c63c3a521c10101f216247878b1700ba017c971845708a611547908f2519ee33d40ca81cb09e2226c1a0812d14852c5e971845708a63c9422a845308a2162478681cb12de13c44dc80b9095a226c1578cf5025a0d040ca8a4387ee08521eec45507b90ae63aa82b88203040471a44ffaa16483a11ac03f027613fa080c1010469220e10d84c701e119de44185f8846b015c07c813d007e01dc13b826f29fa388c9268235031a0c249e380f105ea126c2638213043623bc1ff866719fe194ca8885a10b52324211ac05701f204f401f807704ee388c11a8455220e2c5c33b86630cea55646708cfd093e16a42d0848d1485441e358865b0cce19a43558cff19c616a424f84df091a16842c6865319092c5e02b803f00ee09dc13788ef249602c41b8855f08de21144218825162e05ec883915a962f2c5c108515b9dae3b2c2848edc962f0fb415a4235a49a3c842298234820304047114235a49a340c76c8f211a0200e49258b151e79040602b80f9027a00fc03b826f0b12493404581951b26084c10d81c9038a06fc1ff865322b6168458b856714da3244aac8235020219a40664b17807e343c6868b16a2b700fc6818d01162d388e07c924d1e7611546828d0700ae00fc09e8e2300ee3cd413782771e461584477924b08de02c47a08ca70c9a212c42182990b5e223c4178c050c52150420a4e23807e341468380570b1204f403b826f04ee18c6477924b01620dc610c814d87920ad2080c03f00ae162409e821300ee07240e2928a81f303e40808631213e053483041538dba14a20a6ce85029a42ec94d8033140e388c1b88829105a011c00491610f364b5424390b9239e55e496a8487032e5224020898908560a441848a071ae6410cabe86dd0dc655ec1d8904b078e0fe48ad8113278e4ebc06081530682094405c51cfa39e) (ReplayFast.packedGroup 6 0x108c0b0816f0ab6211c7a585f113aa0c2436e8f8307fa0ec2abcc0370b4249a46ee816f1fc555be7b485a1055a377483451bda37a4f7a898c285031248ac898535b905e1e724f9c0c313e54c3e2ce8a58a37b11644228843108e1e7c8a18761232a44dc0f4926aa06b012c8304e8d82de499a2f5c70f150e1cec39e8b6c809717ac8fd804a9b9b05ec108404b8bd6012c6e68647237a293a6e6c5eb009640d46e68e8f216a4c3c85f4dcd816a09f46e58dcd26090dc62e989668097012c74690bd22d2209c423889d2165012e025935b1d060dc4201404b853200dc2d084111056223c9ad8e831d0a16bc025535b806e16842088827108e208c417936d1ad242aa8dec2ad04fa4e9a81aca4f237a17ac13e9035016a36cc6d79304a06b46f41fd827d0e62179c32582e304c242f481a90aaa37b293c2f591fb04fa1cc42f585e71352107c5a2864b016a36ac6d4930486e3168413083709ac30a146b049b7a87a0aa42c181cb198a4ce402f8469025a481c200935a88070fec201481fa37a207c8dc43e5936e0f92ab6c28505b50f9e1f387a4aac7006c0098078a92719bc38645eb8bd6293aa42c27514b249129d7c4870dba538268cc48702c222ba2f5cd192ac655b401b85a10822209c42393df1056156c1fd827d0bce36cc85f8daf1fb617ac85b8195290a09d4a2d82d90c960a9c15593af2282006c8d25485806e16842088827108e4f7c7ed882d0f36208c8a18e85009249ac934811302d2162410a90230342070ca4280a8a75f00fc13a94b504720bbc1859493007e09d49d7556daada3de22f5c6e302ea17aaab6c9c308a63ddaab4c11301c1558e527956304fa00dc1fd818d061216842088823105a209c8a1879b108e4f7c0538e85008a04c413a8a572349558e01b85a1082220ac2ad827d031a0c24aa486dd0be2108c4e18f78aaa3174c2f8554d82c249a2053c04924d6269c08982610422029c16c534380924d0aaa0c6ad0c7154463a28b74aa173d8c0b48f508bd717ac2f854fd8ada5542a7dd56f26d95076184941ca9ef1674243922b047653841c5815ca9eb009400980f4a9c3162452154dba00e4864889549f85de0bc41d3548788b24f7c99680aca83b4d3ca3253f3850a5242980c3fb26014b5635586ad0eed34669f9864725aa179ca0e8d1904fa04f4a4354938cce16a2a43c275080a0b6401f91a50036296411c949705de1a742c685a9238a199c1ea919e9a3300dc68c946788b24bc29d7d497275d4fce96a8405050a516a96ad41d27e6519c74280370b421044416879b1046450c024806324d2044c0b080490c8e10142c6821503424b540545467a7e650742d08037082220b43cd882322861014527827d28ce161474280370092019413082db053202aca42c4632171519e74285a1006e1044416879b1046450c024806324d20194089816104c2085405382daa83b4fcc7bc541b850a55329f9c03727ea4fcaa09c03727eb11649ee53f3806e4fcc9fa858b080a00dc32393dd0e0611543ba871d1ef94fce9f993f0a7eb00dc7f7882b105a209c2ad87a7108e024c7bd85a127ba11dc21185110be14fce6d38f808a0f174c9128507277d4fb62439391a72211ca9f0c32905754ebe8a091cca6030a1417152e9a6c6085296ac46521794abe0249376814f068414c80a6a537068410a52798f3e2094446524b8a4a24c624b8930a42b05cc90a522982ca069cab852158dc62a0a8e9c0370a4a14ac243816111f5473e27b81890a553986730848d1d5145ee1849562a2d7060cab4515b8f8648923c0c0990b3a1e02883c057046a492a880c19b0a5143ae13082f7047542960cd93f2a06b16841b84fef806e4fc21b8c03729f5000e1b88003213d3ed62c687749d1305f4aaf4e8187fe05ec10a4e2b8b1212642944e03871203b2700c1330b12063c2948215072e03c26ecc17d09ee55026e1c0c109611b9609984990dc927ce02289f29b7f099c8a94da587c6080a69bc40b044200aa660c2ef01e52c567018e012565000e00194e71629229e453903889db176c27687de962f171c5f24b1586e242ea535c71727c215d24f6d16b2889012e22b804a8a2b04dc6c9437180060dc428a89ed1d26478486b45158006539c28a4a43832a14a24c9c35b06811f3624c81ba8a2b0dc40018e8b2162099c95f43e1893e13821b8c51513261f3409e8057000600dc01f823500ee09841378a430c9a16f41f083711bb637442d785a110fd0f866ec955922b6373a1b8c13d00ae08d4521803f00ee09bc92683e111de02c401b93f1104e211c237855f06e1290e6d18da52495264e00194e70a2b000c3e68993220204f402b80370a2a00fc11a80770c9a09bc653890308e62de4aac88450f3e2094049841102c21674a4f85c10abe2e0410986ab11dd264e02b8235132528c64228472932737046e1924a8f9b000c3e6899313db26a484e49c3806e4f724d4c0371461264e041907521ae114c040816102ca05bc0b990371fde49e487247cd8006539c3e64971806e548c44e859d108a48a411e47cda1621f344b84983921a3f824b8c00308a640a423988450f3e2094a259067090e24340dd8fe090fb1da423947cda162000c22980830102059483347c789d6474a2e5c04310f9145601f94fc87e7172c4d440f98afe13c444d40038006010c07c887d0005)) (q (ReplayFast.packedGroup 6 0x11461040a7814e560c6a78a4504ea1e046a982850a0e092c0b0816f02d2421c5c5901c9aa7141c01b9467200529160538d4f04ea1e04ac1803728ce141c801933b1489353e0538285083e2bd266ad2fd02b91e3e1cf80f281cb09d452c823b234a0bdcab440a781ca141c01b9583014e3354049879f108a1e3a125c03701261e7c42285071a9e486412593df221d092e457803701261e7489f848724ce16742839587210e46a412591150312354a125c275007e4ffc89f8507006e381c8d4824b222a354e96790469a9f141c9ef900299ab56740b7958a9717141c6cb8d992432423401b824b0b3a2e2a125c275007e13dc89894b51ac248ac10f815d06fa0f44a27952d09221212053c0a70496499c2ce827d29092916a8a910e8f6f013c96d424b814e560c0b080e52b3a092c90c8507221e5454053424b84ea0fec2018299290e0684a8140a781ca141cac180a704961edc01b80930f3a20bc933850700924a642e1852f1ff2487483e44238b921392125c0e52b06029c283824b200605bc833424b8a0e0394ac180a7084600dc04182bd237a3f44462824a8f6f561c74f40a7806e029c049879f108a141c3c7d3df2175029e13e850702c2029c72f959f02d239b474f850719a633543db84f728d21f3401b878f118b209c42393de8f1f13dc20894f7081d092e208840f0b3e092a053c5070f1e029c4629219221d23162839002814f058413e83fb0a0e00dc8018169208e23142ce80a70821231602484f728d21edc1fd949f1c0e16243e6823b245644c4a83815d034244541c58463148602a424392fa8f1f0fec0b081e70a0e00dc04182bd08b24a6c208840f0b3e092c6a78d53118a402cac6850f282e50dc4238eab0ec24f22125c04901a203549fb926b0f2e002c12582810f1e1f92462c03707f64a6c208859d08b20124283947127be0984421884722861d84054926b0342044c89882151f7e15fc0d890108f9b09cc13683408f6f07041bd8e888847397c0b78e7a81cb011413e842304ea1edc933859d296a296411d8221043e01dc2dd80e5154a170c55b47b784fa0584ad445f1834a2314a26442384fa560c5228507006e1edc2f89267012622bc2ce87a1090e1d840dd84231cda39ec9388e968be30c240228507006e05843e685f10f2e2094610c411081e16742438c208f9b39ec0b98ea68f6f141c01b819b206a1edc41682610f4e1e6c9e480931cf605943e68e6c948b09f45229582ab0f116491bc03710fa024a522c507031a56a43db8261148a48dc74f910f253205b4099917b208d48de0c68507006e40d4416879b0be23a7a522c18d2b520c241fd8507006e56ac5228ea7026645ec07895871cd9291694d9237148956ae0998d92a14b126485251bd806e46f2053c823105a450c3cd80a6ab5309d43db55a7870a057aa39d20f105245843dc848d142202f444181a128e60372ad2c411081e51262ce84872891568e2298470a2970b6c194914aab4311243089547294a14aa8d4c4f10af643cc93893a3208e06248d4559f9cbe4864753559d8a0e3f8294dc049104620b441391430f36211c94d551f81aa103aa89c28d2af9452e19382ba9d570d4c0248a030152091c8a54ea5aa3e3a942b38eaa8f8b13c40c79512823f1f1408f559b9a3e348c33c5599851a50eaacbc4410a593e9e22b8fa6a29703ec1e0914aa687118c9a154a582c25292acac0c302ee03b2ac9c16d2031564609b917aab1f0c24a328025026e03b2ac6c7ab22862094421840f0a1e505aac5c50720cd0c7618e8410ab1307b40fb9342ab0f05b494045f1806e17c413093c8a53749ac22c94170152044c2af929aab0b1c2c2248616ab07141c7bf557fa286280aabec70b289155ee0d492eaa36b16bc8da882aaaf30f3431e556f854a0aa495942ab854e0aaa660c2f519810e3e0c4815d071e54323c0c285006e1edc9f981610f0155360d08156a55f06048cd45078a0e293a8d3c3fd05c5141e06d92af118600dc2d08411104e211c2838db326da3722283c03701b64abc461827d04ea4bd4041804b22924a8c01f93ff0a0e1684208882d0f4e3574437803727ba24347ed450780ae230c8308d8320d216849f884570ba620ac41188270ab61f7c42395510a0e139c36e9063025e22140a0842b234d4ffe17782f304714abe9ff92af006e1684208882d0f4e24347ed93f51e954ffe025803720c24fd47b452af81b609d413e85e72a9a1eda155c2ab06814616a6a90ed8ed24ec2875c90d1ca940d6208840f0b3a121c02282850612066c610499385de264a2f8c03727e60c24a32859d004a10449e3882d02261e6c93540db81b63a148b4882d0f361e9c06d85e724d2293c0b0827d206a24340b28fdb0f6e0984033811322f6408a211c2851b15036e06d804b006e16849f8882d104e1e9c42393df1cde36ec486926902c2059472490ed1ca9036e52785e7006e09f42f892af2826108c06d85a122d24f749348dbb105a209c228816102ca1e6c423847703ee4ffc033804704c202e43db8fb303aa3f7a3dbc04506124fcca3280250442461407a40db806e05bc08c890d24ce1e842ce87610f6e019c87580daa55f012c2d089c5aa46417a2f8c04b006e0a64957956f08460ab4abc80370b4249a46ee8dbb02c2059486589c52055108e01b85a122d24f74934882b104e) (q (ReplayFast.packedGroup 6 0x477a4f3c45725c516e6284884281b716e46ff80da939305848a445b981b60114102841f1392279c30d90eb0b7209f465694dea293209412549c993ce2722656cca728ea32b411e46f581161bd2898c4370a5930360178309008a01348a7806304c2044c45ec8bd28c9279e9b48c0d01b6010496189e7217530369b480db009a0a146068f089bff01041544c0d981a0c240198411081e092c2ce848702c244ac89d938c91c700cc02680630226364a37ac46909e215ec4d984f10892126424992b70e0a1bd206dc0db040a45f49af844b11c637fc7e889e71ca537fe6ff908d1aaa39ea6ffc9e71cdd238e47182051bfe4da472a4dff81b64d7c22588e3040a4da422e93b91d0d238e06d820522fa4d7c22588e31cb2279c80148e391c63a7c8878d55981a483a471c9e71d09036e1028dff01b63be471b92c11da9036e6ff89c91bfe081402680db1aaa35a414488310f3e20944718c218e1636d2471c8e318424e32471cfcb241e420a21cc4390af612ac47150ed805e018c89d93029bff37fc9b490eb840a38d283ec56f22b6483a81ac4fd03aa4c4a6ffc20526d237fc9b4901d840a39ba713c6491c4d38a63248e289f7f15bca2b4dff9bfe2272714c5870dfe112495a93530c1d353e2248d4e9c4f1bfc308486b834e4b3c277886a9bff21143cf90ea9b9b4adc659814a9b2f15cc2374d5d9daa4b4c7944a83a00e1b745414d55a10e3cb490e900299d30754a9b4c35818647aa606d1ed1ad1279e02691b123da45a24e4c2051d0926261bf83ac918721149b645b988ae4bc41b8c00126cd0816952820485530a2ca934205a5460aa48f2935f08560dc410289c885534a8c15485b911863cbc4c4813d1e01262615488c30b723b7401c89e71e824fc441388471a12342ca6b8d5d1e790aa68fd82a906e300ec02b935f22924a8c215842f13120dc49af842b2546272408192e52aba4792442c5a904750dc66ae84d513650aa62dc8d55055233ec67c8ed522924a8c01c85a1082220ac2ad95510dba55bc02b89ad085610dc23488851b990aa62dc8d97054a0aa41b88ce319c230321b8cd9705520a9414c8d55007e16e402b803906e24a8c22b85d30b7205046ff8c3486e300e413a807719d24fc41b8882704fa211c61c94d71a064aca674cceb19d24aca6cbc5b91d9e015c6aa89ad08d216e401c845727e20dc4413827d108e365c1fe827505b137fe8da93f09aab279c2dc8f0e9aa335546a883409b3711a497749e7a3f6279a673cce719ca0d0269dccf319de0d0261cc03f27fd30d667b8cf51a7521ae3e4886b0a89279e13a89e6981b4acc95149e7986a0aa415285b9275a279c13e92a3007e4ffc6064c358b724eb446180570162279c13e82d907964a8c01f93ff020637fc8c58c0d99e64aca4f3d2a5275a16e446189e722924a8c01f827505124ffc26a84d9099e30346798d5c981b366c6e68c0d187230d42468ece987315bc2b08efc981b3bec76b8f33007215a49128c0d187221142e392ec9b9b3be476a8f2b25be3ca26cdcf011dba3cdc96f8f3c93cf45249518dcd13ce0aa46cd4dcda2924a8c22484370e1622126ccc45708aa3cf26cbc46f1b2e535c2b98f3e9b2f3c0c3bf8efc9ac30ec4a95819e8b7347ec2dc4d53837e3732640c13d0b1a471237cc6b109bd16e69528275007e4a8c2dc86f905520a9428380371186354c6408d611bba4db42ce884502421e7c959890d1aa935867028e07256532067138e2925652c560cd92768b731be415482a52292230c6cc8b1504fa4a8c01f827525ea4ffc7df8d6109aa13642dc84cf256640746cb8dfd1c163784708848d0b5e15c4640501da03a15bc2b98e20a03b2b9c5b685c516d13efe37c92a30552366c8a44e978e1611247df4db5806e1e7c41280930822103c0b09448962b45240478057254600fc13a828925ea4ffc58a8469016607546ae84d5136613c46da4b1584ea0a2401f93ff0df24bd49518d9905520a948a484d52566366c6b08e971629404622492a09f7f54342638d4e9d2f24d457d4db5a036067c5534d9b8e16112402b812f099e2214a8794f29b334a8c74b86f89ac30a346cc4c798b0e1bfc3ba46f984ea1be243ed0ed28bd1be643e86f904fa230c63c487d84ea1be402b89ad08d2452497a887d1ac12c566a28b1525be37f243ec27d087200dc43e8fdb2aae5614385859d28fa10440c48823227e36d243ec451006e21f423988450f3e20949d880930822103c0b0859d090e544c7ee4d61a2921be413e82dd25ea015c05882d9079619244d6843511864a8c01f955902060d942678dff2a1e462c1a08d9b1ac2364469893611b3d1be628380370df2015c05892a3020626b421a955904ea00fc21c842b2292230c14482dd05b24bd41e584cf2a1e37fc8c592b31f7e404499e86169bff51d46ff5011806e1144978859d0bfa104441687a701320584a3e8c209f7f34c499d8d908b731abc2dc4e9785520a9492c4d998c92469a6cbcd451a864aca6b0cd8f1b1a4aca6a9cd991b2e4aca43ec45110fa24326a7c70b239d31e616e82d907fa192a37cc057135a114497890ba8b7316e4959414b8df2052a49ac56f126931d62b8910c984305bc60bc1731ffd2e2e0c68309074d125624a80c501dd092e184824a948b31e463a85c5182d28362248a0c8f03450c42184728497) (ReplayFast.packedGroup 6 0x20cc1d483a71a4a1b74380817b1a5253f468b4a2187f60e9a461c2f105ea06fc0bd815690670bc4177870b032a0eba1d5c5612a01045e08b82bd106632d43cf8845113a0eac6f78cb50fe31e7c46143ab8bce1fc41d587310e02190c17882ef164e2c645858b83077652ea1d5c117057a0cbc19282f105de101c510870b075605846e58ccd19d2025c3cf884513aa35fa510cd7f19d232d43cf8845197a114c22c87a30fb21fc408b8df51bc6347c2b983e302e6288450a4cbd88ea4c9c2b98e1e80e301c4035802a996b33a46668cbd022d1fc665a8331065e0c941998d3b022e35fc666829919ca4eac3f8879f197b0af404b8161052632f2672cce50e161c0436e8ccd1afe32d46868e1f0ade05cca4c87a30f3e4584422851908424c9a672cce519d30cc41978cb519d1339666682f105de339404b816105260eba672c1170532333417882ef0f4a1fcc16483db19c30a4c1d44cd1806e499c04a81612765333665a8331065e0c941998ccd1a75333e2b78039277212342109398999b045c15e827d197a058417982ef006e4e343d0879f104e21149b684111b8e16742ee9585048236dc0228cbfa41e34d265accb50076517408b82bd1067000c68d8d7f1b52116417882f5009e11cc421914324f602a465f8832998f114c9dc413f807619d433182f305de0a4409f4cbd865e0c9417882ef074e0ebc3808406996b45f402186750cc60bcc177813f22fa09f466193791b812e660c28cbc971b099ca37488d911a07c40f48bc2911b2e640f68b8c906702a40d28d62833319d433182f305de0a1c021813f8b52090208bcda3022e35fc0cc813f1a350aa64229395108504fe053888d199e33448a18cb50552116409f8ccd009220cc89b413f99a2116409f8ce1009e01246634ce1a2860bc417a80a924f632fe0d0815f09fa36f209fc2a9111a32fc3dd813e99a3210c65a888d055211646688cbd02fe3384672945f1a79339622c93b899c3385c8bf8d4899a335d4a2f8d6a996b223415492771ac52236154845905e234146728cf5111a4a748bf8ce0911b116467e8cb519a10aa622c888d055233f42f8c5f114bb116452e42a9865e0ccc0a281db034a116415480bd1a0251343e58849264d34060d28d0122864bac6f14d018f2a538c6668ccf85161e2a154c089034a116417982f5199e00ec468802b008e02a48a1884329aa0aa46a44ccf999e35249988cba999f069422c8041199e33342b7816709d617c43ea886103fe145c08984871981333e0d284590f0244da65ad14314bb210c993488d81424a920cccd7f022e368c198832f064a0ccc0cc888d1a76346c0b281a514ba1e2c13e80970f3a450c65a4a638336298a52ec165034a476466145f1a28644fc2f8488d833235fc08b888d14ba333c67a8d63121a1e7c42281a105e20bd40af84fd1a023494a2a8d269a0311640d48fbf1c2533d60d082f105ea336c67281a902be13f46804ccf999e4a92668d2eb19e9333e667888c997b0cbc19982f105ea055c97e8cbc999f24343cf8845199e3494a2f8d1e999f24343ce914308b24bac7df8de2996b4bac6d44c398e020ea252ec1171afe066444682f105ea358c27b815f034236a468d803925d61eac8a1879f104a210c486840f282e121c2b9931d1a19294e144878a911b0bc44468d35253a358a446c331065e0c941998d3b1a3646146db41999b4635fc08b82f105ea0a3c9d68cc31a3606646b192771b6e1eec995888d2a99066695d93311a6a06646db4833a4f60684419488d85e20bd40bf8d13265606840d4815f09fa353209fc56f0066345c69594d5027e01044228113104a294c660483385e20bd46ba92591c251e2e13a8c38822f35fc52e878b1b4620cc44681172541223617882f519ea34f46f492191bc613c4a17888c822f013408b8ce1264a499254dc8471139045e198832f064a0ccc283931f10fa35346a88d49089213c408b4a638e16333a419ca5d0f16368c1788a9b253a08146688d01196a33d406d84531a12298c682929b140220cc68688471b2d33462828205111a33446f492971aed223610285050a0e35ec22484f1254236a408bc50508a6045c3cf8825224a22342af84709af737b46698d7b252f059494b8116a54b0cc41978ce9864a0ccc69d4a9b953633a467e8205196a33d494d931928bd33a654d820519d2333443e8cc699d333a443e8da899d30bc47098e1719d235d40b291950f3e21149528a0113aa387a951c71d0b021dd254dc331065e0c9419985071a7529766d18a5d22e6003454d82a91a692a6e6d1820506660c9406781431986046420f8a9a8f17368c3c592a2a54b386c06d8de2a5470cbc199853103be287452ecda901b6371a3c5cda30f1636dc52e92df1a6929766d1820514ba330a950c20519854a6e67a8d0501b6511c68485ab23530ab423585dd0c8a18ea52ecda30f1636dc22a934d28aa211441282ef13de121c52e8e0d19e91e2e10282f105ea4a7427b91a902be05840c381a10ad211543c5929b196a04640ff87d91092535a94dc03528451e2e65d8ce10f16465293bc1872351496627e815ea3f706248d451eb807a04dc66051c58d0a532a189c31306e946f614b94cea36b02f494351a989ee32f28c5c19d0e160a5c667515b81b645262838f06a1d7001c9df437d81860df48f547b38f66)))) (q (q (ReplayFast.packedGroup 6 0x183aa18c043013544c6215913096ab088433c4b4d82c22d345aa4b65885610bc2ac4ad9a8622d9456c853715952d9629c853b16c951ce10383cb03bd09661e48259132531b61038c6ca89f087c11e54499e6e3ccca928f38a88f1db41b04e7381b639caa1ac4312b2d04962a08124a8632dc45ac8541159950be35586ad0ee1502e5f793d5176d31b61e58c6ca7ef171455b4bc984ba16ea5d7cbaf0b8a2f229e2c4850db619e29dfc5fd0b51335635683cd13251f861aa826b0fc21ada652c3c90d5e096c4c94c6d97b2076a613c5ff089d308e10280a697db2ebc2e38bcc97c331b443a8b4297732fb42e18bb897b333540ab425384ae094a5eacc23184e32925d6c5130a222902129c25d04a52d36289851116992e965d28ba717aa15045f04ba78a7614e45ec4ba5974e2e9429b8bac854b017c15280b0a77b2d54559850d15612d5655e8b550a1e2dba129c0e929dd093e129824ea77305d444f498f913a4c64a0c487b931e154a3dfc7bf10f54ece31a82b4a757179422352bd82e24af2970d2e125414e562469398a71702148a187df0152139c9de534383524d0a963c04f258e46c29b2d14524f5490e01b924324f535be6b79266a24b4494a6b40f7809e117c07b4a5d8152450c52e535d8076027a9a2c1a91bd14cee22c8823104e450c417884726634baca0c853908e1093e127802a8da71b4c3934d19889213c437f94391a3214aa8b1c48d22c5457e045846b22bd37660b58dd8a64b1bfc2944ca391be0f640ee81e31dc2041c0ae4c258ce619b42814c239946308c2e08c249947171c2e28ca2a647165c40d4da5832e3692989c04925e700cc97945f188b217c297ec453246d4bee975932d2b451f1624c87c4a5eb13f495752ef838e073494551e7805e479c29752e7904a4d72972c1bf13994b6e0b292daa5c300049ee52db925a1e74a104127906612640c78589024e125425892e6a58f4c649ef52c1888248ea93ec48724f94aee03192790f2d4ad605e803902d24624a25518f810613a4231938a892f125c95b4db780fe01ec02d92b28e5f0ac43974da5889a0a5ca6846ef9a3a05b4a1846eb84a2369232ac6eb0caa1bba630c2ef06ba0d024dfc3cb0412078a4d7c3bd231d26864d789a1057e26fa62fcc6118be36dc63152a1a4f64cb4a6b4a37834e28da630c70f18c1316e39d8c5aa537079c06d423f808a08fa700c4991c01425e2b7909687d30ecc1f4462788ca189a69cc3671a7128860c88a20a52f030c9634199a2fa0662697c68b1a5d49661df94c29ad711346b552498c92566207cc1cd01f138ae0c78e2a8b6301642d8521588d2553a6c6c1171b1938161788e04a3e30974a0541218242513a8ecc04923f946de05e816b2789460627e81d513b13efe061817f09fa06840ac4fb5809e1c7423380f78c7a18dc14c85ab01ed387e23180850fbd28de967856902c6046451b4e1b880a3ed270bc037261928a68be8ce490a3192437f9547145104561e08353048e04544284e1388e64c8c9354df588b24b8a6f7c18b23c937b645482b292f30f6c4bc4de988ca4b826f1c45927ba00049bb4dd9807251ca6eac6730199373e177835d11dd20364069418906f51fc41b845d8b5e174c22e86248e5318d41eb87289b97004400c807a8027006c009807a9b8f349c15a4dbd87920f5410c4c6198be31846dbc73b1b6d31863998c609b6f1d046584da587aa54b262dc7330e72316a6bdc03723e2104a3f7c7ef015533362268ccc8a4f13dc0c1852686fb14041be4a298dfe492225bc6ff145112ae23386410c761c7432942f98afa13c49a2871d09560be425b4d7783aa15626bac585236d35ae14b8d678e024fba6b1c03b28b917d613f94990f4a1e8c2ad91610bea109c90a4d5982da46526a8c02f013135360c294889a93015ca9d459984ae16642dd4d3d834a4baa69cc76d05f534be1a489189a570114184824096731ccc59c4d298bd62dc2693c9ad07aa02ca2a5c54b0a8e111a692c03f047a0d74945919f018d347e22486ff27dd34760b6809293b3119c4ec4d1b8ae23692084c4810212033268bc5872951344e02494d299fb4d94a234cbb822e012c1784833831e04cc4194cb586620c9413d8cfc987300f48ae4833893203c2178cdc11976344c01b81171a2e0584049879f108a1e8c8b0818d051a0bc417783fb07521b744198c391a364db49ef8e1b021632d268dc03701261e7c42287a322c24864697856d1ab1345e17882ef07f60a341d34833851a20ca689ccef022e34160c8925c997f1c2c5214cbb997e370465d8331064a09ec17982ef008a0a4c11c4d01889a460265dccbf1b8232ec67a811699fb0bcc1778043052a08e265dccbb022e4a946808d3919fa486468e8dd528ce09f44194d019986099c65d8cc328de36a267ec11705e234e490c8dd51bb2359c0b494351b9d33d60c8925e997700cc01c8cba997f00fc65f4ce98bba11249b84cbf9b8233a465f92a5022e33d44618d1a99eb045c17982ef19ea09f441982411ac636dc2ce816d24cd33d601b811725e2115468d924d1b7933a66e08459197e0bcc17782930482167495280372a4132fe08b9199089a46046d48db708a628c44128cbe99cb08140014a2185e20bbc1458a20999b05e49304c3985e20bbc1468c38997b0aec16c4cb5822e0bc4177828d07f6) (ReplayFast.packedGroup 6 0xd82587c073157d2be61f78360957f1aac1c982ef283e0d841f7928a81d34a2ca0f407389b20e541cb84d5169a03a41fd807307260e5404d823102122afc09b8205014e3cd47608ed71e522bc622c917e957f0feca6940e9898613541188395072e2d3455f8cd501d2081c1f6855715b238544c940e9872e0e041c984d509860e545a68abf19aa0c64074823102120d7c039809b0612050c03a922b15e2264c1e583ef0aae2b640ab8eaf20992bc670c827f19fd0c6657c8aff15e22bec18c8253160222c429b9486957f2afc039839306be0c24a27807502852afe1cb839509aa2d3407484c3046204241c98381040e04f42e58abf158238e479a830f1e3d2b0613f90c2957f2be457f8af115fa2a9c57b8afb15821b1c39f937f297e5322074c4d504620e541cb8b4d214101ce1af80e900e6050a4dfc4591c2526861ca839716990c6639f8735187d09e657682bf161d094e57f8af115fa19eca6540e3861a038c074839307020e5c17786af194a264c12b827906321b6c4fe82531342078218cc44528f509e6221843d005508c61c98abf0462083c1ca810907020d7c13c8011004a038c26b84d50b0e15ec18c88bf02b6033433994b5047a194c5f648bf879626fc1028406863313dc27980cc84f308c425f8abf072e0e5411884cb17b609e445f842d063122fe1cb823109960e5455f827917b614b421e83198d56199c19e84d504aa2f7a13cc231041e0c641e68abf06be1d7420382ef04f20e4c26a941e86330c2c1cb83950462132c55f943507260e041778319117d2f6e2198bda863319b42058673007e048418c825517b7110c2964abf8462083ca6948bfa2da4f122cdc99309b71abc609423182120e541c0839706be0bbc29480eb09b6050c24884d1099e12e410383ed07fe3a2406688bf044a08c48998abf067a2f8ca60859b2ab52afe66a89930aae389245fc3ff07f6194c9e044db872600fc26d871784de513a26dc395072e0e041778cd509b6081c1f6914107fe3a246628e2489b70e541cb8529007e03ac1c9849109a2133c38b8443087a13dc066825509b51c5e1ca83970a5203ac26784d1092212e466a810907260e04295842b0aa61c5c0ae815b004a0f2c0f194b500051c5e219803f0726033418c84db94b234dc5ef4319885a10cc12ac03f00d64942084c393072a0e5c18d81092afa1124265852a82130e541c993b90632136c12a8108863300eca67425585de0d7c1cb8381072a0e4c12a8cd527724ef418d95350c2205740ad8019079654b42a981e3040a101c4d686430569042626d82ef06be0e5c1c083950726095466a93b9277a0c6ca9a831902122a8c5ed8abd15562ad45538abf15661b1c1de86810e6a531c45f871682130e5c1c9825519aa136c177835f2a6a0c6c1c0839527724ef40848319879654b42a981de82130bbc1cb8381072a0e4c12a8cd527724ef426d8611288e0c64735899307de04dc80d810900ea130c7578ad91dd939ae3588ad91a0638540b68d7889b70e5c1c986110ede0bbc1c0839504aa33549dc93bd063654d473584da956f2aec55a85c1156d136e26a93b9072e0e4c308835f29be0b5ca0f4109872e0e4c308944727720e041ca831b02b653f492b803f283e01ac112802b0212033423e84daa83f00fc52c807aa77b0c6c107820707da45041ff815b063238929dcc25519aa0e5c1c9831b072a0e04a69820f040e0fb41ff815b0632264c712c6ab0d622b646bc8e25256b54045ab4e6b879626c64d8858e84ab0e4c1af825507f60c2410f94b5028539a619e9544982f305c7e5425584aa0e5c1c98611072a0e041af94472a1e39ac184957d24be184419a94df0636050c10383ff02b63abc7348b4d969a4ef2734ce6920a240cc1338aed15d61cfc5734eaf96ae5404a81941e9cd7543c1cb83930c22511c1ca925f06be0cd4a6f82552a6a0e0408984870d3e03ac91581430972081c1ff94f30ab2055c21784490aaa127c337872b15b24ad47358b572a0242a475791191e7e52347d44e6b9cd63bb47de9045277240f2a87c2550726087c01f823caa07540c0b6816b1dbd540e79c8169201d5406a809503028e2acc39f8abcaa072cac39f8b20aa032b3439f8ad696af2aec594814715a92c7e559873f15752bbe45b88b1114a148458f8da117122bbc5e68b56963f2ca456e8bcd163d53f621984450c2d495e216843f0c2d156602f80b2863354d45b283190ab103860ba939324ae038295ad04d1e664ad4804425584620e5c1c9835f04aa1a7c075826f028653cc22494c129df11f424f4255872e0e4c308825529de01d4a2394f7968e50545a054f3a9e61842a77c41f072e0e4c308833529a60ffc1b0820705ae0e541af94df07020c2426d94ef29e7185c2ee9358a9df10bca60815b0211537e107876f080d534e1af94d18612050aa60c433085a093a5f1c445087e093a535c6c10a760f145354377877a0dda5dcd4c1116d2ed629d83c5296125264a4894b00552ece5d98bb917cd2ece5f18bb30b822ed25f1c5c50b8e2f8aa41c4352905530e558867d157502c602b80b0a9772af455f87331575527e15f8aa497eb19f43418bf4a90f26449c04bcd86aa50425d7cbaf17992fb640d8be097bf16ec6094bdb95662a8c29d8abe85a70b4c9c04bc797da2f1a5d8cbdf17b6171c5d85485889a)) (q (ReplayFast.packedGroup 6 0x22c40b281691f8922c680c816f1f65165e03584d50462165c52248a589aa2b823e8c3eb0fa2205e6738ceb02c6338a3aec2710eba13f46e5815c8bdf17bc18486c980d6165c107835f028608dc26a91f10b7517be26a8309046229142f786c90e2d1f461f58db68e2f0efc071820f099601ac1c9839507020e5c1af82ef028608a411b8b4f0e2e09c43ae84fd0d9e05741e5801904be264a3aec8bf1b96055a38bd435226236dc1e683eb0c82194238ad43529411b261af80e3041e0ce420386ad0cce1abc2f7823100d61a741c982dd0d922c345bd8b890c423722364c6450b5117be1af80e3041e0b441188b8087770b441dd43bf872a135455742d187920b442034375902222941ba41ad879a083c2a688bf0e5651cc1be814281c706b4071876f09960e5c1df851309aa31921dfc76f09aa31ea1bac35509aa1adc33e867b18cd06b63ae876f07de0ff43988231072a0e041cb835f05de17bc5f78bf117e619ec36381ad11420dd45de863f0c422fac89989df176d0dd61ca876f04622fbc0358ca527aa08cc5db41ad877e1a8c174852113220dd46d093810e2a2ef40a285310c3651cc15a8bab048a09440d68bb706aa246a2f7c4d5177d038e3b783950702038c5e080e30ede1cc42658231072a0e5c2f7881711722fbc5e88bf10cfa532a2f7c0e310321dbc1188395072e2fc43638375177a0eee652940a81c71cc438b89a10d921a0c07186c7299622dc45888a50a4226441bb875d0ede1cc411883bb180e1f4465743bb8e62277a1bac3bb06e9038e4d086c90d061c5c40c85ef0eba1dbc1f783fd0e62083c118838106be2ad43578ca51326091412e80e30286018455f87e118a12afe15f8c40956b313c62846c98ede0e041cb8c530ede1cc455a852113221b241cb875d0ede32c2364c3970d920ddc6d09381028a14c4a398c08956b268438b873104620e5c4508bcd09aa31fa4efc3550d6d26863b784cb072e322c3b784cb0702312c38b876f099608c4644873106aa19ec5dc94ca8e2f20643b784cb0e2e307a40cc23300d51c5e1c083970e2d1f466d09381028a14c4a3947178eba1cc426a858118221c5c0a2814728e62fda38bcc1d1b421b2440b88b926fe306a2f7c75d0ede1cc410784cb07260e541c083970612161c2f78bbb186e09c40a28c2b187630f438b93d31b411c5e34188188bdf0e4c0358237072a026a2cdc1732b25129e1e6872a84630c2403584d906be2f6c118814283fb16740fe84a702ea2fb2253c4a70b3617bc02792d9128e3f5a2f7cff502e63f222cdcf4902e63d4a253d00d02e63f4a0fec037271a1e743d087a32286209c3ec841303fa129c8dc8fc71e923f244a38fd2894f3db4838908f128e41ea0fec20303fa06845d38557094e12347cf90e32246251c87c44a79fda3d547fb8947202509c680d89df1dd63b5c0b18efa846308dc11986ab05de2be46db410984fe4282039c6d522b101ae03984d100e603ac1c9835f00d60fec1f58143062609d4267859a80d701cc075848702120e4c1ca8381072e0d7c089943104e201ac0a184cb099e12e40f3820707fe08c212ac0ff0a72129a118c2f7046209545b78b2b15ae2d8c25fc539028e0ef407f84a783721f443e7885b101e129c32b837684ab144459f4231956a2a9c55e8abb156617bc39f901701c23d0a035c271072a0e4c03980eb0d3e08c41cb813d0996133ca0f895b29de01ac112803f04aa461c466851112150c4e01f871684e308c4084827106262b048504313872601cc2678af484e30e541c9943104623c2a0f6c73f15f503a6217842b07960f342ae407386122c8c2d080e9072a0e4c1af8b7502862d3c118831313423b5c77d8073157e0e041cb81ed167e12fc5678af717ce2fa45f2876f1e721ccc5e78cd50f2209c45e34af783da2cfc0b18b5b1dd6056c367850122e23ccc2a08b4a959f2ffc5d48c0102c63bac5fe815b0d9e1dbc28091711e721ccc60141ed959e07b455a40e9872a0e4c1af8b7502862d3c1188313134233fc03982ef079603a24d0c39507260e5c57b807306be2dd40a1839507262d3c5918313072e26845bb82bd169217bc3718bc529be32142898be4978b0fbc7818edf02e22ad25bbc35f00e60c4c5918b75028626845bb85ef0dc62f141f783eb21512f161ca839306be2dd40a18b4f06262f1476894df091a32125e2c39507262d3c1fe8f1296ef0e541c98b4f072e2f8c77b8ed1091a05c45e949df96ee277c7664b7782e2059c7654b75872a0e5c1078b4d062608c42e58f0a964708c40848b23041e0e541cb8b4d21852c8e1898073046204241c9839506be050c5918b4f8076026a591ceff1e6a3b6c24681711789225ea5794ca9033532c9bf86c11859038601a80e086270d7c189820f29a20e5c1ca839310322bdc189820f00e6042444b8137155e05cc0ba8fc704fe3f4257bcaff154e144c57b4b0f87960f24058489787262f8a40cc313041e2c3c118839507020e5c5ef8ab516ea2d3c5918b770cf61b1c18484bf112e2d6c1bc8811103250945f6c16f20c52f7e1c9807315ea0e5c5a485ef17bd0c4e039839315ea0e541cb8b4d06252f8e13a941e86272c3c0398381072e2cfc5a48bdf0bde2dd45a78b230e7e19ec36394cb116e22c44528521062650425efc2310212430a587c35f161e0c240a18bdb87fe) (q (ReplayFast.packedGroup 6 0x451468942f3899a131c3bc41998ec21674243912a82ab0824059409782aa06646d182f3012e09fc6e042f386620cbc192833302aa34ec04b819904fa0cc41928daf022e0bcca4a827a85e719d433182ef110906660aa8e05078236bc0cc82f3001a00b4021917319764fd466d42f3812e09f4198832f064a0ccc1dd4199878238146d782f30332010c2838d088333025c13e93ff033209841bc8d088783025c13e878b19850bce702809704fa19d433182f305de36bc22b85a9048200b49ee43bba7fe06641308d3b06f34afc6d4437585e2377a18cc4690afe072c4eb4279916a270212ac2b5016d094e15a943c846f00bc6df41ed805e07b404a4231854211943f741eda276453a09fc2ef05ea30e204bc1ad027e288404b413f827e330c04b813f1b460c94198827b04ce0a4456d413f812e055409f41ad822e36ba04bcdaf035a07b49528097113a36a204bc2f1022e0bbc17a88450f3e511404b9303005a05848ae8d3483db0cc41978325066634ec0a98daf035a330c549802f0f4a221c97841ad9b4633bc65d8dae82ab179c0a9c2f11b5d04262e0890681d71e9412f855b090e054c2fc40e38aa20f64086872b0cde12c2070c3c101f6246a066cb6d16de1ccc5b8406d80da0d7ca68806b8b96081c07580e3046201ac06686b10972130c1ff839507020e5c07092b5072e0e4c1c0839507f60ffc0708155169a0bbc7858b4d035a40cc0ab815b01960424280945921c906b613f8b49035a1cfc59f41ad96522d4c36383790d064f4c376415595fe07b457e40e1969a431a066c06b04660ffc10381e701d6038c118839507020e5c0708b4d02aa431c0d68b6f170e2d8c5958ad72a0203320d6c1ad16da2b9c5908acd16b21a8c1aa87332a020ba41de86c701fe2dc44cc8cd50fba20420d6c73f16522d845ab80cd15a905560d68b1f1579038610381e701c60e541c084cf01c103ae03680e3072a0e041cb835f0a5203ac0a184cf0972081c0f380e1963a2cf459f8ac7097e2aba066c3bd04a901b609e80e3046201ac1ca8381072e07f41ba830900da038406684330886345c4ad40e184660c24398869d004e10b421e8d17077e057413883bb129e25744b0894512762fd45e6850d112d0336036830900d608dc114823306ea07f41f783fd01c608c434e8393072a0e041cb811305ee00ac0aa86af0cce19a4066814504a6121c2678c6f239e09e40708d4b1b2205bc5d742798d5e338c67f8ceb02e22eba070c6af01c234c40b98bae84a71ab43b88667067a1cc42948c270b52179c9f782b50a521ab43588b4d15de375c18c865504f105561af839707020e541c9806b0462038c0fe83ef06ea0c240368229046e00ac119873100c21a741778993048a193c26784c302aa2d340d685ef028a1644351825315da2b8c5728add0cf611e417486c729960faca744591828a1cc40d68b4d170e2ca45a98b6105d21b1c34186a908f253a49bf83eb8b220fac5774253969a1cc434e85c504a62e0c5be94750c8624a2129c3550cf61f8435b88a3107e094ca6582bf164a329458141ad969a1c6a0aac395072e038c1af830900d608a411b806d0056193c26181fd07de264c118837504661a7417780b528ea06b436480af02aa40d406685ef0906154c3ad940a82ab133c29494730196055438b471b95622a9455e94c315762aaca6594af17991c5e6729241088e309c8278ae88d930d7c1cb8381072a01ac11880e303fa0fbc1ba8309132602d4a3a823704660bbc2ac843702b617bc55293f71575193e035806d046e08cc03d43eb819619e4280871b03c6056a036c35f061201ac11b823306ea07f41f780e304620e541c0839705de00640368057233e2f6435785ef175d0dd61c98395169d097e01b896d082507f612f835f06122064071806b07260e541c0839707b650c41ba864f066a0f2c1e683c907d607f400c815704e214a425c88b10aae2b6478641fda86208dc089807b099e130c47985290aae09c40ad8437088219045a681fd0ca25122327c35f06ea0e541c9943104be0c2403582371032038c2ce8381072e0bbc2f78bd91b96133c2948b4d0c9e3ce47948ed71df615cc01c831c8c9f00dc2088827108e193c0b78f5327be3ffa327d08327be3db22f7c2710a52133c03d8db700b6165c40b425f86be01ac11b881901c60e4c1ca8381072e0bbc12f84b9099e0dd403d8dcb18da016c0ab8cd50aae2e942f783eb1c4a36da2f7c4070792428c554949f154d0efe204842d0a56127a1ddc95512a64a4a12fc35f103208c41ca83bb10320184071823107260e541cb825e86eb0814587840684bf2aa45528abd29862aec5598aa7057e091c39f87e0835b0bbc4c9919f04bd038e0358233061206b403583750bfe0d7c10780e305a20efc265839507020e5c17781430d9208dc92f84d50e2e1d7419c833d2a1a101c3e885978b2e05940b48d308b2f34b40b78d5e86eb0efc071820f07260e541c0835f06ea0c240a18b4f09aa1d721bac30907020d7c10780e3035a0b442658397072a50d489883bf00d60bbc0a186c9046e281c26a857b117e557c03d88b100b633543e886410c9d06b62f788a5077e038c10784cb00d61a741c9839507020e5c1af830902862d3c2cb820f09aa551c38a8271028a056c0d68c4918f631f46d0873306e9165e2cb85a89163) (ReplayFast.packedGroup 6 0x170c9334ae3829614b256dc45f006e4e4256bc45f246d1f8621f842d086a28243f0485d90ba42a400a801d23f2552a443c43f085a0a3444349439e4e10f421a933b0e2e3cfa49ec48d27b1217600a801d10ba552c4a18015003a47dc03081e700ea134c25d84c71192241c47a88f1298a0d5c07e893c90bb217415e89030ca645f4789485daa96240c15e8653012e2b5c00a801d23ee42fc00a8027003a00a48c3803711da01d44648adb1bee441c7ca84592a42167442e4adb806e020c00a802708a64e44040848702c2143c06a8cbf01de403a56bc2bd0ca2240a333c2670ccd117614c845c95ab336442e8eb0959f11a404584fb27552b3601e817f01350e8607e835707421ada4b9c32b12e52b067748ed502d63ca20afc02702b20e340af4abf83861b3a45ec04506120a4c0c688bc912f04cc24c818f112d2af601994a681970bd40659458957706f4ab54ab5891a4762558c4e90ac6510a3bfc4550efd2abe80385632001292e5258aa49557096c4798636954b17f45a24a9389f2516252ec4fb28b1293e1339402949700fc20f49ed9e723bcc0b38f02846309fc11882a1000227b2521d365121914061b48500863f14dc4c8918d29620c7c9f14a2181ae254a4f7c36305ae1e424f4c7330d824dfa09ac68f0b5101feab380250269004e13b803f00fe004c1af8238818f023402c80c693bf13f42348d76816f0f2c1e480b6876f03ec1db891a93af19ec39f86b6938b0f2416784068ec71d8c32749aba46a15124d0c58d06c1264ea4e861092db1a3c69c496189e214aa33fc3490cfd25767dd80631dd506e60a381b892b745bc05c4953869252da49dc5131f75215e06c80d5122d19fe33f8856925303eca29425b8c6e096c31e49158b3216ec205802a9183040ca3948038dfe112432482891c521854aa385a72482124498e478d8f42209c7f747158ac213a422a82ad08d61c542a281a10172011c20c931928a91c56436878c8d931c04184829328c1140612885008bf30a4c308449d8e16528424e871488270c24a7a881c82d3325c64c874118ad018e03181690826200c0b7901902c200d42fc86c91ccd17e62fc8e6c9173162ca5445f9a9ce012c7324413900605bc0b49019006a1f8446090311172411c48a827f0b421e943d0855b104e17e49d7841291731f840b4816102de4064401870b29c2121c2c488b8922b40c4a2290468fc31f84460c16f02d24064a8a8802917f2dbc5b68741165d1f863f094e702d222fc81447e1917e05a401a903719ca1f8245fc16102d205bc80c88bf10050de62438378917f00d436448b9a7a235cc6b8827d1171018e0318169204522e6224870b24420c6c2954709aab61c24248814a914b1c2c2438a42900705d40b4902480c705a403181752049018e0b78169203200d40b080630d93179c17895290e1611242c48a430a56121c9e8827d06364e4422a8d792441192e13e8db480c705bc0b490190b12018c0b4803502de406400181610c961b2481b87e1a7ea3d7a364c03502d209fc7b288c513de03544df464b800602543cf87e1149e3d92031c16f02d2406401a81610c9609f404a87a10ec216244d5811300c60134810464b8d92200c38188b9014e0fec32580a5057a0ab48b982d9008e0984a368455114922e60308851883e2d12401c3fb2a921b2440180a7055a45cc50e82d900be09846e7946f1ad9200e283905708ae4fb4a7046c988920a34385952910a222c440186c926d922d664f8ca10e823172458c64526e9200e82a905b1b6a115440148a5a03e409c9838f5c89c71cfc28691c486d70da41b584e2912f33048b68449092a489c29648898e161c523c7c78f01dd221e40c8614910b00cca90488186e2377242ec8190526495a40ec2931a55206637b870713f9205e27486e324c520560ce957c8fa71134a4540a38896028a0dcc3bd133206e43e988148fff0ed49bd47ef88b229723f0c45923451f7614794ce8fa3000499947a989fa05623c6c84928a91e2e233882325821c5a2f9c27f0be6220444491430f4e455c00094448de31e7c3784771818605fc02092e68ebb4bac996889c8e37099ca3847179046209c9d188470abe568a374c27f20ce1ba42ce89c520c11ba613e86e920c61c6c36e870120d641842b680370e2e139c433817502da40647e281bb090e1df238dc31b0e2f1c5c3d08761104e512c243848d1f8a0c248b381371b1639ba38bc0371b0635fc049938f2726058480c8fc5233645ec94b83091a5632e494846e9ab0a1c2c2ee86e920d11276220849d254d1ba66da884526da4182364cdb5108915f62be8d188d3b349c0ef467d949611ba33ac59d2421199e02493c90f52455a331c4e72729195e01b816d09d64e6232ac6f70cf10b764d6805d05ba46cc3e642fd8a22036417e45918e8a16420fac1f501aa1d049bd831f1229193e1b382fa8bdf0f34770459186a207e440e94108aa319f423c88688a530f548ee450187aa2e4a1e2c685225d0c5669789e90629048e07e8122824b15041e2812529622174460410f821e4faa082c10500d90bf634182fd0ff61e3442a88b9091e195c37444bf8da61e1c30a4443833a497a1f5c30901e50f0698c84148777116422b8ec686f3167412f41ad8ba611943ff4153835a368c1bc8cef0096054a1bcca211b450cce0b0938c864b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cdc50289c509a628d2040c90b00d21d0c50b80e3010228cc53787290cba1af43f0408181c6285c26480811656134c2df8a39097a1ca432e86bf0dae135c35e89951436289c48e8a1f13d628ac1a682490d0603f4354847905d20ecc121408180d2102c204949d0d1e1a4c26b8135010229244d1892b150212f48c98683069a1a9c1248a5b13f203f417483b312361fd448c869186c2276a071ca171336038c34889bb09a628e24ddc43f086a503c26989bb0d2604d431d49bb945e2654513862d16051a462698a39163e197435e40e380d21d0c2058a331376038c1da8a550d522ca41b086bd1036274c3488a6905ce0d14520824d1446136449280fd287d2ca60348a6f0fc228ca4cdca1700d21d0c5948a3314de26ec4bd8b3d0fc3266c5328135826a1f824cdc99b1296170c5344b3d876a01a43a1840b06c21af440d89d30d2229a4173834514821a9c1268a2309b2249463b80fb22991f86a4e87e09657134c5174b29942e2c8e26988ec826b180409a4b1f87b2537250bc0690e82241a34fc4090d3e127a42bc8571396034c48f4a13949203644ed4a059466285c509873514092a66a5e80f494df2a243a18a6c941f29bc5074a91887a009c0ae8a9102b127164e287410e762a624fec6ad0d96025c4fe4b1592d603644ba4a9594a203644f24135881604d23c7c029002a1e3c1204a6f952a29dc39d8a6e952b1d1439e8a94877f10f434883be829701a400a802701da03d410784d102952c3621f843515c70f24abc41e9828e07a480c4ad587920aca548c54d11bd252e205894a950b206447f45c588160ca41b185bb0b89055600e843502a928de34b849e8b7f102c2df4a3394662a6439e8a7294671d0c39b8a7693db131c52449c5952a1cdc548494b8c5a16da4a1c6ad0d9627f21e2c3450789236621f843505a327bc1b182d10c812256399890690bb28cc51a87331471206658f88d48fc300a400a86188f1f527411c45c5950a2a042e289a2871f10fc216893f05f61a3c3074389a56646920ffca330b8a28aa0a5ca6d15121cfc5424081951a1cdc5444069810222540348e41216a47847984069871242a40a586530102025c01b81ff216a01a41c7925715aa20645c68e10871f00dc2ce8411105a1e6c5308e8e829702041c490a9006e42d4034843f085a052c30986150b3a1044416879b14c2336466b8818829702041c490a903fe42d47588267029607b21c4c38f071228ba1c7c389010207fc85a840b071e19142db8a2b0b5e447c8f08eb2871f44748f08eb08713020420f41ff83fe141c586430f835249ba0ffd0b50102225485481ff061e39020ffd0a900d209fc46c4081810242d20a5c27f219d020642e8895217e045c21e842d0816102401381ff1e06367c0409091162a052c7ea92fd02c21f84498852c810342fc44a885d03fe3c0c0418d9f08a6045c90c8fd5071e40640b6808083ff42fc42e8895022e0054013878f1a1e07fc79c83890ade517c76f8845026e0e3c4318ef313da13ac28b848707d507fe85f88950f1e114c0138b151dbe28c444a80391a1e217408b842d0816009c3e48825081e121c6e681ff1e7e4b3c779478f804e1e3c58a90bf10fa1e3c041845310ba045c710838f20a20594040478fa17e21f401b808308a6217408b843d085a102c20493910102121c0b0816f201e356c571438f802a009c09b818106fa493c4fe438d86c627120afc029002a0074013918680d3057c44a80691e723c9c42e8f03002a009c1c68f3107123b7ca2f878f108e044c09b876127fa39021c6c48702be22540348f391e4e343c686885d1e063cc41c4856f1dbe517c24d884513fa218c1be8ef313da4d021c4cf03198e3cc2034c89502be3c9c6878d0d10ba3c0c216840b004e0e240c4819b1de63b7c01c8f31071a39040269265146e04643cb8f3f00d249f46e6438d912a057c1c68ec9052633921c6c89502be3c9c798885d0712066c76f80391a1e3434781842d0816009c02789432542103c79f84871b990e262058409112a057c6878d0d029610f4216852b0a5a217478183891de6131c24c8edf02c6252a1c4c40b081222540af8d0f1a1a052c21e842d0a5a10fc21a8b2a82bf10f4216802702be0e34243838f02be0e342438389216a09f470b94da871310f400a8027186a06041c480f483ff10b42058409029654320afc1ff02be09f49e8848716522c8c85494e705264162594c1ff216a2ca413e93fb0f421d8401b8015004e4c7ca148fc302261e3a1c6c27d27a107fe0ff827d29d907fe594816502be09f49fd87a30fb22cf45a98b4d087a10b400e84350166233447881a1074a0e7c1cc838d0a4a242c47088e911ca157c3418345238a07fc45b854912312d3644a885d16992d4e44a885d0a0a2d360cf88cc967b0054013878f04fa4fec85a80370f421d840899429026e3a3a595ca091261057e85a829302be09f49fd87a1104e3fbc7d6415f965209f49fd879d228600dc93892eb034240b421e815e9653217413e93fb0f42209c1498fef21352c8e14682050a0e3ac258fc5c5120d2c3e0279242919700bc4654b0d912a3c4a3d6c7ab25ce1eb2581c5c314552bde20f8be0912b2bdc854842d002a225257bc903057a2bdc3294af98d5e0ce419e86ad132d2bde00a945c95df00cc46284110b8633f2572d29923ce) (ReplayFast.packedGroup 6 0x8c586815106c6020421f840b003a10d43aa9373080e4ce44a6834c82a310fc205843505ae0b3c1a640e381021a6434a8029002a0e6c12040818102235448180812a96005400e807700f6135426c80e302a21dcc4a58a8482a3020400a801d2a9601dc03d84c3025e136426a890b01c61cc4481875b00da07d423c81b9087a10d42a983550d6e22844518521107e054417e89cf063e27920a8c43d086a154c52a8a77024a25ec46081451b4227a44fa815112a90bf617e84e3091e27c41c28950891f4634a64831f130a27ec4b28151118111e60408015003a552c03b807b099e23c20fbc5310a6e07dc47a41b98372241a1e1c53b11a1008e21f80150046007421a802704b6245431b41b9810206e21cfce7b1d4e3ab496f8e5e86af427c1508f7881030204481434d903618ea040c08112150cae195943283ef102408684b083eb1a1433d89dc810302043988029002a0074013848f0e1e07dc47681f503ce16343b984cd0982461c47888f50a6e143418f88710ae907d647684ed03ee123c3878081087a10b40148015003a10d401381f50ee6461c0fd84cd0982149447888f50aa6143429b908a83eb123c0fb88e9077223b427688c9083e0184040873108f210fc216876b0976131c48388f511e219eca6281f50742228446680d7132223849be839f0466186c30b864c83ef23b4040876f0eda0d8c24786c10e62102c40d80970052005400e8027083e13b403088ff120e461c464835713ae22844558991232e0d341e188d111ba1bac47a853702464e040fb88e5070a23321e1c6210785123e040848f0102135c487875903f613b447641fb8052005400e802703f513b603a841e89af135c48780810eae248448388e90ffe237226bc479086a00744d68251077e243a0fdc8e9230e07ec464448f8eb6243a23cc47904ea552a23cc4790372241a23cc90b0102240c359840b0c8e16dc5424439835225a2121c4f304850efe1eb93b2863f1cd418f43bd832a22e21d9c29710290e3e14694a283fb01ac0fe40738d5a01ca1bbc44d12ad0d9e01b8410869b1cd45da43478082559217bc68d0ec50ae61e682b881031b7404042e985de3492173c03328590b5622f8fb4849313cca9742438cde10e2103c171199d07fe22b8d9683d3079c8ad414788c213b209ac1631475047e220955281e7294c78c40e39216020603480f3010200a400a801d004e241c39f9186810304d426a811f121e02040718147026a27bc00a801d068d038e09a8081028e047c00e8a8d040e038c4ed8381072a27e44ac8a9109aa24ac0f4897f281e15348b98ca281c704d407184d51255038e0ff813500d2047c54684bb14b6081c35682bd02a60204443867b0d46102c07e82430fea1fec8c68855098e292423c80d71122123c29886df094e038c32e85a914f1090e51089ec840f020408f80f3151a0f340a385c5080d07fe0798906826b28bc0798081028e01a409a89ef10b904d60798135132a252c0ff413581e6217403440f3964603cc51784d9099a03cc34880f314da1a14524892b0a1a288406b87fb10aa1304a128a5a81e702040a3811f00d210f42168015086a009c09a82f7040e29dc5a584d9099a24cc260852514a203cc06b85530a1a3f342b59008840f27bc0dcc8ed002a007426c8346826b02041b38147026a047c12482070372047c121424993de090e1b089e4840f0d844c641b984c202040a38029002a1e4416a823c82bf06c480c414ba84a21543fd4147810206e421e842d02961324106852d02be051c338858322e1057e08f890e828f0fb410680270992083c21e820902b20d9c355801d097a04441a08245131623941b08027002a03bc21e815902be25ac48b89411396051c06a893a82bf0ba4013801501de10b404e843d02b2081c42b82430a26247c4ba8a3d069203ec4a983bd02bd090e4ae814711a1081e174894f126e24444a883bd069203ec510815f8d5245320a5c1b9002a009c0a5824307320e4c54c839907f600540af91bd0ca5057e1cc81b9077e009c1c1843d02ba09241fd8029002a007432985e702be081c4a08945129e1a14363850d0dda252445b84d90a922884488420784fa14444ae82e7069a215c1038b15028e27aa1a6cff51dae385c7ff42e789b2215c7ee4249887a10b40ca852a848706e412183950f1d090e0dc824306c20eba121c3810f1d052e0dc8243037210f42168399072614ac0a583bf06ce193c1c7868f12b2284c53c8bad0b42402a121c3610f1d020604088e8837302044748069120e1cfc08f8029002a0074013918700d21cfc124816103ce10f40138209041e0564468890f119206e412188e4837303ec1e6890305d21b1c1de8377037220442989409258a31ac31a88ff049a2372124c15f041a2332121c3cd1315047e08f890b112a01a208fc069023e2cac544873514d9047e3878069087a10b400a8435004e090c12484d909a6133449784c114e60d84526852514be154c4f080f30a6e03f406b83491122402442f8571023d092651a8243826a01a439a824314ca04d42698a2684871b0403487350d4a1a0412484d909a6133449284c106c2290452a824313a5092603487350492288c2648a1a84931b0403487350d4a288c34084d706c212f448e89c7143e090e23c80e385ce167c9f28d2e810301a41ed80810e1e)) (q (ReplayFast.packedGroup 6 0x15bc23a884509d221343ed884310761f240b38509034e34ccab894f08e7f0a2c0c28b4e8e7b33947d5472999ca3dfa276c2ad09d91c5635386a908291bf623393cd13651be608c9342821300cc08446f380224bfa376c44d051e4c5a1c6c38d080e0f2c50a46eb88ce4f2c094d159087d031e08b8129018d1b9e043930881df0584077407f80fe417a188c64506211b7e14291a686230a3437b9374818f4aa41884015802a031a366c015159d1b1e00a91da8a5300542944105802a0412087c015021d01c600a8070849f005412746a5802a457a34fc01524d9152e00a854a85d300541744695802a33a2348c0152ab11a3e00a86cc8d0300549b8467b802a306233bc015250518ae00a9154888f0054315443f802a111a116c015045900ae00a802a80ff01fc4d486208623045c94f8a1485db0cec036938280ff10fc310807f05da0c422e2c4fd2b4e1ea2176c621085a188403f82ed040a00dc14685c50c8a19d42dc8f6d24323d2233ac275051a4fcc2ce926702c20bf2338d09721211716310807f05da081497e81610b8a19ae146827505f9171601b84532a464e442ce866b24924b1c7b98f6d26c23d2217ec03d2b1d0bb601b828d087e0bb432285dd1b3a39dc90c8e5305fa391c2e28ad702c2092a17ec6450bba367473b92191ca600dc8d482ad08d616ac31e870f0e2a39e450094631cfe4064ad187691a3901fe833843f00fe188433882fd085b1c2c216827d1c2d10b66da884511390bf601b8453085a4e4497e9071090e058417e8175133a3f1a338c6711ce10c466118e7a85db10fc17683111cf919c601b842c8cd7423c2468fd28c4301fc77a45b98bba114c44e9521108616a62ce9209247514ee2cc86408a231c94320407f80fe112c4de851083f744f490b407fa0be144401d807f258616a41458dff169e027c0c2842b085e40642dc81fb0a763f122dcc459211a45fc7e6453ba41e1c5c83241978b724db203fd05f0a7616a4288906300fe065c80c45c58f164cec73c4311a58e391a148c2a126ed065e0c2889d108a210c41291432912483c975842f06223f1203fc4eb009e116404281171b0607ec44e937720ca2114421829908ce20944009143105e0a4490785d125d614bca0c8fc5034216ac2508197061216c4320807f2706470a28bc48d0a2d16fe2438549826e0d1a29dc53b0a9116a629d8f688b2324b442145758b4219dc23941fb836207ea2a6d1d7237d152683f8f6920d2417c82e8781128d14ee21f901d0a2200eca2e80028a2310fc73744ed8d5e5502271c28b2819136623384f10af64e8a26bc7bd29b1133e2b094568987209c54d44458e3a2aaa17cc44508620be2247d29f12b511e614382ad08d60b7221fd1e120bd10f62c383c4886b051c41c442d8dd24c32205c81d26465192204c22104810f9606d905e85db08147398e7c85d70bac176877a878b1bfc22495a104fa474c66884410ce90f0e0d8846302da49ba0f9c6e927f507ae44681f303de07ac5c743b98186010458d8159252e078c0818e0287231cdc39d8b8686ab013c22f9287000a49c21a6d32d26890d2e224870b22d5097698a81fe84af005412b825d005507de22981f711390c7e9ed8b72861f0bf40b2899e85fb231c80c42d787fe1de2169c0f5099e03b215cc173061d07ee2b092fa83f3114cad181f7a6321062091d197024507d601989be837311cc3e8939082ab094431d41519cda3a9c73d85f11c9d0426577946e813b443c8438e9f25a6400a040c685078a4f5c3734069830a46f2014c2a1004f00dc92a4023865a0ce4203401d85820f94335401591da008c26984d50102005400e869511f9007615c8903004e01a4040840b003a1cec9df8a7a803b025c0408943005229fa00ac40b002a007420f80771036042447f40299206020420593be804f008c04087651205008e01188e90052005400e8027230e027404081f70e8a06e204ec06901021c0c04e40e38d561be204ec081002a10b4071809f074a0272071c90302aa01a40a880810ebe1d440fa8081072200a400a801d004e461c483890f11ca038c47082d3069507d61d1808082ab008c0fa88e902aa23e20fac0810d1a07dc47c4151810207d437e81f5004605440fd821b1b1a020421e8435128623e448781f901c626cc6ca41f98816102437941f591f201a40118151043607ec0408015004e0ae43a282d701de06e439e802303ea3634040894305fa25945288a9503f10bf621f842d0816102421a82ef128619e4504827112c90b5e03480810d2e07da15cc02311d107e62878fcc83eb1aac3568a0e82a3025c0148027002a00748c381f503ee01a401188e9119a07e4040843d0816102421a86f312861aac4d9890f120e0ee407185911b2a23c4099869f02a107de01188e901021cf44fe890e83eb008c47480810dfa1a3403481558e8a241a0a8c0150812009c491849e8047008c04081510572055448141b98d1a241a0aac0810d961ab4130840b0812025c316867911fe1a3440c4151921e240c040840b02a21a549df415182a2055447c8b23120e008c2e388fc82ab01a4040873905ee241a0a8c0810ece240a071c1f70785008e46a80231206020416b87670ca1008e46a80810816008c04b881b0ece46bc46c8069120e0544071894282a3243ca418739129a055447c402391aa) (ReplayFast.packedGroup 6 0x4f42d0840d0d6f121c6484595817e3c2c05f8f0f08a611cc422882500fe02fc4438e351d9e13ee09e84a487830c542f383c0862b0bc48f088cd017e0c5475c44a5861206349e380f1004a121c7f5881c862b043403f80bf19e6441a086c0bf1e22043403f84a509f602fc9b39369062913ee10280bf26ce4da40238e3d267214f471d44a5a58e0f0600180bf1d71043608688c8862b011c02792451c5d0436086807f26d20f042528315017e4b7475c44a5827a46940239366878302fc9638e2e862b02fc9638eba856b178427d410da3c2179c178807f017e0ad4282810d062a493410286b71e7a340ca7c85af0ca21cc42c586ff16d22df42528b7f00ae08d401f813d14d601dc568826f11dd0c5605f84531c7e38ec2d7896f26da12841e0410d856a01fc05f8315040a1adc08685af0e2619442ca8f448e2702fc22986ff1a16015c11a803f0bce0bc409e8e2b00ee3b7413793d911de121c4e684372639043629884490a0a179c03f8b7916861944398858b0dfe2da45be84a516fe14dc5358b5d15a2043425a84b109e64a22252d20b0eb61d5c5928b3307d22dea18ac0bf1c7e4db42c49367108a000441288a5081d0ad603f80bf056a23349268f0c856b179c178807f017e233401f820500ae08d435b82b51e6e33fc2d794f90ca204f42c6807716d209bc9b688ef10862b444178539248d0ad603f86b7040a015c01f8561056a19445b58b79168a131c09e84d309762d4403b8aa117022d7c2e084a516e60c541198b18856b158435b85e705e2015c11a8205007e02fc09e858d00ee2da413785af1a1623bc0588dbd05691ade01f82931959095e12b8914853f0a7c38986288507173435b835105060b32466c0bf1c69232605f8f108c47188c71a48c79c7e0814763480d901a4baa311c2051d7114f644e8843105e212c44784530b5e174c9b392470c4614f487548b788a61eac4188845266122ae2c6932090e316349da483f826e0ffc0c6858d04352066321943a900b161c992476b8ed63e8a3f4c7e9100916562b385948feb0af40a989b68f1f0a349d3478ba2863aaa38bc589167d1a9e05e81fa8b2b16245b5441d80063b12055c467009e450c41780ab25d60a640d0863b083a46721afc1a123810aae13f92f0817f02fc3fa81f9830e112ca44400b8d4e0214018926b05d6002c08d859512ed02fe41081f9017e1e2c178883f00c2206414393ad0f1e081413a88711c3201fc9af8fa1085610bc218804f254200e49b391210e2e10442ce94b50626296411d8599234a0d7c09782ab2565206641f878b03f220646b18848911b11349ae484980063e8240cc1f9009e2064424936721cd212696e90c4903320fc05f8819199a01fc22681f90d3e013c95090c0907f1e2c0fc917d23c23a9a40cc78b03f2430a3c7c17923c91e2e44681f9919a07e439f80be83f307e4466882108a602fc0a28a29103201fc99382071086450c417878b0f1e3d5a3c5c8212af651fc7f0925f089a05143c5869f1fbd206605f88cd199a07e44108765913a211441284aba41e3f820fcc8cd00c2208422985cb00fe15bc05f820727ba00046a681f9086216ac3b2889d10864d9c8a185e7104255ec9b5829909551c262f18708902b45f400147f5940e02fa3b2c8ab1ca91d8e38086508d871f2c424889c8b2315bc03f4509832246f220cc59128a902fe05f85cb083220fc28445ad8bba17942338617087e0e8c38384f916aa0902284c0bf1029106640c807e817f172c03f882108a64c9c6638e0d017e106445588210ec510661438453264e210c41791430ade010c41080a5009e4a842f8947f0fea3ef4728846723ca4d7c0b084310a1102fe22985cb00fe4c9c7068cc71042231c46480bf083222da05fc5cb00fe231c2299327108a2094663856f104202fc9b38001082216744668a291e8e1d947ab40bf8b96208403f8cc708a64c9c70688c7119221343ed8843105e450c42287c910c615bc4668a291e8e345468887f51eae13ac0b386e72aea1d9428c859d0d8635aca908f5b0002001468d81f7082e4a3405f85ad22a123362e5882100fe114c9938e0d0ec5232672b8a291e99231e6638821118317c47d948b9a2fe3f72446c45322fe223245bc8211f6522ae5148f4a89573f7c2558fe2914729648fb4895a2fa430a446c8211fb9221e261920e83f7013c0fd4871a0164eb472d485d87f6376242bc48d2721125624a8dc290ab05e491f45119046483a155d12722420aac288483f94523dea40cc45308e6210c8a18d3d204920568f08e868fff000c72547fb800639222f2c4670bc913ee27d843e8feb3d6469e8fc08cef0a4ca4845e9892619da284c275108621348a187db228e0a6416c83db0406044c8d2801b00b2016c52c823911e6335432042598036016412c82388833114c9938843105e211441287c910c615bc0b3951909d61b9caba85090a3217542eb85e9082200040028419082e513435381a322a1179627d85e5087d1f8694b83408fa30614abb478fa4be3d2c0bf8f5c8f173f8c0bf902a8edf00cc6dd476da8c63b8a3b5c2051d511d96431925f02c21b9c27585d10a321b741bb47639d0e331c72a433f867e0ce40ed89b88ebf3b944e88ed08eab1d547a047598af6526a1d9c4870b3a0eca3aac0db00051d469a98524892f1c1424b450988a6))) (q (q (ReplayFast.packedGroup 6 0x1244a1c400f828e013c0078007001602fc229814f03061d7495081a1034a3bb48bf89d11db1060e9508f3a829f051c233800709e21d620a3c0bf1d72051c10280bf08a622747068e34828f02fc75c8003001f002c007804f254202fc786800b03ce003c05280070892045c27884670d2a1a7c475833f018f1a5400f846709e2177422481090b4a37342bd84b514ea24c2007c00b03ce001c00780bf008a031c0918f0d028e3adc0ee81a7158e145420f4147800e112435284f50e16066c1498309075e0ec41e3837e8247112427b818313a21a94081d29703c6040c8bd40c7889213c434a86a5003e005c063400f817e002c003800f08a611cc42287c91e1a048c76792cf1dc5048e22484f70d4a3ae2086d45902130a4cac2400f889213c434a86a5003e005c00780c7804224043218ec90ae615ec8c34007817e3c2c003804f001602fc2f887ef254206840638f0d25ea3b8a063c0bf110e3b3a05dc0db118d001e00380bf1e15016639188b2800f002c00384531c1a517a003c0bf1c6a02fc75c80bf1e16001c02c800b040e002c2299327108620bc42287c910c615bc01f8531017e031c09b876d2aea121c1f580bb289a068c0b384eb0a32053c4d788111e22216c4489246818f02fc76740598016114c993884510c6001c05f8059040e15bc10281e71d9e04dc20e8cf30eda0a4c18495752706121c0639427292d001e05f8f0d0016535c00380bf1c6a3ae402cc5e719c9001e05f80071e1500261498818800f02fc31180bf000e3c3c42687db0016079c05f8f051d7238d496f8ecf026e002478980592ae245ec4c34059834e0432004c0bf001638d496f8ecf00ae11ac67985dd09d2210c41d882f0ad2079c08b84530c861c7c02c800903ee105c2d584a10c6e1c3c2a281a1021216c4263928b151d002605f800b25be3b3c09b8843105e15a40f3811708a60004004877d063a121c0918109094212ec25e88750829048e42287c9289a04368bd8ee28213015c2358cf30342069c2d880b91dc627cc95440598c86002c2b48b6a800f002c2b48477017e001c29e8f10800f002c0f380070b1e002c0f380bf00b2002c2b4865116d5001e00581e7017e001c02cc8c701b63ae2006c5a309161032003c0bf1e161cc405f8843105e212c3c1888f0fe62114005856908a63c447828cf119da16bc9b39247053e0004003805300a2128c9db81470bb21df4245865911261fac40488a104ca0a0a005c00d00fe1d5c2c4800b021a02fc3418f0c801b002c084810d00fe02fc75c93071e19002e0918059009a01fc05f800d116e22744218847228620bc3b0914725d6485c297824d034206cc0da8ee313a2002c9d2400d817e3ae4086807f021245cc00c8123001a1b9450e81a100ba11ac4208d87016a162415e8153017e33cc7718d3b1d9e04b405e840104361b0c3624123817e048c0f28eb8824701640268315021a042415e861b017e114c04288b710c6048c4008f0b19e233b413585d50bae1584a2a85951096210c40b86e3107a450c417937719fa4baca0c824d036a150415187470aa21fb2135c10d0212191c02c88b7010a013403f80bf1e1651549db8843108e17448a1882f0ec248ec8a392eb242e14bc21b824d034206cc0da8ee32a0a4704005c0bb00163b3a0f2c109057a054c086807f017e02d467982852609016605f807f021a04243898059062a0af40a984530b12079401f827523ee0064372826b08e6210c8a1882f25d650640d084a114e2467468183f084d708148bf8eb483cb02fc03f810d02121c4c02c8e3b0d06173a091c533282e210c8a1882f25d614fca0c40598a621c4c08482bd021a01fc2c4875b014a013c466803f04ea04f48fb805903ca1a9c2b3877f26ee2b9c54e8843048e0d4c417826b2832048c3f141e58c8e320443891a102fa0792299c5350a6620323adc07f0e260c5408480bf08a6233401f820504ea47dc8bf80190dca3ad2353c07f021200fc13a813d00ee0af40a980bf1a1e0fc43ae81a114e1173e71793071c75165605f8f12862b478418a810d00fe02fc2ca85cf0d4e3cec23384f10afe526a353c109017e173c71e827500fe00fc6838595062a0af40a98589027a47dc00c83f10dca086c76d816102fa1a9c77745cf8b2a0424086807f017e173c22494050512347c32285890eb603cc37e8d028eb7390471d82c30d29173e08681090b2a1124901859d062a01fc05f933b081a10442438039089250149018a4b0b4a169c2c485cf01e604f407145cf996e225c71843c18c8a09d49804109821a01fc05f8757078204242c485cf1e361a0e23384f12935173e084875b0eae0f0405f804f08a62274421914325d6485c0d0917f0ebd04261e0810900fe1d5c2c4810d07821d6c44e884322864bac0d0882f283212848ce80bf11a204f4786889d108620bca0c914325d6212c3c18845104a013c9bb8085017e114c29f88010bae17542c486a9094214148bf85a1081a121c26f86b30b9e0afc2ba86dd0d0638ac66f883891a338ec20f8539167d1d6e05f8f0f113a210c03f87570b120f0402780bf22861d6c90b8d4f1dc522969ec8ce28e0b1624715883309321bfc382830705f6137a3adc10d00fe02fc8a1882f25d650640d084a1233a3c323abd1e10e2702fc78580bf0b2a01fc2298473108a20949078e351d9e) (ReplayFast.packedGroup 6 0xe472c41478072051a0f1ccf90d2232d466941b3800e06cc0f18e3719ea3a7a0f1d107292a33ea0d9c007036638dc72c8e9f1cea010c9078d6b00d220a47518e6722c215c444141b3800e051c0f281b303c615c45148f2d10323cc20f1c31302e2015c01f846b03c610bc5148f2d1032483c96f851d0df63cc441588291e561b7477483e30fe61f6430881d5040635240898299077e0b2c4ef855d04c212ec03e41e594523be20d9c14702e207940f18a2919f606cc9918227007e11ac2188a291e5a17fc37d88a91dd2005494541e58ae215940f2935d1e5a359c79841e588d610c45148f2d1e623cac2ff84448367051c0b881b303c74d7479686630d4906ce0a3846b086228a479685ff241e1bec555882922c247cc7748f2b03aa06cc39180cb0f5106ce514819f23023cc41f18431028e015c01f846b1e5a067c2d385a50bfe182490781d5155620ac6a4872f0e1e1c8c41e82af25661d2c33c80cb00fa1acc65985c5098e05a20a3ca291da903462f08930801f4f2c16e4007a3c206cc96380070366029400780a7028e114c4e180d08367001c0288453001e06cc003850700a23a2a0d9c03704ca078a007c00f028f47840f281b3028d06de417852f0b56450c97581a1228e0a642ee8645247618e421b92090f6a1ab436580cb02b106ce0038ad7243201441268e54828f47840f291e1000e48640d9850700a2051c13581b7049a397a135c007243201441268e42836f001c22981b3028e06dc13e805102da398c0b0887d00fe06fc0858853083e0a942de8b4304d651540038845104a512c2d78051049a3982135c007243201441268e5c84cb0aac3ff41e38006393a0d9c1e30bce01440038453006e000c15587ff1f1248640d9824d1e99078e0a38161000e00dc0f1824d10920a4c261824a849b001c01b816100a2114c43e816d036e01fc13e824b105a1e6c6068e6303ef04cc8bd41e383c647840f2c0511d0d078e00380512432478472a41b7a7a2143c3cc41b3913e001a0d1c2750805053e184818d278d014602889a9000d014e0ca83ed0429014600380511846002e028800b0c36193401f800708a64d9c00092f104fa014a028c14f000e00dc0b0805108a64e44a9184870b3a104a029ccad29f10146007814f0016014401f861b000e00d422992f104fa32b49b380470b5e05bc03f93d901aa2d0c8fb8075153d01460a7800b000e020c229936726da4b1c0238001108a210c412882f248e1c540d1807f00a23d4c6a3933927220d9c80486870b3e10d2028c0070346001c0b6845326da210c4178715248e212c3c1888f0fe62114412936700024bc40288053258e16bc041805527220d9c006850b0912167c40085db22a221a444987cf0fca0a0414f81b70f26187c13282cb06a217320d1c1731fb9053e005800726ce4db400093148017002c0038205014e003c0a3814f0346058433541a384ea00fc00381a300fe47dc00d8275007e25c400341a382e605bc806414f829e177414486452941053e0038645078201fc0b9816f029e0a2401b85b8829f0584144820504ea0bf47a94147a5fa001a091cdc713590366883866501b103fe0c6881d061204c49a740d9a20e11ac352924d0cd24b9428140bf9f1248647a6400b801602fc00780d1800e2b5c0b0804f006e114c56d889d2616121c4c7936b03ee2114421827d09420a642d588252286092c97581a101a201fc93a8653219a467431c88df1d12018c7f040d1800e2274422879f130502fe005800f017d02ee2ee84490c56048a007c42d000d002e005807f001e02ec0038ad702c200dc229889d2616211413e882504961d9486140bb8176001c44e8845104a431490c8146817702ec850800715ae48640b0803708a6548c9c8859d090e104c7eb40bb800e015456b8161006e013c041845315b62274985898f26d6548c0fb88451096210c13e82bf05821aa414e824d0b3e1704412883d228616e4975864301fe02ec1258fdd01aa034406c877b06b225da05dd2190a1e144c3a684fb1fc9002e003887d0016430a007c2f1001e01fc05d873d000e00dc229814f1f46486444e930b1eb24bf4422827d1391053e01f800708a6015c8fb823504de053c70e930b11de548c13e80b30b3a48243b19534829f001c90c889d108a20940a3c4fb1fc502ee17880ba817f000c7bf40bb8176001c01b8453113a4e4442284870f3e3dec9c792191e9646ec7ae40bb800e441c23592e5113a21143cf8d65271e36e2007c007001621f4424400b800e2274422879f121a2094a25887d06ce4e34243859d1fba0584209400783464b1c05f8eb9000e179c007800b03ce02fc0a74007801e02fc00581e7028e001c06d80bb224a3cf2003c00f017e002c0f38755000e078c28a81b283c7003c003800b017e107c5a286510b0e2cfc2b491e11c7506ce0d181b308a6001c007800b03ce045c05f81e30dfe0a4c084831b0bc2177c98e8487114a24c20f1c651036b1c2c2fc41b38b3a22020d1c00f1191060e2248de6828f051c05f800f0016114c0c18ec706e24f720c1c5e703ce053e22992e30176000a0a3c0bf0a62003c00385050016079c08b8453028e3b14763936d26ce210c028882f248e053c00095212722168c28f414f88924f64243870b256d051e2bd84f101161d542348449092e26cc21f92410486)) (q (ReplayFast.packedGroup 6 0xfc233868109e202ec00b833f018e01e2097c04d00d2001c34884490d4a13d427985dd021236cca2c40e788921c2c0c183790c1d02ee278857b256e04bc25c85551432154a026c0070bba0abc748804d20de039c98f8fe900d2112434090dd017640c4a1081651add013600382af1d22107c034858904ca3fa4026827d1a3e07b4158d38d1a9e018a0f6c7a50f421e0c3b08827229e4ff4a2583670226121c2e18422809b01349fd81ed27a243b43ce84870226035441784dd24ce12842e1841a855f001c74280691f16486c3cb82ab84fa3082151cd451a8619e2132c589093238ac41981330dfe0d8420f84e4849b0a4c0a780251a55074e0e6889a83331794375410b87c615c410040f78a72506204ec03b0a1101a603481d280fb34749a4901880d302740cc806900fa093420f810b006e1914003828d031a2f2c07b816d0546399a07bc645031a2f2c14685dd01864cfca8482ab1046512c1b3850f0a2616746348c7b2412099407b42aba28648ec975843706bd093603e8069033202741e0810b8c8a1774146824d228648ec975843708ce48240d0859d255e499c0859592849b00dc3ce882327623474a2582e5203101f603e841f033206de3228b448217013c003927b1a7a411203ec0690332027400393ad00fa0f0477c407d800e4eb4027845f04ea19ac9f981810b3a3ba469e92870f5600149764069821601a40cc809d00fa107c1468645009e001c90c8e5915ca05840b68fb9036e1e5441189a728960d9c130850f0b3a08ec9e089a118d1042e0348199013a0f0403ec645051a17740039219182e4e3493385a90f3901a60cc807d02a60274155810b1a0a01a2085c28d0c8a17740038ed500721234126842b08ce1ed41c78f2b0dba2ac47984069851a19142ee8007055e0224226804324be01a41889205116205842ce85a70b4a1b74375810b2002396421c8fca855f3b5471b92cb1df10aae322804f0bba001c9d68ed50072483c246824d104620a421b8467228620bc8b08f2b228e4baca0c852f09d247cc90b8539053206842d58ef91dd24e6431c8c8102c2237c0ad429f834a15320e7c007213d0666003807d213d02760e785e7013a01f414f828d000e0c2433a82832352393401b804d03320aac7b5429f82a6001c7c38037000e0c24149829f1d2201340cc906f05570634151cc0d0f3620b41254199806e05cc9d888af24ce06643d0429f800e374c883906f02e622bc93384870b3a075609b829c839f179c04e800724323f6a03ec007216e01f48be820305260a7c20f8af503aa073a14fc00724323f6c09b917b20464e3c1aa87a120c2209c252410b800e093408584671a81074e00390b680fb001c85b80071ef2179c04e81d3054601f42ee846b27961a4488385e7013a001c14f859d00110a8e2f3809d00fa001c15181d383aa074a151d0bf0bba11ac9e58691220e0a8c2b890608547015c151906102e652643d287a30fe61f64155429d85260a72155c3e305924a5410042a384fa1ba40b99219053e22bc7ed859d090e04dc14ec30922cd01f603e81d30bce02740eac0071d0a42dc7c592190f2e3f6c41281330949074e2f3809d083e0a4c57a81cf800e1ba474290b71f624ec203ec00700fa025c7bc8db3220d01f615185e7013a001c03e8f7905260c4c321805708d61a94045803f012e17740ea829d055e02e49f48641039e074a0eac5dd0c2e1c1c235808b0d1e190c35280970d3e13e40ea8d4927d2075a0eac097000e0ac48c1928f03aa384433c407d8546179c04e80071ef2190c2ee860700fa015c21582af1359074e2cc85bb04ae34ac3638dd4839f073c0e9831305562162157c313012e001c15890bf03aa36ccaab92b322f501f6215809700fa35249f381d783b2075c189929f05574a2ca9c407d812e001c158863500fa42fc0eac3131b66418481192b3216e48647ed85710cae0c24243916680fb015c01f842f085607544ef855d136226e425d84ad251601f2151c5e7013a001c2ff859d012e0a8c09e80d91f2e48649338f5102da45ec7b142a38b3a0a7e1b3882d0f4e07cc9d890b6853b11ac31a89ac84cb1d4c9b9424da47614420f2cded0c7506ce1358ee0813b02740038f78813b0a7c04e8da50405051e20f8ae0826b09dc1138528813b02743768202813b0274101844d0bba0a5c6b5935d083e010c92f813506ee30bc38383a30476090435e8599186617046184135889a0a5c9ae8cb519ea35ac35284e70bba001c6a6814704ca436c6fe8fff2106444c82181e302320f8c09a910c828f001c0d9814703c9042e246939f241d027604e824d053a37fc085429d84fa0a7414fc00721750a768d482838b32102a126c09d049a3dfc04e8da5013a3ae4126c00304fa080c2268041013d080e0038f0883c71a943668a92813b09f40f18007013a3e6c8be810b800e3afa04ec007040a042c7028e07016a4c1404e410b840a001c08586ed1c6e357477c41e383c60134003824d1f2e3d441018f8684d70cd447988a8849b013400388150499099600382651fd24b4c8374265a4be058402680070066298413291fd0f2e1674246886306ee2a0c7e5426580664744530424d9e2e3b547948203891a47f20f1c00703c5079674e8a291e51078e13e8e852176223478441b3a1be3a444468f16828f001c0f181b3028e) (q (ReplayFast.packedGroup 6 0xdbc066858f041e0fb409583432399186657e8aff0e662c020a0c03f293a0bec30c81412471188e479862289c3016c5e4862288ff19e423f847b09c1188e2ee842b0bfe079230fd0d11e2a434c1af906c8123157c0488001063a3c740318ff289071b6424186788bd743dc79382c91f29175e555863908d60aca2e7d0d11e2a0b247c245c5a6460b421e1d0f721fe3c9c1af908081230f0ca90803901223b4a2ded0ff1e4e496c7fe45bb8902043a26dc5dd085617fc55540b7816e45f42ee81090b4e169405b841f089201b402685e709b623ac2a986ad22da111c5a245538b720d84327808089b7169c2d28449086b1a946d5916c816f107c05b42a79e42159c78e40b78aa60a9c05b8293037b184431694f6816f06f42a985dd054e0ddc036804d0b720a4c2ee9535016e0d8c1ad823a816f02dc281840709b610d22dcc48b09f743dc7938e9b215252347ca40b9879a1ab423586110c6a02e44ad836314b106f62a985e7037a0a4c026806d054e13ec2a985dd2a6a16a42d58b470b8e051a2d5c35d0a0516568c18c1287c312c41f04553854e01b42a982930b29154e153806d05261774a9a85528b53179c040cb4916262d2c59686c10e6e02022cac3610a3208ec32e87fd0e55154e1b0851904761aec28144fb98e2315427d873718e50a9e026859d09f60a9c20f88510bfe154c475848b0ae317bc223448b89162d222a9c2a7083e179c2a981bd91be06f40f3851c8aa701342ce84fb054e0e4227dd0f721fe3a6c55e9104868733dc6f08de5081637aa153c2a70c02169c17d83430c9e0d8420f85e716922cb4589851d07521a140f388df0ff22d2a153c2930b4e193c1b085dd0f6a2aac46f83a880db01342ee8645051250143da8611089a11249e5859d0b4e09ac555872b11be19bc27d803f04ea03cc2c7813b0a5e154c132806d0c75099614482a704c901b62d285990b7608e419d806d0962137c14191d48aa705a487b90ff1e4e102c882452f86c2193c1d444fb851219143da85dd0c222aaca028449083e237c27d83fb0a3b163c09d8b3e89f70b8c11983a8821f043c258440b806e529a1f4c9730ffa0d8c89982d086172b8c12d41bd963a2cb45a483e9168d056e00482930bba08ec33b922b06c20e5c1c0839506ee0c6c0ae82711761056633c830b0e0e1a82046c03f05265554046817b02b20c2c112814905d20dec0e0815a82b305ec01f82932aaa09041d883a7004a1c1c1bd8159037a4a2a1b7c4fb2172158c85b413b881614742978c75210904ae13b830307ee04ec1b7406b825601ac9c191408aa317749e586110e0e19522a6c4f914b914fe1b180688a7b2cc4a888b668a7300cc01c80371c6114d61b185028a47148c48442c5858a0afc582449b89362baa272c20b147e1392299ca870bd634a43a28b888a5f15ac2b190828a3f2d2459f8743165914762b990970ace422a1e1cac100c6542c01b90011f720f0c7ff451986c21af411d44c389862bf21b9cb09165e2bec1b98b208a27540c77980631f8514462b08f3e8a1f2d9c284cb6d0b822da2281c7fd065609ec89982510c8113ee2b694fe882b1054a81895d1de6496c7e143d389f62daa0e7c3fb07520f4c36b81ce89f72e1439a8b82839f0fec0e7440b881642fa0f0c8d703c2234c15f88da89cb52744824415882a10b226ec0112b0105563fe836302a9133e59a8b810e762e12265cb8317021d0459a449b89362bb2261caf30e822bfa25ec03710cd129623f847b09bd126e56e83e915bd0e4659d839116722cda24ac03711f5122e5a38733169511de24d80f0888b22d462d8c9d0e6e316221cc7fd063f0c7c5744435816a481a12dc25b056618f20aac32b02aa09ea1eac3d907aa18f20aad13302a910b6798911324b6401a211d25b155d05660a48158883b1c742c2877688372edc58b8bee882b499c20a441788aa133a20acf3f1e722af4720440b926a19c2201c0791ef11006019871a87d70f649b943bf80c63f6a1d5c459009200bc15c8561243211c4a1b88430f1651c21c7c7691ab10e26017946686f3012415c437183621584997435f8de24ec21acc69d01650d5641395311e190d4622485dd0e160b2218ac5730ad24412188cde50be235b217ed2191fb10b968dc88650a2d0b767cb881f1ea10b2601b84590592546ca9042cb82ea07ea164c03728cd0abe4798638854743541d58fe6853f115422c8f8e84cb09d401f82590711080e14985dd0012190c3808aab07620ea438c936e83f7158c0f9c4e9272d07b609e939c839f54ccaa4415fa33e03240154069852654e2026c04d0c8a17746ce8068815702ac3ce93fa825f117c027829e8157117c055400583f624b4002920c809b45f402640c782660932026c04d040502ee14b94a080f306a40af404d809a01a403c80bb007e04f409785891a9e031a097c18f0dca125438240c780d201e42c48449000e17740ca870b021232fc29585a50b4e121c24884f50546018c45740bb80f254a40344079800e418405d812f009a01a42ee803f000e042428a859d018e3a5c0c18d4f099601e47ed804714863de2063c037000e031c027927114863ee2063c0072a16499a05dc12f000e01a40e780bb03e642147b584d90f3902ee097804d00d2001c22480bb0d3e42e205dc03701763e64938904481771c2c2ee8449012e) (ReplayFast.packedGroup 6 0x185a163c03f04ae501c4cb422f8bba02d4322801308ce01ec00e803f15f201341bb84490c0e0c4c52c8077093608ae39292b2816b17e403dc01d0026013403d831100ae55cc045803f08ce17749e58aab0e46516409a80b5058d01ee02685dd00f617fc8be810709ca17aa03dc01d0026119c2ee93cb155609ac3919459045e004c2d285a705da01342ee807b0c1a08ac0cc407b8026119c2ee93cb15561c8ca2c85a50b4e0bb403d801d009a4dd422482c9066a132c1e1433586c2133426e8cb285934dd4224849308ce17749e5859d009a03cc03685bd06c2132a03dc013009a01ec16483118bfe36ac0f1407b809a177416485ff22fa17ac083807b293a08cc46787f719c10bfe6f083111b1101ee16485ff003a00fc083801700f5041e2d385a50026119c02685dd087e179427c81070a990b2600e801308ce17749e58aab04d61c8ca2c82c9045f08bc09a843326e90bb62ee8089089a0662164c01308ce177413593cb003a00fc6db42af84ee09bc94592ef233e450425780c9022108ae10585ea803b107c009801d01161a5402685dd055e0ddc164864504560f0c596861f07c60b1603f907884570b2432282ed0ffa0abc009801d058a181c11585a90d4a072c04584670bba1ab431a854b0a9e0dac4ad42c58026072c32287fd08ce177418d9215058a16ac1ae863512b50b1618d938507ba18d416242ed85920abc009801d0526119c11d8a5906c216544d642c9855e17e2162c58323e90abe009801d01161a54026859d168a17fc101c1e3199237846f28df7006615b418e408186fe338200ec41f0bba080c5a2815f06ee2d0400e829315e9007600988eb0d2a2d24596864508ce01342ee85e7055e020400e863503ce2c1c160861e855f0d842d58b470c6a1d0458382c1215100765968b1301020d1431a8b07076a00720afd17d0bfe169c2d28645002601342f3815e8407004c233804d0bba067c1bb8b45028e2cb45a488eb03f6181c2f5843f0a3e1cdc2a38b4a83f72d0411d83610b8e2d1a0cfc013009a179c2d285a7168a19142ff917d02bf154c03988eb088d004e149801282b734dc9564091866a0f341e482ae80db4e0c311401380da190c30893ef086617743da93cb04d6136c38c9459012204d401f801307f2467c03b814185da4aca09ac03f04ee089c0af928a802701b432185dd0f6a4f2c30893ef09b61c64a2c826b089a551c68f813500260bcc0a084bb09821de20a0d22d090a032c0cf89888027024403686430bba1ed49e5861104d600fc03d8013233d04d6048803f00da190c2ee87b5279618449f784db0e3209ac22684330b3a347c0269107040608a4181919f0056032c06681611311033693380b79e423c7478f8ebd08323b9a048c06d0c862142036c09100da0a5405b844926b901b61498091089201342ee86170b4a169c21a80910892177430b9375009a17ac09a896d019a157c2918571009a01b404881350bba112430b80cd0abe16946a7815b028207744b985250a5612441c284b10db62b646f58930819b0244224804d00da177430b85eb026a4dd44b680cd0b1205040fd8635088e27bc0f041fb889217740fd82ff087d05062d385a5009a13d4279814083f711242ee86170b3a0134245947d02c2499c78340cd91ee15c406641358bba013404884490c2e17ac2d385a526ea04d405b415b8b4e1694224804d032a32fc295847b09ea05068b6959b19ee0d446f0413582820e44356916d1176111a083d59b19ee0b246f04091a2fa0a4c04880b7007e01342ee861129fa0c4ca9a813500ae26b469380b3230618d46d591070b1e04ec1e192b300ee09dc168928b0a52111408382250a3208fc6b0413581221774a9a8611016e01b4026813511be18b40fd82c50b1e04ec168815a858b237c0fd84a70cba14641e686ad06360acc104928b01fe2aec1b782c5072a0ebe2418ab6858b0ebc106850e83f733841b081fb0b1e04ec45f83c283f70acc07f83ad02c20a7c7908f1f03f63b4a14fd38d0f3e42ac422829f08e5082601f88a2826b01342ee9535062653f401f8135058a11441b0822515f208241b094fd05660fb407f839505d252ec241c48309873c7c769816b1dcd04d602681350b1e04ec1e18b2f16e21cdc5b74135809a0c4c01f82b3026a0e4224dc03f047629641b091f707220f0a241c0631fb10a8e8688f150546434a228c5dd0482253429d42c58bba48ac52c825715aa1902159d0f721fe3c9c882856109d2458c07f8ffc826b1774a9a83610482166432082b3079e3382048c293016e00fc048808b08d6015c05a89ad1a4e02cc16286ad256604d403b42c5816e02442d3804d09b603640a082098b1e04ec06683c28123169c05b806d009a177404886ad11be14bc16285ef079a07f431182b326ea17ac22381e10a4627bc119820883fb00fc19d832904de4e0c0fe91cc858b01342d388df0a5e17742f3845126ea17ac2e7863509860dbc45f858f19c2079c11982c50935114602685a5007e17fc2708623099609bc8fb83c28123013403685a70b4a167405b85dd09b617ac0a083910c56089c119809106de03342c78209841a0eba048c5eb0c5609bc13b8619072200fc1e38407070a52ec1a1848b0682467c03580150c7a082425d81110b62007c241809108a210fa31ec5230d8e084a315c391007e))))) (q (q (q (ReplayFast.packedGroup 6 0x309207fc5e7009a0dd4004806d122614cc1f58216816f179c026837500121bdc383806d020a048401f8013270a090401280210256163c07f813d016e10dcab184bb098e0cd40ad40b78bba01342f38375001201b408280b50c060484095858f002600fc120859904420084012938515f210fc046813511be02da09ac04d0bba0b1c32083cf016f0e9c0b0829f016d04ae02685e706ea00240368105016a048401f8013048216641108021122604ac09d83c30a1214f2095c5e7009a0dd400486f70e0e180c082806d1226004c159812b0c6614ca095c5e7009a0dd42ee8af9087e19e409e84a48243244c130841f0ffa4dcc5a38b2d16961cec87b8e9b1f2a043e0199470816b041403680130bba4824309843310a200fc137810900da089402685e706ea0024009810510a209bc01f89130bba1c1c1d1830903ca206c339810f093e02d42c782b3027a133c1f58210816b214405a8913027a137a084d2090bba09042cc81e4820b01b413a80c5883e06da036d17d0026179c026837500120314302823b06c201b42ee8109020a0f0c2c7813b0c3e14cc57d8b2f0c6a303a082c5e7009a0dd400480c50c0a004c10480cd883e07ec57040cba6e60f641eb8a14818b004c2f3804d06ea0024428831f00f700fc1b0893f250a0db403b4071807e1774904861324562964219831304ae0792036c64505120b8a009c5e7009a0dd400485dd0b4a169c2fe86090026119c0cc808b00da4c8c31d825103ca09d420f8a2c80db179c02683750012182c2ee85fd0c1216942d3801303320bb42ce80210e16519416185bc8027004c2f3804d06ea04140044013809a179c1ba80090bfa1824074806d22fa01ec113859d0bba1c2c37b8343022209ac21d80c500e254240a78012818b179c1ba859d0686516406580c50027004c06641118bfa17749b9810708762aaa083c13528b101ee2f3804d06ea002403d81058bfa1c2c079c58f016b04ec5b5407b8bba179c0268375001217f403d80b500da1824074813d0c16169c2d2859d0bce0dd438586f7292a04ac45e8013068603340bd8149019651a4a84815d06820e2c9c140cd819a130c0318037063a3fca074c5dd08d61a940d98aaa816b24fc3498329064e4dcc2eb407b8bce01341ba80090bfa182ca2d806c80eb37846f58d8919ee00dc6dd406d8bce01341ba8009003b107c55240138b7a0a9c009842321dd004e2b6856721f100262ee801308ce0074321871d1556002200ec5dd003a01b4164401d80da501403a801d002601ec02b924d03c655cc196840680f701b4a028075003a004c233804d0bba01ec300917d020e17ac57c80b5134a17140f040b58b4e16942ee820b00b3119c1379323129a01643208725055d01ee2ee82930c2901b603a801d002601b403d80b50193015c9269573017314fc20340b580da01ec2178075003a004c2fc8607017202d429f8407079603a425d889a816b10bc2338583136a074c10492ef016902e60098467003a01d401f806d0bf2181c217807b0172013422684490bba03241e1853f283e101c3c882d1078e0f2c2288283072a52ec3678270819301b403a80130bf2181c188941e817300fc23386ab06c2193c330865d0cbe0a4c2a8812108a227bc39292ef0b0602d6a66928a80db10cc03a803f003a004c26d860d0d5a1c943919459026a02d405c806d00ae4934203836500ed02e609a803f04520d6c08291cc816b10cc00984db0e4a1ab403a872328b204d400e85a70c9e17fc30685a50b3a1124226803f08ce14c402685dd040a03cc132863b0b3223cc5e482570472041419d8245019611f424080c507020e540ed82710b7a2fbc35186b517ae2f045e88bab172203f4448892910bd01ee32282890c2101d600985dd00ea01ec164808b0d2a01342ce820280f701d42ee82c9083e067a03ac01d0026119c2ee8075016a0d8c03d86450bfe181c1f48503039602e205ac075085e007400988510c8a17fc303823b14b20d6cab984070396160c05c91f480eb107c00e801308ce01342ee861b00ea0d8c03d864502be181c1f487fd065609ec2818b49168244cc122821f04a21c8c5a18b070b2616cc2e08879168e203c1b0919104822c74008950706fd01ee2ee815505120b3c13692330c2101d620f844d009a2144322815f0c0e08ec1b081bd0b710076009801d0c864a8a00ec01300ea007405a85dd00f6013406482c9085e36ac137827700ae55cc233928b091e4a7c25686350ab903262ee807b0592013400e801300ea177403d8377016a022c34a80572ae6181c06486ad0935032618992b32456015c0eb8069268e0d0203ac5dd00f601d416440818b060d1203ac01d045e08ac037807504de09dc02685dd00f60ddc05a803f0026119c219842f0892181c1a883c306ba0e4435687250c5a1c8c1a0928f095a02042aa8111098e03240ac40818d8e0744112808086bb0d8426684c109a6459c6b0855486a3160c4da8345a5de0862115c5dd00f608ac16443359bca33dc90c8d3e855f0abc33c422b816a181c224801d045e09bc13b804d0bba01ec1bb801306220f0c11583910d5a1c94959919f24fd08ae00e822f04de02d432285dd00f600fc00984670d560d84670824129721664ab1822b0c810c462178467027a160c4da81d310f612b4945422f80f6177411782c98526) (ReplayFast.packedGroup 6 0x24fa048cf2f011b444490c90048103108460a953d22c63662035c06b16160a847c1406b9b8a3d148968faf225238b41d58eb280a342d400390be802b295c11a400b8526551c00a809119ea0a4c308859d0bce02044288343001636ca00ac2930c22169400a94a1032a0344a1a401599ea0a4c308859d10a202341f6806b016a4a2c05b8015216a014421640b78182053a00ac08d07da0a4c67a808110a202d4945803f0c22089c00a85a70c9e002496285e7016e52ec241800b077e2b0205bc20d07a502d604683f7052621441f6806b007e4732046c29319ea020442886110b4e1674004808d0d7a08cc1d483b1259a063462f85e7016902361498cf50102214430885a70b3a179c046832705f602dc26580b4816f0634098941c811b0a4c67a808110a218442ce80090bce1a240468c5f027a22f405ac5bd001610b2046c29310a200fc30885a705f6525c00d91f681030a4c308800928ea33d42d3859d28360feca2d841f011a1a2405a86bd0466317c04083b0816b29141fd956d27c20bea048c449032a12ca046c3fb0c22167419382fb011a0b6c11981cf0752317c1bd8414811b0c9c19b83fb079e46ac1d68c5f010305ec20a40758b0245e2039cb6b17021ce45c2407182ce04ba037c08f061d01b622b92f08043298c0104011802216ea034c449096d003e198800e80b3112424b404d89324402015c02f257500860cd849c803b0d3c1db4013810a06b2007c33b1cd100262f3804d06ea0024380917d0bce01341ba80090e16004c2f3804d06ea002400e808b001e008403480c90bce01341ba8009003a022c01080690026003c23582f70bba107c01586050c0601b435286cd01960cac3fe83e90e0e13e405b40218bce01341ba800900260074007802100b201bc301806d01b20d8c1c6406f88d6177457193cb220e02e202cc5e7009a0dd4004801d0042004c007846b05ee177420f802b0c061a942f7853500d900ae0aa93c0804317f430480e8801f11ac2ee864505120ab4007401d8026179c026837500120074233802b00e600fc010805904de0204302839708a21ab44f7803f0e0e1bdc1cb83ed08120aba02cc021007e01c4302860300dd008601f84670bba16942d3860b0bfa024403493cb00420e5ca4b823900b2101a039c04d0056007423385e706ea002400982f70bba107c5a388eb00d22d042e38ae106c60cac3fe81550a061c1c37b91330c0619ec947807280d317742d285a70bfa18240cc402b803a119c00985e7009a0dd400485dd0c8a0a2457193cb018a00fc13a8265072e18ec2cc8238803b179c02683750012004c015801d007e01a403a826f0102181417b86f7073a0e5c1c384a7048211440128599086e057404682d3075d0236ab1813d0a3902061498397021101d6034804d0bce0dd4004801300560074038806d8c0a4cf2034c04d0bce0dd40048013005600742ce85fd01220d0c03486f7022101a62f3804d06ea00242fe801301224dcc015859d0686182c00e803f028207f403b88f304b218e200ec2f70bce0dd420f8b47003a2d042e3814706c60cac3fe9133282900ae00985e7009a0dd40048289018a09d41e0933d04ea00fc14486450026179c0268375001216740489373072e08e42cc863900ea0992009d17d0bce01341ba80090e1601b400985e7009a0dd400480b5007e00ac045924d00ae01a4ab980811b364a2c6f08de519ee0d7c6c4408181021814301823b24561a7c33b83a304ae09c45d9408197aa1664149823c805702d401f808d00da004c2f3804d06ea002401586050c0601bc06680b50bce01341ba8009002601b4046803f00561814301806f12261a7c16180810c3e03fc17f8d2281ff180c2ee8467087e13e415a869f0c0a1c1c2d68679251e460c1418271154e2ab41608aa8810302042c186ad0a6503366fb83c3010304f4040406f88ce177411d823d0d322be40108221056a04a2015c293016a033413785e7009a0dd4004801300da119c04680690bba4f2c01f8613102604242198225168a01bc07f802b0786133c392928b05d20e8c0608271157103fe23392ef0b06533444d928a819b004c04680b500e30a4c03840b5811a01b423380130bce01341ba80090bba107c05a808b168a181430182b5087e13e4066832b0ffa032c3838679251e16d48c18c61270a26b2065c32d067a09ea05bc679251e16d48c18c61270a0f72034c93f122601a205ac41f165a13ec42886050c06033405a8913168d02d647587450e762cfc2a58b4a811b004c3228289018a09d4a5a823b0b320d845ea406da2fa01b42f3804d06ea1c2c004406d8526023423585e7009a0dd400485dd016a01b42c780d9220e180c9e5406d811a01b42f3804d06ea002485a80cb0bce01341ba8009122614ca05ac5e7009a0dd400486f70e0e0414046846b00da244c00985dd083e0cac3fe93730a0616ac1968369270a02d430186a5135a460c947847e816b107c2f3804d06ea002438389130bba18dc40d82830ce60f82046c0b5009a179c1ba800900da244c05b830907460e2c046858f02760f0c2998ab30c6a09c40a28372811b179c0268375001202dc2ee806d044a0e8c1848105016a180c090826f04ee00fc4898013056603fc161812b0c5e4a3c55b8483066a0232095c13d087e08443c491350d8e1904899881b0382)) (q (ReplayFast.packedGroup 6 0x281c03540c1804242e4035802101960302068c0071e41032e06580071bd5032e15e8153051a032a060c06b08920af40a9802100e61c2c1468d9d29ca03040b0888904921a6c92084990b2e340a060c009004201ac03982bd02a6030406c84570ae6034478640d9a9ca16749338f3c81833bf484a8d9508ae03442af80c0819b1fc49c640c188921c2c1468d9d2a8e1d4205dc1670a2e4aac90940b5830a497a035c0730e6203ca011c07320ca0086039806b0042008c016c70b231603a435580ba80470084035802d00e602d438581831a9e1324011827d01763c248fd80cc81771cc419683390d5a101c62f40239a9e060c39884c923f61c2c2248009097e032c0118c5e816b00b405a806b0042030478484610e22427c05d9022818300248708e091c163cbc0609049019609f4066c18326a6039a065c4490e16060c0c494a10c22092434d9240818348a43eb9420817715ac91484ef034e201c3ea402180d602d40168073014253942ce8d9d0bbe17842e884490e62002414684bf057a054c2b580bb0e22118406080db019a2a2c0658cfb1dd200844358ed48197032c6b980211d1a3ee2066c1831bc224c2065c4ef034e26aa060c731001202ec3888449051a12fc0608e9718f9030620181dd181502ee6ce85df0bc20a3415e81530012382c7978021200a24c40c188ad209101ae01680b500e61cc42c780c1001202ec388856b00d60f8c84f40bb8ad6002488890e109d20f8c0658f2f02e602ec8b193b10dba40143d187d92452042c68d90490342044c0c080c3255e07ac0ab83832a8d032e27480091c1611346d28297200a05c48f982e510c2167489f86110c264b3c3839049030a047c1c38bc2818301cc398858f016a15ac0168009051a032c3889111019a3cbc6d280c0819b13a4388856b006e05cc5ee80cd1f3a0814750934b22c6219c3d190050e6e1f640c08201034e4122066c4e925b6458c82481812009032e398806b19360f6c3c394b302d2264c16d40c18012444496f9004817700dc8f740b580e64184016c0730e62002408b802d057a02d406683e301821c44065858f017603a4369832d0672101c63140c1800e02d40398117001203046f980e8819b01cc03f40b5805a159c03980c100fe001ca6b884510961e7c412883d016a1d2436e8f07018b112401b93fb271a09f40b086112a8e52b205ac00708aa159c00480b51e4900b606280c1005a110c064c0071e2900b6060802d08924d7a016c073018a0304016807f040a029422a8567022e00241468d9d29ca17842ef859d0ede231c65b8711004238c44358931030638ca016c0c1019a11542b38475108a209414784e3033a00b406440cd8182031403987310012036438880cc8197159c39880ca819b112406640d988aa159c7808ec708ea4a844228001104a342c1468d9d019200842e8818901b103a605d819d052e4d4c44440d99dba480477840cb993601ac344920b258a1c9c3c383df07b2313435f816917f6069c0f78999000e2e7c40884c509a2216c64684a91905031622a856700e6002406080370196036403f825d000e11d40b788450f3e37440628fe681b300dc6ed907708ea508c422816f0f3e3fc4062c0c527f50346146803708ea508c4228161104a0322066c009051a12fc5c240cb806e11542b38475284621140b0879f104a4fec13e80c9a9ca52ac44440c584fa0082060c0730e62163c2b38b6a80e701cc85c8073016f001c857407380e603040644073816e031406080730e221cc400490ab170a02e411b8e84818b0304062909e819333d478440c580e602dc10287110e6200243c794b3083e31f2060c0b70ace01cc398800901821b4c3c380b9018a118401980072a421674a42861104fa1e6478340c5800e3a0a060d525016d02e634494b3039202c205bc081012102d63858475108a1e7c32593fa80e701cc3988daf0015024600490bc8103002403dc007216501ce39885e705e2002a035cc9b258a315a00ac3251381002e8be805100d601cc03d8009194e01ac005801517022de42e08b7280f70a4c104407380e601ec119800b0c1201ac00a800903ce0b0c09e846d0d1e0e741f681070d622e0458c8aa116be2ae407e867e80e70024005860b00d6005401f878700f60e5c11c801b00ee083c039407b801601ac00a80090f0e133a00ac015122601ea00ac03f0c16527449f8361002901ae005870b010202d4004800b00d6031c004878701220bdc039820d041e169c2d286f7061222f40a780f1019611f433c4091899e244c05c4081852602d4004800b0f0e02042ce809100d6133c1cb823b08720cac1b1913315ed01ae15b90a900d642fa048c68d0a31020604082b716160d5c0484081856e020403590a8810302dc04085392a4102d6005870b018a0a241fd945b0016002405a90bf0182032413080cd26da211c747876100ce044c126853927923ea47648f5b082e3e92066cf451f5e3acc01b94708193204c33b823b24560e2c1d1815d0a26106a060c6f71496167414483fb28b603249b688470ec23a3c068818d06122e2c0608d7d0199034629c8ddc819b0b6c11c83cf23d103267a2912d081644a2062c3fb051200240058787016a133a060c30917164f1c078959506fe11f419c9458816f15b4a9e80b6817304cc45e40b7910a3a9205ac9132296) (q (ReplayFast.packedGroup 6 0x4cfc07c858500ea00249268087000e3e4c7b0857d26da3e349dd8844810f11649ef884510861e7c8a18087052237a400081a1012605841ff8938810f001c8208011271e43f203ac075026a03e203ac0f9001601d40438007249a442407b90fa80eb01d407c8087000e3fe490c8f22810f002c07c8075249a001ca738ed315e23af203ac07501f2052403a800b01f2001c9268f1528263e1203ac0f9017203e40038075010e031487d4087800e539c0628f1e80eb002c07c800700ea3c8c0988585031a0ffc10a81a1000e4cfc926903f1f2205b422c82a908e501d6a73800b026216140c683ff042a073407c8007027e4cfc0af8ee700ea021c27594fb1e4901d62c283ff25aa4934233871d00ea096a07bcf9108b203da07cd0bf020a03e20c3d2191ea105a699f8fda80d7168403540f981f2002c2c1813d249a14c40f38061056e42fc85e83ff06ae05a20c1c2a1106d025604a87a482d331146218b970aee0d3c43b938713c644e2014d0051fe600a47a840f98016160c92684670dfa05a485f8daf0e3a42dc07c82f904b505a600585830dfa119c9268169217e1c741ff841d1aea1ae436e8daf00ea096c0c183d51136058427381871d7e0b5478e4187a726282c3d14075888201d4512418384b60c2c1ea893882d33f6c00584930b061bf4233813d249a42fc38e83ff031a24e409f815f039a289412d415f861a11da0aec4eb09d240f204ec56103e5002e00a809d001502ce22c8fa6801702cc00580b9800e42d2059c01500161c042c683ff00121dd4905813d02d221bc41f815d02c205ec91b80071da63c7c790884f1dcd00462c683c4801700540af8f31006e383c708911921ee002488f85af007e002c0458057017208d48fb8261194e09bc43f8cab11de167460280b32412150411682230022323a0afc13d0012057c0b4c4490b1a0ef41ff819509ea4ba463c415f8b1a20fc0af83ff0e021de43ba86b902d23ca47748dd91da905a609e8009043206849b1866f0cda127c2db90b702d23fcc508903882d3486480285af190e324c2868ca882bf163400483ff02f61c043ba920b02bb0a4c1d6415ba41e05668f6947e82a3437c0a4c00721ad005600a8141a13e04d6003909c820b06440f64103a1a60a8c2468fe681d73bdc0a38eba818303ac9fd4095911e0302038c18909ee0252021c27f2605005600180431efe0054021807108023a2a038c0b700e200540218103219e01fc2b493888207433c22a919901ef001c791803701b303649c840a38ad2056a021c015000601c405b81350896040c07b8043014607e404f81dd04fa2b4c9bc8e47034e3912051c0430326028c13e93790ff503de05b8071002a04d4081810508aa064c02180a304fa4c4c07b8148820b000c0fc81048207040c00a812b800604260038f768207040c05b8071002a04d48cc845525c241aa081c0b700e200540818134815301e40544103a332161c22a85a108e64f744228843000220948a1840d0152121c9aa807881ef38ac36e857481cf05f49d2821512f21bca04ac10313a1005685d800300e202dc08480f7002a3dac04a91771ea207e40ee84031ec6058c0ce8aa2812b000c72680331d7e09fc04a87a1104e054200ac071140e039c05b810901ee41840d48159002a3a1207bc0b700e2042485f80031ef203dc001812b030e0502095c44b24c103de2c380f7025505060ee840315a503de13f851501ee2daa095c00302563c22084c109000605047bc4159a62638da0a8d1691c99042685f80712332000c08494e71d7d0426038803f0b1602dc08492750e060ffc1798c68821304f48cc806103ce14142bc88730f820424a7380f79e3a3b542d080390822208c8a1882f01ee4baa084c58b03ce033c0c786e51c56126408e895f004a137c5cd874f0a6e2e8a038c0712186000c03880b702b21154084815d02a2393c7b787bb269a3d5c4108ec482a315840af81a9265e2d145b5835f073e054426a84c7068e38f20afc4011cf505760388729021202dc0ac807100fe06a40038455230a4b7c2f881b91e463fe42df903e82b70d349124109816e05642b080710211056603890ba82af001c8564149a2fe3952038c071016e04d400185cb029105564108f4a829301fc0038f77028f11549704071800601c47bc401380264722038c07102834c4c7424071a16e01c4855412f8f5602b2038c0b7000605047bc845b09d2013c09790610aca06a493d87ab0f5e218c43691f30a8a18fc0388fdb2b22408a0a0c5cb026b04d4a7380fc826b539c784412f8026251a095d0611ef22c3c855412984fe168435b825e823f13a413f93fb0f4645843ce811f1c3e3f6c090c17524b612342f6411f8b420b72088c463020d042e00390b08213001c5b5858d2211041e0178378820b01e40ee8ad281ff001c7ec40fd800e3c1a079c58b032a0ffc074922f24e903a62c5870305ad039e13f8f08804b009400840b7816e42e206cc48724e9032e0bf80c325cd03162c390a48183174c15084650be608c42e1862480271ec4009406b806e09fc1f39444805b001c792402380c63cdc0b58ef08043008485c807300d60304016802300e61cc42c7857316d501ae01090b90012008406590cb00d61c2c0ff88450f3e20940628f0c819701cc060802100123bf484a90730dd2115c98540c18182) (ReplayFast.packedGroup 6 0x115c9a680231fa24db442293910f3e121c0dd807c8047038c0558023083e04cc0df8177238e45d2071d0c3218a038c003803300fe4db4422879f104a0a249c6890d02c2092c7fa40e3a18a001c019841f26da37745a288470b3a19243b08289246243fca9f93390d1251dc87c40d581aa038c8628f811b8a48648c284590f020e2413e8459006611cca909391021e07d4422859d090e09840898eab0f3e48ac6ab938d008a03ba071c0d50059038607080fb09ad035600380d90066115c07e8083014e01549b68ddd0b3e168c9858845272216743cf8825271a03549a684890a1620042ed82810fce1f04405831706423484a6c81f481ab3e340b0848708ae4c2c13e810f03ea098408980d524463f7206cc15301b2141c0038f1f1e4a33dc0f4819700fe02c477340d98a0e0eec97140d7a2d21f0c47340c98896022434085e50af6178c4989354817f419ca7590c881731c043248e1a81674c6ca3f40b187f606fc6a982a5025a54fc00c95088047001c0118ff88157001c81f838f26d902760038093801242c2048c285283901d6130941c80534c4415693e6804f35a498c922480471fc49c9400b817a00e4275816705ca46e43e381f1231100160148023027a009c0488009001600140439359107e354c03a409199ca00a2046c453279d00a60138029000a021c0058105019100a600280870016427c046800900521b2405f8005010e1b243808293001200a400383ff006e023c005809708b24f7ca909391108a1674243879f062604f42c680e3012605841d683b112720f441818341038e040a046c00b213e3dd4003941321ad009e84f800b811a009c005919901f90236013800b23323c22013c00b004e000c00480050052021a02bc4550165009e013800b000a021c326802988921bfc2c58097052654a49ac83bd2802482c27a84f306361dcc3559458804f009c0048029000e02aa014c00b004e116401b800501b2021a013cf790052009c85e40298012539c85d4023800a06540f68086801b09fc12f400b811a0014043809100060024926800b001a54f402b8097027a008c67f8028804707b40b09236801b02e400280870122493400180090016366402b8097027a1634006803f046a47dc653826f004602741aa920e813b1cc4926809719c63b4c76c88ef0b5e15842749455016208641098bf91096210c14c876702c2223c4178629192a19f409292468047342c79e8edd11de02747408022801b163409e924d012e01840678a9704c2329c06b8cf71a06003468540d7952e09bc02b82350c610036398856128aa21144258843104a1e0c41785af248e00345ce83a10b9903060038f1e8123002c0ab8091001602e406080090776001c49e8ed281a715b428840c18172024400580071da63af45788f228173002c048800705f902aea738f908123001441f8086811b001408280868017001404381050015021e32980090ca1010e2ce8d7a805300fc11a91f704de010a005c02900ae002c004813d000a025c328858d007e08d48fb826f26b220fc10c88ef00e7196c334849f01c5010e47787bf016100a6784800b000a002432886c90052061c7cb40298012009c046400b9e12002ca73910e8017002c13f90ba801704f485d93fb0f4645843d2855b025245947ed8427024100160148135000a002c039802921a20014926800921c20d5c3db8f8680530014004800b00e600a49268007056e2c2c0438f76805300140058073005249347bc4029800a0244013d2dd2155007622c84551d8500162e58005003a0524002801d01920014a098ce5000e3e1200ec01d0216001200ed4e701fa001684f85cb000a33947bc4005a1763c2400e80050b0604f413f8027032a02e436e896129c210ac21880430052018c55c4029814a3fcc0558028808709fc2c1813d038605a49d08043096a1e943f980e6817309fc7ed8043006a02e43ce8981042a450c21381a103864bac4534027803a002c01386e3216d009e13f8fdb008600d43d1898122c2109c09090b6803b04f46c98f09001642dc371806a800b42ec00e8005004e3f6c784804300c61e7455c913f032a443491e9042817302e41cd8397172a2eec0698c2881732e8461d8bf101a60e4c6234027800a42dc784817d0b1209fc2d080c0803b001400587310172443c002800b0e6202e4794803721de37e46fd80cf027a079c030827f288a009c55087a50f3a0a6c08e87f322861ef4975801d01c20d4c16640b9807a04f409340058016047c05c811f014a002c002816101ed001600586e3023e141409e873115422e0c07f813f074603e40028b1901ae2d4209fc17b01fd047e85d80cf0a0a04f4005873103ce0184371811f02c2057c5508b83023a1c343de86cb0da214845c29259164d047e0c68ab8800b400476a8fb91fe609fc00240ff8e6203fc8008ed5155e13a425e40f781721b8c07b80ff02ea3c2207fc5050e622fc407c848d17a103e651b8697292503de2829001023e3b5205ccf2d222a0b2c801400b801602e407c40c5800e3e32005c1050015021e15090b280eb001c869902f1fce0ffc6ec400b81f202e407c8007010e01d4004800b249a3e1478a90d9006e3774a33859d04fa50ea043c0f901fa03e400380750012002c92680c501fe021c90c857d1f19021e09e8585010e070c74040c58016)))) (q (q (ReplayFast.packedGroup 6 0x44002807f040e001c4108fd8811b001c008800500fe000c75e8207011a5644769409b80b203f46ff809b007601fc04e8011040a081c7a5409d80221cfc10388c0813700441438205013a37bc09b8acd00fe46940238f7b08b21e0404d409d80220a1c13a820500c200ec03f809d1f1a3d4c229803927e220ac413888f108e365c7d2808107fa1dac22e82d8813b116445c409b88b2001c994903a80171234005403b802200ec8f1407b826236f48e6405980b203f40018109124e116404e405980b2119c04d811709e2004410280fd011200ec225946b22ee1a0404f833f0ba209f403d84590d02178c2e885e50b4224c495b86dd0bee156c4258472813b001c8bf8fd880f70044102896700723d2a02cc09d00f604d4001800700b23dda055c28504ea0814194832707ea32f204ec0a101f9026e00895150009024e002905c811b17c40038ee68103191c36f406d80224eb407e402b8c9a0052008c0071d0600cc008871b0056004415e812a80cf115c1488001272101661508de28057001c0158e8280ab1c44588402b810200ac02a803308ae22141d9939080ab00440158055000e00246d28059019643f202ccda5052e01fc226800708ae4db444288470b3a1d846a680591d323fd202cc07f000e16441038fb702ce038a02bc0092165015667a802b800e3c1c008800700660024015805500b21c6c7c9405580aa001c004806700ae3dda033c007006601b44e08f9321fa37c48c2921905cd00ae003800900ce00ac859808b84fa01be03e936c8057019c037802b00fd01be4e0879f108a00cc03680070012535c881857d13aa442a015c009005621bc985402b8022002403382bd0055019e04080070066115c9b68885272221142ce84870f3e46540b090ad08260bf202cc03326da024c036405788b24f7c0878843057e55fa016d33511564b5416f8501042d00ae99c8319287a017c6c240298006023400393dd21ad009e020817f2916026c21783b88023004409a402380de4e32008c023014200a4011803302a600ac00480590022001c4378027062a11c4422879f104a103c20884870b3a03f49c681612a25009e004886f000e192421e8f2119ee1dbc2ce8e2880230164004807f10de009c0038011083e00b488591030ace1c5a016c00910de0272013c009005a016403f80671e1a3c1c02b802680cf192407940598892002404584f108d210fc033857d0af6016412189b32481019e05580070892022c23484f1087e177c00480331e4a107c2db936d1bba212c423859d05121e0c3b08e270dea3b4c08c806704c2170c2e48c12815726dc03f40578ace3c4a015c10b000e4522014c0230142008c0148057005502769b6884505564c2a02bc0a70012015c9858473012709f403ecc21108900463248010805700a4011815300563b0c66e807d1d8a002476388031d92159c0138ebc805700a401580491e1a4a8477a402b8052008c015844900920074019858908e64e44421848722864d5c78692171dc500ae787807d0053008c01980fd014e00242be80290056024c7b88faf0ae627544ff877d108a3d64243879f069650847b34093889213c49b688450af649e2015c449001213c42bf9279108a4db47c04029814e1124278845900921e0489b80290af600ac03f841f03e22cfa014c459014e1124278857f24f228c2011c0070052024c0148007004602ac04e807f040e042c96180411fb102760a98023013a00a405580bf07e621bc003815d021611341478d0124ba0584857800700661584a5393970b3a038c7db40bf815626dc03f8207000e37fc7ec40ab800e45f487d4029804602740a980bf02ae02ac235935f050e10c401440bf817e02ac06340cb800e03da063c9e7218902fe2e58022813b027406380bf00123dfa05fc023017e031c2e580d71ed1031e05f809d004637d40658009018d032e0248009008237bc06a80d90be2535495080cb20a50366020804921260dc4a2a901901972114065884681ab002406c40bf813a3dec00380091bea43ea04ec09d004602fc06a8f8081c711c4071884481c305e499b40d5800e035407080e7040e3d3a073c4570066215c7a440e181c20a3c22680d50066115c00380410fa61f740b08f690ade4c9c4228825082216747b080e390c613ac96886e681c3279c7bf40d59bde45f422b803310ae4f747ab40bf813a008c02480d501c602fc070909506e2515480c8845108e20943b0920f01ce3f4a070c049040e17c4a6a92a120aa21144238771202502fe02480bf01c2081c9508fdf0be21f4c81340e1a6da211441280e0817f37d422c8781017d039e02092f681c7008c04e80d5000e37d407180e701de03de03f82071ff503be00387d300fe17c482040e7a132081c2f8932b202a3efc82b40e38046027406a8df5000e038c07382071fb1039e22c803310ae3f12071c0071b4e03643e980e10be24082070c04908b21e0408781f50f0a360489b93f904d2098c07040d9a0ce17c499581a126a240a206acdf522fa37bc063c8c509550276011889525c6116422b8fa28047008c07e8507013902ae06b807e80fb0074971402381aa03640a980fd01c6008c03e835f00fd01f603e9219000e00cc4db8ffb2206529c2ce80c680fb115c9a6807f000e4db4422879f1ab240846d580b08047433407192190066) (ReplayFast.packedGroup 6 0x463c046402d81de02dc040931301ee034c0408153028245a44149161011a12340aa881702be049c05481910059057e0bd800700a200b614586470b1a00b20aac1b1142103de069808102aa03cc96980f682ab065c04040d381de05540409313034e068c02580d308c616248b49269104a05840af41a7809248720d1c50701a10556040931302a9065e01986f900fd064e8d694e282ab001c05081408127160c22581930e12065a040c09d01de020408780e524e6539c04940e5814a029a040c08101ca043c077800500fe022c027845f02aa02348da848d02e2031427e85a12372208c414914322c24bac96b81a113b201420cfc00500fd06768da80c482ab013c04680b7091a4af2072ca07000d02060ce800723ca0a1c0b08081020a03e401c848d081e20a43dc80e50b3a1cfc2e580bf00160422040c0ef23ca05842d082750e7e02042e5808d00fe46e44149161091a002c96b80a8815702ac0aa419d8142001a0ccc2bd000a02720cbc08908961a020cad31301a505d6989814080eb0014008406580ea20b4019804900ca4a643cb81610f3e05d44e040758f4e0ccc01987a70f3627049e4926b04fa01d20c6c03300921e9c3cd89c1271a49ac032827d02c201d47eb4091831a02420c7c6e92435061e73d94e71ce105f613f90cc82ef4c4c00d417584fa092a055c1a5015505be06882a10dd209e20b4c11724e202fa0b3d35b2691016e02d82ba82bf00bc8d140c9a6b651fa03ac11300e902ee93b80c88163230c058402589d602ea007c329001d007e00f802482bb1e1c39386d50a49055e13f810e82ab01e4079414f8096043a0a4c2b7158502ae0d480aa800300041ab414780024e1a09fc001223504d60008e0682630004797412d8002377a095c001211104a60008ef8824f0004774412580023842090c0011c15047e0008d8e823b000474f4117800243ca087c0012175042e00091148213000484341058002400a081c00121c103fe00090da81fb00046e940f98002443a07bc001221903ce000908481df00047ed40eb80024012073c0011da9038e0008fca81b3000488b40d78002444206ac001223d034e00090dc81a3000483740cd8002420a065c0011b65031e0008fb8818b000481140c180023d8a05fc001208d02ce00090488157000482240a98002412a051c0011ccd027e0009038813b0004742409b800236b2046c001216d022e00090aa80ff0004830407d80023de203dc001217901de0008db080e7000487a406f800243c2036c0011fe5019e0008e9480b3000478e4057800243ba023c00121a100fe0008de08053000487b401b80023a7200bc0011ce900460008e90800f3c24000c001000e006a000c02908ae004400b8205000a0004985936d0dd221141af879f121a508402b90252b223f72000c029006e004400b8205000a115c000807f06be4bc4003936d04fa01f486940178052015c01f801700fe0d7c062403f802200fc00b8001000a04f413a828900ee00ec0238a590b3a0d9c4118827105e211c8d892251f1a15b47ca4057805200dc22b800101164bc2014c011005228a407e4029802e042200dc0570001005e000800700ae005c00d8037000e11649b68ddd230a519c9c888450b3a09f424380292159006e00b800726da210c8a18067003601b40518de90342069485690af204241f49a88fd88037019c00b801b000e0294000800900b20a8405182b71616021c0608f210b0215bc5844067802e4db44219143000e004401f800100da37a40d28067052a523c8104067802e01b4033848701460a8400d8007014a000400482b71616021ca1c8f2080db006c09a405980363c12014c79f271a0584abe8000803700a400d803700020a240088275002e11646ee9185019a4e442ce8161090e016409b922280b3006c00b816f1fb900a6000828900de006e0368000802f01fc00b803700020044002828904ea00fc22c91f7261e548200bc011002e00143104017800245f4008803f08b209d4144807f23ee00ec00d823900b2005c18380730052157c0598f0680e7116467b8d0f0ada02ca014c0010bce0bc400883f100520b6200bc00122fa004414482750076002401f91f700b2141409e85e705e201ec2af80d300e60fc40558017239901ee22c84ff01663b4a02cc00122fa026c785403b8c924cd2016c405005900a600880010bce0bc401e807a803b06949374001800e000485840178b064e6a000c01729ce000200bc001006e141c014400180b200446728017007600040a394d7108a20949f8803902a9000602c80170076004400e8ce5002200147b485a108aa004400293dd22fe11cc0008845108620948a1840d0152121c2a48fc4807700446728f7d08b245fc4108fde803b00ec0088ce5003a02346ff935f0896027c03f809d1e95027e7e681471ea5023622a917e803b4d7c2258dff011a0074103807e811b4d7c2258f551f9e0274804401d95e23e7a00bc01119ca016400b80d100220af4002801c802f0044672805902a6005c00280eb1e35005e00b805900223394068801d9dea051c75c401781360234008813d234a00646728059003a005c0a78ece802f1684008813d234a016c00d8017007e00e4208882703460a141fd9497108e11bca2a855f19fe14a4538409baa2a0042046c0d100b3026c02c8157011a)) (q (ReplayFast.packedGroup 6 0x1f440634015805a174c0a082a108ca02140a284eb003a038c0b580bd003600e42468013111610a431387b90f96458406e80df23be226428b851b01f60d2439a8146800313f400b8089000202940c28b9901960114077804126a2030c94b81a103a204e404580150126093c04e8137278501160458017008a1cfc964809c808b00f40c18140807b043c01bc02d08ca005c000807f1b4a358c92f80ef013a0614024819c803f056c045401d834a1b9c097401b8dce406200ac0c3030204e43f040018002001c008c01b0282160c0068011018a00546ff80ee802b160c246803902d602f40c883fb042e086c0d081130f6500460e18179002a2afc00892cd16c9006e0cc8ab5001a066401980490cce03ac0c592f324be04fa00bc001000d005620280e0802305e49d48854800300dc0168465003e0004008805b002a006c27884490af6126450680670a4e005c027801d01450056024801f0002016c01b802d08ca0054224857b09321f14293803d013e0074162403d806e016c00f8001002a1264808816115c900560468011802203bc00f809d007a01fc0b98014807b011400f803d000101160178d1d0f3a44fc182802d08ca01240b6926f034a1e7c03b8054807b4cfc0624037807a00dc05280a702a100760b2801c807b00b4023808a806f00f40168465054209fc13c8036807b007c08e802d046e045a01bc01f008a3a2a01acd1d0189007e006807b00b6007c01a8275027a024201ac035011a022c03f80c9276100d602d801f2b561264a8e8465001a02140528037014e112401e819b0e160a34a89857b0a5a56946da9475009a077427388230f562b443ef861d0159007601b801c803f00d4008801f1fb2003400892dd1fc500d609b8005006a45ec1848d9300ca121c14e94a501e10196457859b0119010e0b08042806b0194035814127f61e748a18095006901ae0ab814080cb01ac032800d02f901ae9fd87a1104e00347f7813e80ab00bc02480110f2e1eaca15401f80223f5a000c01101de02dc000809d003e00bc06286ef0119007e24c8e23003d01360d08e010155000605b80a500020134038805a809b0044077929d10660e2c7154001811a0274088802d08ca01340b7802d00b6030c052861b02f604cca84939d0d12186c15b80510002015202dc01101dd013600880ef002200b430d809d022201340d0805b00a21c442b181f701c6163c1be872716e1016e03f801102f6471c09980ee809b0274026811100fd013600880ef005a02742328d130f5e21b402580510c36030c1be95090e5a02e40a7404b89d2332a01ec70b00990046006807b002224343ce882f28fe022a01ac00d027e0a848a38116802301fc0089219011a16246a7803d00c60056572808a80230044006803d0092005409f804b25e6040a00ac08f05420054232803d006a054403591690b42162441294512345004601e801108ca016a008c06f001a00f409f80110096040a037c00900ea01bc3ce9143228e01ca037c009272601bc06b4075807a119450187ab0f3e4e4c046803d08ca280c3d5879f00df1624158406ba4324282032c00d214d016e01a8a0311961eac3cf88252a3e4e3201ec09d007a0012023c1591fdd01162d085f2807b0af40a9802d014a04f4a8a803d04ea029c14491a514b216741b38823105e51fc02b803f013e0fc46ec403d84ea04f41fd817b0422070400680a5014e0a3416c805b234900b6006807a80530f94095402381e6036494d806e802b053c003401184fe25f2006c08b0012020401680cf014a003405380050022539c023401182a201d47f7818d1059003622f8081006e003400480150052021c2c08023083e2cfc00894e702120474ac48ae4802300dc0688151002256249344023810200a4004802d019a008ca73810e8053020400480e4802b0024040802d01ca00f400f8015005100f6040802d00120394027845f006e033401194e70089008e0118150801b00244288081001a0bbc17a802d007a04dc8f580ed090e05846bd85a11b8100360068850808f047413380648053117c0148047031e061a023c04f08be00dc023817305722b947564047a242293c7534029a1d24394749810720e90056054926929ce05cc068400d81760014066802d01760204047844f01a6045c162804700ae17d403585a1005200540068581148d034e09b803708be013c011810901f204d40b482b90186042c11f85e8804704dc8bd878d0045033628a802c817703940404023806e51140114029858a015c2fa8028808b042c08482b901f1007e24c8505008a033c052830900e2066c0ee80ab01ea2b24562801f0d162b2c0a58300815305dc07f409380921eb49754081800e2084016c009021e03bc040802d0126012c0ba409380924c4c90e81a2805b020401680930176160c05480592626011c066885d013d03361fd80e081534b2c23380a881774b2c03f4093817603340498058819b02342c1846709e24e8c97c40bb88ce012497c9143227e0334278857b09b226cc1628059084a02ec04f40cd83260332054d20f104620bca0c84a108be1c54416879b0066012404282eb2286123429892eb228e4ff49e480a9271606bc0d58247023602f42ea8323043a47fa049c03f025a024c02b40a9a5d6451c9358115279100b6077802d01a6020407b804b032a) (q (ReplayFast.packedGroup 6 0x140058006800b006c03f8005011600ec03d400ba2fa000a000c0030002002c2c380288017002c00680050026047a006d17d0022002c01780090039002e00584f309ea000404b800d0219002e2248015002e258c8be8011000a004c00f800a802f000404b800d08920054243917d0022005c13e870b2b0a010c2954017a2fa00442248015090e1c2c29581611aa21e84413802f081d0056000931d005100460088005007d00460198009001f04c401380588003000402880390002003c011801100fe004c1f18119166a00d4550400f8002014400c80208003002438584490002003c00c80e924ea0ef42c584d109ea1dd400b872c801f0a4c00a400187de0ffc004870b0892161c6a78015073225840348437001e00040158036802b45f42c38d4f002a1c2ca1784492a8e185430892890bc2177c2ce8487126235ec9524035806a0d9401e403f802604a201ec06102850016002809c801b10c40064017802e014a013c02722a5007e00f8022802b004400a403b846e008a01cc01101dd00b600880e6804f099c011401f8dd204a2008c08b0046000c8be80030012004403f80130066007c6df8130803f007c008807f0026000c01393fb04fa1c2c6da879711c5009e008800300fe004c3d08761104e453c1b382610b3a19da00fc01b003e004403f8013005e487c012c23701ad007e008807f002600bc012801f004d006e00480028023001404e800300660044364800280230024002809d003200a4010802d1b7e0352000c0010036004200ec001003900de1ac8010806b00044b9402d800242a2001c0110002000a015c05f002100a60008086804f00040814025800203fa011c0010281005e0e48010801f00440158001802e003c0048000801f008c0074001829e0002011c0110512179c00b801910de0af40a98205013a00040178083007202dc045807b018a032c04d80771ad213bc41888350f3e218c400886d0bb61764011808d02da026401280510c92163401d802704da09cc8d99206804b0af4388856313ee150c14086e109461fa2011c011040a027403d808b1ad220c441280cb002e006405b82bd02a6000401784490b12200c20f8051081e1c44243815d1695005e0078009006d003e08785070001002e24381610929000601a80070142023400885cb1bfe00e4005809f2032036c000400b80224d7c2158431001e37fc0508205013a002c00b80290046009401e40178022191c50e813b03420404077400f80221abc356802d055a1902005c01126be10ac00b8d9b1bfe003c14382bd02a61f341a095610606167453391730052002c01ec0eb01b601b201ac0070b9600dc0088035057a054c23c4039802200f401c9173030a0a2ca3c4039800e00f40048038807b004406580b1006d00b601680108073141c087403780f6004406d808a806b004401f80db09da0482016c03f01b6048200fc1671ad10066008802d039611a400c87f50ab23614a1e401980321fd4043858323ea072c5b28035088233143fa80030a9a007c30783a50c25007e016858303961fd42348559003e50f201ac153057a0cbc01681cb08d215641294019806e00640e58585198a025c23484b9288100663fa88150fea000ca1c924d2672006404b89b72a0e02740468141000e00cc01a87a10ec229f404540378fea4ce42c281cb0aae1c840169481287900b60049307000500ae19d805d0245005e0ec9542800b005c00240238046159401440278116014432480db080a4b5415e8153004e03bc09982190392071405787cd05c1009e00b8d550139007e0a68216803b00fc07e8dbf0241006e091805d03be095200bc2050021004e04e8011145202740088ce5000e004c04e808d02e6006a009c09d000e005c2438515003a004c457401d802e124414980110d22081427b81891a9e01a42bd8087004206d4a5081252561000600080c701660024672809d2592027a00dd281002d000600080c0802f006c00f8017033603ba00bc01b02c2005c00f8189003a00449c6879d227e33943858449018a4b3c95b80b6803f023400b8027002233940ea80170b3a514400d4017802e001a00dc017000e007c0088ce501de006c90c808c8037004410288052022006c0284027a43203ba00fc1372a2d00760088205033d006e0438020802f28a40084015802a04a403180e2802b004c093816301cd004e0318165018d004603e80018002281c00b400d8882177c2f085fb249500060468017000200b400f80ee800337fc016801300820034061817f00224cfc03f800106120b4a008c00d00260294013800d03ee004a006c011007a003405b4011801a005400880b6802b00b40a085d30542119403f801d01890036062800d002a14c4016814100361ebc43684650362012c015401b854247246f492530146001403c40159b4a004e009802d02820a8400a801b006e038c80c803d236e03ca01bc01b002600b40a082a1006e041405f8011236e042a01bc01b028200b41508037016e03bc8db80c480370054009801b19ea043a00dc0b502110056009802d02820a8400680a5002a061415b80b5020a05c495c4015802600f40f3802d02820a8400680a5015607740a44013828200540028011002613a405b4013805a004c04e4015805a0504150800d014a005403f801b02e203140c291ca8037) (ReplayFast.packedGroup 1 0x1800922fa00140098001005a00c4007400180020014009800700060024011802500ad001e90c8038800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34658 : (runProg 6 (evenMask 217) (s34658,get4 s34658 0) p34658).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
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
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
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
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [10, 58] (by decide))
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
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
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
  have Z1468 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1636 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1897 := (m.upC 36 1 [38, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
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
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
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
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2555 := (m.upC 49 0 [51, 57, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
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
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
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
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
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
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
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
  have Z4034 := (m.poolC true [7, 55] [4] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [4] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 47] [4] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [4] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [4] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [4] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 50] [4] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [4] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [4] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 41] [4] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 42] [4] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 47] [4] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 50] [4] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [4] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [4] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [4] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 28] [4] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [4] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 41] [4] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4290 := (m.poolC true [19, 49] [4] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 50] [4] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [4] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [4] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 50] [4] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 28] [4] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 41] [4] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 42] [4] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 47] [4] 1 0 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [4] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [4] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 41] [4] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 42] [4] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 42] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 47] [4] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [4] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [4] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4474 := (m.poolC true [28, 35] [4] 1 0 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4478 := (m.poolC true [28, 41] [4] 1 0 (by decide))
  have Z4482 := (m.poolC true [28, 42] [4] 1 0 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [28, 50] [4] 1 0 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4538 := (m.poolC true [31, 55] [4] 1 0 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 42] [4] 1 0 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [35, 47] [4] 1 0 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [35, 49] [4] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 50] [4] 1 0 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [35, 55] [4] 1 0 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [41, 47] [4] 1 0 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4606 := (m.poolC true [41, 55] [4] 1 0 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [42, 47] [4] 1 0 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [42, 50] [4] 1 0 (by decide))
  have Z4634 := (m.poolC true [42, 55] [4] 1 0 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4642 := (m.poolC true [42, 61] [4] 1 0 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [4] 1 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [4] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 55] [4] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 61] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [50, 61] [4] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [4] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4717 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [4] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 28, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 31, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 42, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 42, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 49, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5890 := (m.poolC false [12] [24, 58] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [24] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 20] [24] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [24] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 20] [58] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6117 := (m.poolC false [6, 20] [24] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 12] [58] 0 1 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6181 := (m.poolC false [9, 20] [24] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [24] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [58] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 45] [58] 0 1 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 53] [24] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 53] [58] 0 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6227 := (m.poolC false [9, 54] [58] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [58] 0 1 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6241 := (m.poolC false [12, 20] [24] 0 0 (by decide))
  have Z6242 := (m.poolC false [12, 20] [24] 1 0 (by decide))
  have Z6244 := (m.poolC false [12, 20] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6297 := (m.poolC false [15, 20] [24] 0 0 (by decide))
  have Z6298 := (m.poolC false [15, 20] [24] 1 0 (by decide))
  have Z6299 := (m.poolC false [15, 20] [58] 0 0 (by decide))
  have Z6300 := (m.poolC false [15, 20] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 63] [58] 0 1 (by decide))
  have Z6401 := (m.poolC false [20, 23] [24] 0 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [24] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [58] 0 1 (by decide))
  have Z6413 := (m.poolC false [20, 34] [24] 0 0 (by decide))
  have Z6414 := (m.poolC false [20, 34] [24] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 34] [58] 0 1 (by decide))
  have Z6417 := (m.poolC false [20, 39] [24] 0 0 (by decide))
  have Z6418 := (m.poolC false [20, 39] [24] 1 0 (by decide))
  have Z6419 := (m.poolC false [20, 39] [58] 0 0 (by decide))
  have Z6420 := (m.poolC false [20, 39] [58] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 45] [24] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 45] [24] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 45] [58] 0 1 (by decide))
  have Z6429 := (m.poolC false [20, 46] [24] 0 0 (by decide))
  have Z6430 := (m.poolC false [20, 46] [24] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 46] [58] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 53] [24] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 53] [58] 0 1 (by decide))
  have Z6441 := (m.poolC false [20, 54] [24] 0 0 (by decide))
  have Z6442 := (m.poolC false [20, 54] [24] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 54] [58] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [24] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 45] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6607 := (m.poolC false [39, 45] [58] 0 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6656 := (m.poolC false [45, 46] [58] 0 1 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6711 := (m.poolC false [54, 63] [58] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 45] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 46] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 45] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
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
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 20] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 45] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 46] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 45] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 46] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 54] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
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
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 20, 45] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [12, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 20, 45] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 45] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 46] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 34, 45] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 34, 46] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 34, 63] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 39, 45] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 45, 46] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 45, 53] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 45, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 45, 63] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 46, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 46, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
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
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h34 h36 h38 h52 h56 h72 h82 h85 h94 h98 h99 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34658 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3574,(R Z7267 u104 104),(R u1 Z3 1)⟩,⟨(R Z801 u8 8),Z4522,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1649,Z5301,Z1649,Z1649⟩,⟨Z2792,(R Z6610 u104 104),Z2792,Z2792⟩⟩,⟨⟨(R Z193 u72 72),Z3810,(R Z7460 u99 99),(R Z193 u72 72)⟩,⟨(R (R (R Z1117 u18 18) u21 21) u30 30),(R Z4696 u56 56),(R (R (R Z1117 u18 18) u21 21) u30 30),(R (R (R Z1117 u18 18) u21 21) u30 30)⟩,⟨(R u121 Z2106 121),Z5797,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u57 Z2951 57),(R (R Z6806 u21 21) u85 85),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u91 Z541 91),(R (R (R Z4034 u8 8) u56 56) u72 72),(R Z7788 u99 99),(R u91 Z541 91)⟩,⟨(R (R Z1332 u18 18) u30 30),(R (R Z4812 u8 8) u72 72),(R (R Z1332 u18 18) u30 30),(R (R Z1332 u18 18) u30 30)⟩,⟨(R u101 Z2322 101),Z6082,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R u94 Z3199 94),Z6944,(R u94 Z3199 94),(R u94 Z3199 94)⟩⟩,⟨⟨(R u94 Z703 94),Z4246,(R u94 Z703 94),(R u94 Z703 94)⟩,⟨(R u94 Z1527 94),(R (R (R Z4898 u8 8) u56 56) u72 72),(R u94 Z1527 94),(R u94 Z1527 94)⟩,⟨(R u108 Z2467 108),(R (R Z6299 u21 21) u85 85),(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3322,(R (R Z7105 u21 21) u85 85),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3620,(R (R (R Z7323 u21 21) u85 85) u99 99),(R u65 Z29 65)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z4562 u36 36),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨(R u37 Z1879 37),(R Z5399 u56 56),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2824,Z6672,Z2824,Z2824⟩⟩,⟨⟨(R Z297 u72 72),Z3858,(R (R Z7572 u21 21) u85 85),(R Z297 u72 72)⟩,⟨Z1158,(R (R (R Z4747 u8 8) u56 56) u72 72),Z1158,Z1158⟩,⟨Z2170,Z5852,Z2170,Z2170⟩,⟨Z2998,(R Z6861 u104 104),Z2998,Z2998⟩⟩,⟨⟨(R Z589 u44 44),Z4090,Z7834,(R Z589 u44 44)⟩,⟨(R u27 Z1376 27),(R (R Z4842 u8 8) u72 72),(R u27 Z1376 27),(R u27 Z1376 27)⟩,⟨Z2371,(R Z6135 u99 99),Z2371,Z2371⟩,⟨Z3247,(R Z7004 u99 99),Z3247,Z3247⟩⟩,⟨⟨Z724,(R Z4298 u56 56),Z724,Z724⟩,⟨(R u94 Z1544 94),(R Z5052 u56 56),(R u94 Z1544 94),(R u94 Z1544 94)⟩,⟨(R u52 (R u34 Z2553 34) 52),(R (R Z6401 u21 21) u85 85),(R u52 (R u34 Z2553 34) 52),(R u52 (R u34 Z2553 34) 52)⟩,⟨Z3375,Z7160,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3670,(R Z7368 u99 99),(R u65 Z66 65)⟩,⟨(R u82 Z934 82),Z4596,(R u82 Z934 82),(R u82 Z934 82)⟩,⟨(R u101 Z1901 101),(R Z5528 u56 56),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2858,Z6730,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z434 65),Z3885,(R (R Z7618 u21 21) u85 85),(R u65 Z434 65)⟩,⟨Z1203,(R (R Z4769 u8 8) u72 72),Z1203,Z1203⟩,⟨(R u108 Z2257 108),Z5969,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z3106 57),Z6895,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u108 Z611 108),Z4140,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1393 91),(R (R (R Z4862 u8 8) u36 36) u72 72),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2401,(R Z6201 u104 104),Z2401,Z2401⟩,⟨Z3277,Z7034,Z3277,Z3277⟩⟩,⟨⟨Z753,Z4414,Z753,Z753⟩,⟨(R u27 Z1570 27),(R Z5134 u56 56),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u52 Z2649 52),(R (R Z6438 u21 21) u85 85),(R u52 Z2649 52),(R u52 Z2649 52)⟩,⟨Z3434,Z7186,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z141,Z3742,(R (R (R Z7415 u21 21) u85 85) u104 104),Z141⟩,⟨Z989,Z4646,Z989,Z989⟩,⟨(R u37 Z1972 37),(R Z5748 u56 56),(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2933 121),Z6762,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z485,(R (R Z4000 u8 8) u72 72),(R Z7665 u104 104),Z485⟩,⟨(R Z1252 u72 72),(R (R (R Z4789 u8 8) u36 36) u72 72),(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2273 108),Z6034,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨Z3170,Z6917,Z3170,Z3170⟩⟩,⟨⟨Z671,Z4184,Z671,Z671⟩,⟨(R u91 Z1424 91),(R (R Z4880 u8 8) u72 72),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2437,(R (R Z6241 u21 21) u85 85),Z2437,Z2437⟩,⟨Z3302,(R Z7059 u99 99),Z3302,Z3302⟩⟩,⟨⟨Z774,Z4464,Z774,Z774⟩,⟨Z1623,Z5177,Z1623,Z1623⟩,⟨(R u101 Z2734 101),(R (R Z6572 u99 99) u104 104),(R u101 Z2734 101),(R u101 Z2734 101)⟩,⟨Z3512,(R (R Z7224 u21 21) u85 85),Z3512,Z3512⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3579,Z7278,(R u1 Z9 1)⟩,⟨Z813,Z4534,Z813,Z813⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z5308 u56 56),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2796,(R Z6622 u104 104),Z2796,Z2796⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3817,(R Z7466 u104 104),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1134 82),(R Z4716 u56 56),(R u82 Z1134 82),(R u82 Z1134 82)⟩,⟨(R u34 Z2122 34),(R Z5811 u56 56),(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2955 57),(R (R Z6813 u21 21) u85 85),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z4042 u8 8) u72 72),(R Z7795 u99 99),(R u91 Z554 91)⟩,⟨(R u94 (R u82 Z1350 82) 94),(R (R Z4819 u8 8) u72 72),(R u94 (R u82 Z1350 82) 94),(R u94 (R u82 Z1350 82) 94)⟩,⟨Z2335,Z6094,Z2335,Z2335⟩,⟨(R u94 Z3203 94),(R (R (R Z6963 u21 21) u85 85) u104 104),(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩,⟨⟨(R u94 Z707 94),Z4258,(R u94 Z707 94),(R u94 Z707 94)⟩,⟨(R u94 Z1531 94),(R (R Z4902 u8 8) u72 72),(R u94 Z1531 94),(R u94 Z1531 94)⟩,⟨(R u108 Z2474 108),(R Z6316 u99 99),(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3333,Z7112,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3637,(R (R Z7329 u21 21) u85 85),(R u65 Z33 65)⟩,⟨(R u82 Z918 82),(R Z4570 u36 36),(R u82 Z918 82),(R u82 Z918 82)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R Z5439 u56 56),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R Z2831 u56 56),Z6704,(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R Z322 u8 8),Z3862,(R (R Z7577 u21 21) u85 85),(R Z322 u8 8)⟩,⟨Z1182,(R (R Z4754 u8 8) u72 72),Z1182,Z1182⟩,⟨(R Z2194 u44 44),(R Z5864 u56 56),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z6872,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R u108 Z595 108),(R Z4106 u56 56),Z7842,(R u108 Z595 108)⟩,⟨(R u91 Z1380 91),(R (R Z4846 u8 8) u72 72),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2378,Z6166,Z2378,Z2378⟩,⟨Z3259,(R Z7010 u104 104),Z3259,Z3259⟩⟩,⟨⟨Z733,Z4326,Z733,Z733⟩,⟨(R u94 Z1548 94),Z5067,(R u94 Z1548 94),(R u94 Z1548 94)⟩,⟨(R (R Z2588 u98 98) u116 116),(R (R (R Z6414 u21 21) u85 85) u99 99),(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3382,Z7166,Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3692,(R Z7375 u104 104),(R u1 Z89 1)⟩,⟨(R u27 Z945 27),(R Z4608 u56 56),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u101 Z1939 101),(R (R Z5668 u36 36) u56 56),(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2900,(R (R Z6735 u21 21) u85 85),Z2900,Z2900⟩⟩,⟨⟨(R u65 Z447 65),(R (R Z3976 u8 8) u72 72),(R (R Z7624 u21 21) u85 85),(R u65 Z447 65)⟩,⟨(R (R Z1225 u8 8) u56 56),(R (R Z4775 u8 8) u72 72),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2261 108),(R Z5996 u99 99),(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u57 Z3118 57),Z6900,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨Z639,(R Z4150 u36 36),Z639,Z639⟩,⟨(R u27 Z1397 27),(R (R (R Z4866 u8 8) u36 36) u72 72),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2414,Z6210,Z2414,Z2414⟩,⟨(R Z3288 u56 56),Z7038,(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨Z758,Z4434,Z758,Z758⟩,⟨(R u91 Z1584 91),(R Z5152 u36 36),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R Z6444 u21 21) u85 85),(R (R u52 (R Z2668 u36 36) 52) u56 56),(R (R u52 (R Z2668 u36 36) 52) u56 56)⟩,⟨Z3443,(R Z7193 u99 99),Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u36 36),Z3750,(R (R Z7421 u21 21) u85 85),(R (R Z167 u8 8) u36 36)⟩,⟨(R u52 Z1009 52),Z4656,(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R u101 Z1999 101),(R (R Z5770 u36 36) u56 56),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u121 Z2937 121),Z6773,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z499,(R (R Z4008 u8 8) u72 72),Z7679,Z499⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R (R Z4795 u8 8) u56 56) u72 72),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u37 Z2278 37),Z6042,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R Z3181 u30 30),(R Z6924 u104 104),(R Z3181 u30 30),(R Z3181 u30 30)⟩⟩,⟨⟨Z676,Z4202,Z676,Z676⟩,⟨(R u91 Z1428 91),(R (R Z4884 u8 8) u72 72),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2444,(R Z6257 u99 99),Z2444,Z2444⟩,⟨Z3306,(R (R Z7069 u21 21) u85 85),Z3306,Z3306⟩⟩,⟨⟨Z778,(R Z4474 u36 36),Z778,Z778⟩,⟨(R Z1629 u30 30),Z5181,(R Z1629 u30 30),(R Z1629 u30 30)⟩,⟨Z2758,(R Z6582 u99 99),Z2758,Z2758⟩,⟨Z3531,(R Z7230 u104 104),Z3531,Z3531⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3593,Z7284,(R u65 Z21 65)⟩,⟨(R Z824 u72 72),Z4546,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R Z5353 u36 36),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1735 u33 33) 34) u36 36) u38 38)⟩,⟨Z2801,(R Z6628 u104 104),Z2801,Z2801⟩⟩,⟨⟨Z264,Z3830,Z7478,Z264⟩,⟨(R u94 (R u82 Z1138 82) 94),Z4724,(R u94 (R u82 Z1138 82) 94),(R u94 (R u82 Z1138 82) 94)⟩,⟨(R u108 Z2144 108),(R Z5839 u56 56),(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u121 Z2975 121),(R Z6821 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z560,Z4052,(R Z7806 u104 104),Z560⟩,⟨(R u27 Z1362 27),(R (R Z4825 u8 8) u72 72),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2345,Z6101,Z2345,Z2345⟩,⟨Z3219,(R (R Z6969 u21 21) u85 85),Z3219,Z3219⟩⟩,⟨⟨(R u94 Z711 94),Z4270,(R u94 Z711 94),(R u94 Z711 94)⟩,⟨(R u94 Z1536 94),(R Z4917 u56 56),(R u94 Z1536 94),(R u94 Z1536 94)⟩,⟨Z2488,Z6328,Z2488,Z2488⟩,⟨Z3341,(R Z7142 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3644,(R Z7335 u104 104),(R u1 Z37 1)⟩,⟨(R u82 Z923 82),(R Z4578 u36 36),(R u82 Z923 82),(R u82 Z923 82)⟩,⟨(R u101 Z1892 101),(R Z5468 u36 36),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,Z6714,Z2839,Z2839⟩⟩,⟨⟨(R Z347 u72 72),Z3873,(R (R (R Z7602 u21 21) u85 85) u99 99),(R Z347 u72 72)⟩,⟨Z1194,(R (R Z4759 u8 8) u72 72),Z1194,Z1194⟩,⟨(R Z2222 u99 99),(R Z5871 u56 56),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z6882,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨Z602,Z4118,Z602,Z602⟩,⟨(R u91 Z1384 91),(R (R Z4853 u8 8) u72 72),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2382,Z6176,Z2382,Z2382⟩,⟨Z3264,(R Z7015 u104 104),Z3264,Z3264⟩⟩,⟨⟨Z739,Z4366,Z739,Z739⟩,⟨(R u94 Z1552 94),Z5081,(R u94 Z1552 94),(R u94 Z1552 94)⟩,⟨(R u52 Z2604 52),(R (R (R Z6419 u21 21) u85 85) u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,⟨Z3390,Z7173,Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3708,Z7387,(R u1 Z103 1)⟩,⟨(R u91 Z967 91),Z4620,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1958,(R Z5702 u56 56),Z1958,Z1958⟩,⟨(R (R Z2910 u104 104) u116 116),Z6748,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨Z466,(R (R Z3984 u8 8) u72 72),(R (R Z7652 u99 99) u104 104),Z466⟩,⟨Z1236,(R (R Z4779 u8 8) u72 72),Z1236,Z1236⟩,⟨(R u108 Z2265 108),Z6010,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z3138 121),Z6905,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨Z647,Z4160,Z647,Z647⟩,⟨(R u27 Z1401 27),(R (R (R Z4872 u8 8) u56 56) u72 72),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2427,Z6222,Z2427,Z2427⟩,⟨Z3292,(R Z7045 u104 104),Z3292,Z3292⟩⟩,⟨⟨Z763,Z4442,Z763,Z763⟩,⟨(R u91 Z1591 91),(R Z5161 u56 56),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2700,(R Z6460 u99 99),Z2700,Z2700⟩,⟨Z3463,Z7199,Z3463,Z3463⟩⟩⟩,⟨⟨⟨Z181,Z3758,Z7428,Z181⟩,⟨Z1021,Z4666,Z1021,Z1021⟩,⟨(R (R (R Z2033 u8 8) u36 36) u38 38),(R Z5777 u36 36),(R (R (R Z2033 u8 8) u36 36) u38 38),(R (R (R Z2033 u8 8) u36 36) u38 38)⟩,⟨(R u121 Z2941 121),Z6781,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z508,(R (R Z4016 u8 8) u72 72),(R (R Z7771 u99 99) u104 104),Z508⟩,⟨(R u121 (R u91 Z1293 91) 121),(R (R Z4801 u8 8) u72 72),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2304 101),(R (R Z6051 u21 21) u85 85),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3187,Z6930,Z3187,Z3187⟩⟩,⟨⟨Z684,(R Z4214 u36 36),Z684,Z684⟩,⟨Z1447,(R (R Z4888 u8 8) u72 72),Z1447,Z1447⟩,⟨Z2451,(R Z6262 u104 104),Z2451,Z2451⟩,⟨Z3311,Z7080,Z3311,Z3311⟩⟩,⟨⟨Z784,Z4484,Z784,Z784⟩,⟨Z1640,(R Z5188 u56 56),Z1640,Z1640⟩,⟨(R (R Z2774 u38 38) u56 56),(R Z6595 u99 99),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,⟨Z3546,Z7236,Z3546,Z3546⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3613,(R (R Z7294 u21 21) u85 85),(R u65 Z25 65)⟩,⟨(R Z828 u72 72),(R Z4554 u36 36),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R (R Z1788 u33 33) u36 36),(R Z5379 u36 36),(R (R Z1788 u33 33) u36 36),(R (R Z1788 u33 33) u36 36)⟩,⟨Z2805,Z6664,Z2805,Z2805⟩⟩,⟨⟨(R Z272 u38 38),Z3839,Z7486,(R Z272 u38 38)⟩,⟨Z1148,Z4732,Z1148,Z1148⟩,⟨(R u108 Z2156 108),(R Z5848 u56 56),(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2979 121),(R Z6854 u99 99),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨Z576,Z4078,(R Z7811 u104 104),Z576⟩,⟨(R u27 Z1367 27),(R (R (R Z4834 u8 8) u56 56) u72 72),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2353 u38 38),(R (R Z6117 u21 21) u85 85),(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨Z3239,Z6976,Z3239,Z3239⟩⟩,⟨⟨Z715,Z4286,Z715,Z715⟩,⟨(R u94 Z1540 94),Z5005,(R u94 Z1540 94),(R u94 Z1540 94)⟩,⟨(R u121 Z2529 121),Z6340,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3353,(R Z7147 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3661,(R (R Z7362 u99 99) u104 104),(R u34 (R u1 Z44 1) 34)⟩,⟨(R u82 Z930 82),(R Z4588 u36 36),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R u101 Z1896 101),Z5491,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2854,Z6725,Z2854,Z2854⟩⟩,⟨⟨Z352,Z3879,(R (R (R Z7607 u21 21) u85 85) u104 104),Z352⟩,⟨(R Z1198 u85 85),(R (R (R Z4764 u8 8) u56 56) u72 72),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u108 Z2253 108),Z5961,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u108 Z3090 108),(R (R Z6888 u21 21) u85 85),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u108 Z607 108),Z4126,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1389 91),(R (R Z4857 u8 8) u72 72),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2389,Z6186,Z2389,Z2389⟩,⟨Z3270,Z7026,Z3270,Z3270⟩⟩,⟨⟨Z747,Z4394,Z747,Z747⟩,⟨(R u27 Z1560 27),Z5085,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R Z2642 u116 116),(R (R Z6428 u21 21) u85 85),(R Z2642 u116 116),(R Z2642 u116 116)⟩,⟨Z3417,(R Z7180 u104 104),Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3718,Z7396,(R u65 Z116 65)⟩,⟨(R u91 Z979 91),(R Z4634 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1962 37),Z5735,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u57 Z2929 57),(R Z6756 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z478,(R (R Z3992 u8 8) u72 72),(R Z7658 u99 99),Z478⟩,⟨(R Z1248 u72 72),(R (R Z4783 u8 8) u72 72),(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u108 Z2269 108),Z6028,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z3150 121),Z6912,(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z666,(R Z4176 u56 56),Z666,Z666⟩,⟨Z1420,(R (R Z4876 u8 8) u72 72),Z1420,Z1420⟩,⟨Z2432,Z6230,Z2432,Z2432⟩,⟨Z3298,Z7051,Z3298,Z3298⟩⟩,⟨⟨Z770,(R Z4454 u56 56),Z770,Z770⟩,⟨(R u91 Z1598 91),Z5171,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u37 Z2712 37),Z6486,(R u37 Z2712 37),(R u37 Z2712 37)⟩,⟨Z3472,(R (R (R Z7218 u21 21) u85 85) u99 99),Z3472,Z3472⟩⟩⟩,⟨⟨⟨(R Z189 u72 72),Z3786,(R (R Z7453 u99 99) u104 104),(R Z189 u72 72)⟩,⟨Z1032,(R Z4680 u56 56),Z1032,Z1032⟩,⟨(R u57 Z2067 57),(R (R Z5783 u36 36) u56 56),(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2945 121),Z6788,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z512,(R (R Z4024 u8 8) u72 72),(R Z7782 u99 99),Z512⟩,⟨(R (R Z1328 u18 18) u30 30),(R (R Z4805 u8 8) u72 72),(R (R Z1328 u18 18) u30 30),(R (R Z1328 u18 18) u30 30)⟩,⟨(R u101 Z2313 101),(R Z6070 u104 104),(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u94 Z3194 94),(R Z6938 u104 104),(R u94 Z3194 94),(R u94 Z3194 94)⟩⟩,⟨⟨Z699,Z4226,Z699,Z699⟩,⟨(R (R Z1472 u21 21) u30 30),(R (R (R Z4894 u8 8) u56 56) u72 72),(R (R Z1472 u21 21) u30 30),(R (R Z1472 u21 21) u30 30)⟩,⟨(R Z2461 u44 44),Z6276,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3316,(R (R (R Z7099 u21 21) u85 85) u104 104),Z3316,Z3316⟩⟩,⟨⟨Z793,(R Z4500 u56 56),Z793,Z793⟩,⟨(R u94 Z1645 94),Z5293,(R u94 Z1645 94),(R u94 Z1645 94)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z6605 u104 104),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,⟨Z3566,(R Z7262 u99 99),Z3566,Z3566⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3575,(R Z7269 u104 104),(R u1 Z4 1)⟩,⟨(R Z803 u8 8),Z4526,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1651,Z5302,Z1651,Z1651⟩,⟨Z2793,(R Z6612 u104 104),Z2793,Z2793⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),Z3811,(R Z7462 u104 104),(R u37 (R u1 Z201 1) 37)⟩,⟨(R (R (R Z1120 u18 18) u21 21) u30 30),Z4702,(R (R (R Z1120 u18 18) u21 21) u30 30),(R (R (R Z1120 u18 18) u21 21) u30 30)⟩,⟨(R u121 Z2109 121),(R Z5798 u56 56),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u57 Z2952 57),(R (R (R Z6809 u21 21) u85 85) u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨(R u91 Z544 91),(R (R (R Z4036 u8 8) u56 56) u72 72),(R Z7789 u99 99),(R u91 Z544 91)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R (R Z4814 u8 8) u72 72),(R u94 (R u82 Z1344 82) 94),(R u94 (R u82 Z1344 82) 94)⟩,⟨Z2325,Z6084,Z2325,Z2325⟩,⟨(R u94 Z3200 94),Z6945,(R u94 Z3200 94),(R u94 Z3200 94)⟩⟩,⟨⟨Z704,Z4250,Z704,Z704⟩,⟨(R u94 Z1528 94),(R (R (R Z4899 u8 8) u56 56) u72 72),(R u94 Z1528 94),(R u94 Z1528 94)⟩,⟨(R u108 Z2468 108),(R (R Z6300 u21 21) u85 85),(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3326,(R (R Z7106 u21 21) u85 85),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3632,(R (R (R Z7324 u21 21) u85 85) u104 104),(R u65 Z30 65)⟩,⟨(R u82 Z910 82),(R Z4564 u36 36),(R u82 Z910 82),(R u82 Z910 82)⟩,⟨(R u37 Z1880 37),(R Z5404 u56 56),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2827 u56 56),Z6678,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨Z298,Z3859,(R (R Z7573 u21 21) u85 85),Z298⟩,⟨(R Z1170 u21 21),(R (R Z4751 u8 8) u72 72),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z2181,(R Z5853 u56 56),Z2181,Z2181⟩,⟨(R u57 (R u27 Z3003 27) 57),(R Z6862 u104 104),(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4094,Z7835,(R Z590 u44 44)⟩,⟨(R u27 Z1377 27),(R (R Z4843 u8 8) u72 72),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2374,(R Z6136 u99 99),Z2374,Z2374⟩,⟨Z3251,(R Z7006 u99 99),Z3251,Z3251⟩⟩,⟨⟨Z725,(R Z4300 u56 56),Z725,Z725⟩,⟨(R u94 Z1545 94),(R Z5053 u56 56),(R u94 Z1545 94),(R u94 Z1545 94)⟩,⟨(R u52 (R u34 Z2555 34) 52),(R (R Z6402 u21 21) u85 85),(R u52 (R u34 Z2555 34) 52),(R u52 (R u34 Z2555 34) 52)⟩,⟨Z3376,Z7161,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3689,(R Z7371 u104 104),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z935 82),Z4600,(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u101 Z1902 101),(R Z5538 u56 56),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨Z2887,Z6731,Z2887,Z2887⟩⟩,⟨⟨(R u65 Z437 65),Z3886,(R (R Z7620 u21 21) u85 85),(R u65 Z437 65)⟩,⟨Z1206,(R (R Z4770 u8 8) u72 72),Z1206,Z1206⟩,⟨(R u108 Z2258 108),(R (R Z5978 u21 21) u85 85),(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z3110 57),Z6896,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩,⟨⟨Z612,Z4142,Z612,Z612⟩,⟨Z1394,(R (R (R Z4863 u8 8) u36 36) u72 72),Z1394,Z1394⟩,⟨Z2403,(R Z6202 u104 104),Z2403,Z2403⟩,⟨Z3280,Z7035,Z3280,Z3280⟩⟩,⟨⟨Z754,Z4426,Z754,Z754⟩,⟨(R u27 Z1571 27),Z5141,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u52 Z2651 52),(R (R Z6440 u21 21) u85 85),(R u52 Z2651 52),(R u52 Z2651 52)⟩,⟨Z3437,Z7187,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R (R Z163 u8 8) u36 36),Z3743,(R (R Z7417 u21 21) u85 85),(R (R Z163 u8 8) u36 36)⟩,⟨(R u52 Z999 52),Z4650,(R u52 Z999 52),(R u52 Z999 52)⟩,⟨(R u37 Z1973 37),(R Z5749 u56 56),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2934 121),(R (R Z6766 u21 21) u85 85),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z488,(R (R Z4002 u8 8) u72 72),Z7673,Z488⟩,⟨(R Z1253 u72 72),(R (R Z4790 u8 8) u72 72),(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u108 Z2274 108),Z6036,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z3172,(R (R Z6919 u21 21) u85 85),Z3172,Z3172⟩⟩,⟨⟨Z672,Z4186,Z672,Z672⟩,⟨(R u91 Z1425 91),(R (R Z4881 u8 8) u72 72),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2438,(R (R Z6242 u21 21) u85 85),Z2438,Z2438⟩,⟨Z3303,(R Z7060 u104 104),Z3303,Z3303⟩⟩,⟨⟨Z775,Z4466,Z775,Z775⟩,⟨Z1626,Z5178,Z1626,Z1626⟩,⟨(R u101 Z2738 101),(R Z6578 u99 99),(R u101 Z2738 101),(R u101 Z2738 101)⟩,⟨Z3514,(R (R Z7225 u21 21) u85 85),Z3514,Z3514⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3586,Z7280,(R (R u1 Z18 1) u33 33)⟩,⟨Z815,(R Z4538 u56 56),Z815,Z815⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z5309 u56 56),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2797,(R Z6624 u104 104),Z2797,Z2797⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3820,Z7474,(R u101 (R u65 Z233 65) 101)⟩,⟨(R u94 Z1135 94),(R Z4717 u56 56),(R u94 Z1135 94),(R u94 Z1135 94)⟩,⟨(R u34 Z2134 34),(R Z5812 u56 56),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u57 Z2956 57),(R (R Z6815 u21 21) u85 85),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z4044 u8 8) u72 72),(R Z7796 u99 99),(R u91 Z555 91)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R (R (R Z4822 u8 8) u56 56) u72 72),(R u94 (R u82 Z1351 82) 94),(R u94 (R u82 Z1351 82) 94)⟩,⟨Z2336,Z6096,Z2336,Z2336⟩,⟨(R u94 Z3204 94),(R (R Z6965 u21 21) u85 85),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨Z708,Z4262,Z708,Z708⟩,⟨(R u94 Z1533 94),(R (R Z4903 u8 8) u72 72),(R u94 Z1533 94),(R u94 Z1533 94)⟩,⟨Z2477,(R Z6317 u104 104),Z2477,Z2477⟩,⟨Z3337,Z7113,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3639,(R (R Z7330 u21 21) u85 85),(R u65 Z34 65)⟩,⟨(R u82 Z920 82),(R Z4572 u36 36),(R u82 Z920 82),(R u82 Z920 82)⟩,⟨(R u101 Z1889 101),(R Z5450 u56 56),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨Z2834,Z6708,Z2834,Z2834⟩⟩,⟨⟨(R Z323 u8 8),Z3863,(R (R (R (R Z7597 u21 21) u85 85) u99 99) u104 104),(R Z323 u8 8)⟩,⟨Z1183,(R (R Z4756 u8 8) u72 72),Z1183,Z1183⟩,⟨(R u108 Z2197 108),(R Z5865 u56 56),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),Z6873,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨Z596,(R Z4108 u56 56),Z7846,Z596⟩,⟨(R u91 Z1381 91),(R (R Z4847 u8 8) u72 72),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2379,Z6170,Z2379,Z2379⟩,⟨Z3260,(R Z7011 u104 104),Z3260,Z3260⟩⟩,⟨⟨Z735,Z4342,Z735,Z735⟩,⟨(R u94 Z1549 94),(R Z5069 u56 56),(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨Z2594,(R (R (R Z6416 u21 21) u85 85) u99 99),Z2594,Z2594⟩,⟨Z3384,Z7170,Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3694,(R Z7376 u104 104),(R u1 Z90 1)⟩,⟨(R u27 Z947 27),Z4614,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨(R u101 Z1940 101),(R Z5676 u56 56),(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨(R (R Z2906 u104 104) u116 116),Z6736,(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u65 Z450 65),(R (R Z3978 u8 8) u72 72),(R (R Z7625 u21 21) u85 85),(R u65 Z450 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R (R Z4776 u8 8) u72 72),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2262 108),(R Z5997 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z3132 121),Z6901,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨Z640,(R Z4152 u36 36),Z640,Z640⟩,⟨(R u27 Z1398 27),(R (R (R Z4867 u8 8) u36 36) u72 72),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2416,Z6212,Z2416,Z2416⟩,⟨(R Z3289 u56 56),(R (R Z7040 u21 21) u85 85),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z759,Z4436,Z759,Z759⟩,⟨(R u91 Z1585 91),(R (R Z5153 u36 36) u56 56),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R Z6446 u21 21) u85 85),(R (R u52 (R Z2670 u36 36) 52) u56 56),(R (R u52 (R Z2670 u36 36) 52) u56 56)⟩,⟨Z3446,(R Z7194 u104 104),Z3446,Z3446⟩⟩⟩,⟨⟨⟨Z175,Z3752,(R (R Z7422 u21 21) u85 85),Z175⟩,⟨(R Z1010 u18 18),(R Z4658 u56 56),(R Z1010 u18 18),(R Z1010 u18 18)⟩,⟨(R u101 Z2000 101),(R Z5774 u36 36),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2938 121),Z6774,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z501,(R (R (R Z4010 u8 8) u36 36) u72 72),Z7680,Z501⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z4796 u8 8) u72 72),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u37 Z2285 37),Z6044,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R Z3182 u30 30),Z6926,(R Z3182 u30 30),(R Z3182 u30 30)⟩⟩,⟨⟨Z678,Z4204,Z678,Z678⟩,⟨(R u91 Z1429 91),(R (R (R Z4885 u8 8) u56 56) u72 72),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2445,(R Z6258 u99 99),Z2445,Z2445⟩,⟨Z3307,(R Z7074 u104 104),Z3307,Z3307⟩⟩,⟨⟨Z780,(R Z4476 u36 36),Z780,Z780⟩,⟨(R u94 Z1634 94),(R Z5183 u56 56),(R u94 Z1634 94),(R u94 Z1634 94)⟩,⟨Z2760,(R Z6584 u99 99),Z2760,Z2760⟩,⟨Z3534,Z7232,Z3534,Z3534⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3594,Z7285,(R u65 Z22 65)⟩,⟨(R Z825 u72 72),Z4548,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R Z5376 u36 36),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2802,Z6654,Z2802,Z2802⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z3833,Z7480,(R (R Z269 u8 8) u38 38)⟩,⟨(R u94 (R u82 Z1139 82) 94),Z4726,(R u94 (R u82 Z1139 82) 94),(R u94 (R u82 Z1139 82) 94)⟩,⟨(R u108 Z2147 108),(R Z5843 u56 56),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u121 Z2976 121),Z6826,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨Z565,Z4058,(R Z7807 u104 104),Z565⟩,⟨(R u27 Z1363 27),(R (R (R Z4828 u8 8) u36 36) u72 72),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2348,Z6102,Z2348,Z2348⟩,⟨Z3231,(R (R Z6970 u21 21) u85 85),Z3231,Z3231⟩⟩,⟨⟨Z712,(R Z4274 u36 36),Z712,Z712⟩,⟨(R u94 Z1537 94),Z4924,(R u94 Z1537 94),(R u94 Z1537 94)⟩,⟨(R u57 Z2490 57),Z6329,(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3343,(R Z7143 u99 99),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3645,Z7337,(R u34 (R u1 Z39 1) 34)⟩,⟨(R u82 Z924 82),(R Z4580 u36 36),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 Z1893 101),(R Z5470 u36 36),(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2840,Z6715,Z2840,Z2840⟩⟩,⟨⟨(R Z348 u72 72),Z3874,(R (R (R Z7603 u21 21) u85 85) u99 99),(R Z348 u72 72)⟩,⟨(R Z1195 u85 85),(R (R Z4761 u8 8) u72 72),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2250 108),Z5890,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨Z3052,Z6883,Z3052,Z3052⟩⟩,⟨⟨(R u108 Z604 108),Z4120,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u91 Z1385 91),(R (R Z4854 u8 8) u72 72),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2383,(R (R Z6181 u21 21) u85 85),Z2383,Z2383⟩,⟨Z3265,Z7022,Z3265,Z3265⟩⟩,⟨⟨Z742,Z4374,Z742,Z742⟩,⟨(R u27 Z1554 27),Z5082,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2620,(R (R (R Z6420 u21 21) u85 85) u104 104),Z2620,Z2620⟩,⟨Z3412,(R (R Z7175 u21 21) u85 85),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3710,Z7389,(R u1 Z104 1)⟩,⟨(R u91 Z970 91),Z4622,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1959 37),(R Z5703 u56 56),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R (R Z2911 u104 104) u116 116),Z6749,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨Z471,(R (R Z3986 u8 8) u72 72),(R Z7654 u99 99),Z471⟩,⟨Z1240,(R (R (R Z4780 u8 8) u56 56) u72 72),Z1240,Z1240⟩,⟨(R u108 Z2266 108),Z6018,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z3142 121),(R Z6908 u99 99),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨Z656,Z4162,Z656,Z656⟩,⟨(R u27 Z1402 27),(R (R Z4873 u8 8) u72 72),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2429,Z6223,Z2429,Z2429⟩,⟨Z3293,Z7047,Z3293,Z3293⟩⟩,⟨⟨Z764,Z4444,Z764,Z764⟩,⟨(R u91 Z1592 91),Z5163,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u37 Z2703 37),(R Z6464 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,⟨Z3465,Z7200,Z3465,Z3465⟩⟩⟩,⟨⟨⟨Z182,Z3760,Z7429,Z182⟩,⟨(R u82 Z1026 82),Z4668,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R Z5778 u36 36),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2034 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2942 121),(R Z6784 u99 99),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z509,(R (R Z4018 u8 8) u72 72),(R (R Z7773 u99 99) u104 104),Z509⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z4802 u8 8) u72 72),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2307 101),(R (R Z6052 u21 21) u85 85),(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u94 Z3188 94),Z6931,(R u94 Z3188 94),(R u94 Z3188 94)⟩⟩,⟨⟨Z686,Z4218,Z686,Z686⟩,⟨(R (R Z1468 u21 21) u30 30),(R (R (R Z4890 u8 8) u56 56) u72 72),(R (R Z1468 u21 21) u30 30),(R (R Z1468 u21 21) u30 30)⟩,⟨Z2455,(R Z6264 u104 104),Z2455,Z2455⟩,⟨Z3313,Z7081,Z3313,Z3313⟩⟩,⟨⟨Z787,Z4486,Z787,Z787⟩,⟨Z1642,(R Z5189 u56 56),Z1642,Z1642⟩,⟨(R (R Z2776 u38 38) u56 56),(R Z6596 u99 99),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,⟨Z3550,(R (R Z7257 u99 99) u104 104),Z3550,Z3550⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3615,Z7301,(R u65 Z26 65)⟩,⟨(R Z829 u72 72),(R Z4556 u36 36),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R (R Z1789 u33 33) u36 36),(R Z5380 u36 36),(R (R Z1789 u33 33) u36 36),(R (R Z1789 u33 33) u36 36)⟩,⟨Z2806,Z6666,Z2806,Z2806⟩⟩,⟨⟨(R Z294 u72 72),Z3840,Z7487,(R Z294 u72 72)⟩,⟨Z1154,(R (R (R Z4741 u8 8) u36 36) u72 72),Z1154,Z1154⟩,⟨(R u108 Z2159 108),(R Z5849 u56 56),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2980 121),(R Z6855 u99 99),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z579,(R Z4082 u36 36),(R Z7815 u104 104),Z579⟩,⟨(R u27 Z1368 27),(R (R Z4836 u8 8) u72 72),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2354 u38 38),(R (R Z6118 u21 21) u85 85),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3240,Z6977,Z3240,Z3240⟩⟩,⟨⟨(R u94 Z716 94),Z4288,(R u94 Z716 94),(R u94 Z716 94)⟩,⟨(R u94 Z1541 94),(R Z5032 u56 56),(R u94 Z1541 94),(R u94 Z1541 94)⟩,⟨Z2537,Z6342,Z2537,Z2537⟩,⟨Z3359,(R Z7149 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3663,(R Z7364 u99 99),(R u65 Z62 65)⟩,⟨(R u82 Z931 82),Z4590,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨(R u101 Z1897 101),(R Z5504 u56 56),(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨Z2855,Z6726,Z2855,Z2855⟩⟩,⟨⟨Z406,Z3880,(R (R (R Z7609 u21 21) u85 85) u104 104),Z406⟩,⟨(R Z1200 u85 85),(R (R Z4765 u8 8) u72 72),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2254 108),Z5962,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u108 Z3094 108),Z6889,(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩,⟨⟨Z608,Z4128,Z608,Z608⟩,⟨(R u91 Z1390 91),(R (R Z4858 u8 8) u72 72),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2392,(R Z6197 u99 99),Z2392,Z2392⟩,⟨Z3271,Z7028,Z3271,Z3271⟩⟩,⟨⟨Z750,Z4396,Z750,Z750⟩,⟨(R u27 Z1564 27),(R Z5098 u56 56),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R (R Z2644 u99 99) u116 116),(R (R Z6429 u21 21) u85 85),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,⟨Z3420,Z7182,Z3420,Z3420⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3719,Z7397,(R u65 Z117 65)⟩,⟨(R u91 Z980 91),(R Z4636 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u37 Z1969 37),Z5736,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2930 121),Z6758,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z480,(R (R Z3994 u8 8) u72 72),(R Z7661 u104 104),Z480⟩,⟨Z1249,(R (R Z4784 u8 8) u72 72),Z1249,Z1249⟩,⟨(R u108 Z2270 108),Z6030,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨Z3155,Z6914,Z3155,Z3155⟩⟩,⟨⟨Z668,Z4178,Z668,Z668⟩,⟨(R u91 Z1421 91),(R (R Z4877 u8 8) u72 72),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2433,Z6232,Z2433,Z2433⟩,⟨Z3299,Z7052,Z3299,Z3299⟩⟩,⟨⟨Z771,(R Z4456 u56 56),Z771,Z771⟩,⟨Z1606,Z5172,Z1606,Z1606⟩,⟨(R u37 Z2714 37),Z6488,(R u37 Z2714 37),(R u37 Z2714 37)⟩,⟨Z3475,(R (R (R Z7219 u21 21) u85 85) u104 104),Z3475,Z3475⟩⟩⟩,⟨⟨⟨(R Z190 u72 72),Z3793,(R Z7455 u99 99),(R Z190 u72 72)⟩,⟨(R Z1040 u116 116),Z4684,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u121 Z2096 121),(R (R Z5784 u36 36) u56 56),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R u57 Z2947 57),Z6790,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u27 Z518 27),(R (R Z4026 u8 8) u72 72),(R Z7784 u99 99),(R u27 Z518 27)⟩,⟨(R (R Z1329 u18 18) u30 30),(R (R Z4806 u8 8) u72 72),(R (R Z1329 u18 18) u30 30),(R (R Z1329 u18 18) u30 30)⟩,⟨(R u101 Z2316 101),(R Z6072 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,Z6940,Z3196,Z3196⟩⟩,⟨⟨(R u94 Z700 94),Z4228,(R u94 Z700 94),(R u94 Z700 94)⟩,⟨(R u94 Z1476 94),(R (R Z4895 u8 8) u72 72),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R u108 Z2462 108),Z6282,(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3317,(R (R Z7101 u21 21) u85 85),Z3317,Z3317⟩⟩,⟨⟨Z796,Z4512,Z796,Z796⟩,⟨(R u94 Z1646 94),(R Z5294 u56 56),(R u94 Z1646 94),(R u94 Z1646 94)⟩,⟨Z2781,(R Z6607 u104 104),Z2781,Z2781⟩,⟨Z3569,(R Z7263 u99 99),Z3569,Z3569⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3577,(R Z7270 u104 104),(R u1 Z5 1)⟩,⟨Z804,Z4528,Z804,Z804⟩,⟨Z1652,(R Z5303 u56 56),Z1652,Z1652⟩,⟨Z2794,(R Z6618 u104 104),Z2794,Z2794⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z3813,(R Z7463 u104 104),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u94 (R u82 Z1132 82) 94),(R Z4712 u56 56),(R u94 (R u82 Z1132 82) 94),(R u94 (R u82 Z1132 82) 94)⟩,⟨Z2112,(R Z5803 u56 56),Z2112,Z2112⟩,⟨(R u57 Z2953 57),(R (R (R Z6810 u21 21) u85 85) u104 104),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z4038 u8 8) u72 72),(R Z7790 u99 99),(R u91 Z546 91)⟩,⟨(R u94 Z1345 94),(R (R Z4815 u8 8) u72 72),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨Z2329,Z6090,Z2329,Z2329⟩,⟨Z3201,(R (R Z6959 u21 21) u85 85),Z3201,Z3201⟩⟩,⟨⟨(R u94 Z705 94),Z4252,(R u94 Z705 94),(R u94 Z705 94)⟩,⟨(R u94 Z1529 94),(R (R (R Z4900 u8 8) u56 56) u72 72),(R u94 Z1529 94),(R u94 Z1529 94)⟩,⟨Z2471,Z6301,Z2471,Z2471⟩,⟨Z3327,(R Z7109 u99 99),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3633,(R (R Z7326 u21 21) u85 85),(R u65 Z31 65)⟩,⟨(R u82 Z911 82),(R Z4566 u36 36),(R u82 Z911 82),(R u82 Z911 82)⟩,⟨(R u37 Z1881 37),(R Z5408 u56 56),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2829 u56 56),Z6688,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨Z300,Z3860,(R (R Z7575 u21 21) u85 85),Z300⟩,⟨Z1180,(R (R Z4752 u8 8) u72 72),Z1180,Z1180⟩,⟨Z2188,(R Z5857 u56 56),Z2188,Z2188⟩,⟨(R u57 (R u27 Z3012 27) 57),Z6869,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4096,Z7836,(R Z591 u44 44)⟩,⟨(R u91 Z1378 91),(R (R Z4844 u8 8) u72 72),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2376,Z6146,Z2376,Z2376⟩,⟨Z3257,(R Z7007 u99 99),Z3257,Z3257⟩⟩,⟨⟨Z726,Z4306,Z726,Z726⟩,⟨(R u94 Z1546 94),Z5065,(R u94 Z1546 94),(R u94 Z1546 94)⟩,⟨(R u82 Z2574 82),(R (R Z6404 u21 21) u85 85),(R u82 Z2574 82),(R u82 Z2574 82)⟩,⟨Z3378,Z7162,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3690,(R Z7372 u104 104),(R u82 (R u65 Z69 65) 82)⟩,⟨Z936,Z4602,Z936,Z936⟩,⟨(R u101 Z1903 101),(R Z5568 u56 56),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨Z2889,Z6732,Z2889,Z2889⟩⟩,⟨⟨(R u65 Z441 65),Z3891,(R (R Z7621 u21 21) u85 85),(R u65 Z441 65)⟩,⟨Z1212,(R (R Z4771 u8 8) u72 72),Z1212,Z1212⟩,⟨(R u108 Z2259 108),(R (R Z5980 u21 21) u85 85),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u57 Z3111 57),Z6898,(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨Z618,Z4144,Z618,Z618⟩,⟨(R u27 Z1395 27),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2406,(R Z6204 u104 104),Z2406,Z2406⟩,⟨Z3283,Z7036,Z3283,Z3283⟩⟩,⟨⟨Z755,(R Z4430 u36 36),Z755,Z755⟩,⟨(R u27 Z1572 27),(R Z5148 u36 36),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R u52 Z2656 52),(R (R Z6441 u21 21) u85 85),(R u52 Z2656 52),(R u52 Z2656 52)⟩,⟨Z3439,(R (R Z7189 u21 21) u85 85),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R (R Z164 u8 8) u36 36),Z3746,(R (R Z7418 u21 21) u85 85),(R (R Z164 u8 8) u36 36)⟩,⟨(R u52 Z1007 52),Z4652,(R u52 Z1007 52),(R u52 Z1007 52)⟩,⟨(R u37 Z1974 37),(R (R Z5757 u36 36) u56 56),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2935 121),Z6767,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z497,(R (R Z4004 u8 8) u72 72),Z7675,Z497⟩,⟨Z1254,(R (R Z4791 u8 8) u72 72),Z1254,Z1254⟩,⟨(R u108 Z2275 108),Z6038,(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨Z3175,Z6920,Z3175,Z3175⟩⟩,⟨⟨Z673,Z4188,Z673,Z673⟩,⟨(R u91 Z1426 91),(R (R Z4882 u8 8) u72 72),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2439,(R (R Z6244 u21 21) u85 85),Z2439,Z2439⟩,⟨Z3304,Z7065,Z3304,Z3304⟩⟩,⟨⟨Z776,Z4468,Z776,Z776⟩,⟨(R Z1627 u30 30),(R Z5179 u56 56),(R Z1627 u30 30),(R Z1627 u30 30)⟩,⟨(R u101 Z2740 101),(R Z6580 u99 99),(R u101 Z2740 101),(R u101 Z2740 101)⟩,⟨Z3527,(R (R Z7226 u21 21) u85 85),Z3527,Z3527⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3589,Z7281,(R u65 Z19 65)⟩,⟨Z819,Z4542,Z819,Z819⟩,⟨(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),Z5320,(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1733 u33 33) 34) u36 36) u38 38)⟩,⟨Z2798,(R Z6625 u104 104),Z2798,Z2798⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3823,Z7476,(R u101 (R u65 Z238 65) 101)⟩,⟨(R u94 Z1136 94),(R Z4720 u56 56),(R u94 Z1136 94),(R u94 Z1136 94)⟩,⟨(R u34 Z2135 34),(R Z5819 u56 56),(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u121 Z2973 121),(R (R Z6816 u21 21) u85 85),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z4046 u8 8) u72 72),(R Z7803 u104 104),(R u91 Z557 91)⟩,⟨(R u94 Z1352 94),(R (R Z4823 u8 8) u72 72),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨Z2341,Z6098,Z2341,Z2341⟩,⟨Z3205,(R (R Z6966 u21 21) u85 85),Z3205,Z3205⟩⟩,⟨⟨(R u94 Z709 94),Z4264,(R u94 Z709 94),(R u94 Z709 94)⟩,⟨(R u94 Z1534 94),Z4910,(R u94 Z1534 94),(R u94 Z1534 94)⟩,⟨(R u108 Z2480 108),(R Z6318 u104 104),(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3339,(R Z7139 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z35,Z3641,(R (R Z7331 u21 21) u85 85),Z35⟩,⟨(R u82 Z921 82),(R (R Z4574 u36 36) u56 56),(R u82 Z921 82),(R u82 Z921 82)⟩,⟨(R u101 Z1890 101),Z5453,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2837,Z6711,Z2837,Z2837⟩⟩,⟨⟨(R Z324 u8 8),Z3866,(R (R (R Z7599 u21 21) u85 85) u99 99),(R Z324 u8 8)⟩,⟨Z1184,(R (R Z4757 u8 8) u72 72),Z1184,Z1184⟩,⟨(R u108 Z2203 108),(R Z5869 u56 56),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z6875,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R u108 Z598 108),Z4114,Z7848,(R u108 Z598 108)⟩,⟨(R u91 Z1382 91),(R (R (R Z4849 u8 8) u36 36) u72 72),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2380,Z6172,Z2380,Z2380⟩,⟨Z3262,(R Z7013 u104 104),Z3262,Z3262⟩⟩,⟨⟨Z737,Z4350,Z737,Z737⟩,⟨(R u94 Z1550 94),Z5072,(R u94 Z1550 94),(R u94 Z1550 94)⟩,⟨(R u52 Z2597 52),(R (R (R Z6417 u21 21) u85 85) u104 104),(R u52 Z2597 52),(R u52 Z2597 52)⟩,⟨Z3385,Z7171,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3696,Z7383,(R u1 Z92 1)⟩,⟨(R u27 Z954 27),Z4616,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1941 101),(R Z5689 u56 56),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨(R (R Z2908 u104 104) u116 116),(R Z6740 u104 104),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨Z455,(R (R Z3980 u8 8) u72 72),(R (R Z7630 u21 21) u85 85),Z455⟩,⟨(R (R Z1227 u8 8) u56 56),(R (R Z4777 u8 8) u72 72),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2263 108),Z6006,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z3136 121),Z6902,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨Z642,Z4154,Z642,Z642⟩,⟨(R u27 Z1399 27),(R (R Z4869 u8 8) u72 72),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2418,Z6214,Z2418,Z2418⟩,⟨(R Z3290 u56 56),Z7041,(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨Z760,Z4438,Z760,Z760⟩,⟨(R u91 Z1586 91),(R Z5154 u36 36),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R Z6448 u21 21) u85 85),(R (R u52 (R Z2672 u36 36) 52) u56 56),(R (R u52 (R Z2672 u36 36) 52) u56 56)⟩,⟨Z3449,Z7196,Z3449,Z3449⟩⟩⟩,⟨⟨⟨Z176,Z3754,(R Z7425 u99 99),Z176⟩,⟨(R u82 Z1016 82),(R Z4660 u56 56),(R u82 Z1016 82),(R u82 Z1016 82)⟩,⟨(R (R Z2009 u99 99) u104 104),(R (R Z5775 u36 36) u56 56),(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2939 121),Z6776,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z506,(R (R (R Z4012 u8 8) u36 36) u72 72),Z7685,Z506⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z4797 u8 8) u72 72),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u37 Z2290 37),(R (R Z6049 u21 21) u85 85),(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R Z3183 u30 30),Z6927,(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨Z680,Z4206,Z680,Z680⟩,⟨(R u91 Z1430 91),(R (R Z4886 u8 8) u72 72),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2449,(R Z6260 u99 99),Z2449,Z2449⟩,⟨Z3308,Z7076,Z3308,Z3308⟩⟩,⟨⟨Z781,Z4478,Z781,Z781⟩,⟨(R u94 Z1635 94),Z5184,(R u94 Z1635 94),(R u94 Z1635 94)⟩,⟨Z2762,(R Z6590 u99 99),Z2762,Z2762⟩,⟨Z3538,Z7233,Z3538,Z3538⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3595,Z7290,(R u65 Z23 65)⟩,⟨Z826,Z4550,Z826,Z826⟩,⟨(R (R Z1786 u33 33) u36 36),(R Z5377 u36 36),(R (R Z1786 u33 33) u36 36),(R (R Z1786 u33 33) u36 36)⟩,⟨Z2803,Z6656,Z2803,Z2803⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3835,Z7481,(R (R Z270 u8 8) u38 38)⟩,⟨(R u82 Z1140 82),Z4728,(R u82 Z1140 82),(R u82 Z1140 82)⟩,⟨Z2150,Z5845,Z2150,Z2150⟩,⟨(R u121 Z2977 121),(R (R Z6848 u99 99) u104 104),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨Z567,Z4062,(R Z7809 u104 104),Z567⟩,⟨(R u27 Z1365 27),(R (R Z4831 u8 8) u72 72),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2350 u38 38),Z6103,(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3233,(R Z6973 u99 99),Z3233,Z3233⟩⟩,⟨⟨(R u94 Z713 94),(R Z4276 u36 36),(R u94 Z713 94),(R u94 Z713 94)⟩,⟨(R u94 Z1538 94),(R Z4962 u56 56),(R u94 Z1538 94),(R u94 Z1538 94)⟩,⟨(R u57 Z2503 57),Z6332,(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3351,(R Z7144 u99 99),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3647,Z7338,(R u1 Z40 1)⟩,⟨(R u82 Z925 82),(R Z4584 u36 36),(R u82 Z925 82),(R u82 Z925 82)⟩,⟨(R u101 Z1894 101),Z5474,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2841,(R (R Z6718 u21 21) u85 85),Z2841,Z2841⟩⟩,⟨⟨(R Z349 u72 72),Z3875,(R (R (R Z7604 u21 21) u85 85) u99 99),(R Z349 u72 72)⟩,⟨(R Z1196 u85 85),(R (R Z4762 u8 8) u72 72),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2251 108),Z5954,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u52 Z3070 52),Z6884,(R u52 Z3070 52),(R u52 Z3070 52)⟩⟩,⟨⟨Z605,Z4122,Z605,Z605⟩,⟨(R u91 Z1387 91),(R (R (R Z4855 u8 8) u56 56) u72 72),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2386,(R (R Z6182 u21 21) u85 85),Z2386,Z2386⟩,⟨Z3267,Z7024,Z3267,Z3267⟩⟩,⟨⟨Z744,Z4386,Z744,Z744⟩,⟨(R u27 Z1558 27),Z5083,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2633,(R (R Z6425 u21 21) u85 85),Z2633,Z2633⟩,⟨Z3413,Z7176,Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z113,Z3713,Z7390,Z113⟩,⟨(R u91 Z971 91),Z4624,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1960 37),(R Z5711 u36 36),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2915 57),(R (R Z6751 u21 21) u85 85),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨Z472,(R (R Z3988 u8 8) u72 72),(R Z7655 u99 99),Z472⟩,⟨Z1242,(R (R Z4781 u8 8) u72 72),Z1242,Z1242⟩,⟨(R u108 Z2267 108),Z6020,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z3143 121),(R Z6909 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z657,Z4164,Z657,Z657⟩,⟨(R u27 Z1403 27),(R (R Z4874 u8 8) u72 72),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2430,Z6224,Z2430,Z2430⟩,⟨Z3294,Z7048,Z3294,Z3294⟩⟩,⟨⟨Z765,Z4446,Z765,Z765⟩,⟨(R u91 Z1596 91),Z5165,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u37 Z2706 37),Z6470,(R u37 Z2706 37),(R u37 Z2706 37)⟩,⟨Z3469,Z7201,Z3469,Z3469⟩⟩⟩,⟨⟨⟨Z187,Z3763,Z7431,Z187⟩,⟨(R u82 Z1027 82),Z4670,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z5779 u36 36) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2943 121),(R Z6785 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z510,(R (R Z4020 u8 8) u72 72),(R (R Z7774 u99 99) u104 104),Z510⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R (R Z4803 u8 8) u36 36) u72 72),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2310 101),(R Z6066 u99 99),(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3192,(R (R Z6933 u21 21) u85 85),Z3192,Z3192⟩⟩,⟨⟨Z689,Z4220,Z689,Z689⟩,⟨(R (R Z1469 u21 21) u30 30),(R (R Z4891 u8 8) u72 72),(R (R Z1469 u21 21) u30 30),(R (R Z1469 u21 21) u30 30)⟩,⟨(R Z2458 u44 44),Z6270,(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3314,(R (R Z7095 u21 21) u85 85),Z3314,Z3314⟩⟩,⟨⟨Z789,Z4488,Z789,Z789⟩,⟨(R u94 Z1643 94),Z5190,(R u94 Z1643 94),(R u94 Z1643 94)⟩,⟨(R (R Z2777 u38 38) u56 56),(R Z6598 u99 99),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,⟨Z3563,(R Z7259 u99 99),Z3563,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3616,Z7304,(R u65 Z27 65)⟩,⟨(R (R Z852 u18 18) u21 21),(R Z4558 u36 36),(R (R Z852 u18 18) u21 21),(R (R Z852 u18 18) u21 21)⟩,⟨(R Z1791 u33 33),(R Z5381 u36 36),(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2819,Z6668,Z2819,Z2819⟩⟩,⟨⟨(R Z295 u72 72),Z3841,(R (R (R Z7569 u21 21) u85 85) u99 99),(R Z295 u72 72)⟩,⟨Z1156,(R (R Z4744 u8 8) u72 72),Z1156,Z1156⟩,⟨Z2162,Z5850,Z2162,Z2162⟩,⟨(R u121 Z2981 121),(R Z6857 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨(R Z587 u44 44),(R Z4084 u36 36),(R Z7816 u104 104),(R Z587 u44 44)⟩,⟨(R u27 Z1369 27),(R (R (R Z4839 u8 8) u36 36) u72 72),(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2355 u38 38),Z6122,(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨Z3245,(R (R Z7001 u99 99) u104 104),Z3245,Z3245⟩⟩,⟨⟨(R u94 Z717 94),Z4290,(R u94 Z717 94),(R u94 Z717 94)⟩,⟨(R u94 Z1542 94),Z5037,(R u94 Z1542 94),(R u94 Z1542 94)⟩,⟨Z2541,Z6344,Z2541,Z2541⟩,⟨Z3372,(R Z7150 u104 104),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3665,(R Z7365 u99 99),(R u65 Z63 65)⟩,⟨(R u82 Z932 82),Z4592,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨(R u101 Z1898 101),(R Z5505 u56 56),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2856,Z6728,Z2856,Z2856⟩⟩,⟨⟨(R u1 Z411 1),Z3881,(R (R (R Z7610 u21 21) u85 85) u104 104),(R u1 Z411 1)⟩,⟨Z1201,(R (R Z4766 u8 8) u72 72),Z1201,Z1201⟩,⟨(R u108 Z2255 108),Z5965,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R Z3100 u116 116),(R Z6892 u99 99),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u108 Z609 108),Z4130,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u91 Z1391 91),(R (R (R Z4860 u8 8) u36 36) u72 72),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2394,(R Z6198 u99 99),Z2394,Z2394⟩,⟨Z3274,Z7029,Z3274,Z3274⟩⟩,⟨⟨Z751,Z4402,Z751,Z751⟩,⟨(R u27 Z1565 27),(R Z5111 u56 56),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R Z6430 u21 21) u85 85),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,⟨Z3432,Z7183,Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3722,(R (R Z7411 u21 21) u85 85),(R u65 Z125 65)⟩,⟨(R u91 Z982 91),Z4642,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1970 37),Z5737,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2931 121),Z6759,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z481,(R (R Z3996 u8 8) u72 72),(R Z7662 u104 104),Z481⟩,⟨(R Z1250 u72 72),(R (R Z4787 u8 8) u72 72),(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2271 108),Z6032,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨Z3158,Z6915,Z3158,Z3158⟩⟩,⟨⟨Z669,Z4180,Z669,Z669⟩,⟨(R u91 Z1422 91),(R (R Z4878 u8 8) u72 72),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2434,Z6233,Z2434,Z2434⟩,⟨Z3300,(R (R Z7055 u21 21) u85 85),Z3300,Z3300⟩⟩,⟨⟨Z772,Z4460,Z772,Z772⟩,⟨Z1614,(R Z5174 u56 56),Z1614,Z1614⟩,⟨(R u101 Z2729 101),(R (R Z6569 u99 99) u104 104),(R u101 Z2729 101),(R u101 Z2729 101)⟩,⟨Z3477,(R (R Z7221 u21 21) u85 85),Z3477,Z3477⟩⟩⟩,⟨⟨⟨Z191,Z3794,(R Z7458 u99 99),Z191⟩,⟨Z1095,Z4686,Z1095,Z1095⟩,⟨(R u121 Z2100 121),(R (R Z5785 u36 36) u56 56),(R u121 Z2100 121),(R u121 Z2100 121)⟩,⟨(R u57 Z2949 57),Z6791,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R u27 Z522 27),(R (R Z4028 u8 8) u72 72),(R Z7785 u99 99),(R u27 Z522 27)⟩,⟨(R Z1330 u30 30),(R (R Z4810 u8 8) u72 72),(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u101 Z2317 101),Z6078,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u94 Z3197 94),Z6941,(R u94 Z3197 94),(R u94 Z3197 94)⟩⟩,⟨⟨Z701,Z4234,Z701,Z701⟩,⟨(R u94 Z1483 94),(R (R Z4896 u8 8) u72 72),(R u94 Z1483 94),(R u94 Z1483 94)⟩,⟨Z2464,(R (R Z6297 u21 21) u85 85),Z2464,Z2464⟩,⟨Z3319,(R (R Z7102 u21 21) u85 85),Z3319,Z3319⟩⟩,⟨⟨(R Z798 u8 8),(R Z4514 u36 36),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u94 Z1647 94),(R Z5299 u56 56),(R u94 Z1647 94),(R u94 Z1647 94)⟩,⟨Z2790,(R Z6608 u104 104),Z2790,Z2790⟩,⟨Z3570,(R Z7264 u99 99),Z3570,Z3570⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3578,(R Z7271 u104 104),(R u1 Z8 1)⟩,⟨Z809,Z4530,Z809,Z809⟩,⟨Z1657,(R Z5307 u56 56),Z1657,Z1657⟩,⟨Z2795,(R Z6620 u104 104),Z2795,Z2795⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3816,(R Z7465 u104 104),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u82 Z1133 82),(R Z4714 u56 56),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨Z2117,(R Z5807 u56 56),Z2117,Z2117⟩,⟨(R u57 Z2954 57),(R (R Z6812 u21 21) u85 85),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z4040 u8 8) u72 72),(R Z7794 u99 99),(R u91 Z550 91)⟩,⟨(R u82 Z1347 82),(R (R (R Z4816 u8 8) u36 36) u72 72),(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨Z2332,Z6092,Z2332,Z2332⟩,⟨(R u94 Z3202 94),(R (R (R Z6962 u21 21) u85 85) u99 99),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z706,Z4254,Z706,Z706⟩,⟨(R u94 Z1530 94),(R (R Z4901 u8 8) u72 72),(R u94 Z1530 94),(R u94 Z1530 94)⟩,⟨(R u108 Z2473 108),(R Z6313 u99 99),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3331,(R Z7110 u104 104),Z3331,Z3331⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3635,(R (R Z7327 u21 21) u85 85),(R u65 Z32 65)⟩,⟨(R u82 Z913 82),(R Z4568 u36 36),(R u82 Z913 82),(R u82 Z913 82)⟩,⟨(R u37 Z1885 37),(R Z5412 u56 56),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),Z6702,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R Z321 u8 8),Z3861,(R (R Z7576 u21 21) u85 85),(R Z321 u8 8)⟩,⟨Z1181,(R (R Z4753 u8 8) u72 72),Z1181,Z1181⟩,⟨(R Z2193 u44 44),(R Z5863 u56 56),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u57 (R u27 Z3014 27) 57),Z6871,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨Z593,Z4102,Z7840,Z593⟩,⟨(R u91 Z1379 91),(R (R (R Z4845 u8 8) u56 56) u72 72),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2377,Z6150,Z2377,Z2377⟩,⟨Z3258,(R Z7008 u99 99),Z3258,Z3258⟩⟩,⟨⟨Z728,Z4318,Z728,Z728⟩,⟨(R u94 Z1547 94),Z5066,(R u94 Z1547 94),(R u94 Z1547 94)⟩,⟨(R u82 Z2585 82),(R (R (R Z6413 u21 21) u85 85) u99 99),(R u82 Z2585 82),(R u82 Z2585 82)⟩,⟨Z3380,Z7165,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z88,Z3691,(R Z7374 u104 104),Z88⟩,⟨(R u27 Z941 27),(R Z4606 u56 56),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 Z1904 101),(R Z5648 u56 56),(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨Z2894,Z6733,Z2894,Z2894⟩⟩,⟨⟨(R u65 Z443 65),(R (R Z3974 u8 8) u72 72),(R (R Z7622 u21 21) u85 85),(R u65 Z443 65)⟩,⟨(R (R Z1224 u8 8) u56 56),(R (R (R Z4774 u8 8) u36 36) u72 72),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2260 108),(R Z5994 u99 99),(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u57 Z3112 57),Z6899,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩,⟨⟨Z621,Z4146,Z621,Z621⟩,⟨(R u27 Z1396 27),(R (R (R Z4865 u8 8) u36 36) u72 72),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2411,Z6209,Z2411,Z2411⟩,⟨(R Z3285 u56 56),Z7037,(R Z3285 u56 56),(R Z3285 u56 56)⟩⟩,⟨⟨Z757,(R Z4432 u36 36),Z757,Z757⟩,⟨(R u91 Z1580 91),(R Z5151 u36 36),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u52 Z2662 52),(R (R Z6442 u21 21) u85 85),(R u52 Z2662 52),(R u52 Z2662 52)⟩,⟨Z3441,Z7190,Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u36 36),Z3749,(R (R Z7420 u21 21) u85 85),(R (R Z166 u8 8) u36 36)⟩,⟨(R u52 Z1008 52),Z4654,(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R u101 Z1998 101),(R Z5759 u36 36),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u121 Z2936 121),(R Z6771 u104 104),(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z498,(R (R Z4006 u8 8) u72 72),Z7676,Z498⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z4792 u8 8) u72 72),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2276,Z6040,Z2276,Z2276⟩,⟨(R Z3180 u30 30),(R Z6923 u99 99),(R Z3180 u30 30),(R Z3180 u30 30)⟩⟩,⟨⟨Z675,Z4190,Z675,Z675⟩,⟨(R u91 Z1427 91),(R (R Z4883 u8 8) u72 72),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2443,Z6246,Z2443,Z2443⟩,⟨Z3305,Z7066,Z3305,Z3305⟩⟩,⟨⟨Z777,Z4470,Z777,Z777⟩,⟨(R Z1628 u30 30),Z5180,(R Z1628 u30 30),(R Z1628 u30 30)⟩,⟨Z2753,(R Z6581 u99 99),Z2753,Z2753⟩,⟨Z3530,(R Z7229 u99 99),Z3530,Z3530⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3591,Z7282,(R u65 Z20 65)⟩,⟨Z822,Z4544,Z822,Z822⟩,⟨(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),Z5333,(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38),(R (R (R u34 (R Z1734 u33 33) 34) u36 36) u38 38)⟩,⟨Z2800,(R Z6626 u104 104),Z2800,Z2800⟩⟩,⟨⟨Z247,Z3824,Z7477,Z247⟩,⟨Z1137,Z4722,Z1137,Z1137⟩,⟨(R Z2140 u44 44),(R Z5828 u56 56),(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u121 Z2974 121),(R (R Z6817 u21 21) u85 85),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z4048 u8 8) u72 72),(R Z7805 u104 104),(R u91 Z558 91)⟩,⟨(R u82 Z1353 82),(R (R Z4824 u8 8) u72 72),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨Z2342,Z6100,Z2342,Z2342⟩,⟨Z3211,(R (R Z6968 u21 21) u85 85),Z3211,Z3211⟩⟩,⟨⟨Z710,Z4266,Z710,Z710⟩,⟨(R u94 Z1535 94),Z4914,(R u94 Z1535 94),(R u94 Z1535 94)⟩,⟨(R Z2485 u104 104),(R Z6320 u104 104),(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3340,(R Z7140 u99 99),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3642,(R Z7334 u99 99),(R u1 Z36 1)⟩,⟨(R u82 Z922 82),(R (R Z4576 u36 36) u56 56),(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R u101 Z1891 101),(R Z5467 u36 36),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2838,Z6713,Z2838,Z2838⟩⟩,⟨⟨Z346,Z3868,(R (R (R Z7600 u21 21) u85 85) u99 99),Z346⟩,⟨Z1193,(R (R (R Z4758 u8 8) u36 36) u72 72),Z1193,Z1193⟩,⟨Z2209,(R Z5870 u56 56),Z2209,Z2209⟩,⟨(R u121 (R u91 Z3040 91) 121),Z6877,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R u108 Z600 108),Z4116,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1383 91),(R (R Z4852 u8 8) u72 72),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2381,Z6173,Z2381,Z2381⟩,⟨Z3263,(R Z7014 u104 104),Z3263,Z3263⟩⟩,⟨⟨Z738,(R Z4354 u56 56),Z738,Z738⟩,⟨(R u94 Z1551 94),(R Z5078 u36 36),(R u94 Z1551 94),(R u94 Z1551 94)⟩,⟨(R u52 Z2600 52),(R (R (R Z6418 u21 21) u85 85) u104 104),(R u52 Z2600 52),(R u52 Z2600 52)⟩,⟨Z3386,Z7172,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3707,Z7385,(R u1 Z101 1)⟩,⟨(R u91 Z964 91),Z4618,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R (R Z1957 u98 98) u104 104),(R Z5698 u56 56),(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨(R Z2909 u104 104),Z6745,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨Z459,(R (R Z3982 u8 8) u72 72),(R (R Z7631 u21 21) u85 85),Z459⟩,⟨Z1232,(R (R Z4778 u8 8) u72 72),Z1232,Z1232⟩,⟨(R u108 Z2264 108),Z6009,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z3137 121),(R (R Z6904 u21 21) u85 85),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨Z643,Z4156,Z643,Z643⟩,⟨(R u27 Z1400 27),(R (R Z4870 u8 8) u72 72),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2420,Z6221,Z2420,Z2420⟩,⟨Z3291,(R Z7044 u99 99),Z3291,Z3291⟩⟩,⟨⟨Z761,Z4440,Z761,Z761⟩,⟨(R u91 Z1590 91),(R Z5156 u36 36),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R (R u52 (R Z2673 u36 36) 52) u56 56),(R Z6458 u99 99),(R (R u52 (R Z2673 u36 36) 52) u56 56),(R (R u52 (R Z2673 u36 36) 52) u56 56)⟩,⟨Z3462,Z7197,Z3462,Z3462⟩⟩⟩,⟨⟨⟨Z177,Z3756,(R Z7426 u104 104),Z177⟩,⟨(R u82 Z1018 82),Z4664,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R Z2032 u36 36) u38 38) u56 56),(R Z5776 u36 36),(R (R (R Z2032 u36 36) u38 38) u56 56),(R (R (R Z2032 u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2940 121),(R (R Z6780 u21 21) u85 85),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z507,(R (R Z4014 u8 8) u72 72),(R (R Z7770 u99 99) u104 104),Z507⟩,⟨(R u121 (R u91 Z1284 91) 121),(R (R Z4798 u8 8) u72 72),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u37 Z2291 37),(R (R Z6050 u21 21) u85 85),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R Z3184 u30 30),Z6929,(R Z3184 u30 30),(R Z3184 u30 30)⟩⟩,⟨⟨Z682,Z4210,Z682,Z682⟩,⟨Z1446,(R (R Z4887 u8 8) u72 72),Z1446,Z1446⟩,⟨Z2450,(R Z6261 u104 104),Z2450,Z2450⟩,⟨Z3310,Z7079,Z3310,Z3310⟩⟩,⟨⟨Z783,Z4482,Z783,Z783⟩,⟨(R u94 Z1636 94),(R Z5187 u56 56),(R u94 Z1636 94),(R u94 Z1636 94)⟩,⟨Z2771,(R Z6594 u99 99),Z2771,Z2771⟩,⟨Z3545,Z7235,Z3545,Z3545⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3596,Z7291,(R u65 Z24 65)⟩,⟨(R Z827 u72 72),Z4552,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R (R Z1787 u33 33) u36 36),(R (R Z5378 u36 36) u56 56),(R (R Z1787 u33 33) u36 36),(R (R Z1787 u33 33) u36 36)⟩,⟨Z2804,Z6662,Z2804,Z2804⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z3837,Z7482,(R (R Z271 u8 8) u38 38)⟩,⟨(R u94 Z1141 94),Z4730,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨(R u108 Z2155 108),(R Z5847 u56 56),(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2978 121),(R Z6853 u99 99),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨Z570,Z4072,(R Z7810 u104 104),Z570⟩,⟨(R u27 Z1366 27),(R (R Z4832 u8 8) u72 72),(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2351 u38 38),Z6106,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨Z3234,(R Z6974 u104 104),Z3234,Z3234⟩⟩,⟨⟨(R u94 Z714 94),Z4278,(R u94 Z714 94),(R u94 Z714 94)⟩,⟨(R u94 Z1539 94),(R Z4975 u56 56),(R u94 Z1539 94),(R u94 Z1539 94)⟩,⟨(R u121 Z2516 121),Z6338,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3352,(R Z7146 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3649,Z7340,(R u34 (R u1 Z42 1) 34)⟩,⟨(R u82 Z929 82),(R Z4586 u36 36),(R u82 Z929 82),(R u82 Z929 82)⟩,⟨(R u101 Z1895 101),(R Z5477 u56 56),(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2853,(R Z6723 u104 104),Z2853,Z2853⟩⟩,⟨⟨(R Z350 u72 72),Z3876,(R (R (R Z7606 u21 21) u85 85) u104 104),(R Z350 u72 72)⟩,⟨(R Z1197 u85 85),(R (R Z4763 u8 8) u72 72),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2252 108),Z5956,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R Z3075 u44 44),Z6885,(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩,⟨⟨(R u108 Z606 108),Z4124,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1388 91),(R (R Z4856 u8 8) u72 72),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2388,(R (R Z6184 u21 21) u85 85),Z2388,Z2388⟩,⟨Z3268,Z7025,Z3268,Z3268⟩⟩,⟨⟨Z745,Z4390,Z745,Z745⟩,⟨(R u27 Z1559 27),(R Z5084 u56 56),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R (R Z2641 u99 99) u116 116),(R (R Z6426 u21 21) u85 85),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,⟨Z3415,(R Z7179 u99 99),Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3716,Z7395,(R u65 Z115 65)⟩,⟨(R u91 Z977 91),Z4630,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1961 37),(R Z5734 u56 56),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2924 57),Z6752,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨Z475,(R (R Z3990 u8 8) u72 72),(R Z7657 u99 99),Z475⟩,⟨Z1245,(R (R Z4782 u8 8) u72 72),Z1245,Z1245⟩,⟨(R u108 Z2268 108),Z6026,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z3144 121),Z6911,(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z665,Z4170,Z665,Z665⟩,⟨(R u27 Z1404 27),(R (R Z4875 u8 8) u72 72),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2431,Z6227,Z2431,Z2431⟩,⟨Z3295,Z7050,Z3295,Z3295⟩⟩,⟨⟨Z768,Z4450,Z768,Z768⟩,⟨(R u91 Z1597 91),(R Z5168 u56 56),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u37 Z2708 37),Z6472,(R u37 Z2708 37),(R u37 Z2708 37)⟩,⟨Z3470,(R (R Z7215 u21 21) u85 85),Z3470,Z3470⟩⟩⟩,⟨⟨⟨(R Z188 u72 72),Z3764,Z7432,(R Z188 u72 72)⟩,⟨(R u82 Z1029 82),Z4672,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R Z5780 u36 36),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56)⟩,⟨(R u121 Z2944 121),Z6787,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z511,(R (R Z4022 u8 8) u72 72),(R (R Z7775 u99 99) u104 104),Z511⟩,⟨Z1307,(R (R Z4804 u8 8) u72 72),Z1307,Z1307⟩,⟨(R u101 Z2311 101),(R Z6068 u99 99),(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u94 Z3193 94),Z6934,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨Z698,Z4222,Z698,Z698⟩,⟨(R Z1470 u30 30),(R (R Z4892 u8 8) u72 72),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R Z2460 u44 44),Z6274,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3315,(R (R (R Z7098 u21 21) u85 85) u99 99),Z3315,Z3315⟩⟩,⟨⟨Z790,Z4494,Z790,Z790⟩,⟨(R u94 Z1644 94),(R Z5198 u36 36),(R u94 Z1644 94),(R u94 Z1644 94)⟩,⟨(R Z2778 u38 38),(R Z6600 u99 99),(R Z2778 u38 38),(R Z2778 u38 38)⟩,⟨Z3564,(R Z7260 u99 99),Z3564,Z3564⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3619,(R (R Z7320 u21 21) u85 85),(R u65 Z28 65)⟩,⟨(R u82 (R u65 Z859 65) 82),(R Z4560 u36 36),(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R Z5386 u56 56),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2821,Z6670,Z2821,Z2821⟩⟩,⟨⟨(R Z296 u72 72),Z3854,(R (R (R Z7570 u21 21) u85 85) u104 104),(R Z296 u72 72)⟩,⟨Z1157,(R (R Z4746 u8 8) u72 72),Z1157,Z1157⟩,⟨(R Z2168 u98 98),Z5851,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2982 121),(R Z6860 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R Z588 u44 44),Z4088,(R Z7817 u104 104),(R Z588 u44 44)⟩,⟨(R u27 Z1372 27),(R (R Z4840 u8 8) u72 72),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨Z2367,(R Z6134 u99 99),Z2367,Z2367⟩,⟨Z3246,(R Z7003 u99 99),Z3246,Z3246⟩⟩,⟨⟨Z719,Z4294,Z719,Z719⟩,⟨(R u94 Z1543 94),(R Z5038 u56 56),(R u94 Z1543 94),(R u94 Z1543 94)⟩,⟨(R u52 (R u34 Z2544 34) 52),Z6348,(R u52 (R u34 Z2544 34) 52),(R u52 (R u34 Z2544 34) 52)⟩,⟨Z3373,Z7158,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3666,(R Z7367 u99 99),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 Z933 82),Z4594,(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u101 Z1899 101),Z5507,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2857,Z6729,Z2857,Z2857⟩⟩,⟨⟨(R u1 Z417 1),Z3882,(R (R (R Z7611 u21 21) u85 85) u104 104),(R u1 Z417 1)⟩,⟨Z1202,(R (R Z4767 u8 8) u72 72),Z1202,Z1202⟩,⟨(R u108 Z2256 108),Z5966,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨Z3105,(R Z6893 u104 104),Z3105,Z3105⟩⟩,⟨⟨(R u108 Z610 108),Z4138,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u91 Z1392 91),(R (R (R Z4861 u8 8) u36 36) u72 72),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2395,(R Z6200 u99 99),Z2395,Z2395⟩,⟨Z3276,Z7030,Z3276,Z3276⟩⟩,⟨⟨Z752,(R Z4406 u56 56),Z752,Z752⟩,⟨(R u27 Z1566 27),(R Z5128 u36 36),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R Z2646 u99 99),(R (R Z6432 u21 21) u85 85),(R Z2646 u99 99),(R Z2646 u99 99)⟩,⟨Z3433,Z7185,Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3724,(R (R (R Z7414 u21 21) u85 85) u99 99),(R u65 Z126 65)⟩,⟨Z985,Z4644,Z985,Z985⟩,⟨(R u37 Z1971 37),(R Z5747 u56 56),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2932 121),Z6761,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z484,(R (R Z3998 u8 8) u72 72),(R Z7664 u104 104),Z484⟩,⟨(R Z1251 u72 72),(R (R Z4788 u8 8) u72 72),(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2272 108),Z6033,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨Z3161,Z6916,Z3161,Z3161⟩⟩,⟨⟨Z670,Z4182,Z670,Z670⟩,⟨(R u91 Z1423 91),(R (R (R Z4879 u8 8) u56 56) u72 72),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2435,Z6236,Z2435,Z2435⟩,⟨Z3301,Z7056,Z3301,Z3301⟩⟩,⟨⟨Z773,Z4462,Z773,Z773⟩,⟨Z1616,Z5175,Z1616,Z1616⟩,⟨(R u101 Z2732 101),(R (R Z6570 u99 99) u104 104),(R u101 Z2732 101),(R u101 Z2732 101)⟩,⟨Z3483,(R (R Z7222 u21 21) u85 85),Z3483,Z3483⟩⟩⟩,⟨⟨⟨(R Z192 u72 72),Z3799,(R Z7459 u99 99),(R Z192 u72 72)⟩,⟨Z1111,Z4692,Z1111,Z1111⟩,⟨(R u121 Z2102 121),(R Z5786 u36 36),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u57 Z2950 57),Z6792,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨(R u27 Z531 27),(R (R Z4032 u8 8) u72 72),(R Z7786 u99 99),(R u27 Z531 27)⟩,⟨(R Z1331 u18 18),(R (R Z4811 u8 8) u72 72),(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R u101 Z2320 101),Z6080,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3198,Z6943,Z3198,Z3198⟩⟩,⟨⟨Z702,(R Z4240 u56 56),Z702,Z702⟩,⟨(R Z1499 u85 85),(R (R Z4897 u8 8) u72 72),(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2465,(R (R Z6298 u21 21) u85 85),Z2465,Z2465⟩,⟨Z3321,(R (R Z7104 u21 21) u85 85),Z3321,Z3321⟩⟩,⟨⟨(R Z799 u8 8),Z4518,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u94 Z1648 94),Z5300,(R u94 Z1648 94),(R u94 Z1648 94)⟩,⟨Z2791,(R Z6609 u104 104),Z2791,Z2791⟩,⟨Z3572,(R Z7266 u104 104),Z3572,Z3572⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34658 ok34658)
