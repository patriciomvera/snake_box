import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1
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
private def s29730 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 10773348927598900822020) (lf 864776900026302492) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 13490512069) (lf 98416626499610) (lf 13490512069) (lf 13490512069)) (node (lf 876643) (lf 1062939680603734052) (lf 876643) (lf 876643))) (node (node (lf 40134926082057) (lf 139647641542782) (lf 40134926082057) (lf 40134926082057)) (node (lf 130854635823270) (lf 9150395792063801491480) (lf 130854635823270) (lf 130854635823270)) (node (lf 16040714383) (lf 1071978769118249054) (lf 16040714383) (lf 16040714383)) (lf 8121131061)) (node (node (lf 99516339658901) (lf 1116985075893731368) (lf 99516339658901) (lf 99516339658901)) (node (lf 8120639529) (lf 900825490133680192) (lf 8120639529) (lf 8120639529)) (node (lf 15101141145) (lf 999873892657643528) (lf 15101141145) (lf 15101141145)) (lf 2089087)) (node (node (lf 499741) (lf 1008911878976176192) (lf 499741) (lf 499741)) (node (lf 4362592287) (lf 806222407751811080) (lf 4362592287) (lf 4362592287)) (node (lf 15504023779) (lf 7674728321559367811092) (lf 15504023779) (lf 15504023779)) (lf 3162395))) (node (node (node (lf 1138823) (lf 3285391) (lf 1138823) (lf 1138823)) (node (lf 3154452519) (lf 102266125287482) (lf 3154452519) (lf 3154452519)) (node (lf 14027399305) (lf 1112496872717058108) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598604) (lf 8707863105269526151228) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 1171595) (lf 1026927927625547800) (lf 1171595) (lf 1171595)) (node (lf 1466531) (lf 1008900885000749084) (lf 1466531) (lf 1466531)) (node (lf 14430150867) (lf 8781289765007005958152) (lf 14430150867) (lf 14430150867)) (lf 9298276040562678857908)) (node (node (lf 14429642899) (lf 136352529481848) (lf 14429642899) (lf 14429642899)) (node (lf 4228341787) (lf 8264979113515059462196) (lf 4228341787) (lf 4228341787)) (node (lf 16846151899) (lf 8191093037137563779086) (lf 16846151899) (lf 16846151899)) (lf 70927023808609)) (node (node (lf 12819095695) (lf 1117002671837872200) (lf 12819095695) (lf 12819095695)) (node (lf 8657575997) (lf 666610813599121422) (lf 8657575997) (lf 8657575997)) (node (lf 130307497681093) (lf 1062930884510711828) (lf 130307497681093) (lf 130307497681093)) (lf 3391797))) (node (node (node (lf 172037) (lf 3416479) (lf 172037) (lf 172037)) (node (lf 3825541129) (lf 900818891184865332) (lf 3825541129) (lf 3825541129)) (node (lf 1925327) (lf 1112518863486812228) (lf 1925327) (lf 1925327)) (node (lf 1076488969238724782) (lf 8781650085962545086532) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 6420178585566483398790) (lf 900827138327379996) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 134702859460757) (lf 8265042150715703230492) (lf 134702859460757) (lf 134702859460757)) (node (lf 14295802005) (lf 693629117995892744) (lf 14295802005) (lf 14295802005)) (lf 16712114361)) (node (node (lf 10268876937) (lf 1144021519413788718) (lf 10268876937) (lf 10268876937)) (node (lf 68723570860085) (lf 9298113881832055013440) (lf 68723570860085) (lf 68723570860085)) (node (lf 69825498701911) (lf 7674737325460087685134) (lf 69825498701911) (lf 69825498701911)) (lf 3227907)) (node (node (lf 15100797073) (lf 1026938372113596502) (lf 15100797073) (lf 15100797073)) (node (lf 11953940565910847266882) (lf 1071955127135223822) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 13208400238163494748198) (lf 882790197950447642) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3195205))) (node (node (node (lf 4764803079) (lf 105562781081664) (lf 4764803079) (lf 4764803079)) (node (lf 12617883812) (lf 1144024266179592264) (lf 12617883812) (lf 12617883812)) (node (lf 5436465167) (lf 999913478498795600) (lf 5436465167) (lf 5436465167)) (node (lf 2023669) (lf 8781650092559614853200) (lf 2023669) (lf 2023669))) (node (node (lf 10134659219) (lf 954870333990141982) (lf 10134659219) (lf 10134659219)) (node (lf 1564851) (lf 9298059825442386935848) (lf 1564851) (lf 1564851)) (node (lf 15101255893) (lf 7674728314962298044424) (lf 15101255893) (lf 15101255893)) (lf 8658067579)) (node (node (lf 102814874558611) (lf 878307492936286266) (lf 102814874558611) (lf 102814874558611)) (node (lf 139100906021021) (lf 9150593976835685220424) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161129118) (lf 7231817312605183361044) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3293453)) (node (node (lf 1008911880251703440) (lf 1144039659006836836) (lf 1008911880251703440) (lf 1008911880251703440)) (node (lf 98531217785703672605851654) (lf 1071938082557026324) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15369576617) (lf 7305793448880598712356) (lf 15369576617) (lf 15369576617)) (lf 3211601)))) (node (node (node (node (lf 155655) (lf 3539297) (lf 155655) (lf 155655)) (node (lf 99517413499043) (lf 1026906486611935260) (lf 99517413499043) (lf 99517413499043)) (node (lf 14027399367) (lf 891811143516471332) (lf 14027399367) (lf 14027399367)) (node (lf 16846266603) (lf 8191237177614407335996) (lf 16846266603) (lf 16846266603))) (node (node (lf 9740205152083657170950) (lf 107213927677976) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1071961176664227982) (lf 7895918118056491204636) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513262256791076936) (lf 1071986461069115443) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 7852564533)) (node (node (lf 7822122132367603810436) (lf 1144006673658003496) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622745) (lf 1144019870012129344) (lf 12416622745) (lf 12416622745)) (node (lf 1008923978503880856) (lf 7231790287708884205582) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 140204578824383)) (node (node (lf 12684861589) (lf 1035933476740448320) (lf 12684861589) (lf 12684861589)) (node (lf 12953575599) (lf 891811141637423112) (lf 12953575599) (lf 12953575599)) (node (lf 59930162520133) (lf 882786899415564308) (lf 59930162520133) (lf 59930162520133)) (lf 3326235))) (node (node (node (lf 1204363) (lf 3473779) (lf 1204363) (lf 1204363)) (node (lf 15503532199) (lf 136350985748600) (lf 15503532199) (lf 15503532199)) (node (lf 745551) (lf 936852084572684348) (lf 745551) (lf 745551)) (node (lf 9298226494919463764140) (lf 1062952874743267388) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 2195484) (lf 1135014318682636312) (lf 2195484) (lf 2195484)) (node (lf 31339638464533) (lf 7084333436405832597532) (lf 31339638464533) (lf 31339638464533)) (node (lf 14430134419) (lf 7231790284410349322248) (lf 14430134419) (lf 14430134419)) (lf 974935)) (node (node (lf 7895918115861830975622) (lf 878300895061114926) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 138001394393243) (lf 8265042163909842763828) (lf 138001394393243) (lf 138001394393243)) (node (lf 1126021967331868826) (lf 7305757407988951777294) (lf 1126021967331868826) (lf 1126021967331868826)) (lf 70927023611969)) (node (node (lf 122606218076311) (lf 963886877818667092) (lf 122606218076311) (lf 122606218076311)) (node (lf 12953559225) (lf 806234502782550030) (lf 12953559225) (lf 12953559225)) (node (lf 15906676933) (lf 8707601877799440515098) (lf 15906676933) (lf 15906676933)) (lf 3408183))) (node (node (node (lf 4630683653) (lf 107212585435160) (lf 4630683653) (lf 4630683653)) (node (lf 12416524453) (lf 900822189719748666) (lf 12416524453) (lf 12416524453)) (node (lf 1925339) (lf 135802840416324) (lf 1925339) (lf 1925339)) (node (lf 8657952877) (lf 1071964472044535876) (lf 8657952877) (lf 8657952877))) (node (node (lf 7600842271574514024582) (lf 1008913529384468508) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 9002857885867424759956) (lf 8265105201110486532124) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 1761367) (lf 7674584199774221926408) (lf 1761367) (lf 1761367)) (lf 8389615675)) (node (node (lf 10268876937) (lf 900818890849321012) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 9298122889031309770816) (lf 68723570810909) (lf 68723570810909)) (node (lf 105785658228184424664186958) (lf 891790800135438350) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3416479)) (node (node (lf 15100780697) (lf 1144031966183538774) (lf 15100780697) (lf 15100780697)) (node (lf 125908377182341) (lf 693635709898276884) (lf 125908377182341) (lf 125908377182341)) (node (lf 16040911047) (lf 8781541976481743814682) (lf 16040911047) (lf 16040911047)) (lf 3342661))) (node (node (node (lf 4765048839) (lf 116557897359444) (lf 4765048839) (lf 4765048839)) (node (lf 1433647) (lf 1026943870007279712) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 1062963869255565392) (lf 7449862223) (lf 7449862223)) (node (lf 2007219) (lf 1071971069114302544) (lf 2007219) (lf 2007219))) (node (node (lf 14161207443) (lf 1116999920575774750) (lf 14161207443) (lf 14161207443)) (node (lf 1564823) (lf 9298275998224501112872) (lf 1564823) (lf 1564823)) (node (lf 15101255881) (lf 882780302345797640) (lf 15101255881) (lf 15101255881)) (lf 8658067517)) (node (node (lf 8043618171440365453450) (lf 1008913531397734458) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 106115557073053) (lf 9298276029010826690656) (lf 106115557073053) (lf 106115557073053)) (node (lf 6510338129) (lf 693635715065659412) (lf 6510338129) (lf 6510338129)) (lf 3244303)) (node (node (lf 319523) (lf 1144040758518464614) (lf 319523) (lf 319523)) (node (lf 7896134315035445444742) (lf 98416223846420) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 126459139653800) (lf 8781532974780047196196) (lf 126459139653800) (lf 126459139653800)) (lf 3391829)))) (node (node (node (node (lf 548883) (lf 3506533) (lf 548883) (lf 548883)) (node (lf 99517413499013) (lf 864777999537930270) (lf 99517413499013) (lf 99517413499013)) (node (lf 13490512009) (lf 1112503468176310308) (lf 13490512009) (lf 13490512009)) (node (lf 7315742821) (lf 7674737350748855124028) (lf 7315742821) (lf 7315742821))) (node (node (lf 92919001391241) (lf 878300893584719896) (lf 92919001391241) (lf 92919001391241)) (node (lf 167130062766120) (lf 6420223628153316507676) (lf 167130062766120) (lf 167130062766120)) (node (lf 941365585509941392) (lf 130853897240686) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712114389)) (node (node (lf 7822230220957885309060) (lf 107214464712756) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16711688377) (lf 1144030865128407124) (lf 16711688377) (lf 16711688377)) (node (lf 1117015867118911640) (lf 8781316789903305113614) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 1148555360443678910)) (node (node (lf 52228882915343) (lf 1135012668542779456) (lf 52228882915343) (lf 52228882915343)) (node (lf 12819325087) (lf 1112503466297262088) (lf 12819325087) (lf 12819325087)) (node (lf 64328208785445) (lf 8781541973183208931348) (lf 64328208785445) (lf 64328208785445)) (lf 3227941))) (node (node (node (lf 1597587) (lf 3375481) (lf 1597587) (lf 1597587)) (node (lf 15503581351) (lf 864786795630952494) (lf 15503581351) (lf 15503581351)) (node (lf 1486246157188972610) (lf 1071960072789655603) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8523735143) (lf 8707755023276515573828) (lf 8523735143) (lf 8523735143))) (node (node (lf 1216014782356905990) (lf 878294296783290396) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 93091568007182266614972436) (lf 8264952078723155656732) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 5704933397) (lf 8781316786604770230280) (lf 5704933397) (lf 5704933397)) (lf 2023639)) (node (node (lf 10330428896601853558792) (lf 954870335063883822) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 9224227824150620029082) (lf 9298023806540972556346) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8389402653) (lf 8781496933888400261134) (lf 8389402653) (lf 8389402653)) (lf 8658067553)) (node (node (lf 122606218043535) (lf 1035944471856726100) (lf 122606218043535) (lf 122606218043535)) (node (lf 680003) (lf 891811142040076302) (lf 680003) (lf 680003)) (node (lf 15369543845) (lf 7674692296060883664922) (lf 15369543845) (lf 15369543845)) (lf 3359035))) (node (node (node (lf 13221568645) (lf 107212988088350) (lf 13221568645) (lf 13221568645)) (node (lf 3959808035) (lf 954868683783176256) (lf 3959808035) (lf 3959808035)) (node (lf 14027432133) (lf 1112503470458011718) (lf 14027432133) (lf 14027432133)) (node (lf 909393) (lf 936857582734803014) (lf 909393) (lf 909393))) (node (node (lf 14026940553) (lf 1116999920441557020) (lf 14026940553) (lf 14026940553)) (node (lf 516119) (lf 9371954881531346681884) (lf 516119) (lf 516119)) (node (lf 14967038163) (lf 7231970428395444469768) (lf 14967038163) (lf 14967038163)) (lf 16980599003)) (node (node (lf 1515673) (lf 1026919680415924276) (lf 1515673) (lf 1515673)) (node (lf 11658900736126696718364) (lf 9298167925027583557696) (lf 11658900736126696718364) (lf 11658900736126696718364)) (node (lf 140202833862863) (lf 936826796409225230) (lf 140202833862863) (lf 140202833862863)) (lf 3178761)) (node (node (lf 12953264273) (lf 1135030260728823904) (lf 12953264273) (lf 12953264273)) (node (lf 8412670170696942895236) (lf 1112496870032703508) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9076870067985174806694) (lf 8781587012478017601562) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3408201))) (node (node (node (lf 13355786375) (lf 123158389719136) (lf 13355786375) (lf 13355786375)) (node (lf 909359) (lf 1135032460087623780) (lf 909359) (lf 909359)) (node (lf 14966989007) (lf 1071971068510322768) (lf 14966989007) (lf 14966989007)) (node (lf 2056403) (lf 1071986462277091436) (lf 2056403) (lf 2056403))) (node (node (lf 46730922074131) (lf 107213927809064) (lf 46730922074131) (lf 46730922074131)) (node (lf 1515577) (lf 837765199745728558) (lf 1515577) (lf 1515577)) (node (lf 14430052505) (lf 8781541966586139164680) (lf 14430052505) (lf 14430052505)) (lf 139105067180221)) (node (node (lf 33537051025429) (lf 1144016569262653498) (lf 33537051025429) (lf 33537051025429)) (node (lf 139100905971885) (lf 9372063007504822370404) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585337444088922192) (lf 738671711339446292) (lf 1585337444088922192) (lf 1585337444088922192)) (lf 3227925)) (node (node (lf 1017911383462019235) (lf 1144050654123114616) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 1646665) (lf 846761396367941658) (lf 1646665) (lf 1646665)) (node (lf 1925227) (lf 891802894763343908) (lf 1925227) (lf 1925227)) (lf 3473751)))) (node (node (node (node (lf 1138821) (lf 3457383) (lf 1138821) (lf 1138821)) (node (lf 8412490009117514285188) (lf 864783497096069160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1646789) (lf 1071955128611618852) (lf 1646789) (lf 1646789)) (node (lf 139104127639725) (lf 8191291220809935880252) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 7379454313395251101828) (lf 900827138058944536) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 417827) (lf 9371702679952213475356) (lf 417827) (lf 417827)) (node (lf 1728595) (lf 7231763262812585050120) (lf 1728595) (lf 1728595)) (lf 16980549813)) (node (node (lf 1677910023) (lf 123156846174304) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 1135033561478299750) (lf 1531963) (lf 1531963)) (node (lf 1007707) (lf 8707556835206096961550) (lf 1007707) (lf 1007707)) (lf 8658083965)) (node (node (lf 12819095707) (lf 954873081494143048) (lf 12819095707) (lf 12819095707)) (node (lf 17114325151) (lf 1071955126732570632) (lf 17114325151) (lf 17114325151)) (node (lf 13134604257418382180388) (lf 8781587009179482718228) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3309867))) (node (node (node (lf 73733) (lf 3539321) (lf 73733) (lf 73733)) (node (lf 2751782949) (lf 1116988374764159022) (lf 2751782949) (lf 2751782949)) (node (lf 1925325) (lf 135802303545404) (lf 1925325) (lf 1925325)) (node (lf 140203773452463) (lf 8707800059272789360708) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 96216999387271) (lf 878304192388087836) (lf 96216999387271) (lf 96216999387271)) (node (lf 134702591025317) (lf 9297996768450533867548) (lf 134702591025317) (lf 134702591025317)) (node (lf 14295916741) (lf 7305604282303086018568) (lf 14295916741) (lf 14295916741)) (lf 1693419988264583224)) (node (node (lf 84122774184073) (lf 1116988374428614702) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738222026805) (lf 8265042170506912530496) (lf 35738222026805) (lf 35738222026805)) (node (lf 1567320846489042972) (lf 8191237152325639897102) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 8658034753)) (node (node (lf 10671595665) (lf 1135023667417153620) (lf 10671595665) (lf 10671595665)) (node (lf 1728707) (lf 936826795805245454) (lf 1728707) (lf 1728707)) (node (lf 134705543946405) (lf 7305793443383040573466) (lf 134705543946405) (lf 134705543946405)) (lf 3350935))) (node (node (node (lf 1105927) (lf 11543904323) (lf 1105927) (lf 1105927)) (node (lf 163834346455074) (lf 1144019868133081152) (lf 163834346455074) (lf 163834346455074)) (node (lf 1695823) (lf 108860241657907) (lf 1695823) (lf 1695823)) (node (lf 1056849) (lf 8781713137456840015942) (lf 1056849) (lf 1056849))) (node (node (lf 5570207763) (lf 107213927727134) (lf 5570207763) (lf 5570207763)) (node (lf 1564857) (lf 1144008873956327454) (lf 1564857) (lf 1564857)) (node (lf 14967038103) (lf 8707709954294892953608) (lf 14967038103) (lf 14967038103)) (lf 17114816699)) (node (node (lf 10404368998033204142098) (lf 1135014320561684532) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139101174472891) (lf 9298194946625347829824) (lf 139101174472891) (lf 139101174472891)) (node (lf 140202699579551) (lf 8781713106670514438158) (lf 140202699579551) (lf 140202699579551)) (lf 3178765)) (node (node (lf 864778000343957648) (lf 1035953267949748324) (lf 864778000343957648) (lf 864778000343957648)) (node (lf 56630687899719) (lf 936830094340128788) (lf 56630687899719) (lf 56630687899719)) (node (lf 16711999657) (lf 1071941382300352538) (lf 16711999657) (lf 16711999657)) (lf 3195211))) (node (node (node (lf 13355901063) (lf 136349106659448) (lf 13355901063) (lf 13355901063)) (node (lf 7449468943) (lf 6420169582758764707864) (lf 7449468943) (lf 7449468943)) (node (lf 16040714439) (lf 114357800198224) (lf 16040714439) (lf 16040714439)) (lf 9224480056518695862450)) (node (node (lf 46732801187861) (lf 878307491728326696) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543145) (lf 1135006073687605300) (lf 4362543145) (lf 4362543145)) (node (lf 15101239449) (lf 8781587002582412951560) (lf 15101239449) (lf 15101239449)) (lf 139105000128700)) (node (node (lf 4093878299) (lf 954868683447631936) (lf 4093878299) (lf 4093878299)) (node (lf 9298023808194401697964) (lf 108863664611398) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 1843409) (lf 8191201126827155750932) (lf 1843409) (lf 1843409)) (lf 3424537)) (node (node (lf 55528894308389) (lf 900803498022076440) (lf 55528894308389) (lf 55528894308389)) (node (lf 44535120437257) (lf 936833392875012122) (lf 44535120437257) (lf 44535120437257)) (node (lf 893035) (lf 936838891037130788) (lf 893035) (lf 893035)) (lf 3277149))))) (node (node (node (node (node (lf 155653) (lf 3342687) (lf 155653) (lf 155653)) (node (lf 10773348927599102173188) (lf 900805697045331996) (lf 10773348927599102173188) (lf 10773348927599102173188)) (node (lf 13490512069) (lf 846775147242684452) (lf 13490512069) (lf 13490512069)) (node (lf 1007723) (lf 1071946879858491428) (lf 1007723) (lf 1007723))) (node (node (lf 9740061028098481635332) (lf 139651064135806) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 130853629116558) (lf 8264979098121896673304) (lf 130853629116558) (lf 130853629116558)) (node (lf 8781650092566125265038) (lf 1071978765091717214) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 8389566565)) (node (node (lf 99516339626117) (lf 1116999921246863400) (lf 99516339626117) (lf 99516339626117)) (node (lf 8120639513) (lf 1008911881190768704) (lf 8120639513) (lf 8120639513)) (node (lf 16711950489) (lf 8781713103371979554824) (lf 16711950489) (lf 16711950489)) (lf 70927023726687)) (node (node (lf 10537361557) (lf 1008913531800387648) (lf 10537361557) (lf 10537361557)) (node (lf 4228341791) (lf 882803942382665736) (lf 4228341791) (lf 4228341791)) (node (lf 15504007331) (lf 8191237155624174780436) (lf 15504007331) (lf 15504007331)) (lf 3195163))) (node (node (node (lf 1204359) (lf 3482023) (lf 1204359) (lf 1204359)) (node (lf 6912548903) (lf 105564660170816) (lf 6912548903) (lf 6912548903)) (node (lf 14027399305) (lf 891816092325429308) (lf 14027399305) (lf 14027399305)) (node (lf 1135037413930598572) (lf 8781650081564498575420) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 1269899) (lf 1035911486507892760) (lf 1269899) (lf 1269899)) (node (lf 1466515) (lf 1026915283510263836) (lf 1466515) (lf 1466515)) (node (lf 14698586323) (lf 639585922467348488) (lf 14698586323) (lf 14698586323)) (lf 991351)) (node (node (lf 10671546503) (lf 138551552737404) (lf 10671546503) (lf 10671546503)) (node (lf 8254873627) (lf 7379562419573154644020) (lf 8254873627) (lf 8254873627)) (node (lf 14967070875) (lf 8707601871202370748430) (lf 14967070875) (lf 14967070875)) (lf 70927023808577)) (node (node (lf 14966579343) (lf 1135017070347386952) (lf 14966579343) (lf 14966579343)) (node (lf 8657575993) (lf 806225706689396750) (lf 8657575993) (lf 8657575993)) (node (lf 130307497681061) (lf 1071938083765469204) (lf 130307497681061) (lf 130307497681061)) (lf 3506485))) (node (node (node (lf 303109) (lf 3359103) (lf 303109) (lf 303109)) (node (lf 11342766245) (lf 1008905282241953844) (lf 11342766245) (lf 11342766245)) (node (lf 1695883) (lf 1071964470836232243) (lf 1695883) (lf 1695883)) (node (lf 1144045712696787118) (lf 999906878006476868) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 7600770206283894702214) (lf 954848892238331932) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 134702322458773) (lf 9150485866255372320796) (lf 134702322458773) (lf 134702322458773)) (node (lf 16443416725) (lf 6936714436824497684488) (lf 16443416725) (lf 16443416725)) (lf 2039993)) (node (node (lf 12416393365) (lf 878304193998700596) (lf 12416393365) (lf 12416393365)) (node (lf 68723570860061) (lf 9371900858127027437632) (lf 68723570860061) (lf 68723570860061)) (node (lf 53332690001951) (lf 8191246159524894654478) (lf 53332690001951) (lf 53332690001951)) (lf 3252619)) (node (node (lf 15101075615) (lf 1117010368419266646) (lf 15101075615) (lf 15101075615)) (node (lf 11953868501719538221060) (lf 78073915924494) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 16040911075) (lf 7674737332057157451802) (lf 16040911075) (lf 16040911075)) (lf 3227973))) (node (node (node (lf 2617368583) (lf 107215269789760) (lf 2617368583) (lf 2617368583)) (node (lf 15839109284) (lf 1008922874427998292) (lf 15839109284) (lf 15839109284)) (node (lf 6375989319) (lf 1112511167710609488) (lf 6375989319) (lf 6375989319)) (node (lf 2056437) (lf 999913475076243536) (lf 2056437) (lf 2056437))) (node (node (lf 10403094675) (lf 963877533244899358) (lf 10403094675) (lf 10403094675)) (node (lf 1466535) (lf 9150593959243499175976) (lf 1466535) (lf 1466535)) (node (lf 14430150857) (lf 8191237149027105013768) (lf 14430150857) (lf 14430150857)) (lf 8389615725)) (node (node (lf 6862900449933387776138) (lf 900827140340645946) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 106115557138605) (lf 9298167929425630068808) (lf 106115557138605) (lf 106115557138605)) (node (lf 9371954918370892693662) (lf 7305604288900155785236) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3326221)) (node (node (lf 1008911880117485712) (lf 1144039662764933220) (lf 1008911880117485712) (lf 1008911880117485712)) (node (lf 98531217821732469624815622) (lf 1071955127537877012) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 16711753897) (lf 7674728330355460833316) (lf 16711753897) (lf 16711753897)) (lf 3244369)))) (node (node (node (node (lf 286727) (lf 3375461) (lf 286727) (lf 286727)) (node (lf 99517413531813) (lf 1116978479159509020) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614601) (lf 1112497970618089508) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040943843) (lf 8707746011679214305340) (lf 16040943843) (lf 16040943843))) (node (node (lf 9740205152083657170948) (lf 783709907374686232) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 385065) (lf 8264852999531353325596) (lf 385065) (lf 385065)) (node (lf 123709085556881) (lf 1071986465699643500) (lf 123709085556881) (lf 123709085556881)) (lf 7852433461)) (node (node (lf 7822230220957885309074) (lf 1144021519011135528) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16711622837) (lf 1144024268058640456) (lf 16711622837) (lf 16711622837)) (node (lf 1117015867253227672) (lf 7674512145478718750734) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 140204578693311)) (node (node (lf 103364630364308) (lf 1035935129564659776) (lf 103364630364308) (lf 103364630364308)) (node (lf 12953575583) (lf 1112497968739041288) (lf 12953575583) (lf 12953575583)) (node (lf 55531981545509) (lf 7674737328758622568468) (lf 55531981545509) (lf 55531981545509)) (lf 3359007))) (node (node (node (lf 1335435) (lf 3506547) (lf 1335435) (lf 1335435)) (node (lf 11745419427) (lf 138550009004156) (lf 11745419427) (lf 11745419427)) (node (lf 876623) (lf 1112503469786923068) (lf 876623) (lf 876623)) (node (lf 1135037413527748780) (lf 1071960073998024764) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 17985404932) (lf 1143997877564981272) (lf 17985404932) (lf 17985404932)) (node (lf 33538661720085) (lf 6862999529118679597084) (lf 33538661720085) (lf 33538661720085)) (node (lf 8043744303020015894674) (lf 7674512142180183867400) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2040055)) (node (node (lf 1253401) (lf 864786795295408174) (lf 1253401) (lf 1253401)) (node (lf 138001528610971) (lf 9298059832039456702516) (lf 138001528610971) (lf 138001528610971)) (node (lf 6510305365) (lf 7674692289463813898254) (lf 6510305365) (lf 6510305365)) (lf 8658067577)) (node (node (lf 105014032031887) (lf 963886881576763476) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115624304824) (lf 846754799298174990) (lf 106115624304824) (lf 106115624304824)) (node (lf 15906676901) (lf 738675009874329626) (lf 15906676901) (lf 15906676901)) (lf 3473719))) (node (node (node (lf 4630814725) (lf 85771571781660) (lf 4630814725) (lf 4630814725)) (node (lf 11342749833) (lf 1008908580776837178) (lf 11342749833) (lf 11342749833)) (node (lf 1794187) (lf 936857579513495603) (lf 1794187) (lf 1794187)) (node (lf 909421) (lf 8191291226307494019142) (lf 909421) (lf 909421))) (node (node (lf 9731956873) (lf 1026906486276390940) (lf 9731956873) (lf 9731956873)) (node (lf 9002839869819446395028) (lf 9371909845535072895004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 12618104422856248672278) (lf 8191093033839028895752) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 8255135803)) (node (node (lf 12416393365) (lf 900827139937992756) (lf 12416393365) (lf 12416393365)) (node (lf 11658630518499585720348) (lf 8412724209487914467392) (lf 11658630518499585720348) (lf 11658630518499585720348)) (node (lf 105785658228184424664121374) (lf 8191291195521168441358) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3514795)) (node (node (lf 12953297041) (lf 1026943873429831776) (lf 12953297041) (lf 12953297041)) (node (lf 8412670172896167502018) (lf 806229005626982420) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040911015) (lf 891797397205205018) (lf 16040911015) (lf 16040911015)) (lf 3162439))) (node (node (node (lf 9597689991) (lf 116561319952468) (lf 9597689991) (lf 9597689991)) (node (lf 385063) (lf 1117015862554853472) (lf 385063) (lf 385063)) (node (lf 6375989263) (lf 1112518864292118608) (lf 6375989263) (lf 6375989263)) (node (lf 2056439) (lf 8781713150650979549278) (lf 2056439) (lf 2056439))) (node (node (lf 14161240211) (lf 1135014319085289502) (lf 14161240211) (lf 14161240211)) (node (lf 2023615) (lf 9372062974519473537064) (lf 2023615) (lf 2023615)) (node (lf 16711950551) (lf 7674737322161552801800) (lf 16711950551) (lf 16711950551)) (lf 8389566573)) (node (node (lf 8043618172539877081226) (lf 1035935129162006586) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 139101174472877) (lf 9372063005305799114848) (lf 139101174472877) (lf 139101174472877)) (node (lf 8657838175) (lf 7231862348601457147924) (lf 8657838175) (lf 8657838175)) (lf 3260687)) (node (node (lf 811043) (lf 1144040762276560998) (lf 811043) (lf 811043)) (node (lf 8486430125394151096454) (lf 81372451364884) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1117019166727536808) (lf 882795695508586532) (lf 1117019166727536808) (lf 1117019166727536808)) (lf 3490133)))) (node (node (node (node (lf 548899) (lf 3539301) (lf 548899) (lf 548899)) (node (lf 125906229502117) (lf 1008893187614048286) (lf 125906229502117) (lf 125906229502117)) (node (lf 14027399365) (lf 999897534573559844) (lf 14027399365) (lf 14027399365)) (node (lf 68726792478821) (lf 8191246184813662093372) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 110512261177481) (lf 864774700667502616) (lf 110512261177481) (lf 110512261177481)) (node (lf 1466419) (lf 7084306414808068325404) (lf 1466419) (lf 1466419)) (node (lf 1008921229322190992) (lf 5460875831733246869512) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 16712114357)) (node (node (lf 1237015) (lf 105564660129856) (lf 1237015) (lf 1237015)) (node (lf 12416524441) (lf 1117015864433901664) (lf 12416524441) (lf 12416524441)) (node (lf 1794139) (lf 666610818766503950) (lf 1794139) (lf 1794139)) (lf 1148555360443547838)) (node (node (lf 10551960982613777367054) (lf 1135014321366990912) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 17114325179) (lf 1062947927477813256) (lf 17114325179) (lf 17114325179)) (node (lf 13134604257418382426180) (lf 891794098670321684) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309861))) (node (node (node (lf 1597603) (lf 3408249) (lf 1597603) (lf 1597603)) (node (lf 15503515783) (lf 900815592649981998) (lf 15503515783) (lf 15503515783)) (node (lf 1695949) (lf 103362683437107) (lf 1695949) (lf 1695949)) (node (lf 7449927727) (lf 8781541999571487998020) (lf 7449927727) (lf 7449927727))) (node (node (lf 1216014783430647814) (lf 107213927710748) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 103916265447589) (lf 9297969746852769595420) (lf 103916265447589) (lf 103916265447589)) (node (lf 7852433477) (lf 666607520231620616) (lf 7852433477) (lf 7852433477)) (lf 2039929)) (node (node (lf 1261038683667218440) (lf 1008913530592428078) (lf 1261038683667218440) (lf 1261038683667218440)) (node (lf 1126003273486450842) (lf 9298059835337991585850) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 8389304349) (lf 846754803861651470) (lf 8389304349) (lf 8389304349)) (lf 8658067521)) (node (node (lf 122608365592719) (lf 1035944475614822484) (lf 122608365592719) (lf 122608365592719)) (node (lf 811075) (lf 1112497969141694478) (lf 811075) (lf 811075)) (node (lf 134706081079493) (lf 8191201130125690634266) (lf 134706081079493) (lf 134706081079493)) (lf 3522875))) (node (node (node (lf 11074183301) (lf 92368641548328) (lf 11074183301) (lf 11074183301)) (node (lf 7181131823) (lf 1008911879311720512) (lf 7181131823) (lf 7181131823)) (node (lf 15906513101) (lf 1062958375723958342) (lf 15906513101) (lf 15906513101)) (node (lf 8657936465) (lf 8707863110767084290118) (lf 8657936465) (lf 8657936465))) (node (node (lf 114358941237384) (lf 1135014318951071772) (lf 114358941237384) (lf 114358941237384)) (node (lf 319511) (lf 9298275991627431346204) (lf 319511) (lf 319511)) (node (lf 14430134471) (lf 7305757404690416893960) (lf 14430134471) (lf 14430134471)) (lf 16980598971)) (node (node (lf 32437673631771) (lf 1026927929504596020) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187765) (lf 9371954901322555981888) (lf 106115557187765) (lf 106115557187765)) (node (lf 140202833862815) (lf 8707863079980758712334) (lf 140202833862815) (lf 140202833862815)) (lf 3211529)) (node (node (lf 15100747921) (lf 1135030264486920288) (lf 15100747921) (lf 15100747921)) (node (lf 8412670172895966150788) (lf 891811142442729492) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16711999717) (lf 936833393478991898) (lf 16711999717) (lf 16711999717)) (lf 3490121))) (node (node (node (lf 10134610055) (lf 125357412974692) (lf 10134610055) (lf 10134610055)) (node (lf 3154436111) (lf 1135043455203901560) (lf 3154436111) (lf 3154436111)) (node (lf 16040730831) (lf 1112519963803762768) (lf 16040730831) (lf 16040730831)) (lf 2056371)) (node (node (lf 29139004497941) (lf 878297596123529256) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 900815594529030190) (lf 4362543157) (lf 4362543157)) (node (lf 16711868569) (lf 891787501600555016) (lf 16711868569) (lf 16711868569)) (lf 139104664527037)) (node (node (lf 1946378261) (lf 1144021520219095098) (lf 1946378261) (lf 1946378261)) (node (lf 139100905971869) (lf 9372081021903331885156) (lf 139100905971869) (lf 139100905971869)) (node (lf 15101321425) (lf 7231970434992514236436) (lf 15101321425) (lf 15101321425)) (lf 3277077)) (node (node (lf 1351717) (lf 1144050657881211000) (lf 1351717) (lf 1351717)) (node (lf 44535120453701) (lf 891811142845382682) (lf 44535120453701) (lf 44535120453701)) (node (lf 7449976939) (lf 8191291207615796346916) (lf 7449976939) (lf 7449976939)) (lf 3539287)))) (node (node (node (node (lf 1204357) (lf 3506535) (lf 1204357) (lf 1204357)) (node (lf 8412526037914533249156) (lf 900812294115098664) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13490495625) (lf 98417297588260) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590605) (lf 8707800054874742849596) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7379454317793297612932) (lf 954870333587488792) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 417811) (lf 864785696924631068) (lf 417811) (lf 417811)) (node (lf 5839167571) (lf 7674485120582419595272) (lf 5839167571) (lf 5839167571)) (lf 16443547861)) (node (node (lf 5838675991) (lf 123158389948512) (lf 5838675991) (lf 5838675991)) (node (lf 34638710399003) (lf 1144050656337707128) (lf 34638710399003) (lf 34638710399003)) (node (lf 745499) (lf 693632416530776078) (lf 745499) (lf 745499)) (lf 70927023841377)) (node (node (lf 14966579355) (lf 954873085252239432) (lf 14966579355) (lf 14966579355)) (node (lf 9371810785588751483038) (lf 1071931486091722760) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 15906676963) (lf 936830094944108564) (lf 15906676963) (lf 15906676963)) (lf 3326251))) (node (node (node (lf 1409359877) (lf 3187075) (lf 1409359877) (lf 1409359877)) (node (lf 2751782921) (lf 1144009972528431150) (lf 2751782921) (lf 2751782921)) (node (lf 1679499) (lf 891820490371940420) (lf 1679499) (lf 1679499)) (node (lf 131407143362735) (lf 8781587035567761784900) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 96217938927759) (lf 864776899690758172) (lf 96217938927759) (lf 96217938927759)) (node (lf 134702591025301) (lf 7379562406379015110684) (lf 134702591025301) (lf 134702591025301)) (node (lf 14295916693) (lf 7674539163777948139528) (lf 14295916693) (lf 14295916693)) (lf 1693423836756623416)) (node (node (lf 10268893333) (lf 1116999921649516590) (lf 10268893333) (lf 10268893333)) (node (lf 35738222026781) (lf 9150485886046581620800) (lf 35738222026781) (lf 35738222026781)) (node (lf 1567320846086340636) (lf 8707745986390446866446) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926620958785)) (node (node (lf 15100797085) (lf 1144030862913814612) (lf 15100797085) (lf 15100797085)) (node (lf 1859779) (lf 1112503466699915278) (lf 1859779) (lf 1859779)) (node (lf 9003074083391570215076) (lf 7674728324857902694426) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440961))) (node (node (node (lf 1006706695) (lf 13087637648) (lf 1006706695) (lf 1006706695)) (node (lf 163834346553390) (lf 1008916277358231624) (lf 163834346553390) (lf 163834346553390)) (node (lf 5436465223) (lf 108863664685126) (lf 5436465223) (lf 5436465223)) (node (lf 958563) (lf 1062958372301406278) (lf 958563) (lf 958563))) (node (node (lf 1812127763) (lf 864777999202385950) (lf 1812127763) (lf 1812127763)) (node (lf 1515687) (lf 7379562407478526738462) (lf 1515687) (lf 1515687)) (node (lf 14430036119) (lf 8781496930589865377800) (lf 14430036119) (lf 14430036119)) (lf 16846250171)) (node (node (lf 10404369013426501156891) (lf 1144013270727770164) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 103916399665325) (lf 9298276011418640646208) (lf 103916399665325) (lf 103916399665325)) (node (lf 9371954918371161194702) (lf 1062927585975828494) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3195149)) (node (node (lf 1008893188419813520) (lf 1117018061242564708) (lf 1008893188419813520) (lf 1008893188419813520)) (node (lf 47833655336967) (lf 1112503467102568468) (lf 47833655336967) (lf 47833655336967)) (node (lf 15503794345) (lf 7674692301558441803812) (lf 15503794345) (lf 15503794345)) (lf 3293515))) (node (node (node (lf 13356032135) (lf 136352529252472) (lf 13356032135) (lf 13356032135)) (node (lf 131403384938639) (lf 8264843990133075312664) (lf 131403384938639) (lf 131403384938639)) (node (lf 13893165199) (lf 135803645722704) (lf 13893165199) (lf 13893165199)) (lf 2007157)) (node (node (lf 83418980732527781374738436) (lf 954870334661230632) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 1144013272942362676) (lf 4362543129) (lf 4362543129)) (node (lf 16711852233) (lf 936823497874341896) (lf 16711852233) (lf 16711852233)) (lf 139105000063164)) (node (node (lf 4093878293) (lf 954870336271843392) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808194401697948) (lf 135803645329459) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 6913040483) (lf 8707709960891962720276) (lf 6913040483) (lf 6913040483)) (lf 3473689)) (node (node (lf 10773132748219717271556) (lf 1008889889079164952) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 1477224663142154248) (lf 1062947928685772826) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7449960547) (lf 8781650068370359042084) (lf 7449960547) (lf 7449960547)) (lf 3342685))))) (node (node (node (node (node (lf 286725) (lf 3490145) (lf 286725) (lf 286725)) (node (lf 95119098552483) (lf 954848892573876252) (lf 95119098552483) (lf 95119098552483)) (node (lf 110514274869385) (lf 882803944261713956) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040960235) (lf 7305793462074738245692) (lf 16040960235) (lf 16040960235))) (node (node (lf 9740205143286557491204) (lf 878287699444989976) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 130854635823246) (lf 7379562404179991855128) (lf 130854635823246) (lf 130854635823246)) (node (lf 1712209) (lf 1112519964743286878) (lf 1712209) (lf 1712209)) (lf 8389566517)) (node (node (lf 117110136348821) (lf 1134999474403246120) (lf 117110136348821) (lf 117110136348821)) (node (lf 12953526453) (lf 1116998272247857216) (lf 12953526453) (lf 12953526453)) (node (lf 16711753881) (lf 1062924287440945160) (lf 16711753881) (lf 16711753881)) (lf 115457138711704186634616894)) (node (node (lf 12684861595) (lf 1026926277485690944) (lf 12684861595) (lf 12684861595)) (node (lf 4228243487) (lf 1112496869227397128) (lf 4228243487) (lf 4228243487)) (node (lf 8634112179769926238370) (lf 8707745989688981749780) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3277083))) (node (node (node (lf 1335431) (lf 3359091) (lf 1335431) (lf 1335431)) (node (lf 6912598055) (lf 109962706681928) (lf 6912598055) (lf 6912598055)) (node (lf 1646729) (lf 936852081955274803) (lf 1646729) (lf 1646729)) (node (lf 1067481769849749676) (lf 999902479959965756) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 17985404932) (lf 1116976279800709144) (lf 17985404932) (lf 17985404932)) (node (lf 1482805) (lf 1135001674567352348) (lf 1482805) (lf 1482805)) (node (lf 14295916691) (lf 5682263782215928414216) (lf 14295916691) (lf 14295916691)) (lf 1040503)) (node (node (lf 14429708439) (lf 139649520590974) (lf 14429708439) (lf 14429708439)) (node (lf 94905178124558541550665754) (lf 8265006135112823734324) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14698569883) (lf 8781388847497343172622) (lf 14698569883) (lf 14698569883)) (lf 8658083937)) (node (node (lf 14966841503) (lf 1144024265844047944) (lf 14966841503) (lf 14966841503)) (node (lf 11806492703664705601592) (lf 693632411363393550) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 125909316706469) (lf 7305649328194964455450) (lf 125909316706469) (lf 125909316706469)) (lf 3522869))) (node (node (node (lf 565253) (lf 3383707) (lf 565253) (lf 565253)) (node (lf 11342766217) (lf 1135006071808557108) (lf 11342766217) (lf 11342766217)) (node (lf 1794243) (lf 1071964475467087940) (lf 1794243) (lf 1794243)) (node (lf 1144045712428351662) (lf 8781713136357328388164) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 7600842263877932630150) (lf 954870333855924252) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 6936804533563976614036) (lf 9298059818845317169180) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 134704470204565) (lf 7231862342004387381256) (lf 134704470204565) (lf 134704470204565)) (lf 2056315)) (node (node (lf 1253525) (lf 864790093830291508) (lf 1253525) (lf 1253525)) (node (lf 35738221977629) (lf 8265105220901695832128) (lf 35738221977629) (lf 35738221977629)) (node (lf 69825498701855) (lf 8707754993589701623822) (lf 69825498701855) (lf 69825498701855)) (lf 3260675)) (node (node (lf 10537345169) (lf 1135024766928781398) (lf 10537345169) (lf 10537345169)) (node (lf 11953940559313576148996) (lf 98415821193230) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15504007367) (lf 8191246166121964421146) (lf 15504007367) (lf 15504007367)) (lf 3260741))) (node (node (node (lf 4764852231) (lf 109960827592776) (lf 4764852231) (lf 4764852231)) (node (lf 15839232173) (lf 1135023663994601556) (lf 15839232173) (lf 15839232173)) (node (lf 7449731143) (lf 1062963868517138483) (lf 7449731143) (lf 7449731143)) (node (lf 2007267) (lf 8781713142954398154832) (lf 2007267) (lf 2007267))) (node (node (lf 14161191059) (lf 1008913529518686238) (lf 14161191059) (lf 14161191059)) (node (lf 1466519) (lf 9298167911833444024360) (lf 1466519) (lf 1466519)) (node (lf 16711868629) (lf 8707745983091911983112) (lf 16711868629) (lf 16711868629)) (lf 8658067573)) (node (node (lf 8043492070650799079562) (lf 963877535123947578) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 106115557138589) (lf 9372081013107238862932) (lf 106115557138589) (lf 106115557138589)) (node (lf 9371950412022486253726) (lf 7674539170375017906196) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3162383)) (node (node (lf 1335331) (lf 1117019164512288870) (lf 1335331) (lf 1335331)) (node (lf 98531217821735768159698950) (lf 1112519959777230868) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 136354878750920) (lf 8191237164420267802660) (lf 136354878750920) (lf 136354878750920)) (lf 3342673)))) (node (node (node (node (lf 548871) (lf 3391845) (lf 548871) (lf 548871)) (node (lf 95119098552453) (lf 1134992877669023772) (lf 95119098552453) (lf 95119098552453)) (node (lf 1646791) (lf 936838887815667748) (lf 1646791) (lf 1646791)) (node (lf 16846282987) (lf 8781532987974186729532) (lf 16846282987) (lf 16846282987))) (node (node (lf 110510650499207) (lf 878297595049787416) (lf 110510650499207) (lf 110510650499207)) (node (lf 532527) (lf 9371657643955939688476) (lf 532527) (lf 532527)) (node (lf 1008921229322191048) (lf 129754385612908) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16980582645)) (node (node (lf 7822230218758660702340) (lf 95669055479854) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953526441) (lf 1008922876307046484) (lf 12953526441) (lf 12953526441)) (node (lf 1117010369560772760) (lf 8191020979543525720078) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 140203773386943)) (node (node (lf 1302559) (lf 1116998270033264704) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 936847137911209992) (lf 17114341567) (lf 17114341567)) (node (lf 64328745918533) (lf 8191246162823429537812) (lf 64328745918533) (lf 64328745918533)) (lf 3522847))) (node (node (node (lf 1597579) (lf 3539315) (lf 1597579) (lf 1597579)) (node (lf 15503515811) (lf 139649520631934) (lf 15503515811) (lf 15503515811)) (node (lf 876611) (lf 999902477677985843) (lf 876611) (lf 876611)) (node (lf 1957999) (lf 7674737355146901635140) (lf 1957999) (lf 1957999))) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 93091568025198314593337380) (lf 7084360458003596869660) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 1744981) (lf 8191020976244990836744) (lf 1744981) (lf 1744981)) (lf 2089207)) (node (node (lf 1261021641035644936) (lf 878307492130979886) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 855787295844221082) (lf 9298167918430513791028) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 8389402709) (lf 8191201123528620867598) (lf 8389402709) (lf 8389402709)) (lf 70926889590881)) (node (node (lf 122606218076303) (lf 1008922877850550356) (lf 122606218076303) (lf 122606218076303)) (node (lf 565315) (lf 882803942785318926) (lf 565315) (lf 565315)) (node (lf 16443547845) (lf 7231970438291049119770) (lf 16443547845) (lf 16443547845)) (lf 3506487))) (node (node (node (lf 10000343173) (lf 107212853870620) (lf 10000343173) (lf 10000343173)) (node (lf 12416524425) (lf 1135009370343440442) (lf 12416524425) (lf 12416524425)) (node (lf 1925259) (lf 936857586157355078) (lf 1925259) (lf 1925259)) (node (lf 8657952849) (lf 8707800060372300988486) (lf 8657952849) (lf 8657952849))) (node (node (lf 114908697059465) (lf 1026927927893983260) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 9150593952646429409308) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 12618104419007622332438) (lf 8781388844198808289288) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 17114833147)) (node (node (lf 12416393353) (lf 954870335466537012) (lf 12416393353) (lf 12416393353)) (node (lf 11658900736126696767516) (lf 8486511185782886891584) (lf 11658900736126696767516) (lf 11658900736126696767516)) (node (lf 140202833862875) (lf 8707800029585975410702) (lf 140202833862875) (lf 140202833862875)) (lf 3547567)) (node (node (lf 15100780689) (lf 1117015862219309152) (lf 15100780689) (lf 15100780689)) (node (lf 7822338331541218279556) (lf 806234503185203220) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15503777959) (lf 8191291202118238208026) (lf 15503777959) (lf 15503777959)) (lf 3211591))) (node (node (node (lf 10134560903) (lf 117660831580246) (lf 10134560903) (lf 10134560903)) (node (lf 516143) (lf 1135030261064368224) (lf 516143) (lf 516143)) (node (lf 7449731087) (lf 1071971067906097203) (lf 7449731087) (lf 7449731087)) (node (lf 2023635) (lf 1062971566440939614) (lf 2023635) (lf 2023635))) (node (node (lf 1220629) (lf 1144001176099864606) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 9372080988917983051816) (lf 2023591) (lf 2023591)) (node (lf 15101255833) (lf 8191246156226359771144) (lf 15101255833) (lf 15101255833)) (lf 8389500989)) (node (node (lf 1286173) (lf 1116999922454822970) (lf 1286173) (lf 1286173)) (node (lf 139101174472861) (lf 9372081019704308629600) (lf 139101174472861) (lf 139101174472861)) (node (lf 70925010329681) (lf 7674584206371291693076) (lf 70925010329681) (lf 70925010329681)) (lf 3326223)) (node (node (lf 11208532131) (lf 1135043454868357240) (lf 11208532131) (lf 11208532131)) (node (lf 8486466154191170060422) (lf 738675004706947098) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 136354878521512) (lf 7674737337554715590692) (lf 136354878521512) (lf 136354878521512)) (lf 3359063)))) (node (node (node (node (lf 9518817198302440767492) (lf 3359079) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6641602578041397330052) (lf 94569275457576) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 14027399365) (lf 999889285216452644) (lf 14027399365) (lf 14027399365)) (node (lf 8389501029) (lf 8707755018878469062716) (lf 8389501029) (lf 8389501029))) (node (node (lf 6198790635083801870468) (lf 878307490654584856) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 434227) (lf 9150341751067296202780) (lf 434227) (lf 434227)) (node (lf 1008921229322158224) (lf 5682236760618164142088) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16980549861)) (node (node (lf 1677910035) (lf 107215270019136) (lf 1677910035) (lf 1677910035)) (node (lf 16711622825) (lf 1135030262943416416) (lf 16711622825) (lf 16711622825)) (node (lf 778331) (lf 7305604285601620901902) (lf 778331) (lf 778331)) (lf 1148553160883421374)) (node (node (lf 10671579287) (lf 1144019867797536832) (lf 10671579287) (lf 10671579287)) (node (lf 12819226783) (lf 1112518859460280328) (lf 12819226783) (lf 12819226783)) (node (lf 13134604257418382426148) (lf 8191291198819703324692) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3162411))) (node (node (node (lf 7158066364012550996100) (lf 3449251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8486285992611741450374) (lf 1008901983707070510) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1679555) (lf 103366106546236) (lf 1679555) (lf 1679555)) (node (lf 8523735087) (lf 891820486949388356) (lf 8523735087) (lf 8523735087))) (node (node (lf 1216014783430770703) (lf 878297595318222876) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 103916265447573) (lf 7084387479601361141788) (lf 103916265447573) (lf 103916265447573)) (node (lf 5704818709) (lf 6051225685288554807304) (lf 5704818709) (lf 5704818709)) (lf 1693423836756623476)) (node (node (lf 1261038683667202056) (lf 1026927929101942830) (lf 1261038683667202056) (lf 1261038683667202056)) (node (lf 1126004372998078618) (lf 9298167921729048674362) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1567320846489043028) (lf 7305793436785970806798) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70926889394241)) (node (node (lf 8191210140077751713934) (lf 1117009265149542484) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1614019) (lf 936826793187762190) (lf 1614019) (lf 1614019)) (node (lf 134706081079461) (lf 8707709964190497603610) (lf 134706081079461) (lf 134706081079461)) (lf 3277117))) (node (node (node (lf 13221666949) (lf 107213659177000) (lf 13221666949) (lf 13221666949)) (node (lf 7181131811) (lf 1116998270368809024) (lf 7181131811) (lf 7181131811)) (node (lf 15906480325) (lf 1071965570347876403) (lf 15906480325) (lf 15906480325)) (node (lf 1056877) (lf 8781650087062056714310) (lf 1056877) (lf 1056877))) (node (node (lf 1204243) (lf 1144000076588236828) (lf 1204243) (lf 1204243)) (node (lf 93696104730989123072213014) (lf 9372062967922403770396) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 14430134423) (lf 7674692286165279014920) (lf 14430134423) (lf 14430134423)) (lf 17114816747)) (node (node (lf 50031738724379) (lf 1035926879670681652) (lf 50031738724379) (lf 50031738724379)) (node (lf 106115557187757) (lf 9298185939426093072448) (lf 106115557187757) (lf 106115557187757)) (node (lf 140202699612375) (lf 8781650056275731136526) (lf 140202699612375) (lf 140202699612375)) (lf 3227913)) (node (node (lf 15101075609) (lf 1144037459983581280) (lf 15101075609) (lf 15101075609)) (node (lf 1630279) (lf 936830091722645524) (lf 1630279) (lf 1630279)) (node (lf 15504023721) (lf 8781650062872800903194) (lf 15504023721) (lf 15504023721)) (lf 3539273))) (node (node (node (lf 11208351879) (lf 126453502009446) (lf 11208351879) (lf 11208351879)) (node (lf 7449468943) (lf 1144050654458658936) (lf 7449468943) (lf 7449468943)) (node (lf 14027448463) (lf 114357799878707) (lf 14027448463) (lf 14027448463)) (lf 1859763)) (node (node (lf 46731190542357) (lf 878300894658461736) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639449) (lf 837768498280611892) (lf 3825639449) (lf 3825639449)) (node (lf 15101239497) (lf 8191291192222633558024) (lf 15101239497) (lf 15101239497)) (lf 139105000128748)) (node (node (lf 4093878299) (lf 900825487919087680) (lf 4093878299) (lf 4093878299)) (node (lf 139100905906333) (lf 9372081032898448162936) (lf 139100905906333) (lf 139100905906333)) (node (lf 1843423) (lf 7305757411287486660628) (lf 1843423) (lf 1843423)) (lf 3375385)) (node (node (lf 55528088969251) (lf 1144052856904466556) (lf 55528088969251) (lf 55528088969251)) (node (lf 40136939708425) (lf 936833390257528858) (lf 40136939708425) (lf 40136939708425)) (node (lf 7315742819) (lf 8707800041680603316260) (lf 7315742819) (lf 7315742819)) (lf 3178845)))) (node (node (node (node (lf 1335429) (lf 3539303) (lf 1335429) (lf 1335429)) (node (lf 8412526040113556504708) (lf 95669055520814) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13490495625) (lf 135800692932644) (lf 13490495625) (lf 13490495625)) (node (lf 139104127590573) (lf 8781587031169715273788) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 7379454317793767399558) (lf 963853892469833752) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1482931) (lf 900814493943660572) (lf 1482931) (lf 1482931)) (node (lf 6107603027) (lf 8190993954647226564616) (lf 6107603027) (lf 6107603027)) (lf 16443547829)) (node (node (lf 5838725143) (lf 125357413204068) (lf 5838725143) (lf 5838725143)) (node (lf 67624193466427) (lf 1144052855360962684) (lf 67624193466427) (lf 67624193466427)) (node (lf 6376087579) (lf 7231862345302922264590) (lf 6376087579) (lf 6376087579)) (lf 70927023841345)) (node (node (lf 10671546511) (lf 1008916280780783688) (lf 10671546511) (lf 10671546511)) (node (lf 1581121) (lf 98415418540040) (lf 1581121) (lf 1581121)) (node (lf 15369789637) (lf 8781650059574266019860) (lf 15369789637) (lf 15369789637)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 3219847) (lf 2483101701) (lf 2483101701)) (node (lf 3825541157) (lf 837768496401563700) (lf 3825541157) (lf 3825541157)) (node (lf 1695939) (lf 936856486645727300) (lf 1695939) (lf 1695939)) (node (lf 1144045712696983758) (lf 936856483223175236) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 113810124972175) (lf 878307490923020316) (lf 113810124972175) (lf 113810124972175)) (node (lf 103915996881045) (lf 8265006121918684200988) (lf 103915996881045) (lf 103915996881045)) (node (lf 117112149942421) (lf 8707556831907562078216) (lf 117112149942421) (lf 117112149942421)) (lf 2040053)) (node (node (lf 10268893321) (lf 1135014320159031342) (lf 10268893321) (lf 10268893321)) (node (lf 68723839311931) (lf 9298059838636526469184) (lf 68723839311931) (lf 68723839311931)) (node (lf 1567320846488993820) (lf 8781532962685419290638) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 8657838145)) (node (node (lf 12953313433) (lf 1144030866671910996) (lf 12953313433) (lf 12953313433)) (node (lf 1613893) (lf 999877188910473230) (lf 1613893) (lf 1613893)) (node (lf 1892455) (lf 8707745992987516633114) (lf 1892455) (lf 1892455)) (lf 3547567))) (node (node (node (lf 1543577607) (lf 107214061830190) (lf 1543577607) (lf 1543577607)) (node (lf 163834346553378) (lf 1117002668415320136) (lf 163834346553378) (lf 163834346553378)) (node (lf 6376005711) (lf 108860242059334) (lf 6376005711) (lf 6376005711)) (node (lf 811091) (lf 1071965571556163654) (lf 811091) (lf 811091))) (node (node (lf 5570256915) (lf 878307491057238046) (lf 5570256915) (lf 5570256915)) (node (lf 1515671) (lf 9298023791147809767454) (lf 1515671) (lf 1515671)) (node (lf 122609976631447) (lf 846751505326768136) (lf 122609976631447) (lf 122609976631447)) (lf 9372081034554964132026)) (node (node (lf 10404369013426366930962) (lf 1144021519816441908) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 139100906021045) (lf 9372062987713613070400) (lf 139100906021045) (lf 139100906021045)) (node (lf 8265145767599913156766) (lf 1071934785230585870) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3244301)) (node (node (lf 1008911880251736216) (lf 1117018065000661092) (lf 1008911880251736216) (lf 1008911880251736216)) (node (lf 98531217821735768226848834) (lf 1062947928283119636) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 16711983305) (lf 8191201135623248773156) (lf 16711983305) (lf 16711983305)) (lf 3342667))) (node (node (node (lf 7305658333200028598407) (lf 138548129915004) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 131404458745999) (lf 1144008873553674264) (lf 131404458745999) (lf 131404458745999)) (node (lf 16040845519) (lf 1062971569863491678) (lf 16040845519) (lf 16040845519)) (lf 8121131109)) (node (node (lf 83418980840616371454885892) (lf 1008898684836642856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 864793394579767354) (lf 8120705081) (lf 8120705081)) (node (lf 16711852185) (lf 8707863076682223829000) (lf 16711852185) (lf 16711852185)) (lf 1139548161054703804)) (node (node (lf 237589) (lf 963875882702389312) (lf 237589) (lf 237589)) (node (lf 9298023808194401632412) (lf 135805658841139) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 7181475939) (lf 846758102396534804) (lf 7181475939) (lf 7181475939)) (lf 3490073)) (node (node (lf 10773348927599102173218) (lf 94568470151196) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 1477224663142137864) (lf 1071941381091909658) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 8255299691) (lf 999889285820432420) (lf 8255299691) (lf 8255299691)) (lf 3162463))))) (node (node (node (node (node (lf 548869) (lf 3514795) (lf 548869) (lf 548869)) (node (lf 99517145063587) (lf 1008892088102420508) (lf 99517145063587) (lf 99517145063587)) (node (lf 14027399367) (lf 1112496871106445348) (lf 14027399367) (lf 14027399367)) (node (lf 15906726115) (lf 7674728343549600366652) (lf 15906726115) (lf 15906726115))) (node (node (lf 9740205152082650513412) (lf 878294296514854936) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1071961176664227982) (lf 9298023787849274884120) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 6510223433) (lf 135804585246814) (lf 6510223433) (lf 6510223433)) (lf 7852564565)) (node (node (lf 6641530511650192507012) (lf 1135014319756378152) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12416622761) (lf 1135012670757371968) (lf 12416622761) (lf 12416622761)) (node (lf 1117015867253227720) (lf 1071931486695702536) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 140204578824415)) (node (node (lf 103914386186389) (lf 1026927930309902400) (lf 103914386186389) (lf 103914386186389)) (node (lf 12953575611) (lf 891787497708085256) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8781532965983954173972) (lf 1876069) (lf 1876069)) (lf 3293467))) (node (node (node (lf 1597575) (lf 3391859) (lf 1597575) (lf 1597575)) (node (lf 11745435815) (lf 123156846215264) (lf 11745435815) (lf 11745435815)) (node (lf 647235) (lf 936852088599216188) (lf 647235) (lf 647235)) (node (lf 1135037413930401964) (lf 8781713131959281877052) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 2195460) (lf 1116999920173121560) (lf 2195460) (lf 2195460)) (node (lf 33538930286629) (lf 1144008873822109724) (lf 33538930286629) (lf 33538930286629)) (node (lf 14698602707) (lf 6936642379230459625480) (lf 14698602707) (lf 14698602707)) (lf 974951)) (node (node (lf 14429642887) (lf 139651064365182) (lf 14429642887) (lf 14429642887)) (node (lf 105016045559963) (lf 7822320306140008218676) (lf 105016045559963) (lf 105016045559963)) (node (lf 16846119067) (lf 738668412804562958) (lf 16846119067) (lf 16846119067)) (lf 8658083905)) (node (node (lf 87421577519247) (lf 1144024269602144328) (lf 87421577519247) (lf 87421577519247)) (node (lf 12953575613) (lf 738668407637180430) (lf 12953575613) (lf 12953575613)) (node (lf 16443613413) (lf 7674584209669826576410) (lf 16443613413) (lf 16443613413)) (lf 3359031))) (node (node (node (lf 2483200005) (lf 83572548526104) (lf 2483200005) (lf 2483200005)) (node (lf 101716168319113) (lf 864793392700719162) (lf 101716168319113) (lf 101716168319113)) (node (lf 1925315) (lf 107764153057348) (lf 1925315) (lf 1925315)) (node (lf 9372022478413690945710) (lf 1062957272789778500) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7600842271574581174410) (lf 963856091493089308) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 9002857885867424759972) (lf 8265096193911231774748) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 1098995421161226388) (lf 7305649318299359805448) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8389615723)) (node (node (lf 101715094446217) (lf 878307492533633076) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311925) (lf 9150548936441364922432) (lf 68723839311925) (lf 68723839311925)) (node (lf 69825364418591) (lf 8781541969884674048014) (lf 69825364418591) (lf 69825364418591)) (lf 3318163)) (node (node (lf 12953297049) (lf 1144031962425442390) (lf 12953297049) (lf 12953297049)) (node (lf 11953940565910645915652) (lf 135799216537614) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15504007335) (lf 8707755000186771390490) (lf 15504007335) (lf 15504007335)) (lf 3293509))) (node (node (node (lf 4764917767) (lf 109964250185800) (lf 4764917767) (lf 4764917767)) (node (lf 129754989961380) (lf 1135024763506229334) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 1062963873282097232) (lf 5302181903) (lf 5302181903)) (node (lf 2007251) (lf 1062963869859545168) (lf 2007251) (lf 2007251))) (node (node (lf 10403111059) (lf 1116979578335592478) (lf 10403111059) (lf 10403111059)) (node (lf 1564839) (lf 9371954888128416448552) (lf 1564839) (lf 1564839)) (node (lf 14430150809) (lf 8781532959386884407304) (lf 14430150809) (lf 14430150809)) (lf 8658067565)) (node (node (lf 8043618172539944263818) (lf 1008908580441292858) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139101174472885) (lf 9150612004428334268512) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 8781343814799604269076) (lf 1843297) (lf 1843297)) (lf 3211535)) (node (node (lf 303139) (lf 1135033563021803622) (lf 303139) (lf 303139)) (node (lf 8486466157489772093634) (lf 81372450807828) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 136354878750888) (lf 8707745998485074772004) (lf 136354878750888) (lf 136354878750888)) (lf 3227987)))) (node (node (node (node (lf 286739) (lf 3457381) (lf 286739) (lf 286739)) (node (lf 125905692598437) (lf 1144000076923781148) (lf 125905692598437) (lf 125905692598437)) (node (lf 13490512009) (lf 936847139790258212) (lf 13490512009) (lf 13490512009)) (node (lf 1941613) (lf 882808889648119868) (lf 1941613) (lf 1941613))) (node (node (lf 110510650499205) (lf 810731505138958360) (lf 110510650499205) (lf 110510650499205)) (node (lf 532521) (lf 774711505353768988) (lf 532521) (lf 532521)) (node (lf 8265082710607389065360) (lf 135805524770924) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 16712114405)) (node (node (lf 7822230220957683957892) (lf 107214062059566) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526425) (lf 1135023665873649748) (lf 12953526425) (lf 12953526425)) (node (lf 1117015867253129368) (lf 8707529813608332689422) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 1148555360443678942)) (node (node (lf 17044242358287) (lf 1116999922857476160) (lf 17044242358287) (lf 17044242358287)) (node (lf 12819325103) (lf 936823497270362120) (lf 12819325103) (lf 12819325103)) (node (lf 59930162274341) (lf 8707754996888236507156) (lf 59930162274341) (lf 59930162274341)) (lf 3178789))) (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 11745419399) (lf 810743600102408238) (lf 11745419399) (lf 11745419399)) (node (lf 876635) (lf 999902479355985980) (lf 876635) (lf 876635)) (node (lf 7449960551) (lf 8191246189211708604484) (lf 7449960551) (lf 7449960551))) (node (node (lf 1215997190170861574) (lf 878288799225069596) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 93091568025198314593337364) (lf 7379508363183486566428) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 5704933445) (lf 8707529810309797806088) (lf 5704933445) (lf 5704933445)) (lf 2023655)) (node (node (lf 1261038683667218452) (lf 900815592314437678) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 1126004373065261234) (lf 8265006138411358617658) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6510256157) (lf 8707709957593427836942) (lf 6510256157) (lf 6510256157)) (lf 70926889590849)) (node (node (lf 122608365592731) (lf 1026937272601968724) (lf 122608365592731) (lf 122608365592731)) (node (lf 581699) (lf 891790796242968590) (lf 581699) (lf 581699)) (node (lf 16443547813) (lf 7305757414586021543962) (lf 16443547813) (lf 16443547813)) (lf 3522871))) (node (node (node (lf 11074084997) (lf 86871083409438) (lf 11074084997) (lf 11074084997)) (node (lf 828755251310133384) (lf 900825488254632000) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 8634058124478226382986) (lf 936857582130823238) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 1056879) (lf 8781587036667273412678) (lf 1056879) (lf 1056879))) (node (node (lf 14026940559) (lf 1116978478823964700) (lf 14026940559) (lf 14026940559)) (node (lf 466967) (lf 9298167905236374257692) (lf 466967) (lf 466967)) (node (lf 12618104422856248573974) (lf 738665114269679624) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 16980599019)) (node (node (lf 1253513) (lf 1008913530995081268) (lf 1253513) (lf 1253513)) (node (lf 11658900734477227950108) (lf 9150593972437638709312) (lf 11658900734477227950108) (lf 11658900734477227950108)) (node (lf 140202833862871) (lf 8781587005880947834894) (lf 140202833862871) (lf 140202833862871)) (lf 3383707)) (node (node (lf 15101075613) (lf 1117015865977405536) (lf 15101075613) (lf 15101075613)) (node (lf 8412634141899923931268) (lf 882803943187972116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 131407143297191) (lf 8707800036183045177370) (lf 131407143297191) (lf 131407143297191)) (lf 3227975))) (node (node (node (lf 11208302727) (lf 123154967126112) (lf 11208302727) (lf 11208302727)) (node (lf 385039) (lf 1144037460319125600) (lf 385039) (lf 385039)) (node (lf 14027448519) (lf 1071971072536854608) (lf 14027448519) (lf 14027448519)) (node (lf 2056419) (lf 1071978765695696990) (lf 2056419) (lf 2056419))) (node (node (lf 29138736029715) (lf 1144021518340046878) (lf 29138736029715) (lf 29138736029715)) (node (lf 9076653869361316282518) (lf 810743601981456430) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 16711868617) (lf 8707754990291166740488) (lf 16711868617) (lf 16711868617)) (lf 114852675792889672658419772)) (node (node (lf 1946378261) (lf 1135014320964337722) (lf 1946378261) (lf 1946378261)) (node (lf 103915996946589) (lf 9298276031209849946212) (lf 103915996946589) (lf 103915996946589)) (node (lf 8657838161) (lf 8781388850795878055956) (lf 8657838161) (lf 8657838161)) (lf 3358995)) (node (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 8486466157489704943750) (lf 806234503587856410) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 136354744303784) (lf 8707755005684329529380) (lf 136354744303784) (lf 136354744303784)) (lf 3408215)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 8412526040113757855906) (lf 783718703803252776) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 114912455598217) (lf 1062947929356861476) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441399517284) (lf 891816088902877244) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 7379382255801213173892) (lf 900803497686532120) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 483379) (lf 9297915703657241051164) (lf 483379) (lf 483379)) (node (lf 1008921229187940496) (lf 6051171642093026263048) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16980549845)) (node (node (lf 2080579607) (lf 116561320181844) (lf 2080579607) (lf 2080579607)) (node (lf 9150449853405299277976) (lf 1144037462198173792) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 745555) (lf 7674539167076483022862) (lf 745555) (lf 745555)) (lf 70927023841401)) (node (node (lf 10671579279) (lf 1144021520621748288) (lf 10671579279) (lf 10671579279)) (node (lf 17114325167) (lf 1071931485487259656) (lf 17114325167) (lf 17114325167)) (node (lf 13134568224772871192612) (lf 8707800032884510294036) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3195179))) (node (node (node (lf 1089541) (lf 3506553) (lf 1089541) (lf 1089541)) (node (lf 1384489) (lf 1026916382216585262) (lf 1384489) (lf 1384489)) (node (lf 1794253) (lf 103362683920444) (lf 1794253) (lf 1794253)) (node (lf 61030076833839) (lf 8191291225207982391364) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 9961593105864873598982) (lf 878300893853155356) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 101716973625493) (lf 7379535384781250838556) (lf 101716973625493) (lf 101716973625493)) (node (lf 12544308434414017740820) (lf 7231817306008113594376) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 13872528070710259515448)) (node (node (lf 10268893333) (lf 1035923581135798318) (lf 10268893333) (lf 10268893333)) (node (lf 1548349) (lf 7822320312737077985344) (lf 1548349) (lf 1548349)) (node (lf 1567305452923551772) (lf 7674728318260832927758) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 8658034785)) (node (node (lf 10671595673) (lf 1117009268907638868) (lf 10671595673) (lf 10671595673)) (node (lf 1630403) (lf 936847138313863182) (lf 1630403) (lf 1630403)) (node (lf 130307497435301) (lf 846761400931418138) (lf 130307497435301) (lf 130307497435301)) (lf 3309885))) (node (node (node (lf 13221798021) (lf 11543904395) (lf 13221798021) (lf 13221798021)) (node (lf 163831125229602) (lf 1135012668878323776) (lf 163831125229602) (lf 163831125229602)) (node (lf 129756332400836) (lf 1071965574978715718) (lf 129756332400836) (lf 129756332400836)) (node (lf 893009) (lf 999907977518104646) (lf 893009) (lf 893009))) (node (node (lf 1812111379) (lf 1144021518205829148) (lf 1812111379) (lf 1812111379)) (node (lf 1515699) (lf 9372080982320913285148) (lf 1515699) (lf 1515699)) (node (lf 14967038151) (lf 8191201120230085984264) (lf 14967038151) (lf 14967038151)) (lf 17114816731)) (node (node (lf 32437673615379) (lf 1116999922052169780) (lf 32437673615379) (lf 32437673615379)) (node (lf 106115557187741) (lf 9150620994035402981440) (lf 106115557187741) (lf 106115557187741)) (node (lf 140202699612319) (lf 999877191192526862) (lf 140202699612319) (lf 140202699612319)) (lf 3326217)) (node (node (lf 15101075601) (lf 1144037463741677664) (lf 15101075601) (lf 15101075601)) (node (lf 56630151028807) (lf 936847138716516372) (lf 56630151028807) (lf 56630151028807)) (node (lf 16711999689) (lf 8781713113267584204826) (lf 16711999689) (lf 16711999689)) (lf 3162443))) (node (node (node (lf 13355835527) (lf 126456924602470) (lf 13355835527) (lf 13355835527)) (node (lf 4228243471) (lf 774704908015468568) (lf 4228243471) (lf 4228243471)) (node (lf 14966972615) (lf 114361222824016) (lf 14966972615) (lf 14966972615)) (lf 1728691)) (node (node (lf 46732801155093) (lf 864783496760524840) (lf 46732801155093) (lf 46732801155093)) (node (lf 8120639541) (lf 864790096044884020) (lf 8120639541) (lf 8120639541)) (node (lf 16711950549) (lf 8707800026287440527368) (lf 16711950549) (lf 16711950549)) (lf 1139548161054703804)) (node (node (lf 237595) (lf 900827140743299136) (lf 237595) (lf 237595)) (node (lf 7084401006900703232156) (lf 135799215906830) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 15101321425) (lf 7674692292762348781588) (lf 15101321425) (lf 15101321425)) (lf 3408153)) (node (node (lf 55528894275619) (lf 864774701003046936) (lf 55528894275619) (lf 55528894275619)) (node (lf 44535120453641) (lf 936847139119169562) (lf 44535120453641) (lf 44535120453641)) (node (lf 8255283307) (lf 8781587017975575740452) (lf 8255283307) (lf 8255283307)) (lf 3195229)))) (node (node (node (node (lf 1597573) (lf 3309933) (lf 1597573) (lf 1597573)) (node (lf 8412526040113757855876) (lf 98967590404148) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1712329) (lf 882808893070671932) (lf 1712329) (lf 1712329)) (node (lf 139104127393965) (lf 936852085176664124) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7379454317793767399556) (lf 1026904287253135384) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 1532083) (lf 954857689472204828) (lf 1532083) (lf 1532083)) (node (lf 102157552558725185994768402) (lf 8707502788712033533960) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 16443416757)) (node (node (lf 10671546515) (lf 136350985707640) (lf 10671546515) (lf 10671546515)) (node (lf 4094124059) (lf 7379535397975390371892) (lf 4094124059) (lf 4094124059)) (node (lf 14967070931) (lf 7674584203072756809742) (lf 14967070931) (lf 14967070931)) (lf 8658083961)) (node (node (lf 14966579351) (lf 1117002668079775816) (lf 14966579351) (lf 14966579351)) (node (lf 4362592317) (lf 135798813884424) (lf 4362592317) (lf 4362592317)) (node (lf 15369789605) (lf 999880489727410196) (lf 15369789605) (lf 15369789605)) (lf 3375413))) (node (node (node (lf 4630585349) (lf 3391869) (lf 4630585349) (lf 4630585349)) (node (lf 2751766537) (lf 864790094165835828) (lf 2751766537) (lf 2751766537)) (node (lf 1794255) (lf 1112503470323793988) (lf 1794255) (lf 1794255)) (node (lf 1144045712696983726) (lf 8707863109667572662340) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 96217938911367) (lf 900805696709787676) (lf 96217938911367) (lf 96217938911367)) (node (lf 134702859460773) (lf 9298023790048298139676) (lf 134702859460773) (lf 134702859460773)) (node (lf 16443416773) (lf 8781343808202534502408) (lf 16443416773) (lf 16443416773)) (lf 16712114361)) (node (node (lf 1253527) (lf 1144009972192886830) (lf 1253527) (lf 1253527)) (node (lf 33539064504349) (lf 8265096213702441074752) (lf 33539064504349) (lf 33539064504349)) (node (lf 1826911) (lf 882783600880680974) (lf 1826911) (lf 1826911)) (lf 3162371)) (node (node (lf 12953313425) (lf 1008923977362178134) (lf 12953313425) (lf 12953313425)) (node (lf 55531042054213) (lf 1062947927880466446) (lf 55531042054213) (lf 55531042054213)) (node (lf 13208400242012121219110) (lf 8781532969282489057306) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3178821))) (node (node (node (lf 2617319431) (lf 107214464483380) (lf 2617319431) (lf 2617319431)) (node (lf 130304812884133) (lf 1135017066924834888) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 135802974634054) (lf 7449747535) (lf 7449747535)) (node (lf 111830139851395718072385586) (lf 8707863116264642429008) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 82814444134824463330082835) (lf 900827138461597726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 2023609) (lf 1135001675372658728) (lf 2023609) (lf 2023609)) (node (lf 9076798001593970114710) (lf 7305793433487435923464) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 2072701)) (node (node (lf 10404369013426501148690) (lf 864793392365174842) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 139100906021037) (lf 9372081002112122585152) (lf 139100906021037) (lf 139100906021037)) (node (lf 9371954918371161194654) (lf 6936669407425293664276) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3260685)) (node (node (lf 1008911880251736208) (lf 1135032463510175844) (lf 1008911880251736208) (lf 1008911880251736208)) (node (lf 98530627489893313900199942) (lf 1112518860265586708) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 16711983273) (lf 846766898489557028) (lf 16711983273) (lf 16711983273)) (lf 3178833))) (node (node (node (lf 1122313) (lf 138551552508028) (lf 1122313) (lf 1122313)) (node (lf 104465350049934) (lf 8264952076524132401176) (lf 104465350049934) (lf 104465350049934)) (node (lf 14966972559) (lf 1071978764487606323) (lf 14966972559) (lf 14966972559)) (lf 8121131093)) (node (node (lf 99516339626131) (lf 1008913530189774888) (lf 99516339626131) (lf 99516339626131)) (node (lf 3825541145) (lf 1135009372222488634) (lf 3825541145) (lf 3825541145)) (node (lf 16711950537) (lf 8781650052977196253192) (lf 16711950537) (lf 16711950537)) (lf 139104597409980)) (node (node (lf 4093878293) (lf 963877535526600768) (lf 4093878293) (lf 4093878293)) (node (lf 1564735) (lf 639585917299965960) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 7305793440084505690132) (lf 6778806307) (lf 6778806307)) (lf 3522841)) (node (node (lf 10773348921001831055364) (lf 783712106733486108) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 114912455614661) (lf 84670985691162) (lf 114912455614661) (lf 114912455614661)) (node (lf 909419) (lf 8781713118765142343716) (lf 909419) (lf 909419)) (lf 3277151))))))
set_option maxRecDepth 524288 in
private def p29730 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a0476e4f0789ae157277cc14f03b93b96113827e9dbb1a8c17b8ee493ab143c2838149098d24ae36687111dba1b34225844311ee3be438849258ce21be2427c37f089a112c22180a1005a00ac01489d512560c5434685e30bbe3c1c221843b091a249442788689e0f1a3435585d90d9a3bc425584d11dcf1c4c47b89cd872e1902427c26107560e3442749258876113431286f712321b34392892492570dfc4c0830d125627343928f0113e124ae1bf8981061a3c0449549819dce1ce439b89809e0b175432049d58d2e1be437d86cd13aa3c0e4958f0293ab0dfc2268443087613ec2ef848d0c4a213c130486990d2260439389d4909f028412580d3109d3c0e4e6872513e13c061c683aa9de31ab42ec85df0b0a19e417082e30e22274613f8640932300a400c895f828a041a495c7371de1244e32085d50c492186351867f1d021ae44c887ec86ff0dfc4e847a587263c023a6c74d0f49211e14a82ae86ff0dfc42381d503a61ce443048f78d5a1b3438747a7853a0d9c182869905910dfe4e887a703ae0dfc42388818e3e220243ec0a301ea21f40c588ba90fb03d407b892a8f4f0dfc42387a70e3e26523d3c739108d0dfe42389d110fa15d436686ad1d7a1c4c1bf839307320e5c78188f70f4e1ce444948f78e7223da3d3c11706061e9c34a86f50c3a1ce4489492b91760dcc4a247a78d461ce44af892b130a0a5c110867d0f4d3c0e39c88da93232114418487d90fa211c395873913213c060518eff853e1b6419a47a785aa1e9c3a788310d7121f6423887d13a13bf618283aa9ddf09fc16d83aa90fb075c395887c93a3211c77e89d112323bc43668eef0e722602777c36b0df61be434c8eee9dfb1cdc4234ef9873213442ae49d18e561cdc4e84ef78d2a1be2778c71f13a90b3614e82cc9d330a7c74c4eef80560064130861d04353b9635c82ad11fa20ca6afc1771abd3b4e34c86f89da31a6436686f88ef31de40994e99870e0cb2649c7f11033208c40c49ed920204ba484c8410eed20963a788250cbd2416763877492031ddc47ec8410f4123b636c8712906b1d3c3d382d4902b211440a47bb825e0b5474c87748ef31de441a87ba908f211c48088ed11fa242442948fd8d56140c27988fd0e7a1cc447b8905071a1b3477b871292133b940508ed301a523b648487250e4e23f447b81d710a521960bb8d66908f3b944f6884713e21c9439389cd131a075c43c484780520064423886910ca23b439389810a0613dc27f88931da625e44ba80810aea07040e688db1dde22ea476c0290032275428184f709fe3b4c45589bb134a02042ba81c1039a23b40848c9311a921a639e87251329219643087271101211e42385031da2213e440872510dd211e76980a1005200640698881108e1c9443784f709fe21a443280810aea070c0e7884f10963bbe0848c9293db3b94226843b01423bbc1c68ef11df23b4c4f680d310f221bc36186bd0bba1cc41d5887d06d61b3431286f49df719cc17749ed9df23b4c7788eef1dca27b477d80a101a621ba77dc7310d863b4c1c680a10756034c43e836b10ad27b676986ad139a143c45285110bda17bc4cf87310d3612842c08487010227b45c686cd0cf13b4e01080191da53be677781d11de20e34356887909e63bdc38986cd10de1cc443e4ef78896110c0de855c9de33bbc0ea8ef09deb172c1774ef38d3a0b2a778c02100323b4c77781d70aea070c0e788790052006427b84ff0212211c4328869109e212c0408c9381ea324a777cee51dde3bc2649c0a30142324c656819119493bc605080d31dd13bbe01080191ddb10947664eeb87e62e22774c28f10c13b9e4c6873d13993b96221843b1dc7107c7654ee18dea187448f477d87b236423a5c74b0ef93b7e14f86ad0db219e276ec2e10cf13b6e14e82c685970a741654ed989ca157276bc6cd0de927064e083bf13513b560a4809a9da7109404d4ed181423b3e0a780d29d9b053c04d4ecb8af21232764c815108a1dd2763c8450fd90a16366871085070a0c1738284846b07b411a477390421dca37fc199032a05a414f832f0cd60bba162c29d05891bee37f86630df53b1614f86d306653b0e14f832c8dfb1a5c37e4ec1830234b275fcb030e462c5a75ec38d0e253aee26b83e88f8720bc3e14eb985ce0eaa267c6a9099d0fae1db83ea9d6f0284062479590761e523a1c0a70eba1d0c3e183c49d6b14e4759c75f1d6320843fc4799845a08ac32047478e8e1e62757c605089d3ab60a081068f8f1f1c3c9c8010f253aae28f86789d530e541774797907a1e5a753c27501653a960598e839d061e5a751c523089d1e460218791014d3a86025823f07ea01840434e9f8bfe09c412c4e9d862a093a3f7c4cb0cbe1fbc74dc841104d1f2e41d87ca9d3321143d34e978b920faa74ac79510761d62749c06501653a4612580989d1f114c746c473092139fe1cc86cd1cfd3a2e0598e8988560962743c7590ecb20ec3b2413d827a0bba3c0c83b0f013a163c18e83907a1d9a3c8c1ff0eba125e4178790892b12542198496900b201c4024e818936132a73fc6ad0aa61c4a73ec6af04520bba198c3930db20cc273dc481019139e6354849b0d0e0efc26685990fda21144054e778d5a18e411885d09ceb15ec2ca4e738af616fa35ac6a30d692a0617982fb1501) (ReplayFast.packedGroup 6 0x25c6051897086630a7c1984ee79306265c390898e8ff31fe441087c495db01140554ae98dae0cb2572cae915ca1c845764ee1872e0a02762c10d03153a5e035804d012935862d8821a93db1bb44f649f1894219e2413c8270cbd27b63748e6693d30574007825c8117009410c40898116000404449e1883e14424edc0fd0ee320bc3b849d981ae05724e3c22705010cbe14f832e9383183430586789377242472784691c95242622f845d1ca91fa648487e8936b00c422749b1825604224d7c70d0ac126a645781bf11792696369832e933f0eec33c499984de35024cac56b0a712636152820293130c341d5498584d209624bec4ad0a751ed641087b492f31ee43b147f7907a1fda4bac0a100d6032c061497181c6148c0b2495b8072029a4aac6b10d5a156a476c435086623b2440c16f11011afe35f867892a300e4043478590421e124a4c1a30ac125161188280927f0514260810892730a8c1508034926f08fc0fd4919919e39ea489c5c908060faa476c40d1d2d1e76400879c91cf068c2ae47b1808a1ec246dc8d5048a0bba46ac24d028e026a467c19d03420bba465c2231ce5231e400881e8ac7015c1e8455f8ac610fc2af4713888211242ae435b8d5a0e4c476432d8d5a1c4a163c29f06b60b24163832d00a60824071803482030a7408083090591230e0f387908fbb1f7421848bb808a22ae05388a58912228e3b187b90fc9227e1888f00913b107c2474897814e1d740438755905e1d52192c29702a60c92449c2970649210e4228842911f14740c881589103035c0ac487d8f42029a43cc7670f8320f43e0484f82b21fb63c087588f6302941e187a18ec61ee43e4477d8ece20f43ad874f82ee02923a4c51b02b11aee3fe883b0fbd12660a48096889b03dc423444b908a1ec2221c6a30d750dfe1ca827e855f05dc6b0402d909e0dfc226844308760284225802d09ee1a5c24c82ae89db0e2477244998d5a1b341c686f90dea3b94142836b122500b6225884f005a1ab436685751d7900b6427844b06fe00b42ef82af83ae220443c402d86fe112c42781cf005a1c7c0ea89bb0cfe235435180a30052006408488ab0f4e0c0c07a895b0d720a5441987490f420abc19b833f1d8a25c2016c1cf089a110c0508029003213b4016863d10fa0a0c08487a70e9e178c27587ed0efa26bc4dd8999093226a23f6c443089a18f40e788cb117e235424c88c68efb028c3be857902ee35943268d668efb03d407c888e8e9f00a400c8109014602844f889b5119e22942ba889301ea359c68881911b3900b6016843b00320f4c0e780a3014200a42ec85db136a276c467899f077e075408488a50aea03d46c18d6103223422276c4ed0bb21fb2276c02d087600641e981cf089a110c05080290c7a0a0c43e81090f4e1df449f88ab12b626ec4f089e90c6603dc276874e8efb073c014801910fa04243d384430042224c3a783f107d617942758897093225444ec89af113e03dc3be489780520064084802d08760f4c44e88c71352270407a8d86912718d4318893690fb140c28085e48e9f073c014801902121e9c3a784ff0fdb070c473474f8052006408480a31292266445f889701ee219224cc443005a008426483ef087600641e981cf00520fc42f2850302121e9c3a783d90c6212623a7c93712aa26c4451863501ee13b61df8d868933028c7198dc91b220efc0b788c288971d3c427837f089a110c21d802d0042006422588db1cfe265438f898d0bc6176427b84eb0bbe25d41f483cd131218f44bc897d130a0f6431883bf1c65112e3a7884f06fe1134225844308760284016802b0052008400c818d093226342f185d909ee13ac2ef897507d20f344c4897912fa1fb44c283d9132a15941df85471c5d12663a7884f06fe113421d86a30e3e265436684990d2e13e437c86f511260cdc1818575127217544c286250cfa0dc41ba86b9128a22ec41980f30e921e8442344998d9a1ab4226844b087600b40148979093225f4255811d09da14fc43082f7128a1a6437c86f506e2189414e88698b3619e2276c979093225f424d802d0052112c255867f0d661a8c49c88690baa176c34c898512ea14344a283bf05ee1ae441987490fd212dc07c81c91175126633f86cd0d5a1a8c27484ed0a9e25d4449871311ee24e418182e90b92175435c84df130a20cc24c83bf0e921fa425b80ed10f91d3e427837f0e7224643a7498186ea189248cc6cd12321a542ef8ee0923324642ed857512731b34356844d08863b9a48cc44d0896110c050802d005600a43f685d9123124ae4f6884692331b3435685750e260e5c146893890d31b34356871311ee0b842e186788fdb1b342f2868d09ee13ac2558ef08e9f1c9c39c884f06fe1134221843b005a008400c89f10bc6176428184f709d6177c1e789a507d618f44f488ab1376271c4f086a70af61a1c24d83d902360efc2668e330fda19243a7880b0b25213e427886908860dfc42789810d561a342ec802d089a00ac2ef8585014224ac32083971dc9213e1bf884f0bbe3c0c226844301421ab41c682851dca3c12427c84f06d63c3448c4f0f888610ec48fc41f0919246648f873712313c361bf884f087611341b58625088602842f185d9091a0e9c42b80d3048a09fc3208f0b8cb219543278e649e13053c04b4edd852a)) (q (ReplayFast.packedGroup 6 0x2104695849d1c3a12d40818d7703ca00940f68183056e1d046d8882d022a09a409782570eea0c8441a449d8d0e17fc23282711d3e1f7412d81eb093a1b2c3d6c59510021eb2744ce891e81206621984410c491dbe40c876e9f77386c22a8cd5007205b47df8ddb03ce3eea7e3c0550b523f0a7ddc0ab0ec21d1c2d48e9f1f753f16061807305dd3f0e26083d29f831b7c29d4fbf80ae386c22a85b71f7b10641e74f4388da3d0a7ddce1d1f731814312410382da0114052875d0f861d5403083f5010e0f0c2d58237096a085c10c81031aed3ede23f85609f6b18243038fb3897212fc33c4fb18a3605727d7c5150a6d04f60a6813c9f5b25e40524fab87e23c227d4c3f107893d662d5821891ab335446a8f589f1f01442608f8e9f4f1a5c37c4fa587e23e227d1c24b01293e862ba856082471d1c12c411f823e048c01a4f9f8f0a1dac0584f9d9d0609627cdc69b098d3e66309853a9f2f079c12c4f958b920f9a751c47d1d453e4e2898515089e11f470c4f9184d202ca7c7c41b07993e3603880349f17016c79b4f8989ae0f9a7c3c56b1c3d3cde1378f370ece02ca79bc7970bf209bc218801304b13cce79b83c49d4b09bc7528f329f0b04ac07d4f8387ea0f0a7c0c2590f361f727a3c1ef1e8d3dfe3fe88169efb15d47834f7b83063d6a7bcc5750ab93dde13c82589eeb191c2af85bd1ee713241f248cb88fe11ec70c8e110a2a232a7b8c5150fb93dbe0f680349edb05dc7b5c51b02b53da625e86789ecf05f402080aa9ecb01541e94f6383063cf22dcc5a50b7219e27b0c4b5078d3d7e20c83ca9e73014c79c401182ee1e0428d815d00221ea24ecc51b13b13d760bb817d1b6225c46bb4f5b81c605927acccd51eaf00e40524f558bf21ea27a9c4791ea317243204f4f8a3a20aa7a6ccd51e97016c0584f49826e050c1774f478b3e3d162e185849e87016c75341f783ee1cfa7a0c05b01653cfe23d807701913cf607181089e6717e4137825a9d7721047084e818496026a1c9c6d907260cba739c2751d2526ee0c8888f001202c24d7c02f020d26962e48919881a0faa489c5c907d5242603b87b891b711ec03b80c291ab016c3ac87650165232e1d787a8909f02cc0058258908b1d94420c26f1d2520fe3b2883d80b620ee13780b2905f013446d46ff81461bfa416c0a112311d0e0228742905701044274829875a3cca413c04d11a9208e23e89ae901f1a9c465480d88ee3aea382c6a71ce5170635385c08b7f1a9c2df43c3875a0f0a1e3c3ad078d0f061d683c0878b0eb41e244cb8d52132a35bc6a91d011a8e35186b68d731a8c35c44cd8d521332352c6a50e090f961d783e487bb0ebc1ee43e3875e0f8a1f0c3af07c10ab614a82ac85630a5415843df875e0f7a403c29f13491ef64dd845b12111ee623c89128f671ef43d9478d8f7a1e323bfc7bd0efd1e6e3dc879a8f131ee43c4476d8f721db2218c83d08611fae40387ea8fa7201c3e948019046203a3fec841104d1f9e420883e8fb7210440640df908a037a3c5c8450f151ede40087b6893f20bc24f4741905e1d023e7c82f0f9d1ea641d87a88e7f20ec39f47d990761ff232fc82d0cbd1f5e415865e8f5b20a432f449f8fce127a218c7d908611eae3ed84308f531f5c21842d58f5a0b523b7c7ab05a91d163d482d481bf1dbc06f40158e8a00523a0c74100291cfe39f80149d27119c7494ebd80a20f3a142c6ad0509158e1da85629cf71ab475e41678146059a0b1c0a302c505a6051816882d7028c0b543ef876e0fba1f3c3b707cd030605080c09503028473d40c981420322387c6ad0e1d208617e8a80866b0a7c19a4333853e0cca388c6ad0e210596051816489570ee425543cd876a0f3238ac6ad0e290b2614e82c88ba31abc2e843ed876e0fb21f4c3b707d116161dd858487970ed41e543d3876a0f4a1e8c3b507a10f3e1da83ce83e30a840f840c78142031a061c0a10185137e35884de818b120406247ff90421ffa427c16f01ae213c0554f3b80e20504026840f012d3ce61778143056e041a79bc7c10ea53cd623b8f068b5b16742d686789e6701142c787429e631d4c3b38085016204ac0c681da9e5f01b403782ee9e5b12b479547578f721d5a795c4c90256142204fcf130149027604e8017013d3ca637685389e4301844a849ed883e143a1ebc3d713da386e70d86551c3d3a6e16a865f1d361ea24f6c45b0cae38521ebc3d713da3c842318e5f0caa398a10fc24905dd085e10f801d042d0316050807504f603120d3c1a705dd2c66007815c937726ec23184651cc127b622d845d0cae394a1ebc3d71e42116c37d89ed15bf0994515481f884a025a3d7c24d05dd1e1e3a387868ec70aac07e475b85aa1ef43d743d78346032c37d8f2108b606044f683d704ca2a940e58b0687af116c4f684651e4e11642158429051e0e847338c7719f602a401c80610ec21d8c3ad88010f7220f440f87fb0ea6185c29c853b010e020c2c38567095a0fc41eb83f50256144471e85090d8613641da83cb0ac610dc13389af15be39f458c4783907a1e0a793cf0b1cd13c9634686f69e47013c125821e9e433c6c78fce4d1e3b196472d4f1b8caa195c7284f198176190a78bc3b508a20f3278ac7531e2720f43ad4f11986a30e41774f0d8ae61232782c3b500ae0f3a778c6e71c1d) (ReplayFast.packedGroup 6 0x1e841e24fdb8c123f5630386789f93041c084869f1db53e7606b816f111d3dde1f08e1d84d216f43204cd59efa029a0f6c6df0a6907a62ff81e71eed044670d8cd5022207a40f68e11076e11ec03b83eb0b9238747ce8e07075a203470c851508d23e42377c5150ddd263625683bf131a042a7dfc9790fb93e962938f5a9f3b0fac2e48e1d08aa16a47f483cf1bb601546bb817d1ea107b670d81ed1c0e3f441fa8fc91fb638720f6c0a1184e30ac22a85a9079e0f2c02a84ad1aee3d9c0be87590ebe3ac40f68fb51eba144c7df41ed88b207b27c8cfd512b53d761da8455089d3d362ff843083d3044466a8e1b1a5607a470880d31e9a3f2c7d24f4d99aa040c5018fcb02ee36c466a805b0206386c7a18f4d1c3a3d7430284790b923864320846b1f2123562358f4083d3335470d88d51bb6256c3ae87551d42381c66a83b508aa16a47ce83cf0796387400c8055095a256c3028d770ebe05f475881e891ab335470d81f31fd2381c1fa88d49fd311547f44fa59e863e9470e82691fdf18147a94fa59e863d0470e845908d617247d28e189fdb07bc2e285849fd700bc10c4ea788da3a9a7f4c5b71e093f3e11f8fcf1e413f4e26483de822310347e9410b8222006c0854fe7847e3f964ad8f1512a13f8e3b38f13014d3d360c6819b1e9a11ac70c4fe1832e03227eec5250cf13f4e1f88cd5007238447e98d2b0832381c7ee8fc91d423c540534fc99c361204302862d00c20ebc01c81030c1e376c2d58fcd1aee05144ad87590eba3f7c3e587550f86118c79080850786386411b8fc9034615d42f3864103ba1b0c13e83aa9fbf018401c87590eba1f2c3aa87c307c2088e79083c5078615ec11185bf0d0e205c3ed85949fbb38441f88e1d1fa23f6e1d780391f9a35dc0a281031bb6014c7ed8109095a0f0c3e4897912b53f6e1d78fcd1aee11940718db102ee146c0528fd59faa1d627ecc1971ef53f5e1c788069fab17fc3d44fd39c220fc466a84191c0e23547e8cea11f9f3c544ad4fcd82fa12d43d84fcb8ece3f06789895a91ab09bc2338cd500c200e470d860f1e8223543b387690f821d543e783c50786021479083df07c215ec343811b01ea0bfc2ca812f0efe204a49fc055127d3e7666a8f8792b63af63ac8c298eca3d0a251c3b5079e0f3422785a10b66128c2908678984b12d407d449d9d0e3a4a081c1031d7a34ac03580cb093a236c0c681b70346065c70c8db10a3a20ac6bb804d1f0e025a24ec1031d7a34ac065816d184e30ac7088f9d1c0e011405587610eba25e43a387c3093a387424080c512ea233c0c681b70346065c70c8db10a3a20ac6bb824d1d2d127670383af0206032c0358e1b0c1e309461485ff08ca1f747e0826904b2079c6ed804f1f560ebc1e1849d07893f0608180cb00d6129c060847f032e386428e8db09f3b040c0288ebd1a563e4e065806b083a3c2275ec10302da386c4768e1100e23af470e847912263e1e20781029d7b09bc2ff846d1ea2376c75e8e07008a02ac427c7610eb21d1c3b2884e9d7b115420285b71d793d4602181e701563bbe74a8e9e934b16a475e48ed82da21d2465c4b5078521d642087671e2602a242bc73f03d51bbe29d85370ad61bba3b7c60508f2172431e8641072e09fc11789188b833e7405941ed88fe232c70c842f1f0e14da0f4cf931f7d040e0818cd51dde07a423d807703da381c2e089a51c3917060b68039015625e403b885683db386c22a8fc083d71d6405541e99dde335401c816d1a56016c47680ab1c3a1d843ac875d08f21d1c3b2875501a609bc7a080af085611ac0c6825b04b238641c181eb03d23d440f6847900b60f5401c8c251852028c6d8818f0b923e9443a8951010a170417f876e9ea311e470d86051ea13f0613080570b6e3eee20183ce9ddf040c66a803902da386c6138c2b1c2201847778e1d0c0a3eec69584811f82381c1fa80ab0eb21d743e587550f860f0c1e2858704c23c84042823702563f2432085e90bce09f413d86c309de1af446782ef00e604a400d802f01c20b2410d4fc9825612b42de83e107c6118c2648e190aea142c2eb85089f833bbc70e8e111f7634ac0818cd50142386c3028481076a11542278513007205b4055875f1d62098402b85b707a612b47dfcfc10c413eee66a803902da02ac7bec8450eb13dc67d983ca9ddf335470883af007205b470d860f184a30a47778e0707ea02ac3b0875d12f21d1c3aa87c307860f14750849c9ddf17fc708810319aa00e40b68e1b08aa098413880570b6e02ac1e783d30ec21d741f884ad0e8e1d543b88f2104b208dc00781e504360a9408280fd1aed23b601c8f430d973a1c05544a79d6e06e4064410399aa3eec7038e1b020638443658d2b014211ec03b8eef11da18141db8c271856113c2e4863d07de189431386cd094e21a62d388689ddf040c708807702da00e405589791c3a215e2ff83b7075a10344068e1908d23dc2416c40d10191b2e66a8fbb1c0e040c708816d007202ac3ac8765015a016c7a1826f01a638747a080af10ae287423c846b031a38640f6c1ed086e3df20f6ce1b0c0a0edc751818b028a15d40f083891ddd040e0b6803901561d743e187550eb21d943b0874712f20eb470d860f184e30946148c2b00c20fd475083c3078a3c840428ddb0b0e08dc11d8241042e))) (q (q (ReplayFast.packedGroup 6 0x3eb43fd480da0a6366422c8573080e12348298d99080e0edc406807b08b2135c2b98be317ca10dc2ae855b0732376c86bc6c3027e143a86ac407209d434e1db8401101943461db880ca107420c054505388b636442308d1100ee121422e882d20a5433e2018f04a0a7365422f8d9c859f0bd48294135823a1ada096c135059e04b26edc0791bb5384608580e30d260c2c7088108a19b26ec3ac50cb88e6247a864c3f900b611843ac875d0eca1d5405980b1010e42ac08b83850442431e17f87baa18b05d44dd483580c20fd4042405f80be20d2861c02f003a0432452c8a50149430603b847b07d13e5623c8f94936b26d40b450bf87f2122285ec0171c3142ee238848ea173014c08690b7805e086a85ac46720f942ce2308488a163002c0fd50af83223d2a856ca5b14c60efc5344aff8d2e1bd257ec55315f30e6438a4af78b72015c1e9478581ae01043c2815c923301dc48c4af595ea2c1c57c833915fd2bd657a8afd06822bda57ac33d068e2bd2855c3f9007e0212854c4610165424e02d8061176126ee3c0876508d626ea04fcfff21261d9c001809e9857011461550a7824200d23c2c7850ebe02aa852c05b015d197e3a6865ea147118405a40b780ca119c05b4b3386920cfc5994aa395461854552501f8d02407a850c04510fa0f0a84fc449087e427635786ad0c79426e01e909980b6021a84bc053020d425607081068e870eb43a150939ffe4246742888ea11f2efc7498c52a11b3cbc04d508b8036005c09450898eb2029a843c18d0ab91d260bb8748a10b05f47b390839d6614da840c06507c141fe23a848ea0fb01941ef507b8a46066c2ae507993b203f41a0853aa0ef146c4405075890225d23fcc3c30ff214da839c1970185051e0a39071856a041a837c5f904b941b603083dea0d705dc5765069881e026c27983e88d6b0ac448081308cfb19f435a46238c4610e431550678d9a41962a78e7aa0c7148c0b3422b806a24e411582eea0c3045c0994ea98ce619ac1188ea88d9f1b3c368844ea0bf01542008e8aa0bb005c012821ca0b709f40d080c6a0b309c412d505787e6122237ec6810d710e9634b86fd08aa131a1c0c3810749415608b905381ee04ba35dc6bb0a914146366832ca09f114c24649958a2a2652826c043014d412e2b485150a913dfe7bf85bea057018428a902aa03340647ad4ec9825e3b244075049889218927b4c4c51ed104fe0a8813f05dd05563cb8f130bf210c405480a702aa001412e50478306066c7ad50458d56179a7eac62b0c4a1b3c7ea485783ce215a821c7410eb941062d48fb8a07f11fc0d180c2a07b09a406347e58eda1f920ffc1e703fd228e45180a69f6f068c7db503b8016409281cc023013540de302864292e306b44b840bd887e02f47ad4f3387ea00fc799481f8292207a81ac4c102191f1e3e381fe9e9b11947a64f339d42163c79945a18a42147c2d050338a42113a818c04b0b1e0f1a817c06508ce02c2816c4db07d126c601f83c313620212815c5190a2e00fc1fa83df010a046c81549b1895a26c2815c3c3078a0f7c1f084b30af61fba814c4250139269620e89a49c37106470d502784de095a812c5f904b1408e125821aa04301c41db840f1019404e0389012a03f0bdc351501d881a1f4280dc077105b0edc41647d7900a1f5a80cc39102d1405e3a987c11197012446550158a4e14942d0c5a10b6619e20f8c22d0b0607c2809c4110fa11ebe12287aea02317e430b44a39f6a128a807c4690f510c2618482c8a01b0efc4c3500b84f609f41775005836206cc1775001889e05a436d832e9ff71d4c7898f569fe30f341e7859d1f653f6e2d885628f671ecc32f4f8f8902030a0d5c07300ea0bba0d3c1ab034d3b567ed844e9d7711547c74ea38d261b0c76d4e9b80aa3a2e22a8e1b89820f3270cc025043538460298eda9c0f013476a4ddb80f60bba6d8c4d109551b2e36580b09aef18140518ea29a57016c0424c2b9fe20292613c045014d1f4623c8912864709bc0f38e8a86430c841918e9a81df079c0fd80ef0e8104462e485e8820704440a781028ddf1e847b04103822240040818c2718561bbc695806b0196027412682451ff51bbe08886ef00e23aec70846ef9c36044480089a51c0e01143e8824b014e1d643c0824d02061bbc0268fc9006203540718db102ee223c70c8845101a3842377ce1b022240044d28e07008a1f441258ddb014e1d743e183ad00fe183c6bb900b1d7638441db817d096a3d842c886ee9d7704448008e1b134a381c3f3c04519a907de0fb80fc8fa304448008e1b134a381c0228103200a029c3ae87c30fa2013404d80230212041c256869f078e3b6c2c3830b0bdd1f4670d8111200226947038045014e1d643b287d100e23aea3e8c1112002386c8028ddb1aee402c4d28e07008a029c3ae87c3075a01fc307809b003e05f425a8f610b223df4377ce110ebe3ac43ac83fb101a1f4470c87e708d6145437787a90d8e14ea805ce1b022240044d28e0720130eb47e65007832220aa4d2c455134940160278fe904de026c7038071008a3844801cfe31d25400621281109f47013c7d14fff88d6064405a42078146038c083820700693ff6083869f02113fee46780c103b23fe61c483aa9fef068c23f89749feb032c24080c5119e25d27f9c0a71fe3) (ReplayFast.packedGroup 6 0x1d1c3aa8259010e07940fa82371bbe014c10d82b70b9200d4788812107dd30ce01d8e0f0c6e25c46db8611807e0eb483581770a361d643ae87b10f021ea43aa87c30d0e18442be90ab010e440c17f91470ef6200411f859492e345846be8183186634cc4b8915c986700ec7078c33186e432601f90c9014d458601d90091c1d457e25690a08c6f00ec70783ad0c6e3f367e68d7c8c6f18dc8aece2520b3117482c46378076383c01f83c50f9225e431b515b89ae10347ca515580ee40724cfc3b9133d3f0e239848c9ebf1224230845d08b634cc712901b1c2d00ee01d8e1722aa0ffc7e180cf1ebd456602d8039014e44068808758a2af01dc86950598ad2122201dc0611f8600ec7148039014e1d643b286571c3e3c146ef90591c563a9c0678d329e0b10547824fc39f864556081803b227b195c7144f058b623c127e1c4510826124423a8f5fa27a34ca61cc4e107d130d61d7851508c61ea201dc5a9007530a602a8fc2807730e401d84c11af918de7ab81771b6e128e2919046807718dc0818c350946385c22d8c2900c200ec043823708323d9c3ac87cb0bd216f46c84c3988aa3d7a61acc351c5618dc3288102986b30a42518e170c6e040c22d87510f9636442de87550fc6115461c8c350c0a12242b48e2508fa3ddc31e8d330e0e02847ae85a10c4210647d383caa2a71c0431e5151882a413a31bc6371c4a11c48a846378c6e35f402a84131d15418622a841520c118de61484a31c2e18dc8a8c413229f15e4827463788c614541d7847508e634cc7158f670eb21d943e587a91e8218dc6c84c298946385c22a83b5187230d41f883f71c3e16a41e583cf095a3ed426080190c4235f436f8fa702fa3d9c367875f08e23ac4712862b8a2a14ea251c62b0206128c22c84771c4a14542b48c290912453402a914b1afa12b48424c29894611ec69984791c5630a43ef514d88aa0fc4830c5a9079d128e315810320c2128c200914d002e01548698d7d1c4a145484284ad2295453622a83b5187230d41e68e8b095a3ed46be844f0a264212251c455187230d42b48e250802434c00b84a30799452e22a840121bb16a41e55061814200840518d331b6e016c0bb8f570eb21d9486990608c57115423783ff229612342b3862b21ba006405183cd1b6e12b428d8177210518ae22a85a90c55437623783b50d9e1be47d3869521b9452e1ff8fe904c11f1e3e383c4a29311ac41e5147919604ba83ec3f520f9451626b8508a0c302b47129061228711ac05843238ea21d943a98797064545062388492a27b44f489fc579092944f622880d119ba00e402d80a70eb21d947538e2b08e612342bb8e2508d620ea89dc515201d416620a847308a20ed461c8c3520b205f40bb8d7d1b6e015405183cd079e1a6c25e89c1089e149c89cc59d0cf1416682c804301561d84812c7930e8e409282cc60f0df607cc133847308a2161c20a8e8d091a0f3c02a8d7d02fa0734551502583ce07fc14590249faf09bc82c464586be3f5a31fc645088218fa89bc0e302c544d62bc81da9edf0edc03d8f6ea26713642ae51318d12211a897c54302691de60be8d688703045c17d8779070144b63b080a6a25713f40835129823604ba893c44b0f3d44961c7827ea2471a1442342ad8d020ab2890c6991db5224e3648892a23f0e5c38a50619a6606447124b19871e190a16ac2d50e96418212dc7950f02096c12b842f1631447602280a70f4240c2887c39720a143b628d90ed0fda02a27fdc03900b63fec04347d188121f420acd10f02b13a263ac87650ec21d1c744511b81ae03f288cc30b0591445e2338f76a22b05d418f87b581560d3c3da875ea227079c0fd5111865a18f2887c4290161443602188aaa2171d54041486f84de20ec05a800b02a6095a401c87110de00d224cc04d09311db63b68802a0b306444478e85016d1e1e28d831f02ba1e1c82c5109830202a2883c197030a058c0638327050141ce0679072a20b211c34586850a75440e06d811702b1017e02e805ea0ff033c83f51018eca20ea857c46b215d056e28d831f02ba003c0ad50f7874243da82cc5ff20b143fe2bc848ea1fb0bbc09e824d01393e2623b8f88a1f70c7c12e50c79e82088402d80b10072021408b8385218d040634981008117005c04550f988ca36420f4c1e91d2a3d9a770c46f1dc143de374834ca1eb1d9c7898f66a1e71d1c12e415d863e05e40ae50f181ce06540b24215857a0852877c0770fa143b60bb8158a1d73acc05450e98b6a168c33c50e7839a06ec46d50e58192070475b5049886e4122871c2f70561438614b83830eb526d60518527065226d286cc46721b142ee22984909e571d743aa87590f96018423280851e560f7a782c4511e0917f62f985fd0f593dde03287650f963ddc059503d8ae642ea0adc7810f2a056c12b818d2079437e02283c2a1bb11441ff83caa1b31f2c3b2806520fa02c4829c4c9210d3b86203848e9b2301841f0480da0a636644068d9108ce34440678ee108b2414c6cc880d1b22118c6ce857311393b864068d9108c636742338d1120a6366422c84370ae6068c06180c70ac201d4770480d901a36742358d1120a6366406790d8a1b716ac31150d9901a36742358d1111b6116403b8eb7072a414c6cc8407128a0faa7d6c45107fe0f325f2c53917c7)) (q (ReplayFast.packedGroup 6 0x30345f6829517920af450f4c0d970e161c2da80cf08ea0a6c14c8045075a065c7d680c301c6016403a873f220e1efc7d48e8e970f16d40678b8697db109c5f64b87852e0a543118a1f06ba28825bdc0e3030e014c15e810e819b033479e45b59f4a161c5c3882f181a16d42d18b7b0526109c4ed8bf517aa3f645cbc5271fb9126603580cb09312e1e7d28587105e3f141fc83f31f5e065c7d68fd9087e31b44ba85ff172e45545c34fc59f4a161c3a14faf884e16ac5f64bc9884e276c5e44fad832e2f8614d8297053201141d680a718da1d843ac85ff0e8e1cfc5f0825700b209a45404c6d852e0a640228c6d014d1ed614b8295008a06043da4fa5a0923e9421389db17ea3f645ea4fa5a092109c4ed8fa50cb22ffa7d2cfd90cb22f9a745ceb11329310e02285f11d16310a7bbc18118553dce23f81a3018d3d8615982169db71a7476d4f5f919e3f125f0c9db17c13d36358812505dd3d2635790449e8f09a412b4f3d88ea108c85d4f31857a085a3e3c04b0f8d1ad617a86b490af010c42b4f2b88323fc2788c17721d93c2603890689d771474803478582de1e12752c2f520a924de01e89369d2b119c83e415d8a3605720a3c04d028d037e14d80de893f0ec424f4e8d80923d82156c2f7055939f623390809c4b1a048714e1b80aa386a37ec2f70df9387e240905a9b63147c6d849d982e62762644c47f03660e5c0644c7f8c163d1a417c045105d31b674a825c98ab1d842ff90f298870a5c14c825c905f029c3b087931d75209e125809c840f01c42078e07076e052402680e303063ff41038107104e3b6c6ef882f09b60654094482f80e2209c4178e7d0d620fb2618c40708de453a5fed04906be18825bec0531e112736256842c903f013440f47ed829641c23cac183033244dc1c381dc898b034424c44bd897a1e5471244bd808a4222213c17720d61fb4213442d809a05047b1442785360a5c7d8441785360a64022904315d90ffe4e6863c802b0a6c14c8295008205f400a80fc8023004462183ff1d1a2bb21ffc17d17c200446218045075a0a6c14c8c8918da0ffc205c73f21110ffe032805b18aa2e5c205804d16fa0a4c0b6817703022ff461880e31bbe03440a081471e5e025a008c011172e3224636841708a23a92008cc8918da114414d829900b600e40088be11ece1d6439f83af18aa11bc1ff8eca8023015401c805b191231b4228829b05320044213846708d61cfc62a8c7f0eb23eb41ff80a5097a13141e781771e222ff429090468023015401c805b191231b4228829b052e0a644ad87590e7e387c21683af031a31547d683ff097a13141e78f1100222ff40c18fa49e232df4149913893b7011414d82951ece12d44ed421580a60852377c0450dde3d9a784c2bd1ede3d2484b4ebb85320a5402182009d4b014475283cc99133224746c7610e8e3892644ce8d19123d9c5f080a712b601145cb8ebb18853a9614d8295095a13045f08f670082276e0be89db0eb91ec61d687b09d1b118414b8e251d4a1d1c000912c802b1dcc00a4e8b8e8e44b249bc299052a24da715c299052a010c0fd4e25852e0a648134e1f85360a643b2873f084e02c270bc0612155383e22d83f71b21377e0c283270332058a699c19b0a4606140b24cdd8a2a42120fac7fb12f23d9a01dc03b19ba34cc70b90131c5607d470f846f007633740fa8e1f0846192c71480d1217534ce0fa8e1f007633740688d329afb16f47b9855c9a6700ec66e8e8b0496377c6998e0f1af934ce01d8cdd1d16092c126804d0292207c011806b1f9223b46994e0f9d1a383c01d8cdd03ea387c2118f6702fa12d43ae875f0f863ac48188e2908a640f424a8e250ace3eba746c03b19ba07d470f842308a226947468e290c9638aa745c03b19ba07d470f8423029e027248fc5d10bd107d60fa803b19ba247c70783f31c2e404c3288e2a9b6f04f404d4c3780860292619c06b01963c224b8c1a10f5d07d60fa8e0f123f00ec66e8657134a38a20fac04503ea1f8401d8cdd1ebe19442b38e2b014e1d6482c8e251fee11f48108d331c2e118486c84491eed07d6789803b19ba3d9c6be804d028207d4707841b1d1644f20fac03b19ba3c4c7b38d7d009a1f04576906b21be05b46db84ad1e79048681d883a807700ec707803f02420fc41fa83f91c2e387c237857903ea033c69980a70eb21d947a18e2b22b63f0c2e48e25087218de320846b04d23d020fac03b1c1e04841fc8e1f0af20fc424a41218242387c2bc81f50242387c01d8e0f075a18dc699891f08de11cc2388e171c56389428a91491e9a1d9a48fc1211c3e07d4451c453123d18de2298611883e41fa044cf15011107d671481f502da00ec70788291bbe45846be805302ee36dc071814522be042222fc05b1e6107d68b08d7d0242387c01d8e0f075a2bb43d88c2b0b0e15e425687590076383c37d8145083e14240fa8433086e117c69980cf14be14b4856445f8eca452471284d721b2385a0fac41f0eb21d9401d8e0f007e3f0c83f8e2b1a663cac8a48e1709ae3892090c03b1c1e00fc451915d0242018470b80591059048601d8e0f0c6e25c46db81211a66118430841218076383c1d68fcd014218dc2c3803b1c1e00fc619842b08b2117422d845f1c4a385c71581a3076e01dc064826904fa09ec05387610eba) (ReplayFast.packedGroup 6 0xfd45f0440b81e2244c8048fea83430dac0ee40c181e203044898bbc82df011448980c1014e2fb43b040f18182244c3c78cf71c9a03c47328cf718d2319402284651fa2256c85087590eba1f2c3aa87c321f2109c1e2857b09361a1c2fe902481e339347e88df500c201141d6862d014e42843ac875d095a1f2c3aa87c31e4202141e28fdf046e08ec09585870d0e118c1eb8e7507c6126c08d84cb0fe220042ca857f0e7e03c463640c192260ef40358ff70196053c060847b081e0fa479d88db013a136c0c681a1032e05bc8aa866c82df397c6cb8f4f1b9d03060a780cb00d6244c02283bd01821094748881f1866027400d840b02de06840ce866d8cda192c637416f92ea192c21f80451bee36642c7816f01561d743e18e8c82df05b40b781651ba1102e065814f084a0274126824500d6207c74883bd075a120470f8975033a065c6308f4d0b1e19b46268bf708c6102a336c24d048a10940a7866c8183053c0658ff700d6244c1d68c6718d6393472f8463084a3a44619809d1bea006c122824d119e3fd44ba80c1087e39941408f81071e14740b58dce9f4b0a740864f4d981e30443d74e81a09a1d843a38d0098db3a046cb491398da0fcc1fc86510cae244c83e8d0292273d3463683f10ca2195c32c8e7108f601ac4894f4d8cae196463683f31cb53d1e15983169d1f011429780a498db195c6368fa51f523d34022862d0cb23d1c7474fa9a2aa3eba7d2cfaf18da1964682862d03e6011405390a10eb21d743e587550f863ea41e24f4d8ca237fc72c8fd11a053d1e05390a10eb21d743e587550f860f143438f471fa23e92336c7af1e9a198433686ab098e1432636c0cb1f46098c6364e91809e3a42883c6c30a1d43ce0c6882a98c7013c6194c618346318c63088cea1db11fc0d180c8a1c7130c161810ca15b062408150ab8c72179a840c0c30046041c18281d882e7146c25a81730a6d41f68aa8ceea0e31ac4356855ea0d3031470f8481053a0c147af4f8184e217fc0f38f80856b0ad418b505b884a30ca35fc2ef043e1afc2f350458312411282ac145208f062415e810a8bf7018401f85fb010d41161d481dc9f8b1b0c1774e1782361ada2fdd06d07c2385c08d8fc4848f17ec2fe414d809e053412350438d56143a7d1c0cb00d6053c7d1503b87120a02813c5f3227520268aa8dec8f1b1e344045025875a1f2c81587a8a01f19546fc5007805e425a7f8c5f308ca1ea27f5c6551b351fbe25984af0fdd3f761c687149f9b12ec7e6415b82f2056a36dc4d10cf10cce36d83329f9b03946d84fc58d6e324c4074f479e8e37ba0f7c1ef0b093ebe32c8fad8ca239c278ccf190ac13ea63438f471f4b455472d4f4788b601846c880871e7b08ec73a4e978e0e1b721e0c58707813a3e32c8d04923311ec48c4e81857a42e273ace750e0a20544054e2b86de086a6dbc04f084a3a02162c20b060e0dbc1624d0183ce3a7a636c42514491d1621285ee84d709ac136874498ab10947034187830e05a2621c21904360af41324c0d884a36da09cc13901c204a25ffc5f91f2d2fc61c7828097172e2c5c883f518a12e2e1fc83f317152dde23d8b7697872f0c6f64bed9992012c2c790248b6b11fc0d685b502d52f8632a8e50979317e461a4bc3807e08fc2c781fe977b195467d478f9c9a0fd467b41b384fa06cc540440b8a3a17e40f3840b0f1e3e0414581fe84a309444ec421f8486087a5dac0e702d508d62e58234975f038c0c3909697570284035804f12712e9e00d8fea974b0a74150821c9743146c0bb853896ff06b4540802302d52df635686b1034615925bbc6af0d6201dc1f749db832e059a49bc56f1cdd1e8605587a1078520be0228175063e315405547b58ad215bc68044c582823a5a0d8c5530ab2142a09dc07303621364070813b025112f635783ee884f1194836440b8a3a1ea21a5c5150bfe403a14dc51b0a2a373214cc5390a7a10a41df8488852b0a8c14f8168817b02f420584bd052e0a6414a8045014e1d843a387b704ae0a6c5d3825f1756109c146834a884f12f405e840b052e011405387610e8e0a6412b829b174e097c0c08baa8537011405387610f2620ba05ec7b5008a029c3b087b7052e109c05e8c0d17e243dc5ff40bd808a0eb414c829b014e1d6439f80590ec21d1c14b8197098a095c5f08269030602f23dac40b008a029c3b087470f260a5c14c825f0f6a2fb412b882f851638aa3dac045075a0a6414d80a70eb21cfc02c87610e8e0a5c0cb8185098a095c5f08269017b02f406444c5808a0eb414c829b014e1d6439f80590ec21d1c14b81971e8e0302205c4bd081613145d58297008a060405587610f6e43dc5e144c5897a102c3da8bb505360a6402283ad084e276c5d28ba10146060c07180a71bbe1d843ac87930e7e01644178b7f08461312417cb770526018449b8baf16fa2e9a3dac4bd08160a4c022842713b62e945d084a3177a029c22e85691e261f8482c90bf07e62dfc1038bae8b6b008c0614247848e0252205c82f0b6a033c22984750f6a161c2058bc9181b109c0c08bf088170a6c14c8045075a065c061805908151ed62da8475019e20bc2298c0d0186065c62186290dbe109c3da8bf0981b0a6c14c8045075a01643a0875d184d2f2661583f1170f15e483f482f970e16d40678587105e)))) (q (q (q (ReplayFast.packedGroup 6 0x1d643e58e0f0b7a46ea646c2a1053a16dc10d4c1788323fa25e5c2ab063e2f2a5efc753156b3c4c8264a3784f20ed415082a3014200d403b8c53232e2e4c01c845b07ee029c78987e1091215bc6464a2f88aa0f262d48fbc851316a47dd4279890a005c0288057079209e41448ba91702121417182d7049e034c11f91b50f7210645d883f714350a265d48b8105c60b8416b824f01a609fc11f8a1684f301441e482891726016c17182e505c20b5c02a8bdf00ae305c2308037002e079c05387591e263a243b287cb0fc209e40588c8b031a1ee462983af07ee42d439f84890a86035c55a428984de015c0288037002e121417182e105ae0a7414485a90f72029c12780d304fe1d6450b8a2f146e1d940fc91628513015c028803705c20b8c1448461090a0b5c14e85a9049e034c50b8a2f146e213c0fc85ff1831470e0cd816aa38320fc3ac504188aa41028dec29f0546065c8cac18502c53c8632c8be887930f248dc4677853e0a8c8ca43c9a382437420c83c88ceb08fc79043c987920b5c02882e300ae093c22a8019002e19cc33b829f054646f48e186750c0a12047dc8f5d236e09842948375032e058a33ac67505c617448cf51c38cea15d487681a30abe39dc8cf51c185ae01441718057049e1004860914b079246f28dfc65918b533762b48cdca37b13942f751bb8b52467a8dcc6591919465e0509196a36b09c48da51b788aa16a431051b584de2f0279ecf3d1c1d46ce32c803a9e47097c2d58f22a36310944334e838c3a16ea63ec65917392ffe7418bfe948f28fc523834114ad2e265c4823f1811315e62990d118f92ad614f82a317f62ad463e4bb38cea19cc334867717662fb462b4d6185420a746b051af895a4372775c3f91dd540d614e82a32069229602088a49f1b0a8415183b71f1916d629185b4a32f01ac8cb4ab58a4605aa047cabf06822ad2046c08d011e24e2525ca4b14860ce4529482f808a02ac4178759001e1e040ae418781c60ca40c3469d8d3a19e28d6c7751d8e132a8d5c587234d46a62d891a780aa130420c83d09f8f11547e351a58b6e115461449af80720af402980611e42021411b812b042b26bc10a51a38ac246862708564a33f10642f4519d81ae215a86ec455083243728cdc31f1b75466607181869f2701447c95197876a014449c5195832e030c21f816a923b24440fc891c97bf2f7c5ee82eea2f305f48bc49258cce24928c9c6b10a15357e0c08d5ea3233bcc1bc518f82d605940c2832e9df719ac77d518d83120af41bb518b94021c9c5075189830205dc6da518786de04327a6c217174e3d328c2c51b0a75460e22d9056845f03ac0b4422b845608bc17751819b6219e285fc45b217e45fe7e087e0a2fb1a1c2578246a2f7408472d5179830235ea8bbc177137544f6237913c870b0c7c6e1422185fe016c7a080b104420e128bac68d0df145ce071818302d145c6206862e8dff1bfc0b250c3805e007486181c5021d451620f84710ae6413a5f1c04503022f8c81250b38ade1ba414c50258dd22652317c575228917ee22d8e0f0bf618bc8124bb397622ecc33c4c93808a029c3ae87c3078a3c4c3f087590f961d948508c93216545be3b287cb19252fb62ff8bec9fa73f4c2844f07a2b635623ddc57308de3c1a1c2c117070a1eea8b6c733167145ae071915d8306041a649d15d19251d2606a8748a2d305dc68b512f9f9a19e20d7c1af1045324e73e90b5205e3a4c1128705192644ba8b3c38d0c8545960388c54a2c72ea47498c089f4b0a8c7d251618d5e1aac2f64bed808a2fb28aece930c6639f28a3c41f1e4d44f6204848ca27301d411a512da25a39441fa8cfaa25b0fcc1fc8cf286970d2c0c081ea9e67060c79950f9880e0faa83ecc4d07ea2e327dfc5f31f7d409e0cd8f34a01f256c0c08e8b9d161d7a803c46b0f5127062e4901d08f23e5474885ed09a616bc36189c107fe376a7f5c19907353f7e0d2855c9f5319c437a4fa18d5a18fa7a6c35d02d13cee017801d021d3ce68048d9a822310240884f3381c63ce2793c57709293b2620f913e9d2310340884c6d895a3d8a630c8d51be5310e6ed90d097db11b413c884f909e029a5f0cb9702d5048605387610eb21d1c3b28120978743c419a4bbd88ba15a445d4baf83120af48034b7f8b5e1a6410b45818bde17b42c085ba92270c7c0ba825b03d5052e0a584c30a211e3e25a8cb08cdb0af45d742c38d7a0b0c26186a0811308fc044904c8b7f0c7c12d414d80d6032c0a68ff48817148c5bf416f829236da060c0c10c96244c0b78f268183244c06091551cca01141d680a70eb217fc732901b2276397a0b7d155018103c61c38359100d03060b780f1122603043258e4e87af068c7d040c18182011407880a70eba1d543ac891302de0eb41fa8f3300c2136c3a190a1010a090411d85890256102c07685bf08ca0f5c6fb45bf8f963644836811b025e1dd440a8ec70b7e409c35b440b81e203040b7864b07ea244c8048d9882df102c078891302de011405387610f262f0c799900e8bfb144425d84de881703c4060840b028a18b448983d717c10c5e361831687af0114053875d0eaa1d643e5805301da0eb41fa806109b61d0c8508085046e09042c384ad2172310c15e81e507ae1cfc1f081151d91136e1fa8f20881703c448980c10816) (ReplayFast.packedGroup 6 0x42bc0c68f7b1b6938ae7158a5a9d43386475081029c13386408185791c123a861fa842119b1382680490d91c123a7e3ac8aec9c53456c713448f9a5e3ab42474ab5956a1d9a247c7571c32040c2bc848f1c163a8470a80651c521d9c7538e9e9c5338640818b791af60104789878301563e747148db49d4338640818579227938ae2b5803a891f01140538e19020615e43ac87651d4233640688ee1091e38542398e2a9d431d643b28e191d42040a756cd2f1c32040c2b9903d01a233644ad87590eca3a867a18e9f9f86389a745c23f007241343c8875d0016442a715ce731c4d38a68bc8e2380aa05142608f629c43150c3ab4e198cb238a2709c0c51c3e3d7a708c3af1fe138266bd84a3231137762518dac99270fcc6494827829e10944134db3807a08fc0434d79847e426a696c60d1e5534ae2ff86c68eaf1d5c66bd1b3020532464a885bd046e467a63ec7b9002e0a22617c3ff04fd304e31e83ff15d1091e1d7803f07ea0f0c1e28ea1205612bc25982470fb91d5e2108cd7007230bc7098c1308ea11cc6968e231e861d9c789904d014a377478287569827304c7714c5789c24302617c40908de30bc8a78e20985f1024609857900763f0c3248e22985b15e47e144418882188260dc3f5222d304e2298e211813195401d4b7980aa2de25e5c4511795278620a8fc28f9310247e147579c1205b466b817702fa36cc6bc8c09020627843e487571b6605b470483f500c200fc6098467010a3b040958197019e44d24f0c3f5007e0f0c25681450af238444f04c139b6638241fa8061007e1efc3e487650eae02144a8812b02da30b461782210af23b040cb80cf03b530262518cd707ea116c8bf90570a5e42825b2c6e70dda00ea5a1c6551b1d2d065a08b430e662d925a0c7190e4e2d02601cefb0659300625a908497f705f475a8f6697e7060461b40b7886e10cc05b905321692fbe715821897d305f47b386e71d152f761c4839503c12dd639c8b7497a71c7c393871916b52dd63998b74979b0c347fc4b058e3e1c9c582442181a2108489f4b7988262de25e5c41321fd2ece0c890771d0a40ba5c9c087044234aa5bcc4c11e2d1f3e3b487cf0eaa1d9c3e083f51d2a437c7968d2a96d70ea40f141878a4e061a3d6c57d0f5907b625681ec95e7016c059876d8eda1522090c26f02412bc606080d29507004c74f46c7808a0eb428d87a90eb21d3a0d6c1ad0ac118be0a2862e8c2715f430986c70f5929fe17a80f7056129ee53d8a83067e29fa577caef15e22d3c3938b6a95e31c9439e8b5c95df1ce439b871f16a5087602982bd0439286630385848aa3013c70c809a8a9b15442a6844e942f11fc63f86790e0e3c624f4c05b22851e6e50c828d142d1e263c4879b13d105561c386dc800f3c4c053800702a9290603b847b07d509e6026829d054605048ae408d84f202345204a2f809e28ba520c659188d24be14e82a312bd24360028e9e911711847a047c7809a3ab2149c523053e0a8c8e1408d8cb202345ce91b9011a0a4c32c865103e61f1c4978c5a8f8f0fe4850804512b61d743e183c50d0e1d543ac87cb1e7a136a149cc7d121a1964328829318350c6e206888a852708fc0a280ed007e0fe414e80a71fa2022485088970ec21d64256800b00ba1e4c3c0810b0f8e07ec167816d03060bd43ba877711fa44c4497800905262de45f9805f06363ec2486c90d0cb21944497c67305c2324430284790b92456c888490d98fa46fc48683f90cb23a8480b8be8921b196460d488b8b9217b233bc03f1fe50f260d18f3e85430a8414e8053043502360468017006e01340278677079224341f986510cb2222a486c6510cb2324c445cc5b2026324233bcf21019619dc44586591801222e05387610e8e032c7fb888b12ea3adc0c6826910563d3c2178f971825222e32884810cb23242046c08d20b60f2632c8bc4811b46e40468a2f02823e9425682a3053a041c0c4816d0f620fcc4458c0920260f22445c7b107e6012c052875d0ebe3c4c3e18eb10fc20f1c1e49013184642cc62d43c9815a0b8c170828704c209bc5d9890d1f1902368dc808d14820b8c05682e104fe0cdc2308045014e1d843ac879d0eca0f241f8826f016602d402c814f00fe026c11b82910cb20e04445888d12710f2602280a70eb21d9417180ad05c209fc328826f0792458c8098c1887930f24208892f1f19290614e8f22811b46e40468a2f85420a742d59022879346fc02584611d261d9c3b487650f821f3c3ef83c3216a415c25684c90ace053c2128508811b02b417182e104c209fc51780a31f1a0f241f9808c87930b8c05682e104fe098414e8c0918460f245e94a2f85c602b4170827f04c228bc04683f304de0a7c14e8aef15e224345e58f8d184502361378a1d121e24340468af2945f300c5e68bef04de012448943c984de0aac5774279945e11841e4826f04f22e4c202c05b1f9602ca13cc3c904f229045ee4279945e0f2413780ad04f23eec5c98f670eb21d94749908f1f1a01c420280a317f63aec62b4fbb945e09bc2308c8d80b643d40594b89853e0a8c8ca4a4184f2050481a43c988aa09e41e44a379492290419c8a4e945f09e45178bbf146e26945c04a37a29a28dc144c455051128de03f9093171128be13c8a2f146d2e267f28237191a2e2401c8237014e)) (q (ReplayFast.packedGroup 6 0x6b224dc49b120a1fa425b468585ea03cc3428349125518ce34482250c65470e1b88f8a94db072c0df8a6ca37f35a42b78d64a37700a400c8106a24715ac2b48dd29d4b1d2c09641ab83560322480c4c702721ebc62a48cd85ea448a448c885135222dc46988c505ea3a9407b8901224503e607c80f5112122c645888b703f223328dcc11721c11b6e18283630755196e357823105dd170631e82310c851666302863c8243144428486bd0db5001613781210bf2001400085c08b2f165c32d8598a0871ac48214c959982325432a8cbc992b46ec65b91b91976114c2bc841f170e3f0c64a8bed197d46ee0be8ca523722de465d4f3b857a3cec8a651b98cb233028cbd01712e306744b84f5f8eca17cc3d4800d1d4d2dae7af813f16d546566df83f51b91461e35886af07cd435623790d4a2f3195c046516f88a618928b6c0f9108d0c4e18983150a1d458e8c381088b431684770515d821a0a940fe4629a0f2097c314514d84be087283cc6f10de6267a3e2c69905911dce06b851b096a232c3df87c50f021dcc7589078a28711441e551418bf2401a89fc51517c944e60388411013544d61fb8fce8bf70fe482c87cb0bf51b263648324a123424485751218b6210642b1468388263fa2309c6830c25422602290888b9f01ec2e783eaa233194473a8e0ea22f083c2f25089a22e4222486c90d014d1fe602281770a361fe2888c6f10cf10bf617e867f1d4a2404226510b893603dc25b50ff94fe2404167455b8a42156a87ec3731da5429e349911886171a4c18582ca824f049c85350f586ce0eaa482c11b0261133608d849b01ee13344828130812f025c037806d21f9025e04b8099048a04f2871c6df17c943461fa8d90a19b17fc23287dca18f010c4274f0d88e23c3284dc5772281424e28a856917c93a1e74389e892fb1b7c4be4f15819e3b22211c42301a23c9a526c05b14992ffe5e98b7516bd2b9e20a85a90bd12b265738ac8947700e45ff80a6947328d451c872114750f3627383cc97ff3c5426d47c7853a0a8c3e34bcb819e2f2a526c765215129165228339149915661378bff108104962ac8399024a0cb433884dea0331ee400b84031f2a10e430683cd079e12842d64ed580b6118405390191fc916ce2d98ed48aab155457450878c821c4243ec04510fa0f1a82dc3b9076a131a5b3d05b16ce2b3282dc7370e622b4a54cc6dd133d2a5e54b871715312c3e38c8ad48daf1b5c7554b0d88fe283254fca9f161a2c3c58a4b0d8a6614c45864b0f8a5e2c3a314c435088e18a2506c0750185281e5068a06a0af37f46fd864d1be5414e42e828b10a90c961c18324917f22fc46080349c4f40cc7134f6588aa3d9281ec72d0e362b52546c10319a20fdc7024a0d82da2a345065035820605fc0bc8d64a06710cc21b8560a05706043ab456d80761d5c2b681029f1f09fc7c782808b07160c20685d095af1c8456b4acf959a2b3c38b8ad0a0531cac5b74b678e562d9a6afc17d1abd409e35586af0bd53bc62d585ee96e71b9c2474b718dd23bc42474b6f95a61c7c56b4b6795a61cdc5674ae78e421cb45b94acb8e2e2b9a564cb7116de1c6c5b34aa58a6614c44d64a8d8a6614c4531498d888a2632544c387065d29b65368a891592151c5684a898a8a150c5654a6d95162a242a08a8c940f2834503852d140928365068a650a5e29b2180c30110c118ce3198e74953f2a84552852d153d408e12a8740a0331d743aa87590eca431a80bc14f2051400628a85691801186630c86fa9fe718342274edb9db604327f8c6e71329263621b898c9fbf1d943d480b10a26421a7ddc7bf11953e761ff90509f1b40bc85a854309113e2e1058d2e9eeb1b543874f3d8ad64212757c0a109023aba101c03d010507f6101800503f92cb6596833916a13cb6331866f0b753c861ec8cf0931b3b0c19780e30a4e263278cc2e705b2093a78bc51508d63e2a76ac3b50b423b52416c4d708ee05142ba8fcd081a20b48b88f890a1e130c2e286c30cf2376c2908fde9dc71ec46158f131c163b8a782d02f0fca460a771c7e123053b86302847d1eb93b060cb89749d6b0e2c1d54ead809a416a742cf9d1d0a42ba750c2ab007522960be88a49c5715d429190269c53436422491169c4f11c42464e198b8a286270ac3a70f5d382e8b787589c1310dc1da90331e5534b621c8d2c9b6b09f45404d7b8e9e35860bb90cc9a5f0c1c8904b6d84163a8a360c72716d916be121913882971b040a542c38b5e0b0a13cc05321c508d61218234840f09e41034cd981c64062633c0571ac129fe3458a7e827301b409c44c5819613125bec47f16f92d8e0468c6683ef011c0fb4af388fa3dd24c6c0a320010c86025898c852f0a5c190448f9c32040c2478af30af21252579ce19083e040a3e7c6d5089d091e2328246892b033c24a477da2da2d8a247ce190206107c69787cf1c2a123c235846d1c521d5a247c7cf1c2a38640818579091e11447058045086e34bc57990d11e6a01640c6819b01621df46da4af38f9e38542478d2f08721d5c6bd8cd90a2a10cc01d856b1c123e542e48f53099218f4134870115e5382601d864f1c4d35ee70c81030af2034424a47cf9c32040c2bc848f08a2382c21b84331a5e38243ab8ea1201235ec3e78cd901a238aa3e7ce19020615e402287cf205e) (ReplayFast.packedGroup 6 0xedc06580c1225a0b4c05387430ebe3c4c75887e1076e02140b880d1019644b43288e5d0c1e023462f85870c5200ec2238445086a0ee401890090c42364c36f905903020a6472b8567142e051413c42d3810a05c4060860f076e0344065912d03e60b4c16882ff8ca2341a169c45b0c1e02341db808502e20344065912d008a11141dd83b9004e10f41698b9f0e8622ac2c385670f6a068c4a48c8921da44cc73b870704f61afa169c60f03e60b466138743214228ec3ac868704761f2c88c424783e605c402280d1010a111c22284350066007c21e83b71ca231ec63b8d5101960304053912d19f6183c850867714761d643ae897900c2161c343823704761f2c3aa87c3043618a41238e7507c2188423186990df21b341eb8e62848f31d463c82468363030432b8d5a82e3034404283b51c7a05c40d88d3f019633a41da83b71c6a00e403083f71892311c22384350066007c21e80a7112e1d6411b86510cae1f2c7248e471c1e16ac2de821b0c4218a47688598836302141da8e3d02e20edc71a845b01a2009c056806501a620ec3b38f131ece05bc6c44171876a37ac1db8e35010a38f40689135209a33a43ac80cb0eca210469f412d827e0c5a068c085076a0edc0688171025a44b471a83f719d104b60b880d1076a0edc09681b105a60b446c98be717d6362401c8027217e3b542b48d13207e367a169c867076a161c2f088550cae08fc33b8e470b5637aa168c0d102e20ed41db812d036200e42238435087a195c04690091c6a3124723845b02fa0b4431088a5109a132436f90790ace062c83d91ce83630ed46749009196504b60b888670066007c013803101da051442482d310aa06c417f812d0eea1dfc7638839088621ec27f84ef09f6200c436886b0ad2385a169c5e10bc6176c439887b10ee19f41818651106220dc40a874b0e0a0b4c09741b1909203b44338033003e009c01883b710aa090411f81b11be20b4408d812f0eea1dfc7638839088621ec27f84fb100621ac2b486b685a3116c4338033003e009c018886d20da13a427187cd100621ac789852f1ead06c642480ed077200c41db82790d3e21ec2218831106620dc42188fd0e963894894812f10be21b408982d1022e0a7435884e309be21444cf853f03621b14352888282e3034404283b50066007c0138031076e38f47288cfb225a3f444338df902e2212433a80ed0ef2215434f8773048221ec401844309d220dc436874b22511de611b8a3a8ee703b442483b9076e2154120869f10f6110c41b874b100a44a4097857110da044c29f84de8d3f2154019801f00621b0c27d85dd0212414c5f7828f1ff2218a33ac085076a3ce471e4171810a0ed471e81451e7103468d8801f004e3eaa042c435087a15e444e841f084203442bc8171019e1a7c02283b70ee61de403083f51336267433a87530f9a02140958509099242d42138d5c8ef3352472e8ebd014d1dce0228cf323b2328a34fc435219519d67898e8e82e310841da8ce90af210d420f907f1f8634fc7c38e48809305c402440d18af210d41da83b701a21dcc71a8675031236247b387590eca107c7e1907f1c9239cc69f467581a21dcc1da8779066e15e41dc87a1098e1a7c34888b711a2407c41988fd0cea0ab23d0c3b50af2007c0188145020e0af46f5867588420ed46748039076e38d421a80a5109a1d643ae80cf0eca1d5469f8f430cea47547244779876a31246238447086a10f40b6817d02ee36243d08dc08ee7034421087731c1605b400f8031076e05f40bb88790ef2372c0a28107057a3f446d54879895a111c2228435004e10f401883b7052a059483989b5031a2f1c6c98d1307ea40bc43c90de978f00c469983b70986267c62f8c87178e01842318fcb0161382e0b68447086a10f45cf8b9d02fa05dc6598cc10f43130c4da899e8ee715e4256877281a312b401d91d71c160344022803b030215e4256843520fe0fc43d04e0b80760604013843d1c1641cc06851d7807615e42568421088e111421a83b50772009c21e8031076e05b48eb84c703161a6c34b90730ee638d46748d891a7e018401c84671ece1b2c3b08759031a1edc3b2816b1d260c648ef86211c8d477e37691dd851a0d328edc447086a18828ecd00304ea341a8ebc16d0af212b40c187731c1700ec2bc8421076a10f46748dc10072146c46088a31c8d230637680ab1d6614ea3b9c435087a474c3d8404980921dca068c181076a0edc06880a90eb21d944608d3f108238d2460c3b70af2382c6a48ca307ea107c4604e0b81521d743e187550eb21d9400f8031076e382c679805b1e8639748eb90091362364a8ebc43523ab0fc47e14e0b919210d421e8e0b23a70fc42464e0b815230ac70590a081a30604068884ca3a322f44b0834313253fce23f80a10a423fca2d9c4550b652ae610482110069023e0478339068e2ae2831c1850336418a5dac60508e6190a10ac053057a097c0c48214832b06545da42af82fa0aba8e7ce431b1205f484941f583ea14ea8e6c52121d147268e48b170e3e2c4a8e5c26f1a79472639287371635471e50a828b143912462d08455079d024624880910bd9458e08691631d4547161ba8fa69e6f11ac28a8f369e4b100c7ca492b8d9a3c92482c6cd06da3e9a3f4c39d051e1e6a25bc93d0e5e24ea0d6c52308fe))) (q (q (ReplayFast.packedGroup 6 0x23e414688f285331b4c8ba4171812202140b88299125a129c15684b6894f021439389410d5a111c21e907905c20a1432087390bb224ea14cc1710122021422383b5087a0a6425384430d5641e432182711889129e1da8027087a1ab42539079019209bc5d644a78c1e111c1da843d0d5a129c83c864105c618d447044a787320a1214cc091010a0ed4013843d0cc60ab438580c90532129c4f7873b0e46274c57e89f4894f021443c872f0e3a2bf44f94299810a264c4c787170e5a265c57e898282e30244042817105310ab622384350bbe188214cc261113a245439c892082e302443078085088e10d41dd83b5076e07cc2d5824302e20e4c14c916f176a18847c585d1100a18ca14cc5ab0496111c21a862107260a7c0428027087a201c36982eb0722267c064868d114105c6048808505320924121824b0b5607cc3078447086a10f43128f8b094e21744a389870c66165c2ec85db1026263c82790bb0e9a07340b882ac90bb111c2d584350c4a3e2c222801f087a00c442e816b11da19042ec85db209e42ec0e681d3020e357c39c88d091db0ed4402485d888e090c1da843d0c6a1904402c3a10d6f193c7064633928e24b44c38633131518d61dd843d076e17442ed90371cfe413a253c3b5004e10f447086350192233c2538c21074205c231ac0d310c60a3442e42998b56476a048c447088a10d41dc8635061a024414c83ab05d60b841c683870dba21a43104663888e10d421e86410baa188214cc635012202142238435004e10f41d382990c42177c2ea867d0c82075c0e182271f1d0a661d38447086a0ed44e388430e1618842ef86b6812318d41868085100a0eac1b6836706d622743078447086a0ed400f843d0c4a16ac2f085d50cc641e4171892f179e238412780910531198e3568662913b111c21a85df0c49201604283bb076a009c21e83b705ce0e241c6838b019240dc2e888050c3a227412588ed0bc6453c06981b123962172476c0850bca107c450c0d310f61c7c441489d85c20bac83c8085071a0984402c447086a18942ef86628c6b2284485889d100a02141da8027087a1c9438f88ff12061aac4768389071640dc47980c90c6a472a476c60f076a0eac83c81d71d9223860468c3c91432274402838d07560dac478489d900a021416c831112061c7c39b890b11fe225e2ba9050900b02144838731100a23fa43cc72f0e6a273a421c027087a20e675b81bf019120160eb88548f430b6c75c477f844e421a3bcc6ad0d9a267a3b9c0f71ad51c2e13891ca896f12dc49640958a0a025235bc93b0e5624f2352c0851da63a8c36684428cfb19f44e7872b13a51a8e469872b11a11a7e43f81cd13a519f6398873713dd19ee0a2810c8ceb253c394895c8cc7249c38f89208887110c393873913e518a6393873313e9110e4cb871f131d0f5e04088a887030e044c9872b131d0e0639c873313dd0c5e39c89ce85a721ec395887e84f305dc6d6424788ce00120d8c8770c62220a0b8c961117a474419f8f8b128d0466299897a81a340344bd40858362046447681b1023221d4042817101a205f46cd40d1810a05c40c0810318ee31ec068801f00623ff44cf8177030e374a0b8c119036205c4123827905a3060401d427981a200c40b881b10232091c0b6801f04f212b4084817d05a205dc6b442d182e2111401881651a6606346cf85691e0909e61f990a0848f0fcc7718aec81a306c405680d1010a3b3a08cc1b1015a034404280d3029e04640d880ad01a2021406980271b6d04660d883b7010a02b406880d300fe05c400f80271be241343b0875d0f261f0c12383f1029e026c11b824d04f2364c08c81cd0372072c16882cb20b614442ef82d3077e07f407b88a085a7226c4a688e112f60aac1c042d1888e10d41db86bd0a2212b434d86972062188472d4119876e09e46c981b1015a034404280d31ca205c40a7846118be316c03f804505a2267c33d86bd02fa221446883030d4620dc3a58133022e046436542d1876e09e46c981b1015a034404280d3003e091c1f88027029e026c12683b50772198c165817d110a22dc07b84c711890a6644488b301e6244213cc1b1015a034404280d3076e05c46f8801f048e0fc4013814f013608dc82687610f261d6462f8c5b008a09e414c84c3133e0b4c0688445087a0edc0b681b90306372c4dd8e57039a0b442ae42d3803e00c408382a522250b461db8c5f18b60344222843d02da06e40c18dcb1376395c26c85610e161eba14cc01f0062245c0849163039a144213cc01f006212b41df915c848f0edc0428e5102e203440d88c5f18b602b40698447086a007c01380310cae1d0c8508e5b0b0e12b431090792012364c0a08c551a5e04320d8c171008a0344042801f00620edc12381b11be2352482680cb0ec21d748968cf30f261d54850823f011236cc256812b001607ec15280f7021a364a0d8c24702e2034404283b70362032c060912d0c1e09e46fc82d1199d09e61db808502e203440d880cb225a03041238447086a3f445cf8b9d0e86161c312862120f209820d8c24702e201140688085088e10d400f80311aa2034c22d83f3115606c43a190a10ace161c25686252012344c0a7842522c61442123c17101a2021401383b7048e09e46a480d307e640240b78d1284f305c402280d1010a) (ReplayFast.packedGroup 6 0x1a3437a86cd124d1a8e3468ed68927124c46883fd117a024404286a311a61a3476b88058e4e235a351c3fd117a154e399808489270ff445e8091010a1cbc39d872311a6232446b86fb1dae39fc19b86970d3222bc46288b705fa221446481d310990ff62a98493039e0ff40488085076a1bec5b888d28aa70ff424981c3039e00c422281650aa60e3400f81d5076a0eac1828107055d154e1fe80910df6124c0e78031088a070c0b2801f03aa0ff40488085076a2dc446989f51abe1c7c08484f713dd124e2a9849307fa024404283b50df62dc44e9872513e9154e1fe8091010a1bec33e449387fa02444958493039602141da8b7110fd124e0428091086a10f44028493076a165c33a83fd1dfa02140488435087a201424983b50b2e154c00f8031020e0c3c351480587fa154c22281bf1ef6007c01881d1020e0c147fe8e991e020a741fe8091088e111440286ab133e1bec36e480587fa0244042826523911a8e1fe86a28aa70ff404886fb07fa02440428435076a10f433e83110aa6124c2cb86a38cea0eaa2a9c031088a06fc0b2855301090ff60488085088a00c41fe836306d20d541b581690d6e1a8a3edc52f13711f4e348905a8d47154c0ea8553076a0abc35188b7110a13dc32a88c501ee36122a9c3b5055e234c39888c887fb0ff40e5885a87fb154c00f803112be111401883fd06b205a43e943fd810a248c39883fd1235154e222803106a60d940b485530fa70ed415788b28aa70d941b38085003e00c42a989230e62051448d874d89ee042235bc085003e00c4083810f03aa13f433e46a592361cdc4904675888e10f4329c38922cd169e20f8f0c8b2f165c32986491c75165e71c864d1c89154e491872b1241129e0bb8c9487fb075c42d42f1822e43fa158c55306b505c600f8031020e13e4087415582aa05c44eb871713a505c6390872d13e905564f789f30e36273a066c53111a102463078447086a0ed421e80910c420ac42ee80cd229e2382066c447086a024431085a7056203342ee86ab0c4e111421e899f02aa0cdc1b1836906aa26d436e817105e2074427e8a0685e3129c00f8031076e041c82d8509024a076c44882d3876a0aba0b8c3630a0605c20aac311088e111444f8155075505c61b481d7038621fc42f8849109a05c442842b181220334109c0850cfa075c1694171822e1a12048c21301220334042892110b61cdc0eb891a8123111c21a82130c4a024411b83fd019a007c01383110bba0a2c487885b1ff2074404d8170842703340488237010a111c1dd83b5087a0edc30e836b0f42084c188889f1ff2210c32185d10e1617a44a084ff0e4a24ca109c0cd06d61e8404882370c3a183c04283bb087a0edc2f382130ba240dc1c48ff90db60bc418786b70562278c38f89dc85630ed41dc81f90d12165c40987db0e9a20cc15880ed0cea1a9439ac697098d1ade4ab871f12b91a964db871f137919d607b86b9114d084e04882370c3a03341b583bb076e0e343668e770db60eac09a830f1f4e0a2c00f8031021a0ed449a8929111a24c40fc8772819b129c0488237010a0ed41098675019a110c35683810516193c83c861d125a42ac62240cd8d56084c33a825f094e024430783b5051624b4352907902e20b8417180cd11c11a9625382130cea097c0488237010a111c21a83b5003e009c1db89930c421cc425b85dd130618d42818de1013608fc66f4675894e2452109c4a7042624521fec033003e3d62109c26107fa1a942238435042618821fec6a5094e0244307808507760edc30e89870516193c32c8675125a07cc2cb880b102220543e9880f131639dc22189970bae1c944bb898307fa140c04088948d4b024411b813504c119d60428ea30d4a0e02331d19b020518d64c980850702174c398898b0c63260c1ec84eb12fd12de4bb85dd07010f5e1eb89a2894f0a3c04842ad8e6a1cec4f74171876a05c483c8b85047e301a14cc01f004e3bb20b8cb83047e301209ac033003e16ac10d40918c1e02141da843d02e20ab431880910d561a3431a813509ee139427d904f11c241e44cf82990d9a19d4253873d11fd129e1da843d0bb2166425386b6826b18d435584b7026a23ec2f185d9133626cc39e83d9135a13ac4d546358d1a1aac14e9079133e1b3431a8727121518d65b6889c826b1aac361868d076a10f409a85d9113a18d4331899f0d9a166440246638742307a31ac2270c1e0ed483c825f05c2238412780cd819a09fa25bc3b5076e30ec83c84b6894f0cdc19c84b712c625ac1ec8964826b1aac00f803111ea1cf447f8503110e043407b83a1076a35cc5e79078812318c415681710c1e0214223843507760edc25380911cee0e5c31285e70bca41448e187390a7e27744f289570e7a15ec34489cf0b2639fc2a7880b11d2270c76384f5026a26da048c0910c67110c04244a78122021422182ad02e2183c1da83b90d5a0e5c3669051094e21a2318c091122a024447c8085076a10f41db86330886265c2f185d90e4a25dc2cc898b130618c42758e3307b225fa319c091055a23e48e189470c3a261c34481710c1e0eec1da83b70d5a39dc1cb86cd131641442bd85930fb620cc37e898f0d1a267c253d14511c10ab60488085094e0ab41c044b7876a0edc1d08e04894f024404288f90e66241a0b8c09102e2)) (q (ReplayFast.packedGroup 6 0xeec1dc829d0d3918d60608e388607151c81541b786060bec4c74155836e03344c94099819a05544fa4095803e009c04a80988c53150c4e441018ace04022e7c03f106916be1c690f4889b0bd4226459f875e43322c1c6ad0dad154e3938b748a67167c7f645318b62433a266c46f21f112de1168582893711cc827449784f616ba225c4790b9d105e1c68284819b1b7c06640ef892e03ba1fed16113810e1e0a1908082b71e040ad4381875a105a0bac175105d0dbe066887e86cb2474478432790e6219c1df886a821f043c4d640cd836e0d9404280cd0e62260a066c1b706ca0c9c1b281b7019a13dc4bd853311790d960668365039e13dc0eb836f10990d960668155088a0ee421e83b706ca0ba4170838d07160e1c1c083a713ae25cc47785610d26137c4ae89c9068238821b2c365010a1cc448d4365819a0c441d583690db61adc3e980850e622a944644353833e44ca1a4c6e916e50c9e0e68862819b0334395808485a70b4c0e781d710990b4e019801f004e00c446481cb100506f61c3830506a60eaa066c155036e263c4f9838d019a0c141d5887b06ca23440eb8531139d03364ab81b7131e03341a482d2819b06dc4c7895707fa06f406688a7119a03cc169c8d1039621ea066c9cf036e263c0e380cc837b06dc4c7815513e60e3422280310f3e112c16988a7037a071c474816511a21b2477f896c85a705544f983b705a6045c08d88e9024a270a169c1b7131e255c43d81cb0d0a23420aac1b7010a1c041698155064e1c5c4c783fd83ae21ea1c0c447088a0bac1c38a98864f0b4c0db8993010a1c040aa81d710fd0b4e380808505a60e0427b83fd064e126c4ac809109d613fc28189c5134622a41df82f513be177c2e989070926279a193c4f7053a0c9a24dc7190109124e04083d909990ff638c89b887031c6439289d286bb267427b899a864f1aac2238445003e00c42818693133e1b741a981cf0212429a169c1b705a602120dbc39d036e0e0404241b78aa6126c2a98091010a277c25b84ff13460efc27b89b88233269c4f183bf1379043e1df89ca81f303e44a680f31135024604281190122124a080c3170e4a265a048c1b70d1a043c080816d0122111c21a83b5087a1bec37a89b5055d043e19381b7020205b400f8031021d0c9e0db810102da0ff40488085088a0ed4018862906ba05a437d8371055e0c9c31a89150e52246a31ac01f0062140c3a64629810a0464249c62902320ff4042899705a71c644c94119836e04040b683fd088a0eec1dc80310c6a0b4c4c981190d263b7c0b484930a62260a087d12b021d04661fe863505a6264c0db810102da024404283bb076a0ee45b8837b1dbe1a4408c4635836e024435142d3810a1ccc080816d003e18d401881b70d1e13f408789b90a5e274c15882d28d1f154c080816d0c6a007c018810707fa0ed4454895901e60d146b9837b06b634cc1694635836e04040b68085088a0eec1dc80310d263b7c0b48493096d18c629789d2896f1ccc4094493836e04040b6801f0062140c27b810905a50f5e0b884c683f307e4773436f8a6621aa0dbc085039206da158c445006205a4158816483930dbc0e4809107fa021437d8371064e1c8c48a4327853a1a643bc8371124d0726193810102da007c018810f0d2e0ff404880850dea05c436681f90392260a193c10107fa02441da83b9064e251c17b86810df60cdc37e883311fa45b439a897a864f02143918101076a0abc04886fb020205b4222803102d20c9c1af8d3320a2249a1aec6990da60d7437b436f810a04041fe898f06de05b404883b507721bec1eb8697098e12dc0b843d781221bec08084930da60f5c25bc37112410f5e0b6801f0062043c1eb449381221bec080816d003e00c437a8699021e0f5c1af892087af0ed40b68445006205a4157436f8e7a273a18bc73d0e4e275a156c73d062d07e60fc89d70e46273a0fcc73b0e5227ca0e4c721132d0406249810107fa07244c980910df60dd448a41c9876a021404884b707ae0ab45b883fd03921a3c4c3863111f207e41b746318bb2178c4c589770e6218c21b7c91506de251a25bc0850dbe0ff41c0808501220ab41da8b710dbe0ff4398898309d625fc25b836f122912de1fe80850066007c31a84b712ee178c10d46358066007c31a83d9043617644c54101810a1ccc08043d78dce379a156c3b5076e1b9c71841c9810a1b7c0dbc3fd070104062498101036e024437d837506e60cdc042892112221cec391891b124e39fc76b88d90d2e245c17e81c9111106de0808493010a0ab434f41018926203c4088101036e0dbc75141b7820202141da801f00620edc4ac81b70bb2178c4f389a30e7a274c28184f709d622a48b189b9138a03dc1ec8d7e836f2564048868f13be1a2448381f907ae021422283b5087a140c4e984f30ad637940db855c87af0ed41dc88a90ee6139434884c7138a03b408d84fb07ae1ad23b9c8a9076a007c01889b922c61dca347c3bb076a1a3a080c1010937177c1478906820307cc4ef810112b21a2417c89d309ee26e428188a914fe1e8c3f584eb2216271217cc73d01090406042836f0416429c080890701da041417c89b90d0e126c409c73d13a5126e45484ff09d60f5c24d89c49023203c491468f8d1e16ea407c0850e4e124c04886fb06ea) (ReplayFast.packedGroup 6 0x4d601383f122bd03ce01380f3084a183c33a808d076e313435686cd09f204d406881539fa22e32079c02701e6141408cc501012a02140e882ac81e7183c35686cd09f2007c018810d01e60d7430e808d17ae245c48880f7111103ce0798659010903ce07986ad0d9a13e41b28031003e043404a8445021e22c407c8bd7133e41e481a868d010a059415881bf0559043e04a8375039a072c18182f681e700c435686cd09f2007c08681350c1e02540689079010a19640818d6d096a05fc1d088c5039625ea068c08d181d009e142811d0d1a1aac079899f0da6009c087850300620edc17c80d1003e047427b81090aea0c9c04a81d7038211140b4912d088e10f408c854f0ba618f41db85df0ba613ac36184f7225a0b4c165817d0b56054c0b888ad121626f432480810f1d0b4e07c8153115a242c4e4899713d626f44ae82fb0925054e38187271ace23740a98960821f1114018811d0d1a1aac079899f0da60edc17c802701a205a48968095088e0ed400f843d07720c9c080831703a206fc18084e502121e9c16980f90ad625a408789d711ca174c3818153194a18f48ca42d3812a26a4169854511ad0ee604a8445087a158414cc1bf0201009e08e801f004e053c04d8447087a176431e868d0d5603cc4cf84350bbe092c0428f0b0c4a0a1e378826081e7047417c8095076e0f5c06880cb0f8e053c17182e1053a111c00f8027087a026c2ec863d050e46d444688b5125245e40798bd6850b047404c868d05f20254223843d076e1de417082e307ae0a1406582990bb22742068c11d01321a3417c8095003e009c1db81cb038a073404280d10bbe026c08083d70ef1034604a81cd0372072c04c8085023a1a3417c8445087a04043bc82e120a2157427280d0813305542228031012a072c0df816503ae074408e86ab05f20eec1da83b9004e10f41db80cd0132234c4e988eb071a18a414e86931dbe25bc0a9867d09ca24044e2855d0a860c9a33ec0cd1152234c00f8031021226e407a91be8c53274c469811d003e00c408387d30fb50346087873d01a10c9e19383f307f233b2193c3271c95046617c80d10e4e04622a7c8051179047608e8095010a110c0eb81c88a83235c46887231179143613a84cf808a400a0e4c68f039227ca180c30113ae18a44774301860223942a088e2860315142a389be823b0c0408e841687af3bac83e4301823a0dba0b8c17107ea0fcc67b417199de0fe472641318f5e17ba08ec1310d5a111c21a83b507721b3427c83d7023a1a5c57f86f902e2131a08ec085023a04c439c830087af04741ce82f7855a021208ec6ad0d9a13e409882f905ee04744a98947077e25341eb84cf01090f5e34b86ad0d9a13e41da83b9120a0f5a27cc3bb07721a7a267c737129d0bde0988095088e10d421e8301131e19d41c682d7099e021208ec6cd02620be408e867501a2021439b810f20ca0754286411d85ee1a0433482e105ae04c417c8095088e10d421e8085023a133e1d5836b03ae189424682138caa2d8a107c575055904c610781310e720212098c67d05f2083c109835d0d5a1b343428695128e1a0417b8085023b0b8436683b507720ab41968e7f0a9e14fc46e897f023a1ae44308831106e25ec763874b099e131c27c83f501da04c444a467d84260d7404a81d70cfa0212107c21306ba0254042820f131e075c33e420f8d2a0eec1da828f1206083c490467d8caa10d421e848d16c6187435244178d6a05521b7c67d0109084e109815486bb1a543bc42f986de25dc1ae82f913390dbe1ae899d012a10d4019801f004e10f4018836f082e0e34042848d0d6e0a7c16b8963075619640df81cb17122fdc46f8153117d105e4d3835d082e267235bc779010a1a3439b89a086bb0d741b7c0cd13450d7635b89a10ace0254281808509ee0d7436489a70e4e0dba364c08511321a3421a801f0ef20a741708fa51296414432c80f70b4e2f5a35bc095010a1ce41b746b583ae02521b7c1d712ed0c064db89a1077e277204ac085060202541b788630d6a1ce443d868d0ef20b8444b420f841e3a0a0b8c98102e11ad6042809510c61c9c441469f853a1a7634c86788d231aac8c943038d9a45d2180c30101090ab615689830e6e263a180c30110e10406080831713050c0604a873d10c506c600f8031118a04246af409583621a4418283ab06de1a4418285af110606c404a886b0602213422283b9087a0edc174838b2346214426f830310d91a461b7809510d61a5c1808690836306c41b74691876a007c1dc803112be131a347c7250e3e273a33ac6970ef10c9e1fa8cf486030dbc1b6816d012a21ac16980850e4a3e9c366888283931c7c39b89d6812b0dbc1dd8033003e0ee40138031010a025435686cd071a072440183270e6e19e4346887a83930dbc04a8e7f10a2419c436811d071a414429f86cd0d5a07241dd83b9064e19e4346830110f50c9e1b782d7075606c61b5885a812b024404281c9046e12b4223843d076e220c20b88710e3e21ec281809509fe13ac424832710ce21b404085d30c7a21dc0d88f20882f1c9404241c9895a0dbc42a81c9082e220c04280910e3e21ec2f185df064d072642a84ad06de111c21e86750c7a17642ea85db064e072233ac67506de111c013843d20a2024481f84ed0c8217542ed83268d0b))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12b422d88bb0ace380c0a78691049a349a1b7c3f30cae324c8268659087a1d0c3ae87c30eb21f2c3b08793011a02f464983f32142116c45d80450b22162c2c384ad0ace0fcc22d814f084a1a4428484c907be0f74005806900ce16f435387050bd2205c40d82370e9607ec16782a513f2032c6ae88cb095e15a468987fd1aae430c36283b9024101462218e8106e20dbc2218e8108860dc424c841d134a014482687590eca195c61988411ab1126689a84918cb2341a221c371088637a43268dea88870dc4328845b0cae37fc2218fc707ee35bc452856f1c050dc61b884910cfe1474240842512ea30cc24c8ec1031a00dc15780a50eb21e0432c8dc120ee0ed233fc67f226a1a1632c8ce88d03402c0d5467f88b633141fb867f0ade37aa33fc039115512461b884910cae18ce4d28f930c5319646ad449186e2195c33f8491226a41343af8eb10b43023420c85a10ade341422a85a90c5200641e745a1883219643198d048923023420c86810ade349c6fe8e01183a028477085a10922181486e84550a42007425f83b9076d1a0632c845b1c02333c7e383f7114a35c233fc657083215a428a867f226a41343ac875f186a3ac42f8865903da341233fc65908b638046678fc707ee06dc6b8424d81963fd412690168cfb3ecc00e83b88c631d647b3460b830240921b8c60b0c6221143ac904d06e118c632c89a50cae18c4700442d898210b233ac55d0a1e1af42c1433f80ca1d943e580b3067e40ba305c60b0cb218c466746338c0a11542d491b703da0f2c1e786df0a2612b400c80550a7a3b840be8cac83db11542d491b703da0f2a318cf7d209918a630284550b5246dc1e583cf0d2e00741dc83bb0f6918767d990dc8c17019422d83f70c1605b47ab8ffb0eb21d9414580b28c171214056845f81a6117a24ec28b0939117e01c83f708b645fc24485671f82117a2f0c569115517767d981208b3f1954667454f8cb236822a6c70d0c85151e3288d028a8b170c30585848a830a2c84c45399da6042a28ec6591a7d13e622386f889d33fd412684c4896f43c4799444788fa111a249c52105b5083e0bc820e891b19441b7444f84be3cc2223c5210c1a0b6a222c5d907fe1eba221cde9134a333209cc4d9027110f624280c11ab510d635386a907b9106e23e909f12a9105e00d9038877711f417b83b68773170c50c435786ae05921dbc47d213a3aac16d43b58cb236221b8c6591bd50dbe32c8e4886cb0f141e18687095e1eb21aec60508fa3f3481b86410e0e1c342e188690cf21af4098434588fa116c05388ab0eb2159c714433f831a09a4579401f803e2ae219dc01f1fe5047e00f811e8457007c1154127803e049a192c01f1d5d0c5e00f8d768603007c2a642fb803e2eaa17cc01f12710bde00f86ce858f007c16342db803e113a01ac01f00690b4e20d8fe88597097c86d42b1830221d2156cf130f2e24320afc2691225003e137831f0a3a06447ff87670f061e5c007815e853312d429b423390821f9482c400f801e095a118cf9f1ed508b628a85690a7108667ce8598841f17fc28d831f0f12167a0fcc6af1f4107261c69050836f15a445241b1a00a06aa0bfc23b2231055610c8ef1096e179a09ac1811e5104762d5914c8233060c89b4101832211ac0bb86ca81f344b42b5832681e71a6c4f840cda26e3dec2938a888133309c69f409587120b6c182830d217a3e3a048c01f045a08cc01a4085803e2ba43e7832c806708c45f84031817604a2013c75912b5007e048801f02aa03340198027003e00c44f784fb003e10d421e848d013100c635980310067009c27b84f5023900c600f836e804f007c06689b9012a105c0e5863111a5007e00f841f086a10f4765401f81e603e400f81010109007e00f81cb0129007e07c80f3004e0254042801f03a214140fc401f810a03e40798027088e1114019801f087a00c408c856102ca07740e485e30bae177427d84ef0c7a042418087a70436415c458836506d6357a08cc0850532025207cc0f9004e04641b884f50a02025400f8031026a1f140e68108826b021407c802709fe03cc18284428233009c079811909fe021449387231241046607c80310232009c280801f09ea04243d380f3132e22544bd84ff036e13a44bf811b0f4e263c04a88610a8e070446e4119839a025207cc095039a009c28080f30d6a05fc07c86d309ea231445b88bd110a1a2c08c844d11fa20cc27f88d10a82407a07cc02709ea03e40bf86d30d8a1ad4079809509fe02140d881350382083a09ac135131e251c4b088950cfe0cfc1929127089904d609a8821055a1c8c4ae82fd11590ab64ab896d0d16211c8938324841f23a446e872311dd05fe013801f006205fc280810709ea083c07c8285a2f22f5a107c031003e041c46288b7110a45e407b8bd682ff1ad4079817f0c6506c64de89b70e4625ea0bfc6ab0d1a267a09ac119116e0cec4a14119868a0ce445c410f8d1a1bd2079c027084a03cc06080d3012903ce0138095088e10d407985db012617842f18625026a05fc08c86ad010a1b3483c84f9021e06c416c830d041e41420d8c6ad055a090c018801f021a025422280d3050a1bfc0d842ad888e10f41278f190efd0a16222803103e6090c37f88cf1abe22bc44282f1116d05fe11b860f076e02346268a3b1719) (ReplayFast.packedGroup 6 0x1a415482d4893b120484e824c88bf40241f884b500a210f45db8bbb086a352c28a90850ad6354221ac3170aea066c21a40d18c1e347c0688c11049909b61f88a2f04960afc77890a7029e154212cc60500a22f6c5eb8d0b0142120422f8cab00c200e412c8d8108aa16a48db82f7014e1d743aa8c171ada36cc1f883cf0cfa0f2a12cc03900c201445ec8bd50c1e18b41fa8fd1014e28ec85086770ec21d643ae8241047612cc25787470f961d5473a85cf1b220f8c08d842b08c6132c3f887f310021d6c2ca826d0afe096222fc05117ae2f6c12643b7888e0eda22dc23f088703bc041443588fa10dc81988230aba44cc38384d10f5e21a42f485ef0b963f120ccc16b02d206540dc81990f5e405a1fbc197092e120463f85750d1641ec4119133099213441f185bd0d7d0fce01c810084630c7c0c8823085630ac408143b5a29a040a1c0c31f21ed0d160c6811886031c340d0c6cd0aaa155c0d083031f4e142a0d0c37503410216180808485673ba442942af8146038c01a4143985e190204cc0a3202a0b6a028c65700a20acc0a1405181320fdc22d8061028601442d882af1ece1d643ae87cb0eaa32446c842af80a2050c60b854e8133195c04c805102860abc1f88fe90a8e02640288143055e0fc47f485b1234e32bc7b38759224212b466e8cfd008205f402b83cf087210dc2198b95011a116c63f8fb30e0e1a2c64f80650d960cfc0c691a085a7051434342af81320abc16986570a8d0abe32b814300a246a4028809902860abc1c080411ece0d147898443182e33f21c0c1430132014460b8cae86cb097c7dc42af8cae0abc78987e10ebe3ac40a1809920b20b4c32885a11a050b4e0288c1702850abe32b82af01520d94028809902860abc0548f67234a060465342af811a050c04c805101520abc64f8b951ece32bc0bb8c951fb20b4c21b85a518510abe0a180510b6e115412f8f671852050c04c8651208232c20a1c143055e0e040b680ad0132121422f438187ee3d5c24e8ffa855f050c0288099192621d40c0817702fa334465b86851951050e15781430702026422d848507aa06046688a8d09e600e42f043818cae02341c083f708b63d5c78987e10912159c030875d0eaa254411b87590f9636442de906d09920abc82c856f1c8e014469f85ab03de179c35e8e43034611fc2ae85830abd0e0615785fa86cb060424742af8c52195c04c848507020abc0608c9e855f0fcc1d7845b15da1d643d88f130fc2460c29587a9008a1f2c21a875d0f8601440f980bd0c060d920a1c6570a3a18cc1da816d011a0264028845b02ee050c1fb80390d360abc2f08e3e8d370fdc028845b04be26bc3aa87e3091215bc3428dc08287014c64c8b85196e02840cb8fd901c619b421f8ddf026e050c349c22b03550ed60be83b48d0b051433646338a3a18a61f9845b214214bc45d451d8a3a014422d85fb07ee3d5c3ac8f130f961f84836848920b213242b3856f1c8e097c2d58d3f1c86412440c88e68bf70264342451d80a20fcc3d884ad20aa2bb478987e123060fcc04c90090ade32cc1c0c45b07e62bb43ac87cb086a3c4c3f0875d0f861d5461587b100c20e042fd444f8d7a17ba216c2bd0312425a0dbc24b029e06dc20b8dde8133195c04c42b3a352014204cc651089e026415980510c52147421691888c53113c04c82b302fa153a28ec1490d0d113e43a863301310b4e0c38f6916f50ace1698050846705ec43a41b78496013c212814f1b6e423403783a9056604b204cc051013206dc72282331a7621d40c0817d02ee123c6c286951b790abe0be81771b0a128c6de4233988202340a641b780a216ac04c824b011a06dc11983f1089e21d40c0817d055e3832227c051057e21d40c091b2855f113c6c34233813202340db8233055e21d4279c18102fa05dc3ab8ddd1ae50abe02885ab0496097c79182cb089e41241b98f4d055e21d20dbc051036e0fc4631851c857f092c7788c7f0b56409c027825f1e460b2c0458ba720920afc378809b0cf213cc27e84aa836f0144125845b0c5234f42628ff70d3606dc720462980a216ac1258f49029a147204ccc93090a026406086288133324c04c80511f4619646ae409980a2092c2d58f49011a1a7c0a6865907e6014422d8099117642843ac8567095a1f2c349469f87e64024028824b0b563d24028814d0cb2344a34dcd8717a205346844695828219b2349c42502de052402c8fd28c8f1c24323468f9492073455b411d975e0472345c5750e0e3eda343c4c1208d1a060c4810a8cff149c7ec43c1857a062484b810b005e12b41e0914c8653061419481668c9b1f1424cc01b216d124e304849283df181c0f740d981b2127a221c45b0ece1f343f08f8c887b065c83a43bb873236d200cc5a908aa10641e7801d0032437425f860507720eec8db441d883214421efc71f14c10f7609f812086e315a428a81ec86df35f4320417f919e0384039812880a30dc41b780510cb2333c613875d0eaa1d643e583f321421d0c343865702fe136a1b8c05108b60fcc0228c9306de196485088bb226a1944804852f0a5a341c32c8567209a1d843db91350cae02345cf8ca30f6a32cc24081a3028a128c09d8371007606240ee83a9074e1a021b8ccc112260c7c8ee436f80a219441b78657011a324c32c83f32142)) (q (ReplayFast.packedGroup 6 0x3f2475182dd05b204c426f809710d2143c29381c11ef502e601e825480cf3bc485390bc806b00d405f80d100ce3f1c028814501be02e40688067017e18b430780ed1f8e051408a80df80a204cc6f18d3701b60ac205fc0d100ce3f1c02886050c1e12040a280df19c223840998de30072036c63f81030302029c3af8eb1017e09a413e89131b76065c0c18f5b131a44da05fc481213a190c05f8e37204a38f206fc0ed00a2183c31680df022a2e3206fc045028a0144302811b199216ac06d812f04d209f406f412f820631fc240909d0c8602fc67a8be319f5046e076860f0c5a045205fc145017e43b208ac3f500c2011405390a1147619dc3ac875d095e12cc11d82411cea1f2c3aa83e107c6173c231811b235a04ba06fccc90b56029c3ac80db020606042df8cbb0cfe0cbc03440db84be10b4017821c80cf019c06d40dd829619e206dd04d0eb21d947e3805101b6210469b40db80a23f4405cc7e71935019e0288fc7209a1d743aa87590ec21d1c3c9804301da183c1d7806719c2018411f820303ce07fc39f81fb0d12045417a812f0eea1dec3bb880111fa164c898865d0afa43ec06f406781b601640288fd1171e02f40a28605090242747e380dd209a1d643e580ed03ce02e432090370b7a170c05f8cf508c630d403383e107ca1804301825319f60d6c5f1813b00d232ea09dd04d0eb21e040bb851b1ed6150c84183bf040102fe03a8017004612047e6870d0e0e06c433c84c30576043205cc073002e008c24080a104fa02e405f822b070e06240c1810302b632ea06dcfd10c0a120484e80511f8e037482687590f0204ec67a8c3500ce09a412980c91fc206347b68cba80cf41343ac8c350c06180428a846303ce01447e8875f1d621f643b08747008603b41d78257063201a465d817700ce1cfc0ab8cfb0ad6265438c854a80d3065c08c406780d241343b0874703ce095c0288fd1171e02f43ce875d0eb205dc18f82010b2233ec06d806707460a4209dc1450946068c2ba813b21da32ec134900b02ee096c18f9045020503760a98c3c806b00d406e80d103e200944d28051048a3df461380a90266378c0c083b4848b10940a489a500a234dc68f8c270b56092c8a685510ec2354408182a50f6e0e84374823d83020d420f8c0d1006a03744d2805102de347c3f38de2806b034406e803480db060487b4035a09a1d7c75887590eca01340288841176e2eec0a4806d1a96145401a80231aa215ac305810303121fb40848f2f095a377c8b49082806b41343ac8765108201444d28d370ec21e4c3af8eb100da352c02181f30c0a207c62a8237048a07fc2c38591047a00d4219843f10321884130835f1aa21b7c2b58ba12332345a01ac043209a1d843c981e703f61d6461a8765108201440a4879d03e601343028143206e16f40f882af1a2e05dc15284630f961e04026807f00a209b41298fb11ed603540048035020e0f943d281cd0a86259a136c0ed052216fc1798103108e06243d18ea514f108f6826875f1d621d843ce826906fe09fc1c782910232345c6a881770e662652036c42517762edc30284a30aea345c0bb823d18aa01bc036835d04d20dfc13f83890b7e42b477c423d9f9a15d423e8425029209140a185c30bb2144428784c309b219e43d785210473069441140dd81a20134050806b05f21814240909d09d1036e0f38043075e08e411e80670e7e037406d829680cf1f0c0048067052e12bc24f83db21bd0806826875f1d621d843c9804310fa1e4410084b3095e08f432f910484ab08fc41d832308861da207cc06b0496013c24b8c0c81a3034407c825504b305f443a425580a236044d28cab1efa256a07cc7e701a309647b3875f1d6205f4302805101a203e413682551a6e345c8db851b05ab1b7c16a42559ece1d7c7588759008205f430280510142120412a83d702fa0ebc6708dbb00c2467212ac481014218141eb81330c0a120484e8781075e338461e8de31b76018463f80d713b241dc39f8663031a095412f82cb0de61bc461a90490cf238dc2688f7884db03e406882591ece1d7c758817d0c0a01441368d3708aa46dc18b86df1a96145416a426d81463d9c3af8eb102fa1814240826d07ae3d9c3ae8755008201441d78ce100c2116a136c0a31ece1d643e5826d09023d9c3af8eb102fa18141eb80511ece1d7c758817d1c6e378c1fb89951c790fde36f82cb02061ba471e426d80a204cc0cb860509024274149831708aa33846f1849707ee0fc413643f780c2148c14983f687af46dc7ae86df0a260b568d7853a826716ac2d48de281f3034412c8f670ebe3ac43ae87710eb21e04020817d00a2402425a83f5193603e465d851b01ae05cc4ec907701fa03ec1c182f5220604cc3ba878b19f615ac0c940f98dde161c1ea900917160f5c1fa83f1096a3d9c3b087b702fa014416a8cf50a2a03e484242d5832e120429185751f6e33ec89982a90192102c01183191a6643dc08142a98c72402c36185e484db148c2ba88232266087c17786c31de1034612c8f670eb21e0402889a501a234dc240843d1b7641dc0c6897481a301fc12c8f670eba1dc43ac860500a202f480486ef0b0e09b4068845f055212047fb849d12ea0a6c8798bf6855312d43c0804102fa0ebc5dc8d170a36035c41589d903ee03f407d81170706) (ReplayFast.packedGroup 6 0x1064076415d82fa05dc6c58dc31fb201a421b8bfc80bb00d4675823f1186312c627833700ba0efc4ad81e70ec21d1c7288063085e146c28a825d1b86392c18c906280c7256c3af8eb100c5017611f88c30b1600f44ad87610f26079c0fd86890eba1f0c3aa87471b66022486f805d089a0bd4257879f11fa209413586031f2d051e09e800b006a040c0c0804b19d6256c3af8eb10ec21e4c11f803d04c2079c461904103f6161c71682ab0c46362c36f8147077e14ec315851b1c96128c6e14147807a256c3b08793047e079c0fd82ab1b160a943ae87c30eaa1d643c08db30112437c004812b095a057408581831b8504f68aa876e8247287c5108339144503b622a862112fa0f2a00cc95b1fca1d641458a4c8017012c01a800b0032331c076804b0016006401a8cc708f2456c665845d0ad214540918c97177a0fc47f785c9203a3e54134859900b21324380876d215103b663e8cc4817b118402fc03907f2178200cc019001600d40b940198016017c8aa80bd0a2a15a422e84791fde31f42e482691a3a166400c888a817b31f48ad8de480bf00e400583f900be11742f0405fa2aa456c1fc9009017a30548648d208017017c076800b009604f42308fef04d241343ac8765026202ca09ec4790b9241342cc87590e021f64206915b1f2a3274264845d2095017e0058479027a15a428a8fef0b9209a42cc870100bd03f622e8043209a1d6407e88aa80bf117402f895b0eb203f61f887d901fa3e5209ec0ed00163fbc63e8269027a051c55a888a827b0fe45ef813c828f456c69c413d9b6604c602c901c825f402486441238a2a15a422e807708f21724877859907de0fc438084c90d76122202fc04303ce256c455805f0ec1026622a80990a4e3dc207ec4c90a9103b68aa800a80bf10ac09140198e021dac3b287ff0fbe152482c84c907e23e52005c043009600d40978019017a0fe480480ed0ade08fc826874301123f943b090a10b22162c005805d0f261edc257852f0a5a07ec17a82cf0eea1ddc47e884718ba017c412839f063a0d32076c04b01da04bc00c83f9027a010c11f904d1fca1d84455800b00b21d1c215865901fa261487640fd806a395a00cc0ed09020284307808d006a18140a381310ade41343af8eb11c6a3d74289801901fa3f1c0be8d8c8263012c0978481014200d4302904d0ebe3ac409883f102fe3d7428981ec826341343af8eb1047e010c24080a10c0a22ac7f286590852002c3c885871c6a11548db81310dbe05f40c081770a6a12b41e98f65003636346ba8d331ac5051e01a8605027a0fc4826875f1d620dc40bf413d8ad2117488641399d1603dc0fe412f806a04ba098cf5d236e144c87140eda09a1d743aa804b006a04bc07683f91af205e2076c035009604bc307808d0c0a04c40768d350032350a076d04d0ebe3ac43ae87550eb21d94307808d08c219646bc8f4b1e820fc40c6826903f238d43028e9b236e006486e8d8d0dbe03b46e284ad02fa4612098d04d1e261f843af8eb120b20fc409883711a6904c6826845d238104be32c8cf281fb38bc16a91b6813b15d41ee404ba026027401a8ded0096010c6288c4d00d61204065843d1fee25d47fa8eb71b860a6c0c6826902ee20ac48980ab1b16040c3ac81890f021d240a3409da02600d4025809d0c1e0234605824c813b404c07e804b006a04c48268f130fc212044ba80cb018a387c7fb860f011a1814097909d027a25c404e83f1201241646c64131890225d40c68ff70c0a26940978db91c5e3d3c6bf40fd887a012a04bc0090d9501b669a8e051b72003c717404ba026012a026c5150ad63002025c035134a01fc302815f1bda313c6a08c4d18a238b461387590eba1d7c3c087711d62053c0368e51012e392c23e81310aea370c28d81770096362c0c48139009a12b4031c53b0e6214da026c04d084a14440848445082d012e0bb83ad0086402425a907701ae276407d83fb031e012c07e82f50faa018c8704097806a314462685150ad630046c5809722ee370a036c035184e1d843db8c51189a040c7288be300da392c098838482bf00d40af81738cb237c20afc035134a05fc0af817908c21094307808d184e1d643b2865918be061c6e581771376395c2ba81731b26062409c835d04d2428c059818d00b23be470a8e0682e7309c3af8eb12012121c0b9418798be183c04680970262364c8008e5682bf05fc0af81798cb235220afcc270eba1dc421280450c1e023432c8c5f007606040c38e570262372c0bc813902be0d720bccd9302f212d488d418798be1d7c75887590c1e02342b48515137614dc6e584b5012e364a0bfc6591c6905e67508d9282b7062c6af884a82af11742308d42826f014c15e8189026e425204ac09503c1054e02289128273067c09c414b82f2223a0a4c25f1ec104ee759822c8267187c17b8ed2825f0134050848100d625d484e82f912e21312025c4b500961bbc0558759025e1d72098c425086904be3b881f68237109415f41159b6e315418440ed8b52115486e8419079e006c00e83b90d2e3ecc3698be081bf3f5c4dd800303d503460a280da817f1204320827b02fe402a04bc149084a038c02684351ec6060c26184bb012e061c0a38ddf0cf20cb484685c30f5e166421f90f0812f038c0a4804d0306041c7b184bb084a))) (q (q (ReplayFast.packedGroup 6 0x181484e870d043e090c0a185db0462187c01684d9010a141a118ca230e7228a2116c5990bb20802097ce511a9238d46798c5d18b244b40974211803e11f4075800b01a600d41d185ab0c0a08b4386870704fe17bc1f88231070e00b437c8b7f0c3e0214108427f8e0e181423e909d001631fc3078035074610f4181839303621af489741b1a14e06c40818e0519a60fe41fb422d8016034c01a83a30b5608b42f7820107e208c67288d491c6a33cc62e8c59025d08b600f847d206e18142e080eb0016034c2d581ed06fe0874310868d056613e210ec47d086e40cc275838884230d741cc41f185d609fc0fc401f83e200d41d1800b01d60bcc00f80d303e6127c100835b0d9a05747d38ed306ba0e640f18a370a020e8417a420997c6392a0f8c0350746007c0698387093d007e00585ab0c0a00d41d180d301d60a3c00f82430bb2050c21986210416178c18182f30c7e191451b81e385e6127c08f80918cb238b200fc00b006a0e8c06980eb051e31fc2d5860f087a181435e86c30122187c00f41bb851628c200fc3030df2127c36886d3005a0b6c22c82f3093e1aac06981bb00a6051410881f105e6127c069801f09fe06d4244811f046106d610e8a4e823f2f8c193401f8412078c0f080ff023e06d400f82e700f9084685c84f7042106ee8538499022605a40b581bb0423292c39e872514b1044e6af818b2315024600580350746034c075828f0c1e10f424f82f30c0a1b0c2d5862108660aec0d890a708761af43558c7f0c1e0514089809103e3060c11641138c0a188421982e905ce05fc03e81d901fe07c2048c6c3057606c48538145041208440f981ed065a19c41da81b503c2076427b84ff02da03fc2f482bf003e024403e81130dd229c45338e7914c906d608f81b485e7040c1dc8d2885770c7415582e905e50a3e00585ab21b6206418185990bb2288c1478a1481d7002c12f8c7f0b56183c01a83a3087a20641c78605213a412406980eb09a20e2415d84a90486087c2ba813f033e0782254c6050b56097c40c904909a20e242f385cb04fe471a15dc605001616ac12f881905760b3e12185d902850aee302800b0b56097c40c904918fe183c01a83a3087a0e3c07584d10712034c5d38db109f607b42f48639238d03ae005825f18fe16ac3078035074610f440c838f0596034c167849f04020d6c82881f3231a0aec0758dde8577034c15d89fd065705dc0be8d6285771b7c19b80d302da0dcc19585670cb238b414d82ba893f39446a48e3519e602f472b42cf80160b2c2d5825f103208642ec82ce8433181410c42cf801616ac12f88190c0a0b2c10b8373093a0574167449d83b2140c0ef4489830210d2243c327225a0fe45f18cd2846334d46dc8e0519be38bc02d823088bf1d9485485bf1a2903fe24c80ff214d116e0c08be4889b199433786f8888b43b431c83fa888738d48048d92887b0234626443582ee36ba217c1a31ef1103e027808b1d99102e0748128867b062c1fb8d5f156e2b1419e8aba87f715d47db43f79c0a40246ba408f9abe023a1f4c4d502510f6e1f0849907b50f8624c909687bb12a41da43db82c6357a1ebc7b519d50f4e157829687731d5c70280bd19a50ed609384de8747181400585ab08f217248aa814304863a421cfc65303d90e66529873914d50e56038840f1d990e3e302909d0c461bcc888438982fe1c342b24387870e1ccc39c8a72870f29543958a56870b147c8e64371861a0522195c32b06bb1cf439b8a54855f1cc4157434d95ca1c6c3968aea868f05142164343832e05921a0ca530e4e29ba19cc7370e4a29d2197cddb205a0bba195ca6b1dba290a191ca2b143e0d0451042bf857e1a3a18ec39303d90c26547828f1535080610087390e4e29d217aca51142227dc1788a3e82b7028c0ad42f3827a1b6419582d58b823bea167c5c106fe190a15fca5f067a293a15dc04517c90ac65828aa68547065c4ed81630a4a1b44151869d0931097612e8b33163e0d0c59542af8e6e1cf45ad428d855e0a341458a92855f2a441478aa885570e4c58c8ec2852f0a5c5b4873916a10a5e39987310e562d3a136c73d0e4a2d7a135c7190e622d4a130c26104d60d1c1478ae084d72a1456d82f1166d09865958b290a5a2c9a12ecac5156e0d04557408f811e2aac559833d1559078e0ed8eb503c5096e58a8b130e5e2c0a12acae515962b8a129cacf207a2b5c569424d80a6086c017867a848b148474b42418986042a11dc6b1097908b60718b9702d108ae1158b2d166908ae115834706822cba115cb21067a2c9210ec72714c1080652a871f14b107ee0bf909d17c20cac09e41f18c42188c21d801e83db170413f86428363291c522833d068e28f20c3c181020505fe1cc83950c8505e627084f507d105ce55d87391585057e566871f15a1051e5e98bff0aa61cac5ae413d87262c64197405d834a1c342af404b80f6050a005c00b006a01746f68147001601740258cc9007200d46f6813d1a3e016c7f7826902be05f40bb8d6d1b4e128c6f980a708d644020afcaed0eb21d948ad8c6082bb0e64828414798fa378a09ec00b00ba00d4404405d8016012c01a813d19d6256c02e8d4101db079c1378e8880bb002c025813d028e1204050803519d6256c3af8eb1047e1814461858702ba01747168f5d0a26) (ReplayFast.packedGroup 6 0x31fc2d5903704022bbc13e80bb039a201c047861f064a0bdc29482a302c6039c10f408f8016007c0188481206e09f44038201074600d457781cd017616ac82482b102ce1222045c031003e120410c800b074600d460b85ab04be1bc404786df20a20d6c1dd918d0046022c82e8ddf0bb643f4048832b1539024619580cd01fe02446bf8e2d1c5e01048494091864e011489f408f801616ac63f83a30c1e00d421e825f003e12041c780310432181484e8497206e09f42d5813f011e092410f88cf00e61354205408f827e097c0a48ba70116196c46783e880d700c400f84810432002c1d180350142305c34685d700d60c0c37c802d05ee02fc30f8b0b0e4e2c02035c031003e120410c85d90746183c01a843d0c0a4274005849718fe16ac116825f071e052421b8ba7011601ac177817f1b6901ae26a84ab09fa067409440318016007c01884810c0a0e8c3078035087a4274047806b077603e2047c00b003e0b2c01883930c0a16ac310843721b60e8c3078035087a305c01680bf01220e1c07580ff052e07040e684f50a02059c064820b0216023c1fb40c9890242ac0648023002e04246af828c81ff15bc2b58e4a81d7181400585ab0c4210dc16590db074600d477883d3041607040e6817302ce097421a4091805a02fc240909d0d86024413f40bf9ca238d45de8e5681231b0c01683930902427424b80a10122081410685e30bb219041ff82a9027e065409380bf06790246240909d092e1b0c46786bd072631fc04884ff0bae13bc28281dd017e03fc5f0818a8123120484e8497119e31fc2f48639019206ac0118017217a1c240fd82a5059219e40a284bb021207343be856d07ae15bc01c8dc30e624452016c0cd005a047c24381028063002c00f84810c0a0e8c3078035087a427460b903704fa00c40a38e511c6a395c22e8569117603e48964031803e12042cc85d70bb240dc13e8605001616ac310843721b60b2c1d1860f006a10f484e8c1701f209f4240909d092e31fc36186bd05de01cc048867101d2135409e84ab097613f401881b08123120484e82ef00e602840f986790dba0b1c1478499034e030c0b28183039a0714263809104c20fda048c091019b44b471a4091968200b424384b51b1500b670286e90059007e075801e810b0ce4537871f14d5007e302808508fa427400f8653001600d41d1860f087a31fc2d5839f0e0e033444f83ab061a0c141878ef1042e42f40488fa70c3e42e46db847d01a6056c2ba830105b5024624c90bd1b6e0fc40978091214212b43509180819b181423e909d0ca631fc2d5822d04be0b2c1c784370412085c82e821f09ba03a40cf855d03aa04a2042c00b010a092c0a9809f884a3bc2042c01f0236072436f803500160e8c2d58143005a034c179849f023e0214276863f0bb2176c1ef8a5c810b0e8c00581530b56179c01a801f0236050c36f802d05e6127c08f80d301e2045404d860f087a18141cf843f103218ec04f82d9071604ec04280cd0c9a05aa09dc5670ade266451c409f924a1e8407886db027e0eac24c82dd013e137c28584ad0d2e04ec79984c6851f0ccc155427f8902384a136c43f182503360c180cc84d711fc217424580360f7211ec73104d908c6399826a845b16ac1b2421d8a421a2a079c6b101e5053617d814c842318341224209860a16ba0f7c5a303dd0486348812081df1aa43f74047808e03ba0f8c40d07f907b60eb8a6c8333159c56441578d6640a20a9c01f001616ac08d8143006a0e8c36f802d073a0c4444f8ff90c7e175c0a9814f0aa20a9466b8c270ec21edc11e415381a60bcc097811f14360a2c51941438c0a097c37888191cf60e7a08dc01f001616ac3078035074610f430282cb21b618842198437073e194c84e811a82774284036411b8726227c36d83ab13121e8473d90bd09320b7418785ef0ce20fc426f809f0236013c606411b87e204bc048915f0a15027e2b381cf02d2027a08ac2ed03e1007e00f80eb982e002a04fc09b010a01b204dc1571c9611ac6a04085984e22ec3ac8e4b1a82370c0c389ba805b38b47028e2f030204ec054401f801616ac00f824b0e8a002c2d586050c1e00d41d1843d003e046c01683030c4210dc1258f49009e1094361814f010a1c3484640858d861af421283930496013c63f814f0aa2105c6db908d054a429c0cc80590e1201b433c84bb021205b40428c270ec21d643db809b1a9203ac72b409b8dd22f8c1a7831f1b89021669487571b5e0114080402d8016183c01a83a3087a007c08d824b0b5600b43468425081e021404d861f09f1026e016800b0c1e00d41d1843d003e046c34686f90da61b442d5824b1e92013c212840f0d8617a430f808505ee116431d8425029e026c20b908d00b206641cd806d031a335c613809f0eb2352472b818101d726ec6e5409f984e1d643b280b117c6350a042c24b009e00840158115043500b600585ab0c0a188421984370b8240dc2cc81ed04d20dfc89285d7043a1b7400585ab0c0a1884219801f006a0e8c005860f087a046c2d5824b1e92013c63f86050d7a053c33c809b0aa2105c02c90a703f612ec084816d005a01b404281531b9502160168c270eb2117c104402d9a521d5c04f8dae803f03ac00f80350746002c069847d042204bc116870704fe0e1c7d3860f087a)) (q (ReplayFast.packedGroup 6 0x11a47df40c3805e091205ac0b51cd902fe2e4840d222e0c6a05ac6571cc5027e27285e4809f013c1258394813b15ac32780950dbe00ac32c85150b52002c8d38bfb1b31025601591b70cb2193c0058c6f18e6024e30386090c39021e11886c116a101a60be886480c71964031402b8056196400580638c9e3982015c64f005500ce1a58102805719640158103001603aa015c6590016027432c800b0056024c6fb8e3b0a2a00cc67c8c011d5a3662019c00b008a08fc4ad8c010ec21d746cc87930eaa06240a28033095a0c840858087054a42c2019c00b1fa2393c48c847b00ee30046cc806302ee374403480331fc1024e32c800b013a1964005802b1c76145412f800b0b560b2c82486df008a30045f28d9902ee3f646e8408ba32e236a015c6590056002c7308d4b17da38da015c64f0cb2002c6378d4f005637dc0058e3b209a1d643b287610e8e027428a8c011b3211ac0f3826f04ae3ffc05a8319068a3742042ce8712b501be374845a80d72fcc759860a805701ac015804f0016092c4d2808b00a20e54074402b80d6209c03580950056075c0e581d1010a01bc049824b001623dc0378f0300de013c0059165090602fc1f0813301e1024e0e881cb03ae1bcc37882bd01b60854216810b0b6e168c04980e501e62752037c11d00dd021601581d1012a01ac3d385ab049610942a8402b80d6013c04a802b0282027c0378084817f186c17b8ef680df1a3437c866f009e002c2d5824b02de109489c806f123d027e0c4825f0de203e406d402b80d60214035804f012a002c34685ab0496027c12f86190c3e429c37c821b0da200ac16d83950905027e1258425081d0216125809e80d70254035825f017e305c00580c301a6002c47b808500161b7c34686f90da61b448b98659023502fe04a806b04be187c2d5800b182e030c06988f7017e02160428201039e042432c8186817f034c0ad8925050623dc0f9868d214e1be426386d30da20bdc24180bf062210341d5838b0192059c0e781c7019a15bc327809c819b284c4fd8a6305e2290a064c2830316357c4ff8a09140a049c50140bf8d56044c0ca8feb043e02fa035c00b012a305c03580c3001616ac47b80cd0192034432c80fe81e316ac0aa40c98b56412406680f122e6002c60b88190dbe034409185e30bb2046c14180d300a203241f384e509d615bc52d8a69146a298c093c3bf0e15048e14180d3238d0336069800b0506305c2d58819209223dc36f82010d1a034437c86d322e6471c2f185d90236034c100805101920f9c275856f068101ae00580c30b56206482480d30016025447b806b040202143d380f1039e070c10b905d02ce092412180cd01220e9c6af81088123103411d832e80d716ac40c809500d61e9c10b905d0bc617641f580908193034c0f18a248123002c066406b812a1a342d5881901a6024485386f9042e417436985e30bb20fac091806b05e502462d580950d861a3435588192092002c14180d311ee1b7c37891c70486178c2ec81b503de19e4093812d025e024402880c8825f0614117412d89a60f9a093c6ab06c212741c88bc305dd047e0c281668237040c0c08115014a1d643b2829b17ca15ac04e8cf51e86352a08ac039008a338207fc0ff039e075c0c3810994161c7c50740ff810a072c0c3815f0e6e1c9456a40f9857a463484b810b22d60cd425282eb21d102762b58e60812b305c0058095001616ac01a82cb013a030c32c864f020603ae71d8be31cc10256066809501d3352472e8bed1c69033632c80c98c9e023e727808f1c75030e04586511cde357472480bd1a0d02fe3cd87e903750276208804f04963c24778409580a235443f38e3c811f1f9c6a7408b9cd235445f68e3c80d7014408140358866110200fc1c5039a142a005c0bf0c0a0e8c3078035087a00b400f80a1001631fc047861f076e1a34240909d00d60cec7d38317064a04cc04588070346305c24b85ab03e615d409f809d0342142c1f88599206e13642ed826905de42e409680950396357c1fb80c3088602a43ac856f0b7e370a061ca7b158e2a2c1788ab0817f007c01686050116002c24083a30c1e00d421e909d0b56188421b81a3092e120463f8575043a00c489986790d7e0bbc10f82b9217a1112047c01f005a002c1d1860f006a10f403586050116120484e85ab21b641240d184810aea08748998ed3043e085a045c48104fa1532035c00b045a10dc2d58c7f0746183c01a843d04be007c240838f005a00c6268826a805b181400f8481005a194c0058c7f0746028484e85ab00620eac16e830d060a0c3c18890bd042e20e4855806b01e2249430f84df064a0bdc2948fa70546073c285406b8062181400f8481005a194c00583a3006a0eac18285ab061a42f424c8621086e01ac76183111de20fc41878c17217a02fc04580c303860212045c1cb03ae06fc1ed825280d7065c1a181cb018500c61d1860f006a10f400585ab005a007c30284810ca631fc84e849704be0b2c1b8838f06ce0bbc467905d01d204fc1f4402d803e1814240909d00160534018801f0902086400583a3006a305c2d5806b0116249401680bf01fe023c3669051072605747698e1f077642f4011905d0bb6187c192852902c6073459c873916c1023e1d18035003e183c21e860509024274018800b0142) (ReplayFast.packedGroup 6 0x3eba023c093090a017c06980b504c621640978d2312b608fc46187610eba161c3a38755234e34046878d590f7201640234093816a0234034d14b097e16a4144801d1c32100400b80bd097219e47f4845502320a1c7ea405f80be04cc079405f826602d422a8485001611ec5bb80a1011a100c82f914b148212b42e2809305b6144c04c865100be01a48414133a2ae02d600c80b5026634ec097c26f025d04ce00c80b5090a002c328870b1a7a04be02d8fcb215102d600c812f0ca202d2097c4850016006424640d181da413205ad1551c89017e2b489368033195c02f80f30032017c0288cef0ca2456c6814019816a016c1fc8018816b195c02f865101e6121406080511e0e02d202fc485001619442488051090a002c02f86510113196472e405f80be194409983f920121214005803f12b61d643b2875d0eaa04bc6888f130fc2416433b8587011203446924133890a002c1fc895b1e261f8401f87590eca1d743aa812f0ebe3ac433b8d31030242cc6ae412f8a82222a044c95b0eba1d541fc90a1095a02246bc812b22e2355202fc6512036017c1fc9009007e1214005867712b642842c387611e2612b43c987e120b236740c481451e76042c6fd82a5047e42c47f3405f825e0fe4328813308ba017a099c48500161d5c8848f7703021d7c7898eb10fc242cc737412f80ee11ec242800b0792068c26b85750abe0fbc6448944825b19d42af40b388ee02cc41641278d861072091c4790f72100c79290190b9216c463f8fdb00f2138427284e71f6617ac10f8bdd0c8d02f635880bc823316a420091b7006a461c04940ef9a6603ba08ac05715ee16e427183ce821310642d683ca81f3060c0a28f7b0232076c0ec843f037a45ac085801702f103ce2428659009d0136375804c8043100c23b90d309ae15d48c3807b0042069486b832e81df148c2da839307f5008623b857521a6135c79a801700421c4c70440e582a2441a05acd4700163512059c40d230d023e8ad8e3080e315d479a404d8dc6224c1d983b10f65010e7aa81ea805b00b44d28042805b0134021802d204200aa033c0ef07c9013602189a5005a19640218071005a00ac7fb800b009a2edc69b8bbb1a9e02cc0478d170946342c80486ef07e2161c0a78db7049606dc033408f9fee010c0058d2b1a9d01c6021802d00563fdc005804d1a3e3a046a7404d808600b401580011fee023a021c04300e204540164043805a19640848e4d021201340798109009a37d40218f9301f1013602686590059013602681090c6a3532026c02d01ca40840848e39016a013208ad01d1e1502d602290211cbe081c05a40e581ca042632a802c81cb38e43f38e4c809b38e472f804d1b2d00ee28a8f3c805b00ec01681090016014481080e482270ea41d382ee812f05dc7888003012d042601d8051005a45ec01d802d00a23fdc8108d4908c2001201dc03b001600b47fb8d51000239a2059c46d08ca3502047c00b011d00ee01690211fee00ea045c467067d00ee7338e51048e3542019c2c10481000613a846d0bfe0ab44278767000100b602789a50066013c038814f1b6e00b4307803b011a02cc5bb808a816702cc08486511c9104263288e6f2002368a059c2070ca235747378e031bb23584826403b805a39a47318c7b18ee00ec6a8808b8196022a01dc51508d238f402283ad00e2053c6db8df904ea41343ac875d0eca45dc3b880b31ba6002410381091b3600ec16884b50ec503f60c082788067013c019802d00a203963288e5c8067013c01687bd1ca2109471e83af1cc6013c0168e690a2a00cc0728d9b0212374c5d98d5118c603f2084c42518ee31ec0db80fd9f0237e2072c02d1cd23ab42868d50806701141d78032817b1abc1f640b59af6373a03ec2e505c601f417c404f81ca013c05a8e468003000475340b581fa013c08480c1016a356c05e8d048213013c07e8113024503f60278e6681e328ec14584ce8193144428784a10769013e32b80f1184e25e43ac80c1075a013c06480b481e303f402780e5016a38b423180f1000a34da078c4630a2a04240788de282130ebc61f814d1c7617cc70887ab0eb21d1c48640c98bf2145461a809b0fb9013e32b810901ca02d402781272026030461387590eba1d7c3e18eb1075a1454064846b1ebe45dc8038df71ba2045481889cd1b31049e809864b1c75013e0278108822b05f437784b51f31042607280b51c7a030471e8115014e1d6467d85150c961d941d68d5108d63d0480382690be23d4c73440fd81ca02d407e8109022a029c3ac8515075a45046a84109819a34da07ec0e5018238f2072c0fd02120394091c0511cb5046e1b681628227404c7d640fd822603940848b63016a1454328811b191e39c470084790b9240648a980fc8237100c02b85b107a212b466e91a71b41044e07285690169042632b80e48207336425b40ff831224fa072c0e51ccd03e666a8d4c81e73e4c6a68875030205f40bb848f1b2e1a546e7400d8a2a17e479b800d200d03ae0c090eb0269039607580e5016a33ec4ad87610eb21d1c3b280f31cd217cc541913a81e731ec63b915508f2172480c86371aa103ae07280b519f63944075895a81e34134075cbc90eb1011e023820281d319040bf8ef48193347c6a780c9209903967c980b51aa2033623580048193)))) (q (q (q (ReplayFast.packedGroup 6 0x3b242d3817f0872106c63f841f1f9a11cc0a28189006604dc82a8679043e1c1c2ad839f1c4e18f432184e51e8e3aa215cc18321e10aa620f904305de1b0c2fe89ec83ab3f340058145031200cc15e867908ae264422341a99e6e04f200ac015004f002c2bc8026811f12d4804808f2109052667689bb1971023e2b383f10545009e20f82a2802b052400a80271b0a06a404781a903f60bdc31841a99c7e036623580b7a3823d9a013c14901b200540ea80b722b6107c6bf82e5004d036605b801501b2456c7b3875905ee03d632a8e3481b3456c05cc24703dd02de00a80b7057e360a05bc149002a02dc0568f1705d605f415c40b79e2e079a00ac0d9017211cc00a814901ea15cc8ad85a71b1e0fd405b40f58172036400a81490aee11cc20f8ec90b4e10dc0bf81a907ea0bcc17f823101ea0aa20d4d15b075a016c25a8f670dde1d643ae875f0ee23ac415d81a91b8d0aee3c0858702fa456c629841b01ae146c44089d903ee14ec0c683191bde1b7c899855d0422134415d41a99ece1bbc2c3915b18a6106c0cd81a920f615842688707057603b46f742bb98fe087c227867881b302e400a8149007e02b406c82eb19aa363a06cc149002a02e4056841f0af23f0c21c900907ea03641758e5281b33d9c3ac876520120fd428a88d5180209a42b58f531cb502e600a81490172081c8ad8f1f08ce01fc0b883048173052400a8207041a11ac11d827504120aec78f840d1f2a132428a856b096a0eb402d883d01721d9c3b487f70f8210c429a8e8d01b2184a15dc0150292081c106846b061d08c623e83f505750056118801505ea05248ad82fb060219546c943018b4e15dc23e80b7816e256a17dc3f51686364a118c2f522b60054123814c802b08c40a482f50a7e0eb402d915b060612d47b386ef02fa00543af858d0b123ac432a8c5d0c2a0bea0d4c1a9226508c60a482f508fa14fc01f807f22b615d418b82310496029c3af8eb1096a1bbc804817d060219542c6858905f50c5e1fa88cb0f7e1f2c74a84c908ce016c1d685f91fbd0c3e1fa8305919620fc3df430387ea0bdc7dd4301a2b61b9c89642ff88fa0fd42e782bb0ea10bd617a82bf059611cc0a480ad083e15e41758fc31b1a10e41fa908885f714f429d821b0a32145c3eb42f582920afc16580ad20120fd432a82eb1cad0afe78b8149857e0bc40a482c119c9052617882bf02921f9c677414985e20afc17a814905f2195467942f9808a029c3ac82f7883e0b92179c5a7086e0bcc74f42f585e20afc3f380cd19d905263f3814885e715cc23990d907e20b92178c42100590b962b984731e1a10dc21c806508ce1d943e5902f1d260634134836e857f0b9480982f119ca456c15f42f185e232bc179915b19f90bce28a8c010ad63412178d15b05e2033465642f1815a00142148c010ace012a172d0130432001423582e485d715e402542e5a2b6080a16dd061002e10540c3846f18724352168cf1119710b2e32a804e859311444f042c78cce3ea20a5c02d040504d628a8cd7003204d43fa87fb0f0225e40558c370006052c0b3400788d6067400390ae8117022c3ac42c1848e337a05bc7590f963c4c21c80b71c3a39f215fc0cd19c50aee86c844918350446204844b0b92044474e85e480971f2421c84730b92012c3e841eba18a07aa003c0070ecd0ae643a8e2e82ff1c3421c8473091605fc81942b386aa2a22158c209048e050a156c6ed19ad0aae016820085531efc86f41f99e16013a074c1f901d104563588114813b14fc04e426d889209b2061c59b1c3100c628f8030805300a4061428b85160c92151c49b00150a6e20c85dc8207060c08142978a4e0ca205bc7670f9a02da147c64b04310a2e229800a830f10542d49142803300640c3428980320a6a143c01917f109f600c8bf484f30064638427780322e3213ac01918d1098600c8e6484bb00645c84257803231aa125c019189d092600c8c4c848b006463b4241803231ba11dc01918c908c600c8c4a845f006463a422d803231ca10dc0190ae1086600c8cf6842b00646fa420d8032397a104c0191ccd081e00c8d96840b00647314203803233d2100c01919c107ee00c8e3883df006471641e7803238da0f1c0191c79076600c8d3683ab00646c041c7803236520e1c0191b3106f600c8caa837700646cd41b7803238ea0dac0191cc106c600c8cf883430064734419f803236ea0cec0191ac905e600c8d1682e700646e7416f803237420b3c0191b4d059600c8bf682bf00646e6415b8032374a0aac0191975054e00c8e4e829f0064725414d8032362a0a4c01919d5050e00c8e508283006467d413d803237ca09dc0191bf104ce00c8cc8825f00646b64119803237da079c019181d02f600c8d0a816b00646a740998032347a049c0191a81023600c8c9a811300646a6405f80323542028c3972065006600c84850059013682687610e8e231c3ac85f903ce431c8378f550c2e09dc0264047a24231fc7d940198cae011c00c80511e39011e00c865100a2121400580888033017c02380191a06017c8ad80f28033017c02380190002327a034c00119cd017e02384850016196417f401980ee011c046801900be339432887b91a05017e0348485001600643288ce6808f121402f80d3012602d4023808d080614c421991870246) (ReplayFast.packedGroup 6 0x15d412b8057008e34b47b38707011500a60058007041a0054005800702e600b410c805b07e5003e2608575028a1a4402a8fa50832049c696850909b2130402a81451f4a15d43488fcd08fa386c8d384370b5a08e438382d4800f001c8ad800b0caa0ac2003c0150012001c0178019009a003c1448cd701d6159c0a284c100aa469c01481271db5003e026802f19ae005400791230269013600491a9000d00be0038015001203fc026802f051205dc014c023005a080c01c8145098210643dc820500521b9c284856717c900be0268191005d0136004800705a60cdc00a815f050e09f40b3846b051246ac0264007800e00b403687590ebe1d94758809b0162071c85781bc81633aec05c8202813700540af819d02fa3fc40ad4007802a00240168007224212b4036875f01363ac40584007838e001c0de40b1802a05f475d82890a761b9c102409ba24212b40af819d0a2a448c842406d9ece256c0de401580160024711809b1c56005410382591e3d005604d847d033615d429185610e0e41ec268907100da38ac14980090016011c2d68419015a00b40698e23231e0054131801b02fa27f479583d1030a058425f83a519ae0b34191409b805a0024711800b0136083410380d90431026e00480ad005a034c71180a912b6026c05880b980b603b40d440b1a03a005c79284790832461c89085b10246139405f8ba48153080c0de8be9028101b629181ae806f0ebc0b84015829a156409740098012456c056801505d6002200ac037002a002405681e7055601fc02d80390202067c0698096806f00248ad8009006e02b41754037808a002400a800b006e01fc02d8af100da08340808173012f03e4042c18d010901b600582ca806f002c0048015029600b4578846b184e1d643b2917702aa03e40c681310161009e00581fa8013009c004403388a630b2017c46b012d002600a80ad017211cc20f802f0ae6169c8a38f0f086e05fc0a284210946002414e829f05ae0b8c334867300fa1bd4029824f0b0200cc1d5826715ea123c60f80c9184500ce0a2818906f6042c0df8ed8801302e401785730b4e10848a3817f083600540198211006e00cc05c841f005e15cc056801508e6106c2d384370872451c0bf83530422128c21081451f9a01b461387610eb21e743b280091c4e1c1c06a86790b86190413480a9091e33bc72d8def074208fc14840a984ce02a206ac66509860482054c3311dca1bec2c0889f1d462bd4604400988363f340c6800904d2190432180e90b861c1c06e406d8ae60bcc0649188806702e40178015084202b415d8033006f03543ac82f701ea38c2019c41f0ae6128c05682bb05f205140c4803308e6169c21b83530842451c21c841b1f9a309c3ac8765006e389c0ee8707022619e437a87990b9616142c3887d04c612b454f4037828a06340df800904d2190c07481250d860c4c15a4009815e429400482d0805f02e420f85791f8610dc00a802f03060a5401b402f8172107c2bc8fc308721084017847300da46240548e3f1c62037c6de40a9891e01145768759059e371c0f58e5280db02e40178015015a038407e80a90eb21d94420806c81c315e42108145184e1d643af8eb101922d94244810722ee26546e540c9984e1d743e187590f961d9437d841f1f8610e4239846700ca306c74984a704d2190413285bd07ca13244f685090bb2174c2568aa32062041410b859e806f107c2bc8fc3087210dc0a2847305721e541189172805f02e420f8473002a15e40c48fc3087200bc1708673125e00dc196864304d2029c3ac876503aa3a4c32a8c5a805f02e420f8579002a05148218421005e0aa406480d50eb21d944208db922ee38ba06ad04d12b63312064c015085a03540648e3f1b7a33940bb9090819300542168023026e0624160805b12b61d643b282351e6e38ba017c0b9083e15e47e18439002a0514821842108e60aa4017804501c20b0c3ac876501920b3e3b28c1b205e32f40c88cfc858741348358da881c3062409b842d0046029c3ac8765046a03266778dc7215e394a017c01501720aa420f85791f8610e40c48421028a11cc056802f0192309c3b087590f2603848bb81078caa395a070cda519724474414823f0641032600a8145031200cc821846700ca309c3b087590eba1d1c3b287cb18361f0c8178e93031a09a40ee86410c8607242de85cb0b860f9408985bb099203848458509020e12b41b19031154621bc65a402f808a107c2bc8fc308723c3c0a2818908e6014c15e9055085a12b401780c9184e1d743e183c70b0e0b3c1f04235a05e3a4c0c6826903ba08d408942a9883e15e47e18439086e051423980e31bbe0ae48cc823185520d6c2e041d5815a09bc847417188ce010a05cc0b9005a0b0c2ba841b02e200645768759046202b40ea42319e3e08c410c41d58df6335c06986ed15bd05c600a80ad005a034c2ba81450312076c0c681d502e2309c3ac8765205e3c6a0eac18900a631fc49781d485870b0c16581fa8587013c1618cd70caa2f8c10642c3805a013c16182cb02e33c7c0b88215043201947f342c3802a00b40a2866d20aa12b404d820d02e205cc2b587f88137026c00240b9817207ea15fc2cb1e3d026e05684670135084663f8fcd09463b0c37d82c3042219e215dc0530842456c2bc8f0f00fa)) (q (ReplayFast.packedGroup 6 0x2623b91871885001e2ba87bb086e44f2002c189057a46ec06d849321d10006000800700220bc400280090a7e00340108cb117322e6c5bc84a319ce32fc1d68045094e146c3a787590ebe1d943e58eb1228a02cc6818cf100da119c0328e93205e14ec3d48273031e12bc25985f70bea011c0334021804200241788005001a00dc04d8d86806f00241788005228a2de47228c450166016a010c021001a02141788005001215cc86a82f1000a00242038f890ae6135c0a2850f0ba618bc25680b30bb2322c150911d1831008600482f1000a4514078806880130084004800705e206c4008824104f200340e18005094605bc05c80b302a500861788005000e00340e181b10072004413c853f0042128c23380b70a361d3c0bb8f1300aa0fc474d803704c1016e1238e3280ab00e402d800d0ea61d9c5c94005800201540038005001a02164069158800b02c402a8007000a06d40db80391af605bc05680d30fce025c0a94005800e022c051846b010a02bc0028dd6815f015400380b10116028c04280af007202fc05385790a2a11ac3ac876513d206347bd8437018637fc7e8913d1cb1030e1d68f54817f0154051895b01c6060c0a29097056e1a142bc87950eb21d944f4818d07560772057c0390a2a39146df8145015e37a402986851ec638342568181118102be0c1857900b6256c3ac876513d206347ad843f086e474c7f3408598620154051808b000e02bc6e485790306107c827843f010a3d6a057c055014611ac05880070fce02b438584048147015400380a301a237ea051c08b000e375407180a303020d1c3ab40a3800e028c735800710ea30c472a40a3800e02c47208aed0ec2231c05180af2021028e02a800701623904576875d0f861d54029808b1baa038c02d80a3030626c2051caed0ebe3ac402980e30146320464283f5077e39547b780af0a76144c08140af8dce39ba045c055000e00e402d81010022320c0588e41017239543a787590eca15e486a808b015d02e601c874f0eba1d543ac8765001a119c2e7822109b502c602a80070072016c00680b1020236745bc81b48163003405880b782de2de46b340b18072388c7f1800d101a20f202ac007016201540068cb1036215e45bc8ce70fce435467840b1800e033467f40af9e8639aa055c04102fa3092023c5f50bee3dfa00dc6a70d520f94125400d8036011c003800d00b6010405582611ece1d643ae87650f021dc43e180b102fa05bc74280d702b206d40c68575015e06dc1d6873f03ca090446584b507e20fd407d8153025611dc06184d7025902be0068047000e02c40b78e851ece1d643b2875d00b6010401083af015e3a4a058c047000e02ac1308f67001a02c460b80ed023102c60238007036e12d40238007036e3d9c3ae87c30eb21d94006804107860fd40a98e2b229206d2055c041014e010466a80aa815f035c3a0878104a102ae3ae87710eb21e043b28047000e0904006805b0082054c20680ab036e03340da85751c5611dc26b8f8902fa05bc2e280d702b2063409684b51f0902ae0238007015604640a9840d0ebe3ac43ac8765045a09040068fdb0a62008425684391d0a27a4299816f031a05f47d9862b052e0ab2055c047000e1d7c75887610f2600340558009004205f47f881a08157163c88e823f027100860a981b504820082004c009036d011e0238579083e00348278459016d011e00680d9000e006c0238e6b000e006c023808b8caa39ba023c08b008e026e20f84511e19022e20f801b1e1a10dc2388579209e001c006805b1ece40243ac83f50eca09bc057818d0f7601a672c86551cb901362bc88a2808f15e4003841f008e01340348e450caa3922034c471209d0136006846d1919011e00380ad0e15006e7c3800d808e1084006804708a6006c026808b02f621d40038579227a33c2026c04d0036011c006868300d207a41198cc280d300340268047003601a404d82db19a5026e0bd8f5080d3003402680470d0601a4663408b800e336a034c047001a0b6c026c04d00d1006e026801b00d30024034401b801a011c00d8186806b05f40fa401b801a011c2bc809b015a001c341808b0506010483085a922a2451486a801b087e00d440c86f111ee0d7c1b5837502d205f405587590eca05248178e93031a46d40ee839b1f66171c09f409b8d06104c0458ae720c216a48a8801d0bca286401a86c30de2093c1718fb281171abc16f82ed049e2b9a023c02d009a08040068c17005a0034099800b03d206c2006c00d000e011a006c09b01161084006409b8116108402a408b8c960134210857919ca11447b387590eca39cc89e8cee80db1b9c683400d8082029c3ac800700da003467f406d8082029c3ac8765000e01346738b99004221046784055800e340a026cbed077a0024026802d036101361de80091ece1d7c758804d084201548a28cfe80ab05f41de80090a2a0a642b58d06809b0ef400480470842340c32a8d06808f00b414781b0805f070c107814c805305f40bb819c802b0284349400384e21e1c0018912802700e423485151f22029c0098eee800f0024003800f8af20b22003c0090016001c0148015001e081a00ac00b000e0024014802d043200540be817301ae2d8c0108f1f075e016c0178857042900be004800b000e00a45b180211e3e) (ReplayFast.packedGroup 6 0x41fa803c803b001401780eb0006006c0bb8049095a005457687590eba1f2c3aa87c300aa07cc0a28005005e03ac00080030aee02cc20f80ed0a120184264801c80ab001401780eb000202147e880b301d901263d880ea8037000c002801b0a7e15dc01780eb01be00540008113007b001c076401b8a3614fc01e804901ae256c3c2882b0eba0e0c3b8801b00a3001401780030aee107c0578649015a04047e1401b980202ac32a801b0f1a086a024c00501c100f60018421000a00c632a807a805f026c00140258842000e002800300ce195402f4003800a00b40348039014e1d843a380d30016041c14182711a022874045825f182e335c074800301720344715806c8037045c0784015884203e2002c005019e3dcc2bb81a300ba014484d4005802a3fdc02280250062001401c801b0342054c0db83f51fa2044c08c81c309460514053816f0ec21d740bb87b70f860f041c08cd680373fdc0228025000a256c327822f0286078c232811300361b1c0dd84a302b5006e215875d0f861d643e5803900c200347e88f83003645f2002c015000a068c01740318182165c0f14025802a11fc00280250daa02842908f5d00623c2c10440319e16192c0d04025802a455c00280310aea3fdc02286ad00ca1c446448023002e009402c803d00aa3cac21b845504d613242d68419234e0f447d985850b7a01247858142809300a47ab87590f960f9423281a10caa098201ec4391e5500be03b8c890e2214840384005802a068c2ba855f09ae3edc2908449035a40cc83880311fee0114032800502a605bc01e8115036e03041fa83850c42189412f8a3b2012335c7d38ed3046e0934017403d802a15d40d6800502de068c2af84d702a606847db85210a2640cc83880311fee01140328119007a01841d781770e9e3f443ac875d036e1dc470d85ad0212070c25684e501ae07dc84280350dbe0662002c0790aea3edc29081a30abe00c48198065022a11240d69071013e0e1400286210c4a43f41ba91c519ae1be40c580ff0d1a014c0a2810d004640fc0e58aef02ea056a002c005002a15d47db85210346157c01884d72066019408a8449035a41c47fb804508fe0e1408286210c4a03fc12f8cd70df21a3402480cd141a042c7b940cd83a22bbc0a1811303750126288864f07e2056c02481ba800b15d47db85210346157c018903300ca0454224907108fe051404f83850206001429c8620813f030432581fa80f301e42ba81ad0c9e05dc0ad40798c9e3d4409d4065802a016c120864f0489017600a81a308fe019202ac1a30a4606b40b58d330725007601f83f5084e088c1f1401580ba15d402a8079013e1c1c0d1907100aa00740188014813f068c8388055003a3edc81985210a3e037400ac0150199015604f800b00a9027e04f843701bb15dc308409f803a005c01181a316fa027c06e80cf0aee03bc02d827f02a2076c0f0906907523b1206ec28b00a9027e2ba828b034611fc2ae84e3013e01560608054813f033c793408395ea0de466b401da07e033c00580c100aa068c2ba9071043a00c402e85ad034600c410e805d0aea41c40d990ed04f604fc00e847f08323cac14d83d1086e170c04f855c803b15d4838801d0b5a151414d405d80b6002c5b18655048900560398059002e008c8ab81a30aea41c423f812b028a054402e8083002901762ba870d00ba40cc27883cc810700b413b824905260a140b2895b075e00e40be80d70eba215c3aa80f3010608dc63340cd804a005c2d68d2d1e8a0a6a064c1431f9e04ea03ec0971e2a081203cc475179501960638b0d0501016e78a805b05d6033403280e30af21084787807900fa3f4408980c900a60372032c00f00b715e402d841f0929016e032864f00b5002610f81f0800f107c04c84d701ca00240d28006824316c402b8fbc82270fd480440b9805a01a41fa80b100c23f9c804808b01720514251811d01a205d466b410ba076077a083c00b016104167cd87350c41040e26184bb21d23f5433c862104be1132070c65501c103ee32a80fa8203114422980eb0caa02ba013c6550c9e009c0db40ff80aa06dc32781e281fb183c165405580aa009a000c001177d03ee0008d1a81f3000464f40f580023282078c001032503b60008d4481d7000469d40e980020762071c001175903860008d1281bf000468740dd80022e8a06dc0011a1903660008d4681ab000469840d1800205e2066c001176103260008ba88187000468c40bf8002342205ec0011a2102e600080bc816f00046aa40b580023572058c001016902be0008d3e815b000469e40a98002350a051c0011a7102660008d52812f00046ab4093800234d2048c0011a9102360008d588117000404c408980023492042c0011a4501ee0008ca280f300045c0406d8002024a034c0010119019e000808880cb00045e2405f8002017a02dc0011781015632a81e2808f098c8c840458002011c046804501820802023c00b0362193c0a04045808a086402a8046808b015402280a880ab011402a800b0596086202acfc703f10116000808d0142097413b847f008a06c402a84c11f9a192c10c85b31ec9015602281b1051e011e0de8045036205f47a88c170265011600582190caa050201bc0011ab5008616e82e900f20242008c07b0b9a1332006c3f50789))) (q (q (ReplayFast.packedGroup 6 0x4c000835b00c201d40208037072e18e457480470396074402a8419233e00a42d882630035011e0208013006e18e4000835b00c2009403a8031002203f410680390a2a15ac0378cd70d86467c2d88046806f018402080430026000403a803d006e01ac3618c0280d7005c35582e10e1234b403d85d30832170c7d983d080830184000807500260d6c00887150e1e447c7ee82e705b2106433780590ba217a42d88ef304c6020a009c0010081000e00180ff00d6044c0a940038006004c03681e70226053a020c0610082018c04e8f0a80d300ac03a404180c2002c03a806900a60244020406980c2009401986ab062201a40e581d100e2006401483a700ca01dc033805d01ce01f40b184e505662a7a038c061001601d420c8025000607440e58075003603f4131820d1fb613940f6406983ae0092030c02f0049014e11e8086808301045848733163901361a68254808b198433586f480831c643938b06804b00b40228041000200945168725008a01040058001004a28b4026817d13fa289c0e78a2307421c7466b8bfb030a0a22026c06b0e0601b2012c00b004a3dd447b84330c4d0106029807302fa01040228001041a15ac28a8bfb06923d9c3ac875d0006289c4fe8859030a01340b98f1f01ae1e140309023186901262b5851517f5011604d8265013e016c0468f0b0caa009c019804516c6095c024807100d20ea4049409f813605f432a80728137002c04cc64f00d600040da856b0a2a0264842408d811a002c000806302da0234000856b0a2a420c04cc4ad012f4374015408d84ca0dd41b4800100ea05b4046809381260dd4500918b0e721a8c5054093870e024627b808fa242098a046c21307a61aac0fc86c300e1022e2ed85d5079d0216042877c81130c1c105807e810b1cf43988b3c80ff01fc127400385e2000a018c0310005003e008800e8103008408f4029802200a203ec037025101ee019864080f300cc31e407780420a5a039c011040d01b600881c680d700440e1403f802204ba012caf9223e0092016c02f1d910046008803f000200b40f78fc7057d00b601f801100b6002c0a9802d00060004009814e807f00fc82f80010056017e016800300fa002c00981a0807f01d4201806d00be135c0fc4011802201ac0168003000201cc8d2803f0026079a039c05300d646a4039405380020b2a01fc00b234a06da008c06b005a000c000805b0016051408e8cd7007e00440d0403f80d6016c08e8cd7005a000c1fa803f00d6014c00083af03020d2c10787b118da057a035c06b005a000c1ea8075001603fc1fa8fd10192193c08c407580b603fa039c05b03f501ae0168003000201cc7e3820d042a08fc82687610f2613048d381450b0e08240fe806b054a1a0466b4073a34e161c0398655027501ce0168003047e41343b08793005a000c01c81fe800b0eec002407184fe0012036c909000901a65b5800480cf06ac0024065a37a001202fd0c100090176805800480b7030400240599e7e001202ac9db000901468778004809b439c002404ba1ca0012024ce1f00090116062800480872a04002403d80ea001201bc073000900ce24080048063032c002402f819e0012012c0c7000900860cb8004803b02ec002401b951e2a740408a76802b055c5878b6e802306d4374900e801f081c0dd8ff1038d003600284f518ad0026002800905de069c21f80e706ae0652004c005034e06aa003c3590235001600e8015083e001401980070caa0022003c00f002a2de407580050006002420f80010af2051404c80070ad6012c0c480ed07ea3f44560808502ee19b40614009802a002400e801b08a600da004c0150842006c21c80150006183c20f800f16f202bc004809107ea01844ad86770eb21d7451d90a10b0e1f2c3aa8237095a173c2f4812b0b7a43441f18463099200342844009802a0014239909d001e2de402d801122b61724010863d07fe00241968f2d0221006e0028015083e30b2003c48f17c6001a007c001002a003c00d8473005e009402680ea804b003c01780bf02fa028c012809308c60ebc28a8041008500be00a802f0842000a017c02f0a2a009400d8031096a044c01a808f01da1b9c0484031802a15e4239841f209e038406f402f804a036c054801d0226000a012c01b05d6005200ec4210029003e007801b802a1084002400f801e005602f802d000a002c32a8066801b15cc04b4005801a00140098002801b0014000864f00f9001e0008098800b02c42bc8005001a0232002c005015a02d400080b7000614542b58be31802035405e814521aa047406c8fd10111001605a80050caa0232002cb79017a000405b85150ad6421425681868007000c002803101f1001678a80448007011420f8453170e15e403d82a30c9e03d2000c001228a000a000c0050002128c149802f000615dc29f801b01d6037c0038015022603b200dc00100a2000c25180050846038400290090caa01ec1fa8e2b0121003632a80b48003001400080c3000a03ea000c01d000201440028003003600044ad875d0f8600e42bb805b016600342568f830049003620f81450a12132400680258caa0242006c95b0eba1f0c3aa87590f9600e403083f5001a136c1f18587046e16f42f4401d800a0004012803080030014001802f0aee14fc075801d002a) (ReplayFast.packedGroup 5 0x4c00a8025005e01e47854011804a00bc00a8075002200340e581d7037e00c4001830d0f422f344c4801900fe0e3478582530b62010c853826520b90056012802f00020252006c00100c20034005802b002a43747ba814709ee014a00ac00d00c246dc0154013804a00c401c80010029003603080750006009400683150bbe178c2ec80310026158c1e5807f0872089c03d8f0a8027009401880390002018400984ad09ee014c00ac00500520a24052875f1d62003c32a8f3d04190036030800d00b6154c00a83d300c200440098003004a000401881cd06b60df41bd83070112082c77982290bc90036006801b00060f4c2ef801d00c2016c32a8f0b00a2176411d807304ea3c7c0be8f670ebe3ac400b87310dc21b945a68b4b0af60f642c98b451016139441284b1167d005e030899500020832006c023003a01842b38017095a13dc00684e1028e1ab432a8f0b16c601cc78f803716920f640138b58806f195478f807316c63c2c35684ad0e562d1c1ec8b57004f170c7d98707210a1454106402380c2016c013401780c2016c07f801b00c2000c11b86551e162d8c039825700663d9c3b0879d052209a400b83d11a5a175403d4017802e012a00ec01b00c2016c0088003167a021432a80270e5601cc59d85030bbe13dc5428563166e03dc1858b228037018402d8015883203fa009c025005e004c0088cd7074200640c5801480270184009802519ae0e840e68019002b1ba455f401380020084009835b00a5004e012802f0032335c009802500620e8400182371eae1d843ce87b70522195432782af0e6217642ef8b3115ba2afc5ac8b5506a2071435382250e0a1a2473a82a7150e46e440e4013804a00bc66b83a1003200440018abd04560b14853825a800b0084000818500ee0012001c013004a000c01b81cd03ae0c22001c013004a00bc000800302da0064014802100ee00140a381d7239100161ad870f065a058c01180048027004c00d8003003a00ec00d8419004a000c2f685ef006e16740e681d7001a005473b828c8077006c009808e806f000c01283d303962d9a00ec025005e0064014807700ca023c20c84b922c216b42f740138036009401780010016004c00c802900ca193c04b91b7045a3ed2009c01b08aa0094018802f00020074009823f0242437409e803f095a00ea00ec025005e002c00d80010006447c57c87150e1e0164173866f0ba210642d485ea80370094017800100d1004e0128003009a073454b8a948007009400181bf004a000c00e806103720084014828c8007018400980010036002c7ba911f00b2002c0128031236e000a00dc0250062)) (q (ReplayFast.packedGroup 4 0xe012802f000a335c00c80030df6002c012800100623d5c3af8eb10c16018a002c025005e000407e8025005e001400080030dbe01cc024820c800b00940178005182e00040154005804a00bc0048033066e000c005804504c6003403b8065000a008437a810f0d2e1a6400783a9000e0e9c03380e700b9003e0128b0515b22c2458d8b1115f61cec17e8ebf03a629f2006c00900160004012826300060b1c0148011001a1b340e4835b0d46443c82886f500b20ba434b869909be007c1bb400d804a0024014800b04c600340eb81cd15361c9c553400d804a002400680010052002c131800300260db41b981c5001e2c5c3938b02801f098c014828900061b7c7ab875f1d62003c3928afb14fa03dc01a4013954e1c945504011800600940df81c10372057454d8aa10e522a9a006c031004900260308f0b00c20262001c025000600341868001006200bc0df8015001201fc01e8227008607e2004c025005e005403a8057001a00441d381d10396075c001830d0486004c00b82530052019400d903b0832410c004401b802a0044012802f001a072c0eb801704a600a403b800100ea000c8e482b3010210dc045826c802f003400880250396075c017800500522d9a009c025005e005403a85b10006015c00885e30bb23f6c1e784ad0872) (ReplayFast.packedGroup 0 0x5a00140018001009d0016001800100bd))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29730 : (runProg 6 (evenMask 217) (s29730,get4 s29730 0) p29730).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z462 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1060 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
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
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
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
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1451 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1624 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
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
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2851 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3161 := (m.upC 61 0 [60, 63, 45] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 50] [4] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [4] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [4] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 31] [4] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [4] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 42] [4] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 49] [4] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 50] [4] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [4] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [4] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 31] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 42] [4] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 49] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [4] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [4] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 31] [4] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 47] [4] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4302 := (m.poolC true [19, 59] [4] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [4] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [4] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4314 := (m.poolC true [21, 22] [4] 1 0 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 31] [4] 1 0 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 35] [4] 1 0 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 50] [4] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [4] 1 0 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 31] [4] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 35] [4] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 49] [4] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 50] [4] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [4] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [28, 31] [4] 1 0 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [28, 47] [4] 1 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [28, 62] [4] 1 0 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [31, 35] [4] 1 0 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [31, 41] [4] 1 0 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [31, 42] [4] 1 0 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [31, 49] [4] 1 0 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [31, 50] [4] 1 0 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [35, 41] [4] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [35, 59] [4] 1 0 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [4] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [41, 42] [4] 1 0 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4598 := (m.poolC true [41, 49] [4] 1 0 (by decide))
  have Z4602 := (m.poolC true [41, 50] [4] 1 0 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [41, 59] [4] 1 0 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [41, 62] [4] 1 0 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [42, 49] [4] 1 0 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [42, 62] [4] 1 0 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [4] 1 0 (by decide))
  have Z4682 := (m.poolC true [49, 59] [4] 1 0 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [49, 62] [4] 1 0 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [4] 1 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 50, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [24, 58] 0 1 (by decide))
  have Z5919 := (m.poolC false [34] [24, 58] 1 0 (by decide))
  have Z5922 := (m.poolC false [39] [24, 58] 0 1 (by decide))
  have Z5946 := (m.poolC false [54] [24, 58] 0 1 (by decide))
  have Z5957 := (m.poolC false [3, 6] [24] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [58] 0 1 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [24] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6125 := (m.poolC false [6, 29] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6149 := (m.poolC false [6, 46] [24] 0 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6165 := (m.poolC false [6, 63] [24] 0 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6231 := (m.poolC false [9, 63] [58] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6383 := (m.poolC false [17, 46] [58] 0 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 63] [58] 0 1 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6529 := (m.poolC false [29, 63] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6531 := (m.poolC false [29, 63] [58] 0 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6597 := (m.poolC false [34, 63] [24] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 63] [58] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6617 := (m.poolC false [39, 53] [24] 0 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6619 := (m.poolC false [39, 53] [58] 0 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6625 := (m.poolC false [39, 63] [24] 0 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6627 := (m.poolC false [39, 63] [58] 0 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6683 := (m.poolC false [46, 54] [58] 0 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6688 := (m.poolC false [46, 63] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 54, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h56 h70 h80 h85 h108 h116 h128
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u22 := (R u24 (R u21 (R u6 Z1098 6) 21) 24)
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have good : Claims4 f s29730 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z908 u22 22),(R Z4757 u8 8),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u108 Z1846 108),(R Z6290 u128 128),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R Z7565 u128 128),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩⟩,⟨⟨Z161,(R Z4046 u8 8),Z161,Z161⟩,⟨(R (R Z1196 u85 85) u88 88),Z4988,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R u101 Z2000 101),Z6682,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z497,Z4302,Z497,Z497⟩,⟨(R u27 Z1403 27),(R Z5454 u22 22),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u108 Z2267 108),(R Z6877 u128 128),(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3211⟩,⟨⟨(R u46 (R u6 Z691 6) 46),Z4526,(R u46 (R u6 Z691 6) 46),(R u46 (R u6 Z691 6) 46)⟩,⟨(R u27 Z1559 27),Z5958,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u121 Z2516 121),Z7249,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3441⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3823,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u27 Z941 27),(R (R Z4801 u8 8) u22 22),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u108 Z1862 108),Z6496,(R u108 Z1862 108),(R u108 Z1862 108)⟩,⟨(R Z2800 u120 120),Z7724,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z4100,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R Z5095 u22 22),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u121 Z2093 121),Z6746,(R u121 Z2093 121),(R u121 Z2093 121)⟩,Z2998⟩,⟨⟨(R u91 Z554 91),(R Z4360 u22 22),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u21 Z1461 21),Z5591,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R u101 Z2316 101),Z7090,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3270⟩,⟨⟨(R u80 Z758 80),Z4580,(R u80 Z758 80),(R u80 Z758 80)⟩,⟨(R u24 Z1621 24),Z6101,(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨Z2573,(R Z7291 u128 128),Z2573,Z2573⟩,Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3875,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u24 Z1006 24),(R Z4828 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u101 Z1896 101),Z6560,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R Z2855 u120 120),Z7761,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z347,Z4152,Z347,Z347⟩,⟨Z1352,Z5150,Z1352,Z1352⟩,⟨(R u108 Z2158 108),(R Z6778 u128 128),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u108 Z3094 108)⟩,⟨⟨(R u80 Z602 80),Z4420,(R u80 Z602 80),(R u80 Z602 80)⟩,⟨Z1507,Z5723,Z1507,Z1507⟩,⟨Z2388,Z7137,Z2388,Z2388⟩,Z3321⟩,⟨⟨(R u80 Z812 80),Z4626,(R u80 Z812 80),(R u80 Z812 80)⟩,⟨(R Z1733 u38 38),Z6162,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R Z2618 u52 52),(R Z7361 u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3633⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4006 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4867 u8 8),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1962 37),Z6610,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2930 121),Z7810,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u65 Z434 65),Z4220,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1383 91),Z5380,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2250 108),Z6840,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u46 Z3161 46)⟩,⟨⟨Z650,Z4472,Z650,Z650⟩,⟨Z1536,Z5771,Z1536,Z1536⟩,⟨Z2432,Z7178,Z2432,Z2432⟩,Z3378⟩,⟨⟨(R u80 Z828 80),Z4690,(R u80 Z828 80),(R u80 Z828 80)⟩,⟨Z1788,Z6225,Z1788,Z1788⟩,⟨(R u116 Z2689 116),Z7522,(R u116 Z2689 116),(R u116 Z2689 116)⟩,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3764,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z914,(R Z4762 u8 8),Z914,Z914⟩,⟨(R u116 Z1850 116),Z6366,(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨(R u101 Z2734 101),Z7692,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R Z166 u8 8),(R Z4064 u22 22),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1200 u85 85),Z5065,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6701,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z2955 57)⟩,⟨⟨Z507,Z4310,Z507,Z507⟩,⟨(R u91 Z1423 91),(R Z5463 u22 22),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2271 108),Z7043,(R u108 Z2271 108),(R u108 Z2271 108)⟩,Z3252⟩,⟨⟨(R u80 Z709 80),Z4534,(R u80 Z709 80),(R u80 Z709 80)⟩,⟨(R u91 Z1584 91),Z5994,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2547,(R Z7256 u128 128),Z2547,Z2547⟩,Z3449⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3839,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u91 Z971 91),(R (R Z4810 u8 8) u22 22),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1879 37),Z6503,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2804,(R Z7731 u128 128),Z2804,Z2804⟩⟩,⟨⟨(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),Z4116,(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z271 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1321,Z5104,Z1321,Z1321⟩,⟨(R u121 Z2106 121),Z6754,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z560,Z4372,Z560,Z560⟩,⟨Z1483,Z5610,Z1483,Z1483⟩,⟨(R Z2325 u110 110),Z7119,(R Z2325 u110 110),(R Z2325 u110 110)⟩,Z3274⟩,⟨⟨Z763,Z4590,Z763,Z763⟩,⟨(R u80 Z1644 80),Z6114,(R u80 Z1644 80),(R u80 Z1644 80)⟩,⟨(R u116 Z2579 116),Z7317,(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z3976 u8 8),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1030 116),(R Z4839 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1901 101),(R Z6568 u128 128),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u56 Z2861 56),(R Z7768 u128 128),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z352,Z4164,Z352,Z352⟩,⟨Z1356,Z5165,Z1356,Z1356⟩,⟨Z2170,Z6798,Z2170,Z2170⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z606 108),Z4430,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1519,Z5730,Z1519,Z1519⟩,⟨Z2403,(R Z7144 u128 128),Z2403,Z2403⟩,Z3331⟩,⟨⟨(R u80 Z816 80),Z4648,(R u80 Z816 80),(R u80 Z816 80)⟩,⟨Z1758,Z6169,Z1758,Z1758⟩,⟨(R u116 Z2626 116),Z7368,(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z104 1),(R Z4014 u8 8),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1148,(R Z4883 u8 8),Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z6619,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u121 Z2934 121),(R Z7817 u128 128),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨(R u65 Z447 65),Z4244,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u91 Z1388 91),Z5415,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2254 108),(R Z6847 u128 128),(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z669,Z4488,Z669,Z669⟩,⟨Z1540,Z5850,Z1540,Z1540⟩,⟨(R u46 Z2437 46),(R Z7187 u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3385⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4706,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1813,(R Z6230 u128 128),Z1813,Z1813⟩,⟨(R (R u116 Z2696 116) u120 120),Z7529,(R (R u116 Z2696 116) u120 120),(R (R u116 Z2696 116) u120 120)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3782,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z926,(R Z4773 u8 8),Z926,Z926⟩,⟨(R u116 Z1854 116),Z6372,(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨(R u56 Z2754 56),Z7697,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z184,Z4072,Z184,Z184⟩,⟨(R u24 (R (R Z1222 u8 8) u22 22) 24),Z5074,(R u24 (R (R Z1222 u8 8) u22 22) 24),(R u24 (R (R Z1222 u8 8) u22 22) 24)⟩,⟨(R Z2060 u120 120),(R Z6710 u128 128),(R Z2060 u120 120),(R Z2060 u120 120)⟩,(R u121 Z2975 121)⟩,⟨⟨Z511,(R Z4320 u22 22),Z511,Z511⟩,⟨(R u91 Z1427 91),(R Z5480 u22 22),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2275 108),Z7051,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z739,Z4546,Z739,Z739⟩,⟨(R u91 Z1591 91),Z6000,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2561,Z7263,Z2561,Z2561⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3858,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z980 91),(R Z4815 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),Z6525,(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u56 Z2811 56),Z7738,(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4128,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1331,Z5120,Z1331,Z1331⟩,⟨(R u46 Z2124 46),Z6762,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R Z589 u44 44),Z4388,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1496,Z5661,Z1496,Z1496⟩,⟨(R u46 Z2345 46),Z7126,(R u46 Z2345 46),(R u46 Z2345 46)⟩,(R u56 Z3278 56)⟩,⟨⟨Z768,Z4602,Z768,Z768⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6134,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u116 Z2583 116),Z7345,(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z3984 u8 8),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u21 Z1053 21),(R Z4850 u8 8),(R u21 Z1053 21),(R u21 Z1053 21)⟩,⟨(R u101 Z1932 101),Z6572,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u56 (R u24 Z2869 24) 56),(R Z7775 u128 128),(R u56 (R u24 Z2869 24) 56),(R u56 (R u24 Z2869 24) 56)⟩⟩,⟨⟨(R u80 Z397 80),Z4180,(R u80 Z397 80),(R u80 Z397 80)⟩,⟨(R u27 Z1372 27),Z5177,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u108 Z2197 108),Z6829,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3137 121)⟩,⟨⟨(R u108 (R u80 Z610 80) 108),Z4446,(R u108 (R u80 Z610 80) 108),(R u108 (R u80 Z610 80) 108)⟩,⟨(R Z1526 u22 22),Z5736,(R Z1526 u22 22),(R Z1526 u22 22)⟩,⟨Z2416,(R Z7151 u128 128),Z2416,Z2416⟩,Z3351⟩,⟨⟨(R u80 Z820 80),Z4666,(R u80 Z820 80),(R u80 Z820 80)⟩,⟨Z1762,Z6196,Z1762,Z1762⟩,⟨Z2646,Z7375,Z2646,Z2646⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4024 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 (R u21 Z1152 21) 24),(R Z4892 u8 8),(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1986 101),Z6623,(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u121 Z2940 121),(R Z7852 u128 128),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z463,(R Z4256 u22 22),Z463,Z463⟩,⟨Z1394,(R Z5419 u22 22),Z1394,Z1394⟩,⟨(R u108 Z2258 108),Z6854,(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3193⟩,⟨⟨Z677,Z4510,Z677,Z677⟩,⟨Z1544,Z5861,Z1544,Z1544⟩,⟨(R (R Z2460 u16 16) u44 44),(R Z7214 u128 128),(R (R Z2460 u16 16) u44 44),(R (R Z2460 u16 16) u44 44)⟩,Z3415⟩,⟨⟨(R Z878 u85 85),Z4726,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1818,Z6249,Z1818,Z1818⟩,⟨Z2700,(R Z7538 u128 128),Z2700,Z2700⟩,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3789,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z932,(R Z4788 u8 8),Z932,Z932⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6394,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,⟨Z2788,Z7707,Z2788,Z2788⟩⟩,⟨⟨Z190,Z4084,Z190,Z190⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5087,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2064,Z6738,Z2064,Z2064⟩,(R u121 Z2979 121)⟩,⟨⟨(R u27 Z520 27),(R Z4342 u22 22),(R u27 Z520 27),(R u27 Z520 27)⟩,⟨Z1447,(R Z5501 u22 22),Z1447,Z1447⟩,⟨(R u46 (R u37 Z2284 37) 46),Z7065,(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u80 Z753 80),Z4554,(R u80 Z753 80),(R u80 Z753 80)⟩,⟨(R u91 Z1598 91),Z6022,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2567 u52 52),Z7270,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3864,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u24 Z990 24),(R Z4823 u8 8),(R u24 Z990 24),(R u24 Z990 24)⟩,⟨(R u101 Z1892 101),(R Z6532 u128 128),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2850,Z7745,Z2850,Z2850⟩⟩,⟨⟨Z332,Z4144,Z332,Z332⟩,⟨Z1348,Z5136,Z1348,Z1348⟩,⟨(R u108 Z2145 108),Z6770,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z593,Z4410,Z593,Z593⟩,⟨Z1501,Z5710,Z1501,Z1501⟩,⟨(R u46 (R Z2353 u38 38) 46),Z7132,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,(R u56 Z3282 56)⟩,⟨⟨(R u80 Z805 80),Z4616,(R u80 Z805 80),(R u80 Z805 80)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6139,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2587,Z7353,Z2587,Z2587⟩,Z3613⟩⟩,⟨⟨⟨Z88,(R (R Z3991 u8 8) u22 22),Z88,Z88⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u22 22),(R Z4858 u8 8),(R (R u21 (R Z1065 u5 5) 21) u22 22),(R (R u21 (R Z1065 u5 5) 21) u22 22)⟩,⟨Z1958,(R Z6597 u128 128),Z1958,Z1958⟩,⟨(R u56 (R u24 Z2879 24) 56),Z7794,(R u56 (R u24 Z2879 24) 56),(R u56 (R u24 Z2879 24) 56)⟩⟩,⟨⟨(R u1 Z415 1),(R Z4196 u22 22),(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u91 Z1379 91),(R Z5221 u22 22),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2203 108),Z6836,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z640 u5 5),Z4464,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1530,Z5745,Z1530,Z1530⟩,⟨Z2427,Z7170,Z2427,Z2427⟩,Z3372⟩,⟨⟨(R u80 Z824 80),Z4674,(R u80 Z824 80),(R u80 Z824 80)⟩,⟨Z1773,Z6203,Z1773,Z1773⟩,⟨(R u116 Z2682 116),(R Z7397 u128 128),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4038 u8 8),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u21 Z1164 21),Z4907,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1996 101),(R Z6627 u128 128),(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z478,Z4272,Z478,Z478⟩,⟨(R u27 Z1399 27),(R Z5441 u22 22),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2262 108),Z6861,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R u46 Z681 46),Z4518,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1548,Z5919,Z1548,Z1548⟩,⟨(R u108 (R u80 Z2479 80) 108),Z7243,(R u108 (R u80 Z2479 80) 108),(R u108 (R u80 Z2479 80) 108)⟩,Z3434⟩,⟨⟨Z898,(R Z4741 u8 8),Z898,Z898⟩,⟨Z1831,Z6263,Z1831,Z1831⟩,⟨(R u37 (R u21 Z2710 21) 37),(R Z7545 u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3757,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z909 u22 22),(R Z4758 u8 8),(R Z909 u22 22),(R Z909 u22 22)⟩,⟨(R u116 Z1847 116),Z6358,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R Z7566 u128 128),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨(R Z162 u8 8),(R Z4048 u8 8),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4995,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨Z2009,Z6683,Z2009,Z2009⟩,(R u57 Z2951 57)⟩,⟨⟨Z502,Z4304,Z502,Z502⟩,⟨(R u27 Z1404 27),(R Z5457 u22 22),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2268 108),Z6881,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3219⟩,⟨⟨(R u80 Z698 80),Z4528,(R u80 Z698 80),(R u80 Z698 80)⟩,⟨(R u27 Z1565 27),Z5990,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u121 Z2529 121),Z7252,(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3443⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3830,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z945 27),(R (R Z4802 u8 8) u22 22),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u116 Z1863 116),Z6498,(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨(R Z2801 u120 120),Z7725,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z4102,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R Z5096 u22 22),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u121 Z2096 121),(R Z6747 u128 128),(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z555 91),(R Z4364 u22 22),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u21 Z1467 21),Z5598,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R u101 Z2317 101),Z7092,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3271⟩,⟨⟨(R u80 Z759 80),Z4584,(R u80 Z759 80),(R u80 Z759 80)⟩,⟨(R u24 Z1624 24),Z6102,(R u24 Z1624 24),(R u24 Z1624 24)⟩,⟨Z2574,(R Z7292 u128 128),Z2574,Z2574⟩,Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3880,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u116 Z1019 116),(R Z4831 u8 8),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1897 101),Z6561,(R u101 Z1897 101),(R u101 Z1897 101)⟩,⟨(R Z2856 u120 120),(R Z7762 u128 128),(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z348,Z4154,Z348,Z348⟩,⟨Z1353,Z5154,Z1353,Z1353⟩,⟨(R u108 Z2159 108),Z6795,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u80 Z603 80),Z4424,(R u80 Z603 80),(R u80 Z603 80)⟩,⟨Z1510,Z5724,Z1510,Z1510⟩,⟨Z2389,Z7140,Z2389,Z2389⟩,Z3322⟩,⟨⟨(R u80 Z813 80),Z4640,(R u80 Z813 80),(R u80 Z813 80)⟩,⟨(R Z1734 u38 38),(R Z6165 u128 128),(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u116 Z2621 116),Z7362,(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3635⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4008 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z4869 u8 8),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z6612,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2931 121),(R Z7811 u128 128),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u65 Z437 65),Z4224,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1384 91),Z5400,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2251 108),Z6843,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z665,Z4476,Z665,Z665⟩,⟨Z1537,Z5772,Z1537,Z1537⟩,⟨Z2433,Z7179,Z2433,Z2433⟩,Z3380⟩,⟨⟨(R u80 Z829 80),Z4692,(R u80 Z829 80),(R u80 Z829 80)⟩,⟨Z1789,Z6226,Z1789,Z1789⟩,⟨(R u116 Z2693 116),Z7523,(R u116 Z2693 116),(R u116 Z2693 116)⟩,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3775,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z920,(R Z4765 u8 8),Z920,Z920⟩,⟨Z1851,Z6368,Z1851,Z1851⟩,⟨(R u101 Z2738 101),Z7694,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z167 u8 8),Z4066,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u56 (R u24 Z1208 24) 56),Z5066,(R u56 (R u24 Z1208 24) 56),(R u56 (R u24 Z1208 24) 56)⟩,⟨Z2052,Z6702,Z2052,Z2052⟩,(R u57 Z2956 57)⟩,⟨⟨Z508,Z4312,Z508,Z508⟩,⟨(R u91 Z1424 91),(R Z5472 u22 22),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2272 108),Z7045,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3253⟩,⟨⟨(R (R Z722 u70 70) u110 110),Z4536,(R (R Z722 u70 70) u110 110),(R (R Z722 u70 70) u110 110)⟩,⟨(R u91 Z1585 91),Z5996,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2551,Z7257,Z2551,Z2551⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3840,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u91 Z973 91),(R (R Z4811 u8 8) u22 22),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1880 37),Z6504,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R Z2805 u120 120),(R Z7732 u128 128),(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),Z4118,(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38),(R (R (R u6 (R Z272 u5 5) 6) u22 22) u38 38)⟩,⟨Z1324,Z5115,Z1324,Z1324⟩,⟨Z2112,Z6756,Z2112,Z2112⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z565,Z4378,Z565,Z565⟩,⟨Z1489,Z5615,Z1489,Z1489⟩,⟨(R u46 Z2330 46),Z7120,(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R u56 Z3275 56)⟩,⟨⟨Z764,Z4592,Z764,Z764⟩,⟨(R (R Z1654 u88 88) u128 128),Z6125,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2580 116),(R Z7319 u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3577⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z3978 u8 8),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u116 Z1031 116),(R Z4842 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1902 101),Z6569,(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u56 (R u24 Z2863 24) 56),Z7771,(R u56 (R u24 Z2863 24) 56),(R u56 (R u24 Z2863 24) 56)⟩⟩,⟨⟨(R u80 Z384 80),Z4166,(R u80 Z384 80),(R u80 Z384 80)⟩,⟨Z1357,Z5171,Z1357,Z1357⟩,⟨(R Z2193 u44 44),Z6801,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u108 Z607 108),Z4432,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1521 u22 22),Z5732,(R Z1521 u22 22),(R Z1521 u22 22)⟩,⟨Z2406,Z7147,Z2406,Z2406⟩,Z3337⟩,⟨⟨(R u80 Z817 80),Z4652,(R u80 Z817 80),(R u80 Z817 80)⟩,⟨Z1759,Z6170,Z1759,Z1759⟩,⟨(R u116 Z2627 116),(R Z7369 u128 128),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3642⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4016 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u24 (R u21 Z1149 21) 24),(R Z4886 u8 8),(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z1973 37),Z6620,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u121 Z2935 121),Z7846,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨(R u65 Z450 65),Z4248,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u91 Z1389 91),Z5416,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2255 108),Z6848,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u46 Z3175 46)⟩,⟨⟨Z670,Z4496,Z670,Z670⟩,⟨Z1541,Z5851,Z1541,Z1541⟩,⟨(R u46 Z2438 46),Z7205,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3386⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4708,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1814,(R Z6231 u128 128),Z1814,Z1814⟩,⟨(R u116 Z2697 116),(R Z7530 u128 128),(R u116 Z2697 116),(R u116 Z2697 116)⟩,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3783,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z927,(R Z4777 u8 8),Z927,Z927⟩,⟨(R u108 Z1855 108),Z6382,(R u108 Z1855 108),(R u108 Z1855 108)⟩,⟨Z2758,Z7700,Z2758,Z2758⟩⟩,⟨⟨Z186,Z4078,Z186,Z186⟩,⟨Z1254,Z5077,Z1254,Z1254⟩,⟨(R Z2061 u120 120),Z6731,(R Z2061 u120 120),(R Z2061 u120 120)⟩,(R u121 Z2976 121)⟩,⟨⟨Z512,(R Z4326 u22 22),Z512,Z512⟩,⟨(R u91 Z1428 91),(R Z5491 u22 22),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2276,(R Z7052 u128 128),Z2276,Z2276⟩,(R Z3260 u128 128)⟩,⟨⟨(R Z749 u16 16),Z4548,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u91 Z1592 91),Z6018,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2562 u52 52),(R Z7264 u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3859,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z982 91),(R Z4816 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1889 101),(R Z6529 u128 128),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u56 Z2813 56),Z7739,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z4132 u22 22),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1344,Z5125,Z1344,Z1344⟩,⟨(R u46 Z2134 46),(R Z6763 u128 128),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3052⟩,⟨⟨(R (R Z590 u16 16) u44 44),Z4396,(R (R Z590 u16 16) u44 44),(R (R Z590 u16 16) u44 44)⟩,⟨(R Z1498 u85 85),Z5670,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R u46 Z2348 46),(R Z7127 u128 128),(R u46 Z2348 46),(R u46 Z2348 46)⟩,(R u56 Z3279 56)⟩,⟨⟨Z770,Z4604,Z770,Z770⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6136,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨Z2584,Z7348,Z2584,Z2584⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z3986 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u21 Z1057 21),(R Z4852 u8 8),(R u21 Z1057 21),(R u21 Z1057 21)⟩,⟨(R u101 Z1934 101),Z6590,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u56 Z2873 56),Z7788,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z4184,(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u27 Z1374 27),Z5190,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2198 108),Z6830,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z3138 121)⟩,⟨⟨Z621,Z4448,Z621,Z621⟩,⟨Z1527,Z5737,Z1527,Z1527⟩,⟨Z2418,Z7164,Z2418,Z2418⟩,Z3352⟩,⟨⟨(R u80 Z821 80),Z4668,(R u80 Z821 80),(R u80 Z821 80)⟩,⟨Z1763,Z6198,Z1763,Z1763⟩,⟨(R u116 Z2675 116),(R Z7376 u128 128),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4028 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u24 Z1154 24),(R Z4901 u8 8),(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1987 101),Z6624,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z471,Z4260,Z471,Z471⟩,⟨(R u27 Z1395 27),(R Z5421 u22 22),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u108 Z2259 108),(R Z6855 u128 128),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3202⟩,⟨⟨(R u46 Z678 46),Z4512,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1545,Z5862,Z1545,Z1545⟩,⟨(R u108 Z2466 108),Z7238,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3417⟩,⟨⟨Z883,Z4728,Z883,Z883⟩,⟨Z1819,Z6258,Z1819,Z1819⟩,⟨(R u37 Z2703 37),Z7541,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3724⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3791,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z933,(R Z4789 u8 8),Z933,Z933⟩,⟨(R u108 Z1859 108),(R Z6398 u128 128),(R u108 Z1859 108),(R u108 Z1859 108)⟩,⟨Z2796,Z7709,Z2796,Z2796⟩⟩,⟨⟨Z191,Z4088,Z191,Z191⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5091 u22 22),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u57 Z2067 57),Z6740,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u27 Z522 27),(R Z4344 u22 22),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1450,(R Z5507 u22 22),Z1450,Z1450⟩,⟨(R u46 (R u37 Z2285 37) 46),(R Z7067 u128 128),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3267⟩,⟨⟨(R u80 Z754 80),Z4556,(R u80 Z754 80),(R u80 Z754 80)⟩,⟨Z1603,Z6023,Z1603,Z1603⟩,⟨(R u116 Z2568 116),(R Z7271 u128 128),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3525⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3866,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z995 24),(R Z4825 u8 8),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u101 Z1893 101),Z6534,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨Z2851,Z7746,Z2851,Z2851⟩⟩,⟨⟨Z334,Z4146,Z334,Z334⟩,⟨Z1349,Z5138,Z1349,Z1349⟩,⟨(R u108 Z2147 108),Z6771,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R u108 Z595 108),Z4412,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1503,Z5714,Z1503,Z1503⟩,⟨(R u46 (R Z2354 u38 38) 46),Z7134,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3283⟩,⟨⟨(R u80 Z807 80),Z4618,(R u80 Z807 80),(R u80 Z807 80)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6140,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2592,Z7354,Z2592,Z2592⟩,Z3616⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z3992 u8 8) u22 22),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u22 22),(R Z4861 u8 8),(R (R u21 (R Z1066 u5 5) 21) u22 22),(R (R u21 (R Z1066 u5 5) 21) u22 22)⟩,⟨(R u37 Z1959 37),(R Z6598 u128 128),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u57 Z2916 57),(R Z7795 u128 128),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u1 Z417 1),Z4210,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨(R u91 Z1380 91),Z5258,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2205 108),Z6837,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3149 121)⟩,⟨⟨(R Z642 u5 5),Z4466,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1531,Z5750,Z1531,Z1531⟩,⟨Z2429,(R Z7171 u128 128),Z2429,Z2429⟩,Z3373⟩,⟨⟨(R u80 Z825 80),Z4682,(R u80 Z825 80),(R u80 Z825 80)⟩,⟨Z1774,Z6204,Z1774,Z1774⟩,⟨(R u116 Z2683 116),Z7514,(R u116 Z2683 116),(R u116 Z2683 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4040 u8 8),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1193,Z4914,Z1193,Z1193⟩,⟨(R u101 Z1997 101),(R Z6628 u128 128),(R u101 Z1997 101),(R u101 Z1997 101)⟩,Z2946⟩,⟨⟨Z481,Z4280,Z481,Z481⟩,⟨(R u27 Z1400 27),(R Z5442 u22 22),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2263 108),(R Z6862 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R u6 Z688 6),Z4520,(R u6 Z688 6),(R u6 Z688 6)⟩,⟨Z1549,Z5922,Z1549,Z1549⟩,⟨(R u57 Z2490 57),Z7245,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3436⟩,⟨⟨(R Z904 u22 22),(R Z4744 u8 8),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R (R Z1843 u44 44) u52 52),Z6282,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u37 Z2712 37),Z7559,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3749⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3762,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z910,(R Z4759 u8 8),Z910,Z910⟩,⟨Z1848,Z6362,Z1848,Z1848⟩,⟨(R u101 Z2729 101),Z7688,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R Z163 u8 8),Z4052,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1198 u85 85) u88 88),Z5002,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨Z2011,Z6684,Z2011,Z2011⟩,(R u57 Z2953 57)⟩,⟨⟨Z504,Z4306,Z504,Z504⟩,⟨(R u91 Z1421 91),(R Z5461 u22 22),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2269 108),(R Z6882 u128 128),(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3234⟩,⟨⟨(R u80 Z700 80),Z4530,(R u80 Z700 80),(R u80 Z700 80)⟩,⟨(R u27 Z1570 27),Z5992,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2537,Z7254,Z2537,Z2537⟩,Z3446⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3833,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u27 Z954 27),(R (R Z4803 u8 8) u22 22),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6501,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,⟨(R Z2802 u120 120),(R Z7726 u128 128),(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),Z4110,(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z269 u5 5) 6) u8 8) u38 38)⟩,⟨Z1307,(R Z5100 u22 22),Z1307,Z1307⟩,⟨(R u121 Z2100 121),Z6748,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨(R u91 Z557 91),(R Z4366 u22 22),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1470,Z5601,Z1470,Z1470⟩,⟨(R u101 Z2320 101),Z7093,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R u56 Z3272 56)⟩,⟨⟨(R u80 Z760 80),Z4586,(R u80 Z760 80),(R u80 Z760 80)⟩,⟨(R Z1629 u16 16),Z6105,(R Z1629 u16 16),(R Z1629 u16 16)⟩,⟨Z2577,Z7311,Z2577,Z2577⟩,Z3570⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3881,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u116 Z1025 116),(R Z4836 u8 8),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1898 101),Z6562,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R Z2857 u120 120),Z7766,(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z349,Z4156,Z349,Z349⟩,⟨Z1354,Z5155,Z1354,Z1354⟩,⟨Z2163,Z6796,Z2163,Z2163⟩,Z3105⟩,⟨⟨(R u108 (R u80 Z604 80) 108),Z4426,(R u108 (R u80 Z604 80) 108),(R u108 (R u80 Z604 80) 108)⟩,⟨Z1512,Z5725,Z1512,Z1512⟩,⟨Z2392,Z7142,Z2392,Z2392⟩,Z3323⟩,⟨⟨(R u80 Z814 80),Z4644,(R u80 Z814 80),(R u80 Z814 80)⟩,⟨(R Z1735 u38 38),(R Z6166 u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u116 Z2623 116),Z7365,(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4874 u8 8),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z6617,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2932 121),Z7815,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u65 Z441 65),Z4228,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1385 91),Z5401,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2252 108),Z6845,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3170 46)⟩,⟨⟨Z666,Z4484,Z666,Z666⟩,⟨Z1538,Z5816,Z1538,Z1538⟩,⟨Z2434,Z7180,Z2434,Z2434⟩,Z3382⟩,⟨⟨Z830,Z4700,Z830,Z830⟩,⟨Z1791,Z6228,Z1791,Z1791⟩,⟨(R (R u116 Z2694 116) u120 120),Z7526,(R (R u116 Z2694 116) u120 120),(R (R u116 Z2694 116) u120 120)⟩,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3776,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z921,(R Z4766 u8 8),Z921,Z921⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6369,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,⟨(R u101 Z2740 101),Z7695,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z174,Z4068,Z174,Z174⟩,⟨(R u56 (R u24 Z1210 24) 56),Z5072,(R u56 (R u24 Z1210 24) 56),(R u56 (R u24 Z1210 24) 56)⟩,⟨(R Z2058 u120 120),(R Z6706 u128 128),(R Z2058 u120 120),(R Z2058 u120 120)⟩,(R u121 Z2973 121)⟩,⟨⟨Z509,(R Z4314 u22 22),Z509,Z509⟩,⟨(R u91 Z1425 91),(R Z5474 u22 22),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2273 108),Z7048,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3257⟩,⟨⟨Z724,Z4542,Z724,Z724⟩,⟨(R u91 Z1586 91),Z5998,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2558,Z7260,Z2558,Z2558⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3841,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z977 91),(R (R Z4812 u8 8) u22 22),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1883 37),Z6513,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨Z2806,Z7733,Z2806,Z2806⟩⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨Z1329,Z5116,Z1329,Z1329⟩,⟨Z2117,Z6759,Z2117,Z2117⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z587 u16 16) u44 44),Z4380,(R (R Z587 u16 16) u44 44),(R (R Z587 u16 16) u44 44)⟩,⟨(R Z1494 u85 85),Z5636,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u46 Z2341 46),Z7123,(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3276⟩,⟨⟨Z765,Z4596,Z765,Z765⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6130,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2581 116),Z7343,(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z3980 u8 8),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1035 116),(R Z4847 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1903 101),Z6570,(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u56 Z2867 56),Z7773,(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z386,Z4168,Z386,Z386⟩,⟨Z1358,Z5175,Z1358,Z1358⟩,⟨(R Z2194 u44 44),Z6804,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u80 Z608 80),Z4436,(R u80 Z608 80),(R u80 Z608 80)⟩,⟨(R Z1524 u22 22),Z5733,(R Z1524 u22 22),(R Z1524 u22 22)⟩,⟨Z2411,Z7149,Z2411,Z2411⟩,Z3339⟩,⟨⟨(R u80 Z818 80),Z4662,(R u80 Z818 80),(R u80 Z818 80)⟩,⟨Z1760,Z6178,Z1760,Z1760⟩,⟨(R u116 Z2630 116),Z7372,(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4020 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 (R u21 Z1150 21) 24),(R Z4887 u8 8),(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z1974 37),Z6621,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u121 Z2937 121),(R Z7847 u128 128),(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z459,Z4250,Z459,Z459⟩,⟨(R u91 Z1391 91),Z5417,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2256 108),Z6851,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u46 Z3178 46)⟩,⟨⟨Z671,Z4504,Z671,Z671⟩,⟨Z1542,Z5852,Z1542,Z1542⟩,⟨Z2443,Z7207,Z2443,Z2443⟩,Z3390⟩,⟨⟨(R u65 Z859 65),Z4722,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1815,Z6237,Z1815,Z1815⟩,⟨(R (R u116 Z2698 116) u120 120),Z7531,(R (R u116 Z2698 116) u120 120),(R (R u116 Z2698 116) u120 120)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3784,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z930,(R (R Z4784 u8 8) u22 22),Z930,Z930⟩,⟨(R u116 Z1856 116),Z6383,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨(R u56 Z2764 56),Z7702,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z188,Z4080,Z188,Z188⟩,⟨(R u57 (R u27 Z1258 27) 57),Z5085,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R Z2062 u120 120),Z6732,(R Z2062 u120 120),(R Z2062 u120 120)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z515 27),(R Z4328 u22 22),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1429 91),(R Z5492 u22 22),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),Z7059,(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u80 Z751 80),Z4550,(R u80 Z751 80),(R u80 Z751 80)⟩,⟨(R u91 Z1596 91),Z6020,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2563 u52 52),Z7267,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3861,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z985,(R Z4819 u8 8),Z985,Z985⟩,⟨(R u101 Z1890 101),(R Z6530 u128 128),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 Z2815 56),(R Z7740 u128 128),(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4136,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1345,Z5127,Z1345,Z1345⟩,⟨(R u46 Z2135 46),Z6765,(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R (R Z591 u16 16) u44 44),Z4400,(R (R Z591 u16 16) u44 44),(R (R Z591 u16 16) u44 44)⟩,⟨(R Z1499 u85 85),Z5691,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z7128,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3280⟩,⟨⟨Z776,Z4610,Z776,Z776⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6137,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨Z2585,Z7350,Z2585,Z2585⟩,Z3602⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z3988 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1060 21),(R Z4856 u8 8),(R u21 Z1060 21),(R u21 Z1060 21)⟩,⟨(R u101 Z1937 101),Z6593,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u56 (R u24 Z2874 24) 56),Z7789,(R u56 (R u24 Z2874 24) 56),(R u56 (R u24 Z2874 24) 56)⟩⟩,⟨⟨Z406,Z4186,Z406,Z406⟩,⟨(R u27 Z1377 27),Z5191,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2200 108),Z6831,(R u108 Z2200 108),(R u108 Z2200 108)⟩,(R u121 Z3142 121)⟩,⟨⟨Z628,Z4450,Z628,Z628⟩,⟨Z1528,Z5741,Z1528,Z1528⟩,⟨Z2420,Z7165,Z2420,Z2420⟩,Z3353⟩,⟨⟨(R u80 Z822 80),Z4670,(R u80 Z822 80),(R u80 Z822 80)⟩,⟨Z1765,Z6201,Z1765,Z1765⟩,⟨(R u116 Z2677 116),Z7390,(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4030 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u24 Z1158 24),(R Z4902 u8 8),(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1988 101),(R Z6625 u128 128),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z472,Z4264,Z472,Z472⟩,⟨(R u27 Z1397 27),(R Z5431 u22 22),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2260 108),Z6858,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R u6 Z679 6),Z4514,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨Z1546,Z5872,Z1546,Z1546⟩,⟨(R u108 (R u80 Z2468 80) 108),Z7239,(R u108 (R u80 Z2468 80) 108),(R u108 (R u80 Z2468 80) 108)⟩,Z3432⟩,⟨⟨Z887,Z4732,Z887,Z887⟩,⟨Z1822,Z6261,Z1822,Z1822⟩,⟨(R u37 Z2706 37),Z7543,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3742⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3792,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z934,(R (R Z4799 u8 8) u22 22),Z934,Z934⟩,⟨(R u116 Z1860 116),(R Z6400 u128 128),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2797,Z7710,Z2797,Z2797⟩⟩,⟨⟨Z192,Z4090,Z192,Z192⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5092 u22 22),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u57 Z2070 57),Z6743,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u27 Z531 27),(R Z4348 u22 22),(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1451,(R Z5508 u22 22),Z1451,Z1451⟩,⟨(R u37 Z2291 37),Z7085,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3268⟩,⟨⟨(R u80 Z755 80),Z4564,(R u80 Z755 80),(R u80 Z755 80)⟩,⟨Z1606,(R Z6026 u128 128),Z1606,Z1606⟩,⟨(R u116 Z2570 116),Z7285,(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3868,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u24 Z1000 24),(R Z4826 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u101 Z1894 101),Z6538,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R Z2853 u120 120),(R Z7747 u128 128),(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨Z335,Z4148,Z335,Z335⟩,⟨Z1350,Z5141,Z1350,Z1350⟩,⟨Z2152,Z6776,Z2152,Z2152⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨(R u80 Z596 80),Z4416,(R u80 Z596 80),(R u80 Z596 80)⟩,⟨Z1504,Z5715,Z1504,Z1504⟩,⟨(R u46 (R Z2355 u38 38) 46),Z7135,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,(R u56 Z3284 56)⟩,⟨⟨(R u80 Z809 80),Z4620,(R u80 Z809 80),(R u80 Z809 80)⟩,⟨Z1712,Z6149,Z1712,Z1712⟩,⟨Z2594,Z7359,Z2594,Z2594⟩,Z3620⟩⟩,⟨⟨⟨(R u1 Z90 1),(R Z3996 u8 8),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u22 22),(R Z4865 u8 8),(R (R u21 (R Z1067 u5 5) 21) u22 22),(R (R u21 (R Z1067 u5 5) 21) u22 22)⟩,⟨(R u37 Z1960 37),(R Z6599 u128 128),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u57 Z2926 57),(R Z7796 u128 128),(R u57 Z2926 57),(R u57 Z2926 57)⟩⟩,⟨⟨(R u1 Z424 1),Z4212,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R u91 Z1381 91),Z5266,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2209,(R Z6838 u128 128),Z2209,Z2209⟩,Z3155⟩,⟨⟨(R Z643 u5 5),Z4468,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1533,Z5751,Z1533,Z1533⟩,⟨Z2430,(R Z7172 u128 128),Z2430,Z2430⟩,Z3375⟩,⟨⟨(R u80 Z826 80),Z4684,(R u80 Z826 80),(R u80 Z826 80)⟩,⟨Z1786,Z6222,Z1786,Z1786⟩,⟨(R u116 Z2687 116),Z7517,(R u116 Z2687 116),(R u116 Z2687 116)⟩,Z3670⟩⟩,⟨⟨⟨Z139,(R Z4042 u8 8),Z139,Z139⟩,⟨Z1194,(R Z4965 u22 22),Z1194,Z1194⟩,⟨(R u101 Z1998 101),Z6678,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z484,Z4286,Z484,Z484⟩,⟨(R u27 Z1401 27),(R Z5443 u22 22),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2265 108),Z6875,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u46 (R u6 Z689 6) 46),Z4522,(R u46 (R u6 Z689 6) 46),(R u46 (R u6 Z689 6) 46)⟩,⟨Z1550,Z5946,Z1550,Z1550⟩,⟨(R u57 Z2493 57),(R Z7247 u128 128),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3437⟩,⟨⟨(R Z905 u22 22),(R (R Z4753 u8 8) u22 22),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R (R Z1844 u44 44) u52 52),Z6285,(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R u37 Z2714 37),(R Z7560 u128 128),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3763,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z911,(R Z4761 u8 8),Z911,Z911⟩,⟨(R u108 Z1849 108),Z6364,(R u108 Z1849 108),(R u108 Z1849 108)⟩,⟨(R u101 Z2732 101),Z7689,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z164 u8 8),Z4060,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1199 u88 88),Z5010,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R u56 Z2028 56),(R Z6688 u128 128),(R u56 Z2028 56),(R u56 Z2028 56)⟩,(R u57 Z2954 57)⟩,⟨⟨Z506,Z4308,Z506,Z506⟩,⟨(R u91 Z1422 91),(R Z5462 u22 22),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2270 108),(R Z6883 u128 128),(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3251⟩,⟨⟨Z703,Z4532,Z703,Z703⟩,⟨(R u91 Z1580 91),Z5993,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z7255,Z2541,Z2541⟩,Z3447⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3835,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z967 91),(R (R Z4806 u8 8) u22 22),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1878 37),Z6502,(R u37 Z1878 37),(R u37 Z1878 37)⟩,⟨(R Z2803 u120 120),Z7730,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),Z4112,(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38),(R (R (R (R u6 (R Z270 u5 5) 6) u8 8) u22 22) u38 38)⟩,⟨Z1318,(R Z5101 u22 22),Z1318,Z1318⟩,⟨(R u121 Z2102 121),Z6753,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨(R u91 Z558 91),(R Z4368 u22 22),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1476,Z5608,Z1476,Z1476⟩,⟨(R u101 Z2322 101),(R Z7094 u128 128),(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R u56 Z3273 56)⟩,⟨⟨Z761,Z4588,Z761,Z761⟩,⟨(R u80 Z1635 80),Z6113,(R u80 Z1635 80),(R u80 Z1635 80)⟩,⟨(R u116 Z2578 116),Z7312,(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3572⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z3974 u8 8),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1029,(R Z4838 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1899 101),(R Z6566 u128 128),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2858,(R Z7767 u128 128),Z2858,Z2858⟩⟩,⟨⟨Z350,Z4158,Z350,Z350⟩,⟨Z1355,Z5158,Z1355,Z1355⟩,⟨(R Z2168 u110 110),Z6797,(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u57 Z3110 57)⟩,⟨⟨Z605,Z4428,Z605,Z605⟩,⟨Z1513,Z5729,Z1513,Z1513⟩,⟨Z2401,Z7143,Z2401,Z2401⟩,Z3326⟩,⟨⟨(R u80 Z815 80),Z4646,(R u80 Z815 80),(R u80 Z815 80)⟩,⟨(R Z1737 u38 38),(R Z6168 u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u116 Z2624 116),Z7367,(R u116 Z2624 116),(R u116 Z2624 116)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z103 1),(R Z4012 u8 8),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R Z1147 u70 70) u88 88),(R Z4881 u8 8),(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z1971 37),Z6618,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2933 121),(R Z7816 u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u65 Z443 65),Z4242,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1387 91),Z5402,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2253 108),Z6846,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z668,Z4486,Z668,Z668⟩,⟨Z1539,Z5840,Z1539,Z1539⟩,⟨Z2435,Z7186,Z2435,Z2435⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4704,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1812,(R Z6229 u128 128),Z1812,Z1812⟩,⟨(R (R u116 Z2695 116) u120 120),Z7528,(R (R u116 Z2695 116) u120 120),(R (R u116 Z2695 116) u120 120)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3780,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z922,(R Z4767 u8 8),Z922,Z922⟩,⟨(R u108 Z1853 108),Z6370,(R u108 Z1853 108),(R u108 Z1853 108)⟩,⟨Z2753,(R Z7696 u128 128),Z2753,Z2753⟩⟩,⟨⟨Z180,Z4070,Z180,Z180⟩,⟨(R u56 (R u24 Z1219 24) 56),(R Z5073 u22 22),(R u56 (R u24 Z1219 24) 56),(R u56 (R u24 Z1219 24) 56)⟩,⟨Z2059,(R Z6708 u128 128),Z2059,Z2059⟩,(R u121 Z2974 121)⟩,⟨⟨Z510,(R Z4316 u22 22),Z510,Z510⟩,⟨(R u91 Z1426 91),(R Z5479 u22 22),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2274 108),Z7050,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R Z3258 u128 128)⟩,⟨⟨Z735,Z4544,Z735,Z735⟩,⟨(R u91 Z1590 91),Z5999,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2560,Z7262,Z2560,Z2560⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z979 91),(R Z4813 u8 8),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u37 Z1885 37),Z6515,(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u56 Z2807 56),Z7736,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z4124,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨Z1330,Z5117,Z1330,Z1330⟩,⟨(R u46 Z2122 46),Z6761,(R u46 Z2122 46),(R u46 Z2122 46)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z588 u16 16) u44 44),Z4382,(R (R Z588 u16 16) u44 44),(R (R Z588 u16 16) u44 44)⟩,⟨(R Z1495 u85 85),Z5656,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u46 Z2342 46),Z7125,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3277⟩,⟨⟨Z766,Z4598,Z766,Z766⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6133,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2582 116),Z7344,(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z3982 u8 8),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1036 u88 88),(R Z4849 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1904 101),Z6571,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u56 (R u24 Z2868 24) 56),Z7774,(R u56 (R u24 Z2868 24) 56),(R u56 (R u24 Z2868 24) 56)⟩⟩,⟨⟨(R u80 Z388 80),Z4178,(R u80 Z388 80),(R u80 Z388 80)⟩,⟨(R u27 Z1365 27),Z5176,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R Z2195 u44 44),(R Z6805 u128 128),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u108 (R u80 Z609 80) 108),Z4444,(R u108 (R u80 Z609 80) 108),(R u108 (R u80 Z609 80) 108)⟩,⟨(R Z1525 u22 22),Z5735,(R Z1525 u22 22),(R Z1525 u22 22)⟩,⟨Z2414,Z7150,Z2414,Z2414⟩,Z3341⟩,⟨⟨(R u80 Z819 80),Z4664,(R u80 Z819 80),(R u80 Z819 80)⟩,⟨Z1761,Z6194,Z1761,Z1761⟩,⟨Z2639,Z7374,Z2639,Z2639⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4022 u8 8),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 (R u21 Z1151 21) 24),(R Z4888 u8 8),(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1985 101),Z6622,(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u121 Z2939 121),(R Z7848 u128 128),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z462,Z4252,Z462,Z462⟩,⟨(R u91 Z1393 91),(R Z5418 u22 22),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2257 108),Z6853,(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3180⟩,⟨⟨(R u6 Z676 6),Z4508,(R u6 Z676 6),(R u6 Z676 6)⟩,⟨Z1543,Z5860,Z1543,Z1543⟩,⟨(R u46 Z2449 46),Z7213,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3401⟩,⟨⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1817,Z6238,Z1817,Z1817⟩,⟨(R (R u116 Z2699 116) u120 120),Z7536,(R (R u116 Z2699 116) u120 120),(R (R u116 Z2699 116) u120 120)⟩,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z931,(R Z4785 u8 8),Z931,Z931⟩,⟨Z1857,Z6390,Z1857,Z1857⟩,⟨(R (R Z2778 u22 22) u38 38),(R Z7704 u128 128),(R (R Z2778 u22 22) u38 38),(R (R Z2778 u22 22) u38 38)⟩⟩,⟨⟨Z189,Z4082,Z189,Z189⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5086,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R Z2063 u120 120),Z6734,(R Z2063 u120 120),(R Z2063 u120 120)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u27 Z518 27),(R Z4336 u22 22),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1446,(R Z5493 u22 22),Z1446,Z1446⟩,⟨(R u46 (R u37 Z2281 37) 46),Z7060,(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3265⟩,⟨⟨(R u80 Z752 80),Z4552,(R u80 Z752 80),(R u80 Z752 80)⟩,⟨(R u91 Z1597 91),Z6021,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2564 u52 52),Z7269,(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3519⟩⟩,⟨⟨⟨Z35,Z3863,Z35,Z35⟩,⟨Z989,(R Z4820 u8 8),Z989,Z989⟩,⟨(R u101 Z1891 101),(R Z6531 u128 128),(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2819,Z7743,Z2819,Z2819⟩⟩,⟨⟨(R Z326 u5 5),Z4140,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1347,Z5128,Z1347,Z1347⟩,⟨(R Z2141 u44 44),Z6769,(R Z2141 u44 44),(R Z2141 u44 44)⟩,(R Z3074 u52 52)⟩,⟨⟨(R u80 Z592 80),Z4402,(R u80 Z592 80),(R u80 Z592 80)⟩,⟨Z1500,Z5708,Z1500,Z1500⟩,⟨(R u46 (R Z2351 u38 38) 46),Z7129,(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,(R u56 Z3281 56)⟩,⟨⟨(R u80 Z804 80),Z4612,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6138,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2586,(R Z7352 u128 128),Z2586,Z2586⟩,Z3603⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z3990 u8 8) u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R Z4857 u8 8),(R (R u21 (R Z1063 u5 5) 21) u22 22),(R (R u21 (R Z1063 u5 5) 21) u22 22)⟩,⟨(R (R Z1957 u70 70) u110 110),Z6594,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R u56 (R u24 Z2875 24) 56),(R Z7790 u128 128),(R u56 (R u24 Z2875 24) 56),(R u56 (R u24 Z2875 24) 56)⟩⟩,⟨⟨(R u1 Z411 1),Z4188,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1378 91),Z5192,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2201 108),Z6834,(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3143 121)⟩,⟨⟨Z630,Z4460,Z630,Z630⟩,⟨Z1529,Z5744,Z1529,Z1529⟩,⟨Z2424,(R Z7166 u128 128),Z2424,Z2424⟩,Z3359⟩,⟨⟨(R u80 Z823 80),Z4672,(R u80 Z823 80),(R u80 Z823 80)⟩,⟨Z1771,Z6202,Z1771,Z1771⟩,⟨(R u116 Z2681 116),Z7395,(R u116 Z2681 116),(R u116 Z2681 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4032 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1162 21),(R Z4906 u22 22),(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u101 Z1995 101),(R Z6626 u128 128),(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z475,Z4270,Z475,Z475⟩,⟨(R u27 Z1398 27),(R Z5432 u22 22),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2261 108),Z6860,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u46 (R u6 Z680 6) 46),Z4516,(R u46 (R u6 Z680 6) 46),(R u46 (R u6 Z680 6) 46)⟩,⟨Z1547,Z5882,Z1547,Z1547⟩,⟨(R u80 Z2470 80),Z7240,(R u80 Z2470 80),(R u80 Z2470 80)⟩,Z3433⟩,⟨⟨Z892,(R Z4740 u8 8),Z892,Z892⟩,⟨Z1825,Z6262,Z1825,Z1825⟩,⟨(R u37 Z2708 37),Z7544,(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3743⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3816,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z935,(R (R Z4800 u8 8) u22 22),Z935,Z935⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6494,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,⟨Z2799,(R Z7711 u128 128),Z2799,Z2799⟩⟩,⟨⟨Z193,Z4098,Z193,Z193⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5093 u22 22),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨Z2086,Z6745,Z2086,Z2086⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z550 91),(R Z4358 u22 22),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1455 21),Z5588,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R u101 Z2313 101),Z7087,(R u101 Z2313 101),(R u101 Z2313 101)⟩,(R u56 Z3269 56)⟩,⟨⟨(R u80 Z757 80),Z4578,(R u80 Z757 80),(R u80 Z757 80)⟩,⟨(R u24 Z1608 24),(R Z6028 u128 128),(R u24 Z1608 24),(R u24 Z1608 24)⟩,⟨(R u116 Z2571 116),(R Z7286 u128 128),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3874,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u24 Z1001 24),(R Z4827 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u101 Z1895 101),Z6540,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨(R Z2854 u120 120),Z7760,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨Z343,Z4150,Z343,Z343⟩,⟨Z1351,Z5146,Z1351,Z1351⟩,⟨(R u108 Z2157 108),Z6777,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u116 Z3093 116)⟩,⟨⟨(R u108 (R u80 Z598 80) 108),Z4418,(R u108 (R u80 Z598 80) 108),(R u108 (R u80 Z598 80) 108)⟩,⟨Z1506,Z5718,Z1506,Z1506⟩,⟨Z2382,(R Z7136 u128 128),Z2382,Z2382⟩,Z3317⟩,⟨⟨(R u80 Z811 80),Z4624,(R u80 Z811 80),(R u80 Z811 80)⟩,⟨Z1726,Z6158,Z1726,Z1726⟩,⟨(R Z2616 u52 52),Z7360,(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3632⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4000 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1139,(R Z4866 u8 8),Z1139,Z1139⟩,⟨(R u37 Z1961 37),(R Z6600 u128 128),(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u57 Z2929 57),Z7809,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z429,Z4216,Z429,Z429⟩,⟨(R u91 Z1382 91),(R Z5325 u22 22),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2222,Z6839,Z2222,Z2222⟩,Z3158⟩,⟨⟨(R Z644 u5 5),Z4470,(R Z644 u5 5),(R Z644 u5 5)⟩,⟨Z1535,Z5752,Z1535,Z1535⟩,⟨Z2431,Z7177,Z2431,Z2431⟩,Z3376⟩,⟨⟨(R u80 Z827 80),Z4688,(R u80 Z827 80),(R u80 Z827 80)⟩,⟨Z1787,Z6224,Z1787,Z1787⟩,⟨(R u116 Z2688 116),(R Z7521 u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3689⟩⟩,⟨⟨⟨Z141,(R Z4044 u8 8),Z141,Z141⟩,⟨(R (R Z1195 u85 85) u88 88),Z4984,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R u101 Z1999 101),Z6681,(R u101 Z1999 101),(R u101 Z1999 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z491,Z4288,Z491,Z491⟩,⟨(R u27 Z1402 27),(R Z5452 u22 22),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2266 108),Z6876,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R u46 Z690 46),Z4524,(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1553,Z5957,Z1553,Z1553⟩,⟨(R u57 Z2497 57),Z7248,(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3439⟩,⟨⟨(R Z906 u22 22),(R Z4754 u8 8),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1845,(R Z6289 u128 128),Z1845,Z1845⟩,⟨(R u37 (R u21 Z2716 21) 37),Z7564,(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3754⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29730 ok29730)
