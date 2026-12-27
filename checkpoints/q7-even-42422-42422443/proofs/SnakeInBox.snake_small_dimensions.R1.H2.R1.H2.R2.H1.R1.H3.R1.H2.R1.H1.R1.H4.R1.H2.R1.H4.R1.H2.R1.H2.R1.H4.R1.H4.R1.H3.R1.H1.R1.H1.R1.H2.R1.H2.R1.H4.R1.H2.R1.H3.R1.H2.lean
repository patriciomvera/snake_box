import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1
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
private def s16974 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7674692301558441803812) (lf 155653) (lf 155653)) (lf 68723570810909) (lf 3309867) (lf 846775145632071692)) (node (lf 10404224882845128286226) (lf 14832738445) (lf 3482023) (lf 107759522054195)) (node (lf 53330676293663) (lf 1974501) (lf 98965710962740) (lf 738667307118739468)) (node (lf 1369155863667154984) (lf 16980549853) (lf 810740299956912168) (lf 990899676335603726))) (node (node (node (lf 4630814725) (lf 7674728343549600366652) (lf 4630814725) (lf 4630814725)) (lf 4228341791) (lf 3375425) (lf 806229005626982420)) (node (lf 51129237069845) (lf 1810643) (lf 3416479) (lf 990868890009567240)) (node (lf 10773348927598900822020) (lf 1974385) (lf 1144052853481914492) (lf 7674566187574735667212)) (node (lf 1532083) (lf 3195139) (lf 9372080988917983051816) (lf 6936768486617095995412))) (node (node (lf 148439304486927) (lf 12953575601) (lf 3195211) (lf 990890334647713818)) (node (lf 121506840682651) (lf 1794259) (lf 783712106733486108) (lf 792718200033984520)) (node (lf 163831125229602) (lf 8121131061) (lf 1135001674567352348) (lf 936825695689637900)) (node (lf 1564857) (lf 3293453) (lf 1080959575597514798) (lf 7674584209669826576410))) (node (node (lf 1220629) (lf 15302492357) (lf 3375457) (lf 98417297440804)) (node (lf 8117288054694580748428) (lf 2080926) (lf 98967590404148) (lf 882802288551657480)) (node (lf 61026184060943) (lf 17114833147) (lf 810742502201393192) (lf 990879885126008846)) (node (lf 4228341787) (lf 3244315) (lf 98416625664008) (lf 738678307201253408)))) (node (node (node (node (lf 548883) (lf 8117504231320823922724) (lf 548883) (lf 548883)) (lf 139100906021037) (lf 3309873) (lf 76973196337164)) (node (lf 102815008792731) (lf 7449731087) (lf 3473779) (lf 114356591919155)) (node (lf 1297089473536073756) (lf 16107995304) (lf 102264245846074) (lf 990868890009583628)) (node (lf 106114751766673) (lf 14093884496544902529086) (lf 837761896110571560) (lf 120953661784078))) (node (node (node (lf 147336437276676) (lf 8117504248913009967172) (lf 147336437276676) (lf 147336437276676)) (lf 12953575583) (lf 3522881) (lf 846775146168942612)) (node (lf 33537319477269) (lf 1810581) (lf 3383707) (lf 90162369511432)) (node (lf 125356406571173) (lf 7583965233) (lf 6641584557038233780252) (lf 738667312084975628)) (node (lf 93091568025198314593337380) (lf 3326211) (lf 864790096044884020) (lf 7674692292762348781588))) (node (node (lf 97317584773261) (lf 12953559201) (lf 3342667) (lf 846775146974248992)) (node (lf 103914386186381) (lf 68725987057755) (lf 85771571429404) (lf 990876586591076360)) (node (lf 103915728511141) (lf 2072821) (lf 9297942725255005323292) (lf 882786895388639246)) (node (lf 3825639465) (lf 3244303) (lf 864790090944610356) (lf 7674638252865355120666))) (node (node (lf 1243022085866012676) (lf 647235) (lf 3539297) (lf 990890336124108848)) (node (lf 18144022454295) (lf 193520556703776) (lf 125355869470820) (lf 882808885621522440)) (node (lf 12752126127) (lf 17114816747) (lf 94569275260968) (lf 990882084149297166)) (node (lf 1126004373065261234) (lf 3359007) (lf 103366105989128) (lf 8117360113933724549152)))) (node (node (node (node (lf 1409359877) (lf 8117414165925346115632) (lf 1409359877) (lf 1409359877)) (lf 7084401006900703232156) (lf 3408183) (lf 98417028366350)) (node (lf 119859250970779) (lf 1513262256791076936) (lf 3408249) (lf 76966753566728)) (node (lf 864779649745649808) (lf 24428642416) (lf 105562780926016) (lf 7674512144379207122956)) (node (lf 8855301943827497287824) (lf 17114833137) (lf 864783492264230952) (lf 693635713857699860))) (node (node (lf 95118293082253) (lf 1581121) (lf 3227973) (lf 81371242848276)) (node (lf 51131384602653) (lf 14832672917) (lf 810733699330375708) (lf 114354578112520)) (node (lf 22542605918217) (lf 16174948529) (lf 756690507358601244) (lf 8117360102938608271372)) (node (lf 6936804533563976614036) (lf 3211529) (lf 864793394579767354) (lf 990873289264693268))) (node (node (lf 96767761850508) (lf 7121298999747529801888) (lf 3260753) (lf 87968312614944)) (node (lf 103914654638229) (lf 1567305453124927516) (lf 86871083057182) (lf 936836688792256520)) (node (lf 103365905588388) (lf 991351) (lf 1134992876326420508) (lf 720660604922314766)) (node (lf 8120639529) (lf 3178773) (lf 1135009369000837178) (lf 7674728324857902694426))) (node (node (lf 1286293) (lf 1794253) (lf 3244397) (lf 936852081955274803)) (node (lf 10551816850933027094542) (lf 1876069) (lf 837765197866680366) (lf 936856480001851400)) (node (lf 1450033) (lf 2072701) (lf 6862972514117985091624) (lf 936845484885409806)) (node (lf 35738222026805) (lf 3178789) (lf 7382392840) (lf 7674728328156437577760)))) (node (node (node (node (lf 2483134469) (lf 882802291370393648) (lf 2483134469) (lf 2483134469)) (lf 4362592315) (lf 3440955) (lf 107764152565774)) (node (lf 33537319477275) (lf 16107839692) (lf 3187075) (lf 792710503452475400)) (node (lf 1351717) (lf 1648386740367253550) (lf 138548129792096) (lf 7674539165976971395084)) (node (lf 483379) (lf 17047716032) (lf 92367030583336) (lf 7231862348601457147924))) (node (node (lf 112161729937549) (lf 11806208975238779568160) (lf 3424585) (lf 806241100657721370)) (node (lf 51131384569869) (lf 8255152219) (lf 1080959575597277230) (lf 882786895388639240)) (node (lf 11879653541) (lf 2056371) (lf 810742501396086812) (lf 7674728317161321299980)) (node (lf 466967) (lf 3178765) (lf 138550008840264) (lf 7231844337501482516506))) (node (node (lf 114361021759633) (lf 1613893) (lf 3244381) (lf 882803944261713956)) (node (lf 121508719763613) (lf 1135028616763637916) (lf 92368641196072) (lf 936838887815544840)) (node (lf 846773498580074636) (lf 206716307161144) (lf 837764099294576670) (lf 738678302235164686)) (node (lf 1581241) (lf 3293461) (lf 114361222750288) (lf 936833392271032346))) (node (node (lf 1515681) (lf 14832771277) (lf 3162479) (lf 103361475477555)) (node (lf 12819095707) (lf 16443547845) (lf 95667176276014) (lf 114356591919112)) (node (lf 62126769446953) (lf 8389369917) (lf 9297942731852075089960) (lf 936852081955274766)) (node (lf 68723570860085) (lf 3162411) (lf 806225706555179020) (lf 990879886334459936))))) (node (node (node (node (node (lf 286725) (lf 7674728330355460833316) (lf 286725) (lf 286725)) (lf 11658630518499585720348) (lf 3326251) (lf 882803942651101196)) (node (lf 10404368998033204142098) (lf 990906280989720716) (lf 3359091) (lf 107764152909892)) (node (lf 53330676293661) (lf 1876137) (lf 1080962876280012852) (lf 792710503452491788)) (node (lf 97318524526737) (lf 16980353213) (lf 9297969753449839362088) (lf 107759522054158))) (node (node (node (lf 145138219294724) (lf 882808888440160316) (lf 145138219294724) (lf 145138219294724)) (lf 8523341883) (lf 3408193) (lf 806232304161914900)) (node (lf 51129237069837) (lf 1728709) (lf 3441021) (lf 76973196017672)) (node (lf 98967590600869) (lf 7584211025) (lf 774706007795548188) (lf 720652913575460876)) (node (lf 1482805) (lf 3227907) (lf 864786797510000686) (lf 7231916391796985692180))) (node (node (lf 148439304617999) (lf 12953575585) (lf 3244363) (lf 84669777731610)) (node (lf 86322065875085) (lf 2056411) (lf 810733704497758236) (lf 846761396367736840)) (node (lf 19998818338) (lf 8389566565) (lf 6862972507520915324956) (lf 990868891218182156)) (node (lf 1564851) (lf 3326221) (lf 1080959576134516782) (lf 8117306067439661121562))) (node (node (lf 10182836931262867980292) (lf 44535120437257) (lf 3440993) (lf 846775148047990832)) (node (lf 8117414157133615939732) (lf 17047437470) (lf 102266125287482) (lf 936845484885409800)) (node (lf 7449468943) (lf 16980599019) (lf 837764099965665320) (lf 87968312459278)) (node (lf 8254873627) (lf 3277083) (lf 98417028366344) (lf 6936768493214165762080)))) (node (node (node (node (lf 548899) (lf 936838889829171236) (lf 548899) (lf 548899)) (lf 106115557073053) (lf 3326257) (lf 98415686828044)) (node (lf 119857371906203) (lf 1712209) (lf 3506547) (lf 114361222676560)) (node (lf 88521357631633) (lf 2048235) (lf 1135009370343440442) (lf 76973196034060)) (node (lf 106114751733905) (lf 1720444884832141374) (lf 837761897721184296) (lf 5903651739295679725588))) (node (node (node (lf 17985282052) (lf 936856482015215684) (lf 17985282052) (lf 17985282052)) (lf 12819325087) (lf 3547567) (lf 882803943187972116)) (node (lf 51129505521685) (lf 2007237) (lf 3408255) (lf 96760244584456)) (node (lf 1026919682631073957) (lf 1974481) (lf 6862945485923151052828) (lf 6936768482219049484300)) (node (lf 93091568025198314593337364) (lf 3547567) (lf 98967590207540) (lf 8117450179329202356244))) (node (node (lf 114909770817677) (lf 12953526449) (lf 3178833) (lf 882803943993278496)) (node (lf 121506572230797) (lf 53332555816989) (lf 85771571626012) (lf 84669777526792)) (node (lf 97318390243469) (lf 16980549813) (lf 9297969746852769595420) (lf 936830091722391566)) (node (lf 8120639541) (lf 3260687) (lf 1135006070465953844) (lf 8117360110635189665818))) (node (node (lf 10182836931262867980292) (lf 745551) (lf 3228003) (lf 96764405637168)) (node (lf 18144022454287) (lf 1585320401323032608) (lf 131952939237488) (lf 936852081955274760)) (node (lf 1441967) (lf 17114816731) (lf 1135001675372658728) (lf 90167335747598)) (node (lf 1126003273486450842) (lf 3178785) (lf 107764152565768) (lf 792721502729797664)))) (node (node (node (node (lf 2483101701) (lf 846773494351364144) (lf 2483101701) (lf 2483101701)) (lf 9298023808194401697948) (lf 3522871) (lf 98417296834574)) (node (lf 1286173) (lf 1513271052884099144) (lf 3424633) (lf 666609712007053320)) (node (lf 303139) (lf 24428642404) (lf 1135012668878323776) (lf 666609718046916620)) (node (lf 8855301943827363070096) (lf 17114833089) (lf 864783495485456424) (lf 7231844334202947633172))) (node (node (lf 112710479126669) (lf 35738221944865) (lf 3260741) (lf 98416223698964)) (node (lf 33537050976269) (lf 1098999269451923604) (lf 864783491928686632) (lf 120952453185544)) (node (lf 26940786647049) (lf 111830139851395718072385586) (lf 9297915703657241051164) (lf 792710507613519884)) (node (lf 9002857885867424759956) (lf 3227913) (lf 1135009372222488634) (lf 6051252716781923729434))) (node (node (lf 114359947894924) (lf 565315) (lf 3293521) (lf 98417029005344)) (node (lf 121506840682645) (lf 12839492374438441861148) (lf 783718703803252776) (lf 990879885126008840)) (node (lf 96768634421388) (lf 1040503) (lf 6641584558137745408030) (lf 882790193923571726)) (node (lf 12953526453) (lf 3195157) (lf 1135009369001033786) (lf 8117450182627737239578))) (node (node (lf 1482901) (lf 1925339) (lf 3260781) (lf 936852088599216188)) (node (lf 105014166282395) (lf 6778806341) (lf 864786795630952494) (lf 990899676335603720)) (node (lf 35737416622121) (lf 8389615709) (lf 7084333443002902364200) (lf 990888681219162126)) (node (lf 35738222026781) (lf 3227941) (lf 12013387784) (lf 8117450185926272122912)))) (node (node (node (node (lf 4630618117) (lf 8117504237917893689392) (lf 4630618117) (lf 4630618117)) (lf 4362592303) (lf 3277117) (lf 114361222430734)) (node (lf 51129505521691) (lf 14027423888) (lf 3219847) (lf 846753699786227720)) (node (lf 55528894308389) (lf 1648379043718479918) (lf 131951059992688) (lf 693631315811188748)) (node (lf 417827) (lf 17047617728) (lf 1134999473396383784) (lf 7674584206371291693076))) (node (node (lf 112161730035853) (lf 11806208975238779502624) (lf 3457353) (lf 846775146571595802)) (node (lf 88521223397525) (lf 6241869851) (lf 105561169879104) (lf 936830091722391560)) (node (lf 12416524453) (lf 1728691) (lf 837764099160358940) (lf 8117450174931155845132)) (node (lf 516119) (lf 3195149) (lf 138550008840288) (lf 7674566195271317061658))) (node (node (lf 1543675923) (lf 1459205866317692932) (lf 3277149) (lf 936847139790258212)) (node (lf 103914386137229) (lf 2080986) (lf 1080956279210246184) (lf 990882084149297160)) (node (lf 1433647) (lf 8523849851) (lf 1135001674701570078) (lf 792721498568917006)) (node (lf 1515689) (lf 3326229) (lf 98415686025224) (lf 990876587799576602))) (node (node (lf 12349341844) (lf 14027432077) (lf 3211631) (lf 103366106398780)) (node (lf 104464343359642) (lf 16443547813) (lf 1135002773273673774) (lf 120953661784072)) (node (lf 11216124835161333678120) (lf 14020088513050675216444) (lf 6862999535715749363752) (lf 990895278289027086)) (node (lf 68723570860061) (lf 3195179) (lf 806229005090111500) (lf 7674638258362913259556))))) (node (node (node (node (node (lf 548869) (lf 8117450188125295378468) (lf 548869) (lf 548869)) (lf 11658900736126696767516) (lf 3178801) (lf 936847138179645452)) (node (lf 10404369013426501156891) (lf 7449747535) (lf 3391859) (lf 107760126378052)) (node (lf 1297071879269629980) (lf 1974441) (lf 1135006071808557108) (lf 882782497342078988)) (node (lf 97318524493969) (lf 1139548161054572732) (lf 9371756729744811786280) (lf 990906273405468686))) (node (node (node (lf 145140366778372) (lf 8117504244514963456060) (lf 145140366778372) (lf 145140366778372)) (lf 8523341871) (lf 3440961) (lf 806234503185203220)) (node (lf 51131384569883) (lf 1728661) (lf 3539325) (lf 84664140283912)) (node (lf 125355869667493) (lf 7584210993) (lf 9297870667660967264284) (lf 7674584201973245181964)) (node (lf 31339638464533) (lf 3260675) (lf 1135002775152721966) (lf 7674638249566820237332))) (node (node (lf 1216014783430770703) (lf 106115557105825) (lf 3260747) (lf 98416626352154)) (node (lf 103914386186389) (lf 1794203) (lf 837755302262030364) (lf 882790193923571720)) (node (lf 19998916654) (lf 8389566517) (lf 7084333436405832597532) (lf 693635708220506126)) (node (lf 12752191666) (lf 3162383) (lf 837768493180338228) (lf 6936768489915630878746))) (node (node (lf 1243008891726479364) (lf 180325276262468) (lf 3490145) (lf 882803945067020336)) (node (lf 8117414157133615890572) (lf 53332555735073) (lf 105564660170816) (lf 990888681219162120)) (node (lf 61027123585039) (lf 16980599003) (lf 864785697729937448) (lf 882795691481792526)) (node (lf 94905178124558541550665754) (lf 3293467) (lf 98417296834568) (lf 7231916398394055458848)))) (node (node (node (node (lf 1161964990027153412) (lf 7231970450385677025328) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 103915996946589) (lf 3391797) (lf 98416222961678)) (node (lf 981886983952629915) (lf 53331750412361) (lf 3252619) (lf 120953661784115)) (node (lf 106113677910173) (lf 8389533797) (lf 105562780729408) (lf 6493920523659648335884)) (node (lf 7084346957107568115856) (lf 2089211) (lf 9297996775047603634216) (lf 6493947549655459119124))) (node (node (node (lf 17985404941) (lf 990899677543759940) (lf 17985404941) (lf 17985404941)) (lf 17114325179) (lf 3178821) (lf 936847138716516372)) (node (lf 33537319477261) (lf 1613973) (lf 3441023) (lf 103358119657480)) (node (lf 3154452519) (lf 1974449) (lf 7084306414808068325404) (lf 7231916387398939181068)) (node (lf 103916265447589) (lf 3383707) (lf 1135006073687605300) (lf 882786898207604756))) (node (node (lf 114910844559501) (lf 12953526433) (lf 3211601) (lf 936847139521822752)) (node (lf 121508719730843) (lf 68725718605853) (lf 1134992877669023772) (lf 792721498568917000)) (node (lf 103915728511117) (lf 2007269) (lf 9297996768450533867548) (lf 990873288056143886)) (node (lf 4362543145) (lf 3293455) (lf 1135006070466150452) (lf 792718204194914330))) (node (node (lf 1243022086335799300) (lf 745539) (lf 3178861) (lf 98418102747184)) (node (lf 18144022421519) (lf 6778806307) (lf 11543904376) (lf 990895278289027080)) (node (lf 12752126127) (lf 17114816699) (lf 1144008874627416104) (lf 846773490995822606)) (node (lf 1126004372998078618) (lf 3211553) (lf 114361222430728) (lf 7231970441589584003104)))) (node (node (node (node (lf 4630585349) (lf 7674728336952530599984) (lf 4630585349) (lf 4630585349)) (lf 9298023808194401632412) (lf 3359035) (lf 98418102239246)) (node (lf 18143888236565) (lf 1513271053890756686) (lf 3449251) (lf 693631310173929480)) (node (lf 6644080675) (lf 69826572574799) (lf 138548129792072) (lf 5903651734897633214476)) (node (lf 1466419) (lf 17114734785) (lf 9298023796645367906344) (lf 7674566191972782178324))) (node (node (lf 94568470151309) (lf 35737953509409) (lf 3293509) (lf 806232304564568090)) (node (lf 51129237020685) (lf 1794139) (lf 1134999473396146216) (lf 7382089736)) (node (lf 31338833158153) (lf 2056437) (lf 9371702679952213475356) (lf 7231970430594467725324)) (node (lf 9002857884217955877012) (lf 3260681) (lf 1144016571477246010) (lf 6493974574551758274586))) (node (node (lf 114361021636748) (lf 680003) (lf 3342673) (lf 806241101328810020)) (node (lf 103914654638221) (lf 1567320846287716380) (lf 864783497096069160) (lf 87968312459272)) (node (lf 103365905588364) (lf 206716307161204) (lf 6862945487022662680606) (lf 936833390257324046)) (node (lf 12416622761) (lf 3227925) (lf 1135012667535917120) (lf 882790196742488090))) (node (node (lf 1319061) (lf 15705260236) (lf 3309933) (lf 936852084572684348)) (node (lf 10805829787) (lf 7852564549) (lf 95667176079406) (lf 107759522054152)) (node (lf 62125695688745) (lf 8389566557) (lf 783718700582027304) (lf 96764405612558)) (node (lf 68723839311931) (lf 3309861) (lf 7986855944) (lf 882793495277371424)))) (node (node (node (node (lf 2483200005) (lf 936845486898937904) (lf 2483200005) (lf 2483200005)) (lf 8523358271) (lf 3309885) (lf 120958292295694)) (node (lf 15944730714125) (lf 131955422757008) (lf 3375485) (lf 882782497342062600)) (node (lf 10773132748219717271556) (lf 13503584177088541343790) (lf 1135039057157390448) (lf 6493974566855176880140)) (node (lf 417811) (lf 16913400000) (lf 1134999473396580392) (lf 8117306064141126238228))) (node (node (lf 43433863667727) (lf 11806208974138999439392) (lf 3539273) (lf 882803943590625306)) (node (lf 88521223397517) (lf 1810651) (lf 711654512695427100) (lf 81371242594312)) (node (lf 12416589993) (lf 137455329755314) (lf 1026915283510263836) (lf 882782500161093644)) (node (lf 93696104730989123072213014) (lf 3244301) (lf 8855247898978539700270) (lf 720660610156855322))) (node (node (lf 1812111379) (lf 11953940559313576148996) (lf 3342685) (lf 990890335318802468)) (node (lf 121506572181645) (lf 1786014) (lf 1134999474738790440) (lf 90167335747592)) (node (lf 3288719375) (lf 8389615675) (lf 6862999530218191224862) (lf 882793492458504206)) (node (lf 1531963) (lf 3162395) (lf 12012601352) (lf 7674584212968361459744))) (node (node (lf 1269787) (lf 14832738501) (lf 3285391) (lf 936856486645727300)) (node (lf 1318945) (lf 15369543845) (lf 837768496401563700) (lf 693631310173945868)) (node (lf 1369155862660497448) (lf 16980599005) (lf 7084360464600666636328) (lf 103361475477518)) (node (lf 35738221977629) (lf 3244331) (lf 806232303625043980) (lf 8117360116132747804708))))) (node (node (node (node (node (lf 286739) (lf 882795694300626980) (lf 286739) (lf 286739)) (lf 103916399599773) (lf 3211569) (lf 990890333708189708)) (node (lf 10404369013426366930962) (lf 5436465167) (lf 3424627) (lf 990906279244038224)) (node (lf 1297089471455674396) (lf 16175112361) (lf 864793392700719162) (lf 936825693675831308)) (node (lf 106114751766697) (lf 2089087) (lf 7084387486198430908456) (lf 114356591919118))) (node (node (node (lf 1155085) (lf 936852083968704572) (lf 1155085) (lf 1155085)) (lf 8523341855) (lf 3506497) (lf 806241100255068180)) (node (lf 18143888187405) (lf 1810629) (lf 3359103) (lf 87963077820424)) (node (lf 125356406538405) (lf 62129856716849) (lf 774711505353768988) (lf 8117306059743079727116)) (node (lf 33538661720085) (lf 3318163) (lf 837768498280611892) (lf 792714905660030996))) (node (node (lf 1216014783430770703) (lf 12953559217) (lf 3293515) (lf 806241101060374560)) (node (lf 121506572230805) (lf 1810525) (lf 864776900026302492) (lf 936833390257324040)) (node (lf 19998916642) (lf 16980549861) (lf 8412499009715336232988) (lf 720657306387382286)) (node (lf 4362543157) (lf 3211535) (lf 8412553066105004310580) (lf 7231916395095520575514))) (node (node (lf 1243022086335799314) (lf 180325276262408) (lf 3514795) (lf 936847140595564592)) (node (lf 1302559) (lf 193520556802080) (lf 11543904352) (lf 96764405612552)) (node (lf 12752126127) (lf 16980598971) (lf 94569275064360) (lf 936838887815544846)) (node (lf 105016045559963) (lf 3326235) (lf 98418102239240) (lf 7674638256163890004000)))) (node (node (node (node (lf 872488965) (lf 7674692308155511570480) (lf 872488965) (lf 872488965)) (lf 139100905906333) (lf 3424565) (lf 98416625664014)) (node (lf 119859250954395) (lf 62128917192777) (lf 3375481) (lf 120958292443228)) (node (lf 10805829777) (lf 24428544100) (lf 1080969473349779520) (lf 7231790286609372577804)) (node (lf 8855301943827497320616) (lf 2089151) (lf 9371783751342576058408) (lf 7674539170375017906196))) (node (node (node (lf 147336437276676) (lf 990906274613526608) (lf 147336437276676) (lf 147336437276676)) (lf 17114325151) (lf 3195205) (lf 990890334245060628)) (node (lf 51129505521677) (lf 2007189) (lf 138548129792067) (lf 107756703039496)) (node (lf 1384489) (lf 16174948529) (lf 756690505747988508) (lf 7674638245168773726220)) (node (lf 103915996881045) (lf 3178761) (lf 1144013272942362676) (lf 936830093736149012))) (node (node (lf 114910844690577) (lf 12953460897) (lf 3244369) (lf 990890335050367008)) (node (lf 88521223348365) (lf 68725987057693) (lf 837756401773658142) (lf 846764694902669320)) (node (lf 103915460010125) (lf 2007221) (lf 9298023790048298139676) (lf 81371242594318)) (node (lf 8120705081) (lf 3326223) (lf 864793389479493690) (lf 7674692296060883664922))) (node (node (lf 12147990677) (lf 181425459019842) (lf 3195245) (lf 882808893070671932)) (node (lf 17044242358287) (lf 1594329250314862626) (lf 810743600102408238) (lf 103361475477512)) (node (lf 1556655) (lf 16846119099) (lf 6641611585233067819048) (lf 882802288551657486)) (node (lf 1548349) (lf 3277089) (lf 120958292295688) (lf 7674692299359418548256)))) (node (node (node (node (lf 1409392645) (lf 8117450194722365145136) (lf 1409392645) (lf 1409392645)) (lf 9298010295745849426076) (lf 3391803) (lf 103366105989134)) (node (lf 18143888236557) (lf 132505178579089) (lf 3473785) (lf 720652908340805640)) (node (lf 319523) (lf 1648386740367253582) (lf 125353990062176) (lf 6493947545257412608012)) (node (lf 434227) (lf 16980517057) (lf 9371810772940340330536) (lf 720657311621971988))) (node (node (lf 112160656195725) (lf 11806208975238779568176) (lf 3342661) (lf 806234503587856410)) (node (lf 51131384569877) (lf 6241869907) (lf 131952938975299) (lf 792714901499052040)) (node (lf 101716705222821) (lf 2007219) (lf 783720903631814684) (lf 7674692288364302270476)) (node (lf 516153) (lf 3326217) (lf 1135012670757371968) (lf 6936696432321592819738))) (node (node (lf 936845490254913676) (lf 811075) (lf 3178845) (lf 846775147242684452)) (node (lf 121506840682637) (lf 1567320846489067548) (lf 92368640999464) (lf 882795691481792520)) (node (lf 103365704188044) (lf 1693419988264583224) (lf 756691606870229022) (lf 990876586591076366)) (node (lf 1515701) (lf 3277077) (lf 98418102820912) (lf 8117504225823265783834))) (node (node (lf 1515669) (lf 14027432133) (lf 3342701) (lf 990895284127760444)) (node (lf 12819112095) (lf 6778560549) (lf 1080959577745129518) (lf 990906273405468680)) (node (lf 62126769446959) (lf 8389566525) (lf 8855220874082240544808) (lf 882808885621522446)) (node (lf 33539064504349) (lf 3326245) (lf 98415686041612) (lf 936836690805915680)))) (node (node (node (node (lf 4630683653) (lf 990888682427482160) (lf 4630683653) (lf 4630683653)) (lf 4228341807) (lf 3350935) (lf 12013387790)) (node (lf 33537051025429) (lf 16107839632) (lf 3391869) (lf 936825693675814920)) (node (lf 10773348921001831055364) (lf 1648386740299874350) (lf 138548129792120) (lf 7231844329804901122060)) (node (lf 1482931) (lf 3162371) (lf 1144006672785539112) (lf 738671710131486740))) (node (node (lf 148437157003279) (lf 106115691421873) (lf 3162443) (lf 936847139119169562)) (node (lf 103914654638235) (lf 14832853147) (lf 94568470151196) (lf 720660604922314760)) (node (lf 101166882300068) (lf 8121131109) (lf 1080958479038808092) (lf 8117504218126684389388)) (node (lf 1515699) (lf 3260685) (lf 1080959575597318190) (lf 7231862351899992031258))) (node (node (lf 5570207763) (lf 1459221259480481796) (lf 3318163) (lf 90167335870500)) (node (lf 121508719730829) (lf 17047437470) (lf 95669055520814) (lf 846773490995822600)) (node (lf 7449485359) (lf 8523833403) (lf 783720904437121064) (lf 936836688792256526)) (node (lf 4094124059) (lf 3195163) (lf 98416222961672) (lf 8117306070738196004896))) (node (node (lf 50031738724379) (lf 13758931085) (lf 3309935) (lf 990899682174271556)) (node (lf 53328528793629) (lf 134155788124324) (lf 864790094165835828) (lf 720652908340822028)) (node (lf 1369155863667154990) (lf 16980598973) (lf 810740298346299432) (lf 936856480001851406)) (node (lf 68723839311925) (lf 3260715) (lf 806241099718197260) (lf 7231970443788607258660))))))
set_option maxRecDepth 524288 in
private def p16974 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe9423644ad904e127c39b84ad064a203c12780491202024c0884901893e1cdc192880f0092093c0888325101e240424f8737017a033c3e787a90576246c4108253003e0e94216845704be0c3416a491b893e1cdc05e87cf019e1ea402e804904fe2174400801d02c6044c0a183fd12330f5403244ad904e12b440781611096245e47b83cc922b0c3c489c86304bd24460b584c092070f6c23b44ad893e1cdc02484ad0126240c4848910895b12b437549119042052c4008163121f044c17b8143116e0c3a256c901093e1cdc02484ad12122084129890f08da0e9415a82bb01161f3a487c49f0e6e012418782f710022436127890b865a052c09c8192921309fc01b44ad9202127c39b8049017a033c3e787a90576004402e84ad1042241e1298905889223c61ed8064895b0174338867504fe217440081630226050c1fe83ff10b20fec1d183e308da11ec12b825511e20c4418e81e103c60dd41c5841f0959240e0498034920303f4412890102c2212c1e383cd08de12661928311061e0d0c24c4901893e1cdc06b880f0092093c08848ff904e0a243bc40bb8176022a47ec163028523ee05a8017005d23e607a87ce91e70f7415d88f3010523de23f831a91eb0f7415d808711e700241d248f18576231a46cc387062d22ee0ee814691071bac418c00f0051127e3bc849f09530a2441344a181ce010224fc49f114e1baa24fc3b91076209c3bc849b82c6010a24cc47f081205fc0be831d043a07341ad8239085310a41bd436d82ba0512116c36d045a07a224ac1610639123607382dc8917058c4134489877220ec0214487907612160ae80428903068446c4357802e220a12dc25304b5097e129825e84bb094c12e435186a20d5a1c5c35307150e261a983888353065c0d44479843220c2222c1a11175107e24a84448753107c1d44403883e100a1fbc41f07ed0f9e20f83e687b7107c1ed43cf883e0f3a21fc49b087d0e8624d83a08877120421d446b8942121222fc4a1093d105e250841687d312a41f4441d88be1072177c48d05dd0e8e24683a2874b12641d2439f89320e7a223c49908f10cce2458332888b121c199444389120cca177c46b05dd09be222826e8883110c137443f888209ba208c44704dd0e9621f826e837b10440de400d874a00321d0c3a100190ea61d4800c87470e8c006439f873e00320f6c1a103d907ae0d081ea8367067c0d94883813a0174441802e91df10bc1d848ed85e204921ddc3bb078d0f161dc8499078a0104475c0e711d30af416e447f88be11fa17cc2f906790eee24d83bb0055239e1d8802491cb0124434c28110d109f613e804910d1238e431830e876f107c1db48e191ba00a2139c27305bd210e0de833310861042215c13b0389104e0de842b08250f7e24d83de91bf0ec446ec49b0775236e33b81c48e8b236c05280b70e89236e3a6809f0ead11f600f826b04d20b5412d845b88b611f421948c586f20c421fcc8c507f1236645d82d891af09ec46148d5846605fa469c2fd024d102e20f840a890b121419948d1810e001c0a348cf85e20c3a1e9c49b07a5233619588cb84ee0a62084c3bf07de042221cc4950871232603583d5891a0f52463c05d010d118e2498462918b126421641e9834207a2461c32b0531230615e82d8917f055427248bd82be05fa45dc36703d122e62c681f10b0522de42c846c910f09ac44348b584f20a62459c1dd0289106e23e841a8787107c1e143ef88fa0fba458c40702fd22be1fc8499080922b613f88ab85fa0982454c2c50115229e007802a914b068c09343e388fa0f8a451c8a1005509361bc80b9062220dc0164243848609340e248a1906e0c42204c45f0811227e22a845d0522227613582d090ff006c43f489b802e029c0144899802e00bc41b830e88eb117c23a489784fe00ea3f4c71d01461fa244ac3c3083e1126224826e912710bc226487b8786107c22a43b3891a0eca253c87b094d22461e3846f893611ba439c8730355223e05787ca83cb06640f2488d838203ea445c421111312a4253488780ba020a442c87d005510be24d842e9107020c440c3dd077121fe014825b10fb0f0c20f8436894b20f40204429885210ac252440f892a103a20ac4a908290d661a8835890eb21d40d54877832e0d041a881cb10ed06ae0cb81aa90f712a42474879884a124e24a8492836b067c0da487786ae06a443ac40d0921120e11780fa87570eac21443ad875a120c199487388461036250840c90e3019421983d788fa0f5a437c2bf011506c60cf81b090db14b42be81f70b0d21ae0d0836703d521a606b803690cf033c01b4865849609040e2486388e210c6246843090c30a0406e803690bf09fc01c485d829600e242dc17d0776126c203485989320fe242bc3bf10ab11f422d485384a60bdc12e440184a60bdc010825c874f0e9c20048518042094c12e8121109f10d41fac45f07e92136160833c87f7126c1fd484b82c2010a424c043107320e41fd43f380320fcc015484786f20c4a422c15f0285210e250848490830c94187483f87f212641dc483d877220ee24c83c487bb12641ee483989360f1a41bc47508be0f0241ac27b00710fce08f83bd037712341f941b9837206ec11c4467884e11962338464906709fc130413d827a0712418c1c703e208da1aac35106a9) (ReplayFast.packedGroup 6 0xf8c1d388d0933b0054131825a83b726743d781db134309e4461499f86560a7a3cfc04f053d076e3d8899d0f5e076c4cf829883b726743d786bd0c6609c413d827705ba0b6c38987ad045e006c0e2807903b6075c3cb895f077a10c412f818305e2049c3cf499f933a0cac3d7485790ae00b24cec2870e9d266e15e82da90430a1c4108024933304e40954997865e0a624a9c38712a50a461318290932b069c2614993850a0c9c14945b181ce0412017c05d002e00bc0434539833e16c44c985ad03f614e24c9c5b103f207dc2a045b78c4e069c32a45b18342067c2d985a7040214ea06cc1a1033e03621c0c381073916a62d485b70b5a07c42d945a9932616c40fc85a8932707d40ff85a691df00544778263002a00924c8c2870085036606c82490706084a017c3e3077e00ba4c7c88908c12636143804493170a1c149453f8a7e14f4186854093130d0433a49878036221412d4985865225ca4c1c28507492606194829492ff0c94188485790ae0b421d8c095076125f613d829c92f7006c4a448a1914200ba4bcc2c501ea0b72256c2bb0959116e22d82d4912721ec14a44818902022a222c89304b50e2600d802886cb025402e806507a220ec1ee894e84130afc065808f10de00ec16c822b041211121b1c36306ca09d2112c225071125de0af814492eb087411c4973850e0a4c47b804292e30064015496f829600ea4b6c24f032125ae1d2846d06210f861f0808a92d300440124967858a2596061808a92bf003c4a4c0af00512086410829080f301e40e2493f89320eba45dc3fb11ba10fc01582b5000622ec047493b87f6237421f802d005601fc00181469257044c0a3491b858a24fa480c3a30779229612780f5022101a6452806891ef0f3c22a48538092219a427c05d0576246a412c2e505210fde1fb847690430edc22a4737801e1cda08fc113023d1fbe007830f106e00aa3e7c87b00551ea600b802a8dd720ec20240ed81da1baa3bcc83b10950fe601083f910a512a6162808e87e30bc4452433590660bf40a840ed89521de4076809307e21fbc140882501561ea4138809b0f9e022c047822b06690db61b6815d074e0f3401f4801878e10bc0c147798ef2213c410801511ee03b404984a907e200dc01d80590296200417b892a91ef0f1c49d484f909e0ab43d4484f81da0fc43f780ab054e2092413c8f7082119ce48089588a8f213c08f449f87be0fec4af808289170b0c13a418380420bdc12f40ed8306127c3e7827101da12a4061808f011608ac07683358ce601da0f4c3fb06d9060e4a488210ef212a407683f1093e1f3c06182c5006e00ec045808f00b2060c0a580f9100207a417b833505fe122c2a3449f8ef2252441083f10fde03ac4b288250576094c4138289093d259615480ec92c70aec21f4949855a03b249ac161008905060ae8140925f05740a14849811e2524045467583960d42338c3b700490cce232833281db1bac3bc87a901da208400f893b078e0f241e9842f076601b412f802303460bc417b812f024e20021f0c22b011d06f60b1884911f9045600f825a81db1de41538825104e12a43d486eb10660fc43f783e10f9e0b1417880110ce219d417e8801125e008c08a80070016004403283d7051203b413741658602063a08ac827051212a413f82750ce60aac1b482e301ce058c02340ed85720adc09881350512004403283d907a211d441d839f0086010408a816501da0c4c0de837508d50f861f887ef0022017415d80eb01060f841ea893492c30f4c1fd806512bf001c0a1495d88fe0f321d8c011004a0ec41d783df1076253a4adc0eb0081256617b884092af237444d41b383ae06ca4aac3db08b9254e07382e292a3031c0474935855a25343d444a989521de2441c86507391cde0538935004912a639b83f10fde12a441280af11060ee441d893a92970aec07583cb010501de03b81c489531cdc4a5801b00560ee441d82bd05ba039c2548040929f03ac443c8870081253602e806492970a9c410483d907a01024a4c22b0889251e00d802a928b0bc4496494382ba249a0f1c1e103c6210a43ec87d04bd25061eb83be927f03d4045493d8462060247ec11311f924be49783ae9277126c413493982720c2249bc00f077502ee07a80ba912b028c15d8895005124d646f80289267229c498c3b9125f20ec24d4915801e126c41ec83d005d126e144849a90970a2442542ab85460aac19e48ff886e0f0c01448f9829600d2479c2f702260c4c45b8142901f007c48a43f191fe0fc2256c05d0142020a1f8c3f10ef1126641d804087970f8c1e5804087e312b4073849911e60fc44108253093f10fc1e3804087e312b424c88f3093e1cdc1f88049123a203a479c2bb11f10fc624f873704fe126425680e710ce24243d48093017a04343e782bb00ba23cc041846d07e20f8c137800b000a011c0ad815d101e21744008921061e047c434c321025e064224cc49f0e6e209425680e701fa21a40248041101e0f1c1e6815d08de12644134869893e21a439b448181e61204047492d86e20c4a495c42f04bd011e02389299072050a1a6c34d0565249e0898142924b0d3417f4923885a0aec1d2492185e220ca48ec15d123a247e1e38042923b0fec0ae843f0016050a48dc11307521122477c8ef04b912b625687789203)) (q (ReplayFast.packedGroup 6 0x197a222c445128a1b74196879f0db20bdc127801b00560f0423a83988dbb11144a2832d049e006c01583c1077a11d4218839d06e227c40c186dc93e30c8c18849ef86460c3a244c28902c6104a222c139065a006c01583bd08620c24178825e882712240154293888a0a4a05cc0b9082525164a2832d049e006c12c88a7077a0ecc1ce89f1068f27bc1a38308928b093c45383c108ea25124f9c43104bd04ae17d834b025527c6097802293df0bfc1844945865a04e41ce8945061124e6178832d127127b6196879e93d70cac18449dd871e0e6a4e0c09d0051263e19182850cbd24b610e831880d3001c0344399925a0e721c5c38707310b9e1c5898f05cd0c6e142831a9377074c0e249b385e20c224d4c14f13510b4e1bc80a505a514ee0ef853a935b0e0c1ce420583be08c4102425d84ba218e431831293570de443f419d8646067245ec233117925ae061808e91c70ca4471495186420e6a449c89308690fe61fc8926841b0834093494f8576260a24ac2f70929252e0cf81269203053c47ac0db006923be062808e91c700840cec2f7033909be15d80a504dd1f3e15d87ce912711d4449830e9193026c00a894c91270e9c1fa811f02ea249a440c11f07ef0fdc189487f864a25aa10bc14f035e036c10b467384a619ca43ec2bb137e260c225486f88a626fa41ac47b05be0e1c18e468d82be1a32412c46f080d1f3e04c826e8c63053c318468d924e22dc4ac468985ee0c3a340c15f063519e615f89508cd70aec05182d28cbf1f3c14946518342023a321c893005118c60d6812a8c13027404045f1837604822a3c87b137d1256010854688ab02944dd441b812a253a1ffc09b1295020e051808284130a0410443e384c623ba017c09d005d0f2e1928494879300441f143a9857626aa042c09b01090e8e00589b286cb00441b242ef84ae0bba1d0c01f04bd0a7613b829c843b087443c4207809226b20cec8e304b9037e14080de8337081c47e4197833a066c00d8901071100360068609032e1a0400d8253033a066c4404269803621f447d4197801a182415381970d19080e1788938832f06740cb82ad0c6223ec00b80b511920ef2043c25310fd003604383a10cd6003444b803b0d0209ec34483290be20a1c129819d0336098c00a82930752115206ec89f137d00360068631074219ac0cc81970126033c06d80c301ba194433c86430d1a08cc04283e5083a080a006c65f04d21a24143819d03320e8c049800d0d1a032c06b86430ca203ac1e58080801b0e8c04982690d120a1c1d08087033a06640cb800d0d02217c02c80bd0c8623d41e8806a801b06740cd825307c60f5c00643a384d21a2404388970d02094c14383a10cd606740cd83a307921212134c08704f600ec04385f100220e84335819d0332065c04983ff04a609a4340885f00961944035836507b20f441eb8643083a20ec1da80c90086008c33c817304050e8604383a10d12013441a43a1810e0e8432f86310836225c34080150be1106e143841a8cbf00442f843a18be20a1c043865f0c620e8404983ff04a609b4340885f009219441f183d107aa20ec22c895b0c86032c34682e505a10ffe0ce819b073e0f441ff43a1810e06740cd88970d02094c13183a111cd197e1438087033a066c20d803b112e00d4140868100921a3412982630ca20e7c22588248837067404980cf01ba030c328868d1296190a1ffc09307c706740cb8062810f06740cc819b032e021c33585f107c618240a5865f0026051c1fe81bb0746048412982f110661a021f1c1990336003c01589af0781031e063886e840f0e9c4ee41418332066c0a3408782820e9c1e683fd033a066c242808704d20e8a043c141074e0f340ae803f090a09ac1438689010e182400d80190d02104432f408781ce05041ff841b07c605740b8816b010e27042f88651002203ac31889670c85021e0ce8199032e024c018808709e2190c10380bd0cf219441198202828306640cd814088bb11741e188fa93d309e414d49e7937e21ec4e7489f890e112a338c2e504c600540558671113d279604a894c93c7236417049e1850a0c8c149441185fa104205dc2c50175151e2a3825c86a30cbc028433f850e20920d9c35d06f501ce1a780730365074619f81d106a10d66212849306b1274e11189d293bf222443c49dd878200aa33ac3410ce91e363c680a30e19276e1a281aa93b310540f2487986b60e2a33ac8790ce9275e14384a5894a20c2427c01d109d27561bd845f092126e614489b89103240401540838576020c440802c93a70d7c1c548f382c623ca4e8c4310881273e057802c839b05f40e6817e81bf037c4de49cd8226211209dc1ad0276048a4e5c0c3006d1bae42581610dd5272613d804b0535271e0ae89c5890a1bae375817c93870e0c06f82811181270613d804b006d26fe1728294937b053c01d437d86fa0cf20d8c1d7036126e64dc80429377077c47a493f927e00924dcc3cd08fe0c7241fc8fd107e23ea4dbc1a70a09021615d80eb010926d60b0885b90b600b24d9c26d001226ac0ef89b187ca26be1d38146935b03540a680349357077c052808683ab07540d849a981aa00d24d3c1af0245020e0518082934b224c47d441386f22282110c1990442104a4d1c28506460a52208c27704c109be0ef826f0822) (ReplayFast.packedGroup 6 0x24220c4c15d09e5045606681710b91041e0d0819f09fe141c0fc8512819b033408a810703120c8c30f4189820e06ac2fb85110c2617741d782630c320a9c156861d0c1a0b94055818907ae0f542288459113a26fa0c4c1070bba06ac2fb82630c320ab430682a70c3a02ac288861300260194036805d034e183c0c480c90c2d0ebe2ee83af089a113c21783b3080218644b482ad0c190ebe4f0861e85a30a1430f41ab835617720fbc2e5134506ae4c3861903560a9c30e41ab801e00ac46e844d05ca268c30f41078a32041c0d585e1130e18f414381c3037e229c46e844d13ee0a9c19189bf0c8106ae083828709c207dc0d583b883ef024c0164107820e0a1c0fb81ab907606840d541f78a32041c41d8287038606fc021816313ed062627086410bc2062431e826303ed06263208339066e06840cf8909112e05340c483850c760de4058854d0a9607c42a741078a3a140428c83af07a20fac2258457020e138432082e505a1041e04981070c8217bc06180c90c5e19dc4b4801104c619fc456865d034e01b2083c2e5020e0b464d18644820f0b9404981a105a20ad404880e7020d147e089801d0241147628081c3019603ec47445018a3206842fd85010a3a19e4519451d8c0e0b9428f883b0a39147e14380408a33173428c451d8896268c3054519850e146402e83ff06ca17ba28cc5190a2a18ba28cc0eb050e14642f782e5013614241f581068a3303ac14380411076112c28a851713c21a3a28bc263055a19fa28ac28701d601041e382bb07fe002421f45118296289a286c44b1345142641d895a81c30684070450181ce068407085fa89c30b1432841f785ca0054410860e835706ac0204115819a138427e864b0bc6098c0fb8623022a10c422789e10ca507de0fb82a90c9d07de28084fd0c96178c13181a1033e07dc0a680db048e08420fbc2c706720cdc0d0819f0c920e141bc85d10b9607dc2dc80310aa1140627e864b0bc6098c19c833710c223d43278649070a0de428a44fd855a28ca276c2b505b9139e1bc89b689c7067c46944e18bfa18442f188a71262194a267c3a711f9128e0d3847983be13f2065c0cb0b9d10a60f8887308f106ae07380e1858a0242066c647038606fc0cf85c9099e17fc070825103560b9433482a90c4e029c44d8017077a0f5421484c3019a18e402e80628853191c26785ff038606fc07082510b9206ac1728669057a0aa4313889b07720f7405381a1085213140668639091a1822214c6470b92133c07081ab05ca19a40e181bf04a20e0c0f78429091e12744c481b30a3d10a632384cf0bfe070c0df80e104a217240d582e50cd20e0c154862703de22244e98429094606cc29083950a3a132e191866c83670d140d94429814e124c4c484ed0416132a0d5c1c3037e09442ff86470356082c27341ab899202bc04b86690b9e18e2070c647099e17fc2e484e10cc6138c214866905ca02bc26480e10a32083c27340e1833e14040e381a10a1208642ff86470cd202bc2648479068a0d742128421081e10540d581e500c201f407044298c8e172426785ff09c2138c33181a1033e0b1c28685090a0214441ae8345085211e2288c3830a31143633181a1033e040c1c18213055203343138639005a005c02e89190779138e33181a1033e141c27f850d05ca19a41c1851306ba0d141bd84a30926262428844e1899e17240f788bf0b92133c0f781a109c2055427144e1899e17240f7819f03e2055427044cf8b92191c19c8337038606fc28b82510cc6133c430866905ca0e142e244cf8a2e198c0e181bf04a2172432381a1033e133c33482e50a1214040f8850c899f17240e181bf0a2e094433186470c4e02a451a81a1019628dc2848507020203ec2674a378b92070c0df851704a2198c3238627015228d406581df0c7128d60d0819f098a130c0f884c68a2f17240df851710c201ea28bc5c90c8e0cdc33482e51466036c48089090caa0bfc33282f70a2d28ce0df807a8bab01741ff45d3858a032432845cf857e19422e6c1bf055201ea2e4c28b00b117160d0819f0b9217142e981f10b9917160d0819f03ea07fc2e245c98342067c2e485cf03f21752518c971106f20dc4f7498784c6261a22ac3dd141e11521a5c0b1069528be09e83468a8f151c4af44438876110a516c0ab0e7528ae4a7844a9453287c4f74a27827226b246fc00f004a237c3d449a585ca2692512c139065a0bf4184487b865a21ea4c7c00f131d288e1b8824714430cb41ce4a1f865a26ca1a5c37905ad06d61a581b4943b030c4844121834e048247ac14d11e9286e1388a19870e0b6a0cec0210339285e2fd81c48c1301743044a15858a0b7407c81c4826f04dc0e24a1388660f5c4a64a038272280a508c1c1031d283e0ef8a0e838307040b74a0f84d6234210ac1dd06e208520c9c1490325031611f818e811703140454a0d848e0e72505c01b091128260ad8a00935b067c0914193848e064a43dc24713590cfe19f887b12f5281e19788b4940b04f41844a03865e0c224ddc19f1375280619689fe828f0cb4184408183be051c003808093ff091c0c749fd858a0b720c8c32d032127ee107839c832704e4196819293f30bdc12e49f78c8a07124fac43307ae01b24a2c85505a9248e49181148dbb229c46f8024831b056c0c6465f850e))) (q (q (ReplayFast.packedGroup 6 0xd5c0dc821901e10256128809501da0cdc19d81a1033e03fc2be85870b26072c4c4860f092e1244030843b08be06cc16382b304b209942c840ff8342067c124839503c60d7c2b0857f041614a407f82290aa50d7e0d0835f0ad21664105853101fe08a42ab435f868a072c4c4860f091e1244444845f06be158c2c7858904160d6c29582cf06f50d7e0d980ab0aaa082c1af856c8aab14d41afc22310f1025607681a1033e15541248395072e078c2d0858d0b0615ac2ce835f0446082c0e589890a66183c247809513b1155607681a1033e15942be85870b2a164c1c1820f0722072c4c486870a5a165c307848f01420d7c11189d884a309440d0819f05d615f42c3859506ab164c1c88341066a165a175c1a1033e0e541cb85a10b1a160c281859c84a307bc0e181bf0342067c1bc83770e560e5412880fd05d607e4100858f0b1214ac08682270aa90bae2bf858105d60d52395c1a1033e15f40fc858683ff06840cf88b903eb06840cf81f503fe15ea36fc30f11221212338c8391321198e24d81150cdd182606a89088a8f186427186128a370a1c28d4525801e146a274c01b110a097a26bc2c511dd129e00f89f507410ec61d8871f145a1c3a1b5c36b1099118e0758524889f028438b43b187621eac05387f2876302bc05a879285cf005c17342eb88c60baa19fc2f709d10b9e05a88fb128201b2113c35b044e0b9a19ac355094e274a114c229095203ea037c06f00f50896112881906462052112c329064a20aa043c35f1112057c112404b809603b4043833510190af615e84ec866b1db4143844f0dbd021e04387e30cc60a46276810b85860aaa043c2911022135c36f876d02160a4440889e901da098c043872b10c21e8400a833f127e0ec407389fd0f890a46148804b01d90a463b683350522203436f810b0a8e1cac50e85150f89151e14386090a8d0cd63d08291101a0a1c0858609134a1cac19a885e85230a443d086710dbd0a4614382e50efa0a4436f477d8216113422588dd107625ec4ad872b0f8a272c13884a112c909ce46e89ce8217042c02580548217042c46b80ec82171b7c085880d10260a14227410b9066198c3be82a305f222b413f82c304ea05441b4889704e6042c02c477d84fe230a39bc0fd00b1135e153880c867f0a1c3b6404b867e1f8c4bc86df0f8a1cdc14d829900961cac03a877d001e1e8426b847a8efb0c8419f87e30eda198c03c881301ee0a244f14737867e1f8c33186dd84e213b616e84d581ee01e219fc9a11022230c13b880d0dbe094c3b688130512031c1dc895f11ae1caa063c83b09d9021e04380ed067e20443b684d50e6e039c07580c6867f0cfc3b640878dba204405780868dbb009c07e867780a227a2063c7a1018e1f12084c95f015e042232fc287113e2602005c3fb001610fa328c5c905a9193e17b854c8c9b0d3c094444f84a6098c4ce842d0862113c41d864d09db010407384ed074919363b689930ef9120e15e82dd0906266a324c8370059191e009802281030f7c1fd80808c8b25142394623804227e2214c1cf068210a226ec37909b9100e20184768c23260c286448b85ee28c211ec48b055508ee07384ac836f08f40db823a8c1f0d0443a89888ae3086c10c85708c130ca41918812836707e40d945fd802e27021e5c2890795045606a811483c7015c32641998332078a2fdc1631321178e026899e8ba31234020431b86460c6a284c50908951736131816312e5172e45185c986e217161278a208b73033c47c419d84c606722a8c2770535153e1448934841b0834092454d803623fc12f452192ae0f1a28ec3871335146e0ae84128017002c4224519858a09d228bc01b04a62252289c0db006d141e19288c48a07274c25389888a030ca427fc9bf089a13e623788c489bb14cc01884dc89e303244de44db814600a226ac00f050e24fa0bbc4db09aa05dc269440387ce100c468449b80ae19f21ddc057088a13e427e85eb001e0eec27e8057088a126c34144ef89e213bc30984f980ae111427e861889e3015c22284ef09e20c8c33084fd0d0513c6143898b12e611340b184f909e2191227ec13909c513e646e8287005600b40028093117513c646e802b000a24ea277c4ef0646006436e85f289df006432f85dd131e187a26cc0031089135e04e88e08947015c048c2c50342024222cc07500ad1146131899311ee212a1f5c0c10b9d0c1e32e86410cee033431741158342067c0a6811483fb09c416e416780ba0ea208ac2450421024607a8090820f22bc0be40cd8342067c2514057819a0ebc14580cd02e2041c02b81c302ce067c27784df02aa07bc0a9811910ee13e2083c4fd019a041c08a85e50bd60ca42ee815d121d045606684fd020e0fac27e8107019a04540df8171027e04cc183864b09ae01ec43081fd0a2d0fae32c82630652184c4b981610cc10c1e13188e283fb0b9426c418983fa15ea083c0cd02e20a2c02c80cd02e2070c0df830704a213f419c833703420624325866f0466141c08383850196077c31e4189819a05c40e18167019a05c40e181bf060e09441f582630bc617a42ee823303110fae0668171038606fc12883af0342067c27784f109e607c44c28616875f05740af861e860f067c0a781230252033418381ef023204540cf83290a3621dc28141ab80b2) (ReplayFast.packedGroup 6 0x14414f415382a60cdc19d82b282db19b413d81530cca094c19c861500fe0a241858275056a10fc48f4153827e104432a413f82a604640df813f0cce19b4002816d136627ba0b6c6670cda11b4223807f0635054e0a985ff04f605620a9c15302d309dc0acc0050531054e0898119066e0bfc33282f707e6040609789ea81ff012442f40d38bb617342fb4005865a001204ac15309bd01fe1d7866d02c61852002c32b060a034c04a800500fe0c8407f85f30bba1de423683b902021ea42ed410193de0bc4080894b0bc904064f7895905e220cc2f540ff826603fc330861f09c61a0c13183af12e503fe09980ff13c21134225846f107627bc42582f11296184a07fc13304c6151c078c84b02c203661e6847f0635034e002807f06421a2c2f681330cb6186c42583c708de233c4a54095800a01fc04a868b0bda04cc32d894b05e2210430d80cf8ef211b204ac057064201fc00280750c66025418782f11296177c0998624812b11b441d884b0c19021e07389e2800b001431384590ccd0016190807f0cce00140f7866d06720cdc19d819f00c2021c04a8669070a0de405b854b0b6e138c159409580c2173c31c805d013e02542f38011019e27c423883d501a616dc03540d389c6252c33282f104c60972067c5e700220a042e78639013e0174030819f06e20b6415a80cf08da0f44187806b05e2252c2db40cf813e0f744c188c703f212c204ac5cf0c72027c0f785ff002e22841b881550a71021e030832100fe199c00281ef0cda015c0d0819f0126021c33480d7012a17fc44c801705e22284092837106ee16dc2d485a7072a16bc19a85aa810f024c02b837913e211b423b8859078623ec2ff80bd08aa18e2002c66d0cce015c07e85d7032a012c06c82490cd2001404980d5017e03442ff86390c4e0aec47d8899002e00bc1dc88a1129e0d0c1ae825704aa11ac2118491036e074425d40058cda199c0d0819f042608441b889f108da11dc23a88590786114c04385ff005600b44d180050596260a043c0f10cd901fe19081a1033e01fc336866700ae021c02580d9049219a4067821304220dc44f8846d08ee21641e180d301e3053c32a88fd0c29034e33380570bfe23ec31380d3014602ec31c40d38342067c29885290a5610a429640cf8096015c07e85d7032a024c06a80bf01a217fc31c8627057623ec44c8017005e0ee4450894f06860d7412b8255096611ac21181b6810f01fc19c833703de021c07f80950cd20e141bc8100812b199c02b80d702a901fe1908339066e067c04a805701fa01fc06981ef01e2046407f815901ae033c1c281ff02021cac1bc8395021a18bc0d385850afe089c2a9410183fe0bac2ca40ff8342067c2b1856103e207e4175856481e307bc049805706720cdc078866101fe182c06b83850d1e13744d640ff875e216a078c09300ae0a14078815f01fe27142fb40ff83de0ce419b80d7070a07fc0bd840708de2314187865d05e2252a078c02d078211d4204831103ea0602069c3af0126070c069867b02da185c2af89b509a600c430040d381a6015c07e81c3049205a40d0819f0ae6157c2b8856f038e083c11c8579084a0d1420781a881a7015c0e1811901a603540b481530abd034e33d8285138a185a03fc07f010f06840cf810110da0bac04381f903f614a2043c1a1033e15ec100852a80ff06840cf807f010e161c2bd852b072a0e5c2c7858b0b1a16241ad834113120b3c4ea408780fe015c19080d301e2021c10f822302f6101c1fd80ff0b260e542cf40ff924e21da078c39706a9021e03f805701a606840cf80ff0396262443b848f0922103404385650b2a084c0784087864209241ca867b010e1684078856c810f021c4e688af02f503fe2c980ff0b3a0e5424e89df0b3d03fe2c983970a6216740d982cf0b31034e0cf857d049203fa03fc05701fa06840cf807f01a615ea07fc67b0386067c0af81690add034e10c8581039e0d6411c407f8462015c07e81c701a6086411c84250842108c2078493082a222422f898900fe0e440dc407f838606fc0d0819f042619ec14280ff11b606cc2e784b50a6618ec03f887e81ff16741ae89db01e20794050852681e30d140d4811902a1034e118805701fa070c0df81a1033e158c29580d30b1a084c07f80f111b503fe11881a100ae03f406981a1033e084c2c5887702322304140815881e30684167858881a7071c1c88228812b0c840d0819f012a08c407880ff01fa034c08080ed04260e440c481c703e608a62c7858b0cea25d20f9c1c7043208e42128421092622244c481b993a6167a0c4c1a1033e15ec2c08585039e25d444589d2820306840cf810103e60622080c1a1033e14a40f8852a81a70ce419b8093020203b40ff838501a6035c0dc41018126035406881b881ff03c404a868b0642078c1198235020203fa0dcc6050c5a005c4504101846603b4188846d107604042cd820f0acd0406080854f0c3503fe07682310342067c109838307221a1c07f81030a6214a429585030a6903fe2bf85990a5e02ac30740f181e21a2c0e1815f02d215d2078c095046206840cf837103ea03b410980930d160c8407880db0c0a26d430d40f1846206840cf837103ea03b410980930c5a28cc07e80d901aa02fc17486870c0a18fc2308469059226d41f483ab005e)) (q (ReplayFast.packedGroup 6 0x2d404e818b0fb604fc3ab418b854e029c04e804d11be098c31e82bc80df075c037418981b626f20c0c1a7003a27bc481806a82f70acc17d864c82db03240a6889682d30824241416786d20b6a0abc0490b7104fe14381630826000c338814281a704cc069404d8ea21ef402687b502630c94425828902c2245a08ac051133d041e08389cc81a70c94375404d8d7e034c38a81150f7222b43de81150f7201343dd80d30e2a0ab43c5883305e21ecc0098131029a27bc3db8471034e044c2f84131822a1ee40698715055a0a9c44b80e30c6a0aac123832d06fe0e72090c44b107617ea08ac04d0f76034c38a83e305e20bdc3d980ef8296038609c812481a701343dd8751050e229c1e083b908fe20ec02080e70f7a034619189e2809b0cbc02687150ea21afc49987bc819b0bdc274409189b200aa038c2c305b5018e14382850e1500e6014802f00e200bc014803900fe018c3018663019a012404881a70cb1018e014802f0c3200e433e828700c60fac31e83c50bf90246017802900c60fac31e81a1033e11e2031c07f000a018c122839d005e00a403f8063022a180c33f80750c5623ec1e0847506e200bc01480390cfa27c43414063805200bc33f8339066e19bc1c2806300e301d43154063805e00a41bc85eb016e018c301883107720f7404881670c79018e017802900fe067c0668049136e1962026c04d12f900be0178063000a070c0df81a1053209c416e80fb095201c403d4063805e00e603f80050f3d00de1448448805f00a403f8337007200dc07680630c0a00bc0a482ff0cb60bdc08983f3019704bc0a3402f807200dc076802f00c601fc0298029066e032c0c982fe8197067c4cc833f0cb5018e01c803701da00bc0148337019a0bfc32d82f70ba618fc03f814d03c628cc15480db0d0e026c29e402f80fe04540174037807200a419b833b0342067c03180cd05fe196c17b803700ea18b40d385c703be032c31f4037807200dc34540cd8a2201fa01bc06300fe144401c865b0052018c129861b006e0a240664063807217b400a802f0c0a078c01583b910761a2c30d82890082256c07380e10c7d00e603f8057088a00e4305807f00ae01240148075022a14440d080630bca195c312826301a218dc0ef809f01a6197406b84c481a7027c129837908fa248a068c3370676032e06582b280c701fc02b81150092001408980630bd2098c1fc849502b604bc4b6406380c6098c2f9406382260bdc200862310a210d40fc89ae807301fc02b8445038605bc03180490a2200e42ee819d0c2500e619180050071018e19180d2806f0cdc19d81a1019612a406182b2805f00a403f867d088a1812014c16900fe04fc048807f027e00dc0178029054e018c051809d055a18ba031c641016a0ab4310402980fe00dc1dd812100520f041dc847f01a2018c07740d181a200dc1dd812100520ee41e0847f01df0f7441d8075054e1a3c317861d0c820a241918087110d03460688371048a00141ce40d1806e0eec0908029077e21541e0847509de070c0df80d1006e19ac147831080c700dc1dd8121006e00a41e08475038606fc031863b06f203464f889f680c70aec01483bf10aa1942017c13f0bda186c31f82a7006e003c34384db0782107405184fd06720cdc01780ed070a0de410280ed004e06840cf81570b5100be01b800f09b60efc42a80a3057606840cf8245005e18b4068821306e20b52017c03709fa028c00784db07720ef41ea83b307ba0aec32d85d904b2017401784ad01de003c031864711be06940988221087a099209fc037004e015c02981e30bda186c09f809302da18fc0bd8181077220c20c0c83b07ba106c158862c82f7078c02b863f0d0e257c1dc883b02f6256a0b6c0570c3617b40f180e101ce05b4343895f077220ec020817b85121a2a0b6c1bf034219e403d413f80ae186c0f181c309c218fc07d809701d612f2090c00f0032179201cc16309ed00de01b803902d21812066c61b03c6070c0d0819f0c7e03ec07587cf03be1a1c2ae82a9034e18b201cc005024200e40a5814d027e0a74343865b01da0aa4065862d019a18fa01cc27f007204fe02682a70d0d0486090827f06720cdc0d0819f058e04fc01c8897009a05ec076816d135a0e140c585a882f706fc06d807a82db196c44b80ed058e0ce419b81a1033e0de41c285b30b5a077c0d3863f018618b209fc2c702420ce419b81c3029605341c2813f009a00c4076861b03c6138405883790c7e03ec231413f86720b1c19b838504fe00140d0819f053a03b432d83790a0a142c0d381df0c5a272c31f412184fe001419c8337033e012408a827d0a22214c14e83850d0e18b407684e70cb500de02b816d009209fc08a827d0a22219c01b8093017a20cc178830702420a1c168412186720cdc1c280570242195c314863b0b9212bc427412186f20c4c23884730376215416a826d057604fc31b86210026044c090416d8bb617dc143816d078e010c0b1860a82db05b4153860682db0f4c0df81c30946285c02b80750bf200440a9c05d0142019209fc5df0bc217bc42785e480ff179c0a98667027e195430a828700fe098c33282fd054e22b413082ad0cd217fc138862711f60ee40acc83b0ba101fe0a986670996054c333861500fe25ca0a9c16d000a056413c815300ea) (ReplayFast.packedGroup 6 0xe40a440d981ce042c16e40bb851600e4151883304fe0be411e836900e1022e0b182e50701006604580190176048412e80d882930cb414a40d98646012414281490bf60f1c237824f121607e406c414984a21d4a090c25d009205344d480d511ea12fc09081f90f7e02843cc41218ea602843a440f3850a0e6a05dc08b017602f43ae40bb8032022c05d82e513461134079846f089620ec19188c50bf61dda079c2e5029a268c225883b064617ec3a982bb065a03ca084c0e70291036646287fe817702ec1918285017a1d7427f87768177053406480bb03f20c8c142875d137e113423783fb13e224ac1238214817702ec05ec16301b2264205dc0c9029a1d94278827102720f840b78a0081170064084808b0f060a1c05d87d5040e07fc41140bb809202f4103882306f202ec41187ad0232069c05b81b481170a2c01c810902320b1c045832d0396219407c8a2f0739042614580390032042440387f50116052c16281390242208c1bc82e5058e038416d82fb071a0e142dd412181920b14454808f024608ac0d641098092201c3c189a904de0a1c41181ff0fa9022e3fa87830a2a1f5200cc28b007200640458705024204220a4c32d03950426196829503ee1c7a045c73d0033052404581090dd21b5c00c831d0de9042604581090335072e11082dd038a0b04125839d00ee072a14ac22100f104260078109072e0a1419f87ec8337022c14a837e8117052404586d70d5e066c37a408b86fa022a19fc2e5015e0cfa084c00f0705022e14583a301fa014c04581088747052440388a7077a0ecc3fa832d0b8a0d1c097864687070c8c2e5437d801e0c8c51188a2829305241be83830e0a01d438f873d050e1cd41cdc32309fd0e0e1c186e90dea0e5e191824c87070e0c172895f11ba11344d1829592be0efc42a80af05ca1e0c4eb8295072b039c4fe43838706003c18e813f0eed0e0e03a87f486fb0524163828b06fa1c3c39a80b7070603f417280e500a613221c1c71f02720b1c14582830b8a051c1b182fb07090df60a4837d05ca0e0c35c88fb11ba11344d186f487070a2c1be80fd00a60b944af88dd089a268c084437d86fa0dfe41187830fea0a1c0ff89790fa90c7619180b882930524145831d01fa0dfa045c95f077220ec0578783050e275c4ad80e701161f5218ec31d00ea1c7a18ec0750eba04fc3fa41098dea1eb4084878282930c7417281490e7a1c140b1838193220dde41d850c82930b1c18e80fd076205241bb8285064626921bfc053032504261728109046223ec46e844d077a0ecc1dc883b002e0a1c4c88023137e056c434431d86fe1c7c122873d050a1c140b18991079a11fc196839b070e0c8c18e437f86fa05263d688fb077220ec0a481390f0628244c8437d86fa04fc3a4437d91f60f0423a813914510dee09f86ae86ef1d2448a86b886df017400f809b10e20e82018c5a30a8a00c42794367864a141c0b08477081623521afc37906bb0bdc431818286ab0d543d4435b827e1cb21acc2850ee90d5e01583558ef20ee20bcc1b902f10d261c0837c86870a1c41e433780420cda1a0c12f11010cfe19186428677098c47343398036146a19bc2f71126060a14ac7d5052a208a169c25305a6212a19ac3c7008903ce25b8610811b03cc0f3808c860f24f41ce42eb80d60b664aa82d485a70f3c01b417785a605dc38942d3832a1d0c050871a85a3057c04888b082f305ac27b40bf8266271a046c0bf011905de3d880a30f2105d60bb82d102f205d2168c50f02e613da04bc027012d074614281d0859f007c4f241cf850a073a0bac17509e506b60d681c48597005400f801b0d250b2603a87a2857f121c1dc40c181820afc2404039805200e2159c4db12920132158c13f0df50a7605780a70f610a5615d82d2851f0e34155419b8032066a045c2c5011509f617280af0c8509be02480bd11f109b605e80491211097605e80491149095e43588c084ab0dc4460425183fe1dda124c0bd123508d60a680db112d08a617881a31331089e27f804a844703240a7803480d3000c0344221848227720d5c16d019206aa10fc0b101361b0a0dac4cd036a130a109c13f0fd5083e0ad89fe8413264c226809191ba0fec048420591fa22dc4f84201945627820f5c36f03d507fe1d1826e83f70fdc28f41f982c619c447e41f581ca2652083c15f0266041a036c42b024d019e00a825e800301b40008066812f07d404b888e83eb1fa402641f385ca197a0f8c2bb123907961ae821903c9075e0af81630ee100e6017803883a30c8c41a41cf864621f20cbc253032d072e1a482b2837306e40b1815f0edd00e601c849a810302041e341a185ca06820e3c1631319070e1c782e0837f117416a41bb88b60e820dcc81902ba1e0a04ec09d089e1cc20dbc039005e00a4325417984620c840bc81768367033c4f841a986ce0e120d2c1d70245068614385090529062e124839c813b02d404e818b0d9106560c5809d016a1b240c5809d002e065401586a507721de43654195814e0274026818b0d82111415386c4831706540c580a7013a01340d0863f057906860ca80a7013a013413c8299000a0af20cec37112fd065605a809d0eae027405a81950f96005c01583b91076212c3ed4195816a062c04e87d7065e029c04e804d016a062c3cf87d68317)))) (q (q (q (ReplayFast.packedGroup 6 0x2ec0c74109817a03c405d810912f21a92084c0bd01761acc2ee801b050a094c15d867313561aa435680d50dba26f205ec0990036270c05e801b0132042419180a5029a0a2c01c812101760a1435386b3137e113421789fd01f2071409d81830d51042609080bb01ba042436986c9050a256c1e6847f02c60c6a084c12101ba0c8c142825302120b944df861108a6112c15a847f107601044a983168213048406e8253051600e4052828504b201344b183c70211037605d82530d4e073c359401b8176043400d869101ba04fe475854f079a11fc28e83ca81bb02ec00d810d0d2204fc34b8327050a0374350401b821a0c9c129801b00560f041dc847f13060ad414288d905b504fe0908167027e06d42ed82bc836b282c0c7c5dd057904fe228813f0bee0af20b3c97902420a140b3818f02c20c9c1298a0b0d4206ce34a819b8576209a0c7c6910d66145c352418186f206ca0b3c25304c600542288993089a23744bc802b0e12080437e4153846616c209fc2630411043604c80a510f604840c0801904b20a2c141810d02ce04fc34b86910a2a1a5209fc25300360acc1dc883b027e073c143895b04fa0c8c365413f8daa253c02640f389ae079c03b40ad935e10d204cc099031e054c04c8121014a060400c813f01e602b4143899b11d20e1c11680e70cf20b2c0da834303361a8a056c6910d6a02b4245864912721aa20dac0ad01521a4a079c0f30d2d05961e3895a82a70484241809881e71a9c50586d4813302940c08019051600e404c815301e61acc37d89fd01ce03e40da813d0db6052c0918125137605bc0b241b586460a14344849908d903ce0c081210132072c07986ef0d6a0a1c172834b036a115a079c181024202640e582e501e61ab44d1844b107627f407381c683971a9c36a86cf050e058c1bc89f108da11bc41d82c5008a039c0e84153830200640e586a102a61bea0e5c1210302072c09fc69b0d5a04fc37741cb830200640e580f301620b94351897b06f20efc42a82d683971a5c1cb86d4813304840c080990d921bb436986b3050e020204cc0190302048404c81ca839f1a940e786b48397072c36586b50a2a1b520e5c253050a0c8c11e83790396013435281d3137d02660fb86ed0da6026436441f7812e087c36741cb84a60aec4a7845705a9048609080a482a7282c35940a5814a063c0c086e503021aac14386e70646054c3668515137e072c360415383020a1c00c825312f201d406386c10d6e0f4400f8152814b0604052419b80820c8c0cd41d3818e112a0d0c0f900ed060600c8149933a0054217833a8177098c00a828501750426084804081770c8c1494019829202ec00c88170302063e1458039031b0af40b44181829202ec3b7835b1031052615380bb0032052413f818111561ff20c0c81f03f21dca0a4c2a7003202ec3988773027e207a05dc24f01761abc00c86f302921bd40b482810092035c42e86d704aa08120a4c24f01761bd41bd869c821b1a8415886b281f724a40214081813203ac040895a817702ec00c828b0072052407d88e502d103ee3c0882d021a0604402814b01f604e44fe812501f20c0409181c503a6284207dc3230f021fcc14387d312b60f3423f89e3065a088407d418183f220b2086c049064607e4402814b10ba23e413882db05ba0e1c117810d137204dc0c6414990660bc415382ad031e1e243a681490ec206043ab816d0ef602a40d088ad0ed106860d389ef120600020c0c2ad054e1d34008878905e227941ec847513dd05263a6826d029203fc3ab877b029601743a281810ed1063e0c7827f02cd063e14882a7055a063c3fc87b106ca1f6a0c7c8ad05220a9c0c781a106ca07e43e141a1854e0ab40fc879c831f0a9c0fc87de830f04dc0c740bb817600640d081f7030e084e4168783050e23ac49b8040830f0a2c02981a1001e0c8c04588a305e20dc4196814709d6061c1ce41f7851600e400c80bb057a1e040d0813f1059068639d870500c61cf419188e91336039c1c380410337257418b40d1865a220a05dc01901760a2c01c80d1054e1e240cd8a250ed1066e191828512e20f0423f831705560e1c03840d1854e0a1c05d813f114e0ee441d804101ce066c3fc895b13fa1f6a05dc0bb054e1c2205dc2a70e86289415381f90e4d022e41b88a68033006404586e101761b9c355828b00720344360832303420a4436640d18dce0a14145803905220c8c36681ab044d02ee00c808b014b1a64373813f0d55022e04580190ede0a1c1458819014a1f9402c82e50176039c1bb804081770b944fe87c701d61342052c08b00321dbc14389790f8e02940738041078e0f7c25682c8814b006404588190ede0a2c1708387044a06e44dc409d858e02743c6409781620294026408b803202ec0cd82510116084c00782b311ba113404b877503ee1d6a04bc00f05660ee441d83c108fe0b1c04b834301ce03444ad827d06461f32068c0d10fd5084e38187170a2a1c72045c2510336022c00782130eea0cfc3ad4213842602bc1ca89d681171c0c399819b01161c72128c28706b1006600c824f851600e4085c10b045508f635686cf03421b0a115c28f05b508560e081c4808f058c089804682cf0b1428c81670615072e22581b5907606b625089fc83370a2c01c82908293012430441218516) (ReplayFast.packedGroup 6 0xdc45064069801a09f444d83bd0766079c00b8023025e0f541e083a7048604cc08682fd00d103d61aa819a81670a9c07d81d2801b03ec00b802b077a0f54006801712f206544a681c2809709b4148400d80960a8c48a800c8097040413b82990aa2013c1518195016606fc07a82c505be0e44025410193da0a8c08081b905250a8e08089a1054623ec1dc83dd119a0cac14c827112f20b7411d87d4854720b434782908203268407d832b05321e7c1388101103e23ec1dc83dd12f20b7411d87cc820303ec195829904e209644d0802702020b941dc883b07ba25e416e819505f21f6a080c0b504d20bc415f826b03160574186810110b50a4e4d0828900860f1c46e88fb037e205a043c289010e12920dfc00d126e212a0c5c0b5037d00360c5800d044a0a4c153818e8527062c16b8293107e059a149c18b001a005c1518a250449062e16b89ed00c2003446682928097012c195818a85af003437a85f305210036505800d03ce27b4373400d801a1bec2f982bc801b05c400b82a311f60efc42a83c1081209a417880b5001a03f42fa82f505e60b5c4f5832b06e20c34097830685470a8c0f343338a0e07c2194c10702e90c9e1928507104a22f2191c28505210afe15f88fa863b09fc11a80590a250a3e147803e8637283c0ff431783fe06d217dc27110910be6073888685af0b5c16a826105720adc199406980d224ba174c1d301da0d7c08642ab840e0aaa172c743128e20b20bec40702f90b360fb826506aa07420f4c1e9078d02560b58094859700bc2f540fb8512058c244800301f50b260ff804c83af075c0c142b382c615220b2c96302c90a4e14980170d71011e07380468563141c1bc8644843b058419283cb062207340bf897511160872023c289008d0aae0ff80ec852b094c144829485470d5c0bc41bd851206f214ac9d103050a4e1ab86e0810302040e7428f893e0f1a146c13b036a0d940b3428b805e180a0ebc4cf0869002e00581d6850f002c2f640ed801603b2142c00b0c090a0e005874084fb002c3fb426d80161a2a133c00b0d3d0996005872084c7002c38c426180160ba212ac00b04cd09460058264849f002c40a42438016207211ec00b1035089e005873e844b002c378421f801620a2109c00b0fe1082e005877e8413002c33e420580161eba100c00b0d7507e6005871083ef002c3ca41f380161e920f8c00b1055079e00586f883a7002c41741d180161f9a0e7c00b0fa1072e005878e838f002c3aa41c380161f620dac00b0f81067e00586c68337002c3e4418f80161bda0c0c00b0da105e600586e282eb002c401416f80161fea0b3c00b0db1054600587dc8293002c404413b80161e6a090c00b0e490436005880a8213002c32d40f780161ce2078c00b0e5d0376005874a81b3002c3c340d180161d7a05fc00b0ecd02ee0058784814b002c30d409980161ac2045c00b0e0d018e0058770803703ac41e401990ca0cb41a480d08017002c00d80630dea002c00d80630d5e03c400c40638036018c142809880c70294031801b00160064045829080c7029403182a70016006400d832901e21a9c4f386b2814b006c2f980a505221b52052c00b0032018c00d832913ce0a9c37d4063854e006c031869100160064350865f0036018c2ed82e505221a5a045c0f10bb9018e045883305e2006c14880630bb9022e45680a480c7002c00c8329050e1b7a02bc0d51379006e02b808b0036018c153800b00320ca405d80f10bee1c2414886810dfe11fc43740bb854e002c00c870b0c161d0c148865f05ca1c8a045c00b0032022c05d8169057a1a0c098861881770a9c045c08b115a02ec0058019065205c4145816b037205e42df84b900b225e42e0828d017e03c441681f10fa902fe3c0878303361d4a05dc301060a049c092814f00e5022e05d800b00320ca404580f1020e1d92045c00b00320ca43c1808b100d02ee052827f04c2002c00c832902e205ac14883010606067c1d785770b7a170c09988770cba19840c08612814b002c00c817105160164484885f04fe09840b8816b02a2082c180830302e9022e14380be80af009c0058019114e0efc42a83b91076003c00d83290116015c15388ab04e2029414385d0814b187c14880ba80af229c1df8855077a0ecc1dc883b001e0ca415380a500ae02ec14380d9008102ee3c48763015e09f4172889c814b0a4433081330c8d022e0058019114e0f0423f8329050a022c178826114360c5a00dc00b0032006c38280f10e79006e00580190036003c19480a5114e0ee441d83c108fe003c194828510961d7413e83170a3a1e0200dc00b0032006c45383b910760f0423f847506520a144bf884b06e2186418b8243071502963c1873d0fea0a1c13e821281330a1c35a401b82e206e43c1873d126e2642005c00b0292026406e801b02d21a8a00dc01b0672048404c8169021902660a4809900161bea04cc09901ba006c0a4800b03e61b5204cc099017602940a680dd00ae006c0a4800b0daa145436589fd01f205bc09e8a0081bb052400585f3017b01e407b81c28177006c0a4800b0d460ce4086401b8016052435a400b803604240b480bd021203c405e81710516016419380bb00360a1406e86a70d6626fc280844d0d5a11bc00580c902be0c440b582cd0981042605e80f10212)) (q (ReplayFast.packedGroup 6 0x1f40068283009e0122010c021055a07c2010c10d00420bdc00d801704fa02b40e1809b00f203b405989f307f902ce06d827d038603ac08682f704da249c4a1815b0486053429e8523111a07141808303018902b60868113058a006c05982ad12d607c40ee80ad030502ce086801704fa006c10280ab016603240d581f1066e0d7417b880f04860dc4190814d124a14fa059c205021a0b1c07682e906f207ec49081f0813b0cb4110400380da058c00d801708de0fec2178927013a02cc001815103ee084c1d080b585e2078c4fe80f9085604c4092814b03a102ce16288b312d5000e00d816307f6249c001813b08de0b140a281dd016603b4064808e81670de41b388c5062607cc19082028007006c237816307f6249c1e980ab016603b41bc83670626050c1788003000e02d407a81a3010e039207ac0ab00d50396094814b02f102d60558163010e059a059c01b0192058c1fd82c5028a0774047409d84fe20cc178884106260de4076816d09e205ba043c01112c101e608981df13620212036c1630512247a030c0eb12c60cd202fc213009a094c4b1404b833617540f9404984fa079c10283650385006e006804901ee006c1418289002e09942ea8263058a0a141154049803600341418289002e099402583c70091012e006804b0242006c00f801704ca02ac1e9842f059e097c13182f1050a00044fe81a301f201b2025c801003600341418289002e0994024c26706ca012200dc00d03f2006c00682ad01ed006e006801b0576098c14281a113f9006e129800d05060a2401b83cf003601260d68262803700341418289002e256c1324017801a006c023801712f2098a00bc01b008e005c00682830512094c0b18963123d011e0258047003601244bc819a8093013c025801b008e0a2400b82530576258c01b8441074a11ec1f3843108ae01d40f980a1074212b416a80e7061a278a023c049003609740238017009e017c076835f121a06d202fc25d009226a40eb81b4808f0124027801b00be018407680d5048a26a447a8111008e04ea030c04f051207fa02fc017003e028402e82bb009e0a24483404f8036012c1218017009e25e40e180a100ba0aec0f38015058e081c076837905d206ec1758057829608a2025c01b12f2012c0e180570036028413682bb02ba0a3c07382e1071e01e202bc01b0096013e03a82048053094c144816110960f1c1e6847f087e0ad450c831e8037272400b801b002a27b4014804b001a005c129897900ea1c5c04e870d0576017447880368097212c1e6847f08120f1c23780fd0a0e0872014c01b001a182c00b8015058e01d44bc871302ee1c6c509818304be1ca417884d505ba0b84138836b05320c141a78126803727b400686a30512005c129869902c20c944bc81b2802f005c4668017001a006c19188ad0096013c06980290521013e08482908037005c1438290802f005c13882dd0036082426a401b802e003413d873d13da015a00bc00d00361cf400b829b009e015e098872c8037272400bc017049e089405983c708de07c400680f70666034c076805702e9005e00680f70492073c0f8800d01ee0a24155400d81f60184013801b002e03f4038817100be016c006405f805e1a0a006c00d0036005c02f800f03b60cbc5038299053a0392038c8cb06a21542030c01701fa040400d405f803617cc00686bd002e03f40138077022a0cac1104017801a005c35e80750da9005e00d805f13da017c0068075002e1e9a02fc01b001a009c3cb81150ca6016e197803f853209c416e82db045e01da00dc00d040a0a9413682af00ee0cf41c78070802f076c292400d804e003400d80f5007e006c02d8017119a1bd200bc0b511360ee441d83dd0836016c01f80a7002e0a240b9883d072a1b1202dc1b1016a226c1de843107720f7441d8253007e006c20d805b0512031a02dc0a7032e09640b882cb0bea1bec3658061142a062c125837106620e7201fc1b1016a005c44d83bd0766008c05383d507920ee441d83bf07de0f0423a801b010e06e407384a5007e0414135821b025a265c13c8277065e04bc1ea801706120bc4032854d0626001c02d882d0d0a0dcc177805e83730b741388996810f006c05a889b078211fc0538289010e129419080e703fa0a620d8c01b001a0402030c01700c209a20cac363061506462a683f1000105ce466801a816b006c466800d016a006c080c027022902d600680fb0fea006c50387f9016a09a432782f114061f8207aca070ced0396138848d1079017e00b82e700ca062c0e4805f068a210a034c277132d018603082f305ea0adc15c844280c3095412d401b81f6079c006806900c2074412180a70512006c252839501e90186006801700c209f405388a707720ef41df883b07ba0ecc1f7841b0046070c4fe80e7007e05cc082406180d200340308027059a148442540b383e2212c1274069816601a4006821303e2058c1448521008502ce00680b3141609f2059c00d004e014c00b80a711360ee41de83bf10760f741d983ef0836008c0978a0b038627f4073803f020a056c11881908037029c00b801a80d302cc05a82c7001a018401380fb00a601a408080ed01ca289408681b113290406034800d04fa079c44d83bd0766005c011812f143e003413e889b078211d43f783130642) (ReplayFast.packedGroup 6 0xecc1ea8009000e008c0978147012d0006001808f00ca01b400b801f000200cc4af82e704d20ef40d182f10766008c097811b024e012a000c06d0156005c049804b0002006402c800b003a01840764001800203b40a680c900750006089801f0156069c00084a707b20bc41fa80cb0239024e27880ed01260bc40778099864e0062049c01701560e842538435086610dc0d183a707ae0edc00480070126025e42280188127005c00f814b004604bc091408f8102005c001801500da23241e883d7077e257c1ee84ad01ce017416383a901da094c0458113073d022e019804b05ba053c160817a803b069c054801d026600041eb83b50045022646282bb0805000e001820a810f000c30c408580061d32041c0030e8d020600181c680ff000c3ad407d80061d7203dc0030e1501de001869080e7000c381407180061c12037c0030e9d01b600180dc80d7000c3ba406780061d8a032c00301b1018e001876080bf000c068405780061e0a027c0030d5d0136001876e8097000c05f404980061c02023c0030ed5011600187588087000c3c04041800602ea01ec0030bb900e6001861c806f000c05240338006022a014c0030bed006e001861e8033000c031401780060262006c08301d20662004c01100c9000e00188d70019000e00b80190006074c00680290011003600c8003001a1d0c09880168033268400c8017001a04fc141401980320a040b480d711820dc400b8325019e0c4200cc9a104da063200bc019002e006c03f818c8037006400680f11342005a00cc01b002e00e415080188037281c00bc003001a005c0e9881f0bc61d0a00bc003001a0a2400b8731000600341138607065e232c39d8253018e11b4010401791ae000c01c823d0006005c0de8148802f052c09c809d034a0712004c003031e087c06988ad0291000e00488d700050026004800d00361cf400b800302e20a2c197809d140a0bc402d8713074210d4018c4750041006e0068009002e05c414580030512008400d846c8043027419789ed140a0bc402d807b03b20e6200dc32f053209c40ac40178006005c08a40098006005c03840038036011c01080330006084c13f88ab0079000e01080330012000c026805d01420aec018828904a6007c01b83a5052a0f6c216815100d6015c1d040338082000c0198021115a06f41464041800600cc01881710072010404e813c808305c401c82c7028e027405982dd05820d32004c003006600840fb8009039500ce02080330006008400481bd036900ce020803301da000c0188235004200240e78021006200240a6819f035e2664178806d085e019a001c0030041010601980ed006208d4010828902c6010c1e3800300bd00f60de8150806700cc058803d02a20d7c1568212807b008401980b1012e024c0188289029625bc44b82710302084c4b280e700820f1c21780b500cd00ce0188021051200cc1bc82c9018607bc0de804502a100ce019803100420a241bc803d02c606f40218317078e052c47c846f0a6e0c4c0c288ec807b00cc1bc803c808b052c4b782fb0a8100f60f7803102e200e401088a9058a03e44248215056500ce010816301860a241bc8043078e11bc18982f100660ab4040403380420a241bc80c3006223cc077831680130a24004804a806300840198031051201140238031007a03b406d802100660c940b5816100921de4202817f00b2130408184f4809300f4076802100660c94018804d00b2060418e82bb12020b4c194403d809200ce010800b006200cc06182c5011e01b40ee83fb028900ce010800b0512066c019803c80970a240b24031806203b4024802103e602dc0bc80110016258403640498042033c283403180620124023802101a60584144818100b2080401980ab00c2067a024c047004200c40b080490096016402780ab00c206d40a7816b09bd01860648910809f04ec11181ca809701240a8804d029e032402c803480930084018816105120aec02c803303ee0544050805d029e217c1098253003e2412019c061001300241ff403180420a2401880330192035402581d0806700cc01ec04703a100ce0b7814f0e6e00d2018c1bd004300c401080ad038500c601081c304da0034141804f12f20b1413e80310486052c0248205015601f406480ed06f200cc0ad803d00de27f416d80f907220e4c0c3406f8ab6022403d806f03b216a2019c077006609d40ca80730b4901de26f8073838201ea018c021038625e413e82c5001a0a0c0b8815d02d6016426f82db029e03b41bc8233016213ec1c98030809f00840e1800d0506013c13e8073048605740228205015612141e3808703cd01160ae82c512ce25ac07381dd03d20112039c0210386003414180770092081403e80c9029604e4039812280fb052c44b81f100f304e4091812503460bc42534049801a0a0c162826d0186012203bc00d0506013c13e802103860b14136809301560814024c3e100ed00860068283009e008403e804880430034141802100fa09b403c808503ba077c0768901035e062406d814f042e01641388211047e0e4c05982e2810b01e413e80eb004201f4136800d050602141b683e5048611d40a580c505ba0b84161838f03da1562062c0b3048208bc16d8271031203b44a888c4816722340e24079801a011c14140218042))) (q (q (ReplayFast.packedGroup 5 0xa4400f8015088a000a00fc00100c9004e00989a1002600dc15e4013802600e436e82990081004e1958040802302440be4005800a0a6400288cb002205c401780868023001414f827b04e2007c028400191ae000400882a90081004646b80130096004409c88d70026012c000801102ae017c01080ed01620de40a582c7005a030c040803302560e140d4836103be07fc2da8315011100ce46b80010026012c1638011004203b41bc815700be02c401680c30102052c0ef85b303d608b416d402d829625bc138854101da04ac0d4896b0a760202010c8d70026012c008814b000204e44d34011800201d446b80010026012c02c805f12020264076400191ae004c0258017004e01b4008802100320c94016800300020b1c01980ed006a020401d80d500be27941e8808b07ba08ea01dc8d700da0004009804b00420064192802d000600cc0768035010202840a7816b001614da01ac14f006e13c40648271006a0164046880f08560bc431881c480670c9405b84f905620fb415d808112f227f40a9805e8003235c016802100da004c02580410502037c00080d702d6002c06080ed0102027c0ef82570a8500b646b8013115a012a010c8d70026012c45688d7004201040368013009600b4137805f0156052c03c8002805b235c01080410026012c0a5802d040e22b402f808100da000c1b782f101c100b646b806d0042010404080a105760174009804b0296005c00880ed06f200b407f8003008608a4175402d80da010404080a10576017c071889700060b64464402191ae0a0447282a70001004e46b8033005a000c17b80210032005c009803b00820d7c0c180ed086a053423a83f5074e0c3c08f8927064204bc107403b85022394000c00100bd00ce46b8037006603b407988d7005a000c01980ed004200640a680db05520104103805f05ee020404d853d02320abc17f403391ae00b400182a906be0102016c8d7005300dc0854021864a235c0838016802b00cc01d802900ee104403880150656230c4cf827105b600b41c78051140a00841788912808702840dd403b80660cac024803b00e2010c17b8077002600a414f805110ca0e741b88341068d010e019803b00e201244f6807b0d1a01ca01dc8cd006500b601484ec803b00ec13b827b00e209e4021801d03fa08c403e80af01ce041413983ec803b09dc01d807d04f601c413c8043003a0134027895f078211d40438020803b09dc13d807104f2010c01d807d015e0a5c01683c108ea007201dc271003f043c16e401d873a067402b40018002000c020806d00ca05a4004c017003e00cc05383890a9a0f041de82f1074e) (ReplayFast.packedGroup 4 0x233403e400d884a10e4128400780360c9400e8015002e229c1e08475061e0e9c23f800d000e0bb4422400d86a6057c18c40078036007400a832505a2007400a8017114e006c0b88325078211d418782f1000e03f4057805102e200540af801102d6025426f84c1025e08340aa4007800e006c192801d002a005c45383c1074e102400788a3049a25dc10c800d082e0adc0af8977039a079411c80a3084e215c2328260801b006c192801d002a005c45383c108fe102400788a30956057c00640078036007400a8017064a093445383c1074e0504204800f11460dcc1ba83ad083e108420c8006804f002c022400d864a24b40bf400782be25dc42282d1039a08640f28007022e003411c40218016045200ec0010037006c00a88d700c9006e00e806b00ca006c03480568037002c033802100de226c1de843107aa029c032801b132e09c416e82db030608bc023813703210086032801b00b500760138171001601444cf8064802f002c00b8021003a0452010c01700d2007400a803d002e013c4a3801f80620f0200ec8d7002d00460af80108027007414c400b8016001405e400b81fa004c00f80150042015400b800f00560f0420483a712f2020405183b907ba0c6c0328019064a002c4bb816b05a2073427a81e10472119c1304021806e)) (q (ReplayFast.packedGroup 3 0x2c00781b7004e01fc02f801102720cc44f582f1007e09a4041400f803a001c005800f022a0062007c017003a00540078949078211d400580130096014c09c819301da287c42340138046007400a8017000e00bc007801f1291003600e800d019a0052006c119000e005c00e8015001e0b1c00880fd129202bc1e08475001a07bc05c884706420bc400980190006014c156814700da07540fa400d802e007400a8007002202bc07e800d004600640768053048e0cb427289fb098d003600a800f002225241e083a7001a086449540238656004e009829e801b003c4a483bd0766008c0128135001a08da008c00b00be) (q (ReplayFast.packedGroup 1 0x10400680030016017c154800900d900360148005800a002c00388d7002a003419788b500c600fc042801f1135003646b8020800f0034003801d002a) (ReplayFast.packedGroup 0 0x6c00380050002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16974 : (runProg 6 (evenMask 217) (s16974,get4 s16974 0) p16974).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H2_R1_H3_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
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
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6021 := (m.poolC false [3, 54] [24] 0 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6023 := (m.poolC false [3, 54] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [24] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [24] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6225 := (m.poolC false [9, 54] [24] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 29] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6563 := (m.poolC false [33, 54] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  intro h8 h21 h22 h35 h38 h47 h52 h54 h85 h99 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u100 := (R u116 (R u108 (R u99 Z1852 99) 108) 116)
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u111 (R u101 (R u99 Z1995 99) 101) 111)
  have u107 := (R u111 (R u108 (R u99 Z2201 99) 108) 111)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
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
  have good : Claims4 f s16974 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z7514,(R u1 Z5 1),(R u1 Z5 1)⟩,Z1519,Z3524,Z6058⟩,⟨(R Z639 u5 5),(R u101 Z1940 101),Z3830,(R Z6561 u119 119)⟩,⟨Z787,(R u116 (R u115 Z2674 115) 116),(R (R Z4831 u8 8) u112 112),(R Z6887 u71 71)⟩,⟨(R (R Z1227 u8 8) u22 22),(R u128 Z3196 128),(R Z5349 u124 124),(R Z7131 u71 71)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z7689,(R u1 Z45 1),(R u1 Z45 1)⟩,(R u27 Z1565 27),Z3614,Z6170⟩,⟨Z678,(R u108 (R u106 Z2144 106) 108),Z3875,(R Z6725 u68 68)⟩,⟨(R Z908 u22 22),Z2859,(R Z4903 u8 8),Z6938⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3319,Z5417,Z7227⟩⟩,⟨⟨(R (R (R Z322 u3 3) u5 5) u8 8),(R u128 Z1641 128),Z3663,Z6270⟩,⟨Z701,(R u111 (R u101 Z2313 101) 111),(R Z4754 u8 8),(R Z6767 u68 68)⟩,⟨(R (R u21 (R Z1063 u5 5) 21) u22 22),(R u57 Z2950 57),(R Z5100 u22 22),(R Z7014 u119 119)⟩,⟨(R u91 Z1379 91),Z3378,(R Z5568 u112 112),Z7312⟩⟩,⟨⟨Z459,(R (R (R Z1761 u66 66) u97 97) u100 100),Z3758,(R Z6394 u119 119)⟩,⟨Z719,(R (R u111 (R (R Z2433 u103 103) u107 107) 111) u112 112),(R (R Z4800 u8 8) u22 22),(R Z6819 u68 68)⟩,⟨Z1158,(R u121 Z3132 121),(R Z5314 u22 22),(R Z7076 u71 71)⟩,⟨(R u21 Z1461 21),Z3445,(R Z5966 u68 68),(R Z7409 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z7540,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1535,Z3550,(R Z6093 u119 119)⟩,⟨Z647,(R u37 Z1974 37),Z3839,(R Z6621 u119 119)⟩,⟨(R (R Z803 u8 8) u12 12),(R (R u116 (R Z2699 u100 100) 116) u124 124),(R (R Z4842 u8 8) u112 112),(R Z6895 u71 71)⟩,⟨Z1241,(R Z3233 u64 64),(R Z5356 u112 112),(R (R Z7161 u71 71) u119 119)⟩⟩,⟨⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z7742,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,(R u91 Z1585 91),Z3619,Z6190⟩,⟨Z683,(R u108 (R u106 Z2156 106) 108),Z3881,(R (R Z6734 u68 68) u71 71)⟩,⟨(R (R Z934 u66 66) u81 81),(R u54 Z2875 54),Z5075,(R Z6957 u119 119)⟩,⟨Z1329,Z3327,(R Z5432 u22 22),Z7240⟩⟩,⟨⟨Z393,(R u128 Z1648 128),Z3670,Z6306⟩,⟨Z705,Z2332,(R (R Z4761 u8 8) u112 112),(R Z6773 u68 68)⟩,⟨Z1132,(R u121 (R u106 Z2978 106) 121),Z5113,(R Z7043 u71 71)⟩,⟨(R u27 Z1396 27),Z3385,(R Z5601 u112 112),Z7335⟩⟩,⟨⟨(R (R Z483 u12 12) u42 42),(R u37 Z1878 37),Z3764,Z6470⟩,⟨Z725,(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z4807 u8 8) u22 22),(R Z6829 u68 68)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),(R u121 Z3142 121),(R (R Z5324 u22 22) u124 124),(R Z7089 u71 71)⟩,⟨(R Z1495 u85 85),Z3460,(R Z5986 u68 68),Z7428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z7637,(R u1 Z37 1),(R u1 Z37 1)⟩,Z1547,Z3574,(R Z6110 u71 71)⟩,⟨(R (R Z670 u69 69) u73 73),(R (R Z2033 u8 8) u38 38),Z3859,(R (R Z6713 u68 68) u71 71)⟩,⟨(R Z827 u112 112),(R u54 (R (R (R Z2777 u22 22) u38 38) u53 53) 54),(R (R Z4856 u8 8) u124 124),Z6909⟩,⟨Z1252,(R u128 Z3292 128),(R Z5363 u100 100),(R Z7186 u119 119)⟩⟩,⟨⟨Z287,Z1606,Z3635,(R Z6225 u119 119)⟩,⟨Z687,(R u106 Z2161 106),Z4139,(R (R Z6740 u68 68) u71 71)⟩,⟨Z992,(R u128 Z2905 128),(R Z5085 u124 124),Z6976⟩,⟨Z1354,Z3352,(R Z5443 u22 22),(R Z7281 u119 119)⟩⟩,⟨⟨(R (R Z400 u68 68) u71 71),Z1653,Z3692,(R Z6341 u119 119)⟩,⟨Z709,(R (R Z2351 u38 38) u42 42),(R (R Z4777 u8 8) u112 112),(R Z6785 u68 68)⟩,⟨(R (R Z1143 u85 85) u118 118),(R u57 (R u27 Z3003 27) 57),(R Z5155 u100 100),(R Z7053 u71 71)⟩,⟨(R u27 Z1403 27),Z3412,(R Z5670 u100 100),Z7354⟩⟩,⟨⟨(R u106 (R u76 Z498 76) 106),(R u101 Z1891 101),Z3813,Z6501⟩,⟨(R Z749 u47 47),Z2541,(R Z4814 u8 8),(R Z6840 u68 68)⟩,⟨Z1201,Z3158,Z5328,(R Z7110 u71 71)⟩,⟨Z1501,Z3488,(R (R Z6021 u68 68) u119 119),Z7445⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7650 u119 119),(R u1 Z41 1),(R u1 Z41 1)⟩,(R u27 Z1554 27),Z3593,(R Z6130 u71 71)⟩,⟨Z674,(R (R (R Z2058 u100 100) u103 103) u112 112),Z3866,(R Z6719 u68 68)⟩,⟨Z883,(R (R Z2828 u51 51) u53 53),(R (R Z4887 u8 8) u112 112),Z6924⟩,⟨(R u57 (R u27 Z1267 27) 57),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R (R Z5400 u112 112) u124 124),Z7205⟩⟩,⟨⟨(R (R Z296 u66 66) u69 69),(R Z1629 u64 64),Z3654,Z6246⟩,⟨Z691,(R u37 Z2284 37),Z4407,(R Z6754 u68 68)⟩,⟨(R u116 Z1028 116),(R u121 Z2941 121),(R Z5089 u22 22),Z6993⟩,⟨(R u27 Z1365 27),Z3372,(R (R Z5471 u22 22) u100 100),Z7297⟩⟩,⟨⟨(R (R Z404 u68 68) u71 71),Z1712,Z3745,Z6362⟩,⟨Z713,(R Z2379 u112 112),(R (R Z4792 u8 8) u112 112),(R Z6798 u68 68)⟩,⟨(R Z1147 u118 118),(R (R (R Z3077 u44 44) u52 52) u64 64),(R Z5210 u22 22),(R Z7068 u71 71)⟩,⟨(R u91 (R u76 Z1426 76) 91),Z3418,Z5923,(R Z7375 u119 119)⟩⟩,⟨⟨(R u108 (R u76 Z610 76) 108),(R u101 Z1933 101),Z3818,(R Z6525 u119 119)⟩,⟨(R u111 Z766 111),(R u116 Z2581 116),(R (R Z4823 u8 8) u124 124),(R (R Z6861 u68 68) u119 119)⟩,⟨Z1219,(R u54 Z3178 54),Z5338,(R Z7120 u71 71)⟩,⟨Z1507,Z3517,Z6034,(R Z7477 u119 119)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z7523,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1521 u22 22),Z3525,Z6062⟩,⟨(R Z640 u5 5),(R Z1957 u118 118),Z3833,(R Z6562 u119 119)⟩,⟨Z793,(R u116 (R u115 Z2677 115) 116),(R Z4834 u8 8),(R Z6889 u71 71)⟩,⟨Z1230,(R u128 Z3200 128),Z5350,(R (R Z7135 u71 71) u119 119)⟩⟩,⟨⟨⟨(R (R (R Z162 u3 3) u8 8) u12 12),(R Z7695 u119 119),(R (R (R Z162 u3 3) u8 8) u12 12),(R (R (R Z162 u3 3) u8 8) u12 12)⟩,(R u27 Z1566 27),Z3615,Z6174⟩,⟨Z680,(R u108 (R u106 Z2145 106) 108),Z3876,(R (R Z6729 u68 68) u119 119)⟩,⟨(R (R Z930 u66 66) u81 81),(R u54 Z2862 54),(R Z5058 u22 22),(R Z6944 u119 119)⟩,⟨Z1307,Z3321,(R Z5420 u22 22),Z7228⟩⟩,⟨⟨(R (R (R Z323 u3 3) u5 5) u8 8),(R u128 Z1642 128),Z3665,(R Z6285 u119 119)⟩,⟨Z702,(R u111 (R u101 Z2316 101) 111),(R Z4755 u8 8),(R Z6768 u68 68)⟩,⟨(R (R (R u21 (R Z1065 u5 5) 21) u22 22) u53 53),(R u57 Z2951 57),Z5103,(R Z7025 u119 119)⟩,⟨(R u91 Z1383 91),Z3380,(R Z5581 u124 124),Z7314⟩⟩,⟨⟨(R Z480 u12 12),Z1831,Z3760,Z6450⟩,⟨Z720,(R u111 (R (R Z2434 u103 103) u107 107) 111),(R (R Z4801 u8 8) u22 22),(R Z6821 u68 68)⟩,⟨(R u21 Z1164 21),(R u121 Z3136 121),(R Z5315 u22 22),(R (R Z7080 u71 71) u119 119)⟩,⟨(R u21 Z1467 21),Z3446,(R Z5970 u68 68),Z7423⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z7544 u119 119),(R u1 Z17 1),(R u1 Z17 1)⟩,Z1540,Z3551,(R Z6094 u119 119)⟩,⟨(R (R Z666 u69 69) u73 73),Z2011,Z3840,(R Z6622 u119 119)⟩,⟨Z805,(R (R (R (R Z2748 u85 85) u113 113) u118 118) u119 119),(R Z4847 u8 8),(R (R Z6899 u71 71) u119 119)⟩,⟨Z1244,(R (R Z3234 u47 47) u64 64),(R Z5360 u124 124),Z7173⟩⟩,⟨⟨⟨(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R Z7746 u119 119),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z270 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1591 91),Z3620,Z6194⟩,⟨Z684,(R u108 (R u106 Z2157 106) 108),Z3882,(R (R Z6736 u68 68) u71 71)⟩,⟨(R Z935 u66 66),(R u128 (R u116 Z2902 116) 128),Z5076,Z6971⟩,⟨Z1330,Z3339,(R (R Z5440 u22 22) u124 124),Z7251⟩⟩,⟨⟨Z394,(R u128 Z1650 128),Z3689,Z6310⟩,⟨Z706,Z2333,(R (R Z4765 u8 8) u124 124),(R (R Z6777 u68 68) u119 119)⟩,⟨Z1133,(R u121 Z2979 121),Z5125,(R Z7045 u71 71)⟩,⟨(R u27 Z1398 27),Z3386,(R Z5615 u100 100),Z7337⟩⟩,⟨⟨(R Z484 u42 42),(R u37 Z1879 37),Z3769,(R Z6485 u119 119)⟩,⟨Z726,(R (R Z2461 u44 44) u64 64),(R (R Z4809 u8 8) u22 22),(R Z6831 u68 68)⟩,⟨(R (R (R (R Z1197 u71 71) u83 83) u85 85) u119 119),(R u121 Z3143 121),(R Z5325 u22 22),(R (R Z7093 u71 71) u119 119)⟩,⟨(R Z1498 u85 85),Z3469,(R Z5990 u68 68),(R Z7432 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z7641 u119 119),(R u1 Z38 1),(R u1 Z38 1)⟩,Z1549,Z3579,(R Z6114 u71 71)⟩,⟨Z671,(R (R Z2034 u8 8) u38 38),Z3860,(R Z6714 u68 68)⟩,⟨(R u21 (R u1 Z836 1) 21),(R u54 (R (R (R Z2778 u22 22) u38 38) u53 53) 54),(R Z4857 u8 8),(R Z6915 u119 119)⟩,⟨Z1253,(R u128 Z3294 128),(R Z5370 u124 124),Z7192⟩⟩,⟨⟨Z288,Z1620,Z3637,(R Z6226 u119 119)⟩,⟨Z688,(R u106 Z2168 106),Z4271,(R (R Z6742 u68 68) u71 71)⟩,⟨Z1001,(R u57 Z2929 57),Z5086,(R Z6980 u119 119)⟩,⟨Z1356,Z3353,(R Z5452 u22 22),Z7293⟩⟩,⟨⟨(R (R Z401 u68 68) u71 71),(R u37 (R u1 Z1666 1) 37),Z3694,(R Z6342 u119 119)⟩,⟨Z710,(R Z2353 u38 38),(R Z4785 u8 8),(R Z6787 u68 68)⟩,⟨(R (R Z1144 u85 85) u118 118),(R u57 (R u27 Z3012 27) 57),Z5195,(R Z7058 u71 71)⟩,⟨(R u91 Z1421 91),Z3413,(R Z5691 u112 112),Z7356⟩⟩,⟨⟨(R u106 (R u76 Z501 76) 106),(R u101 Z1901 101),Z3814,Z6502⟩,⟨Z753,(R u54 Z2547 54),(R Z4815 u8 8),(R Z6842 u68 68)⟩,⟨Z1206,(R u54 Z3166 54),Z5329,(R Z7112 u71 71)⟩,⟨Z1503,Z3491,(R (R Z6022 u68 68) u119 119),Z7447⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z7661,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u27 Z1558 27),Z3602,(R Z6138 u71 71)⟩,⟨Z675,(R (R (R Z2059 u100 100) u103 103) u112 112),Z3868,(R Z6720 u68 68)⟩,⟨Z898,(R (R Z2829 u51 51) u53 53),(R (R Z4898 u8 8) u124 124),(R Z6930 u119 119)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R u128 (R (R Z3315 u112 112) u124 124) 128),(R Z5401 u112 112),Z7207⟩⟩,⟨⟨(R (R Z298 u66 66) u69 69),(R Z1630 u64 64),Z3656,Z6250⟩,⟨Z698,(R u37 Z2285 37),(R Z4543 u124 124),(R Z6756 u68 68)⟩,⟨(R u116 Z1030 116),(R u121 Z2944 121),(R Z5090 u22 22),Z6995⟩,⟨(R u27 Z1372 27),Z3373,(R (R Z5492 u22 22) u112 112),Z7299⟩⟩,⟨⟨(R u1 Z408 1),(R (R Z1734 u38 38) u42 42),Z3746,Z6370⟩,⟨Z714,(R (R u111 (R (R Z2429 u103 103) u107 107) 111) u112 112),(R Z4795 u8 8),(R Z6800 u68 68)⟩,⟨Z1148,(R u57 Z3106 57),(R Z5220 u22 22),(R Z7070 u71 71)⟩,⟨(R u91 (R u76 Z1428 76) 91),Z3420,(R Z5954 u68 68),(R Z7386 u119 119)⟩⟩,⟨⟨(R u76 (R (R Z612 u68 68) u75 75) 76),(R u101 Z1935 101),Z3820,(R Z6526 u119 119)⟩,⟨(R (R Z771 u71 71) u75 75),(R u116 Z2582 116),(R Z4824 u8 8),(R (R Z6872 u68 68) u119 119)⟩,⟨(R Z1223 u22 22),(R Z3181 u64 64),Z5340,(R Z7122 u71 71)⟩,⟨Z1510,Z3519,Z6038,Z7504⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z7525,(R u1 Z7 1),(R u1 Z7 1)⟩,(R Z1524 u22 22),Z3545,Z6070⟩,⟨(R Z642 u5 5),(R u37 Z1961 37),Z3835,(R Z6563 u119 119)⟩,⟨(R (R Z798 u8 8) u12 12),(R u116 (R u115 Z2680 115) 116),(R Z4836 u8 8),(R Z6891 u71 71)⟩,⟨Z1233,(R Z3209 u118 118),Z5351,(R Z7146 u71 71)⟩⟩,⟨⟨⟨(R (R (R Z163 u3 3) u8 8) u12 12),Z7706,(R (R (R Z163 u3 3) u8 8) u12 12),(R (R (R Z163 u3 3) u8 8) u12 12)⟩,(R u27 Z1571 27),Z3616,Z6178⟩,⟨Z681,(R u108 (R u106 Z2147 106) 108),Z3879,(R (R Z6732 u68 68) u71 71)⟩,⟨(R (R Z932 u66 66) u81 81),(R u54 Z2863 54),Z5071,Z6951⟩,⟨Z1321,Z3323,(R Z5429 u22 22),Z7230⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z1646,Z3666,(R Z6286 u119 119)⟩,⟨Z703,(R u111 (R u101 Z2317 101) 111),(R Z4756 u8 8),(R Z6769 u68 68)⟩,⟨(R (R (R u21 (R Z1066 u5 5) 21) u22 22) u53 53),(R u57 Z2953 57),Z5104,(R Z7037 u71 71)⟩,⟨(R (R u91 (R (R Z1393 u75 75) u83 83) 91) u123 123),Z3382,(R Z5591 u112 112),Z7332⟩⟩,⟨⟨(R (R Z481 u12 12) u42 42),(R (R (R Z1839 u35 35) u44 44) u52 52),Z3762,Z6454⟩,⟨Z723,Z2450,(R (R Z4802 u8 8) u22 22),(R Z6823 u68 68)⟩,⟨Z1168,(R u121 Z3137 121),(R Z5316 u22 22),(R Z7085 u71 71)⟩,⟨Z1470,Z3447,(R Z5974 u68 68),Z7424⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z7633,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,Z1543,Z3564,(R Z6102 u71 71)⟩,⟨(R Z668 u69 69),Z2016,Z3854,(R Z6665 u119 119)⟩,⟨Z806,(R u54 Z2764 54),(R (R Z4852 u8 8) u112 112),Z6905⟩,⟨Z1248,(R u128 (R u111 Z3240 111) 128),Z5361,Z7176⟩⟩,⟨⟨⟨(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R Z7757 u119 119),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38),(R (R (R (R Z271 u5 5) u8 8) u22 22) u38 38)⟩,(R u91 Z1592 91),Z3632,Z6202⟩,⟨Z685,(R u108 (R u106 Z2158 106) 108),Z3883,(R (R Z6737 u68 68) u71 71)⟩,⟨(R u27 Z941 27),(R u128 (R u116 Z2903 116) 128),Z5077,Z6972⟩,⟨Z1344,Z3341,(R Z5441 u22 22),(R Z7255 u119 119)⟩⟩,⟨⟨Z395,(R u128 Z1651 128),Z3690,Z6318⟩,⟨Z707,Z2339,(R Z4766 u8 8),(R Z6781 u68 68)⟩,⟨Z1135,(R u121 (R u106 Z2980 106) 121),Z5136,(R Z7047 u71 71)⟩,⟨(R u27 Z1399 27),Z3388,(R Z5636 u112 112),(R Z7341 u119 119)⟩⟩,⟨⟨(R (R Z485 u12 12) u42 42),(R u37 Z1882 37),Z3810,(R Z6486 u119 119)⟩,⟨Z729,(R u57 Z2497 57),(R (R (R Z4810 u8 8) u22 22) u124 124),(R Z6833 u68 68)⟩,⟨(R (R (R Z1199 u71 71) u83 83) u119 119),(R u121 Z3144 121),(R Z5326 u22 22),(R Z7107 u71 71)⟩,⟨(R Z1499 u85 85),Z3470,(R Z5998 u68 68),Z7434⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z7644,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1550,Z3589,(R Z6122 u71 71)⟩,⟨Z672,(R (R Z2035 u8 8) u38 38),Z3861,(R Z6715 u68 68)⟩,⟨(R u1 Z840 1),Z2814,(R (R Z4866 u8 8) u100 100),Z6917⟩,⟨Z1254,(R u128 Z3299 128),Z5371,Z7194⟩⟩,⟨⟨(R (R Z294 u66 66) u69 69),Z1623,Z3639,Z6234⟩,⟨Z689,Z2276,Z4307,(R (R (R Z6746 u68 68) u71 71) u119 119)⟩,⟨Z1003,(R u121 Z2931 121),Z5087,Z6982⟩,⟨Z1358,Z3355,(R Z5453 u22 22),Z7295⟩⟩,⟨⟨(R (R Z402 u68 68) u71 71),(R u37 (R u1 Z1677 1) 37),Z3696,Z6354⟩,⟨Z711,(R (R Z2354 u38 38) u42 42),(R Z4788 u8 8),(R (R Z6791 u68 68) u119 119)⟩,⟨(R (R Z1145 u85 85) u118 118),(R (R (R Z3073 u44 44) u52 52) u64 64),Z5196,(R Z7060 u71 71)⟩,⟨(R u91 Z1422 91),Z3415,(R Z5736 u112 112),(R Z7360 u119 119)⟩⟩,⟨⟨(R u108 (R u76 Z604 76) 108),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3816,Z6503⟩,⟨(R u111 Z754 111),(R u54 Z2558 54),(R (R Z4819 u8 8) u112 112),(R (R Z6846 u68 68) u119 119)⟩,⟨Z1208,(R u54 Z3175 54),(R Z5333 u112 112),(R (R Z7116 u71 71) u119 119)⟩,⟨Z1504,Z3495,(R (R Z6023 u68 68) u119 119),(R Z7451 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7665 u119 119),(R u1 Z43 1),(R u1 Z43 1)⟩,(R u27 Z1560 27),Z3603,(R Z6146 u71 71)⟩,⟨Z676,(R (R Z2060 u100 100) u103 103),Z3873,(R Z6721 u68 68)⟩,⟨(R Z904 u22 22),(R Z2830 u53 53),(R Z4899 u8 8),Z6934⟩,⟨(R u57 (R u27 Z1270 27) 57),(R u128 (R (R Z3316 u112 112) u124 124) 128),(R Z5415 u124 124),Z7209⟩⟩,⟨⟨Z320,(R Z1632 u64 64),Z3660,Z6254⟩,⟨Z699,(R u111 (R u101 Z2304 101) 111),(R Z4751 u8 8),(R (R Z6762 u68 68) u119 119)⟩,⟨(R u116 Z1033 116),(R (R u121 (R Z2945 u113 113) 121) u123 123),(R Z5096 u22 22),(R Z6999 u119 119)⟩,⟨(R u27 Z1377 27),Z3375,Z5517,(R Z7305 u119 119)⟩⟩,⟨⟨(R u1 Z411 1),(R Z1735 u38 38),Z3749,Z6378⟩,⟨Z715,(R (R u111 (R (R Z2430 u103 103) u107 107) 111) u112 112),(R Z4797 u8 8),(R (R Z6804 u68 68) u119 119)⟩,⟨(R u21 Z1151 21),(R u57 Z3112 57),Z5235,(R Z7072 u71 71)⟩,⟨Z1447,Z3441,(R (R Z5958 u68 68) u71 71),Z7403⟩⟩,⟨⟨Z618,(R u101 Z1936 101),Z3823,Z6538⟩,⟨Z777,(R u116 Z2583 116),(R Z4826 u8 8),(R Z6885 u71 71)⟩,⟨(R (R Z1224 u8 8) u22 22),(R u128 Z3187 128),Z5341,(R (R Z7126 u71 71) u119 119)⟩,⟨Z1512,Z3521,Z6042,Z7506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z7529 u119 119),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1534,Z3546,Z6078⟩,⟨(R Z643 u5 5),(R u37 Z1962 37),Z3837,Z6606⟩,⟨(R (R Z799 u8 8) u12 12),(R u116 Z2686 116),(R Z4838 u8 8),(R Z6893 u71 71)⟩,⟨Z1238,Z3211,Z5352,(R (R Z7150 u71 71) u119 119)⟩⟩,⟨⟨⟨Z247,(R Z7710 u119 119),Z247,Z247⟩,(R u27 Z1572 27),Z3618,Z6186⟩,⟨Z682,(R u108 (R u106 Z2154 106) 108),Z3880,(R (R Z6733 u68 68) u71 71)⟩,⟨(R (R Z933 u66 66) u81 81),Z2869,(R Z5073 u22 22),Z6953⟩,⟨Z1324,Z3326,(R Z5431 u22 22),(R Z7236 u119 119)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R u128 Z1647 128),Z3668,Z6302⟩,⟨Z704,Z2329,(R Z4757 u8 8),(R Z6771 u68 68)⟩,⟨(R (R (R u21 (R Z1067 u5 5) 21) u22 22) u53 53),(R u121 Z2977 121),Z5109,(R Z7038 u71 71)⟩,⟨(R u27 Z1395 27),Z3384,Z5592,Z7333⟩⟩,⟨⟨(R (R Z482 u12 12) u42 42),(R (R (R Z1843 u35 35) u44 44) u52 52),Z3763,Z6462⟩,⟨Z724,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z4806 u8 8) u22 22) u112 112),(R (R Z6827 u68 68) u119 119)⟩,⟨(R (R (R Z1195 u71 71) u83 83) u85 85),(R u121 Z3138 121),(R (R Z5320 u22 22) u112 112),(R Z7087 u71 71)⟩,⟨Z1476,Z3449,(R Z5982 u68 68),Z7426⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z7635,(R u1 Z36 1),(R u1 Z36 1)⟩,Z1546,Z3566,(R Z6106 u71 71)⟩,⟨(R (R Z669 u69 69) u73 73),Z2028,Z3858,(R Z6666 u119 119)⟩,⟨(R u76 Z808 76),(R u54 (R (R (R Z2776 u22 22) u38 38) u53 53) 54),(R Z4855 u8 8),Z6907⟩,⟨Z1249,(R u128 (R u111 Z3247 111) 128),Z5362,Z7180⟩⟩,⟨⟨⟨(R (R (R Z272 u5 5) u22 22) u38 38),(R Z7806 u119 119),(R (R (R Z272 u5 5) u22 22) u38 38),(R (R (R Z272 u5 5) u22 22) u38 38)⟩,(R u91 Z1598 91),Z3633,Z6210⟩,⟨Z686,(R u108 (R u106 Z2159 106) 108),(R Z4043 u8 8),(R (R Z6738 u68 68) u71 71)⟩,⟨Z989,(R u116 Z2904 116),(R Z5081 u112 112),Z6974⟩,⟨Z1350,Z3351,(R Z5442 u22 22),(R Z7270 u119 119)⟩⟩,⟨⟨Z399,(R u128 Z1652 128),Z3691,Z6326⟩,⟨Z708,Z2345,(R Z4772 u8 8),(R Z6782 u68 68)⟩,⟨Z1138,(R u121 (R u106 Z2982 106) 121),Z5146,(R (R Z7051 u71 71) u119 119)⟩,⟨(R u27 Z1401 27),Z3390,(R Z5656 u112 112),Z7345⟩⟩,⟨⟨(R u76 Z497 76),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z3811,Z6494⟩,⟨Z735,(R (R Z2511 u51 51) u53 53),(R Z4813 u8 8),(R (R Z6837 u68 68) u119 119)⟩,⟨(R (R (R (R Z1200 u71 71) u83 83) u85 85) u119 119),(R u121 Z3150 121),Z5327,(R Z7108 u71 71)⟩,⟨Z1500,Z3472,(R Z6006 u68 68),Z7436⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7646,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1551,Z3591,(R Z6126 u71 71)⟩,⟨Z673,Z2053,Z3862,(R Z6716 u68 68)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2827 u51 51) u53 53),(R (R Z4883 u8 8) u112 112),Z6920⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u128 Z3305 128),Z5372,(R Z7200 u119 119)⟩⟩,⟨⟨(R (R Z295 u66 66) u69 69),(R Z1628 u64 64),Z3641,Z6238⟩,⟨Z690,(R u37 Z2281 37),(R Z4355 u22 22),(R Z6752 u68 68)⟩,⟨Z1026,(R u121 Z2934 121),(R Z5088 u22 22),Z6984⟩,⟨(R u27 Z1363 27),Z3359,(R Z5462 u22 22),Z7296⟩⟩,⟨⟨(R Z403 u71 71),(R u37 (R u1 Z1678 1) 37),Z3742,Z6358⟩,⟨Z712,(R (R Z2355 u38 38) u42 42),(R (R Z4789 u8 8) u100 100),(R Z6796 u68 68)⟩,⟨(R (R Z1146 u85 85) u118 118),(R (R Z3076 u44 44) u52 52),(R Z5205 u124 124),(R Z7062 u71 71)⟩,⟨(R u91 (R u76 Z1423 76) 91),Z3417,Z5907,Z7371⟩⟩,⟨⟨(R u108 (R u76 Z607 76) 108),(R u101 Z1932 101),Z3817,Z6510⟩,⟨(R u111 Z760 111),(R u54 Z2560 54),(R Z4822 u8 8),(R Z6857 u68 68)⟩,⟨Z1210,(R u54 Z3176 54),Z5336,(R Z7118 u71 71)⟩,⟨Z1506,Z3496,(R Z6030 u71 71),(R Z7466 u119 119)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),(R Z7676 u119 119),(R u1 Z44 1),(R u1 Z44 1)⟩,(R u27 Z1564 27),Z3613,(R (R Z6162 u71 71) u119 119)⟩,⟨Z677,(R (R (R Z2062 u100 100) u103 103) u112 112),Z3874,(R Z6723 u68 68)⟩,⟨(R Z906 u22 22),(R (R Z2832 u51 51) u53 53),(R (R Z4901 u8 8) u124 124),Z6936⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3317,(R Z5416 u124 124),(R Z7213 u119 119)⟩⟩,⟨⟨(R (R (R Z321 u3 3) u5 5) u8 8),Z1634,Z3661,Z6262⟩,⟨Z700,(R u101 Z2311 101),(R (R Z4753 u8 8) u22 22),(R Z6764 u68 68)⟩,⟨(R (R Z1036 u68 68) u83 83),(R u57 Z2948 57),(R Z5098 u22 22),Z7010⟩,⟨(R u91 Z1378 91),Z3376,(R Z5547 u100 100),Z7310⟩⟩,⟨⟨(R u1 Z415 1),(R (R Z1737 u38 38) u42 42),Z3756,(R Z6393 u119 119)⟩,⟨Z717,(R (R u111 (R Z2432 u103 103) 111) u112 112),(R (R Z4799 u8 8) u22 22),(R Z6818 u68 68)⟩,⟨(R u21 Z1152 21),(R u57 Z3118 57),(R Z5313 u22 22),(R Z7074 u71 71)⟩,⟨(R u21 Z1455 21),Z3443,(R Z5962 u68 68),Z7405⟩⟩,⟨⟨Z628,(R u101 Z1938 101),Z3824,Z6546⟩,⟨Z781,(R (R Z2592 u113 113) u118 118),(R Z4827 u8 8),(R Z6886 u71 71)⟩,⟨(R (R Z1225 u8 8) u22 22),(R u128 Z3188 128),(R Z5345 u112 112),(R Z7129 u71 71)⟩,⟨Z1513,Z3522,Z6054,Z7512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16974 ok16974)
