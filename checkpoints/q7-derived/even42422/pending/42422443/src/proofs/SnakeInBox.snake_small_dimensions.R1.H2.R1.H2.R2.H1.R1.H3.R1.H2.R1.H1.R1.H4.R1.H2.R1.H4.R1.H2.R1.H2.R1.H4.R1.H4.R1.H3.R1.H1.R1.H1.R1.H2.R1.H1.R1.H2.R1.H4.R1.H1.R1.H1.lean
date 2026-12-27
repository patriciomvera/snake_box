import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s25074 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3342685) (lf 57349) (lf 57349)) (node (lf 101166412513416) (lf 136355548954736) (lf 101166412513416) (lf 101166412513416)) (node (lf 1646665) (lf 114359142055956) (lf 1646665) (lf 1646665)) (lf 141303419363565)) (node (node (lf 1155085) (lf 878297595049787416) (lf 1155085) (lf 1155085)) (node (lf 35737416622121) (lf 8855301941074556616748) (lf 35737416622121) (lf 35737416622121)) (node (lf 132506252353741) (lf 129755526299716) (lf 132506252353741) (lf 132506252353741)) (lf 17114816747)) (node (node (lf 14429642887) (lf 963877535526600768) (lf 14429642887) (lf 14429642887)) (node (lf 16711622809) (lf 7674476113383164837896) (lf 16711622809) (lf 16711622809)) (lf 8389353557) (lf 141304359002305)) (node (node (lf 12819112095) (lf 125354795368476) (lf 12819112095) (lf 12819112095)) (node (lf 17114325151) (lf 103363488743436) (lf 17114325151) (lf 17114325151)) (lf 16846266603) (lf 3309861))) (node (node (node (lf 872488965) (lf 3342703) (lf 872488965) (lf 872488965)) (node (lf 4094042157) (lf 9150593950447406153752) (lf 4094042157) (lf 4094042157)) (node (lf 14027399305) (lf 107762877497376) (lf 14027399305) (lf 14027399305)) (lf 1666398940121808978)) (node (node (lf 95668115988614) (lf 1144021518205829148) (lf 95668115988614) (lf 95668115988614)) (node (lf 106114751766697) (lf 9372026947921477763116) (lf 106114751766697) (lf 106114751766697)) (node (lf 1744981) (lf 140750776959046) (lf 1744981) (lf 1744981)) (lf 141304224768189)) (node (node (lf 101715631349909) (lf 1008922877850550356) (lf 101715631349909) (lf 101715631349909)) (node (lf 68723839311917) (lf 7231916385199915925512) (lf 68723839311917) (lf 68723839311917)) (lf 15101206689) (lf 9482770506747171700928)) (node (node (lf 10625612834976808796184) (lf 138549740404776) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 141300197744829) (lf 129751768203276) (lf 141300197744829) (lf 141300197744829)) (lf 139104127639781) (lf 3473717))) (node (node (node (lf 882786900221427845) (lf 3539321) (lf 882786900221427845) (lf 882786900221427845)) (node (lf 129754184654988) (lf 8412724189696705167388) (lf 129754184654988) (lf 129754184654988)) (node (lf 1925315) (lf 107763951239216) (lf 1925315) (lf 1925315)) (lf 7852564565)) (node (node (lf 83417800140907063963435012) (lf 878304193461829676) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134152768102548) (lf 8486367067296275890234) (lf 134152768102548) (lf 134152768102548)) (lf 15101255893) (lf 141304358985967)) (node (node (lf 102265185861778) (lf 1035953271707844708) (lf 102265185861778) (lf 102265185861778)) (node (lf 139101174472885) (lf 129751499767816) (lf 139101174472885) (lf 139101174472885)) (lf 7852630117) (lf 3326217)) (node (node (lf 15235080355) (lf 105565196386356) (lf 15235080355) (lf 15235080355)) (node (lf 9445602264933595480224) (lf 107761669537806) (lf 9445602264933595480224) (lf 9445602264933595480224)) (lf 69826572574823) (lf 3440961))) (node (node (node (lf 13356032135) (lf 13087653934) (lf 13356032135) (lf 13356032135)) (node (lf 91277957943850287122137102) (lf 9298113868637915480104) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 14027448519) (lf 140749300564016) (lf 14027448519) (lf 14027448519)) (lf 1693423836756607032)) (node (node (lf 7822122132367603810436) (lf 878304193998700596) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 8120639541) (lf 8412724220483030745172) (lf 8120639541) (lf 8120639541)) (lf 16711950537) (lf 70927023743073)) (node (node (lf 10805813389) (lf 98966247473176) (lf 10805813389) (lf 10805813389)) (node (lf 4362592287) (lf 6493974566855176880140) (lf 4362592287) (lf 4362592287)) (lf 127008828350631) (lf 3227925)) (node (node (lf 15503532199) (lf 138551887888456) (lf 15503532199) (lf 15503532199)) (node (lf 11953940565910645915652) (lf 140747018862606) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 9372026984762365821102) (lf 3178833)))) (node (node (node (node (lf 1106053) (lf 3408231) (lf 1106053) (lf 1106053)) (node (lf 163834346553388) (lf 139654620758136) (lf 163834346553388) (lf 163834346553388)) (node (lf 44535120437257) (lf 140747421515796) (lf 44535120437257) (lf 44535120437257)) (lf 141303419363505)) (node (node (lf 1206988891270258692) (lf 954870333587488792) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 62126769446957) (lf 8486403088396713525292) (lf 62126769446957) (lf 62126769446957)) (node (lf 1080978823360118984) (lf 130855037943876) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 16846119099)) (node (node (lf 31338296188937) (lf 1135014321366990912) (lf 31338296188937) (lf 31338296188937)) (node (lf 12819341499) (lf 7231763262812585050120) (lf 12819341499) (lf 12819341499)) (lf 8389304349) (lf 141304358904033)) (node (node (lf 12819095695) (lf 139648446742556) (lf 12819095695) (lf 12819095695)) (node (lf 70922862567473) (lf 8707745985290935238668) (lf 70922862567473) (lf 70922862567473)) (lf 1941613) (lf 3162411))) (node (node (node (lf 1409392645) (lf 3391859) (lf 1409392645) (lf 1409392645)) (node (lf 59927477755949) (lf 7084306414808068325404) (lf 59927477755949) (lf 59927477755949)) (node (lf 876623) (lf 114359947362336) (lf 876623) (lf 876623)) (lf 2056419)) (node (node (lf 927837191354310790) (lf 1026927928028200990) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 8855301943827497320616) (lf 7084360467899201519662) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14295916741) (lf 130855843250256) (lf 14295916741) (lf 14295916741)) (lf 141304224653501)) (node (node (lf 101715631349897) (lf 1135023667417153620) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723570745373) (lf 103363220307976) (lf 68723570745373) (lf 68723570745373)) (lf 6913040483) (lf 9482761497348356702400)) (node (node (lf 106113677910173) (lf 105564659515436) (lf 106113677910173) (lf 106113677910173)) (node (lf 106115557171377) (lf 5903624714399380570126) (lf 106115557171377) (lf 106115557171377)) (lf 132507057823917) (lf 3424567))) (node (node (node (lf 2617319431) (lf 3416479) (lf 2617319431) (lf 2617319431)) (node (lf 1433647) (lf 7084324435803647606824) (lf 1433647) (lf 1433647)) (node (lf 15906513101) (lf 7674737344151785357360) (lf 15906513101) (lf 15906513101)) (lf 16712114405)) (node (node (lf 83418980840616371656237060) (lf 1008913530458210348) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516135) (lf 9298185936127558189114) (lf 516135) (lf 516135)) (lf 15101255881) (lf 1153061709118554302)) (node (node (lf 119859250970770) (lf 1144039662764933220) (lf 119859250970770) (lf 119859250970770)) (node (lf 103915996946589) (lf 130851011411976) (lf 103915996946589) (lf 103915996946589)) (lf 134706081079493) (lf 3260685)) (node (node (lf 6778429481) (lf 139650057355316) (lf 6778429481) (lf 6778429481)) (node (lf 581699) (lf 8707754993589701623822) (lf 581699) (lf 581699)) (lf 110621361578709332567834702) (lf 3195205))) (node (node (node (lf 9740205143286557491204) (lf 13423370312) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 131404458762415) (lf 8855220876281263800364) (lf 131404458762415) (lf 131404458762415)) (node (lf 13893165199) (lf 9445615774628938547260) (lf 13893165199) (lf 13893165199)) (lf 16712114361)) (node (node (lf 7822230220957885309060) (lf 1008913530995081268) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3825541145) (lf 9298240000213807661152) (lf 3825541145) (lf 3825541145)) (lf 1117015867253227720) (lf 70926889590881)) (node (node (lf 12684861581) (lf 136349643374616) (lf 12684861581) (lf 12684861581)) (node (lf 4228243487) (lf 87970325725196) (lf 4228243487) (lf 4228243487)) (lf 127008761233574) (lf 3473689)) (node (node (lf 8486285992611741450374) (lf 131955623329876) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 8412670170696942895236) (lf 87970862596116) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 70926084202605) (lf 3342673)))) (node (node (node (node (lf 1204359) (lf 3195245) (lf 1204359) (lf 1204359)) (node (lf 3288702989) (lf 7084324427007554584600) (lf 3288702989) (lf 3288702989)) (node (lf 13490512069) (lf 8781713109969049321492) (lf 13490512069) (lf 13490512069)) (lf 132507057660081)) (node (node (lf 112161730035853) (lf 1116999920173121560) (lf 112161730035853) (lf 112161730035853)) (node (lf 11216124835161333678124) (lf 9298167914032467279916) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 1728595) (lf 114362497499206) (lf 1728595) (lf 1728595)) (lf 8389615677)) (node (node (lf 10330428900450345598984) (lf 1008916280780783688) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 35738222026805) (lf 6493920521460625080328) (lf 35738222026805) (lf 35738222026805)) (lf 1567320846086340636) (lf 141304224751841)) (node (node (lf 53328528793629) (lf 94569274638376) (lf 53328528793629) (lf 53328528793629)) (node (lf 96716463925156082222497824) (lf 8707754992490189996044) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 68727060930605) (lf 3326251))) (node (node (node (lf 4630683653) (lf 3539315) (lf 4630683653) (lf 4630683653)) (node (lf 7315234829) (lf 9297915703657241051164) (lf 7315234829) (lf 7315234829)) (node (lf 1695949) (lf 130852622024736) (lf 1695949) (lf 1695949)) (lf 2007157)) (node (node (lf 1220755) (lf 900827139132686376) (lf 1220755) (lf 1220755)) (node (lf 1080969475564863656) (lf 7084387492795500675124) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 1098995421161226388) (lf 1933420) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1153060609606975676)) (node (node (lf 6789122479188201341064) (lf 1080981571400237142) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 106115557187757) (lf 107761266884616) (lf 106115557187757) (lf 106115557187757)) (lf 15772475619) (lf 3318163)) (node (node (lf 123708011454621) (lf 125355869110316) (lf 123708011454621) (lf 123708011454621)) (node (lf 141300197728417) (lf 87970459942926) (lf 141300197728417) (lf 141300197728417)) (lf 9298240007368016167116) (lf 3391803))) (node (node (node (lf 9597689991) (lf 3441023) (lf 9597689991) (lf 9597689991)) (node (lf 26941189316623) (lf 8855220874082240544808) (lf 26941189316623) (lf 26941189316623)) (node (lf 15906480269) (lf 114361021104176) (lf 15906480269) (lf 15906480269)) (lf 16980549845)) (node (node (lf 86321931657349) (lf 1116999921515298860) (lf 86321931657349) (lf 86321931657349)) (node (lf 1515687) (lf 9298185939426093072448) (lf 1515687) (lf 1515687)) (lf 14430052505) (lf 2105473)) (node (node (lf 2214830101) (lf 1135039060579942512) (lf 2214830101) (lf 2214830101)) (node (lf 7084401006900703232156) (lf 5903624713299868942348) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 134155788370116) (lf 3211535)) (node (node (lf 1315106070263595012) (lf 123158187999296) (lf 1315106070263595012) (lf 1315106070263595012)) (node (lf 1630403) (lf 8707800029585975410702) (lf 1630403) (lf 1630403)) (lf 132507192058031) (lf 3342661))) (node (node (node (lf 110512261111941) (lf 15302418532) (lf 110512261111941) (lf 110512261111941)) (node (lf 855780697969049742) (lf 8264952087519248678956) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 62128917192777) (lf 129754989428796) (lf 62128917192777) (lf 62128917192777)) (lf 8523849851)) (node (node (lf 5838725143) (lf 1135014320561684532) (lf 5838725143) (lf 5838725143)) (node (lf 12416622761) (lf 9298276031209849946212) (lf 12416622761) (lf 12416622761)) (lf 1117015867118911640) (lf 70926889394241)) (node (node (lf 103914386137229) (lf 94568469331996) (lf 103914386137229) (lf 103914386137229)) (node (lf 12953575599) (lf 6936768482219049484300) (lf 12953575599) (lf 12953575599)) (lf 7449976939) (lf 3490079)) (node (node (lf 3825606697) (lf 125359358771296) (lf 3825606697) (lf 3825606697)) (node (lf 98530627489893313900199942) (lf 8781442893991406600212) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 70926084202545) (lf 3473751)))) (node (node (node (node (lf 1597587) (lf 3342701) (lf 1597587) (lf 1597587)) (node (lf 892973) (lf 9297996766251510611992) (lf 892973) (lf 892973)) (node (lf 13490512009) (lf 8707655924293503942688) (lf 13490512009) (lf 13490512009)) (lf 1153054011731607728)) (node (node (lf 1216014783430647814) (lf 878297595318222876) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 132503030849709) (lf 9298185928430976794668) (lf 132503030849709) (lf 132503030849709)) (node (lf 14430150867) (lf 130855172161606) (lf 14430150867) (lf 14430150867)) (lf 8389566573)) (node (node (lf 88520954929289) (lf 1117002671837872200) (lf 88520954929289) (lf 88520954929289)) (node (lf 68723570860085) (lf 81372987424776) (lf 68723570860085) (lf 68723570860085)) (lf 6510223393) (lf 141304224555201)) (node (node (lf 35736342732825) (lf 123156577386536) (lf 35736342732825) (lf 35736342732825)) (node (lf 96718788228421268019740704) (lf 1146892) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 13429788193594314407980) (lf 3309873))) (node (node (node (lf 13221568645) (lf 3424633) (lf 13221568645) (lf 13221568645)) (node (lf 130304007577741) (lf 8855247889082935050268) (lf 130304007577741) (lf 130304007577741)) (node (lf 1695939) (lf 140748226822176) (lf 1695939) (lf 1695939)) (lf 8121131061)) (node (node (lf 29139004497941) (lf 1080971124227833896) (lf 29139004497941) (lf 29139004497941)) (node (lf 103916265447573) (lf 9371783757939645825076) (lf 103916265447573) (lf 103916265447573)) (node (lf 188022327394326) (lf 140753327095916) (lf 188022327394326) (lf 188022327394326)) (lf 2089087)) (node (node (lf 14698127507) (lf 1080987068958376032) (lf 14698127507) (lf 14698127507)) (node (lf 103916399599773) (lf 114358336749576) (lf 103916399599773) (lf 103916399599773)) (lf 59930162520133) (lf 3178761)) (node (node (lf 8265006124671624773784) (lf 139649520484396) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 141300197630113) (lf 96766553096206) (lf 141300197630113) (lf 141300197630113)) (lf 9298226494919463764140) (lf 3326269))) (node (node (node (lf 10134610055) (lf 13087506460) (lf 10134610055) (lf 10134610055)) (node (lf 4228243471) (lf 8265006128515753967656) (lf 4228243471) (lf 4228243471)) (node (lf 5436465167) (lf 129754184122416) (lf 5436465167) (lf 5436465167)) (lf 16443416757)) (node (node (lf 117110136316053) (lf 1008913530592428078) (lf 117110136316053) (lf 117110136316053)) (node (lf 1368215) (lf 9372026958916594040896) (lf 1368215) (lf 1368215)) (lf 15101239449) (lf 70927023841345)) (node (node (lf 1946329101) (lf 1144052856904466556) (lf 1946329101) (lf 1946329101)) (node (lf 9298010295745849426076) (lf 7674512144379207122956) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 61029808365639) (lf 3326223)) (node (node (lf 6912598055) (lf 139650862661696) (lf 6912598055) (lf 6912598055)) (node (lf 55531042054213) (lf 130851414065166) (lf 55531042054213) (lf 55531042054213)) (lf 140203773255855) (lf 3457353))) (node (node (node (lf 900812293645844612) (lf 16913031292) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1071961176664227982) (lf 9297996777246626889772) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1513271053890756686) (lf 108864805060676) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 17114833147)) (node (node (lf 10671546515) (lf 1080971125435793466) (lf 10671546515) (lf 10671546515)) (node (lf 12953526425) (lf 9372081028500401651824) (lf 12953526425) (lf 12953526425)) (lf 1794259) (lf 70926084087873)) (node (node (lf 34636831121423) (lf 105563585773596) (lf 34636831121423) (lf 34636831121423)) (node (lf 12819325087) (lf 96766418878476) (lf 12819325087) (lf 12819325087)) (lf 876643) (lf 3326241)) (node (node (lf 97318121824393) (lf 138553498501216) (lf 97318121824393) (lf 97318121824393)) (node (lf 7896134315035445444742) (lf 108861583835156) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129722499121) (lf 3195229))))) (node (node (node (node (node (lf 155653) (lf 3318163) (lf 155653) (lf 155653)) (node (lf 101166882300040) (lf 138554572243056) (lf 101166882300040) (lf 101166882300040)) (node (lf 44535120453701) (lf 1212436) (lf 44535120453701) (lf 44535120453701)) (lf 132507192107217)) (node (node (lf 147336437276676) (lf 878300893584719896) (lf 147336437276676) (lf 147336437276676)) (node (lf 62125695688745) (lf 9150449846254446313516) (lf 62125695688745) (lf 62125695688745)) (node (lf 132506252353737) (lf 130855037943876) (lf 132506252353737) (lf 132506252353737)) (lf 17114816731)) (node (node (lf 1253401) (lf 1008913531800387648) (lf 1253401) (lf 1253401)) (node (lf 9150449853405299277976) (lf 76974940848136) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 8389402709) (lf 141304358969585)) (node (node (lf 88521357582479) (lf 131951865233436) (lf 88521357582479) (lf 88521357582479)) (node (lf 1581121) (lf 8707709956493916209164) (lf 1581121) (lf 1581121)) (lf 16040943843) (lf 3326245))) (node (node (node (lf 1409359877) (lf 3441009) (lf 1409359877) (lf 1409359877)) (node (lf 3288702989) (lf 6346436651858344083484) (lf 3288702989) (lf 3288702989)) (node (lf 936859236700815496) (lf 107762877497376) (lf 936859236700815496) (lf 936859236700815496)) (lf 2056437)) (node (node (lf 113260302033030) (lf 878296495940796446) (lf 113260302033030) (lf 113260302033030)) (node (lf 132503030833321) (lf 9298276000423524368428) (lf 132503030833321) (lf 132503030833321)) (node (lf 5704933445) (lf 9445795924111591833670) (lf 5704933445) (lf 5704933445)) (lf 139105067180221)) (node (node (lf 10805780629) (lf 1026937276360065108) (lf 10805780629) (lf 10805780629)) (node (lf 68723839311901) (lf 96766150443016) (lf 68723839311901) (lf 68723839311901)) (lf 17248821409) (lf 9482770506747171569856)) (node (node (lf 10625756950164884652056) (lf 139649252048936) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 106115691323553) (lf 130851279847436) (lf 106115691323553) (lf 106115691323553)) (lf 130307900350637) (lf 3522869))) (node (node (node (lf 1105927) (lf 3187075) (lf 1105927) (lf 1105927)) (node (lf 1062952877965025420) (lf 8855464061865049227292) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 1925339) (lf 107763951239216) (lf 1925339) (lf 1925339)) (lf 7852564533)) (node (node (lf 83418980732527781374738436) (lf 900827139401121836) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 134153036538004) (lf 9371810782835944980538) (lf 134153036538004) (lf 134153036538004)) (lf 14430150857) (lf 141304358985919)) (node (node (lf 119857371906194) (lf 1080989267981631588) (lf 119857371906194) (lf 119857371906194)) (node (lf 106115557073053) (lf 130851011411976) (lf 106115557073053) (lf 106115557073053)) (lf 7315693637) (lf 3178765)) (node (node (lf 15167963299) (lf 123157382692916) (lf 15167963299) (lf 15167963299)) (node (lf 9445602264933327044768) (lf 8707745986390446866446) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 62129856897071) (lf 3522881))) (node (node (node (lf 1122313) (lf 13087703092) (lf 1122313) (lf 1122313)) (node (lf 97318524477583) (lf 8855446054063609479208) (lf 97318524477583) (lf 97318524477583)) (node (lf 16040730831) (lf 7305793462074738245692) (lf 16040730831) (lf 16040730831)) (lf 206716307144760)) (node (node (lf 7822230220957885309074) (lf 878307492533633076) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 4362543145) (lf 8855464092651374805076) (lf 4362543145) (lf 4362543145)) (lf 15101141145) (lf 70927023743041)) (node (node (lf 12684894365) (lf 105563317338136) (lf 12684894365) (lf 12684894365)) (node (lf 8523358271) (lf 6936696424625011425292) (lf 8523358271) (lf 8523358271)) (lf 131407143297191) (lf 3277077)) (node (node (lf 11745419427) (lf 139651399532616) (lf 11745419427) (lf 11745419427)) (node (lf 8412670172896167502018) (lf 6936696429023057936404) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 9372026984762097385646) (lf 3211601)))) (node (node (node (node (lf 1204357) (lf 3424615) (lf 1204357) (lf 1204357)) (node (lf 1417261) (lf 139654889193596) (lf 1417261) (lf 1417261)) (node (lf 1477224663142154308) (lf 129752305074196) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 132507191877809)) (node (node (lf 94568470126724) (lf 1008913529116033048) (lf 94568470126724) (lf 94568470126724)) (node (lf 62126769446953) (lf 8855337969871575646252) (lf 62126769446953) (lf 62126769446953)) (node (lf 1080987069898670284) (lf 140750642741316) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 9372081034554964132026)) (node (node (lf 10330320810210796666888) (lf 1144021520621748288) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 16845873339) (lf 78074452492296) (lf 16845873339) (lf 16845873339)) (lf 1567320846489043028) (lf 141304358904001)) (node (node (lf 855771900802154638) (lf 92369580261406) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 70922862567457) (lf 8781532961585907662860) (lf 70922862567457) (lf 70922862567457)) (lf 62129722712165) (lf 3195179))) (node (node (node (lf 106501) (lf 3424627) (lf 106501) (lf 106501)) (node (lf 59926672416781) (lf 7822176177757792567324) (lf 59926672416781) (lf 59926672416781)) (node (lf 745539) (lf 114359947362336) (lf 745539) (lf 745539)) (lf 2056403)) (node (node (lf 1204243) (lf 1080971123556745246) (lf 1204243) (lf 1204243)) (node (lf 1080961229026328744) (lf 7084387489496965791790) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 14295916693) (lf 129756331606096) (lf 14295916693) (lf 14295916693)) (lf 139104664527037)) (node (node (lf 10805780617) (lf 1144030866671910996) (lf 10805780617) (lf 10805780617)) (node (lf 95507501207548606221221916) (lf 8781496930589865377800) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 15504023779) (lf 3162371)) (node (node (lf 106113677910169) (lf 109962706092076) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115557171361) (lf 81373390077966) (lf 106115557171361) (lf 106115557171361)) (lf 139104396091565) (lf 3506487))) (node (node (node (lf 4764803079) (lf 3359103) (lf 4764803079) (lf 4764803079)) (node (lf 4228259887) (lf 8264916056523206393896) (lf 4228259887) (lf 4228259887)) (node (lf 14027432077) (lf 108863462883376) (lf 14027432077) (lf 14027432077)) (lf 16712114389)) (node (node (lf 86321931657363) (lf 1026927928967725100) (lf 86321931657363) (lf 86321931657363)) (node (lf 516119) (lf 9298194943326812946490) (lf 516119) (lf 516119)) (lf 16711950551) (lf 140754603163838)) (node (node (lf 1286173) (lf 1080990367493259366) (lf 1286173) (lf 1286173)) (node (lf 139100905971885) (lf 140746616209416) (lf 139100905971885) (lf 139100905971885)) (lf 1099008066820260036) (lf 3293453)) (node (node (lf 6778429485) (lf 105565599039546) (lf 6778429485) (lf 6778429485)) (node (lf 680003) (lf 8781541969884674048014) (lf 680003) (lf 680003)) (lf 110620845065368920025317422) (lf 3227973))) (node (node (node (lf 9740205152082650513412) (lf 14228676692) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 6862999537914772619308) (lf 131403519221903) (lf 131403519221903)) (node (lf 16040714383) (lf 108864268189756) (lf 16040714383) (lf 16040714383)) (lf 17249018041)) (node (node (lf 2080579607) (lf 1026927929504596020) (lf 2080579607) (lf 2080579607)) (node (lf 8120639529) (lf 9372063005305799114848) (lf 8120639529) (lf 8120639529)) (lf 1008923978503880856) (lf 70926889590849)) (node (node (lf 88521223348365) (lf 138548666662936) (lf 88521223348365) (lf 88521223348365)) (node (lf 8523341871) (lf 87970325725196) (lf 8523341871) (lf 8523341871)) (lf 130857387475110) (lf 3490073)) (node (node (lf 1384489) (lf 138552693194836) (lf 1384489) (lf 1384489)) (node (lf 8412670172895966150788) (lf 8781370836397368541204) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 62129856946257) (lf 3359063)))) (node (node (node (node (lf 1335431) (lf 3244397) (lf 1335431) (lf 1335431)) (node (lf 7315267629) (lf 8855211858086892765208) (lf 7315267629) (lf 7315267629)) (node (lf 110514274869385) (lf 7231916398394055458848) (lf 110514274869385) (lf 110514274869385)) (lf 141303419117745)) (node (node (lf 918828892453707908) (lf 1135014318682636312) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11216124835161333661736) (lf 9371954890327439704108) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 5839167571) (lf 8707800060372300988486) (lf 5839167571) (lf 5839167571)) (lf 8658067565)) (node (node (lf 10330428900450345582600) (lf 1026930679290298440) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 35738222026797) (lf 7305577260705321746440) (lf 35738222026797) (lf 35738222026797)) (lf 1567320846488993820) (lf 141304224751809)) (node (node (lf 35736342749209) (lf 95668786282536) (lf 35736342749209) (lf 35736342749209)) (node (lf 96718788228421268288241712) (lf 114358605185036) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 68726792429613) (lf 3440943))) (node (node (node (lf 565253) (lf 3252619) (lf 565253) (lf 565253)) (node (lf 59927477723149) (lf 7084333436405832597532) (lf 59927477723149) (lf 59927477723149)) (node (lf 1679555) (lf 140748226822176) (lf 1679555) (lf 1679555)) (lf 8389599349)) (node (node (lf 1237139) (lf 954870334661230632) (lf 1237139) (lf 1237139)) (node (lf 1482805) (lf 7379535397975390371892) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 1949806) (lf 1761367) (lf 1761367)) (lf 1153060609606910140)) (node (node (lf 10671595667) (lf 1135024766928781398) (lf 10671595667) (lf 10671595667)) (node (lf 106115557187741) (lf 8707745983091911983112) (lf 106115557187741) (lf 106115557187741)) (lf 15504007331) (lf 3514795)) (node (node (lf 123708011454617) (lf 131952938975276) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115288670369) (lf 87970459942926) (lf 106115288670369) (lf 106115288670369)) (lf 9298240007368016167084) (lf 3522875))) (node (node (node (lf 10134560903) (lf 3473791) (lf 10134560903) (lf 10134560903)) (node (lf 61026184060943) (lf 7084360464600666636328) (lf 61026184060943) (lf 61026184060943)) (node (lf 1695823) (lf 114361021104176) (lf 1695823) (lf 1695823)) (lf 16980549813)) (node (node (lf 99516339658901) (lf 1144021519279570988) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515671) (lf 9298194946625347829824) (lf 1515671) (lf 1515671)) (lf 16711868569) (lf 70927023841401)) (node (node (lf 2214830093) (lf 1144046259834699888) (lf 2214830093) (lf 2214830093)) (node (lf 9298023808194401697964) (lf 6493920523659648335884) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 1099008066820260036) (lf 3244303)) (node (node (lf 10773348927599370633220) (lf 131954281152576) (lf 10773348927599370633220) (lf 10773348927599370633220)) (node (lf 1728707) (lf 8781587005880947834894) (lf 1728707) (lf 1728707)) (lf 140203907735727) (lf 3162439))) (node (node (node (lf 110512261243017) (lf 15436636262) (lf 110512261243017) (lf 110512261243017)) (node (lf 1071961176731410598) (lf 8412526040109193527340) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 12396716473473078771784) (lf 130854501072956) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 8389615675)) (node (node (lf 10671562903) (lf 1144021519816441908) (lf 10671562903) (lf 10671562903)) (node (lf 12416622745) (lf 9372081021903331885156) (lf 12416622745) (lf 12416622745)) (lf 1794139) (lf 70926621089889)) (node (node (lf 846764701413179532) (lf 95667980976156) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 12953575583) (lf 7231916387398939181068) (lf 12953575583) (lf 12953575583)) (lf 893035) (lf 3211553)) (node (node (lf 3288670217) (lf 126458870415456) (lf 3288670217) (lf 3288670217)) (node (lf 98531217785703672605851654) (lf 103364025614356) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 62129856716849) (lf 3490135)))) (node (node (node (node (lf 1597603) (lf 3211631) (lf 1597603) (lf 1597603)) (node (lf 4094009357) (lf 8486457120597125791768) (lf 4094009357) (lf 4094009357)) (node (lf 14027399365) (lf 7231970441589584003104) (lf 14027399365) (lf 14027399365)) (lf 1153054011597390000)) (node (node (lf 1216014783430770703) (lf 963877533110681628) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 106114751783081) (lf 9371972904725949218860) (lf 106114751783081) (lf 106114751783081)) (node (lf 14698602707) (lf 140750776959046) (lf 14698602707) (lf 14698602707)) (lf 8389500989)) (node (node (lf 10805780631) (lf 1135017070347386952) (lf 10805780631) (lf 10805780631)) (node (lf 35738221977645) (lf 8781316786604770230280) (lf 35738221977645) (lf 35738221977645)) (lf 8657838113) (lf 141303956250849)) (node (node (lf 53328528777241) (lf 125355600674856) (lf 53328528777241) (lf 53328528777241)) (node (lf 96718788228420168508112928) (lf 129751768203276) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (lf 13429788191944845590572) (lf 3326257))) (node (node (node (lf 10000375941) (lf 3449251) (lf 10000375941) (lf 10000375941)) (node (lf 130304812884109) (lf 8855301932278463594524) (lf 130304812884109) (lf 130304812884109)) (node (lf 1794255) (lf 7231970450385677025328) (lf 1794255) (lf 1794255)) (lf 8389566565)) (node (node (lf 46731190542357) (lf 1135014319756378152) (lf 46731190542357) (lf 46731190542357)) (node (lf 103366442524820) (lf 8265006135112823734324) (lf 103366442524820) (lf 103366442524820)) (node (lf 14430134471) (lf 130857722298476) (lf 14430134471) (lf 14430134471)) (lf 14093889002893577404478)) (node (node (lf 14698373277) (lf 1117015865977405536) (lf 14698373277) (lf 14698373277)) (node (lf 139100906021037) (lf 114358336749576) (lf 139100906021037) (lf 139100906021037)) (lf 7315693667) (lf 3211529)) (node (node (lf 1008911880453079196) (lf 105564793733166) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 7121298999747529801888) (lf 7231970431693979353102) (lf 7121298999747529801888) (lf 7121298999747529801888)) (lf 9298240007367613317292) (lf 3350935))) (node (node (node (lf 11208351879) (lf 13087522846) (lf 11208351879) (lf 11208351879)) (node (lf 7449600047) (lf 9298023796645367906344) (lf 7449600047) (lf 7449600047)) (node (lf 7449731143) (lf 130853695766576) (lf 7449731143) (lf 7449731143)) (lf 9298276040562678857908)) (node (node (lf 117108525670533) (lf 1026927929101942830) (lf 117108525670533) (lf 117108525670533)) (node (lf 104465954029718) (lf 9298276011418640646208) (lf 104465954029718) (lf 104465954029718)) (lf 16711852233) (lf 70927023808625)) (node (node (lf 4093878293) (lf 85772107743256) (lf 4093878293) (lf 4093878293)) (node (lf 9298023808193998979228) (lf 81373255860236) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 1612349146651181094) (lf 3391763)) (node (node (lf 11342766243) (lf 123158724870216) (lf 11342766243) (lf 11342766243)) (node (lf 11953940565910847266882) (lf 140747018862606) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 9372026984762366017742) (lf 3162443))) (node (node (node (lf 7379454317793297612932) (lf 17047249022) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1450033) (lf 7379562415175108132908) (lf 1450033) (lf 1450033)) (node (lf 1513271053890756680) (lf 114362363281476) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 16980599019)) (node (node (lf 14429642899) (lf 1144021520219095098) (lf 14429642899) (lf 14429642899)) (node (lf 16711688377) (lf 9372081032898448162936) (lf 16711688377) (lf 16711688377)) (lf 2056411) (lf 141304359002361)) (node (node (lf 1288063580436160534) (lf 109961632350236) (lf 1288063580436160534) (lf 1288063580436160534)) (node (lf 17114325179) (lf 8707655913298387664908) (lf 17114325179) (lf 17114325179)) (lf 1007723) (lf 3195173)) (node (node (lf 101716705222793) (lf 139653010145376) (lf 101716705222793) (lf 101716705222793)) (node (lf 8486430125394151096454) (lf 108861583835156) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 70926083956785) (lf 3244381))))) (node (node (node (node (node (lf 155655) (lf 3514795) (lf 155655) (lf 155655)) (node (lf 163831125229612) (lf 139654083887216) (lf 163831125229612) (lf 163831125229612)) (node (lf 40136939708425) (lf 129752305074196) (lf 40136939708425) (lf 40136939708425)) (lf 132507192107185)) (node (node (lf 147337511018500) (lf 878307490654584856) (lf 147337511018500) (lf 147337511018500)) (node (lf 62126769446959) (lf 9298023798844391161900) (lf 62126769446959) (lf 62126769446959)) (node (lf 8855446076609906966728) (lf 140750642741316) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 17114816699)) (node (node (lf 18143619768329) (lf 1026927930309902400) (lf 18143619768329) (lf 18143619768329)) (node (lf 1531963) (lf 76974940848136) (lf 1531963) (lf 1531963)) (lf 6510256157) (lf 141304358969569)) (node (node (lf 105014166282383) (lf 136349911810076) (lf 105014166282383) (lf 105014166282383)) (node (lf 35738356260897) (lf 107761535320076) (lf 35738356260897) (lf 35738356260897)) (lf 16846282987) (lf 3375401))) (node (node (node (lf 73733) (lf 3457393) (lf 73733) (lf 73733)) (node (lf 7315267629) (lf 6420223628153316507676) (lf 7315267629) (lf 7315267629)) (node (lf 647235) (lf 9445615759235775758368) (lf 647235) (lf 647235)) (lf 2007267)) (node (node (lf 113261375774854) (lf 954870333990141982) (lf 113261375774854) (lf 113261375774854)) (node (lf 132504104607917) (lf 9372062976718496792620) (lf 132504104607917) (lf 132504104607917)) (node (lf 7852433477) (lf 1704016) (lf 7852433477) (lf 7852433477)) (lf 141304224719085)) (node (node (lf 10268876937) (lf 1035944475614822484) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810925) (lf 96766150443016) (lf 68723570810925) (lf 68723570810925)) (lf 141302345375905) (lf 9482770506746634698944)) (node (node (lf 10625756967207516225564) (lf 98967589650476) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 141300197744817) (lf 140746884644876) (lf 141300197744817) (lf 141300197744817)) (lf 139104127639725) (lf 3359031))) (node (node (node (lf 1006706695) (lf 3219847) (lf 1006706695) (lf 1006706695)) (node (lf 129754989961356) (lf 9298185919634883772444) (lf 129754989961356) (lf 129754989961356)) (node (lf 1053962173398220994) (lf 8707746005082144538672) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 7852433461)) (node (node (lf 83418980840616371656237074) (lf 954870334929666092) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 516153) (lf 9298059835337991585850) (lf 516153) (lf 516153)) (lf 16711868629) (lf 141304358887615)) (node (node (lf 119859250970780) (lf 1117018065000661092) (lf 119859250970780) (lf 119859250970780)) (node (lf 139101174472877) (lf 140746616209416) (lf 139101174472877) (lf 139101174472877)) (lf 7852564549) (lf 3195149)) (node (node (lf 3557138473) (lf 131953475846196) (lf 3557138473) (lf 3557138473)) (node (lf 9445602263833815416992) (lf 8781532962685419290638) (lf 9445602263833815416992) (lf 9445602263833815416992)) (lf 69826572574767) (lf 3547567))) (node (node (node (lf 40134926082057) (lf 13087752250) (lf 40134926082057) (lf 40134926082057)) (node (lf 131403519221927) (lf 9298167911833444024360) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448463) (lf 107764756545596) (lf 14027448463) (lf 14027448463)) (lf 206716776947768)) (node (node (lf 7822230218758660702340) (lf 900827139937992756) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4362543129) (lf 9298185950421209350228) (lf 4362543129) (lf 4362543129)) (lf 16711950489) (lf 70927023611969)) (node (node (lf 10537312397) (lf 125354526933016) (lf 10537312397) (lf 10537312397)) (node (lf 4228341807) (lf 7231844329804901122060) (lf 4228341807) (lf 4228341807)) (lf 130857387704518) (lf 3326229)) (node (node (lf 15503515811) (lf 123159530176596) (lf 15503515811) (lf 15503515811)) (node (lf 7822338331541218279556) (lf 7674566191972782178324) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 9372022478413690945710) (lf 3244369)))) (node (node (node (node (lf 1335429) (lf 3457383) (lf 1335429) (lf 1335429)) (node (lf 401453) (lf 6198808653873847435288) (lf 401453) (lf 401453)) (node (lf 12101424440460528091144) (lf 130851816718356) (lf 12101424440460528091144) (lf 12101424440460528091144)) (lf 141303419347153)) (node (node (lf 112160656171140) (lf 1026927927625547800) (lf 112160656171140) (lf 112160656171140)) (node (lf 11215908654132681343016) (lf 9371846803936382615596) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 1080987069898670280) (lf 8781713136357328388164) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 2072701)) (node (node (lf 10330428900450345598996) (lf 954873085252239432) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 137451705696443) (lf 78074452492296) (lf 137451705696443) (lf 137451705696443)) (lf 1567305452923551772) (lf 141304358772929)) (node (node (lf 1318945) (lf 105563719991326) (lf 1318945) (lf 1318945)) (node (lf 70922862534689) (lf 108861046964236) (lf 70922862534689) (lf 70922862534689)) (lf 68727060930661) (lf 3244331))) (node (node (node (lf 4630618117) (lf 3473779) (lf 4630618117) (lf 4630618117)) (node (lf 4094009357) (lf 8264898035527627112476) (lf 4094009357) (lf 4094009357)) (node (lf 876635) (lf 1310752) (lf 876635) (lf 876635)) (lf 1859795)) (node (node (lf 1234031379352813587) (lf 878296496611885096) (lf 1234031379352813587) (lf 1234031379352813587)) (node (lf 1080969475564880044) (lf 9298023799943902789678) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 16443416773) (lf 130855843250256) (lf 16443416773) (lf 16443416773)) (lf 1153060609606975724)) (node (node (lf 12416458905) (lf 1008923977362178134) (lf 12416458905) (lf 12416458905)) (node (lf 95509714830349899516968988) (lf 7674728314962298044424) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 15772459235) (lf 3195139)) (node (node (lf 123708011454623) (lf 116559775957036) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557105825) (lf 81373390077966) (lf 106115557105825) (lf 106115557105825)) (lf 139104127590605) (lf 3522871))) (node (node (node (lf 1543626759) (lf 3383707) (lf 1543626759) (lf 1543626759)) (node (lf 3288719375) (lf 8855211866882985787432) (lf 3288719375) (lf 3288719375)) (node (lf 15906480325) (lf 108863462883376) (lf 15906480325) (lf 15906480325)) (lf 16712114357)) (node (node (lf 99516071190675) (lf 1035935128222482476) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103722518) (lf 9150593972437638709312) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 15101255833) (lf 140754603065534)) (node (node (lf 18143888187405) (lf 1135033563021803622) (lf 18143888187405) (lf 18143888187405)) (node (lf 139100905971869) (lf 78074720927756) (lf 139100905971869) (lf 139100905971869)) (lf 134156258156770) (lf 3326221)) (node (node (lf 1315079681447624708) (lf 138550948364346) (lf 1315079681447624708) (lf 1315079681447624708)) (node (lf 811075) (lf 114358739402766) (lf 811075) (lf 811075)) (lf 110621361578709332567638062) (lf 3260741))) (node (node (node (lf 9740205152083657170950) (lf 14362894422) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 131403384938639) (lf 7084360466799689891884) (lf 131403384938639) (lf 131403384938639)) (node (lf 1071971074416623758) (lf 114361826410556) (lf 1071971074416623758) (lf 1071971074416623758)) (lf 140754200461496)) (node (node (lf 5838675991) (lf 1080971125033140276) (lf 5838675991) (lf 5838675991)) (node (lf 8120639513) (lf 9298194966416557129828) (lf 8120639513) (lf 8120639513)) (lf 1117010369560772760) (lf 70926889525345)) (node (node (lf 103914654638229) (lf 139648178307096) (lf 103914654638229) (lf 103914654638229)) (node (lf 8523341855) (lf 8707583855704349605900) (lf 8523341855) (lf 8523341855)) (lf 1071983720075411622) (lf 3522841)) (node (node (lf 3288670247) (lf 139652204838996) (lf 3288670247) (lf 3288670247)) (node (lf 1630279) (lf 96766955749396) (lf 1630279) (lf 1630279)) (lf 62129856946225) (lf 3408215)))) (node (node (node (node (lf 1597575) (lf 3260781) (lf 1597575) (lf 1597575)) (node (lf 499757) (lf 6862999526919656341528) (lf 499757) (lf 499757)) (node (lf 14027399367) (lf 96767761055776) (lf 14027399367) (lf 14027399367)) (lf 1153054011731837104)) (node (node (lf 1171471) (lf 1144021517937393688) (lf 1171471) (lf 1171471)) (node (lf 97318524526761) (lf 8855464070661142249516) (lf 97318524526761) (lf 97318524526761)) (node (lf 6107619411) (lf 1622086) (lf 6107619411) (lf 6107619411)) (lf 70926889492541)) (node (node (lf 88520954929301) (lf 1035937878545055816) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723839311931) (lf 7674512142180183867400) (lf 68723839311931) (lf 68723839311931)) (lf 1843297) (lf 141304224686305)) (node (node (lf 53328528793625) (lf 105564391079976) (lf 53328528793625) (lf 53328528793625)) (node (lf 96718788228421268288241696) (lf 114358605185036) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 13429788193594314408036) (lf 3178801))) (node (node (node (lf 9463472261) (lf 3375481) (lf 9463472261) (lf 9463472261)) (node (lf 103915728511117) (lf 8855220867485170778140) (lf 103915728511117) (lf 103915728511117)) (node (lf 1794253) (lf 129753110380576) (lf 1794253) (lf 1794253)) (lf 8121131109)) (node (node (lf 1728659) (lf 1008913530189774888) (lf 1728659) (lf 1728659)) (node (lf 4094074901) (lf 7896044232040197341236) (lf 4094074901) (lf 4094074901)) (node (lf 188022327492630) (lf 2097280) (lf 188022327492630) (lf 188022327492630)) (lf 1139548161054703804)) (node (node (lf 12550660253) (lf 1026943873429831776) (lf 12550660253) (lf 12550660253)) (node (lf 139101174472891) (lf 108860778528776) (lf 139101174472891) (lf 139101174472891)) (lf 8634112179769926238370) (lf 3547567)) (node (node (lf 864779649745649816) (lf 136350985551916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 141300197695665) (lf 7305703364793423233038) (lf 141300197695665) (lf 141300197695665)) (lf 8855504637150434525356) (lf 3178813))) (node (node (node (lf 11208302727) (lf 3506559) (lf 11208302727) (lf 11208302727)) (node (lf 3154436111) (lf 8264952085320225423400) (lf 3154436111) (lf 3154436111)) (node (lf 5436465223) (lf 8707800048277673082928) (lf 5436465223) (lf 5436465223)) (lf 16443547861)) (node (node (lf 117108525703317) (lf 878300895061114926) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564839) (lf 9150666030031676768320) (lf 1564839) (lf 1564839)) (lf 15101239497) (lf 70927023841393)) (node (node (lf 4093911069) (lf 1135043458626453624) (lf 4093911069) (lf 4093911069)) (node (lf 9298023808194401697948) (lf 6936642381429482881036) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 134156258156740) (lf 3260687)) (node (node (lf 3154452519) (lf 136352327729216) (lf 3154452519) (lf 3154452519)) (node (lf 1859779) (lf 1163278) (lf 1859779) (lf 1859779)) (lf 140203773485231) (lf 3227975))) (node (node (node (lf 756688309476966532) (lf 16107724912) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1071953480082833550) (lf 9297969755648862617644) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1513262256791076936) (lf 140750105870396) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 8523833403)) (node (node (lf 10268893319) (lf 878307492936286266) (lf 10268893319) (lf 10268893319)) (node (lf 16711622837) (lf 9298276037806919712880) (lf 16711622837) (lf 16711622837)) (lf 745555) (lf 70926621089857)) (node (node (lf 1302559) (lf 98966515908636) (lf 1302559) (lf 1302559)) (node (lf 17114341567) (lf 7305703363693911605260) (lf 17114341567) (lf 17114341567)) (lf 8255299691) (lf 3244321)) (node (node (lf 3825541129) (lf 131956428636256) (lf 3825541129) (lf 3825541129)) (node (lf 127008023060679) (lf 107762072190996) (lf 127008023060679) (lf 127008023060679)) (lf 70926084186193) (lf 3539287)))) (node (node (node (node (lf 873787397950718084) (lf 3285391) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 7315365933) (lf 8855392002071987912728) (lf 7315365933) (lf 7315365933)) (node (lf 114912455598217) (lf 103364830920736) (lf 114912455598217) (lf 114912455598217)) (lf 1007715)) (node (node (lf 96217938911367) (lf 1008913529384468508) (lf 96217938911367) (lf 96217938911367)) (node (lf 132503030849705) (lf 9150666019036560490540) (lf 132503030849705) (lf 132503030849705)) (node (lf 14430134419) (lf 129755660517446) (lf 14430134419) (lf 14430134419)) (lf 114852675792889672658419772)) (node (node (lf 10268893321) (lf 1144024269602144328) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 87970057289736) (lf 35738221977629) (lf 35738221977629)) (lf 70925010214945) (lf 141303956250817)) (node (node (lf 53330676293661) (lf 131952670539816) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115691421873) (lf 130851279847436) (lf 106115691421873) (lf 106115691421873)) (lf 13429788193594314358828) (lf 3375413))) (node (node (node (lf 13221601413) (lf 3473785) (lf 13221601413) (lf 13221601413)) (node (lf 103365905588364) (lf 8412670146501176623132) (lf 103365905588364) (lf 103365905588364)) (node (lf 1925327) (lf 103365904662576) (lf 1925327) (lf 1925327)) (lf 8389566549)) (node (node (lf 46732801155093) (lf 878297596391964716) (lf 46732801155093) (lf 46732801155093)) (node (lf 134153036562613) (lf 8486367063997741006900) (lf 134153036562613) (lf 134153036562613)) (node (lf 14430036119) (lf 140753327095916) (lf 14430036119) (lf 14430036119)) (lf 1720445434923532350)) (node (node (lf 12550660243) (lf 1135030264486920288) (lf 12550660243) (lf 12550660243)) (node (lf 106115557138605) (lf 8707800026287440527368) (lf 106115557138605) (lf 106115557138605)) (lf 6778806341) (lf 3227913)) (node (node (lf 1008911880453079192) (lf 131953073193006) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 9445602264933595545776) (lf 103363622961166) (lf 9445602264933595545776) (lf 9445602264933595545776)) (lf 1957999) (lf 3375425))) (node (node (node (lf 13355835527) (lf 13087604776) (lf 13355835527) (lf 13355835527)) (node (lf 7449468943) (lf 8265042157312772997160) (lf 7449468943) (lf 7449468943)) (node (lf 5302181903) (lf 129754184122416) (lf 5302181903) (lf 5302181903)) (lf 2039929)) (node (node (lf 117110136348821) (lf 1035935128356700206) (lf 117110136348821) (lf 117110136348821)) (node (lf 4362543157) (lf 9372062987713613070400) (lf 4362543157) (lf 4362543157)) (lf 14295834777) (lf 70927023808609)) (node (node (lf 4093878285) (lf 92369177608216) (lf 4093878285) (lf 4093878285)) (node (lf 4362592315) (lf 81373255860236) (lf 4362592315) (lf 4362592315)) (lf 1612345298024710182) (lf 3490067)) (node (node (lf 11745435815) (lf 125357748158536) (lf 11745435815) (lf 11745435815)) (node (lf 11953868501719538221060) (lf 129751902421006) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 9372026984762366017710) (lf 3195211))) (node (node (node (lf 900812294652502150) (lf 878287699444989976) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 26941189365801) (lf 8265006130714777223212) (lf 26941189365801) (lf 26941189365801)) (node (lf 123709085556937) (lf 114362363281476) (lf 123709085556937) (lf 123709085556937)) (lf 16980599003)) (node (node (lf 10671546503) (lf 900827140743299136) (lf 10671546503) (lf 10671546503)) (node (lf 12416524441) (lf 6493884492663606050824) (lf 12416524441) (lf 12416524441)) (lf 6510305365) (lf 141304359002353)) (node (node (lf 10805829783) (lf 116558702215196) (lf 10805829783) (lf 10805829783)) (node (lf 12819226783) (lf 8781442889593360089100) (lf 12819226783) (lf 12819226783)) (lf 16040960235) (lf 3227941)) (node (node (lf 101166882300070) (lf 131956697071716) (lf 101166882300070) (lf 101166882300070)) (node (lf 8486466154191170060422) (lf 9445624759837960749076) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 13577380161132323242032) (lf 3277149))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3359079) (lf 1161964988953313284) (lf 1161964988953313284)) (node (lf 163834346455084) (lf 138555109113976) (lf 163834346455084) (lf 163834346455084)) (node (lf 44535120453641) (lf 130851816718356) (lf 44535120453641) (lf 44535120453641)) (lf 141303419363537)) (node (node (lf 147337511141389) (lf 900827138058944536) (lf 147337511141389) (lf 147337511141389)) (node (lf 35737416605737) (lf 9371810775139363586092) (lf 35737416605737) (lf 35737416605737)) (node (lf 1008921229322191048) (lf 129755526299716) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 16846250171)) (node (node (lf 18143619751945) (lf 1116999922857476160) (lf 18143619751945) (lf 18143619751945)) (node (lf 1414197357364871227) (lf 8781280757807751200776) (lf 1414197357364871227) (lf 1414197357364871227)) (lf 8389402653) (lf 141304358969537)) (node (node (lf 10671546511) (lf 138548935098396) (lf 10671546511) (lf 10671546511)) (node (lf 35738221944865) (lf 107761535320076) (lf 35738221944865) (lf 35738221944865)) (lf 1126030764565946594) (lf 3457321))) (node (node (node (lf 4630585349) (lf 3482023) (lf 4630585349) (lf 4630585349)) (node (lf 33538393350157) (lf 6641584557038233780252) (lf 33538393350157) (lf 33538393350157)) (node (lf 745551) (lf 108862389141536) (lf 745551) (lf 745551)) (lf 2007251)) (node (node (lf 113261375897743) (lf 1008913529518686238) (lf 113261375897743) (lf 113261375897743)) (node (lf 132504104607913) (lf 9372080991117006307372) (lf 132504104607913) (lf 132504104607913)) (node (lf 5704818709) (lf 129756331606096) (lf 5704818709) (lf 5704818709)) (lf 141304224719037)) (node (node (lf 12416393365) (lf 1080980471888609364) (lf 12416393365) (lf 12416393365)) (node (lf 68723570810909) (lf 103363220307976) (lf 68723570810909) (lf 68723570810909)) (lf 140752589553824) (lf 9482770504547611443392)) (node (node (lf 10625756967207516209176) (lf 102266124582956) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 141300197744801) (lf 9445795892225754628108) (lf 141300197744801) (lf 141300197744801)) (lf 139104396091621) (lf 3408183))) (node (node (node (lf 1543577607) (lf 3375485) (lf 1543577607) (lf 1543577607)) (node (lf 1062952877965025420) (lf 6420241649148895789096) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 14027432133) (lf 8781532981377116962864) (lf 14027432133) (lf 14027432133)) (lf 16980582645)) (node (node (lf 83418980840616371454885892) (lf 963877534184423468) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 466967) (lf 9298122885732774887482) (lf 466967) (lf 466967)) (lf 14430150809) (lf 140754603163886)) (node (node (lf 119859250954386) (lf 1135032463510175844) (lf 119859250954386) (lf 119859250954386)) (node (lf 139101174472861) (lf 129751499767816) (lf 139101174472861) (lf 139101174472861)) (lf 130307497681093) (lf 3244301)) (node (node (lf 6778363945) (lf 138550545711156) (lf 6778363945) (lf 6778363945)) (node (lf 565315) (lf 108861181181966) (lf 565315) (lf 565315)) (lf 69826438291503) (lf 3178821))) (node (node (node (lf 9740061028098481635332) (lf 13087801408) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 105015240155279) (lf 7084333445201925619756) (lf 105015240155279) (lf 105015240155279)) (node (lf 16040714439) (lf 8707746011679214305340) (lf 16040714439) (lf 16040714439)) (lf 17249018101)) (node (node (lf 7822230220957683957892) (lf 954870335466537012) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 8120705081) (lf 9298185957018279116896) (lf 8120705081) (lf 8120705081)) (lf 16711753881) (lf 70926889590897)) (node (node (lf 12684861589) (lf 131951596797976) (lf 12684861589) (lf 12684861589)) (node (lf 8523341883) (lf 7674566187574735667212) (lf 8523341883) (lf 8523341883)) (lf 130857387704486) (lf 3375385)) (node (node (lf 15503581351) (lf 125358553464916) (lf 15503581351) (lf 15503581351)) (node (lf 8412634141899923931268) (lf 87970862596116) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1974385) (lf 3293521)))) (node (node (node (node (lf 1597573) (lf 3178861) (lf 1597573) (lf 1597573)) (node (lf 4094042157) (lf 6346436649659320827928) (lf 4094042157) (lf 4094042157)) (node (lf 114912455614661) (lf 140747421515796) (lf 114912455614661) (lf 114912455614661)) (lf 141303419347121)) (node (node (lf 112161729912964) (lf 1080971123154092056) (lf 112161729912964) (lf 112161729912964)) (node (lf 11216124826914795126824) (lf 8412724198492798189612) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080987069898653896) (lf 114362497499206) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 8389615725)) (node (node (lf 10330428896601853558792) (lf 963880284506996808) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 8707502788712033533960) (lf 1548349) (lf 1548349)) (lf 1567320846489042972) (lf 141304224751857)) (node (node (lf 18144022470681) (lf 131951999451166) (lf 18144022470681) (lf 18144022470681)) (node (lf 70922862469153) (lf 108861046964236) (lf 70922862469153) (lf 70922862469153)) (lf 62129722662957) (lf 3309867))) (node (node (node (lf 172037) (lf 3506547) (lf 172037) (lf 172037)) (node (lf 7315365933) (lf 8855193845887406506012) (lf 7315365933) (lf 7315365933)) (node (lf 1486246157188972610) (lf 129753110380576) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 137455329886418)) (node (node (lf 10134659219) (lf 878300894658461736) (lf 10134659219) (lf 10134659219)) (node (lf 1080969475564880040) (lf 8855446057362144362542) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 14295802005) (lf 140751448047696) (lf 14295802005) (lf 14295802005)) (lf 9445872513900345131196)) (node (node (lf 12416393353) (lf 1026938375871692886) (lf 12416393353) (lf 12416393353)) (node (lf 106115557187765) (lf 107761266884616) (lf 106115557187765) (lf 106115557187765)) (lf 15369789603) (lf 3252619)) (node (node (lf 106113677893785) (lf 123156845821996) (lf 106113677893785) (lf 106113677893785)) (node (lf 141300197728433) (lf 8707529813608332689422) (lf 141300197728433) (lf 141300197728433)) (lf 139104127590573) (lf 3359035))) (node (node (node (lf 4764852231) (lf 3408255) (lf 4764852231) (lf 4764852231)) (node (lf 7449485359) (lf 8264925063722461151272) (lf 7449485359) (lf 7449485359)) (node (lf 13758931085) (lf 8707755012281399296048) (lf 13758931085) (lf 13758931085)) (lf 16980549861)) (node (node (lf 117108525670547) (lf 1080971124496269356) (lf 117108525670547) (lf 117108525670547)) (node (lf 1564857) (lf 9371954901322555981888) (lf 1564857) (lf 1564857)) (lf 16711868617) (lf 140204511707326)) (node (node (lf 33537319477269) (lf 1117024662070427760) (lf 33537319477269) (lf 33537319477269)) (node (lf 139100905906333) (lf 78074720927756) (lf 139100905906333) (lf 139100905906333)) (lf 129757741859012) (lf 3162383)) (node (node (lf 1315106069726691332) (lf 109964048269376) (lf 1315106069726691332) (lf 1315106069726691332)) (node (lf 1614019) (lf 114358739402766) (lf 1614019) (lf 1614019)) (lf 140203907735783) (lf 3293509))) (node (node (node (lf 9740205152083657170948) (lf 15033983072) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 131404458745999) (lf 7379508371979579588652) (lf 131404458745999) (lf 131404458745999)) (node (lf 1712209) (lf 1540156) (lf 1712209) (lf 1712209)) (lf 2056315)) (node (node (lf 5838659603) (lf 1116999922052169780) (lf 5838659603) (lf 5838659603)) (node (lf 12953526453) (lf 9298240002412830916708) (lf 12953526453) (lf 12953526453)) (lf 1117015867253129368) (lf 70926889525313)) (node (node (lf 103914654638221) (lf 92369446043676) (lf 103914654638221) (lf 103914654638221)) (node (lf 12953575611) (lf 9445453618654073847820) (lf 12953575611) (lf 12953575611)) (lf 1925227) (lf 3440927)) (node (node (lf 2751782921) (lf 123159664394326) (lf 2751782921) (lf 2751782921)) (node (lf 56630687899719) (lf 96766955749396) (lf 56630687899719) (lf 56630687899719)) (lf 70926084202577) (lf 3424599)))) (node (node (node (node (lf 1335443) (lf 3309933) (lf 1335443) (lf 1335443)) (node (lf 368653) (lf 8264952076524132401176) (lf 368653) (lf 368653)) (node (lf 114912455614601) (lf 96767761055776) (lf 114912455614601) (lf 114912455614601)) (lf 1085498367919390896)) (node (node (lf 1216014782356905990) (lf 878296495806578716) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 106114751783085) (lf 9150611975841031946284) (lf 106114751783085) (lf 106114751783085)) (node (lf 5839151123) (lf 129755660517446) (lf 5839151123) (lf 5839151123)) (lf 8658067517)) (node (node (lf 10268893333) (lf 1080973874818842696) (lf 10268893333) (lf 10268893333)) (node (lf 33539064504365) (lf 81372987424776) (lf 33539064504365) (lf 33539064504365)) (lf 8657838161) (lf 141304224686273)) (node (node (lf 53330676293663) (lf 109962437656616) (lf 53330676293663) (lf 53330676293663)) (node (lf 96718788228421268288176160) (lf 8707800028486463782924) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (lf 13429734148749317144620) (lf 3211569))) (node (node (node (lf 10000343173) (lf 3408249) (lf 10000343173) (lf 10000343173)) (node (lf 130304812916909) (lf 7822230220953321111580) (lf 130304812916909) (lf 130304812916909)) (node (lf 1925325) (lf 130852622024736) (lf 1925325) (lf 1925325)) (lf 8121131093)) (node (node (lf 1220629) (lf 1026927928699289640) (lf 1220629) (lf 1220629)) (node (lf 11363716799950966136852) (lf 8486340042399976734772) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 1540278906820018198) (lf 130857722298476) (lf 1540278906820018198) (lf 1540278906820018198)) (lf 1153060609204256956)) (node (node (lf 14698143901) (lf 1035951072684589152) (lf 14698143901) (lf 14698143901)) (node (lf 103916399665325) (lf 108860778528776) (lf 103916399665325) (lf 103916399665325)) (lf 1876069) (lf 3383707)) (node (node (lf 1008894837821505688) (lf 138550008840236) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 141300197695649) (lf 96766553096206) (lf 141300197695649) (lf 141300197695649)) (lf 9298240007368015970476) (lf 3309885))) (node (node (node (lf 13355786375) (lf 13087473688) (lf 13355786375) (lf 13355786375)) (node (lf 7449468967) (lf 7084387486198430908456) (lf 7449468967) (lf 7449468967)) (node (lf 7449747535) (lf 1441840) (lf 7449747535) (lf 7449747535)) (lf 16443547829)) (node (node (lf 99516071190661) (lf 954870335063883822) (lf 99516071190661) (lf 99516071190661)) (node (lf 1564823) (lf 9298239982621621616704) (lf 1564823) (lf 1564823)) (lf 16711950549) (lf 70927023841377)) (node (node (lf 33537050976269) (lf 1144050657881211000) (lf 33537050976269) (lf 33537050976269)) (node (lf 9298023808194401632412) (lf 7231790286609372577804) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 1892455) (lf 3293455)) (node (node (lf 6912548903) (lf 138551351017536) (lf 6912548903) (lf 6912548903)) (node (lf 1613893) (lf 129751902421006) (lf 1613893) (lf 1613893)) (lf 140203773452463) (lf 3375433))) (node (node (node (lf 900803497552822404) (lf 16644595832) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1071961176731410574) (lf 7084387488397454164012) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1513271052884099144) (lf 108864805060676) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8255135803)) (node (node (lf 14429659287) (lf 900827140340645946) (lf 14429659287) (lf 14429659287)) (node (lf 12953526441) (lf 9372063014101892137072) (lf 12953526441) (lf 12953526441)) (lf 1007707) (lf 70926620958785)) (node (node (lf 18144022421519) (lf 102265050841116) (lf 18144022421519) (lf 18144022421519)) (node (lf 12819325103) (lf 96766418878476) (lf 12819325103) (lf 12819325103)) (lf 909419) (lf 3277089)) (node (node (lf 10920724719606218145800) (lf 136354475212896) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 8486466157489772093634) (lf 107762072190996) (lf 8486466157489772093634) (lf 8486466157489772093634)) (lf 70926084186161) (lf 3178845)))) (node (node (node (node (lf 1089541) (lf 3309935) (lf 1089541) (lf 1089541)) (node (lf 7315234829) (lf 9371900836136794882072) (lf 7315234829) (lf 7315234829)) (node (lf 13490495625) (lf 7674728328156437577760) (lf 13490495625) (lf 13490495625)) (lf 811091)) (node (node (lf 113811198828687) (lf 1116999920441557020) (lf 113811198828687) (lf 113811198828687)) (node (lf 132504104607919) (lf 9298239971626505338924) (lf 132504104607919) (lf 132504104607919)) (node (lf 8043744303020015894674) (lf 130855172161606) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 141304224768237)) (node (node (lf 88520954912905) (lf 963886881576763476) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311925) (lf 87970057289736) (lf 68723839311925) (lf 68723839311925)) (lf 17248821457) (lf 141303419248833)) (node (node (lf 53330676293657) (lf 136350717116456) (lf 53330676293657) (lf 53330676293657)) (node (lf 106115691421857) (lf 140746884644876) (lf 106115691421857) (lf 106115691421857)) (lf 132507057873069) (lf 3391797))) (node (node (node (lf 13221666949) (lf 3506553) (lf 13221666949) (lf 13221666949)) (node (lf 129754989985965) (lf 9298113862040845713436) (lf 129754989985965) (lf 129754989985965)) (node (lf 1794243) (lf 8707709976285125509168) (lf 1794243) (lf 1794243)) (lf 8389566517)) (node (node (lf 46732801187861) (lf 878300894926897196) (lf 46732801187861) (lf 46732801187861)) (node (lf 1098981675520925844) (lf 9371810779537410097204) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 118211594469526) (lf 140753461313646) (lf 118211594469526) (lf 118211594469526)) (lf 1720445434923434046)) (node (node (lf 14698373279) (lf 1144037463741677664) (lf 14698373279) (lf 14698373279)) (node (lf 106115557138589) (lf 1114120) (lf 106115557138589) (lf 106115557138589)) (lf 64328745918533) (lf 3293449)) (node (node (lf 1008911880453062808) (lf 102266661453876) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 9445602264933595545760) (lf 8781496933888400261134) (lf 9445602264933595545760) (lf 9445602264933595545760)) (lf 62129856929895) (lf 3408193))) (node (node (node (lf 13355901063) (lf 13087637548) (lf 13355901063) (lf 13355901063)) (node (lf 61027123585039) (lf 8265096200508301541416) (lf 61027123585039) (lf 61027123585039)) (node (lf 7449731087) (lf 130853695766576) (lf 7449731087) (lf 7449731087)) (lf 206716776947828)) (node (node (lf 6641530511650192507012) (lf 1080971124630487086) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3825639449) (lf 9372081002112122585152) (lf 3825639449) (lf 3825639449)) (lf 16711852185) (lf 70927023808577)) (node (node (lf 10805813397) (lf 94568200896536) (lf 10805813397) (lf 10805813397)) (node (lf 4362592303) (lf 9445399575458545303564) (lf 4362592303) (lf 4362592303)) (lf 131407143526599) (lf 3522835)) (node (node (lf 11342766215) (lf 136352864600136) (lf 11342766215) (lf 11342766215)) (node (lf 11953940559313576148996) (lf 130851414065166) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 8855513644349823500462) (lf 3342667))) (node (node (node (lf 900812294652502148) (lf 878296495538143256) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 35737416622125) (lf 8412580083304722071596) (lf 35737416622125) (lf 35737416622125)) (node (lf 132505178579145) (lf 1605700) (lf 132505178579145) (lf 132505178579145)) (lf 16980598971)) (node (node (lf 14429708439) (lf 954870336271843392) (lf 14429708439) (lf 14429708439)) (node (lf 16711622825) (lf 7305541231908302716936) (lf 16711622825) (lf 16711622825)) (lf 8389402715) (lf 141304359002337)) (node (node (lf 10805829775) (lf 123155772080156) (lf 10805829775) (lf 10805829775)) (node (lf 17114325167) (lf 7231970430594467725324) (lf 17114325167) (lf 17114325167)) (lf 15906726115) (lf 3260709)) (node (node (lf 96768366002312) (lf 138553766936676) (lf 96768366002312) (lf 96768366002312)) (node (lf 8486466157489704943750) (lf 114359142055956) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 13577380161132323012656) (lf 3293533))))))
set_option maxRecDepth 524288 in
private def p25074 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d14041407f880e11da03ec07d001201fa725c04b1bcd340616686211a021e9a724c05b04da0292723c2f101bd39160c382da991f323c22d8ca89acf37842cd47ad859a1f143d647f99ace1fe2721c3cf088e0f92720c73b0e8b21143a24e3f871e1a4c4eb4e3d871e31d2634c69318d12076481890b0dba241a212c031084e1094253851107ba1ff63fe881d0f9938ee27d830c9c731a0c3654e1b8d3616623c4ce1b0f1134ae69582909c6f014401b80749c6b112c2454e3393b2274436e89d49c63146c2874e2f870e0a42716c12b037938ae09681bc901720ec405479b8f761e6a714c4990c5d20a641486209c4f325422a8ca49c4b00ec0b280b101cd1dc640287709c4719fc0a34e2193a6120c4e748119bde1f8a037c811108a1f8a036c06f000201b270fc7490eee069a70ec0c70ec320cc3b04e1b90861f1a3f7c83b0fdd38660ee82729c2f014401a80788ef31eec3bc4e158b0a160c3174e13870e0692708c3cf0072107c1f34c8f991e383e22b8c989c1b040c0704e0b8c4a18a435a4e098162051a703c67f061938161ea862e9c0700d40464dfd82c237f2700c2f9077537fe1d381bc901f34944074dfd811a10d40a14dfb82c202326fcc11f00ed37de0bf8dec9beb1acc4eb4df380a202923a6c7bb0e991dde40e87769be31e2442187949bdf21143fc4ded80a2028a6f5c021010937a623d82930f321f9a6f3c02100d5379621880a28d431a84353862e9bc7377c0424de1902e1ffa1d3c3a7076e0b6a6efccdf0b31377639485d30e451e6640187989bb71fa44008475084e14326d4c02d1b51024e22880929bb300a46ebc14d010537560c1818505b5374e0eb8cc09ba300a40448cdf0b2d205e40188169b9f113c04947a586f61e9219bc3370579373601c841f07d1372e33886d50b8a1aea6e4c0d31b8f0bcc15f4dc58c0e122a3a7c74f10861ce26e1c123037d1f7e3ef842e9b831f243f14dbf805a36f604284751b771d343dd87e89af30dd41de473d90661cf2425cd79109536e63a88db7908a20426dac25d18bd36ce27784eb0e0636c63258d809b5f0dd438583c2909b21344254dad83620f026d5cda701091f2642287c89b53020c1ee8da78e9a1eec3e84da58faa20cc3a94da3824a01da6d0c0bd181d367e05e82b68f5f21343d74d9d859e07f26cdcc53189a100c6214d9983c215a26c8c3711b21365e16b81309b2b03c424984b69adb35b415b4d938d960b5c25f4d9183ba0a6c1384d8f825601da6c6c421090d362e1bf85d303ba09e26c4c2ff1aa5361e1bf85de9b0b0bdc1ba82a70779360e16a81fc9b030bfc33647eb9af21faa3d4c17b059a1ea43b747a382ba2fca39ac7350f4535fe33c86c69afb35cc0874d7b86820bbc32982be9af3213441a478785d61e1a6bbc5ab0d651f063e08839907620e26bac64f0d6135ce399883e8f0f07dc3318787104e20f26b8c2ef057d35be2d582429adb1e7c41b4d6b834635a63a28d67908a1dca6b2c64f0b4e152c31486ac9ac7194c35847c38e6a1f0a6b0c07508451fc63f8880d904e20326afc6491ab20b443364d5d8c9a0bd43364d5b9a8e1d9a6acc52b0ad11efe3df879f90921e7a3d2c6850d951cde39b87a50599201e42688069aaf019458c4cfb821a0b3467d87669aab079c2e8856a9aa7191c3364825904e20923b5c65705810e463de83908e671ccc3b54d518d0a18ba6a7c12500f5353610b821916f5352e10f8d498ae616626a3c84d0fd509de33c86c884eb09d416a82768ec720743b146b7830205f416d46b38d6e188c3594d458c9e1ad4314854c95ef194435a4555859a33ec3de454f83ca14cc2b343c58a9e18942aa43c1878a0b3c1e04af5859e0b541004ad595aa2bd436c8af69a8702c40a14d41807a023269fc70d1a7b0dd43654d3b82d634e601d808c874b0ed41d282da999f204c3e5c8330f951e4e01e8cce84c3098416687930f5320ec3d443fb87a20fea69bc03d089e023a69ac2f705fa06f2101c1e10ad507fe0ff82d1040534ce0f38d318a56159a697c02b04460214696c28f1a571d1442287969a53028c052807900ee03fc1be82fd19a5349e225846107a2017400e808d0266028a692c8430f111cbe04287470e5e1f2c1ef4d238a1e34863a48d1f903a1ff268ec3c70a860f7a3c7c3c70a8600cc1ef47318e621e3a68dc57d08893466308848a9a2f00cc1e383df03a234563e7878190061e02689c6030afa16d23c5c8450f15344612980989a1f0264671cce30f1534360158cdb0109342e01981f3080a3426025806a9a0f15dc12782068a0314042cd4d0580f201dc681c2fd03f91fb625a86210fda340642488288fa7210c3e94cff8bda165a67ec5730b2d1e76166879d19f721343d24cf98492179c1554cf7820e068a670c01b001a338267ac78910861d0a679c04f013133c6224860319df118c24440d1870219e40684ced813233ae214820699d31d0c673c8430e9d339608c82da99c721143a84ce1888e0f9a66fc81710061d2a66ec44b011d336e0e78cd98e8e1df6419877c99af1194052448f886e10f4243448d891a10c42474cd5892612d2068c6ff0d95032e06580d10039334e0f082da99a311ac0544ccf889e0f9a666c361032e0e62665c5d71993079c2b64cc783c2159a662c4bf01ee13c2661c2dd06220e4a660c5290ab5) (q (ReplayFast.packedGroup 6 0x12c79a49f393e6350a7b4c4430b693d9e33087c107253d960a5850e9de3008c7784f499e923d8e0108f6182a6020a096cf5108e9046e096811b05b53d7e74487389db716ec2da867b1db53aa610b8ea89ebb0ee40df4f5b87720ac27acc1651a811d663ac87e89eaf1f846738c8e9eab1cf43f28f469ea705846a047838f0620627a8c7410fd11cb6396875c9e9f085c6864ec7809600847634f4d9c0e05227a5c7d50fc9392e2be860504d611ac7248e4b0b69204640885129e931d143f18f478a3211d27a2ccdf01093d0e6dd80849a3b339c3ca478980661e2468e4f418afa178279fc65705790d961b283de9a2b049471b43659a2a073a130c36504c13cf60f582aa9da3116c7684f3b8066150c1f04f398ae61d7a79bc04f08ba025a706c02707ba38340344f3589ee13d4013840507e201a40768f349c1b12847064f3587ba0f7c1f883f3094a14a43f64f338ae610ba788c4af1e2137b66f6837d1be53cc62b98213040d3cbe1268f2d8ae6081a77bc1471dee050a795c4191e5311a402b83fb104e0fe2688c45f1a213c9e349851b0a253c9617086609e4709746794f2185b209ca78fc78907bd3c763e687d10ec61d04061c0c3000a01a278dc383055d3abe02280311de239744f749f386f2051a4f7c0311d5d276e4ed89ef07de27ca78cc239011d3c5e27d84f91e2b151c2a4862e9e2702ac18281469e2310441f24f0f83ca14cc0e14f0d82ea350a67fc57119fd3c1e01c83cf089a399c1f285471d2e3c1c6724f0b825e047416d4e59814639640524ee19dc20222784c26d04de0b6a72cc37d1cb13c1e27d84448f670c1c3d986209d8f05347638ef09e0b15dc1034f0388d6028a722c1891c893c0641881489dff00fc3d6c44d095e0f923c2c7ad0fea12d466a84f50a1907de39b878503ed045e093811705b5026e671809a9ddf0f447774d4f806e353a77ec06105b533a604b8ce901053bee2b885c30b2d3be605581489def0de47034ef5808a01a2779cee101053bc6083806899db09346764eef8afa396a776c45104720242775cda71c9d3ba611180849dbf3b7c6794ee785ee07f2772c0df0cb20382661c46b19853b8e0428ee19b4e0f7a76fc7510e8a021276ec5811db715fc3174ed981be038432c82bc9daf195c1614ed587e609242ab85de9da7085c738c5771ce13b462bb842e9d870f3c22684449c9735642ef474f9cee1d3c0334da5844607cc7618e4a81d30fcc6d28cf281c703a400580e29bcf37ac7208de69d9f04b40df4ecd89f218ba765c17f1ce53b261bb8e069d8f39040414ec58446342c761ce411bd53b060ac84a71b513afe3a18ebd99ce3a9275dc46b1bd93a3e01c8e8e9d73107c03b4eb7905a01d275ac6a50c5d3ace746874a9d6300e40958e8e9d5f129c1ee4ead9d4a1d443a280869d531cac7544eab847234da754c74301113a9e39487270cf21b3a1bdc37b0d0a1b3a752c24d19e533ae67588429d47117c12e88429d4310c421e85b49d3f028c02c82da9d3b15f430285b49cef117c73b4e9b8a6e16d274cc12b00e93a5e2c0857f19cb12a4256862e825304a4672474d8e9a020a74ac1c707bd3a4e01c84af1cf91dc63b888550d793a4632886b09d1f104c02b80769d1b1cc41034e8b88221e4a744cce7012d3a1e2f381eb055d3a1634985f70b393a0e00880769d030f9473fc6550a9939f620f83e49cf71a4c2fb85989cf304ac03e47df840e1e443ef4d41889e350273bc0451a2139d6367872090130ee40de47dd8fba2022739c15f1a8539c612e82069cdf11a402e8249015139b61dc8609055d39ae0ac8029011139a62cc8e57885a143a419c15f1065393e25383e09c5704644164e0f8072015c20980789a5300840414cc384d60292647c045012d04861158dea822b045409082da9093119c1fc484584d611ac0534843808a026241dc46900ba02a2419c0b101c120c6342837b061920be1298cf2905b07e40fd82da905711a402e80a290530ecc715482780a234a2397c02d0e5d201622a8e4e80ff115403f4803878e395a1eec3c707b90f861e383e087b70f1c1ed43df878e0f7a1f9c3c907e50fc61e483f08f8b0d7466147bb991e1154707475b8f8a1d6a3d9c7c50f651db63e2876c8f5720ec3d547b98f761ee23c8c7bb0f211e0e3dd87828ecb1eec3b247598f761d62217c845085d001e42280068ef721143bd40ad900a02b23f9c8050fe51f6641387d88fbb2124414472d90921cb23d8c8490f611ede40187b68fab20cc3ea475f90861d7a395c8430e55188641886208fb720bc31047ab905618823d3c82d0c4110be3ee842e8ebf1f6c21742cd8f560b323aec7a7059902b63ae80ac8eb71d7c056472d8eb602b2003c72d000d1cae395800699e711746794e6780720f9a6e6c3cf1b99372e1b58dca9b0b1c2c6c243ff87a20ffa1fbc3d107ed127e1e9849e87cb0f3c1f243fd87a20ff21fcc3d107f114d61ea853487c70f3c1f143eb879e0faa1f4c3cf07d10f9e1e783e69c9311ac7244e6588ca37b2731c70f1b111e4e1e787929cc3015c08f80371cbf106403b4e5d8f921cea72dc46708891ade0fd81f90d6d396613182da903f200c40f4e57805a08c42a1872e9cab1cec3a88069012e040c0ba81b69ca7014c02a82da9ca3333c2cb4e4f8042393a3a0c7bb0e81393e03f8e4d8fc6) (ReplayFast.packedGroup 6 0x1aa7e0c4051f8143860a480b102e5437e22c8f4699db1ce4673873b0f1633b286ec5210919436e305841d088e33ba86cc0511985178e19d8ec88bbb178c21e85dc9b8f02c40a045d98aa211342a645d58baa176422246438c860ada06cc65901b2371a86bc1d90b86330286ac63521a70bac33050d185da405a867c06304014336290848a9e4b0e4c31c8f24a19718fc15b50c98ca60af2863c7af060d2db610c8b6c974f08645d350c58ce60c1a861c37f0d99430636c86bd8ce21af285fc3770bc13c963e08f249d133a2469450bd909a1aea85dc84d0d79026e22f809b1ce142e60168f751b4e3cea66cccd903a13e0e3198f82a16f0dfc7bd50b585b209e2859c6750d7942c6178876aa15f0dcc1df4ceb8e86339c3a5873119d542b617a82be9dab117476a4d718cb203746b850ab8c1e1aa42db50a98e7a019a756c2111d5937f6437801c9bcb05fc0b08dfd011a00446f250a7882a12326d1c0371b4542961a183c0a14705fc75d50a182a6021a84fc2211c5d4276113815d010d40b60158ee88093146c1c7902c808f011c024509b897a158c16d509982ca34e282bc22120ad347673b82531a39425e834900d99ce403268ecd1d051d42562258d3aa127146423c509188821792847c15119ed41d6025840720e942362908486a0eb41d403f508b85e60aea844c00b028d421e1358f909ebf049403e4c679ebe01a25c4cb890436319a842c4b109e1420e009854f07f5420637285cc9043172c3c8c791104141fe230841720fb015c1fd507b8a561592826c461209941e615a89c6a0ef1164022847720eb3d44035507380a2335a838c03519b941be02e8cd69a5b094c6968086a0db1cc4104417d82de08d404540b3816605f40a1506b85e20aea709c1551c2541a61268098a0cf3ed47d6506588ae320a7b4c4351ed1418e01c83e8a0c31a6c2b88ddea0bf05e4647505d88d601742af83faa0b7115c2f584789c5b14847164ed5809e339c3e98ed501314166228823b0121415e1c382929003108401a84611f1a200273ec035089e39f282ac06f0b2d414e013840907b93f2e6f98ded1f95414601683dca09f099c131811b1baa06f2826c415090d412e02583f2a09308ac04250478f9e205c2ca50458a3e1232821c625096141063ce8d9e9003112c20b84868e9b143c3a688009f0b1aa42d94d219a42021a130c26104110b1e16f8f84822703c466a410b82260b1c0854efd8896380a02fc05f1df940fe071903d8c9a40ee17a82bca073113c1f2503788c212fa81accab2067100c64e4cfb8812011422c87430e8e339c39e8099012e01ac80a80eb06d207541748cfa87d700f41f5412d825a01a2274ccc509d140c6025840500d101260248736a05f005c00680e49cb70f4472d502d820e069a680c5291a0140ae02e846907f140a617c83bea04f071c0e4832ca04b102423a502388ae17cc23b4d9785f2365c1df50219a4a081280fc3131381407601c83eaa03711747e0501988b211d280bc6370cc1403e1c086cc97072f042a18bdc96e326bc23889aa94ef29dc53cd00f170529de53a821f043a2dc253acc3f16f529b610a8a6b94d62a1453a831114f129ae5358a77063229b2535c315063e29aa803c0d9200d4056204802700d1404e0168084a023116404c500f845630fa806c7e108ed402e3008f7c9de700b477940fb81f60072804c55f07fd401e32c82c0987f088c1168c3e970708941108b8281f303e400e50058a862e82801c45908ed400623b80311f513ffe22184350c0216c27fec6391e493fee0168dab07b93fe622a84769fef00947fac04500d51cbe1e3872e9fe70a4468e8cf29fe31d0c04243f5897e0fd42784fef88c6181c2424fed89423fa27f5c5f908f13a260228e890e853fa623d8597080214dc1f44fe7845617b42cc4fe58b161d7a7f1c03500ed3f860ac8fad1a4334842864fdf9f66100c7eec7e30f9227ba7ebcfd70fc53f6e26283f8816b02d424f4fd9809e0fca7ebc7451ee93f561be82729fa7112c0464fd18896122207ec0fd01e601da7e7c02d1ec13f3603b807903ba340a7e5c07700f207747854fc99a3e144a7e3c0351e313f1623284869bbf377c0444fc3875a0ab27e0c04f07e13efe01c84131e513ef63fe85109f77148c1d881be9f730f7475bc7fd0a190ece08f803707460eb41d98ed91ca602bc75b4fb782fe39927dacdbb08f13ece2018f469f630ae406f4faf8ae608227d6c02902b2020a7d5c04b07e13ea66e083dc9f4f00b40414fa580ee01e4079882c9e33114478c45bb88d637ca2d9c5b3086e16ea7d1c5d103ce159a7d0c0650f0d34fe33c8d3e9f3f07740fe467d803a078c16d467b8cf619f42224f9d8aa215343d6c03f08221eb27cdc36b0d753e661378185014d3e5e20184749f2b18e43314f9383620cfc1df4f9180ba11a40524f8f8ce21aea6cfc63d05ca0c7c6cf4f8d80ae0fe426680769f1730d43498c389f131bf41bf85d304ed35ce31b810d1ae619827c3c4471ccd37261a68dc89f0b02f40864f838dd60b9c33087c107293e0621487e508ed3dfe22c84770eb202627bec57d0b6d3dee33c86ca9ef311242424f7780563dd611880849ee73d2c03f4f7187021b3a7b7c49f1db53db63e9873d1e693dae2fe88230c3f202c3f7855b0c3e12d2706c73d1c191f763ee8dd29e6b))) (q (q (ReplayFast.packedGroup 6 0x184c8ef4b839706087c8bc802d010a1d143f1874308b20f1c23a8ffb0e5e13f47f24b838b120f5c5c191e9043e1cba8f4c4091619479e2b885eb0b3147962b885eb0b2d478e12e91e19d6602128efc52509194776042874b0e623cb27d4cfa908ed41860ae90609fcb11647f290028bbb09a436285dca3b710e4219848aa3b3054c718c6931c61475e2538b1a9c0b07cc702902ca3ab09248c951d386de1f6e19a8e06815b02b43ed51d182b21a4c6ef51cf8a8626c2890c5f7224147362008ec0904f209c62b51cb8bf232c28e4c84b0d75471e24c84be8b97115c2e5518d8806102459b4827904e32c40169049231a1d2a8e2c45722c1470e17782daa38313441ff4fd580ba11a41fd8f9103ce3f522e5c5710b9546fe6f0859ca0df2e646f2cde50012002c0bf816120dd37fe2918dfea37b0f144fe51bb84521a6c2ce47df849e15dc3ef447b8a2e11ea8d2c04b234946e639e8d0aa34b009c0358fab07e6442c07691a4a36f1c0413b4827904e3292667c3df199e166a057c0af0039431e6838df1218d46d61e387d31e6a1d7a8d9c57108b61d7a8d8c57108b610ba8d7c7f302251fb625284a30fd93c76013810713de129c0a88f1ca34f0dd43664827904e469a8c8c5eb0ae2150c8c851a7a34e315a8d6c2490bb93f264f784a702a23f243e651ab8ac60ffa8d4c9ef17d1469e7c08cb0a34b33543f88dd2a34715cc10985989cd308a434d81551cd1431e127820f052138260b28e08907b203441e4f818bf23e02423d0c7108d46268c487ce8f131e248c94f2185ae3c828d0c8170b3939462a18e50a33f115464a519d85e20d2415d519b9b8211da8ccc1710115465e0b38146a32b03cc16d4e2f845238ba795c0351e55464e2b98219040d464610c8e509b8337043c74f818f1e00cc2a182250f963e04728517d8aee45f28c7c2911cdf05d4737518d8a86462611288170ae6462467e518b8452386a67ec21319f946263988781039e0a0c103518788062e3a8c2c2491f211e0e3c1859a8ff3069c3fc85128f731ee440c47b182d208fa3cbc8170b351d766db8796860f0c1c3d8875ca30702c40b280e0a303150c11285969fab20ac7ea8f90a2fb093c2e54827904e11a47e5cca508063252413c827080245f45ca8fcb22ff32442028b3aa2fb10042048403166e2e3c7e5c051006a3f2a413c40100ba0fe41fd917d172a209c0ff83d7078a32ac6298b3b0a8607cc4cd517d8802102459f805d07f60fe44138b98a2f705946e3517988122cfa8bbc51b071606928bac267014e0dcc156517387a2108c4345171875a0d6a8b7c435088616da8b6c2d922d7016c72c4be382ba05645f14eb7894e3adc4f75169883245928b3c0891b4e0f728b2c12b22c5061613381850141458e07c807c9c6f047c71b50ffa1fe27ba8b0c02d1e873d0c23b515f8a2e30ca794c15917d103e67c88267105611a402881fb01f201c41fd83f901fe334a07cc1fb1f22099c131882b08d20f4486c80511e52450c1ff854f01f145762018c26a25b10c4896515b88b63eaa8acc50f0a26109c1ec8474a2af028c0c38e58a2ab14847e24f0d82ce3c32766c4fb1d99454e1ee91519b8211ea8a7c435088616e28a6cfb50105452e0bf80a0a29305fc415514786de381a8a2c6230c52154274fcdd51d3d450e07f82daa2830d4c09a835aa27f1aa47bd513d85560ab417b820081f30144416807101f144ee1d482b0a26f119489b513982a63bca89bc421220944d629b868d0b6544ce0198364a0c308cc8304ea980563aa2413c035104d026e12e809a9f6711547d94d7385da35ca7c6c4191f193f0622e8fc09f270bbc7c94ec1878e3b02727c0311c9d441e2289106a1db111c87650c186c643027ecc45d1fb142ce1b390b2a013119c8045131889602427cac2e11f293e662358f989e2300fc7884e519ca20f7a6b8c33f1ae140e601e903887d7113c1f5500785e6401a6e4c6531b9144be3248d80a25b10f42db512b8aee0822894ca0913b21bac5055127a24611da892c3ad0561448e6e083dea2430e3c148511f85de0f0a88ec4a11065446e36585e0a233049c7d841b982be06046e3836f037120ce01b811f1065361e6c385daa22f06041d181baa22b0f4405890830039444e2958cc6822b04547d84d4f8832353a775c02d1dd63eb2888c51708f1443e28c850c9b9f00f46e7510d8826399a7c3c41d1f0d442e02590149fbb3f747a3510988aa101c8254e2b82c60c240c08140825304a403b8e2b00f104a602a8053025220b403e51078476023a882c4490c2212226fcc0371bf1440e30590dca203094c69750ff9b4e39aa87ecf0b00f543ee11590f9a12636ec8504d8f80a2363a87bc46107f143d611f8d36a1e7014c81b84eea1e3100c3c74f318fc61e2c1268f30a0df050c21d80a29cab1df43c64395808e1ef41ca4d1988923462702ce4100d9376e0228e549a4f0f4c70247658896023c232841500ba41bc693882b09120fec0f1837d0532174413940c38a32102401384a7020e05446ed87410eca030a82ad05500fd43be01281f320e943b6230840f091143ae20d8792a1d3115c2f584769e7b092479e50e78c1633ba2c2c5df0bba0e042c286caa1cb00e420983e49eaf11647ab8f46a1c71f1c3e887cb19ce1d043f2809900d60a0c23b4ced83e60834022802519da) (ReplayFast.packedGroup 6 0x2fae72280a29517114c1248cf521b23454544ca8b15121e325b8c2372421027e21d809f02912a2e87f8bea88a7085c90d8d1500a2028422981fb03f23912229ca8b19ea0144052845323d62a3628c8dbe951733d402880a5242a2a2c155860f1856179c2298a8d0fc61f248d44a8da2be11ca545ccf5242a08dc0168be301121d1c544c7cb235109de10b827694f705240a18163061909de78d805119ea200c8a58e79052a0a6c53d916521b2080c544829d151601440c2827716e2148c3668a8d0b821b8c65f4277a2ca436473c8203052a2a2414e8a8b03f207ec02881851d3e32b465585c1225a413c13b8a8c9e37085c78d52118c1e48425f5cf0517d53c6e78d826704c633d490e829513554876785807c9e373c6c90dc1f903f601448b1ce4501413c6e10b80511b46300c8b1805100fa040c0508175014a114c67a802d029a02243a48777194a3d0c0d085e71e35458e0288da317d2457667a90fe9bab0cec0a34cf58802375467a907304ce098c1248465220a014486c8da3080200b48ae821722c6302c9028f0b03d601f28b1c14d005a02243a587311e0a464c65d515d986a2fa47e5c2170a86369a67acdd50802014486c8da31f960924131826722c600b490d8403042e45745fd8c9f19ea376290dcc01185632b410b814d011233d667a8f049f973e447e551639e16458a8d7c14902860ccc19c82b096e32dc44d9511d8c4a161a7a6cfb5010937567db91af03a644742008e7903f207ec6c7800b00a206146ea80a3014210c421d843d053a0a547a685b6a35f085c1d68fb7080201440e9802d223a08dc0958e7903d607ec0fc8dd5014602840da8431087a0a740a585b5011214dc66d511d8802459481a50f7930625e43718988a04f15ec3af4dc382da370a12cc2591d82300a20bc057082e43da7cbc1c913492e0e22a8f9685d30aa413cc2d104f109660168217242a2f5412c8b8305d2184422480371ff612840928f5f084207ec8828da3135610f400882370b6243240724ceb80ae105c6fc42e985d2329401680850e8a1f8c86f8c2c8f6f360427842e9a23a3fea12cc217005a2e0c5ea9215042e02dc6758b3f0c22112401683c71c8237ac022874b0e861d1c7fd87b719ce1f4c39e87cb235e3fd41ef82e92436487411b90272032309c2518153020a096280cc4612031409e28f8c2d196a31bc0a986970716409a90ec4491d3a3a8c659521b8c22148468c90a708c6486a675cb3f016e085c90e8bd484b307bc754825919d5487667d8ca4a4373a8c64f51af805a3fd4174845d1f82412c79b8cf301da075c1b491af059909e6167827884b3096439652198162057c0a34edb846e16cc3558eda8bfb1eac41185fca42f05b41d681bea34b145c34b91589ff31db408645bf9ff2115488491a50b7e46d27c2c2371f0945e622b8bd8a00700b404287470f960f7c3a187d319ce3fec8019178a3c715dc8f15215900632c267dcdeb005a065467d52138492081a8a8c6970a253dbe058815f01bd3da67b48f6ea00748249094c67a2a20f7a0c8c1910336319a79ed0030bce3fd479e884299f301147fa8459200602640f58cf89a9f015c6a751ad8aae46b2909cfd920363cdc67981d919821fc4089520d86ea1782132c2652419350e0b38d42a3c700b48f15211875e0ac2907c61320893d7e2108f5ea41b09a416d520ba1be36ec7e7520999e6170c7ec51d58f1e1f3c39891d4a40f0f542988444a407074c6165019882a12120cac0850e8a1f8c3a18ce708b239046478195203147fe22c87e30fc21f943a28ce70e7a34a4647818f1de90cb634a838b0659440e35c8e330dbe1b944fb41d383a6200c2009203220601440c280a1030620b473c510383a6480c7c888030802440c8c6917f1fca47fa901c249043e480a902c543232639540e75203805a47728f4c1630369473e2798148a09f0ee4291904ea33f0ee430982aca207087c0e9910308ca467c8f4858907ae0f142008521091a0a648e752018e62464a8fdc5690c521b2a8f4c17f014d471620a83faa33f00b410f85430d2647a2881cca503a6440c201919f22d232528cfc4090806452459b5103843e17d40e9910304d63e448cf9160a20732cc2fa91c48d6f150c66741d3900610040e9910323f61adc65f81d313fb200c2008521091a179c10f89fca3ff2d2c8fec405194127f62a189fc9b4f39ac6d38e4ea3f7074c40184010a4212342f391f9843e1a4c2a18f459e8a16724fec5711e8a165a0e9c1d30a86087c35b8caf1e8a27f26d0c6b313fd27f634989658ae6166a0e9c21f1006100435b858907ae100c20483c503a6150c59b8ca1025617d44d8807d054627f20e9c21f005a02143a387cb0e961e0440b858907ae0f14401840908021adc2a18f3b23f204ac73089b100fa259415181eb13fa074c2fa8da0a3f32d2c2fa86930b3946868d0874aa3ef40fc27840138026003403b51f59a3e14428f9c05707f947c631586ac9b8714846e151ef8ae217a42ca4c67808a319a2ccc5e90ae21a4c2cc51ed887610d42444b15a1fe2c52720cdeb1c823bd2771c7e31b6e479a5c1c5371dc51ade4018b830256100403e85230d6e20228f5d0ff180145e622c8f4297072e0c8bc8802a3d315cc6674f45805a3d128efc4670e521c9433586c52137017c1fc909b07f545e62008ca51fcb)) (q (ReplayFast.packedGroup 6 0x40e20c8c4590042101c8ff8c0108ea06446944e6f817a271a5f5c02f17d5024e01d81650125396667387e121bd36a634d90789803008422c87430e8e1d14673873d0fc63cf25f2c40904b12ce622a8f48964f1a6c4fc4aff84d611ac2be86050bbd039e07082f301cd14c61188f7719be47920e8c1d1194a02b45c78cf50a622cd20e8cca503a22e642de849519ea2bfc59f4b13a3820fea57fcc7f143b1024401469581620c2c8cb45cb82aa396224ac4690822017401f911483a302b467a8ca508ae17ac0e8849516262f9457f449583a202b46528531171d07460e88ca519ea2c5c67a8495160507460e88ca516b614c601085191fae416a0e8c1d1194a041c02e846908220fec2ab851902a217ac82d87e70fd21de440f81a31cde172a24ac5eb08ae2f92239c5310acd116e32b862e83a33c7c63f8ca50812200c0618b5c823b0e9475340ad985a3c7c0e886951eb21a540e8803b1e32047424a845b015a101c640847318c91a5622d8ca5080e3d245cc45598076047224ac577080a116c1e4849518023d1a239c21d08e512561eb80ac83a330b4652869519ea074478f84951672302c7558bf6892b101c1f683d7084612546058451047202444d58215143912562038f1c83a3329467a849516321a5465284951d8e33d42ac840103a22cc43adc2351a6d156667a8695194a3b1c24a845b04322cc469b823508e631ba24ac5eb0ae20f24025840700fe36a43f187e10fca1e2c76887d30e7a009410c8faf2212456c034800720aa19dc2ac8495020a1d6c2a08620902705a482c41d199ea2cbc69b8793041614dc8f288130efa00bc0e882b5164d11ce2f585190d363b8c2394ec7880630aa6d4c04b00fe3d447784a8d876a1ca250fc215151928760b48bf29437286c50f85c114392a2e545874698031f8c3f087e50ebe1f247b64b39880e012c22d8b3897cb14648334b598d1a144a34acf1f194a1a545ac8b67842e2daa5acc69516d6101c012845b010a3d0c3a587430e621f4c19691088d2b101c025845b0d2a2d7459ccf551de11a56203845b1e910cb62e18f04829f053c15a822f0d2a0cb228ec51d0bde11e258ac40718f91ee62028ec6815b2ce463e80ad0f7200ec78c8ca68f7330a43dc8ca708a208e40488169029631b42028c010066041c15a89ef0f9a1d8c25380c8815b31f458a87b9015a2e522bac0ef0fd902b6614804b080a02dc019845b07923d8c0a98ef31b521d0c3a385450a7a128c39e87cb00d246d40828575015a1caa58acc7d07da2c542028b5917ca3b045b34b59880a3e9478e8b589f4b10147638c00962b33d4580821722fe2c5278fccf5167d3c6e05891969df7112c84c4b3998fe116c67a8b39167d399634991ee967310143c787c70fa6412c10c878f0f9e205c2a18efb0f111ee667a8b388b3b08d40b49130865b0cb43dc859c9cb31a6c2894e378ca60b0a6f9c039083e363a68ac217010904a601c841f0251161e29685870c46153267acd151be6014467a4e078a6e40726f9c05104c6099c66cc039083e336267ac0a1007233d268ac07118fd20862bb88211e0933d60c4841f1f4933667858076999f08c45c34a39948628bc0e48a38995722fc0e488ca818300bc0a780c094e329c452581c9151d030615a80c097d70ad40e8452f846e44ea0e7c157056a3364044411d846a4662038c03300e22fac29790d9023a07ac65d85430f1e1f3c3c080f98432073a038c07100a203e208ecd1500e103e62008da280e301c401a805121b2333c08e840100f203e46398cf5195931ce2018c9e823b0474655811d199e01c401a90d90862023c1058235181a150c68b82b518e5333e038803500a22fac2008079199e33d6838829520e5333e038803500a22fac200807901f207ac2979035199e09247034ccf97d601c401a8051080201e40fc81fb22c52fae0388beb20e241cc14a84211c2d2fae08e8c2b17d632ae8ea8df297d715c42a18071006a00cc218808f041608d4667869b18d904762978cb080e343640388ba3023a41cc1248cab19ea2fac200807d03d6381e019821924092fae73280f308ca04bc5f54cf58a5e01c45d04cab823a41cc124852f00e2381a08ec071172a01c408e80f9151214bc655411d99ea100403e812f023a01c4544846917d5381e3c48ba099eb01c45c9852f00e232ae5d08c2b806646425f5c0511cb12a360198f1f1e092a2e3e583e09513461c5ca48098a322da2297c07108a73f1c5cc42a1a11601f20c2c5b70b6615fc2a8407199ea200c0388cb0813f03cc76c4071a26e33d44018cb1013e01c408f8453013e0f5c038811f030a05fc0af81b4830b38dc0fd8051023e0ee414d82a1054e02940508ea1225a30ac0d491451d22038a04fc217013e4574600409f80e204ac229915d21b201c48b487bb025633d4016817f015e027c0de81b50a2a052c04487450fc611cc60685ef181d027e028817f0142028c0c2829f052e0a6c8968e991c0e002c04f4453875a09de0bf91e8815f04ac291880880e301c4229824919ea200c86c8217005a02143a587311e0a32ea038c21700e2114c124827719ea00b486c84190f762a34042874b0e623c146564071842e114c1338263049209dc67a83d700a2436454581fb00e20a7414a8a8917d610e4750912d0c9e154429780af05b530ae79f90c90b65) (ReplayFast.packedGroup 6 0x1af24bbc2f322d6422c16a83bb035e03644be82f322d6422c16a83bb035e06cc4bb850312fd25de932916b2116495c17982d507760ef40d781b301b2261c380897f24e225da932c2f322d6422c16a83bb0c9a4992848c439212149c64be8637130925de4bb89851312212e36e884aa4db261c4c486d31309497613e896ea11749bc8455253811a090a425c65f109642ca845d25723860dcc6e3908a95cb11442d84ae195c214142838ae495c32b842848ae69e07052c92e925294bf297c2848a6484e309c47818272835706ac93651ab80c2119c8d5526f81a6422a933c613091545ae84580d3019a495c17992672386371c0a381ab22d649b292fc217170d40168028b8698d31a5c6348c70962b45fc92f8b1518f145ae21d916aa4db0dcc931526b879e49a62d3854aa4cf0dcc6e3526582460afa6e6cdcd02612dfe10e8b7ea4c7062c0a0525785e60dbc92b82bca4c314242838920a4bf45fc5984e418042390292ec5090a0e279292dc23324b31a6c57540a180b6098c05052578c460c3292ad25312fe140c4be5253930e27ac28289f8a447016c05041df89a20fec25f41db83be076a72fc0570256397a2ecc5d907c9391e03e8e831c8e488a928c12b00ae10647f14aff8ba609ca068c57d1c9209ac57f8d59014e178406885b081d3013c22e80e8a49f119468c4e1f9ec6054c70f4f3188b23cc47f541db83b60072926c6350cc117162e286db06d6198442586be8d031a04363506d8ae641b2909d2130bc1492e2538fe09ef3180c7bc4d1b88d6346a924c41b0911204628c88111e8d491e1a386b2a48b0094033524388424112567cdef1b6e2b3a920c543186948fe2e38cba8d6f00cc35b523d8c4618a42a947bf85ba1f1418887bf0c85214e4258ffc904b1aec2ff882510a548ee79b8759170538363e48e0ca4731134872476580761d92423c41d108e3e1a8b2c5e71da904b6025812ca1e708647384dd18ae208c46e845318a8614c2785c44922c9334603e807900aa3c2a423c0391c8612a4290812b211a01f475c912f21e51a761378cd08ce719cc423869ca3b30bc48644cbd997a150c645439b83ba47621cbc2f105b50b161cd82c5072d35b638686cc95f318e456ccd6d1ff92b5656b8ad515f22b6291bc21918e147ce02b841300723a3c03c84c7222647ca91ac44f1c05342601281f31a1148ce01c841300ae01ea918c1f3165147be2a18c64876f148c1db518d888e47ba56bc6b915ad45962319164a2ff46348bf515f8a32457a768c3c91da148be1068d06a45b112c87349f3816227ca805c45120153e163078f84a4571a042224fef8a3e3fba914c1f31a19489e12691e0a44b10646d140e98bc2176c124855701d1488e7418ed89d9f11ac7248f991d3d0ede1db8ecea3670f248d94fe99a421d2c3a284a1102e1f8c7f450038806400a6f6c05108d639246f68cd88ffb0f7c3fe850e9fef07cc7fb52218fc613fc82d4e4b998601747254e95804e1cf43e58e951fe904b622a8407025937162318dc4a43f361c138521d8bb6361c71c521b898240aa90ac42119e1484621092049fcf15c47f352058c1a147c7bc51ff8a6e2baa8dac03f23694236223908ca3df107424351eb8ba234ca75cc0391d7147a6349869b18e93a0e0058e829a4705646918e6aa3cb321c62185f71915478e2e9837f0d9130fe1188c3ea3bb456c1394afb95f22b5456dcaf915f52b5e56d8ad515f22b5a56dc6db0dc61b5456d4afb8dde2bea57cc6f50dbe2be256bc6db0da62b5a57cc6eb15f147661be9142a38304ac210852100fa12348ec82d305fe13c42778499206e121c22391c100a237e425f83fb096218947d151c18a421084095807d091a0a740ee91c104e12a2e0168a8b01114766095842100fa14847cf848ca3830dc41be8e2c9f3f0a747cf51b5883646d20b8c17120b1423620d908ca36b12bc721469589f61a526b5c14d1ad637622a6c53707d514b601c8e6707ca1954296854ca35308ac12691dca3331e641484d318012018469883e6a32f16a4244519182e234e28c5c5710bda462a8c3d0b310963e528becf3108ed39a628c85f921261f8c6f78db71cd1402e11d86a92015448611590a10e961d2440b8d1f1cf610b48ec475d8426093473d875d224145a620a8488a2cb180c2454e578be6115c23c4533804202220f2c1e50a6615a2575c0870e961d2440b8d1f159f395c2cd47df841a1f7a3eec5290fb92b365679165159a1b8c57551658dc21be456e4acf8dea1bcc36d8ace81eb03cc07a80a2a2c71b4c4eb515da20627ea2bfc57f0a693f6e26d8fdaa2b702941be80a2a2972d74794cf2916d52d760a8815316b906560b58e028323008420381910416065259cc407167144ee232848aa26f26744ca828513253dce7b99108a22b017423483faa1b3113c69d50978aae45f283ccce31e0941ce81190558fc61e2c6834f9788b2210a038c07104b126c64c88f971361413e0b08eeca03b114469d4fdf82de41627eec21123c53f5e02290969bf700d42288dfa9f7333d44134fa5889e3e060b08e029be337c414747a1901a1e82779c4031de53db628c80311fba129c2138fb899f7102467d4f5988063e027aac4551fbd3cf62fc84591e62424a78fc035011d3bc601a91069dc7338c8c94ec7820e25724e0c9c113960c644eb4c01895e)))) (q (q (ReplayFast.packedGroup 6 0x131409a8243187e29ac939c8331b5549c6932852108421234423860d1fca2a1c33584c50e1e1c74419812b0a4206fc15f813502c2090c5368b80a4cb04ac2908847084212345438e2d8e3a31d60b181be948329046a68ba0950f108429080ff025613c424c9037211a2a1a423c0ff0a421084095807d108e36042788499150f38b425f4a8398ea2a0c5434e2d9cc212c23dbc52105aa0b5c6ff8db1097e189c24c87b69b6313ac6d884ee86f30dbc1bc8e2ca4c710ec21a8486896f077425b4f4d88b23d3292ec4190abe41f27dacfb52059495e2e78722a453088c91452558c0a3df28f0c2d3059e062a8cac0bf056d16b617e82ff09dd16862d085ad08892a961a98a6b18792a0e5528a850da62a0a552c6df0db22a8a543caa7150e1bac552517d851644ca8b4c441086608ec871d06d0b6d165e2b982190b2d42b61708af8a0f31a7c3528d26a0db1a8c3558d268f9b1f3468f87cf102e056c34d8511085a165282cc5f908b245f21b2c409004e0d92410c20d10413fc622890988ffb11542038f4683bf16dc2da868d0a6e1ff207bc0f703bd3cb61b9818a9d370d7c7c14e59888e0f8a67cc4591cb2025a3fdc7cb0fca1f443a087c719ce33e23fbc4a7078e14343fb87fb0ebe1f2c2b78e9b1c9d3c6e004829901493c0e2b8821f04ba47840008a5f1e59347611281f31a3936962038da49be309748088df120f13b4e0228459004e10248714e0d8162059401d8e0c8b7f10243e985be9d471c1c3644e1b86860efa5b6c21716d903f607e818a9be310240228e950ea640426e6c02d1b99344e2248d1280c301842b183fa9043093c4104dcd9daa3fc26dccdf1245d34762f68d1c9ae715cc10e8e1a81a3118c3088449249e09ac7c880d09a0f0844683485592de260c1458978833306647c147eb8c6e044c3f586608597066405d86eb1f060b2c6b947d985f619b23b4d0c110aa12e225bc37d232912461a68d62881b1d9c3b48d470fb212dc206849107ae12c2088c0ed022121563f988549b57193485641018c9a0bd416040fb820203ea6adc0ed092602f425b8d5b021d360e3408d7f0b6d345e22b85ef222133fe202904a99bf11848b44c1f81aa04c235bc21d0a8615cc3c786b71a2e1f3c18c906c974f0974015821723c12dce76a874296df10849164afb95ae2bec56f4b5f835a028a5abced319c63a8a5a9c41522292b8e207911494b737ac66f8cfe94af48bc3988757105d294e5298a570632296a570ccfd1b7241a2544c87b14cb1b7c43b4a5f99c64042521c78b040d0e561888394947f12c41fa4a3d82de35024e6c9c706222732518c24d1dc63a924b9c38101fe1b2c31584be92e30da407587368ed7145c28d8c1e8ebb18448968d188ccb1ba4332467d879e0f542a843e1805a36ac1f045d992e649744b843a187a60f3c258439d8d16349a0c2c18507890d061538d83078506ae36989a281b320d406c414586e20a7c1e140d985d6198a06bc5d90aa1033606c832f067e051406680d7035505160a282f30ed50cf61ba8707078505168038144836715cc3ae4145828a035c06c833f019a0cbc0d5c2f31b8e3c6c0d58e45087610fc33e414581b20cfc19e834115c20bcc0d9813124aa297c06c833f068205141b9839d147a164c2c883a1146128f652f82f3036604c406c833f067a45ac6e68f03068228fa1cec0d9067e0cbc5328cf5001606aa0a2ca5f05e606cc09880d9067e0cf48b58dcd24aa3c0c1a08a3d028a09ec1ce8a3fa0b22d5c4c3439d8b261644349839d07432a24571850914850e761d08b6f16be05444c0414585e6036452f8f0324aa06cc0988dcd147a28fc2c985910d2605141d0839d18c1051606c833f067a0bcc0d9813122d637347818145174e2dcc5a98a89094e2b8a5d3c33f067a45ac1d78ba6947f0cfc19e916b0682495c5b98b6116a6129c0a88a3ea4af0cfc1978a65001605020d9c1b301b135361098d4ca4ab036492a81b3836628f292acf03028a036419e833f05e604c45cd916b806a022a781c0d9067a0cfc1a0821715c326dc4b88509135929961ce882d19a12986202880294bf036419f834109c63c0a51ec33f06823c0a518cae1147914162828a5f0a0e140c515450594c229942828a3094bf297c5165161887e007282cc9eb13fe0f644f04a41842235320a2c0d906820cf4197833f229e29041b98144948329048e14d8d88923632520c0d9067a45ac19f9059075a290492a80d722c1495606c833d05e60d048b583ad229e0cbc92a8f1b0261495652082d505e6394c03c812505aa0bcc729916b19ea036419e833f068216cc14f8605075a290419782c1083218942b281e9002e498a8b5c0d906820cf419f82f3200e45aa33ec05b0cf945ae2d982d515123c0e7819254a2c3452c4b78981038e25c233ec2d50cf92d5e5b2815116ad422e21984410b7119f633e80a49483401c5204d7b88124582520c0d9067a0cfc17983410b660b541538a8914824952544c1b30e3e0f0a522c2171511290606c8341067a16cc15382d505e629041e1871f1e05290606c834103663c0a51eca45147a140c52040d985e645ac84582d5077603640918d7a92ef21d4430828310b9036606c89770a120bcc8b5908b05aa0eec0d989f912ee141406cc0d913d60bcc8b5908b05aa0eec0d980d913ca141c4bb497d86da) (q (ReplayFast.packedGroup 6 0x35746cc84e50f3a164c63883531156072c472479d9246236c454894111d622341af81d905ba1cde6cf80eb0f390e460c9907f041624242a8908b064213841c18cd31aba135c1c8859318e20d4c39b88ab87b21e944954737916207144724391916e07144754193921232d437783d507a631d446f88ab09ae0d7c49390af128644bc32488b909ca354417181d50502223c47c8193062a1cdc1c850af996a1bbc66983d9210b138448b507f9212138443484d719a6217c43583d910e216a477b48a591520f64452448f85ca0f541e88737091e07544398d9910b940de19c88309b1b0e04365490b92860f6449349099b1a32d2481cc1b1216242436b89029fcb191c69a4fe38d2632d24acc95912a21be449e49598dde1bc449c493b8ca634d240ec93b103925564aa86eb0dbe25627dbc43f00321e940a34957887e00640a3493b92ae24fc36f893a92af1bdc37289568aa7195c2a94ef787aa0f3c32485529dbf191c33c86ac9d47192c1d04e99888210e41b8920c9c8f05940b383bf215e0dbc8704e2d854a0f026efc343087e00641988146999f333c6434d7d886610e48ed84e109112e261ea83d11af92dfe5c4821f16fd36ce45d8947039223c26d8c3cf07892b0674c8ac096bf005421c8b5e9b3b19442584cc987aa0f442e88cc8995732ac0e281c711d530ee0eb87869837306c4ac86e51279306e37886d9127d25564ab86d912a9304e6098c3b071e306a609c3890716304a6c6c6eb10ed06b60d681429afb173c2b24d4d87aa0f444a08d99116d34d633c8d268bcb110421c8a8b05ee05142f24ce38846138c03a455187aa0f3c324855099b3139c03a4cd3879e31fa668c2171e99318e6318874998f331c49d893d0dce24e2663ccc712a21bcc4aa4cc78dda1ba44a74c7598ea1b8c377895898eb254c36c895098c721dc373887897c70844016824d1dbd117622e80009777006c0078015003237f25c0c4a7181d2d562f98f428adb339c3e9920883c307842b64b5190e6170443d4af98866003c047808d1e32429256fc433001e023a56cc659058523d6471831911e92b4e1898311117d2b2e219800f011e0d0c0464ac790ce21e418f8862958b1104219823721c52b0e1e783d115832c548b94abf81da0bb46be8660957b08c41178b808a5b10dc2964ab98a2e454255bc0191ded2ad6224860d0a4a44ea53dcab50ac90f9653d815507c92ad62318ab3881a35642ed449f8012002c25d849f08760fe2558c2d50d8a159a556d0390f26128429b91bf0a2107e655681fb03f2394c66c4aad8072107c6684aab8b561c3c35944b785fa12da357c6790c8e1bec3574aa5817a1582545c2f7054e36ba543c2ed01722be2541c3830bce0a2c89b4a7b97c60f940ad8b5094d719fc35a43e594d6054c1f24a6b97c62d8a50cc37306e2029a39bc0eb06c21cda50ac7130fb10e4e377828b07250b1e07682c6908f1c546bb47f3869647623e0c0371c8d1ede0d78e0087330b9c1cc87c124991da631c86dd15b112e632587d8859b0b343f984b88ac30b7c86544ab9d46188c3ec448f83b225c220bc1e705b510362ed81e70bc10f960a8815516a90de622683e483cb07942b483d5003907de1af81d505c607da15fc41b088e3f1215ec389041e431a000c22b049a46a42b98001040e338c834420382561484210807d040634d415f87b71ca63ae415e42bf8a421084246812b00fa080c0de82a71a6a41fc0f081fc857b1084095807d04061edc210812b0a423a0c2469263040606f40db807d1a6a0a9c7298df902c629ec1de862b0c461c7484242038a421084246812b00fa3edc2b0841709d616b42778db10942192c387871d0c1a3f940df814b057e080c0fe82d500aa3f8c0b18135048e353415e8b81177647bc54542bf884204ac290807d1b623f942d68e83079e00e40ed81fc84071084095807d0a4215842468db1082e181c101860d091e004c1bc82bf078a14d21bcc52108421234095807d0ac236c471684ee857f1484210848d025601f42b084171b62181c1018fe50c1a13bc38e870f09d6192c6d985ad091e498c8e0818d08de018c63882bd06f21a2c31784ab057e1da44e3884706220b745638acb158a286408883ef01da1032423caad15be48fc5694769908e1da418a8abd157e48fc5544769956a2acc5588a1515722adc1f780ed0ed1211e18c831f15862b0491f8aaa857b06fc72982bd1fc6091c09a8a6c8ac303fc2b08627097e04ac210807d01fe148424685610c4e18946318a87206e3634243844b04822a0c311907f1cc22a946638cd320d629dc4238c710c0e0bdc3598a6a98c71484210848d025601f430584bf198e41fa541c421025601f42b0862701fe2a1c54184bf154b03fc2908421025601f483f8cd305ee31d2543c2d51b392a0e2b086230256148421080ff0c4e40dc6c68487089601f42468847048235343128a8720fe398466385cf19a641ac30382ff05ee1acc5368a82950f03fc2b08627097d211e1bc830c8ac31484210848d0bce04ac7db88470c0e18347f28a870cd61314387871d037e052c93292710102158409a8e43048630fc93a8bbb005a2a942b98ddf0d3631aa552d27314d62a947568bbc9777052c0af82bf14d62a945dd8ead18c5390e01c8e428ac304ac210807d20fe331c2b081fca4eb31c4040812b037e) (ReplayFast.packedGroup 6 0x390a030c46700c10e7e1ba91b680f71a3403d439d884e3cd20e7c22d039d0d0601491d084fb107c78341f78bce2b6a0f4c1511ed9074622b851c835b06340e84145879246c2070c15522ed03661ea83d11b3102e643c807b996a07dc03d801b001e005400c88770dd237f203dc0b909c601ec43d819301b2038405c8a8b09060f3c007801507a2358205cc0b901b332d40fb8c628173064c07080b905ee0d0205cc1f70326038418c885d10d22e241ba8cd30036005405c82f9099a05146d781e904f60b6c07988770c6613640d6827d1a8e036213ec787080a21b442d8d9510d502e65c488770c660bac1ce81d5073e36bc1e082ef10ae3e84331827d106e1e7c187886310be15841a180b910b10e7e13d8fa110ad0e76319839d04f60a7c44088dd03ae3e821cec2eb0c6636bc1e082ef061e0e7446a88810cc6071441b88bd0f3e0d0c2b080b911310e766d782d106ea2bfa0fbccd303ee135c194c55109c20aca192ccab116e22bc0e588ac856721c443483d910d507de0c984b9196a07dc1598d5d11d21bb447642b381c2064c17d8cb500f607dc2e9833d06ea0efc56282b324c2227470d83291dee072c49a42b38dda140c49341f78326038403d81f7056624fc4f184db0a0624aa159c2fb1b5e2a2c4348375079e003c00a83d109ce01d43ec84230c46182c36441f783260bec2a8840105660c942a8819301c201ec6698441087e0c84479864b03ee0e72192c19301c232d4219801b001e005400c8daf054a422c0478dfd10be146c5b642b38802064c17d80e10aa201ec66982b309420f641908daf15160a9445b81c511950ace0c980e100f60c9415984010aa20bec669864b064236bc54582a5195622ca192c7d9032506b60ea81d711b903860c981ad01c10c6603d887a835b06c40d640e1892601ec192837506de03841cf88fb0c9a23cc18c8c6e864b0c9424982fb077a377c249832515be154484584ab02da29044648ea30a062312255c07b09260c942a8908b095635741ac44ab95be29043d288d28653232437688ce864b32d400783ad064a3c642c94325996a01ec19485d30746124c255832909261104219843907a20c9414b85df1abe16c419283ad0489174e4a986ed127d164e34b869318e10c962208433065216dc1d6849300f610fc00c903d064a20c42c981a90291164e1d6807b088210cc19485b7092640f4192883112ad0ca61d6849300f610fc00c8551054a422c81e832903523c04192c8d311e60c9491b432992ae20c446988a1065248da0c9c19310cd124e0c98867196a21dc374801b001e005400c8dfd196a1ba416e814b035b10fc00c81ac8723076443042dd977606c442c42cd86de0bbc19783bc80f701ec43c8cb50da621da0fbc2ef06de0cbc1df40e1888210fc1b7839c80f71ae465a82cd00f607dc26b82dd01c2124c4788cd307a2132c27084e51266246c44983d905be251c8978d5f11760e444a640e189ae0382249ccb50daa01ec0fb84d705ba334c1e888ed099613842728931122e223c48582df225e357c45c894b072301941f78d5a85bb24a436a892683ef07dc36a86d7127107de4a886e1127901ee65a807b03ee139c27084db1126133c49e8d5d125224cc47880ed017a0b7c66a87f50a363fe20fbc55100f607dc48d407b8aa20b3435c8cb50dae0b7449a84d701c213942a888eb09c2135c007801901ca135c491888d017a244c1e884cb125e01ec6a683ef17f501ee007801503d601ec6ab42dd996a1b5c007801905ba139c27084db1116357449088e901ca02f460142dd996a1b5c16682dd072212e44904391859a1ae426b80e109ca135c473800f002a072c0e488c511660a9403b81fe85bb19c465a86d7059a334c1ec82dd12210386220843f001e0064272864d1a4e1a2c1b7832f1f2603846d542dd99a60f6431d84e51aba132c44388e5121e124c16e853d0c410b7666983d90e6a1db40e58aa5058e230c187818d1c590b3635c819319a632d448184d711fe1544270890507b223f20c9ccd3196a0e0c0c986b90db2240c4aa84e109ae154448d892907b2251a0c9c19310f107de6ae894719a60f64494864b1b0236ca0c9ccb50de224240c981f7183625648f186231b020e420fbc1931212334c26b855103ee138466483210996174c8f1900f0c4619bc34284e51b020b7445283610b2622cc4928889059a247a2c9c3d9116e2504446892f059b0b8c0eb80ed07de0b3216ec8b1121a244c443890f11ee245417181d70c7a03b4249835d1a0107de2a88cb50dde334c485908483272424669819305ba135c2c981f709c2154419041f7996a1bbc66984cb201e363433784e509c215442de81f7122e22c44868913121e173c31e84930fba24520fbc73707b2236c45b888d03ee24ba39bc8d71166222448f81f78502019407681f68b27334c89784e1064236343118d80864324744a483d912550b7665a86f119a60f541e88c1b11b225cc1af892d072244bc6ae8d811b3224d4474864b126e0b7449081d907b22444273888b01da41020c9c909196a1bc40c988d9114e0c841c8c3910aa224d21c8c8b51aba0724474432186be32d43788cd307aa0f448978d5d1b02366449a88e90c9624dc16e892103b20f6448884e70e6e222a0c9c9090706334c1ea83d10326138483f820b0642154484584d70722))) (q (q (ReplayFast.packedGroup 6 0x21e4431832710b10d7e27187288673075461e83d1158e1edc16a8e9918be35643db837507350cce0398433001e005421c80750f3a122456142cb996a064c6d68cc684e301cc42e8863039221c20f2c441001e005421c801907a210340f285da8337217443a828b10cd03fe43c807300f61cdc1da8ac281b3005421c888a80e703fc06c858910f201cc0ea8271048e066a138c0ff01b216240ea8433001e08fc04740ff8b8609c407f835301b21624332427180e621e406c858903aa0ce40cdc8750b22217a085c3d5079e154a07fc2f10c950366039844108660d7c2d8845b01b20bc479f40d9886601cc220835f10f201ec2e185b10aa21c8422d88310c7e116c0ea8c3d10f201cc220843306be16c42a8810b0b86036403d872106fe16dc10585370da207741ea83cf001e0f4c00a82711c320ccc07f86c10c5e07fc7e6865500c61004165819b22fa319222dc0d900e621e403d85c3088210cc1af85b10aa21c841bf85b70da207740ea8015061e09c470c80ff0d82171c22d833310ee218c42b8a8710b1116e1ea83d308b5171e81b81fd0692042c187807b0da20f541e982fd0c5e07fc32a8063033621941ae86728337221447189071202066c47f435f8b8610cc00785c70c960bc4332808f06be0d6a332c1d5067209040b4835486bf052c03985c30c960bc41af81d510ce0f3c1e8887510be218c14481cb189e31145bd8ef318a9192e06c81dd03aa07f219cc433001e0ce404682408b8f075411f85c68c7f1fd447a45c78866003c04783ef10bd170e06c81dd03aa3b9a1f7cc71044229d21cdcb5110e90cce0ee801506650d7e43c807b00e61cda199c4b704e10b2e4a78931111e23b40cd8926822347247fe40d980e610e422080d90bc2078443c887b10c221d443986d51b962144405883921ae21c42a888771ffa218c32b867c81b301cc06c83750326044438288790596219a088c0d907aa0f4c1ba81930d8618bc088887881b301cc43c807b01b21c1c430887510ee0d7c22083d508720f44199435f8c6601ec36883cf0d9e0784439865f106a201c86b914510e107861ea83d103c10b2e4308875050a0d7c22083d508720f4443b82cb066736642ef42cb85ce18cc03d86d106f62204432411180e601ec00d800f002a00643948dfd0c96211a06cc86110ce01cc43a82850872075422080d90bbe21cc2e18c5a80e721e403d80730a3e04420cdc0bd157d044621980730872121c21081d503fd042e31f863311dd01ce0cd811102161ae403d801b001e005400c80730e4637f426d884680e7042c088886706c6066c0398857079e0f44211806300f61b440ea844108661c6c26484d510ee21b4435863321a20b2c55f883510b202dc05e884d10c63e3c8ce90b10b7a16e430b419b87aa0f446cc800f002a21a4561807710e60f4c00a843907a203dc43683ef19290446085867100f61b441ea83d11b32006c007801500321c7438f8111158601dc43988771bfa18cc32f8835109a18f42e3885b096e2182088c07b0e3e1c7417b810b0ce21b441ea83d11b3207541e7801b001e005400c842300e6018c43988771bfa215c1768665106a20fc42687330c7a171c42d886106e60e6c4368111216606340cd886507760ccc42c45c78b8e3e6a085c07b11261cd403d81d5021621ec38187091b160aec039886700f61b441e7801b001e005400c83d110d221dc6fe886105ce18cc0cb819d06be366c330885b10b20e1c41a87af026a43144324073879e0f4403942bb8036003c00a8019113101ce039842282171cd443d807b079e0f4438187091b162274211807300c6006c0078015003221dc4338dfd10c2215c1738e9b0cca0c3c18f883f10c61ccc17882bb016e042a44ecd8b00f61c0c0078015158601dc43b886710c23a6c1878323063e216493788628e6b075421c8015014a077439a887a9133219c6fe819f10ad224e385887a911b290442f488ba3ba09d207fc3d307a203fc25f4889886610e41e88401091245fa3cec3cf07a21e72440c3151ecd0a5629291da83ab075443c807b053a0a543c3c73715850a560ea887900f60a7439b8cf503aa0f441ea8d9910f201ec14e8875088210cc1e7800f0f0e0a5442f808f0b6e16446438ba1206a09623c3c87310ea11041e7800f08720f4443085df0b8632246568c7304b22e8c78c83c519761634438429d88660f3c007801508720f443078613053a0a8c052885f011e333c1e28a4510e2096480241d590f201ec0ea8877076a2b0c3098d7c876b003c00a83b483ab21e40ea807b10ba09ec32e8633110e1ca4390851f11022b0c0318786910f217413d83d507a218243098565158621cc0318c3a83ab01ec44381d510ed221e00780150e3a35f456183b599b201e20eac07b076a0ebc368885d04f618cc8698835109a221c152829710ea21840ea8dcb0f0e21ec031870d23b62b0a443c85d10be07140e388631e7e21c2440c3d507a207540eb8861199621ca423c50310d51fd618f831511c11e7621187378a3e476a0e7c02f039d1cd61bf8afe8ddb009c81846458c8a4652374c23721550b2e19182ca8d93119493341f78dc607da342c02d07bd18f636b897c8c77119c92e4621869e211a2e9c46123890cf617d833c8b27118c7bc45618076460a28ec719248d12ae1ba8d6c8927191c50a43bd883a) (ReplayFast.packedGroup 6 0x30f442f831310c906c665a81d500e506a60f08073035232d40d881e1035232d414a80730452217c0f081a9196a01ec32e80731a6a35bc393422984522d8461e907904663062114c21116c641e41148c34835319740d4429580e6036403d82bb01aa372443788670da201cc173819710d6218c80b885b0c6e20dc09a879f10ca0c4415b80b702e60d3c354888c83c301cc32381e110ee21bc65a807b0dee219a0f0c0d903c201cc0f2c65310c5078603986a702e6191c43b80b700e61a9435386d10c9e18c403d8ffd05c220dc3cf8247056e0784465831b120907860e5885e838b01ec43341a980f601cc69a881c81b3036400d8019001e00546fe81a9035e32d403981b187aa0f4c35041af80f6219c03986e501fd06a603d886700e61a9c3238cb5021b1bdc43b40d980e610fc55b407b81b201ec03983d507a621ac328862f087e006471140ff9a6a21ea06cc073001e005421c8019068e03fc0d881af021a147406c8af903523e4c81483bf01ca0bdc03a84d5220a2b0a086c10d10dd06be08681af00e506c608680ff00e60d1c1e081af8e3221ba0d4c347087e0dbc1b990e0821b06c408681a901fe01cc0d78d710ca20e840e2871303c221dc05b885710c6219442f82ed062e1da20f0c073068e451a0e2c651074210fc65a8e470dba0bec43b410d80e601ec08641a980e601ec0d4810d90d6035606a810c835301cc07f8347038a06c40d48cb50dc221d20d4c073068e03fc0e281b100f61c4c0d4829710d6215c43a887710c235c417685c50c72218a0d4c073068e06a40ead079048d071638b8e2c836301cc1a3807b10f61c0433c8e9110d506a62199099035106be03d886a835301ec039886b021b19441d040ff81fe06a40d7818d00e60d1c0a5807b10d60b7442b885b10ea35c432883a101d6218c05b82df021a1db442081b10da21b84748867910f506c60398cb51ffa1c4c43b40ff80e60d1c03d871710d63a446b8867f10c635dc432885f062e31ba06cc0730e320d1c0d8851d15f205ca05cc3d507a207942b2407b80f601cc1ea801b001e0f4c00a8019017232d406c8679073e03fc6fe81c510ea1bcc317864710ed07162de80730cf20f541e985cf0c5e21cc32786470ca621c443b88631ba620f47ca40ff80e634fc06cc0b9196a01cc43d80ff10ea1b6c06c40ff80e60f541e780ff0333193c93440ff894202e407f886f19a601ec0f583cf001e00541e882b30906338a0c9c32919a503fe65a80730dba03662498876817301ec039801b001e005400c87170e021c64389887510f637f443b82eb0c6e1714425886110ca0dc43ed407b894201cc1ea83cf10ba01ec1cf81e110f602e443a8b5101b21b4438988770c6e197c41a8807109a03fc438864f20f2152a07fc1e110e601cc1cf887b19820b2435f40d980e632d436d8d8910ed02e6039839f10f60a9c38b8e63017232d4669887705661b7443784830c3101ee42e807307aa0f4406c8d990e2e398c2f28cb510ee03fc03d8d3481ff21ec84886dd1b222d7c43740d983ca3a6403987011ef502e62d3861480f701cc329864f054e0f541e88d99073e36147c485bd061e2b2c1a3834520da290446688bf117a225c46582e103b219143d08cc080e701cc007801500f601d403c84dd10d621e4281807300f6003c00a807500f2138c437407b8172064c03d80ff00e6075400d800f002a10e400c885d10f20a544308cc910e6036438d87030e3a3bdc6fe887b10ce21c417190c110a2202c6e985bd03320c8c18a82ef10b10666860884f0f3e141c42c850310d63a8c05b80dd2196218a06cc0ff10f2064c00d800f002a006443b81c510ce036442c81990a0e37f20ccc3230e1221ec1b18509033221ac26c885681b301cc42e819301fe21e40e2886710ee036416542ef90ca04d40518274859721bc384887b0da218cc17582718cc220d442690c081b301cc42e807b032603fc43c829510c20714433828710be075428a8ddd0e4609c481b851510ce21dc432835d0a063e0c06c8f2110d6063415d82d1183d09c61878315106221920e2c6d110ee21e4319807310ba0bac3308835109a03fc0ea801b001e005400c870b0e3e21ec6fe863d10b642cc432827110be0714281850710c621ac6b8885884e310cc0078270852b1b4414088670e161c7443d887706d60bac3198661106a213435e4271866204d4929419381fe02e43068ac2823313fc3af407b81fe075443c807b158618341e78c5d1886150c1e2887081ff046456180ff032601cc007801500f201d41da835e823303fc39b819281ff03fc08c832f003210fc19f8146823303fc17781d504e20b2c14a8118859735e418c427181fe0bbc0ea83c107760b5c0668332823301cc07f8ac3001e005403a81190199066e0168ee081ff09c443c807b01fe0ce4039819b001e00543c3807505f20b2c0ea832707760dc44bb432786860c9a19cc073001e00543c38075059610cc046812522962162165c3cf001e00541e88295158103fe29b81d508660f3c00783d1064e082c07f808d0672310c16587371b361cba19cc1d516f103fe07f832703aa14dc0a58db122d22de4105807303aa0f3c621800f002a00b404487470f961a14200807911110c9e22084330b6e36c2165cfb7063103fe07f81d5064e0c641658fb6864f075461e83330672)) (q (ReplayFast.packedGroup 6 0x44c12887f119810b7e253850c85bb3af43f042cb87ba0b2625082c7824a1582162d00d1d490aee0078ebb08a2346c09b8e02856f1f8c159c78b245d0aa63c18bea854f009402583c90fc61f843e48ed1000e1f4c1ef83dd09ee3eac29e8574853b08540de4297804a012c22a84070fc21f9467387d30e7a33cc79b91091f5601ac0ec836901e20a560fa87a884e3003c02584070fc21f9476a82710e7a10ec2ea867900d607ac15487011a7909c60258ce70fa640448d6910884c303c40bd876f0fde12d212dc2190ae609848c942298f1636dc10c8f0522563b446b9825b0cee0c1a0f2c021004e2d920f0c1f3132d07562b687c683a30e7476841cb8be6305a0e2c5f508f506f612e8a5f1ce106be1ae839483531a7c75a4199849e07cc1068db88327057c6e3418b869643220a1ce811ccd044632a8e2881e7419c2138fe0819302c401d8e09028627cc0c591e101e63b9419b80de818b1b6436f8a068007032400180c4813f478404f818a821b39340e8410b85c60e4a07fc00f1c7248ac36540f7880e342206cc649095a418a06ac66b1ca502fe223841b1fdd02ee92b872881731184223840f07f234c41fb407b83e6315a03ac415205501ce0f98c42803318cc00c401b88aa2e0c7a583f280330b9c138401598da100c635400f801e006c00c886b00e6194469a81c5002a2a2465a401b89ae064a00cc4a119a60064007801b09ca01d4159401b8032003c00d84cb00f601d425081c5002a334c65a887106420f6436f891880f7005403983d307a219e46c94075838a005465a8a6500e6193c07f401b80321284007819309d900660e2800f09c21324271801905ca0b9c448401980e6006c00c864f10e100660e28019002a32d403983d5079e01d436f9269128901d60398d350cfa252200dc019001e01cc00d8075017e02f443e8621039621fa03ac01b016e01cc03a88ef1122194c05d889f069a0b0a03ac1c5002a32d436f807b002a32d40e286df00e901ee03988831276225203ac01500e602ec43d885910c619e4248401b80e6006c43b807503ca34d203ac015196a071436f887a803721dc32081c50032005465a800f00e6198c41b883f0f3e1ccc0e58643061e0e2c18e801b11361884463401b8032005403982c71aee21fa00cc015196a01ec039886710ea006437a8fe510ed006600a8cb500f6219c43a86e310f50056007807307aa0f4c36887150dfe071400a855700320b9c00d865310ea21ec5a8836320f218bc33786bb10a220e4926810a8037003c03986ff10f6006400a8557038a003c03986ff0e2a1b441b1801b0452036433a887510c62d44088401b80321b4400d886310a607141b1801905ce00542ab800f00e61bfc38a86d110ea2d4443286bb1ffa3c9430e88350636201c42f855b0bc60e4200dc1c506c60064368886305ce0c447924019801e01cc3888876802b003c03986ff0e2a02e4439400f80e6003c21980d5011e02341a7807b07a60f44433810d002a16ac55581b110ee1b4437e801910c60a9c7fe867f026a178c41a8af710b621846a3886b0226123c436885709a2331200cc0d5021a00540398433001e023404781b10dfa21ec03d8867069e2aac43b86d10b56194c6e482950d6a215c435866f03c2434200ac01b0032003c00a8dfd0866023c046807323b603dc4318dc90fe601d456140f780f6219c43a86f9196a01cc0078433011e02341a780f70332191c0d440f780e6003c219808f011a0d3c06c831101ee31b20d4c07b10ce01cc1ea83d3187a18bc188867f10c9043603d886700e6003c21980d5011e02341a7827b1e3206a481e86b30d5e191c55588630da221ec53586b523b621d41b188650cde043206ac07b00e60f541e980d504f6219c0d48647035e32d438786fb23b621d443d83630c5e41e4350866f0cfe2194086903b10c5042e08588708353006c00c800f002a37f403d886704f601cc1ea83cf10ee1bdc65a819910c6194c69a87270c1e152c438829d0c6a221a0ccc07b10ce21dc17386f71ffa21043e18ccd0f8a216c432813510b2067418e82c4821b0c443e28c6d18e21ef42f590bc81ab01ec06a886681ef17e483c8c7081b301cc43288750bc60a1443040d5821a32d4039907900e6036406a834f048d03560868cb501aa01cc1ea83d304521a8483c80f70ca629ac0ea40f781aa08a41e9810d196a01cc1ea86a1187a41e40d4818d01b22b4c07b86471dee29ac0de88c081ef08a41e9807b196a01cc1ea86a1187a2b4c83c87271a6a193c07b81bd119606641b08398837b0c6c1f788ed0b1e23aa0ccc8c1026a228a07bc8ef0636234206ac10d196a06a406c807307aa0f4438786fd038a06646cc829700f601cc1e9801508720a9c09a81bd01aa03dc43b885b10d60adc43642a790ee21ec432918710c50a5e039834d23b1066614b81c5021a06640398653196a1bf438783d507a60a9c83c862f148219bc46888ad11a6232c0f090d483330a5c03983d5079e066419242b785ce1faa153c3d524d50a5e03980d9069e35ba14ac0dd074107861b190bb1069043603d81e110ce043443741e180e6191c0d741b1869e35da0d4c1e1035206be0d7886e835301cc1ea83d3196a1a840f0807307aa0f4c0d4867f0c5d06a665a81a900e606c43878876836306c40e281d50453217c144887483ab) (ReplayFast.packedGroup 6 0x32c21afc33701020fb4228819500350cde1ae846f07da0cdc658435d87da020480e801a81d334ec21b84350862156407488311c110d3628a802720a60f7c6ed84fd0b1610ba0a2c18d02890d2e0b58559080e063422a8c83004e0d2c87882970f922e0c28a8dda86971adc5df433f8806101c58443398bf22b82198c451089e321a163c2c71d490b2e14e8c7083c30784630838b1879044e36c8a04815b043c644401b803602b45cc41099dc633ca056cc2d015a32c408481131e7a0b2c3ad8c568597115410c8c6f089e146434d8155025a10047a388110fc612847038ace825b15cc10e8330822704246588c2d0a3202b408982190ae604b45dc875b177a107c19841138a3211540894109996230b40848c7e822739a408942c7841a09345218750845305a4638418f88aa100c8cd412d9a6e48d467a87b0815b30b4056818f167d02b60568b3e822711541e485f91fd60b1c3f141098a860b2a056cc2d0a321154237840700961ff408980250fc61f843f287e9025a1f4c39e8779020e04240828fab00d607bc05683390bd608a219cc78b04b502b61e48bdd18ba302c0568cbb0ab22114638817502aa001c0d28497070a1cb219bc3d70a860f1421189dc86671f8c250854d159d0cc634d803d089e40e41f384a10a6e359c2e5432b82d235020c7c7fd0fc2339c67987d32212076420384551f561f9439e87e31bde3d5c0bb81790a3200947fa8ef503ea063c3c242c78f1636dc1128cfd2346464c7998faf0a761504347824b09ea1eca138c57b085d07c608181f08037006c229801b173230b41638b3f08a208e43028f7d054e15f43fe802504e22f52165c4031f6600cc89142c7847230b423782c705960cac5a48b31161a013c3ad829d16510cae23782390596146422a840700961ff4012812d0fc61f843f28107021204146f78ce70fa61cf47d5806b03de0cac6e7814b0662417c3c243319fe22eb2195cff117ed0b2e0568d3719110b1e616851908de0f5c2018f551f6600cc21187e30fc21f943e4873d07be0f7425082c71fe22c62163c5370fa6114411c84550792012c096806b1f56040c0e381c9096629bc39584ed0c9a02ac6ae860f1ed10a9e22882391c9507c6250856083c30e1c71e401b803607845cc8c2d08a207c4153823b1e3d0a9e2288c7f083e39f47498e67095a12a42a382c3054e315c16382c90afa31bc5ea8c03070e088415a862f09f61b0434f868b060a0cac3da824d20410b1e28c846f0782149c16342c982a205545f942c798de300c1c382b515750a9e01a80511f9a16ea0f8cc57185a044c59f41ed8506299a0f0c01b185a07b45cc8c2d08a200d428c81e118be310c20f8e6720f607c45dc804f053a441c61e41f19cfa107c0288eb909b2131c4ed41e18a32078465941ed83da2c140898b7883db14640f68b25188600940968103020e2fbc257856083db14640898b4903c30adc72b41138ffa3d4407b410f8be6066200dcc2d021e006c5cc80330afa16f4201845103da3d5428c8fb30fc637bc3e483df07ba14dc2508ae50b6a1a3411d81f1022607820f8c451064e380c2798f6483db00cc2de840308aa179c7d4912709423d5415d81ed0227044c62b41ed858e2eb20f0c1d11755006e087840307ae11bc00d8b79160a07fc21181e0803730b400d8f551f662c645f791b90fc9006e01981710b7a100c61681ed164a30f428c8fb3009605543f187e10fca006c6f787c90fa61cf41ef83dd073a01ac2a284a30a1e1a443ee41ed82e211442de84030a323ecc3f187e51bde1f2439e83df07ba342c29b811316522c340aa832709e6143c34686971ffe2d2a0e8c5611c4a0bcc864410f806630b408784031f661f8c3e483dd03a207b45bc810f185a100c7d987e30f920f7415981d083db3d540f881ed17dd07c62018fb30fc61f2416541ed856e3eca0e8cba31eaa0b2460641139f661f843e98ce70806013c67c8cf31fb2044c80d410f8066100c6168fb30fc61f241ee810f03a22c942508fb30fd21de428c85f3160e475c0b88b2b02aa0e1c19881a683a3100c6168fb30fc61f241ee84a10fca1cf428c8f55025a342c0818b790ac22fba087cc2d1f661f8c3c58f5503a2043c58d922f1621043e7d987e30f16043c57e922f160d043e7d987e90ef21f9c3cc87e30f163d545928171245e14645958155070e415c84f8e13034e07c40f6897101d61d9c08741d1880630b47d987e30f920f741ef87e50e7a1f843e98f5520ea3dcc6858333054e07445f84333985a3ecc3f087d30fca1cf43f187c903a22df2153c403185a3ecc3f087d308aa1f9439e8d0b094612943f187c91bde14640b88c3d02aa0a9c3ee839d0d22143a198c1030ac10cbe84082908653181411b86a31ef9097e2fa825e84c3261c71b897484bf145c8a641458bd6013c22a90e91efe1f8c3f0825f028a339c3e984f51e6e09841f8400f801e168207dc00f01f5076e00781da864f003c68d4325801e19ea191c00f0889032e00780ca803b003c00e43218ae217ac01582311eee378c3a18745244246ca037c59900de345a18cc2151ce10a8683582a08627013c0de42a98ae6085415443079ce2203c8f342ef9f7a0f6a128c5f304a1032621a80c885db1adc63742eb846a05a48b542e7894e27bc0eac1d51f510b8e791875921d109461298f7e8227))))) (q (q (q (ReplayFast.packedGroup 6 0x94601e910683b32cec0f98c5283ab0b546ac8d8683230844839412982b21e8a078d1dd014903b60ae8c6e81d32f8c62e40af82a63ab2055c4f704e102162268e1080e314dc34240698a463d72027c12b1d71001e074804f000e01c420187430e8e1d1439e87cb0fc641442df8684800f001c034804e80e3085c8094069880601c459f404f842e001c63f8069015e064459f804f005602143a287e308aa3d1c20080070e961e0423783ed00720254658844d1dfe09f41bc8e67180611b425485371e2a2fac1948c6e809f1154015808502a61d0c6738f37009e1d2c39883c902ea15cc75480ab041102be00380691672076459f4069842e001c616806901e22cfc01580850e86339c79b81750072107c09580af1d0603b46378e2b025103b604287491a3e057465a8157157207546584069805602143a287e30e8e1cf43a187d30e961cc4003827b08aa076459f84070096379c8258fab00d211dc6de81f503de03b428b8251065a3daa128c27b0642096a0ecccf517a907562508378838b08dc7e140f1880e03c20dfc3051df1055e28b85f51e9904662f78cb280070ad40ab800281e300ac22a80851e8603c43a1400798ae03a408c8007037e1154201902d04461d1c6df87cb0662100c7fd84a1200632cc851840313de20cc5d641bf88aa001c201802d04462d520cacd1f032901fe3468def0a15001e62b8007205a1d2c398922f00fe32ca0cacb590b61063e3c58d06803714640a9914c800f001c5c383ed003601fc003818f174617cc6f990ef1609063e03f8007169e295c5d1407f98fe03a403f8c57023237b45ea41199b4a2cfa084c5fb222103de2b981191a9501fe03f8c5681571d7c18280ab239d03be111802b0bf6145c7a6407f80fe03a60038b9881670ec411e407f9d7e40b2035c757049a4662003c08107da001c00d8403080e01ac7a9807f16623f1c643407f80fe05f401a80b280ff100c0748bf718ca0ad40ad869b02c20982035c07f00d602041f680070036100c20080ef006a363c5e040ef9bca0cfa03fc06b01020fb4003801b00fe02cc2018dfb190d02ce23783ed162901fe0358007080628c4621406b81020fb400d8fa5000e02041f6801b080e01ac6f28b0c80d7001c200879301020fb400d840701d201ac58c8b2502c2373c1058537168e3a9411d875106ba2ca2035c00708021e4c2038b25009e14dc22a8338800f01fc035800701020fb400d8de502c23bb40778bc117ba43c40c787cb0bea1f945c18515025602ca077c1611dda379407480ef17862c3c5d789ef0fa21f2c3a087e522162e0c08185150a2e02ca077c1611bca0c1c878818f0fa21f2c2fa87410fca2e0c28a80b302061bb458540b3837e0ee45ed407f80d6001c04083ed0036379403f8dfb17ba02041f6801b1bca2ee404083ed003637947ac8bc080ff02041f6801b1bca01ac00380e917722eb45e08b0d13de397407b406b81020fb47a9801a800f02041f6801b01de001c03f81611a823bb40c6804f01d2115403580b30066302c4f784a70f8e3ea4078c56d01e102ce5998c8d05d60b2a035c18d08aa3204013806b05ce3012035c45500d6304203fc5bd000e05840778eed031a03a403f8c0b032a27ba03fc1611a823bb46434007800e06340598c2b00fd02ce17181611a823222003c16101de350407480070b7a063403f8109049202cc07887e0816705846a08455038a11d428a9117165e3e0421a80b3105a39b4642407f832a43c2003c025031a013c22a83c9052e01fc23a85151bb61e2c3e4834d17ee15cc10c8f33000e08242798f12832b03c43e340ef98ae41640ca816103b203bc6768dcf04160c4c62f40f199ce1f4c07840ef83b20654077845518860cdc01384a713de075462f40ef81de07660ec8b251bf631620ecc195009e07641288cb683b3013c6fd82511691065662b8195058a03bc62b406b852e27bc23b84750a2e01aa077c06301de0762162c2c51f4a2c9416281959f4a0652162c2c708a231641638451086e10c40748c8708aa0b142f38ed50f8e27bc60242c79f022c947c082c703b10d763bd8bea8697385419143318a3230b2003c02f000d076604a83311661075e51e90f481e33cdc6798fd920360da40ec80f102f6187c3b7406b8f8e1f4c884802700961f443a0806b03ae405422a8fab01da3b4c2b68f6a866f03a45f7433199da2f02077c027009611541e48d0b03e6083439d87390e7a001c89987c90fa61f9429e90531f562e0c07784fd204e1fb2163c033009e0f2475282c70ea21d4c2bc857b0f92001c3ea83dd0aea406a0a2c7c713dd03a604083ed007603a4200801b02d6051408f8df90f8201f47418055223215640fe4145880211bc1f68c01162903a6074814501020fb400d90d9060f37945e042dd89e60c8a074c14501020fb400d80e921b20c1c16e8c42860f05ac08f803b02fa0ecc3e081bf09aa20ca074c08107da006c0b5835d012a051401d846f066e05f469d844f0662022c6328b310846082c34d89e1060e1acc1a5860901d10cde62b82dd86ba115416e91cb08ed06566768b3e828b0514237833706be3ee45ee8f591772156435b8bbc828b0cdc1af808107da006c0ca84370862047c0b5814506c614541d981be86c7047c91d8175076606d20a2c36318ba0514878818f18be45943e343639eb2) (q (ReplayFast.packedGroup 6 0x14dc10481a902c2052c0798ecd0a5608f42d78090847b1144233857d03fe16dc105823d058e01cc8d580610992130c28241c18412000c228857d001a14dc0d481610382074632786570caa16dc712820b047a0b220e0c00300ba03cc10484511dde119c2be800d03fe14dc0d4816102963b34295905d2012361c2ef85db0986134426484bd01fe133c2b08f0905860c0c38085b7041608f4125400d800608240d481610afa11447778ae5001a0704766865103a209a4164cc6502b62fda134c1cf0812300c0ad89ef1da62ef2006c57d00062b940a584511dde08240798de5001a1a94328865303a2149c0ff83c1039e07cc116c2c922be307452a831d14b1073e61e815b17dd0586233857d0006114477784f302c216d48b78537039e08b20b0c2090416058429b823d18fd058613480030afa1144777820901e62b940e08ecd0d4a194432981d103fe0b7c0b0852705c90bbe28c876b18490b960ff915f18ae07cc4cc42df94720b7c64585fb18850b7e62b81f30bf62e0451541c188ce157c29a81c1058d09a600184511dde082427980f30afa379415382690b5e003435286510a4e07440ff915f057601cc51642bb8812457c75b8a2d03e62fba006cecd0abe14d4006808c84d3000c2288eef054e082c2be820901e62b940ff8537047a09a476686570caa31946218e2503e62fdc15a8a26854f04dc415426980ba417480484c30992092e0398504847b01ec1b24209800603cc1048eed08ce15f4302845104723bbc153814b08a216d427982c502c205945978b0d08b208f43fb8b18847b146458e420980063bb40a5800308a2119c2be8605047216d4104822d8afa0b1463f420988a215f430282390b6a14dc777916f09e6073e204868d05de128425381d1180506be1c08f7a82db26944d38311135104560b681148353104422684670afa0b1476185b107ce0f8c004865107f6035e2af8ecc8007329400180f3167d000e5cc81af06d603cc00180d70a2e07fc0d48c7f00f632d42088601132e11c44ce41a988123b045ea821719f5035e0d780f300062e6406b81ff17aa01ec62b899901de148c65a40d7985a2e640d7800300563d840a9874319ce03cc5cc802b06d6119c5ea8459008a02648a682490bce3d040ff807b18ae08244cc870d226d000e0d78b9906d6000c28a85190a2e30b45f2860500562f5422c8c7f01ae119c2be8f410bbe158c2af8cb508221b1436081a902363394275400386d606bc5cc80030459035e12488430ea21d1468a4003881231fc22684010056085c3d680d71bd6300c637874b0e8e0ad40e787810ec2073429b806500060f8a116cbd50056116410b8dbc840b11645ea41af81e62cfc1b58b99210e08b428b85191f2209240158c5700f640b41118d2f0e9611c43cc87810e6238146f3828d039a081417281ae845b0dac5cc908701e615f47c8824918ae01ec1168d2f0bf6070c65a840120ba40ac0d4c4bb097a06a2116c1ff18ae01ec1118d2f0412070c4c885e71a1a102411e853718fe1aa422685b0838700ac10b8deb1b7a070c3a542098a4e26620e1c4291d19035e226823706523a7478a85470a9212a424f80d682230bc40fe40f3994a044415d80f28273106488a40f386de04e4088836b03e2014423585bd0a322e640a984190c7641f4030902d0e8a1f8c3a48d1f0e961cc43c082230b12070c1c58c031dd6129c16f854522b203cc21685fb045a081c104830f049619ca0f8ccf518ad04e608890a3185904466528bd506d60ce47e3857d08a2396c279836f04d23bc462b8459006a119c02b851918de0e1c0aa84190c7641f442481110fc61fa46f7877905be443c0d381f11805044622884f909f618bc0aa857d212604242f38cb50d4a16c408886571c4a3c3c601801d056a129c09c8a3687231064424433986722f521c2c05724490ce61c2836f04d211641b5846700ae14645cc8fcf02a600b49058749229a100468f85e720fa00b478782170716300c19c924b046e10b49138c56870b0dbc134845906d6119c02b85bd0a322e647e78153005a482c3a587490e8a453420087811a3e1f8c83e822d98de08b42f385891e1e0e2c6018339070a09ec11e426984d230b21c5c03705950ce625383391dd50e165f582df0a7a15148d284f709ea17f21b9c217041a2dd2134cdfb194a2f541348b9906d60dcc20c863b00ae212425e84bb0352315c0778cb486e7015c302823706e64492134cb9906d60dbc5ea8057083218ec7308849097a12ec0d48269005a04a410b80830e921d1468f87e3070a369c63791a519690e1660780ef17dd0cfe0ae914c84d3015c20c8849097a398401686051cf207ac41682690416404c3a5878118de0cfc601436f86de31fa0d4c0610c02148c1d381a923bd0dce134882d083212f4424436f86d6113488684670afa0b121b5c2e719290d8e2098e8f1c1e018468140038942000a1afc039083e12a41bc426984d20e8c156435b82c60d6a1aec12b1f750d360b1917083ab45140ea86cb15650cfe15a81cc867344d428943379d7e3ba2196c38f0a360692190c16f1dd90c4e2be8307889a0b12035c38900d641a2173c00719490b8e31586230961062e0c585b0859702c400e41459daa0512163d21f0bbd0b1678b8322852f147c6e24271a46230f2130c38f1329096e32883250d61) (ReplayFast.packedGroup 6 0xc61b40a1994a0364837800301b203b40508c6f005a145c34b815d023217ec16f81c3884e1d3208cc517005a04642f7845705bd04666f2800318b633d48a4821b16861eec15e40a181b2000c076832f0386115c00180d9023203b418d815901422fb410b8ecb1af610ec6fb8b22814305fc1d681c5014209dc133811a8637145c22b831a81db37945c28c830bde0d6c63780ed0736310484e8dbb073d0e6e6f28b8519ea4524597880518ed0d6e64185ef1bca2e141cd835b073f4194084432f805a17ec1088ee90e961d143cc881f0fc632cc22b8577049e0cbc72b439b988208dc10b89b2838703640018c8318b633d40e285171686092420481c28233000c08c418f831e206a19fc4191fa90af62048dbe81b3036419f839b18a231bc00182bd19510e6e19f839b1fbe2e4a1cdc33f000632a406c8c51179a3f7463d42e98aee0ba4917433f867e0364001839f0736000c06c833f073e17bc1648c41176e115c003847918961f949288b230812011474a81bc873f320c62d8bd90bf6145c22c800708f232643f292510e7a2d0c2048ff6872b0c6461e435b831e1f8a19fc0d900060cfc1ad85ef08ae0e545db8b4d073b145c7da4395872a0e6e15b8d16872b00cc2f782c919a22dda1adcc5b173a03bc5ec4343856e11e219fc0d90006145c832833f0bde11e43f18745188240b45c2433f988e2e2c0778bc481b3413c06c42b185620ab418fc1dd04f2080218ac0031959036606c8ca485d31e442e642698d2e0c7a06ccb990006036465985ef08ae09a216fc517067d09a628b80ed04d1036636880d884d300ac8a640d9800603646bf83ad039e0eb411b80d900060ba206ccfdf000609a48d382df06860d3418a835b057603643ec435b83fe07644ce43158006469c1a680070576000c1a6844d0fb212e42a483e309c2104418a89f484d3000c16f834304d2000c1a6839502250d361cd839d18a50d0e2268237075a360c06b8d5d06990b7e16f8003068609a48d3839f05750d0e16f8003072a0d6c1cf8113140612e41a1435b9aba16cc32487d906b50d0e4f483430a12260a16fc003046e0eb42d991450d8e035c32482de83832b340e0439f873631f46568bcf172a3f74629439d8be232b210dc21b17390ba66c482e91aa50ca689b839d15060ca21cec9d3050226f21cdc5fb0bde317a1ccce3b06450e5636686c7059e188c336419b9732066c6454393887648721c5c15f1c8d0b861708768862f002c18b40198dbe00621bec6090bb9036620f80d886df14ac53d43658da231a215ec5f105790ce69208c2286530a0c4dd4321902230b218fc15d0e990c765498a7d0db22a4218dc02d22990c5e24e80fa862b145c648422d845a278216fc7d905bd03ee07d84be862335743ec8a6c83ef07dc198851b18510bbe02b841900c243f2134c26905de1bbc37a8a0685df275437389d685cf119c84d42e59c66440c8ae86f714110b7e89782b08593145c62842c78a32305215dca01140a1b4c501411393a6044c50142a792f2261436f8988839f073c15386f50dc62822153ca010dbe2812134ca0314021bac4e9416d83a205b2061c061018504a60948b9884a3094451d8a2f050228d2128c251050a0a0c5144251944a0a2c51940c5a25203148b189d4835726840d5899e84970e0407f423d805a459a116c9df0da6278a104c1890d3907de8af8cae83bf071c63741d183a20c5c80f41d1937e0c6c4e541cf93a6275436d89d8801b01740069114838f27044e68315063e26fa0e0d103140906a61c0837d0bc103ce26084d507f1035e56b8afb15aa07dc3738adc8187450c02f88488007000c652407387f6003626183fe800703cc59f8003001a09440398003001a402c07982e7162a108c06181ff189a07cc7ef852722be2972061c1710642030c6164073800600341288003001a3f7c001800d201603cc293900b22be035c11d81ff035201cc525820d188506a6805915f01ae114477784f3004a08ec0b8857d081206a40f9820d149506a60d485e703be2fbc0a88c168353454c2538bee81af11447778467201608ec2be860524aa487435580d681872fe40618c76801b0b9c0068c9482c320c485f830c801b03cc0068b3e80d725d44c081c912dd0036006800300d634dc2d48e8a80d7003430085e700061144777820901e605840d481c100d60b220e0c1c10416024c13441c18812009462b81f320ee2f845de8517071237a20d4c1a918fd01ae049820b1782322c6328c4308b2011403541a98bce06a40498409004a070429b914f0d1a300c25384252001070663391270a2e11645ed41a983fe179c2d58409004a315c0f989a120ee2ef434b8be082c303cc104800d03fe18042f3800308a23bbc27d80251bca07442048161029606a40e084090a4e0f040ff85e7004a073c2d58d6322be319c53881c70459073e0a583c1039e07cc1168ad90a0906a602e846703523b3482e900909a2130c2b041d18a4e0f0403982ef14b207846098c24838314dc8af8c6682c3000c2288eef001a18046f28527041203cc23381611bca01740ff84f3054e0aec0d4c0b100763b948b08f0f1625058600184511dde00343008de50a4e0174079820903fe13cc766905d2012134415384c30ac20aea006c003041206a42be845102c2003429b81d10382000c2288eef001a))) (q (q (ReplayFast.packedGroup 6 0xc1422c8ce7108609543468045012e0da40ba818d01d611c40c98c0302b2348c21584f31df23aa2075c0451c82379c0758294825308c40ab8cb481df03bc5cc40fb8a2e1a4c0e1825e807f00fc09440bb88de03ea01fc007192a03bc5ea80bb173230b4010804508b23d240a9840119d208c40ba81530a32300c01f8f11095e10d41f48d430a6e496463740bb973202ec61640ef9ea603bc094c46f196603ee0018cb081df0814077869b043a30b41988155025a100419083331e8d03be3ad8c6e81ab011412e9010818f3d8c3a487770e961cc43c08153004215dc10b82072256092441d8175034a423c0d180651e9e1efc0e640bb8a32041c70f83831f5a1d143f187470e7a1d0c6738029008a11647cb80672126092474340a18d120c8a042c5ed2316094c40c879b1c5d015634d85431e7601543e7842d0f2d01567de8f3a809f04cc00e4013802a00e472f8015010a0b2420f812b0a4600e4027801300aa014c6ff818101aa03ea00ac01518ad00c61278bde802b0284928801507de329200ac0a11bf602142f380a105920d740948ca51c4e02ec01884a71f52129c81980150a861f3479d40bb800e2fea050c0a1010a0dac7c880bb0006075a05dc6170ba204e2050cc7f1732329416f80a1000602142f38bd5005a40b43a1874719ce1d846598c031a2244040ac8eeb094e031a050c3c5010a185c16485e70a4603bc05d80a081df29e4809874b102e31bc0778cb081430ed411180a085bf329473083da82530214164835d006a05ac09442c98c36000c30c41d78256021420c8f91205644541c2807d1f3e3e8c25d84bd0c3219ac3128523147d02ee02b8419109212f403083a70a4612ec23383fb0c7604ac35080bb0cd607f403e40ef8a8646ea050c54313e2150c16f8f44810b028407781d7089a44342a385491f7e0c5c18a8085194a000c1a68f9d01320b245bb906717d90c5665280a101de075c0018085069a3efc18b8099073a2e62113c2271a56021a0ebc31501423e9418d80ef000602141a681d7065e2ed45ba802b0a2e0dcc7a6432f800e0c6e62981d783ae0c566f980a083af03bc18a8003010a0d340eb4315862a02846f98bce862b03bc0508fa5172a0c54648882f0ea21d1481640a181de028404241d7800e09d44de824d049e2f2a077c0ef065e3172077c31b1d6202140eb85fb065e0c6c0778a3d06f503be04281d7065e0c6c6f98007172203bc5e441d7865e324c18d81d7065e0c6c5cb802b1be60cda197c31b03ae0c6c7588397065e0f5418d8df3010a0e5c19782310056001c0ab8bb4872f314c197c0850bee0894197437b8da21acc638869714050de63598ae88637315c6588ca5010a17ec18d435fa08e393a1a0c1590d2639ac1a08749085a47d219fc543078a2bba13ec39706a907ae35986950d59076e6ce865123e107260038bfd1b52328a0ddc007193d058e01983d0825308fc04540b382c606ea042c0011bf6021204cc45922f10216000812b013237cc0428c61174a000c6578007194248cc0f58129197d02166f980030392107c095852300720de404285490a8e0d7c226923300ae444c1fe907d098a10f4317869f0b6e02cc39441c9800611b413e41298be644045ed409981320dac5d28419000231840018fd50006322c65f8fdd17c102665cc8c5700020dac291800303b600041b58ca500060cfc1b5800118fe000c0168e611966115c2f98c6f044e404c0948bd518061d0c3a382531a5a369c2538ce70ec20264063c0050392031a0edc3b10d521ca439286670cd60dec730816303b50fbe0038c7887b7001c64a41db85820d52088c0351a9e04940b280b103b6044406f439180ae0e4208fc16b023e1f021aec16f06b90f560038b7487a7001c5e343d18a86462479d40fd93e603f207dc4f109de126407d43cf8a86266a1ddc15f036d0ed60038c9c87430d1c0a0439f800e2e3a19bc33717a10d6e534828115010c5e22790e5221a0d8c8f94019883e350401e80511c2e3ae46818fcd03b604cc9114017802e0c5a000cc57196200040ff8ca50bf22cfc03d899c8003329400c8001000e494464a431b86b631fa000ccb1194a001c0008c9508320f146528007192a17e400c8cb518fe2e642918543045614c454a8cb30636091c34683b123bd00066528007003200041d085f9147a31bc86c9251083e0a841cf4001994a32c40038c9517323efc0004019803232c21d9d05917a9006600c8ca518fe209c1d143ad88221e4c81c91150a5639fa00cc019089e32942fc8007185a32541d68b3f08223c4481c83311806041c4fa84d912cd0eb67df83a397aa0cc4798401999622e6400c8c7f104e00b41cdd1a917a90d6e2a191bc803332941cd8ca517320064000cbd508b2000200ccca506b617e4003822b1c9211ac65a8c95167e104402e8f91105604841fd902b22b609243a585d72286205c3cc8a050cd6352c148801914010d6e652835b073717e46598c2d07362e621adcca500720d8c1ad43a1a4a2325a1cfc007138a0ad45fc439b88ae43ea1adc5f9185a001c5c683310456054c85090f90e961d142138429102e1f8c7f68d20865f09044d9431b805a08ac8d0904885bf140c1f042bd889a44348f9923884ef135c270903884372a7c3698a9c838b135c27083e2823305445f640ed8d021b1c341832281b3) (ReplayFast.packedGroup 6 0x26e23780c9012d0136027800d08a6025a00ac01508de025c001804f196500560268015012e00345b58fc7039602ea026c01501b203ec1e3845908de025c0018c151862094c174820d0fbe026c0de905509ee0db402681090ee205ea07dc0191841036600a800d012e3f1c5b5401588de0064006809708a6005205dc46f01b2025e658800d017611bc7dc809717a903ae30483a515621c9a04bc097017611642a18f770e96205c3a1823107c20f1c2b985011e71025e05d8b99012e11bc00680131f720e8c62b40978a8600641e280eb001a00d42378fb9185a2f5422c8007192a015c198809713e2100403b8da309b2300c25389e680ab08bc253815b00a903ae006803502fa31bc34d85430d6e0aa4200811f180502ee00c8c7e812f37047a3406f80320fba01fc2d721690066037846f000632c4075800d003211bc05d8013185a00fc0944019801a02ec1cf8019000e2f1c07580fb08de025c03740fb81d604a479e80fa8253001c05d8c4c81f711bc00680bb002630b2075c06f001a0d8c05dc06f017604b4075800d08de33d40378003043e04e47588bb3005615cc7bb815301f61d2c5f08731025104e60068cf507a604b6075800d08de01bc00183db005608c47bb81570e961cc42b98cb50253104c02b884908ce00e430481290a5a484a094c6c5023b12f441682ee81d703ac3ad8b98821f0d3c6ea40eb81d60034237806f000600e45cc844f083e30043c982a102863514087863b0a5631c40fc837d0a4e07dc4fc86970391043e006841f0f26113c237806f000600e40a18d450a5607e41be852703ee2c9c63740eb801a00e472f8128807f17e4115803e80df0f6c03782bd001901be075806f196103ae758800c80df32cc03780eb021e3c0c5d840eb801a03ac5cc410f8bd6087c01f40eb88261e4c8f99038807f42843a287e30a3211e42138429007d01be7df800c807f003401c90a102a63fa2006cb3f07b6043c075806f001a00fc010839a821f03ac037800d007e17e40f991851a5d03ae0758b98821b15cc73d40eb87b603ac086810f001a00fc1d9806e821f0434087804517a9043e08684010f2614dc5ea806f001a00fc2fc845915c104360068c7f021a01ba075c00d18fd039e032895a80df001c0378b37000e01bc64e846f0006001c0378c9f001a043c01f406f80de2cfa056c18f01cd01be658800d007e09ec037846f000609d40f981ff132600c6126803080df32c4006803f04f602b4237800300dd039e22b85f301ce0642056c00d190e003401f846f000602b206ac1991911003659f800d01d6035422c840923963f5a075c00d01aa11bc13d882717a9039e20090972229035606a8b3e81c3463c0d040d581aa003420482b72045035623780c9800632ca04cc319053a0ad43c680051c39022e01d816521320324045400d98ae02642378007027200340019087192d003609c8007023a026401f840901aa003461681e9076a3c6401d8bf8801b10240738f190076003422b8180801b08e422880911e3200ec41581751f22098c02e846922b605a40c38137064611cc006911507fe133c26480eb22be40944f287e9094e1de46378c0901c22f9a073c409025a11a402e80e722ad04e600380990272421c64a4193894e300a0c0cc3103d2301a09cc03f0132102461581bb23aa3e42073c46900ba00ec0b280b101ce0b2c787800c81ab04746f2809997aa026406a80ba825b30d40f48c0a81ab00fc09c811c8133047401f80d517be0264204812d1fe2413c0c087e30f9227bc5d541819e8e2ec2096c40918562f5a06ac11d007e04b406a8c31008a10240f490df0fc61f947068c0681ab00fc20480d5185904b609c812d209e32da09cc02708121e3c3fd823505d904b60228df0823b00fc237811d00062e6450e8cb0823b047401f8b991966102422b8f49185a45241ed411d807e102412c8b98821b16241d640f384361b5436d8aa281d7183c08e40c7843e378a03fc15f024639cc0c981b7036a10ec29182cd1ede038c00480f280df10447ea403f98ae00fc59f404f8aee2e9a01fcc7f007e0f6c075806f0822013a037cc7f007e03ac1ed812d00fe11bc0d6914907da01bc5b440a18d0e028203fd149082240ac25d846900fe14648af8c2f01de3e1203fc1392292115c2348411205612ec03f8021186a3d240a9810d018d04e68a48411205612ec234845710122e8403fc44d046e03bc09c83e30bce128474b84791d8616e43f184f300fd04e622680ef1db504b6237812d0bd606b48a4813907ca060482d880918de008483041818fc61d146948b68825b452409c83e502e620ac0ba81811742302c0968c3483031044234844d205612ec07783e309820cc44bf40ef889a152407741398b7a1252096c519020e35aa095c30d0d0e0e62075cbd502560cac0758c6e81ef0f940b9898680df17ac2b884570042087c7ba8de300de1d2c3a187450d321a3c40b881f0e621f8c23c80f7079a0f2c103912b0f561e9c12b8851101a42cc2ae85c882572e645ab8bd482533d4c1cf40d5a1be1f8467380d481df3b7416240eb808a0a7201fc03f1965013e88a805d089e00f40468f0f009e20aa01fc03f210e0f6a04bc003076900fe63f8bd5196602ec077803f07b6104401081290c120ee429191df0d1a3ddc3a1874b0e62205c1188d4b1f5e)) (q (ReplayFast.packedGroup 6 0xb602981910bce006c057804d0c0e3274016808b1941013602680af80a601bc00d85e70322182c3038be318ba47e4630408b8d26031a038d1211969014e0388c7900a6000c231857d0036022c03880af0a4234640da84011daa1d0c0eb800308c6148468c902d164102be00d808b00e2014c00184630afa068c2008ed50e86308c7b18b3080e33254029801b00e210040d140718006118c2be80708117014c00d802b011631dc00182031842006c057800308c610848828c40811700b40458003084206d428a844908c648442be8c9b01be0c8c63784f304d1022e0018463084244145f18c5680a7006c0298c95196202040ec405380360254029808b18f2014c08c81630a42118c2458437091a10040158123242e025400d808b01fa2cc45b98dea82c7056c00d41198036014c101815a8117074c12c840121ba40d2029c01b00a6022c63f40fd81022dfa045c09504b232542028b3e80a7006c040802b006e0494045806f084247b49078f5f1b463a0c0fd80531db20994122838b0559022e015809501fa01ba034c3090352050200dc08b0056006c84a8b988037022c034801b015a00ac09185610942000c06c8163013101a6056802b0116006c001803b02fa048c0b580690d66046469d8435243227cc186923d01b21a6c2a189fe82b3112c8c840fd884203f2003c543000d027e0b8803b013d05160c881bb1aea055a06fc125006e000c23192110afa064422480b102ce0c8c88c8ee501be070c766852b031606ea045cb99012a022c015cc7f1806056401580030892118c0c881950a4207a40da901908022e3c0018463032215f40a24195832a30b20eac0030892118c0c8857d245a08e420a829703aa06ea0cac02b032a068c2008f1c80e3373476a820b0f8e01c40dd419583ee300a0acc02b239a000c22481910afa06d428a84a71dd63eb40ac8537032a1d220fbc02b000607dc0d18421082a2cd20fbc02b0006118c0c8857d034610040a241e988964332015c02b18fd075e6768c42805700ac6584165880a327208ec21f23fd03a6305848c805700ac6014097a2423022015cfcb0055015e1158234805701bc0158057012e2e6422584630a42088c243840113de1f1c6738c571d4a325204bcb99089630b425381071d5e05442008fef18ae32d428d81d680af00ac03780570c16118c290848b08962e6202bcb99245a10047578c2c80572cfc63f8c0300de00ac02b8097023a080c0b2409780ae00ac037811d01d232742108097029b181c82240979bb21d2468f814d012e44846504097812e3182074c02b00ae01bc08e80e9010207a462b41d983b2315a08ec11d2406080c61a411d9962025412c8401029a37643a48d1f241e32d404bc4a71e4d00ae015809717320474605844b1dfa41c421082031fde33bc0d88bef17d241c477e90a51c7e302208eccb100562e6404b811d0397080c616411d894e41c41058efd0296112c2108fef19de179c08e81b31969047663086931e4e1ffc40b8d4881d719ac278409b96ee06cc5cf409796de2e62015c0eb01b2026c02b811d012e00aa08eca31013103ae00d82eb0396046202bcc7f1962015c7e58c02800f0f1400381ff1335015e02b821d168e015c10e80eb082a48b411740eb80ae08745814097894e058a02bc097015a0f1407584190036018402b80351a0903ae06c854301d6494400d40eb80360e4425e8467083241f4030863b00ae00d408e8f8d00ee134c17580eb023207dc359869b15cd08d62fb8340845f112c1118b25082a3fbc58f81b31689088e2258521209908764008b98822b000c23181910afa176c6c3913e8003179c2fb800080bf0024008811500bd086e31391f0818f15cc06340f9844a03e472a8f2e837f1cac0df8fae82cb30d4613845d182d058611c9130813f15f4001844908c60c8c27d8191016205940b0917b0352027a103c57d0006118c1838f86840b150c63f41f994622cd207ec167006e47b407e8d4283e3263c4c5828b131907a664a81d988ba2e620ebc38f0d261fe20b7ced7058619641f5411182de08d489840bb817604420e5c09b00aa03620e4c3d7067d070e2218392837b0b448b6415782ae3df205ac4f90169034606880028377344c00141b782ae0c9a0dac593000506b67858002834733c400141918c06000a0c7c3250d5904a622f812883033784732417b8876346205dc0fb03a602ea0adc0ad03a603620abc4490005050e231800282730e1c110828c825b009402281f30e9d04a612e8d0f21e5001e00381d8823f001c4124119800e31b2088c0071601042600385fe81f7001c59e40d9800e329a064c007081502ee0038b2c815b001c63e409b800e2ffa04cc00718a5025e0038b3a80df001c652404d800e3242015c0071891006e0038b948033001c5e9400d979e001e2378097000632cc0268007005a00ac237800d04f6004c2f98457003630b2003c02b009a001c00c8bc1015a01ba015c00d03e200aa026c00d173200ac79583da8057001c5ea40158c1e3d6a003c09b009e00ac2f9804d002a001c00680bb18962ddc088800d006a00cc04b8bed0232129c8838099187902ee01585f3009a0064620402b8136005422c80bb0056006a05dc0bb08b20d0c28c80148177003400a80bb08b20634163847916ee00d43f1878b012e441c1ca40bb809a) (ReplayFast.packedGroup 6 0x8840f981cd020e1dfc3c087630e7e03040029244800300045d4405380022eb200cc0010031013e0008bbc809b00045ef404980022c3201fc001178100f64cf828713690036000800c806300045d9402b80022f52014c0011771007e224913a8037119471a40078bd2053a000c06f0052001c77d801b0056112c00f803d083640e41f38d41241e16742508537029631bc000804f0d360aa4604401f803e00060008cb0803f007c014806f1df6006c011c571040a300c65a8c7f0bd21a4c1af401f80de001c015920f003e10040118b3f1d5e31fa011c06f00523bec6014001805600a4003806f047200c43ae8efb0c2244b402684e3080216cc2258eab030a1924000851f0b6e1a040118c03020e3abc4b5896912da1b4c642403180de00a400380010056063404a800a804700a40038fc7167d002e78c800b0c22058411c8fc705620d1c8e98031055644f417b8af505b2008a018c03f04f20dc4011cf2d077e052428f817a800f01bc02480070c1a490c59f8c57003600ac011882f0ea61f5439e875108be01bc0298c03236a00c463f40538056315c00d81070259012662b801b0056008c41787550eee001c129802900de32d41c785f11fe6082c049907118062cfc0a880488047006c62b806f005232544008b3f1cee0acc3a840079962006c62b8d1d0056006c62b85ed010a117c037802918de001c4108129004607e2027c1811e4d01160f981388057011459f802900de30b484a8045089600ac0278cb118ae04446018c6f00aa0ad434d8c7f007a106c1f3816f1a8a271a027c02900de000404a8c57002b3f7c2908eab0472184468c8ea10eba193c8a286b1002a0c7c8cf402b808a09ec0f98001012a07fc13a802b132501363088fd0808b072c03740438da217a428d8378805300a45cc40318f920f240138405006233fc7e086ed01560f7429481050fd900c620283de805b35a4196402b812a00c46da4029809e006a011c5570086174a00fc421241d006e0008cb2802701bc1018b3e80030004009806f08c64232009c0130102000403791b52296004c000806f017e46d420d801b00462f9c60a8c3300520844041874b102e00ac041874b0e621d0c000844708c62c740d18487185e145400f402b98663e1c10385371d0a30ba011c0130036000403780bf236a106c22384630046068c24385150056301465c8b4118b2041c1c78e1e805702fc8da802b012e2fb2015c0bf0836111c2318fad0e92347c0158e590a6e00b45a2922918c100b68908c568047000405f91b5088e118c1de8207094212a42568023180a32e428d8e1505ba3f82011c001236a008c7d6808704562fb2011c001077a128405f87491a3e3c9c65a401b803630b200fc0450d261d34213842b09e63a240ba821f037d006e03780130002118c00d801f062632c200fc4470836118c30584850a2a0f9c72c801f094212a42568f610e92347c011401b8002106c22384630c16121428a80bf236a006c7b1874b0e92205c3bb8d1f0056396429b925b043e2bac3498c09020e423c7a785971c3e05e40bb81f503de1554085402b894212a425680238a1a13cc1a5401b888e118c30584850a2a436c58b8b451f5a1a4c3a48d1f1e4e128408e8e588027000403791b50836004c015801b004640e4254800102963bf43c9846301de30bc29b8be7182a00b458e402b8026006c011800100de106c81c84ad09521e4c05f844708c630546198e1501de0c8c61784f30d2617dc1128aac8047004c5b4401b80260004037841b245a2daa009c00100de02fc8da841b002605440aa8b5b181231bc01e922d220e2fb40d98c048027004c00d8b99000201bc20d903909521e4c05f91b508c600ac0268045004603bc65c402388361e4c8da84630a360c4c62c8c05071e008c08381a70eea01ec854404d81de2d02015c0010f2614dc81c84a100562d146048c61005b008c03d80f88057162400086931e4e1ffc40b802b078207846fa402b8d2605a46e7820b12c9006e0378001083648b45cc4013800201bc05f91b50836111c2318f87077a436c10380131fa2463477e9071000e136403e90a5036231bc858852d064604ec0e3401381362e6a003c1691df9000663f801b009a00b40158001000e105429080e9036a33ac091808102be004c1238c3f23ee12841f0854318e207fc62e815d03e6288a003c02b009a0004016801b082a14840da8ceb000e2d02009c521024606e4233841502be0b9c074806119d6017c1d582b901c607fc7ed8302800f148409181b902be105417390b90942038c27882b92079000600180d90036001c009804d0056000c016807f02ea087c6f5874b0e86026440b8ce70002323c21491808027006c001815b0099001e001804d005a006c040802b00a6004c00380fa80a7398405d404d98fe00b40378415009a068c658404d80de00b400d804d185a10540a6807118ad0136616827b005a01bc20a80950036182c401802b0b7a01347e781530e961d2440b8d1f00d232d47f7805318de08cc34d85731ae6166c08485390a7e0f64411851109ea13dc3d540699f9e1d2468f81530a363c9c71883d9084e13cc92d8e891e1a31ba026c04d167d014e21b84350162119c0b38d4300d24784061404d805a0e14015402d805a31e400d802d00a60644643804d08ba182c621404d815a)))) (q (q (ReplayFast.packedGroup 6 0x3bc013805f016a03ec06886cd01be359406240df81de009c02f869301f6034436680df15a22bcc36f8af081bf00ac013802f016a120424180430a421194007800319ea2cfc10d818f097e19442768127021102d607d802701a21b3402180ef0006013c05a805e81af0ea46d040b5839e0ea435982bb0bd232ca02fc02b19ea2cfc6508c8b14c22e92021c02b08ca003c07d81bd05b500be015804301f6009c02f86cd01de000c05a8b531f223e8c14c829f0c4a18a43568b99046232d4349802e816b00ac15f8cf5167e02d463f80c1880a325205ac02b01de0afc5cc880318fd010e0158465001e06f407d82db0216009c85382bf000633d459f80b50c46010c0f58108808700ac15f8003016a119400781bd01f60b6c085802700be1234200848b086e10d436680ef0d160c2c02140b58056119400781bd01f60b6c085802700be123420082bf01de000c05a8043a3d2030440180df1916010c64440c1a3d22e945b58043174502d6015800308ca003c01382bf01f6017c36690a7091a10040de856b05b6042c076848b086e33d459f83a9078a035c06081c105ea0c0426d84cf016a18bc29a902f0211035e01582bf00060ea4085848d080203ec013805f0d9a19a406b80c081db1acc04583a90382030665e80c080bf00ac305908700bd009e0158465001e03ec0de86130a3e009c076410b805605fc290882881df000c658405f80561194245843701f606f413585e123f603ba013c02b0a3e1194309848b086a003c00180fb037a330c135801105b60e9402f82ad021e009a076c2db074a19ac75340d1805611940de860b210e09ac05385850ad218a42c1911a809f00ac232804e8137138406b4059801200440b38fb0804f0914156400f805601640c380a2800700ac23284490c22026c0018237220a493c0de84c909aa02d4013808907520bc476d9141001e04dc09f8350811339140154027805611940de86110136000c2978e44800700ac04d817f030e03ec23291050802493c28a8611037a33d459f84c909aa106c27184e1016a03b48e1810b000615bc76e8c7f011244f412480271df6044429b802b000a33d423281bd0c2244f4124910501a2100450f8cb28223196c3468111185902262d185a50cb5009e5cc8027042e3acc04440038056026c0bf924f08ca441426a84e319ea06f407d84490c22106c66f8187013e03b48e18b3f012e000c09b80e302132e646168c7f192a1ee4601409f8056112427d809e81db00ac232844901a2493c28f80ed0c22441427081cf021104467e48c028217052c0b080e307c90426015924f0a3e32d2060cba5187244e4645409b805603ec23284490146004404d80950282052422184fb005611940a580a300123c6400891050802493c30884490a42135420d851f09c613840b980e509223e4c2db85b10182082c29b819a813700ac23284490c22026c65a802b08ca112406886110146026c0768011014e042411b916f0b6646bc897829b01ad042601584650892034430880a3013603b4882924f002203f4082c4e1039d03f619a83a0813700ac0688cf5013503ee015846504ce062405340f98056112c7e98f1b012100a6015826b005103be015826b0c16177a06fc0df184503a64b389630516257206fc803186903261158a5a818700fc24340c181fe035a05dc7d7019102e623280a319ae39141368018816705fc05940af85a6471c2d640ad8c0e118c72490451f32100474f823d02960eda055c6232239021e8768f91088e02e4207808715c5027e2c08096813706f435482370dd20ebc5b891750b02080417f8e74812f11941914095825606241bb80a6811b112c0b4808c8127147c15f408b8c8e1ab2043d04d23d6130472c408588364552041c521227502061d58dc280e30b6402c80f080ab147c364405388ca3f42027c447249101360838e1e80931014760403f80de00c6232802a805f0c7454286e5154d00a630582ae80030004228806f08ca43ac20d91971a6d006604e80f10266078c00e401586fe03fa006cf710d9e0dfc053400b9bca0002002c81318dd000e000846508a208e43088d190b6a16dc28f8d74800300bc0018001009d000e006800b0006106c0d14001801a07540148015000200640028048802b0054006402f801a064411d81570d5606ec0a184510afa0c8c766852b02290066005804d001648540014015806206440a1800b03d2000a000c00b009a002c00181430322005400c81e9000100660058003212a027a00ac18d0029000e0018018802b014c04f800d809a002e006802f1f8e16f400a802f1f8e01240178eab007e00c4038810700aa003401786111d563f1c77d82390b7a11442538cdf0562002c3ae85b3030a147c255907b0caa365c50d40718102003202ac00d0b3a00be0418055005216f413a802f00e207cc10681ff148d020e127802880ab00bc0388048805f00a4006802f212a08ec101804f245e1e343be804900a600940f982b500a900be006802f00621084006844b21320034017823b0542020c3069242810700a42de827504760f040f0804f049e2aa415a8052805f00a411d824f245e34940248031005e013a040cefb00a501fe0f9828e80e341c400640698c5a410a030c16701c5017e3358a8c80ab08540e640458782096c536402f8f2a0112002c2b5005e) (q (ReplayFast.packedGroup 6 0x1004051c5731ca2035204cc0910146337401a80e703e6027c4c8408f821630d4047809918e2112c84c8c0508964264018800f012a041c06c806305f20bcc051816c81b30244051895e811f112c01a808f0132028a03cc12300f1026604c808d806a023204cc099021630d204cc0e700f600c40c681691816041c0a8895b01ea018c17e81f312dd024604880d904260262048c0e7042603b410580e708960244107822881db050c1088143043e03b20a1cba1042601820a0c123018504c617890ce825f03fc2e8813e81ef003c07b82da825b284c508828b141d04a616882cf01a1029601880510149049603c84b700ed018e03181308083018c020409f80c6027a03bc077167d01e603c8b3e80fb01f459f412388422cfa088c125167d035e0978b3e806b00d459f4037806e2cfa028c051167d001e00380a88177057411340b98df63b7a054c0310915026e018848880ef014403b407980a201e203dc15900dd01ce096806e80671e2410c8543226600cc2b98e510506039a036c37500cf0bdc055405f816a0312027c41502210136290804b824602141dd4047a01e430c04b402b8152000404c40278322055a00ec05d004e153c00e402780ba017c03940218a3e1c8a003c03101361222000c0011732001c013807b167d001e0278027167e00840038537005646d402380d701da37641188cda808f46d4015804f004e2cfc01080471bae035a023c027236a00ac0278b3f07ae00c420d92050252146c0a987490eee1d1c39e802101ae041c67b804d00da019c1b0838d0096011c05d402b804e2cfc00385372451000e0158003017102ce059802a8033000c00c802a801b00340154095812a00aa078c00301e200aa09fcb530055020e041802a80a7014c01540ad815a00aa00fc01f0055006e00d802a81c30384015407580ea00aa03dc00300f504f60018e1882772ad40154139943200aa09ac003067904ce0db802a825b1d94015412b80063802094c00318c1047e00191e4823b3b3c01540f581ea00aa08cd15b005504460018fd50055043e41d802a8217379401540ff9f2200aa07dc003214903e67cc802a81ef392401540f3800636ba052c0a5005503be001861480b7016c01540ed80063172073c00318ad035e0018bee81a3000c13940bf84de00aa04ec09d005502d600183c08157000c1e140a98006310a04cc0030131029e00182428147000c11f40a1800607f2028c0510055027e00181fe812f029c0154093814600aa043ccd7005502160bf802a80e3060c015406180062de202fc4690055017602e802a80ab258c4e78065132900060018d411a6e00043d84027883a009a027c02b088e02146164045841645040018a76808700ac0018070807300ac02d81dd19ad00be00182d105aa0f0a00ac02b049600540534007800600ac20d8f87005e111c04291b521d639641f38009095a12a405f8007148209040278465031e338470a80970056000c70a81ff04123b3482e85351aaa02a401c813700862b641f2804504e2288a027c02b08ca063c24284d7041203fc65a80f319622a8454d858d154d010e0018357223e0d6201cc0a1027e481c317402f8056000c20d844708ca12240498615000f00ac20d8e59057e001c232844709120f9c0048cd7095212b46708d550afe027c317402980060902013c02b0072014422383bd1f8a136403b4023905600aa003c02b09aa486a001c06f005603bc232800f19ea009c2258efb0b3a3794003800302620bf46cb8029005e138c26c9039004632ca017c02b004e112c00382bf00363f142008042800f0154015400380561194013844b0b3a02546f28efb01de003c00180fb037a09ec07f91e90d6600bc875804f08021054021848b01a213842b580070a8607245768ac915e22bcc2e083670cea1b6c08f40438056009c2ce84650896379477d80ef19ea179c30580f9008604dc04b856f04322cfc0128e51000f308c6378cb5040a320c0038bf4809f00ac013800308ca167435980ef23d2112c04a8efb21ce3f4407c8043026e025c05582c3009e0a940ef404f843226da021c02b08ca028c053800905323372017c02b08ca3bec0de83c51dae0afc69b804f04ee0a94151830305b5009e015802f008601d426684c108ca003c0de80fb05b6421c7c88b53004e03bc00180870ace34cc31286290d5a017c03091e9048a2af41028a9880bf00ac013800300862d4c8438465037a159c31286290d5a10548418087005e01d4266882b00ba148407780b52296017a030c2b900c102d68f480f680bf00ac232800f037a03ec16d8cf5167e0ea4020801d026604f413e80de808700ac0018027005e148402180fb01a2017c27084d709ca0bfc17a80b500c2039c0a580ef19ea2cfc08484e10a2a111c02781c50bce14dc06b40e7805633d459f914b01bf25ec073896e816b00ac021805f05ea19a401784e509ae009c29080ef000611948f486b301ee02c481f80e50012028c09a8245062231ba02fc02b005e02d424084830bce03ec01380d10a421454077800308ca017c8da914b01ae14dc1f38e590012128405282491fc6144c90087fe81af15cc06f86930056035c2ca84a1102a396468f850f09e6161c04b40df974a32fc6e88c0e81af144c6f0859480bf03bc10280ef004e017c34980430006037c1e280d681bf) (ReplayFast.packedGroup 6 0x2e03786d100060244224801513a200d402785e701823882004c06f0062000c0488449064a001c10586d119ba44c400280090106124418780871d920742003c6d100de000c0188521000e021404080b2800f003400086b30016497a001c06f000e14840258002800f00f403786d10072112400a8037000e16ac01a4007806e1b4403780390892005400f80070906028a01bc6d100de00e4224801500060044073803d0062004c00b803700ad00e60128029007900560188014803f000c01e806f00621b4400f844b00e6014c69c803901a6037401d81a30b3e3574191804309da126c25f403b804a007a01cc06f003e112c06186d10062005400180b1007a014c0478d77016a00ec06284e509ae039200fc06f000600f401886d1003e005c01c805b09ca028c023848c80b701bc01e805b00c6026a02dc00300de00c400880e7003e1b4400b8039007a179c0368055071e2dac02380a309ae3574001806f0162004407380e301ca052c0048533010e1d2c124879900fd011e32385ab03d500e6368806f000600f40188038803f01bc001803d00621b4400f8039802a011c22480ad0d961a54053401f807a1b4400f8037039e16ac0144037868a02d200fc06f0006004401886d1045a031409c802f0026045c01c81aa8023048c01b4003807a007c047806f00621b4403b8003002200f400f808f017e1b4406280fb229649b2020c12300f900e603280688007004401e801f017e01bc01886d1002e017c03c80890146026427284e109ae0d24001811900a2039c0368055071e2f9c04586d913d639bc4b5400380de00c4047800f00020b6c02d803900fa0104001408b939225b405e89ec8113017c368806f0062022203cc05f00de00c436880790113011c05680f680f301bc01880bf00be1b4400b801101461394270807900fa00e4050407980de00c400f80bf001e052c02f86d1002e004403c80390262022416d835506ee025a03cc0e700de1b4401880bf002e004405184e109ca00f400f808f00aa0e3c794405f817e00f400f808f22960bd417f82cf05a21b440378031017e005c008803d003e023c02f807901461384073808b090202540c8859f0646034409b8096812b179c17f830100fa01bc07386d10062005c02a838f16d600040f28c351f16031a045c0b9017501e6368806f006200f400f808f00ef0054031c4490051017e36883550f4a026200bc2fb0035004600f803d06760d3c1a2808f017e01bc01886d10156017c008914b21ed0046368806f006202ac21a844900f200040ed848108fe0b94036808b0c52004407a830100c5004606f84eb00ee004400b80871f4604fa03cc06f00620144052812301264224092405f80de00c419286d1007a02fc00f8345015600d42d5808b069e0a9c047914a806b01bc02f80a8803f02fc01e806f00621b4405a8035003e35dc35984490156017e082809a806b01bc01886d1006a017c225801480bf00d4368803d00de00c400a8449014d00d636880bf016a00d41f28173013100d636880bf016a01bc02f8dab00da0094037803501ce112c0188005071202540f98a5280bf1b4405f805e806b00d403c40bf80de00340008c7e8177044c4d0828b13ad02e608986ef0daa276200fcd77003e1aca056c381017e025a055d0b7035e025a051c0a313b2275c36b89d08147028c50586f113f5028e36c86e513f102664c489790db2261a047c23b004901de0a58146806f044401b80768103024c00880fc80db00e417f80a0807b01bc03689b9007a26a437186d90dca1b7c4d989b7135e26d473184e50906020201ec06d137200f403780310da2006c00982f905f602044da86db0dba26cc24189ae80db01bc01886d1002a00f403780310da2023c4d9847f013226a4036801b05f2020204cc06f011e26cc24089af08921bdc3788098811f01bc224808f13521bd43778099936a02e44db408f807a01bc01886d1026a01b400d82f9136a0204379847d135d02064af89911356019403e403d80de000401886d1001a00ac04089b90f4a011c00a80f9023a11247bd89b706ca0eac1a989a905e20bd4375803c81031ae4040852100dd02361088b6a81070d1c05a4081935e26e436e86e50dae26d44d48493136d01a6073801303e62572033c1230135015e0f981aa8093077486740198062021c04980351fa6006409b8132803704e405540138272019a006c01301ce148400d80010062012402e822301fe105409f8075214e12f408c8b99010609240f384170bce04bc08d80571f4603bc02686290cd602040068e0b0e45015e1c183ab017631c2026cfa301de01a40754049802614840858b99010601340258048809b004c00d81651d81012600d80130106302a00dc58900362e644fe8049009a004c07381210e96205c1158521011a023c25390ff00ae10048fe812f0919023e0868c0e811b039c1158193015901262c4801b17321484024804b181901260098049009e327a041c0e7010614840d68cb28107066422485e7010500ce01c90ce804b01bc00dc0990216023c2258001006201ec00d8297011a027c07381f3078a0f3c01583c503e6027c5fb8c231d8e266c07a806305f2098465e401b8002023c225809101aa014c00d84010246147c0738025014600cc08f40d5800202442f380ef0a3e050406180e7004a))) (q (q (ReplayFast.packedGroup 5 0x400880e7173232cc65882050191000e00280e700460a2c144851f0706001c3358729024e006c1c380b7004e00ac0ce896900062834009812c80070bc400189608057009c002812700360e1c05b802b14420bc40018a16804f006c1c38005016e067c01582f113ee000c4e14023800a001c093801b0a3e259c0cf89f4800f0014008809f000d000e00190ac800f008c00280e70706147c00d802d0e4e001c1bf802b033a067c0138031013a00bc07440318036065c1c181f0805f032c0f18116804f0e0c42a40078036039c1c3851f0706001a009c34f18dd001e013819d04a231bc1a78007050e004a016c0e70036147c1c1802c8047001400880e7004601241c1851f0e52006c016c02b033e411427380e88057266414589f4804f009c1458285149d009e557828114c5008e052803307060ca4073401384fe0a245284005800a006c0c680130002042400e803100ba04fc20a80ff03ce053407840218892183405440058036039c1c38004803331c4073809f078a07cc8f7899a8027014400980190049004e00e80210892004a010c03100a2024c00e83830a3e048c246814d003e008426f81010e1e011401489af135a140c4db4021814a00c4091801d00a2046428f848d001e053400f80d7082e04fc7cf8001078a00842748627012200a416089b08043007405280310246006c0c680510126147c246814d003e035c7cf8001078a452c1c182e3200e3dc4035802102e60d3c04889b0803f048c24680a5000201047cf82ff009a13c409f80ae803b000c65a401b817e30b200bc0031915005601180710062017408c80ff0a4a04ec0008415027e01d4853814d03ce105c25d811b0cd60edc02683f501b6033c00e40138c1a019a005c00318710026091806e800f001c1ad828b03d9001e5268a47050a2922002c0050049000e03780310006082c00380910892009c0098051014a046409e8009008213940a0400980de000c005801300120292009c0e70da201bc001809108920054003800b0062006c009801700ad006e07386d100de000c0488449002a001c06280a309c2139404f81f300aa268436c89a280170004006802b0122497c10780048013001c001820b00de00c436880910892009c00a812900360312003c007000601bc00080310012497c0058051012605d45b3801f005e054c0168fa6805f00245cc401f8012018410b800280170024003800301ce023403780310006024422483250da20054105800b028a06442be81150376337c1b7400b8006002428d80e7071e01bc003800124be082c01886d1001604e405a802f0036004c04182f901e2034402c8b5d0bb1) (ReplayFast.packedGroup 4 0xc00980bf01e5007600e871d002500360068a728047003454d401f801a00b200dc153002100560068a96800b00140068a8e8017002c00a8022802f008401e80288007002400180d6802b040c004400d804200aa004c00300420024002800d003d002600480390039004e0048037003900260018008800b001400e4011807a2e62006c0030021002e0ba800a800f001c01a400b8026001e0288003804e00ec2c480251732039c7628c9501ce000c003800b001a005a003c0151859000e01d80030ee61d1409080068007000c00cc03b0b120242001c003000f001c00e8b99000a00bc0194003807e010401d812102a61d2c40b87990032006c00180650492043c0ba8031004e32cc7fd85031fcd00fe01f801c8083179c00e8007006d00fe0038038807b00ec2c48024807732c4010c01d000a0082008c01100dd0086010806e803f007c0374015802a01ba006c00d00dd003e01f800e80730534037400380060382000c001067100de822806e806b00fc08c4033818601ba018c003034900be225806e805b000c53f402b80020f12013c00118fd008e00181a0802f000400b401b80060a4200cc0030525004e01f8092800f105403740058a3e01ba000c00100dd000e037801d0036001400186070c1a039c1c380070022000403d8018800f)) (q (ReplayFast.packedGroup 1 0x6400f800d000a001c001801d061e008c00a801105c10026004800f0199000605f80210001001e0038009017e04aa008cda70021004e7e780108007) (ReplayFast.packedGroup 0 0x6400b80270002007c004800280030004009801b1ad2002a001c027002e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25074 : (runProg 6 (evenMask 217) (s25074,get4 s25074 0) p25074).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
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
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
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
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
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
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [30, 10] (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [27, 30] (by decide))
  have Z1380 := (m.upC 26 1 [27, 18] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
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
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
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
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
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
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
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
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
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
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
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
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z6673 := (m.poolC false [46, 51] [24] 0 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6675 := (m.poolC false [46, 51] [58] 0 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h46 h47 h52 h72 h77 h82 h85 h108 h111 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u13 := (R u77 Z618 77)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u57 := Z2912
  have u121 := Z2913
  have u25 := (R (R (R (R Z6673 u47 47) u52 52) u111 111) u116 116)
  have u89 := (R (R (R (R Z6674 u47 47) u52 52) u111 111) u116 116)
  have u59 := (R (R (R (R Z6675 u47 47) u52 52) u111 111) u116 116)
  have u123 := (R (R (R (R Z6676 u47 47) u52 52) u111 111) u116 116)
  have u18 := (R (R (R (R (R Z7557 u47 47) u52 52) u82 82) u111 111) u116 116)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u77 (R u65 Z238 65) 77) 101)
  have u17 := (R u21 (R u18 (R u1 Z836 1) 18) 21)
  have good : Claims4 f s25074 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3749,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1039 u82 82) u116 116),(R (R Z4898 u8 8) u72 72),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨Z1818,(R (R Z7268 u52 52) u116 116),Z1818,Z1818⟩,Z2887⟩,⟨⟨Z247,Z4068,Z247,Z247⟩,⟨Z1206,Z5460,Z1206,Z1206⟩,⟨Z2051,(R (R Z7760 u47 47) u111 111),Z2051,Z2051⟩,(R u121 Z3142 121)⟩,⟨⟨(R u91 Z558 91),Z4524,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u91 Z1430 91),Z6723,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u46 Z2335 46),Z3294⟩,⟨⟨(R u77 Z753 77),(R (R Z4762 u8 8) u72 72),(R u77 Z753 77),(R u77 Z753 77)⟩,⟨(R u91 Z1598 91),(R (R Z6988 u52 52) u116 116),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u101 Z2734 101),Z3495⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3825,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u18 Z1106 18),Z5039,(R u18 Z1106 18),(R u18 Z1106 18)⟩,⟨(R u108 Z1862 108),(R (R Z7448 u47 47) u111 111),(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R (R u57 (R Z2929 u25 25) 57) u59 59)⟩,⟨⟨(R (R Z347 u69 69) u72 72),Z4188,(R (R Z347 u69 69) u72 72),(R (R Z347 u69 69) u72 72)⟩,⟨Z1238,Z5505,Z1238,Z1238⟩,⟨Z2117,(R (R Z7793 u52 52) u116 116),Z2117,Z2117⟩,Z3188⟩,⟨⟨Z603,Z4596,Z603,Z603⟩,⟨Z1515,Z6819,Z1515,Z1515⟩,(R u108 Z2479 108),Z3312⟩,⟨⟨(R Z798 u8 8),(R (R Z4797 u8 8) u72 72),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1636,(R (R Z7031 u52 52) u116 116),Z1636,Z1636⟩,Z2784,Z3568⟩⟩,⟨⟨⟨(R Z87 u82 82),Z3864,(R Z87 u82 82),(R Z87 u82 82)⟩,⟨(R (R Z1144 u82 82) u85 85),Z5172,(R (R Z1144 u82 82) u85 85),(R (R Z1144 u82 82) u85 85)⟩,⟨(R u101 Z1899 101),(R (R Z7647 u47 47) u111 111),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z480,Z4324,Z480,Z480⟩,⟨(R (R Z1357 u82 82) u89 89),Z5658,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R u108 Z2250 108),Z3239⟩,⟨⟨(R u77 (R Z665 u69 69) 77),Z4676,(R u77 (R Z665 u69 69) 77),(R u77 (R Z665 u69 69) 77)⟩,⟨Z1539,(R (R Z6875 u47 47) u111 111),Z1539,Z1539⟩,(R u18 Z2559 18),Z3359⟩,⟨⟨(R u65 Z872 65),(R (R Z4827 u8 8) u72 72),(R u65 Z872 65),(R u65 Z872 65)⟩,⟨Z1656,(R (R Z7133 u52 52) u116 116),Z1656,Z1656⟩,Z2811,Z3616⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z3996 u8 8) u72 72),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1173,Z5388,Z1173,Z1173⟩,⟨(R u101 Z1985 101),(R (R Z7684 u52 52) u116 116),(R u101 Z1985 101),(R u101 Z1985 101)⟩,(R (R Z3074 u52 52) u59 59)⟩,⟨⟨Z507,Z4424,Z507,Z507⟩,⟨(R u27 Z1398 27),Z5796,(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R u108 Z2266 108),Z3272⟩,⟨⟨(R u77 Z699 77),(R (R Z4738 u8 8) u72 72),(R u77 Z699 77),(R u77 Z699 77)⟩,⟨(R u27 Z1559 27),Z6934,(R u27 Z1559 27),(R u27 Z1559 27)⟩,Z2636,Z3415⟩,⟨⟨(R u91 Z971 91),(R (R Z4866 u8 8) u72 72),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1737 u38 38),(R (R Z7169 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2856,Z3689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3786,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u21 (R (R Z1067 u5 5) u17 17) 21),(R (R Z4902 u8 8) u72 72),(R u21 (R (R Z1067 u5 5) u17 17) 21),(R u21 (R (R Z1067 u5 5) u17 17) 21)⟩,⟨Z1831,(R (R Z7286 u47 47) u111 111),Z1831,Z1831⟩,Z2894⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z4088,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1216,Z5468,Z1216,Z1216⟩,⟨(R Z2060 u72 72),(R (R Z7764 u52 52) u116 116),(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u121 Z3150 121)⟩,⟨⟨Z582,Z4548,Z582,Z582⟩,⟨(R u77 Z1476 77),Z6738,(R u77 Z1476 77),(R u77 Z1476 77)⟩,(R u46 Z2348 46),Z3298⟩,⟨⟨(R u77 Z764 77),(R (R Z4767 u8 8) u72 72),(R u77 Z764 77),(R u77 Z764 77)⟩,⟨Z1621,Z6998,Z1621,Z1621⟩,Z2753,Z3517⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3835,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1110,Z5077,Z1110,Z1110⟩,⟨(R u37 Z1880 37),(R (R Z7463 u47 47) u111 111),(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 Z2939 121)⟩,⟨⟨(R Z352 u69 69),Z4232,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨Z1249,Z5510,Z1249,Z1249⟩,⟨(R u108 Z2145 108),(R (R Z7810 u47 47) u111 111),(R u108 Z2145 108),(R u108 Z2145 108)⟩,Z3199⟩,⟨⟨Z608,Z4616,Z608,Z608⟩,⟨Z1520,(R (R Z6835 u52 52) u116 116),Z1520,Z1520⟩,(R u57 Z2490 57),Z3316⟩,⟨⟨Z806,(R (R Z4802 u8 8) u72 72),Z806,Z806⟩,⟨Z1643,Z7038,Z1643,Z1643⟩,Z2792,Z3575⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3875,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1148,Z5316,Z1148,Z1148⟩,⟨(R u101 Z1934 101),Z7652,(R u101 Z1934 101),(R u101 Z1934 101)⟩,(R u121 Z2974 121)⟩,⟨⟨Z485,Z4344,Z485,Z485⟩,⟨(R u27 Z1371 27),Z5696,(R u27 Z1371 27),(R u27 Z1371 27)⟩,(R u108 Z2254 108),(R Z3259 u123 123)⟩,⟨⟨(R u77 (R Z670 u69 69) 77),Z4692,(R u77 (R Z670 u69 69) 77),(R u77 (R Z670 u69 69) 77)⟩,⟨Z1543,(R (R Z6879 u52 52) u116 116),Z1543,Z1543⟩,Z2584,Z3376⟩,⟨⟨(R u18 Z898 18),(R (R Z4837 u8 8) u72 72),(R u18 Z898 18),(R u18 Z898 18)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z7142,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2827,Z3633⟩⟩,⟨⟨⟨(R Z163 u8 8),(R (R Z4012 u8 8) u72 72),(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1183,Z5427,Z1183,Z1183⟩,⟨(R u101 Z1997 101),Z7696,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z511,Z4444,Z511,Z511⟩,⟨(R u27 Z1402 27),Z5848,(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u108 Z2270 108),Z3276⟩,⟨⟨(R u77 Z705 77),(R (R Z4748 u8 8) u72 72),(R u77 Z705 77),(R u77 Z705 77)⟩,⟨(R u27 Z1570 27),(R (R Z6941 u47 47) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R (R Z2644 u116 116) u123 123),Z3436⟩,⟨⟨Z985,(R (R Z4872 u8 8) u72 72),Z985,Z985⟩,⟨Z1762,(R (R Z7198 u52 52) u116 116),Z1762,Z1762⟩,Z2861,Z3696⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3811,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u21 Z1098 21),Z4955,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R u108 Z1846 108),Z7290,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2901⟩,⟨⟨(R (R Z297 u69 69) u72 72),Z4112,(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨(R Z1225 u8 8),Z5492,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨Z2064,(R (R Z7772 u52 52) u116 116),Z2064,Z2064⟩,(R u46 Z3168 46)⟩,⟨⟨(R Z590 u44 44),Z4564,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1501,Z6752,Z1501,Z1501⟩,(R u46 (R Z2354 u38 38) 46),Z3302⟩,⟨⟨Z781,(R (R Z4784 u8 8) u72 72),Z781,Z781⟩,⟨Z1627,Z7006,Z1627,Z1627⟩,Z2768,Z3525⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3841,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u18 Z1114 18),Z5086,(R u18 Z1114 18),(R u18 Z1114 18)⟩,⟨(R u101 Z1889 101),(R (R Z7481 u47 47) u111 111),(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2946⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z4276,(R u77 (R u65 Z437 65) 77),(R u77 (R u65 Z437 65) 77)⟩,⟨(R Z1253 u72 72),Z5587,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R Z2168 u110 110),(R (R (R (R Z7843 u47 47) u52 52) u111 111) u116 116),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R Z3207 u110 110)⟩,⟨⟨Z612,Z4636,Z612,Z612⟩,⟨Z1528,(R (R Z6844 u52 52) u116 116),Z1528,Z1528⟩,(R u121 Z2525 121),Z3326⟩,⟨⟨Z819,(R (R Z4807 u8 8) u72 72),Z819,Z819⟩,⟨Z1648,(R (R Z7077 u47 47) u111 111),Z1648,Z1648⟩,Z2800,Z3591⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3883,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1154,Z5336,Z1154,Z1154⟩,⟨(R u101 Z1941 101),(R (R Z7662 u47 47) u111 111),(R u101 Z1941 101),(R u101 Z1941 101)⟩,(R u121 Z2978 121)⟩,⟨⟨Z496,Z4360,Z496,Z496⟩,⟨(R u91 Z1380 91),Z5741,(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u108 Z2258 108),Z3264⟩,⟨⟨(R u46 Z684 46),Z4716,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1547,Z6902,Z1547,Z1547⟩,(R (R Z2591 u82 82) u116 116),Z3384⟩,⟨⟨(R u18 (R Z908 u17 17) 18),(R (R Z4852 u8 8) u72 72),(R u18 (R Z908 u17 17) 18),(R u18 (R Z908 u17 17) 18)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7149,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2839,Z3641⟩⟩,⟨⟨⟨Z183,(R (R Z4028 u8 8) u72 72),Z183,Z183⟩,⟨(R Z1195 u85 85),Z5436,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨Z2028,(R (R Z7727 u52 52) u116 116),Z2028,Z2028⟩,(R u57 Z3106 57)⟩,⟨⟨(R u27 Z531 27),Z4464,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1422 91),Z5860,(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u108 Z2275 108),Z3280⟩,⟨⟨Z714,(R (R Z4753 u8 8) u72 72),Z714,Z714⟩,⟨(R u91 Z1584 91),Z6971,(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u37 Z2703 37),Z3465⟩,⟨⟨(R u18 Z1000 18),(R (R Z4883 u8 8) u72 72),(R u18 Z1000 18),(R u18 Z1000 18)⟩,⟨Z1787,Z7236,Z1787,Z1787⟩,Z2868,Z3721⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3817,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u21 (R u18 Z1102 18) 21),Z5000,(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,⟨(R u108 Z1853 108),Z7431,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R Z2910 u116 116)⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z4136,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1231,Z5497,Z1231,Z1231⟩,⟨(R u121 Z2093 121),(R (R Z7789 u47 47) u111 111),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u46 Z3175 46)⟩,⟨⟨Z596,Z4580,Z596,Z596⟩,⟨Z1507,(R (R Z6760 u52 52) u116 116),Z1507,Z1507⟩,(R u46 Z2450 46),Z3306⟩,⟨⟨Z789,(R (R Z4792 u8 8) u72 72),Z789,Z789⟩,⟨Z1631,(R (R (R (R Z7027 u47 47) u52 52) u111 111) u116 116),Z1631,Z1631⟩,(R Z2777 u38 38),Z3550⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3860,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1137,Z5123,Z1137,Z1137⟩,⟨(R u101 Z1894 101),(R (R Z7485 u52 52) u116 116),(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z471,Z4300,Z471,Z471⟩,⟨Z1345,Z5597,Z1345,Z1345⟩,⟨(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R Z7847 u47 47) u111 111),(R (R (R Z2195 u44 44) u47 47) u59 59),(R (R (R Z2195 u44 44) u47 47) u59 59)⟩,Z3211⟩,⟨⟨(R u77 Z651 77),Z4660,(R u77 Z651 77),(R u77 Z651 77)⟩,⟨Z1534,(R (R Z6858 u47 47) u111 111),Z1534,Z1534⟩,Z2547,Z3351⟩,⟨⟨Z826,(R (R Z4812 u8 8) u72 72),Z826,Z826⟩,⟨Z1652,(R (R Z7114 u52 52) u116 116),Z1652,Z1652⟩,Z2804,Z3604⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z3980 u8 8) u72 72),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u21 Z1162 21),Z5366,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u37 Z1962 37),(R (R Z7679 u47 47) u111 111),(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z501,Z4396,Z501,Z501⟩,⟨(R u91 Z1390 91),Z5749,(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u108 Z2262 108),Z3268⟩,⟨⟨(R u46 Z689 46),Z4732,(R u46 Z689 46),(R u46 Z689 46)⟩,⟨Z1551,Z6909,Z1551,Z1551⟩,Z2606,Z3390⟩,⟨⟨(R u27 Z954 27),(R (R Z4858 u8 8) u72 72),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1726,(R (R Z7165 u47 47) u111 111),Z1726,Z1726⟩,Z2852,Z3656⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z4044 u8 8) u72 72),(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R Z1200 u85 85),Z5452,(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7737 u52 52) u116 116),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u91 Z550 91),Z4500,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1426 91),Z5871,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 (R u77 Z2320 77) 101),Z3284⟩,⟨⟨Z732,(R (R Z4757 u8 8) u72 72),Z732,Z732⟩,⟨(R u91 Z1591 91),(R (R Z6978 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u37 (R u21 Z2719 21) 37),Z3475⟩,⟨⟨Z1021,(R (R Z4887 u8 8) u72 72),Z1021,Z1021⟩,⟨Z1813,(R (R Z7260 u47 47) u111 111),Z1813,Z1813⟩,Z2875,Z3743⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3756,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R Z1041 u82 82) u116 116),(R (R Z4899 u8 8) u72 72),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨Z1819,(R (R (R (R Z7283 u47 47) u52 52) u111 111) u116 116),Z1819,Z1819⟩,Z2888⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z4072,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨Z1208,Z5461,Z1208,Z1208⟩,⟨Z2054,(R (R Z7761 u47 47) u111 111),Z2054,Z2054⟩,(R u121 Z3143 121)⟩,⟨⟨Z565,Z4528,Z565,Z565⟩,⟨Z1446,(R (R Z6726 u47 47) u111 111),Z1446,Z1446⟩,(R u46 Z2341 46),Z3295⟩,⟨⟨Z755,(R (R Z4764 u8 8) u72 72),Z755,Z755⟩,⟨Z1606,Z6989,Z1606,Z1606⟩,(R u101 Z2738 101),Z3496⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3828,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u18 Z1107 18),Z5073,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R Z1867 u116 116),(R (R Z7449 u52 52) u116 116),(R Z1867 u116 116),(R Z1867 u116 116)⟩,(R u121 Z2931 121)⟩,⟨⟨(R (R Z348 u69 69) u72 72),Z4196,(R (R Z348 u69 69) u72 72),(R (R Z348 u69 69) u72 72)⟩,⟨Z1240,Z5506,Z1240,Z1240⟩,⟨(R u46 Z2122 46),Z7795,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3193⟩,⟨⟨(R u108 Z604 108),Z4600,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨Z1516,(R (R Z6824 u47 47) u111 111),Z1516,Z1516⟩,(R u108 Z2480 108),Z3313⟩,⟨⟨(R Z799 u8 8),(R (R Z4798 u8 8) u72 72),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1640,(R (R Z7032 u52 52) u116 116),Z1640,Z1640⟩,Z2786,Z3570⟩⟩,⟨⟨⟨Z88,Z3866,Z88,Z88⟩,⟨(R Z1145 u85 85),Z5179,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨(R u101 Z1901 101),(R (R Z7648 u52 52) u116 116),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z481,Z4332,Z481,Z481⟩,⟨(R (R Z1358 u82 82) u89 89),Z5662,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R u108 Z2251 108),Z3241⟩,⟨⟨(R u77 (R Z666 u69 69) 77),Z4680,(R u77 (R Z666 u69 69) 77),(R u77 (R Z666 u69 69) 77)⟩,⟨Z1540,(R (R Z6876 u47 47) u111 111),Z1540,Z1540⟩,(R u18 Z2560 18),Z3372⟩,⟨⟨(R (R (R Z878 u82 82) u85 85) u89 89),(R (R Z4831 u8 8) u72 72),(R (R (R Z878 u82 82) u85 85) u89 89),(R (R (R Z878 u82 82) u85 85) u89 89)⟩,⟨Z1657,Z7134,Z1657,Z1657⟩,Z2813,Z3619⟩⟩,⟨⟨⟨Z141,(R (R Z4000 u8 8) u72 72),Z141,Z141⟩,⟨Z1180,Z5399,Z1180,Z1180⟩,⟨(R u101 Z1987 101),Z7688,(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R (R (R Z3076 u44 44) u52 52) u59 59)⟩,⟨⟨Z508,Z4428,Z508,Z508⟩,⟨(R u27 Z1399 27),Z5803,(R u27 Z1399 27),(R u27 Z1399 27)⟩,(R u108 Z2267 108),Z3273⟩,⟨⟨(R u77 Z700 77),(R (R Z4740 u8 8) u72 72),(R u77 Z700 77),(R u77 Z700 77)⟩,⟨(R u27 Z1560 27),Z6935,(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2639,Z3417⟩,⟨⟨(R u91 Z973 91),(R (R Z4867 u8 8) u72 72),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1759,Z7191,Z1759,Z1759⟩,Z2857,Z3690⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3787,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1095,(R (R Z4903 u8 8) u72 72),Z1095,Z1095⟩,⟨(R (R Z1839 u44 44) u52 52),(R (R Z7287 u52 52) u116 116),(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,Z2895⟩,⟨⟨(R (R Z294 u69 69) u72 72),Z4096,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨Z1219,Z5469,Z1219,Z1219⟩,⟨(R Z2061 u72 72),(R (R Z7765 u52 52) u116 116),(R Z2061 u72 72),(R Z2061 u72 72)⟩,Z3155⟩,⟨⟨(R Z587 u44 44),Z4552,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u77 Z1483 77),(R (R Z6743 u47 47) u111 111),(R u77 Z1483 77),(R u77 Z1483 77)⟩,(R u46 (R Z2350 u38 38) 46),Z3299⟩,⟨⟨(R Z775 u111 111),(R (R Z4768 u8 8) u72 72),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1622,Z6999,Z1622,Z1622⟩,Z2754,Z3519⟩⟩,⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3837,(R u18 (R u1 Z41 1) 18),(R u18 (R u1 Z41 1) 18)⟩,⟨Z1111,Z5079,Z1111,Z1111⟩,⟨(R u37 Z1882 37),(R (R Z7464 u52 52) u116 116),(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2940 121)⟩,⟨⟨Z406,Z4240,Z406,Z406⟩,⟨(R Z1250 u72 72),Z5521,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u108 Z2147 108),(R (R Z7812 u52 52) u116 116),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z3202⟩,⟨⟨(R u108 Z609 108),Z4620,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1521,Z6837,Z1521,Z1521⟩,(R u121 Z2516 121),Z3317⟩,⟨⟨Z809,(R (R Z4803 u8 8) u72 72),Z809,Z809⟩,⟨Z1644,(R (R Z7048 u47 47) u111 111),Z1644,Z1644⟩,Z2794,Z3578⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3880,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 Z1150 21),Z5320,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u101 Z1935 101),(R (R Z7655 u47 47) u111 111),(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u121 Z2975 121)⟩,⟨⟨Z486,Z4348,Z486,Z486⟩,⟨(R u27 Z1372 27),Z5700,(R u27 Z1372 27),(R u27 Z1372 27)⟩,(R u108 Z2255 108),(R (R Z3260 u111 111) u123 123)⟩,⟨⟨Z671,Z4696,Z671,Z671⟩,⟨Z1544,(R (R Z6880 u52 52) u116 116),Z1544,Z1544⟩,(R Z2588 u116 116),Z3378⟩,⟨⟨(R u18 Z901 18),(R (R Z4838 u8 8) u72 72),(R u18 Z901 18),(R u18 Z901 18)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z7143,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,Z2829,Z3635⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R Z4016 u8 8) u72 72),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,Z5431,Z1184,Z1184⟩,⟨(R u101 Z2000 101),(R (R Z7701 u52 52) u116 116),(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u108 Z3097 108)⟩,⟨⟨(R u27 Z518 27),Z4448,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u27 Z1403 27),Z5851,(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R u108 Z2271 108),Z3277⟩,⟨⟨Z708,(R (R Z4749 u8 8) u72 72),Z708,Z708⟩,⟨(R u27 Z1571 27),(R (R Z6942 u52 52) u116 116),(R u27 Z1571 27),(R u27 Z1571 27)⟩,(R (R Z2645 u116 116) u123 123),Z3437⟩,⟨⟨Z989,(R (R Z4874 u8 8) u72 72),Z989,Z989⟩,⟨Z1763,Z7200,Z1763,Z1763⟩,Z2862,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3813,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u21 Z1099 21),Z4962,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1848,Z7424,Z1848,Z1848⟩,Z2905⟩,⟨⟨(R Z298 u69 69),Z4116,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R Z1227 u8 8),Z5493,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u57 Z2067 57),Z7773,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u46 Z3172 46)⟩,⟨⟨(R Z591 u44 44),Z4568,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1502,Z6755,Z1502,Z1502⟩,(R u46 (R Z2355 u38 38) 46),Z3303⟩,⟨⟨Z783,(R (R Z4785 u8 8) u72 72),Z783,Z783⟩,⟨Z1628,(R (R Z7011 u47 47) u111 111),Z1628,Z1628⟩,Z2771,Z3539⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3854,(R u18 (R u1 Z45 1) 18),(R u18 (R u1 Z45 1) 18)⟩,⟨Z1115,Z5104,Z1115,Z1115⟩,⟨(R u101 Z1890 101),(R (R Z7482 u47 47) u111 111),(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u57 Z2947 57)⟩,⟨⟨(R u77 (R u65 Z443 65) 77),Z4280,(R u77 (R u65 Z443 65) 77),(R u77 (R u65 Z443 65) 77)⟩,⟨Z1307,Z5588,Z1307,Z1307⟩,⟨Z2170,(R (R (R (R Z7844 u47 47) u52 52) u111 111) u116 116),Z2170,Z2170⟩,(R Z3208 u110 110)⟩,⟨⟨(R u77 Z645 77),Z4644,(R u77 Z645 77),(R u77 Z645 77)⟩,⟨Z1529,Z6845,Z1529,Z1529⟩,(R u121 Z2529 121),Z3337⟩,⟨⟨Z822,(R (R Z4809 u8 8) u72 72),Z822,Z822⟩,⟨Z1649,(R (R Z7078 u52 52) u116 116),Z1649,Z1649⟩,Z2801,Z3596⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3884,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1158,Z5341,Z1158,Z1158⟩,⟨Z1958,(R (R Z7663 u52 52) u116 116),Z1958,Z1958⟩,(R u121 Z2979 121)⟩,⟨⟨Z497,Z4368,Z497,Z497⟩,⟨(R u91 Z1381 91),Z5745,(R u91 Z1381 91),(R u91 Z1381 91)⟩,(R u108 Z2259 108),Z3265⟩,⟨⟨(R u46 Z686 46),Z4720,(R u46 Z686 46),(R u46 Z686 46)⟩,⟨Z1548,Z6905,Z1548,Z1548⟩,(R Z2592 u82 82),Z3385⟩,⟨⟨(R u18 Z909 18),(R (R Z4855 u8 8) u72 72),(R u18 Z909 18),(R u18 Z909 18)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7150,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2841,Z3642⟩⟩,⟨⟨⟨Z187,(R (R Z4032 u8 8) u72 72),Z187,Z187⟩,⟨(R Z1196 u85 85),Z5437,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R Z2032 u38 38),(R (R Z7728 u52 52) u116 116),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u91 Z544 91),Z4468,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1423 91),Z5862,(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2276,Z3281⟩,⟨⟨(R Z723 u110 110),(R (R Z4754 u8 8) u72 72),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u91 Z1585 91),Z6972,(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u37 (R u21 Z2710 21) 37),Z3470⟩,⟨⟨(R u18 Z1001 18),(R (R Z4884 u8 8) u72 72),(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1788,(R (R Z7244 u52 52) u116 116),Z1788,Z1788⟩,Z2869,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3820,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u21 Z1103 21),Z5024,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨(R u108 Z1855 108),Z7434,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R Z2911 u116 116)⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z4160,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨Z1232,Z5498,Z1232,Z1232⟩,⟨(R u121 Z2102 121),(R (R Z7790 u47 47) u111 111),(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u108 Z598 108),Z4584,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1511,Z6762,Z1511,Z1511⟩,(R u46 Z2451 46),Z3307⟩,⟨⟨Z790,(R (R Z4793 u8 8) u72 72),Z790,Z790⟩,⟨Z1632,(R (R Z7028 u47 47) u111 111),Z1632,Z1632⟩,(R Z2778 u38 38),Z3551⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3861,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1141,Z5144,Z1141,Z1141⟩,⟨(R u101 Z1895 101),Z7633,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z472,Z4308,Z472,Z472⟩,⟨(R (R Z1354 u82 82) u89 89),Z5601,(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨(R u108 Z2198 108),(R (R Z7849 u52 52) u116 116),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R Z3233 u59 59)⟩,⟨⟨(R u77 Z654 77),Z4664,(R u77 Z654 77),(R u77 Z654 77)⟩,⟨Z1535,(R (R Z6859 u52 52) u116 116),Z1535,Z1535⟩,(R u18 Z2548 18),Z3352⟩,⟨⟨(R Z827 u72 72),(R (R Z4815 u8 8) u72 72),(R Z827 u72 72),(R Z827 u72 72)⟩,⟨Z1653,Z7118,Z1653,Z1653⟩,Z2805,Z3613⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z3984 u8 8) u72 72),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u21 Z1163 21),Z5371,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u37 Z1970 37),(R (R Z7680 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,Z2998⟩,⟨⟨Z503,Z4400,Z503,Z503⟩,⟨(R (R u91 (R Z1393 u89 89) 91) u123 123),Z5750,(R (R u91 (R Z1393 u89 89) 91) u123 123),(R (R u91 (R Z1393 u89 89) 91) u123 123)⟩,(R u108 Z2263 108),Z3269⟩,⟨⟨(R u46 Z690 46),(R (R Z4733 u8 8) u72 72),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1552,(R (R Z6912 u47 47) u111 111),Z1552,Z1552⟩,(R (R Z2616 u52 52) u59 59),Z3403⟩,⟨⟨(R u91 Z964 91),(R (R Z4861 u8 8) u72 72),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R Z1733 u38 38),(R (R Z7166 u47 47) u111 111),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2853,Z3661⟩⟩,⟨⟨⟨Z191,(R (R Z4048 u8 8) u72 72),Z191,Z191⟩,⟨Z1201,Z5454,Z1201,Z1201⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7743 u47 47) u111 111),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u91 Z554 91),Z4512,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1427 91),Z5872,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 (R u77 Z2322 77) 101),Z3291⟩,⟨⟨(R (R Z747 u13 13) u47 47),(R (R Z4758 u8 8) u72 72),(R (R Z747 u13 13) u47 47),(R (R Z747 u13 13) u47 47)⟩,⟨(R u91 Z1592 91),Z6979,(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u37 (R u21 Z2720 21) 37),Z3489⟩,⟨⟨Z1032,(R (R Z4888 u8 8) u72 72),Z1032,Z1032⟩,⟨Z1814,(R (R Z7261 u52 52) u116 116),Z1814,Z1814⟩,Z2879,Z3745⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3763,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),(R (R Z4900 u8 8) u72 72),(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1822,(R (R Z7284 u47 47) u111 111),Z1822,Z1822⟩,Z2889⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z4080,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨Z1210,Z5462,Z1210,Z1210⟩,⟨Z2058,(R (R Z7762 u47 47) u111 111),Z2058,Z2058⟩,(R u121 Z3144 121)⟩,⟨⟨Z570,Z4532,Z570,Z570⟩,⟨Z1447,(R (R Z6727 u52 52) u116 116),Z1447,Z1447⟩,(R u46 Z2342 46),Z3296⟩,⟨⟨Z758,(R (R Z4765 u8 8) u72 72),Z758,Z758⟩,⟨Z1609,(R (R Z6996 u47 47) u111 111),Z1609,Z1609⟩,(R u101 Z2740 101),Z3508⟩⟩,⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3829,(R u18 (R u1 Z38 1) 18),(R u18 (R u1 Z38 1) 18)⟩,⟨(R u18 Z1108 18),Z5074,(R u18 Z1108 18),(R u18 Z1108 18)⟩,⟨(R u37 Z1878 37),Z7452,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R (R Z349 u69 69) u72 72),Z4220,(R (R Z349 u69 69) u72 72),(R (R Z349 u69 69) u72 72)⟩,⟨Z1242,Z5507,Z1242,Z1242⟩,⟨(R u46 Z2134 46),(R (R (R (R Z7808 u47 47) u52 52) u111 111) u116 116),(R u46 Z2134 46),(R u46 Z2134 46)⟩,Z3195⟩,⟨⟨(R u108 Z606 108),Z4604,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1518,(R (R Z6825 u52 52) u116 116),Z1518,Z1518⟩,Z2481,Z3314⟩,⟨⟨(R Z801 u8 8),(R (R Z4800 u8 8) u72 72),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1641,(R (R Z7033 u52 52) u116 116),Z1641,Z1641⟩,Z2788,Z3572⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3868,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1146 u82 82) u85 85),Z5181,(R (R Z1146 u82 82) u85 85),(R (R Z1146 u82 82) u85 85)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z7649,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,(R u57 Z2956 57)⟩,⟨⟨Z482,Z4336,Z482,Z482⟩,⟨(R u27 Z1363 27),Z5670,(R u27 Z1363 27),(R u27 Z1363 27)⟩,(R u108 Z2252 108),Z3246⟩,⟨⟨(R u77 (R Z668 u69 69) 77),Z4684,(R u77 (R Z668 u69 69) 77),(R u77 (R Z668 u69 69) 77)⟩,⟨Z1541,(R (R Z6877 u47 47) u111 111),Z1541,Z1541⟩,(R u18 Z2561 18),Z3373⟩,⟨⟨(R u18 Z894 18),(R (R Z4834 u8 8) u72 72),(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1658,Z7135,Z1658,Z1658⟩,Z2815,Z3620⟩⟩,⟨⟨⟨Z161,(R (R Z4004 u8 8) u72 72),Z161,Z161⟩,⟨Z1181,Z5401,Z1181,Z1181⟩,⟨(R u101 Z1988 101),(R (R Z7693 u52 52) u116 116),(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R (R (R Z3077 u44 44) u52 52) u59 59)⟩,⟨⟨Z509,Z4432,Z509,Z509⟩,⟨(R u27 Z1400 27),Z5805,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u108 Z2268 108),Z3274⟩,⟨⟨(R u77 Z702 77),(R (R Z4745 u8 8) u72 72),(R u77 Z702 77),(R u77 Z702 77)⟩,⟨(R u27 Z1564 27),Z6936,(R u27 Z1564 27),(R u27 Z1564 27)⟩,(R (R Z2641 u116 116) u123 123),Z3420⟩,⟨⟨(R u91 Z977 91),(R (R Z4869 u8 8) u72 72),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1760,Z7194,Z1760,Z1760⟩,Z2858,Z3691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3789,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u21 (R u18 Z1096 18) 21),Z4905,(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R Z1840 u44 44),(R (R Z7288 u52 52) u116 116),(R Z1840 u44 44),(R Z1840 u44 44)⟩,Z2899⟩,⟨⟨(R (R Z295 u69 69) u72 72),Z4100,(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R Z1222 u8 8),Z5472,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R Z2062 u72 72),Z7766,(R Z2062 u72 72),(R Z2062 u72 72)⟩,Z3158⟩,⟨⟨(R Z588 u44 44),Z4556,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R (R Z1495 u85 85) u89 89),(R (R Z6744 u52 52) u116 116),(R (R Z1495 u85 85) u89 89),(R (R Z1495 u85 85) u89 89)⟩,(R u46 (R Z2351 u38 38) 46),Z3300⟩,⟨⟨Z777,(R (R Z4773 u8 8) u72 72),Z777,Z777⟩,⟨Z1625,(R (R Z7004 u47 47) u111 111),Z1625,Z1625⟩,Z2764,Z3521⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3839,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u18 Z1112 18),Z5081,(R u18 Z1112 18),(R u18 Z1112 18)⟩,⟨(R u37 Z1885 37),(R (R (R (R Z7479 u47 47) u52 52) u111 111) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R u121 Z2942 121)⟩,⟨⟨(R (R Z429 u13 13) u25 25),Z4256,(R (R Z429 u13 13) u25 25),(R (R Z429 u13 13) u25 25)⟩,⟨(R Z1251 u72 72),Z5540,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u108 Z2157 108),(R (R Z7813 u52 52) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3205 u110 110)⟩,⟨⟨(R u108 Z610 108),Z4624,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1526,Z6840,Z1526,Z1526⟩,(R u121 Z2519 121),Z3319⟩,⟨⟨Z813,(R (R Z4804 u8 8) u72 72),Z813,Z813⟩,⟨Z1646,(R (R Z7049 u52 52) u116 116),Z1646,Z1646⟩,Z2796,Z3579⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3881,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1151 21),Z5323,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u101 Z1937 101),(R (R Z7656 u52 52) u116 116),(R u101 Z1937 101),(R u101 Z1937 101)⟩,(R u121 Z2976 121)⟩,⟨⟨Z488,Z4352,Z488,Z488⟩,⟨(R (R u27 (R Z1377 u25 25) 27) u59 59),Z5735,(R (R u27 (R Z1377 u25 25) 27) u59 59),(R (R u27 (R Z1377 u25 25) 27) u59 59)⟩,(R u108 Z2256 108),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z682,Z4704,Z682,Z682⟩,⟨Z1545,(R (R Z6896 u47 47) u111 111),Z1545,Z1545⟩,(R (R Z2589 u82 82) u116 116),Z3380⟩,⟨⟨(R u18 (R Z904 u17 17) 18),(R (R Z4847 u8 8) u72 72),(R u18 (R Z904 u17 17) 18),(R u18 (R Z904 u17 17) 18)⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z7147 u47 47) u111 111),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2830,Z3637⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z4020 u8 8) u72 72),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨Z1193,Z5432,Z1193,Z1193⟩,⟨(R Z2009 u111 111),(R (R Z7708 u52 52) u116 116),(R Z2009 u111 111),(R Z2009 u111 111)⟩,(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R u27 Z522 27),Z4456,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u27 Z1404 27),Z5855,(R u27 Z1404 27),(R u27 Z1404 27)⟩,(R u108 Z2273 108),Z3278⟩,⟨⟨Z709,(R (R Z4750 u8 8) u72 72),Z709,Z709⟩,⟨(R u27 Z1572 27),Z6943,(R u27 Z1572 27),(R u27 Z1572 27)⟩,(R Z2646 u123 123),Z3439⟩,⟨⟨(R u18 Z990 18),(R (R Z4875 u8 8) u72 72),(R u18 Z990 18),(R u18 Z990 18)⟩,⟨Z1765,(R (R Z7233 u47 47) u111 111),Z1765,Z1765⟩,Z2863,Z3718⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3814,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4979,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u108 Z1849 108),(R (R Z7429 u47 47) u111 111),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R Z2907 u116 116)⟩,⟨⟨Z300,Z4120,Z300,Z300⟩,⟨Z1228,Z5495,Z1228,Z1228⟩,⟨(R u57 Z2076 57),(R (R (R (R Z7787 u47 47) u52 52) u111 111) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,Z3173⟩,⟨⟨Z592,Z4572,Z592,Z592⟩,⟨Z1504,Z6756,Z1504,Z1504⟩,Z2435,Z3304⟩,⟨⟨Z784,(R (R Z4788 u8 8) u72 72),Z784,Z784⟩,⟨Z1629,(R (R Z7012 u52 52) u116 116),Z1629,Z1629⟩,(R Z2774 u38 38),Z3545⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3858,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1135,Z5111,Z1135,Z1135⟩,⟨(R u101 Z1891 101),(R (R Z7483 u52 52) u116 116),(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u57 Z2948 57)⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z4288,(R u77 (R u65 Z450 65) 77),(R u77 (R u65 Z450 65) 77)⟩,⟨(R u18 Z1324 18),Z5590,(R u18 Z1324 18),(R u18 Z1324 18)⟩,⟨(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R (R Z7845 u47 47) u52 52) u111 111) u116 116),(R (R (R Z2193 u44 44) u47 47) u59 59),(R (R (R Z2193 u44 44) u47 47) u59 59)⟩,(R Z3209 u110 110)⟩,⟨⟨(R u77 Z647 77),Z4652,(R u77 Z647 77),(R u77 Z647 77)⟩,⟨Z1530,(R (R Z6851 u47 47) u111 111),Z1530,Z1530⟩,Z2537,Z3339⟩,⟨⟨(R Z824 u72 72),(R (R Z4810 u8 8) u72 72),(R Z824 u72 72),(R Z824 u72 72)⟩,⟨Z1650,Z7109,Z1650,Z1650⟩,Z2802,Z3598⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3885,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u21 Z1160 21),Z5345,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u37 Z1959 37),Z7664,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z498,Z4372,Z498,Z498⟩,⟨(R u91 Z1387 91),Z5747,(R u91 Z1387 91),(R u91 Z1387 91)⟩,(R u108 Z2260 108),Z3266⟩,⟨⟨(R u46 Z687 46),Z4724,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1549,Z6906,Z1549,Z1549⟩,(R (R Z2593 u82 82) u116 116),Z3386⟩,⟨⟨(R u27 Z941 27),(R (R Z4856 u8 8) u72 72),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R (R (R Z7163 u47 47) u52 52) u111 111) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2847,Z3645⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z4036 u8 8) u72 72),(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R Z1197 u85 85),Z5441,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R (R Z2033 u8 8) u38 38),(R (R Z7729 u52 52) u116 116),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u91 Z546 91),Z4472,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u91 Z1424 91),Z5869,(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u46 (R u37 Z2281 37) 46),Z3282⟩,⟨⟨Z724,(R (R Z4755 u8 8) u72 72),Z724,Z724⟩,⟨(R u91 Z1586 91),Z6973,(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u37 Z2714 37),Z3471⟩,⟨⟨(R u18 Z1003 18),(R (R Z4885 u8 8) u72 72),(R u18 Z1003 18),(R u18 Z1003 18)⟩,⟨Z1799,(R (R Z7252 u47 47) u111 111),Z1799,Z1799⟩,Z2873,Z3724⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3823,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u21 Z1104 21),Z5025,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1857,(R (R Z7440 u52 52) u116 116),Z1857,Z1857⟩,(R u57 Z2923 57)⟩,⟨⟨Z343,Z4164,Z343,Z343⟩,⟨Z1234,Z5503,Z1234,Z1234⟩,⟨(R u121 Z2106 121),(R (R Z7791 u52 52) u116 116),(R u121 Z2106 121),(R u121 Z2106 121)⟩,Z3180⟩,⟨⟨(R u108 Z600 108),Z4588,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1512,(R (R Z6788 u47 47) u111 111),Z1512,Z1512⟩,Z2455,Z3308⟩,⟨⟨Z793,(R (R Z4795 u8 8) u72 72),Z793,Z793⟩,⟨Z1634,(R (R Z7029 u47 47) u111 111),Z1634,Z1634⟩,(R Z2779 u38 38),Z3563⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3862,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1142 u82 82) u85 85),Z5159,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨(R u101 Z1896 101),(R (R Z7639 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z475,Z4316,Z475,Z475⟩,⟨(R (R Z1355 u82 82) u89 89),Z5603,(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨(R u108 Z2205 108),(R (R Z7850 u52 52) u116 116),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R (R Z3234 u47 47) u59 59)⟩,⟨⟨(R u77 Z656 77),Z4668,(R u77 Z656 77),(R u77 Z656 77)⟩,⟨Z1537,Z6860,Z1537,Z1537⟩,(R u18 Z2551 18),Z3353⟩,⟨⟨(R Z828 u72 72),(R (R Z4822 u8 8) u72 72),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1654,(R (R Z7124 u52 52) u116 116),Z1654,Z1654⟩,Z2806,Z3614⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z3988 u8 8) u72 72),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u21 Z1164 21),Z5375,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u37 Z1971 37),(R (R Z7682 u52 52) u116 116),(R u37 Z1971 37),(R u37 Z1971 37)⟩,Z3052⟩,⟨⟨Z504,Z4404,Z504,Z504⟩,⟨(R u27 Z1395 27),Z5751,(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u108 Z2264 108),Z3270⟩,⟨⟨(R u46 Z691 46),(R (R Z4735 u8 8) u72 72),(R u46 Z691 46),(R u46 Z691 46)⟩,⟨(R u27 Z1554 27),(R (R Z6913 u52 52) u116 116),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R (R Z2618 u52 52) u59 59),Z3408⟩,⟨⟨(R u91 Z967 91),(R (R Z4862 u8 8) u72 72),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1734 u38 38),(R (R Z7167 u52 52) u116 116),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2854,Z3663⟩⟩,⟨⟨⟨(R Z192 u72 72),Z4052,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨Z1202,Z5457,Z1202,Z1202⟩,⟨Z2048,(R (R Z7744 u52 52) u116 116),Z2048,Z2048⟩,(R u121 Z3137 121)⟩,⟨⟨(R u91 Z555 91),Z4516,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1428 91),Z6719,(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u46 Z2330 46),Z3292⟩,⟨⟨(R u77 Z751 77),(R (R Z4759 u8 8) u72 72),(R u77 Z751 77),(R u77 Z751 77)⟩,⟨(R u91 Z1596 91),Z6980,(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u101 Z2729 101),Z3491⟩,⟨⟨(R (R Z1037 u82 82) u116 116),(R (R Z4890 u8 8) u72 72),(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨Z1815,Z7264,Z1815,Z1815⟩,(R Z2881 u52 52),Z3746⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3784,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,⟨(R u21 (R (R Z1065 u5 5) u17 17) 21),(R (R Z4901 u8 8) u72 72),(R u21 (R (R Z1065 u5 5) u17 17) 21),(R u21 (R (R Z1065 u5 5) u17 17) 21)⟩,⟨Z1825,(R (R Z7285 u47 47) u111 111),Z1825,Z1825⟩,Z2893⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z4084,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨Z1212,Z5463,Z1212,Z1212⟩,⟨(R Z2059 u72 72),(R (R Z7763 u52 52) u116 116),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u121 Z3149 121)⟩,⟨⟨Z576,Z4544,Z576,Z576⟩,⟨(R (R Z1470 u13 13) u25 25),Z6729,(R (R Z1470 u13 13) u25 25),(R (R Z1470 u13 13) u25 25)⟩,(R u46 Z2345 46),Z3297⟩,⟨⟨(R u77 Z761 77),(R (R Z4766 u8 8) u72 72),(R u77 Z761 77),(R u77 Z761 77)⟩,⟨Z1620,(R (R Z6997 u52 52) u116 116),Z1620,Z1620⟩,(R Z2748 u85 85),Z3512⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3830,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1109,Z5075,Z1109,Z1109⟩,⟨(R u37 Z1879 37),(R (R Z7457 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R (R Z350 u69 69) u72 72),Z4228,(R (R Z350 u69 69) u72 72),(R (R Z350 u69 69) u72 72)⟩,⟨Z1245,Z5508,Z1245,Z1245⟩,⟨(R u46 Z2135 46),(R (R Z7809 u47 47) u111 111),(R u46 Z2135 46),(R u46 Z2135 46)⟩,Z3197⟩,⟨⟨(R u108 Z607 108),Z4608,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1519,(R (R Z6834 u47 47) u111 111),Z1519,Z1519⟩,(R (R Z2485 u110 110) u111 111),Z3315⟩,⟨⟨(R Z803 u8 8),(R (R Z4801 u8 8) u72 72),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1642,Z7035,Z1642,Z1642⟩,Z2790,Z3574⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3873,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R Z1147 u82 82),Z5313,(R Z1147 u82 82),(R Z1147 u82 82)⟩,⟨(R u101 Z1932 101),Z7650,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u121 Z2973 121)⟩,⟨⟨Z484,Z4340,Z484,Z484⟩,⟨(R u27 Z1365 27),Z5685,(R u27 Z1365 27),(R u27 Z1365 27)⟩,(R u108 Z2253 108),(R (R Z3258 u111 111) u123 123)⟩,⟨⟨(R u77 (R Z669 u69 69) 77),Z4688,(R u77 (R Z669 u69 69) 77),(R u77 (R Z669 u69 69) 77)⟩,⟨Z1542,(R (R Z6878 u52 52) u116 116),Z1542,Z1542⟩,Z2573,Z3375⟩,⟨⟨(R u18 Z896 18),(R (R Z4836 u8 8) u72 72),(R u18 Z896 18),(R u18 Z896 18)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z7141 u52 52) u116 116),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2824,Z3632⟩⟩,⟨⟨⟨(R Z162 u8 8),(R (R Z4008 u8 8) u72 72),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1182,Z5420,Z1182,Z1182⟩,⟨(R u101 Z1996 101),Z7694,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u108 Z3090 108)⟩,⟨⟨Z510,Z4436,Z510,Z510⟩,⟨(R u27 Z1401 27),Z5841,(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u108 Z2269 108),Z3275⟩,⟨⟨(R u77 Z703 77),(R (R Z4747 u8 8) u72 72),(R u77 Z703 77),(R u77 Z703 77)⟩,⟨(R u27 Z1566 27),Z6938,(R u27 Z1566 27),(R u27 Z1566 27)⟩,(R (R Z2642 u116 116) u123 123),Z3432⟩,⟨⟨(R u91 Z980 91),(R (R Z4870 u8 8) u72 72),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1761,(R (R Z7197 u47 47) u111 111),Z1761,Z1761⟩,Z2859,Z3694⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3810,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u21 Z1097 21),Z4937,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1845,(R (R Z7289 u52 52) u116 116),Z1845,Z1845⟩,Z2900⟩,⟨⟨(R (R Z296 u69 69) u72 72),Z4108,(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R Z1224 u8 8),Z5488,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2063 u72 72),(R (R Z7771 u47 47) u111 111),(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u46 Z3166 46)⟩,⟨⟨(R Z589 u44 44),Z4560,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1500,Z6745,Z1500,Z1500⟩,(R u46 (R Z2353 u38 38) 46),Z3301⟩,⟨⟨Z778,(R (R Z4780 u8 8) u72 72),Z778,Z778⟩,⟨Z1626,(R (R Z7005 u52 52) u116 116),Z1626,Z1626⟩,Z2766,Z3524⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3840,(R u18 (R u1 Z43 1) 18),(R u18 (R u1 Z43 1) 18)⟩,⟨(R u18 Z1113 18),Z5084,(R u18 Z1113 18),(R u18 Z1113 18)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R Z7480 u47 47) u111 111),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,(R (R u121 (R Z2945 u89 89) 121) u123 123)⟩,⟨⟨(R u65 Z434 65),Z4264,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1252 u72 72),Z5568,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u108 Z2158 108),(R (R Z7814 u52 52) u116 116),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3206⟩,⟨⟨(R u108 Z611 108),Z4628,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1527,(R (R Z6843 u47 47) u111 111),Z1527,Z1527⟩,(R u121 Z2523 121),Z3322⟩,⟨⟨Z815,(R (R Z4806 u8 8) u72 72),Z815,Z815⟩,⟨Z1647,Z7050,Z1647,Z1647⟩,Z2797,Z3589⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3882,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1152 21),Z5333,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u101 Z1938 101),Z7657,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u121 Z2977 121)⟩,⟨⟨Z492,Z4356,Z492,Z492⟩,⟨(R u91 Z1379 91),Z5737,(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R u108 Z2257 108),(R (R Z3263 u111 111) u123 123)⟩,⟨⟨Z683,Z4712,Z683,Z683⟩,⟨Z1546,(R (R Z6897 u52 52) u116 116),Z1546,Z1546⟩,(R (R Z2590 u82 82) u116 116),Z3382⟩,⟨⟨(R u18 (R Z906 u17 17) 18),(R (R Z4849 u8 8) u72 72),(R u18 (R Z906 u17 17) 18),(R u18 (R Z906 u17 17) 18)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z7148 u52 52) u116 116),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2837,Z3639⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R Z4024 u8 8) u72 72),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1194,Z5433,Z1194,Z1194⟩,⟨Z2011,(R (R (R (R Z7723 u47 47) u52 52) u111 111) u116 116),Z2011,Z2011⟩,Z3105⟩,⟨⟨(R u27 Z528 27),Z4460,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R u91 Z1421 91),Z5858,(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u108 Z2274 108),Z3279⟩,⟨⟨Z711,(R (R Z4752 u8 8) u72 72),Z711,Z711⟩,⟨(R u91 Z1580 91),Z6945,(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2700,Z3463⟩,⟨⟨(R u18 Z992 18),(R (R Z4876 u8 8) u72 72),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1773,(R (R Z7234 u52 52) u116 116),Z1773,Z1773⟩,Z2867,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3816,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4984,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨Z1851,(R (R Z7430 u52 52) u116 116),Z1851,Z1851⟩,(R Z2908 u116 116)⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z4132,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1229,Z5496,Z1229,Z1229⟩,⟨(R u57 Z2080 57),(R (R Z7788 u47 47) u111 111),(R u57 Z2080 57),(R u57 Z2080 57)⟩,(R u46 Z3174 46)⟩,⟨⟨(R u108 Z595 108),Z4576,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1505,(R (R Z6759 u47 47) u111 111),Z1505,Z1505⟩,(R u46 Z2449 46),Z3305⟩,⟨⟨Z787,(R (R Z4789 u8 8) u72 72),Z787,Z787⟩,⟨Z1630,Z7013,Z1630,Z1630⟩,(R Z2776 u38 38),Z3546⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3859,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1136,Z5118,Z1136,Z1136⟩,⟨(R u101 Z1892 101),(R (R Z7484 u52 52) u116 116),(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z459,Z4292,Z459,Z459⟩,⟨(R Z1330 u25 25),Z5593,(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R (R Z2194 u44 44) u59 59),(R (R Z7846 u47 47) u111 111),(R (R Z2194 u44 44) u59 59),(R (R Z2194 u44 44) u59 59)⟩,(R Z3210 u110 110)⟩,⟨⟨(R u77 Z648 77),Z4656,(R u77 Z648 77),(R u77 Z648 77)⟩,⟨Z1531,(R (R Z6852 u52 52) u116 116),Z1531,Z1531⟩,Z2541,Z3341⟩,⟨⟨(R Z825 u72 72),(R (R Z4811 u8 8) u72 72),(R Z825 u72 72),(R Z825 u72 72)⟩,⟨Z1651,(R (R Z7113 u47 47) u111 111),Z1651,Z1651⟩,Z2803,Z3603⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z3976 u8 8) u72 72),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u21 Z1161 21),Z5352,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u37 Z1961 37),(R (R (R (R Z7678 u47 47) u52 52) u111 111) u116 116),(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z499,Z4388,Z499,Z499⟩,⟨(R u91 Z1388 91),Z5748,(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u108 Z2261 108),Z3267⟩,⟨⟨Z688,Z4728,Z688,Z688⟩,⟨Z1550,Z6907,Z1550,Z1550⟩,Z2594,Z3388⟩,⟨⟨(R u27 Z945 27),(R (R Z4857 u8 8) u72 72),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1712,(R (R Z7164 u47 47) u111 111),Z1712,Z1712⟩,Z2850,Z3652⟩⟩,⟨⟨⟨(R Z189 u72 72),(R (R Z4040 u8 8) u72 72),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R Z1198 u85 85),Z5443,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R (R Z2034 u8 8) u38 38),(R (R Z7736 u47 47) u111 111),(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u91 Z548 91),Z4476,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1425 91),Z5870,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u46 (R u37 Z2284 37) 46),Z3283⟩,⟨⟨Z729,(R (R Z4756 u8 8) u72 72),Z729,Z729⟩,⟨(R u91 Z1590 91),(R (R Z6977 u47 47) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u37 (R u21 Z2716 21) 37),Z3472⟩,⟨⟨(R Z1014 u52 52),(R (R Z4886 u8 8) u72 72),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1812,(R (R Z7253 u52 52) u116 116),Z1812,Z1812⟩,Z2874,Z3742⟩⟩⟩,⟨⟨⟨⟨Z35,Z3824,Z35,Z35⟩,⟨(R u21 Z1105 21),Z5028,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨(R u108 Z1859 108),Z7445,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 Z2926 57)⟩,⟨⟨Z346,Z4180,Z346,Z346⟩,⟨Z1236,Z5504,Z1236,Z1236⟩,⟨Z2112,(R (R Z7792 u52 52) u116 116),Z2112,Z2112⟩,Z3186⟩,⟨⟨Z602,Z4592,Z602,Z602⟩,⟨Z1513,(R (R Z6789 u52 52) u116 116),Z1513,Z1513⟩,(R u108 Z2478 108),Z3310⟩,⟨⟨Z796,(R (R Z4796 u8 8) u72 72),Z796,Z796⟩,⟨Z1635,(R (R Z7030 u47 47) u111 111),Z1635,Z1635⟩,Z2783,Z3564⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3863,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1143 u82 82) u85 85),Z5163,(R (R Z1143 u82 82) u85 85),(R (R Z1143 u82 82) u85 85)⟩,⟨(R u101 Z1898 101),Z7640,(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z478,Z4320,Z478,Z478⟩,⟨(R Z1356 u89 89),Z5607,(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨(R (R Z2222 u111 111) u123 123),(R (R Z7851 u52 52) u116 116),(R (R Z2222 u111 111) u123 123),(R (R Z2222 u111 111) u123 123)⟩,(R (R Z3236 u47 47) u59 59)⟩,⟨⟨(R u77 Z660 77),Z4672,(R u77 Z660 77),(R u77 Z660 77)⟩,⟨Z1538,(R (R (R (R Z6874 u47 47) u52 52) u111 111) u116 116),Z1538,Z1538⟩,Z2558,Z3357⟩,⟨⟨(R Z829 u72 72),(R (R Z4826 u8 8) u72 72),(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1655,Z7126,Z1655,Z1655⟩,Z2807,Z3615⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z3992 u8 8) u72 72),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1168,Z5383,Z1168,Z1168⟩,⟨(R u37 Z1974 37),(R (R Z7683 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R (R (R Z3073 u44 44) u52 52) u59 59)⟩,⟨⟨Z506,Z4408,Z506,Z506⟩,⟨(R u27 Z1397 27),Z5752,(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R u108 Z2265 108),Z3271⟩,⟨⟨(R u77 Z698 77),(R (R Z4736 u8 8) u72 72),(R u77 Z698 77),(R u77 Z698 77)⟩,⟨(R u27 Z1558 27),Z6916,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2632,Z3410⟩,⟨⟨(R u91 Z970 91),(R (R Z4865 u8 8) u72 72),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1735 u38 38),(R (R Z7168 u52 52) u116 116),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2855,Z3670⟩⟩,⟨⟨⟨(R Z193 u72 72),Z4064,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨Z1203,Z5458,Z1203,Z1203⟩,⟨Z2049,(R (R (R (R Z7759 u47 47) u52 52) u111 111) u116 116),Z2049,Z2049⟩,(R u121 Z3138 121)⟩,⟨⟨(R u91 Z557 91),Z4520,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1429 91),Z6722,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u46 Z2332 46),Z3293⟩,⟨⟨(R u77 Z752 77),(R (R Z4761 u8 8) u72 72),(R u77 Z752 77),(R u77 Z752 77)⟩,⟨(R u91 Z1597 91),Z6982,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R u101 Z2732 101),Z3493⟩,⟨⟨(R (R Z1038 u82 82) u116 116),(R (R Z4892 u8 8) u72 72),(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨Z1817,(R (R Z7267 u47 47) u111 111),Z1817,Z1817⟩,(R Z2884 u52 52),Z3747⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25074 ok25074)
