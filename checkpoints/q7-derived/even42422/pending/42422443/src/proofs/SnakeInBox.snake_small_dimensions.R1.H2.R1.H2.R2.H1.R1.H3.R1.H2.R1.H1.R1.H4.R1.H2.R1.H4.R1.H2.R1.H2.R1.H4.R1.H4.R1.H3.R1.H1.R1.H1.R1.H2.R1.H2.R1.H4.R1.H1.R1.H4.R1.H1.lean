import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1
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
private def s37703 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277083) (lf 57349) (lf 57349)) (node (lf 720663361889681550) (lf 16912449656) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 139101174472877) (lf 936857582130823238) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556802128) (lf 7674566195271317061658) (lf 193520556802128) (lf 193520556802128))) (node (node (lf 9740205143286557491204) (lf 3195211) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 1333091880732508168) (lf 630578718045208584) (lf 1333091880732508168) (lf 1333091880732508168)) (node (lf 1728707) (lf 8781316786604770230280) (lf 1728707) (lf 1728707)) (node (lf 137454927306978) (lf 8781587024572645507120) (lf 137454927306978) (lf 137454927306978))) (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (node (lf 1071961176664227982) (lf 9396215820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 1695883) (lf 7231817308207136849932) (lf 1695883) (lf 1695883)) (lf 9224480056518695862450)) (node (node (lf 1286173) (lf 105563585773596) (lf 1286173) (lf 1286173)) (node (lf 9076653869361316282518) (lf 12013748250) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 14295802005) (lf 96766553096206) (lf 14295802005) (lf 14295802005)) (lf 1720444884832141374))) (node (node (node (lf 1335431) (lf 3162411) (lf 1335431) (lf 1335431)) (node (lf 10625756967207516225564) (lf 6641602571436743295004) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 4228341807) (lf 13960110160) (lf 4228341807) (lf 4228341807)) (node (lf 13060754226330580041762) (lf 8117450182627737239578) (lf 13060754226330580041762) (lf 13060754226330580041762))) (node (node (lf 147337511141389) (lf 3408215) (lf 147337511141389) (lf 147337511141389)) (node (lf 3959791651) (lf 846775145363636232) (lf 3959791651) (lf 3959791651)) (node (lf 98531217821735768226848834) (lf 8781370829800298774536) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 13503584177088541540398) (lf 8117459212916736180292) (lf 13503584177088541540398) (lf 13503584177088541540398))) (node (node (lf 10268893319) (lf 13087473688) (lf 10268893319) (lf 10268893319)) (node (lf 106114751783081) (lf 882803942785318926) (lf 106114751783081) (lf 106114751783081)) (node (lf 7449731143) (lf 96766418878476) (lf 7449731143) (lf 7449731143)) (lf 16443547829)) (node (node (lf 51131384602653) (lf 138549740404776) (lf 51131384602653) (lf 51131384602653)) (node (lf 12953526425) (lf 936836691409895456) (lf 12953526425) (lf 12953526425)) (node (lf 15101239497) (lf 114358739402766) (lf 15101239497) (lf 15101239497)) (lf 16175079617))) (node (node (node (lf 13221568645) (lf 3359031) (lf 13221568645) (lf 13221568645)) (node (lf 1859747) (lf 6862999535715749363752) (lf 1859747) (lf 1859747)) (node (lf 35738356260913) (lf 5239505895649074839560) (lf 35738356260913) (lf 35738356260913)) (node (lf 1892455) (lf 7231970441589584003104) (lf 1892455) (lf 1892455))) (node (node (lf 927828394254614662) (lf 3514795) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879686285) (lf 12013600776) (lf 11879686285) (lf 11879686285)) (node (lf 1477220814650114056) (lf 7674737322161552801800) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 7584211025) (lf 8781641085360360095824) (lf 7584211025) (lf 7584211025))) (node (node (lf 10268893333) (lf 15033983072) (lf 10268893333) (lf 10268893333)) (node (lf 1466515) (lf 693635714461679636) (lf 1466515) (lf 1466515)) (node (lf 1513271053890756686) (lf 114358605185036) (lf 1513271053890756686) (lf 1513271053890756686)) (lf 8389615707)) (node (node (lf 88521223348365) (lf 123156980039726) (lf 88521223348365) (lf 88521223348365)) (node (lf 1126004372998078618) (lf 1112503468981616688) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 14832853203) (lf 7305631310497920057364) (lf 14832853203) (lf 14832853203)) (lf 3383707))) (node (node (node (lf 4765048839) (lf 3522881) (lf 4765048839) (lf 4765048839)) (node (lf 6912548903) (lf 9372080988917983051816) (lf 6912548903) (lf 6912548903)) (node (lf 106115557171377) (lf 6936615357632695353352) (lf 106115557171377) (lf 106115557171377)) (node (lf 15504023721) (lf 8781587015776552484896) (lf 15504023721) (lf 15504023721))) (node (node (lf 46731190542357) (lf 3162479) (lf 46731190542357) (lf 46731190542357)) (node (lf 7449468943) (lf 792710508217499660) (lf 7449468943) (lf 7449468943)) (node (lf 1712329) (lf 7305550241306580729868) (lf 1712329) (lf 1712329)) (lf 958547)) (node (node (lf 50031738724379) (lf 1135014320964337722) (lf 50031738724379) (lf 50031738724379)) (node (lf 417831) (lf 792718200235491354) (lf 417831) (lf 417831)) (node (lf 1744981) (lf 7305604285601620901902) (lf 1744981) (lf 1744981)) (lf 8389615709)) (node (node (lf 18144022454295) (lf 138551351017536) (lf 18144022454295) (lf 18144022454295)) (node (lf 68723570745373) (lf 12617932860) (lf 68723570745373) (lf 68723570745373)) (node (lf 12839366271999406669852) (lf 7305793440084505690132) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 3293455)))) (node (node (node (node (lf 155655) (lf 3440927) (lf 155655) (lf 155655)) (node (lf 855771350710796430) (lf 6641602569237720039448) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 139100905971869) (lf 990900777659367494) (lf 139100905971869) (lf 139100905971869)) (node (lf 1843421) (lf 7231916395095520575514) (lf 1843421) (lf 1843421))) (node (node (lf 756688309476966532) (lf 3342667) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1384615) (lf 639585921863368712) (lf 1384615) (lf 1384615)) (node (lf 55530236715013) (lf 7305604282303086018568) (lf 55530236715013) (lf 55530236715013)) (node (lf 8389435437) (lf 7305793462074738245692) (lf 8389435437) (lf 8389435437))) (node (node (lf 7822230220957885309074) (lf 3506553) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 62125695688745) (lf 1071933685114978316) (lf 62125695688745) (lf 62125695688745)) (node (lf 8634058124478226382986) (lf 84671790792716) (lf 8634058124478226382986) (lf 8634058124478226382986)) (lf 8121131093)) (node (node (lf 51129505521691) (lf 10469965852) (lf 51129505521691) (lf 51129505521691)) (node (lf 3825639449) (lf 1112519960179884058) (lf 3825639449) (lf 3825639449)) (node (lf 134705007206549) (lf 8117414147233648443406) (lf 134705007206549) (lf 134705007206549)) (lf 17114718399))) (node (node (node (lf 1597603) (lf 3309867) (lf 1597603) (lf 1597603)) (node (lf 106113677910173) (lf 8855211860285916020764) (lf 106113677910173) (lf 106113677910173)) (node (lf 8523341855) (lf 1071971072536854608) (lf 8523341855) (lf 8523341855)) (node (lf 8634112179769926238370) (lf 108861986488346) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 918820095354028164) (lf 3539287) (lf 918820095354028164) (lf 918820095354028164)) (node (lf 163831125229602) (lf 891811141637423112) (lf 163831125229602) (lf 163831125229602)) (node (lf 98531217821735768159698950) (lf 8117360100739585015816) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 132507192090799) (lf 114362363281476) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 10671546503) (lf 13087522846) (lf 10671546503) (lf 10671546503)) (node (lf 1080961229026328744) (lf 891790799531458574) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 16040730831) (lf 103363488743436) (lf 16040730831) (lf 16040730831)) (lf 991351)) (node (node (lf 51131384569869) (lf 105564659515436) (lf 51131384569869) (lf 51131384569869)) (node (lf 4228358203) (lf 10737836064) (lf 4228358203) (lf 4228358203)) (node (lf 1008923978503880856) (lf 130851414065166) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 1144052859925168320))) (node (node (node (lf 1220741) (lf 3522871) (lf 1220741) (lf 1220741)) (node (lf 11611218053) (lf 7084387486198430908456) (lf 11611218053) (lf 11611218053)) (node (lf 35737953509409) (lf 6493884492663606050824) (lf 35737953509409) (lf 35737953509409)) (node (lf 13208400242012121219110) (lf 8781496943784004911136) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 1204243) (lf 3457381) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 806222408020246540) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 8117504215927661133832) (lf 110514274869385) (lf 110514274869385)) (lf 1657386792661942320)) (node (node (lf 10805780629) (lf 16107724912) (lf 10805780629) (lf 10805780629)) (node (lf 11363716799950966136882) (lf 1112496870032703508) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 1080978823360118984) (lf 5682263785514463297550) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8255135803)) (node (node (lf 121506840682637) (lf 11677925422) (lf 121506840682637) (lf 121506840682637)) (node (lf 35738222026781) (lf 11812134960) (lf 35738222026781) (lf 35738222026781)) (node (lf 16846119067) (lf 8781370836397368541204) (lf 16846119067) (lf 16846119067)) (lf 3260681))) (node (node (node (lf 13355786375) (lf 3227973) (lf 13355786375) (lf 13355786375)) (node (lf 11745435815) (lf 7379535393577343860780) (lf 11745435815) (lf 11745435815)) (node (lf 12953559201) (lf 8117206978352254140424) (lf 12953559201) (lf 12953559201)) (node (lf 16175112393) (lf 103365904662576) (lf 16175112393) (lf 16175112393))) (node (node (lf 83418980732527781374738436) (lf 3342703) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 97318524477583) (lf 882782497342382092) (lf 97318524477583) (lf 97318524477583)) (node (lf 647235) (lf 5682263784414951669772) (lf 647235) (lf 647235)) (lf 2023669)) (node (node (lf 10404368998033204142098) (lf 138551552344184) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 1564857) (lf 846775146571595802) (lf 1564857) (lf 1564857)) (node (lf 51132995510293) (lf 8781343811501069385742) (lf 51132995510293) (lf 51132995510293)) (lf 8389369917)) (node (node (lf 34636831121423) (lf 131954818023496) (lf 34636831121423) (lf 34636831121423)) (node (lf 95509714830349899516968988) (lf 936856486645727300) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 121510733455517) (lf 8781532965983954173972) (lf 121510733455517) (lf 121510733455517)) (lf 3178773)))) (node (node (node (node (lf 548883) (lf 3277089) (lf 548883) (lf 548883)) (node (lf 53328528793625) (lf 1080947481506611224) (lf 53328528793625) (lf 53328528793625)) (node (lf 9298023808194401632412) (lf 13288529990) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 15101304993) (lf 96767358402586) (lf 15101304993) (lf 15101304993))) (node (node (lf 900812294652502150) (lf 3260753) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 11879653513) (lf 666607519627640840) (lf 11879653513) (lf 11879653513)) (node (lf 97926681115941660810297348) (lf 8781343808202534502408) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 200119438573612) (lf 7674737350748855124028) (lf 200119438573612) (lf 200119438573612))) (node (node (lf 1237015) (lf 3375485) (lf 1237015) (lf 1237015)) (node (lf 62126769446957) (lf 693632411363393550) (lf 62126769446957) (lf 62126769446957)) (node (lf 14832738501) (lf 7305631306099873546252) (lf 14832738501) (lf 14832738501)) (lf 8389566517)) (node (node (lf 33537051025421) (lf 131951999451166) (lf 33537051025421) (lf 33537051025421)) (node (lf 8120705081) (lf 882793492458659872) (lf 8120705081) (lf 8120705081)) (node (lf 14430134471) (lf 8117450176030667472910) (lf 14430134471) (lf 14430134471)) (lf 17114833121))) (node (node (node (lf 1409359877) (lf 3211569) (lf 1409359877) (lf 1409359877)) (node (lf 8265006124671624773784) (lf 7379481341585722294300) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 17114341567) (lf 14765416540) (lf 17114341567) (lf 17114341567)) (node (lf 1603345245797105732) (lf 8781587012478017601562) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 1171471) (lf 3195229) (lf 1171471) (lf 1171471)) (node (lf 401453) (lf 936847137911209992) (lf 401453) (lf 401453)) (node (lf 8486430125394151096454) (lf 7305757404690416893960) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 140203773452463) (lf 130855037943876) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 18143619768341) (lf 13087653934) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 1112503466699915278) (lf 1466419) (lf 1466419)) (node (lf 16040714383) (lf 8117450174931155845132) (lf 16040714383) (lf 16040714383)) (lf 2089207)) (node (node (lf 103914654638235) (lf 131952938975276) (lf 103914654638235) (lf 103914654638235)) (node (lf 8254873627) (lf 1071944679626792992) (lf 8254873627) (lf 8254873627)) (node (lf 123159531028632) (lf 7305604288900155785236) (lf 123159531028632) (lf 123159531028632)) (lf 3195139))) (node (node (node (lf 1006706695) (lf 3178813) (lf 1006706695) (lf 1006706695)) (node (lf 15369412781) (lf 9371783751342576058408) (lf 15369412781) (lf 15369412781)) (node (lf 11806208975238511067168) (lf 7674476113383164837896) (lf 11806208975238511067168) (lf 11806208975238511067168)) (node (lf 15504007367) (lf 107762877497376) (lf 15504007367) (lf 15504007367))) (node (node (lf 10134659219) (lf 3457383) (lf 10134659219) (lf 10134659219)) (node (lf 7449485359) (lf 693631311851765772) (lf 7449485359) (lf 7449485359)) (node (lf 1646791) (lf 8781641045777941495816) (lf 1646791) (lf 1646791)) (lf 16175194321)) (node (node (lf 101715631349897) (lf 878287699444989976) (lf 101715631349897) (lf 101715631349897)) (node (lf 12685090997) (lf 1112497969544347668) (lf 12685090997) (lf 12685090997)) (node (lf 1728595) (lf 7305577264003856629774) (lf 1728595) (lf 1728595)) (lf 16980598971)) (node (node (lf 121508719730837) (lf 125356405981236) (lf 121508719730837) (lf 121508719730837)) (node (lf 68723570860085) (lf 882808893070671932) (lf 68723570860085) (lf 68723570860085)) (node (lf 53332555816989) (lf 8117360107336654782484) (lf 53332555816989) (lf 53332555816989)) (lf 3244301))) (node (node (node (lf 13355901063) (lf 3162439) (lf 13355901063) (lf 13355901063)) (node (lf 11745419399) (lf 8855446057362144362542) (lf 11745419399) (lf 11745419399)) (node (lf 12953460897) (lf 5903624711100845686792) (lf 12953460897) (lf 12953460897)) (node (lf 131956832239816) (lf 107763951239216) (lf 131956832239816) (lf 131956832239816))) (node (node (lf 83418980840616371656237060) (lf 3359091) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 131403519221903) (lf 891811141905858572) (lf 131403519221903) (lf 131403519221903)) (node (lf 1695949) (lf 7231790286609372577804) (lf 1695949) (lf 1695949)) (lf 2056439)) (node (node (lf 120407194837147) (lf 105563317338136) (lf 120407194837147) (lf 120407194837147)) (node (lf 1564851) (lf 1112496870435356698) (lf 1564851) (lf 1564851)) (node (lf 14832804051) (lf 7305631307199385174030) (lf 14832804051) (lf 14832804051)) (lf 139105067049149)) (node (node (lf 88521357615255) (lf 131956428636256) (lf 88521357615255) (lf 88521357615255)) (node (lf 103916399665325) (lf 1112510067393658948) (lf 103916399665325) (lf 103916399665325)) (node (lf 9298167940976811344076) (lf 8117504222524730900500) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 3326229)))) (node (node (node (node (lf 1204357) (lf 3424553) (lf 1204357) (lf 1204357)) (node (lf 53330676293661) (lf 6862945485923151052828) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362592315) (lf 1112519963132674118) (lf 4362592315) (lf 4362592315)) (node (lf 15101206689) (lf 8117414153830718210074) (lf 15101206689) (lf 15101206689))) (node (node (lf 1269899) (lf 3473749) (lf 1269899) (lf 1269899)) (node (lf 1384585) (lf 720650710592782344) (lf 1384585) (lf 1384585)) (node (lf 8412634141899923931268) (lf 7305631303900850290696) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 62129856897071) (lf 120958896275516) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 2080563219) (lf 3359103) (lf 2080563219) (lf 2080563219)) (node (lf 11216124826914795126824) (lf 792711603165724686) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1695823) (lf 8781370831999322030092) (lf 1695823) (lf 1695823)) (lf 16980549861)) (node (node (lf 33537319477269) (lf 98967321215016) (lf 33537319477269) (lf 33537319477269)) (node (lf 12953526453) (lf 891811143248035872) (lf 12953526453) (lf 12953526453)) (node (lf 14430150857) (lf 8117459183229922230286) (lf 14430150857) (lf 14430150857)) (lf 17114603713))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 1335331) (lf 6641611585233067819048) (lf 1335331) (lf 1335331)) (node (lf 12819226783) (lf 1071977665580089436) (lf 12819226783) (lf 12819226783)) (node (lf 16443547845) (lf 7305703374689027883040) (lf 16443547845) (lf 16443547845))) (node (node (lf 1216014783430770703) (lf 3318163) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094042157) (lf 990890333439754248) (lf 4094042157) (lf 4094042157)) (node (lf 44535120453701) (lf 7674728314962298044424) (lf 44535120453701) (lf 44535120453701)) (node (lf 9372026984762365821102) (lf 120959567364166) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 31338296188949) (lf 13423370312) (lf 31338296188949) (lf 31338296188949)) (node (lf 417811) (lf 16577052686) (lf 417811) (lf 417811)) (node (lf 62128917192777) (lf 8117459182130410602508) (lf 62128917192777) (lf 62128917192777)) (lf 1693419988264583224)) (node (node (lf 121506572230805) (lf 98967723868206) (lf 121506572230805) (lf 121506572230805)) (node (lf 855787295844221082) (lf 882802291974373424) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6241869851) (lf 8781343814799604269076) (lf 6241869851) (lf 6241869851)) (lf 3318163))) (node (node (node (lf 1543626759) (lf 3326269) (lf 1543626759) (lf 1543626759)) (node (lf 1026919682362589316) (lf 1008898683561574440) (lf 1026919682362589316) (lf 1026919682362589316)) (node (lf 12953575613) (lf 5460875831733246869512) (lf 12953575613) (lf 12953575613)) (node (lf 131407143297191) (lf 108862389141536) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14161240211) (lf 3244397) (lf 14161240211) (lf 14161240211)) (node (lf 3154436111) (lf 720652914179440652) (lf 3154436111) (lf 3154436111)) (node (lf 114912455598217) (lf 5903597691702104670220) (lf 114912455598217) (lf 114912455598217)) (lf 1974449)) (node (node (lf 6789122479188201341064) (lf 878304192388087836) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 16443154581) (lf 9932529684) (lf 16443154581) (lf 16443154581)) (node (lf 14430150867) (lf 8781316789903305113614) (lf 14430150867) (lf 14430150867)) (lf 16846250171)) (node (node (lf 8117414157133615939732) (lf 105565599039546) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 68723839311925) (lf 990895278289027123) (lf 68723839311925) (lf 68723839311925)) (node (lf 68725987057749) (lf 7305757411287486660628) (lf 68725987057749) (lf 68725987057749)) (lf 3162383))) (node (node (node (lf 22541666164743) (lf 3375433) (lf 22541666164743) (lf 22541666164743)) (node (lf 1384489) (lf 1080973869785677896) (lf 1384489) (lf 1384489)) (node (lf 680003) (lf 7305577260705321746440) (lf 680003) (lf 680003)) (node (lf 131956832010408) (lf 108863462883376) (lf 131956832010408) (lf 131956832010408))) (node (node (lf 86321931657349) (lf 3506547) (lf 86321931657349) (lf 86321931657349)) (node (lf 1071961176731410598) (lf 1112503466565697548) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 1679499) (lf 81373255860236) (lf 1679499) (lf 1679499)) (lf 2056371)) (node (node (lf 8043492070650799079562) (lf 86871887822876) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1564823) (lf 936833392875012122) (lf 1564823) (lf 1564823)) (node (lf 14832804037) (lf 8781370833098833657870) (lf 14832804037) (lf 14832804037)) (lf 139104664395965)) (node (node (lf 105014166282383) (lf 131956831289446) (lf 105014166282383) (lf 105014166282383)) (node (lf 106115557138605) (lf 1071964475467087940) (lf 106115557138605) (lf 106115557138605)) (node (lf 9298154428528259072156) (lf 8781641052375011262484) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 3522841))))) (node (node (node (node (node (lf 155653) (lf 3293467) (lf 155653) (lf 155653)) (node (lf 855771900802187414) (lf 6346382606463792283672) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 139101174472861) (lf 1112503470458011718) (lf 139101174472861) (lf 139101174472861)) (node (lf 193520556802080) (lf 8117288053041151606810) (lf 193520556802080) (lf 193520556802080))) (node (node (lf 9740205152082650513412) (lf 3244363) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 1333096278779019272) (lf 806221308240166920) (lf 1333096278779019272) (lf 1333096278779019272)) (node (lf 1859779) (lf 6493947543058389352456) (lf 1859779) (lf 1859779)) (node (lf 8389533797) (lf 120958090969136) (lf 8389533797) (lf 8389533797))) (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (node (lf 1450033) (lf 16577036300) (lf 1450033) (lf 1450033)) (node (lf 1794243) (lf 7305604284502109274124) (lf 1794243) (lf 1794243)) (lf 2007157)) (node (node (lf 18143888236565) (lf 109961632350236) (lf 18143888236565) (lf 18143888236565)) (node (lf 1515577) (lf 10335739930) (lf 1515577) (lf 1515577)) (node (lf 16443416725) (lf 8781442890692871716878) (lf 16443416725) (lf 16443416725)) (lf 1720444884563640382))) (node (node (node (lf 1597575) (lf 3195179) (lf 1597575) (lf 1597575)) (node (lf 10625756967207516225560) (lf 6862963500321660567580) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 8523341883) (lf 13959618640) (lf 8523341883) (lf 8523341883)) (node (lf 15504023779) (lf 107762474844186) (lf 15504023779) (lf 15504023779))) (node (node (lf 1206988891270258692) (lf 3424599) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 163830319906850) (lf 1112492471180820488) (lf 163830319906850) (lf 163830319906850)) (node (lf 98530627489893313900199942) (lf 7231916385199915925512) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13503521126143398363182) (lf 108864805060676) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 14429659287) (lf 13087506460) (lf 14429659287) (lf 14429659287)) (node (lf 106114751766697) (lf 1112496869630050318) (lf 106114751766697) (lf 106114751766697)) (node (lf 5302181903) (lf 8781442889593360089100) (lf 5302181903) (lf 5302181903)) (lf 16443416757)) (node (node (lf 33537050976269) (lf 95669054717996) (lf 33537050976269) (lf 33537050976269)) (node (lf 12416524441) (lf 1112503467907874848) (lf 12416524441) (lf 12416524441)) (node (lf 15101239449) (lf 8781587005880947834894) (lf 15101239449) (lf 15101239449)) (lf 139654890127584))) (node (node (node (lf 10000375941) (lf 3408183) (lf 10000375941) (lf 10000375941)) (node (lf 11611218083) (lf 7084360464600666636328) (lf 11611218083) (lf 11611218083)) (node (lf 35738356162593) (lf 5460866824533992112136) (lf 35738356162593) (lf 35738356162593)) (node (lf 61029808365639) (lf 7305757417884556427296) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 927837190347636870) (lf 3309923) (lf 927837190347636870) (lf 927837190347636870)) (node (lf 103915728511117) (lf 9127780360) (lf 103915728511117) (lf 103915728511117)) (node (lf 1477224663142154248) (lf 8117459179931387346952) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 7584210993) (lf 130855843250256) (lf 7584210993) (lf 7584210993))) (node (node (lf 10805780631) (lf 15302418532) (lf 10805780631) (lf 10805780631)) (node (lf 1482805) (lf 1112477078823108628) (lf 1482805) (lf 1482805)) (node (lf 1513271053890756680) (lf 120955675049996) (lf 1513271053890756680) (lf 1513271053890756680)) (lf 8389615675)) (node (node (lf 103914654638229) (lf 125356003328046) (lf 103914654638229) (lf 103914654638229)) (node (lf 1548349) (lf 990888683031461936) (lf 1548349) (lf 1548349)) (node (lf 16846135515) (lf 7674566191972782178324) (lf 16846135515) (lf 16846135515)) (lf 3178761))) (node (node (node (lf 9597689991) (lf 3547567) (lf 9597689991) (lf 9597689991)) (node (lf 3154436131) (lf 783720901215895596) (lf 3154436131) (lf 3154436131)) (node (lf 106115557171361) (lf 7231763262812585050120) (lf 106115557171361) (lf 106115557171361)) (node (lf 16175128777) (lf 120957017227296) (lf 16175128777) (lf 16175128777))) (node (node (lf 46732801155093) (lf 3211631) (lf 46732801155093) (lf 46732801155093)) (node (lf 61026049777679) (lf 1112485874379390988) (lf 61026049777679) (lf 61026049777679)) (node (lf 14027399305) (lf 8117206980551277395980) (lf 14027399305) (lf 14027399305)) (lf 1007715)) (node (node (lf 50031738740763) (lf 1144021520219095098) (lf 50031738740763) (lf 50031738740763)) (node (lf 516135) (lf 792718204798894106) (lf 516135) (lf 516135)) (node (lf 51132995625029) (lf 7674539167076483022862) (lf 51132995625029) (lf 51132995625029)) (lf 8389615677)) (node (node (lf 18144022454287) (lf 116561655005256) (lf 18144022454287) (lf 18144022454287)) (node (lf 95507501207548606221221916) (lf 16577429564) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 12839492374438441861148) (lf 7674728321559367811092) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 3326223)))) (node (node (node (node (lf 286727) (lf 3522847) (lf 286727) (lf 286727)) (node (lf 1318945) (lf 7379472332187444281368) (lf 1318945) (lf 1318945)) (node (lf 139100905906333) (lf 1112510067527876678) (lf 139100905906333) (lf 139100905906333)) (node (lf 15101304993) (lf 7305703371390492999706) (lf 15101304993) (lf 15101304993))) (node (node (lf 900803497552822404) (lf 3178833) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11879653543) (lf 1112467182413004808) (lf 11879653543) (lf 11879653543)) (node (lf 11953940565910847266882) (lf 7674539163777948139528) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 200119438671972) (lf 8117450201319434911804) (lf 200119438671972) (lf 200119438671972))) (node (node (lf 7822230218758660702340) (lf 3539321) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446959) (lf 666610813599121422) (lf 62126769446959) (lf 62126769446959)) (node (lf 14027432133) (lf 6493974566855176880140) (lf 14027432133) (lf 14027432133)) (lf 8121131061)) (node (node (lf 15944730714125) (lf 98966650126366) (lf 15944730714125) (lf 15944730714125)) (node (lf 8120639541) (lf 792721498770374688) (lf 8120639541) (lf 8120639541)) (node (lf 9003002017000365523092) (lf 103363622961166) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 140204578824383))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 106113677893785) (lf 774704905868115996) (lf 106113677893785) (lf 106113677893785)) (node (lf 12953575611) (lf 1071971068510322768) (lf 12953575611) (lf 12953575611)) (node (lf 1876069) (lf 8781541976481743814682) (lf 1876069) (lf 1876069))) (node (node (lf 918828891447050372) (lf 3391835) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1417261) (lf 891787500996575240) (lf 1417261) (lf 1417261)) (node (lf 127008023060679) (lf 96766150443016) (lf 127008023060679) (lf 127008023060679)) (node (lf 132507192058031) (lf 8781587035567761784900) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 14429708439) (lf 13087604776) (lf 14429708439) (lf 14429708439)) (node (lf 1080969475564880044) (lf 936826793187762190) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 14027448463) (lf 8781496932788888633356) (lf 14027448463) (lf 14027448463)) (lf 1040503)) (node (node (lf 85837127663781805736280084) (lf 116559775957036) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 4094124059) (lf 12013797408) (lf 4094124059) (lf 4094124059)) (node (lf 123159665344664) (lf 6493947549655459119124) (lf 123159665344664) (lf 123159665344664)) (lf 139654084690112))) (node (node (node (lf 13221666949) (lf 3359035) (lf 13221666949) (lf 13221666949)) (node (lf 15369347241) (lf 8264979106917989695528) (lf 15369347241) (lf 15369347241)) (node (lf 11806208975238779568176) (lf 6936606350433440595976) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 13208400238163494748198) (lf 7305793446681575456800) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1812111379) (lf 3359079) (lf 1812111379) (lf 1812111379)) (node (lf 3288719399) (lf 666609714087493644) (lf 3288719399) (lf 3288719399)) (node (lf 14027399367) (lf 114358336749576) (lf 14027399367) (lf 14027399367)) (lf 1974511)) (node (node (lf 101715094446217) (lf 1597560) (lf 101715094446217) (lf 101715094446217)) (node (lf 93091568025198314593337364) (lf 891794094777851924) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1080987069898670284) (lf 6493920524759159963662) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 17114833147)) (node (node (lf 121508719763613) (lf 102266661453876) (lf 121508719763613) (lf 121508719763613)) (node (lf 68723839311931) (lf 16577331248) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810525) (lf 7231916391796985692180) (lf 1810525) (lf 1810525)) (lf 3326217))) (node (node (node (lf 10134610055) (lf 3260741) (lf 10134610055) (lf 10134610055)) (node (lf 11342766215) (lf 9297996777246626889772) (lf 11342766215) (lf 11342766215)) (node (lf 106115288670369) (lf 78074452492296) (lf 106115288670369) (lf 106115288670369)) (node (lf 16175112361) (lf 8781496952580097933360) (lf 16175112361) (lf 16175112361))) (node (node (lf 83418980840616371656237074) (lf 3441009) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 131403519221927) (lf 882803942651101196) (lf 131403519221927) (lf 131403519221927)) (node (lf 745551) (lf 5903624713299868942348) (lf 745551) (lf 745551)) (lf 2007267)) (node (node (lf 10404369013426501156891) (lf 85772107743256) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 1515687) (lf 882790193923776538) (lf 1515687) (lf 1515687)) (node (lf 64327135043605) (lf 6493974567954688507918) (lf 64327135043605) (lf 64327135043605)) (lf 14020088513050675216444)) (node (node (lf 34636696870927) (lf 13422755912) (lf 34636696870927) (lf 34636696870927)) (node (lf 106115557187765) (lf 990899676335603763) (lf 106115557187765) (lf 106115557187765)) (node (lf 139103322218709) (lf 7674737328758622568468) (lf 139103322218709) (lf 139103322218709)) (lf 3195157)))) (node (node (node (node (lf 548899) (lf 3326241) (lf 548899) (lf 548899)) (node (lf 53330676293663) (lf 6346391615862070296604) (lf 53330676293663) (lf 53330676293663)) (node (lf 9298010295745849426076) (lf 16577511494) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1843409) (lf 8781442897289941483546) (lf 1843409) (lf 1843409))) (node (node (lf 900812294652502148) (lf 3293521) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 1450153) (lf 1112470480947937288) (lf 1450153) (lf 1450153)) (node (lf 11953940565910645915652) (lf 6493974564656153624584) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 1639378441600794668) (lf 8117459208518689669180) (lf 1639378441600794668) (lf 1639378441600794668))) (node (node (lf 1677910035) (lf 3391869) (lf 1677910035) (lf 1677910035)) (node (lf 62126769446953) (lf 806229005224329230) (lf 62126769446953) (lf 62126769446953)) (node (lf 13758931085) (lf 7674566187574735667212) (lf 13758931085) (lf 13758931085)) (lf 7852564565)) (node (node (lf 51129237069837) (lf 138549069316126) (lf 51129237069837) (lf 51129237069837)) (node (lf 3825541145) (lf 882803943993278496) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 107761669537806) (lf 14430036119) (lf 14430036119)) (lf 17114833089))) (node (node (node (lf 4630585349) (lf 3309873) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453079196) (lf 8855301932278463594524) (lf 1008911880453079196) (lf 1008911880453079196)) (node (lf 12819325103) (lf 14764925020) (lf 12819325103) (lf 12819325103)) (node (lf 15369789637) (lf 120956614574106) (lf 15369789637) (lf 15369789637))) (node (node (lf 1215997190170861574) (lf 3277149) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094009357) (lf 936823497270362120) (lf 4094009357) (lf 4094009357)) (node (lf 8486466154191170060422) (lf 8117414143935113560072) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 9372026984762366017742) (lf 8117504250012521594950) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 13745439023113) (lf 13087703092) (lf 13745439023113) (lf 13745439023113)) (node (lf 434227) (lf 990869989521514510) (lf 434227) (lf 434227)) (node (lf 1712209) (lf 107761535320076) (lf 1712209) (lf 1712209)) (lf 2023655)) (node (node (lf 121506840682651) (lf 11543707692) (lf 121506840682651) (lf 121506840682651)) (node (lf 94905178124558541550665754) (lf 1071944680231256096) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1794139) (lf 7674539170375017906196) (lf 1794139) (lf 1794139)) (lf 3227907))) (node (node (node (lf 1543577607) (lf 3195197) (lf 1543577607) (lf 1543577607)) (node (lf 810742502202294404) (lf 864783495485456424) (lf 810742502202294404) (lf 810742502202294404)) (node (lf 11806208974138999439392) (lf 8117197971152999383048) (lf 11806208974138999439392) (lf 11806208974138999439392)) (node (lf 16040911047) (lf 8781532972581023940640) (lf 16040911047) (lf 16040911047))) (node (node (lf 10403094675) (lf 3506535) (lf 10403094675) (lf 10403094675)) (node (lf 61026184060967) (lf 806229005090111500) (lf 61026184060967) (lf 61026184060967)) (node (lf 13490512009) (lf 130851011411976) (lf 13490512009) (lf 13490512009)) (lf 16175194289)) (node (node (lf 10805780617) (lf 1080947480969371672) (lf 10805780617) (lf 10805780617)) (node (lf 103916265447573) (lf 936847138716516372) (lf 103916265447573) (lf 103916265447573)) (node (lf 5839167571) (lf 7674512145478718750734) (lf 5839167571) (lf 5839167571)) (lf 17114816747)) (node (node (lf 121508719730829) (lf 131953475846196) (lf 121508719730829) (lf 121508719730829)) (node (lf 68723570860061) (lf 882808889044140092) (lf 68723570860061) (lf 68723570860061)) (node (lf 68725718605909) (lf 96766955749396) (lf 68725718605909) (lf 68725718605909)) (lf 3260685))) (node (node (node (lf 13356032135) (lf 3211591) (lf 13356032135) (lf 13356032135)) (node (lf 15503581351) (lf 8265006138411358617658) (lf 15503581351) (lf 15503581351)) (node (lf 7121298999747529801888) (lf 6493920521460625080328) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 131956832239784) (lf 8781532981377116962864) (lf 131956832239784) (lf 131956832239784))) (node (node (lf 86321931657363) (lf 3391859) (lf 86321931657363) (lf 86321931657363)) (node (lf 131403384938639) (lf 891789700019830796) (lf 131403384938639) (lf 131403384938639)) (node (lf 1679555) (lf 7305577262904345001996) (lf 1679555) (lf 1679555)) (lf 2023603)) (node (node (lf 102815008776339) (lf 131951596797976) (lf 102815008776339) (lf 102815008776339)) (node (lf 1466535) (lf 891811142845382682) (lf 1466535) (lf 1466535)) (node (lf 14295916741) (lf 7674566188674247294990) (lf 14295916741) (lf 14295916741)) (lf 16980549853)) (node (node (lf 88521357615247) (lf 138553498501216) (lf 88521357615247) (lf 88521357615247)) (node (lf 103916399599773) (lf 13153894451) (lf 103916399599773) (lf 103916399599773)) (node (lf 8265136760400524181660) (lf 114359142055956) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3375385)))) (node (node (node (node (lf 1335429) (lf 3457321) (lf 1335429) (lf 1335429)) (node (lf 53330676293657) (lf 7084306414808068325404) (lf 53330676293657) (lf 53330676293657)) (node (lf 4362592303) (lf 990906279244038224) (lf 4362592303) (lf 4362592303)) (node (lf 6913040483) (lf 103364428267546) (lf 6913040483) (lf 6913040483))) (node (node (lf 1155085) (lf 3490133) (lf 1155085) (lf 1155085)) (node (lf 12416589993) (lf 806232303356608520) (lf 12416589993) (lf 12416589993)) (node (lf 8412670170696942895236) (lf 7674566185375712411656) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 69826572574767) (lf 8781641074365243818044) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 5838659603) (lf 3383707) (lf 5838659603) (lf 5838659603)) (node (lf 11216124835161333678124) (lf 792711607729127438) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 5436465223) (lf 7231916387398939181068) (lf 5436465223) (lf 5436465223)) (lf 16980549845)) (node (node (lf 51129505521685) (lf 102265856147496) (lf 51129505521685) (lf 51129505521685)) (node (lf 12416622761) (lf 1112497970349654048) (lf 12416622761) (lf 12416622761)) (node (lf 14430150809) (lf 108861181181966) (lf 14430150809) (lf 14430150809)) (lf 16980517089))) (node (node (node (lf 9463472261) (lf 3424565) (lf 9463472261) (lf 9463472261)) (node (lf 319523) (lf 6862972514117985091624) (lf 319523) (lf 319523)) (node (lf 17114325167) (lf 15972810803) (lf 17114325167) (lf 17114325167)) (node (lf 2007269) (lf 8117360113933724549152) (lf 2007269) (lf 2007269))) (node (node (lf 9961593105864873598982) (lf 3375457) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 3288702989) (lf 990866692798906376) (lf 3288702989) (lf 3288702989)) (node (lf 40136939708425) (lf 8117450172732132589576) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762097385646) (lf 8781641079862801956934) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 31337759285257) (lf 14228676692) (lf 31337759285257) (lf 31337759285257)) (node (lf 1482931) (lf 1071955127135223822) (lf 1482931) (lf 1482931)) (node (lf 12396716473473078771784) (lf 108861046964236) (lf 12396716473473078771784) (lf 12396716473473078771784)) (lf 206716307161144)) (node (node (lf 103914386186381) (lf 102266258800686) (lf 103914386186381) (lf 103914386186381)) (node (lf 1126004373065261234) (lf 1112496871911751728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 6107586587) (lf 6493974571253223391252) (lf 6107586587) (lf 6107586587)) (lf 3326211))) (node (node (node (lf 2617368583) (lf 3350935) (lf 2617368583) (lf 2617368583)) (node (lf 1026919682631024772) (lf 1080956277599633448) (lf 1026919682631024772) (lf 1026919682631024772)) (node (lf 106115691323553) (lf 5682236760618164142088) (lf 106115691323553) (lf 106115691323553)) (node (lf 9076870067985174806694) (lf 8781541979780278698016) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1220629) (lf 3260781) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 1112477078286237708) (lf 7449468967) (lf 7449468967)) (node (lf 1646789) (lf 6493893502061884063756) (lf 1646789) (lf 1646789)) (lf 16174948529)) (node (node (lf 1269787) (lf 954870333855924252) (lf 1269787) (lf 1269787)) (node (lf 9002857885867424759956) (lf 12013699092) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 14698586323) (lf 6493947546356924235790) (lf 14698586323) (lf 14698586323)) (lf 16846119099)) (node (node (lf 8117414155484147122316) (lf 131953878499386) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 68723839311901) (lf 990895284127760444) (lf 68723839311901) (lf 68723839311901)) (node (lf 53332555767837) (lf 8117414150532183326740) (lf 53332555767837) (lf 53332555767837)) (lf 3211535))) (node (node (node (lf 40134925950983) (lf 3490121) (lf 40134925950983) (lf 40134925950983)) (node (lf 26940786663433) (lf 135798813253640) (lf 26940786663433) (lf 26940786663433)) (node (lf 811075) (lf 7674512142180183867400) (lf 811075) (lf 811075)) (node (lf 131956697792680) (lf 8781541988576371720240) (lf 131956697792680) (lf 131956697792680))) (node (node (lf 99516339658901) (lf 3539315) (lf 99516339658901) (lf 99516339658901)) (node (lf 1071953480082833550) (lf 990890333708189708) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 1695939) (lf 8781316788803793485836) (lf 1695939) (lf 1695939)) (lf 1859795)) (node (node (lf 8043618172539944263818) (lf 94568469331996) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 2023615) (lf 1112503467505221658) (lf 2023615) (lf 2023615)) (node (lf 16443482325) (lf 7231916388498450808846) (lf 16443482325) (lf 16443482325)) (lf 1139548161054572732)) (node (node (lf 87421577519247) (lf 16107110512) (lf 87421577519247) (lf 87421577519247)) (node (lf 106115557138589) (lf 1112519962998456388) (lf 106115557138589) (lf 106115557138589)) (node (lf 9298167940976408625308) (lf 130851816718356) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 3162395))))) (node (node (node (node (node (lf 286725) (lf 3326235) (lf 286725) (lf 286725)) (node (lf 855771900802187406) (lf 7379400274593406222360) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 103915996946589) (lf 990900775847247923) (lf 103915996946589) (lf 103915996946589)) (node (lf 193520556703776) (lf 87971265249306) (lf 193520556703776) (lf 193520556703776))) (node (node (lf 9740205152083657170950) (lf 3260747) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 1333096279248805896) (lf 630578722608611336) (lf 1333096279248805896) (lf 1333096279248805896)) (node (lf 1613893) (lf 6936669400828223897608) (lf 1613893) (lf 1613893)) (node (lf 7584129069) (lf 8781641067768174051376) (lf 7584129069) (lf 7584129069))) (node (node (lf 6641530511650192507012) (lf 3449251) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 26941189365801) (lf 1071933684510515212) (lf 26941189365801) (lf 26941189365801)) (node (lf 1925315) (lf 7674539165976971395084) (lf 1925315) (lf 1925315)) (lf 8389599349)) (node (node (lf 18143888236557) (lf 116558702215196) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362543157) (lf 16577151002) (lf 4362543157) (lf 4362543157)) (node (lf 134705007206597) (lf 7231970431693979353102) (lf 134705007206597) (lf 134705007206597)) (lf 17114816751))) (node (node (node (lf 1335443) (lf 3244331) (lf 1335443) (lf 1335443)) (node (lf 10625756967207516209176) (lf 7379472334386467536924) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 4228243487) (lf 16577593424) (lf 4228243487) (lf 4228243487)) (node (lf 15772459235) (lf 8781532969282489057306) (lf 15772459235) (lf 15772459235))) (node (node (lf 112711552966797) (lf 3473751) (lf 112711552966797) (lf 112711552966797)) (node (lf 163831125229612) (lf 882803942382665736) (lf 163831125229612) (lf 163831125229612)) (node (lf 98531217785703672605851654) (lf 7305703361494888349704) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13503584177088541343790) (lf 8781541999571487998020) (lf 13503584177088541343790) (lf 13503584177088541343790))) (node (node (lf 10671546515) (lf 10604339230) (lf 10671546515) (lf 10671546515)) (node (lf 864788446912544936) (lf 891790796242968590) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 7449731087) (lf 7305757406889440149516) (lf 7449731087) (lf 7449731087)) (lf 1135041811574325428)) (node (node (lf 51129237020685) (lf 98967589650476) (lf 51129237020685) (lf 51129237020685)) (node (lf 864792845361676440) (lf 990879885126164512) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 15101141145) (lf 120955809267726) (lf 15101141145) (lf 15101141145)) (lf 139654890127552))) (node (node (node (lf 1155205) (lf 3424567) (lf 1155205) (lf 1155205)) (node (lf 12148121763) (lf 810740299956912168) (lf 12148121763) (lf 12148121763)) (node (lf 35738222010417) (lf 5682227753418909384712) (lf 35738222010417) (lf 35738222010417)) (node (lf 61029808136231) (lf 8117414157129253093408) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 927837191354310794) (lf 3375461) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12684992653) (lf 16577003528) (lf 12684992653) (lf 12684992653)) (node (lf 13490512069) (lf 108860778528776) (lf 13490512069) (lf 13490512069)) (node (lf 62129856716849) (lf 130856648556636) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10268893321) (lf 15436636262) (lf 10268893321) (lf 10268893321)) (node (lf 33538930286613) (lf 846775146168942612) (lf 33538930286613) (lf 33538930286613)) (node (lf 8855446076609906966728) (lf 8781641047976964751372) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 8523833435)) (node (node (lf 121506840682645) (lf 126455514972206) (lf 121506840682645) (lf 121506840682645)) (node (lf 35738222026805) (lf 11811577904) (lf 35738222026805) (lf 35738222026805)) (node (lf 14832853147) (lf 8117288049742616723476) (lf 14832853147) (lf 14832853147)) (lf 3211529))) (node (node (node (lf 10134560903) (lf 3178821) (lf 10134560903) (lf 10134560903)) (node (lf 6912532515) (lf 6862999537914772619308) (lf 6912532515) (lf 6912532515)) (node (lf 106115557105825) (lf 7305550239107557474312) (lf 106115557105825) (lf 106115557105825)) (node (lf 16175128745) (lf 8781641058972081029152) (lf 16175128745) (lf 16175128745))) (node (node (lf 46732801187861) (lf 3285391) (lf 46732801187861) (lf 46732801187861)) (node (lf 61027123585039) (lf 846753699786547212) (lf 61027123585039) (lf 61027123585039)) (node (lf 14027399305) (lf 78074720927756) (lf 14027399305) (lf 14027399305)) (lf 811091)) (node (node (lf 50031738707987) (lf 1080973874818842696) (lf 50031738707987) (lf 50031738707987)) (node (lf 93696104730989123072213014) (lf 1112485875318915098) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 46734814781461) (lf 8117261024846317568014) (lf 46734814781461) (lf 46734814781461)) (lf 8389566557)) (node (node (lf 34636831121435) (lf 123158724870216) (lf 34636831121435) (lf 34636831121435)) (node (lf 95509714830349899919687724) (lf 1071960077420576828) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 12839492372788973043740) (lf 8117450179329202356244) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 3391763)))) (node (node (node (node (lf 548871) (lf 3178785) (lf 548871) (lf 548871)) (node (lf 53328528793629) (lf 774702706844860440) (lf 53328528793629) (lf 53328528793629)) (node (lf 9298023808194401697964) (lf 13288128563) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 15101305041) (lf 7674638252865355120666) (lf 15101305041) (lf 15101305041))) (node (node (lf 900812293645844612) (lf 3211601) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11342766217) (lf 666607515064238088) (lf 11342766217) (lf 11342766217)) (node (lf 11953868501719538221060) (lf 8117261021547782684680) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 200118633267244) (lf 107764756545596) (lf 200118633267244) (lf 200118633267244))) (node (node (lf 7822230220957683957892) (lf 3187075) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 35737416605737) (lf 806225706689396750) (lf 35737416605737) (lf 35737416605737)) (node (lf 14832771277) (lf 6936696424625011425292) (lf 14832771277) (lf 14832771277)) (lf 8389566565)) (node (node (lf 33537051025429) (lf 102265185058846) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362543145) (lf 792721503333777440) (lf 4362543145) (lf 4362543145)) (node (lf 1761367) (lf 8781496933888400261134) (lf 1761367) (lf 1761367)) (lf 1148555360443678910))) (node (node (node (lf 1089541) (lf 3440943) (lf 1089541) (lf 1089541)) (node (lf 864779649745649816) (lf 9297933718055750565916) (lf 864779649745649816) (lf 864779649745649816)) (node (lf 12953575599) (lf 1112519963803762768) (lf 12953575599) (lf 12953575599)) (node (lf 6778806341) (lf 8117504225823265783834) (lf 6778806341) (lf 6778806341))) (node (node (lf 918828892453707914) (lf 3490139) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 4094042157) (lf 1112497968739041288) (lf 4094042157) (lf 4094042157)) (node (lf 8486466157489772093634) (lf 8781442887394336833544) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 140203907735727) (lf 120959433146436) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 14429642887) (lf 11543273516) (lf 14429642887) (lf 14429642887)) (node (lf 1080969475564880040) (lf 936847138313863182) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 16040714439) (lf 7305793435686459179020) (lf 16040714439) (lf 16040714439)) (lf 974951)) (node (node (lf 88521223397525) (lf 123156845821996) (lf 88521223397525) (lf 88521223397525)) (node (lf 8254890043) (lf 10738393120) (lf 8254890043) (lf 8254890043)) (node (lf 117661972889752) (lf 6936669407425293664276) (lf 117661972889752) (lf 117661972889752)) (lf 138554573062336))) (node (node (node (lf 1613957) (lf 3440955) (lf 1613957) (lf 1613957)) (node (lf 15369412777) (lf 837761897721184296) (lf 15369412777) (lf 15369412777)) (node (lf 11806208975238779568160) (lf 7231754255613330292744) (lf 11806208975238779568160) (lf 11806208975238779568160)) (node (lf 13208400242012120989734) (lf 7674728328156437577760) (lf 13208400242012120989734) (lf 13208400242012120989734))) (node (node (lf 5570207763) (lf 3408231) (lf 5570207763) (lf 5570207763)) (node (lf 4228259887) (lf 806225706555179020) (lf 4228259887) (lf 4228259887)) (node (lf 14027399367) (lf 8781587002582412951560) (lf 14027399367) (lf 14027399367)) (lf 16175194321)) (node (node (lf 10268876937) (lf 16913031292) (lf 10268876937) (lf 10268876937)) (node (lf 11363716797751741530132) (lf 891811142442729492) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 1080987069898670280) (lf 6936642382528994508814) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 16980599019)) (node (node (lf 103914386137229) (lf 105565196386356) (lf 103914386137229) (lf 103914386137229)) (node (lf 33539064504365) (lf 1112519961656279088) (lf 33539064504365) (lf 33539064504365)) (node (lf 53332555817045) (lf 7305703368091958116372) (lf 53332555817045) (lf 53332555817045)) (lf 3178765))) (node (node (node (lf 11208351879) (lf 3293509) (lf 11208351879) (lf 11208351879)) (node (lf 15503532199) (lf 7084387489496965791790) (lf 15503532199) (lf 15503532199)) (node (lf 12953526449) (lf 8781289765007005958152) (lf 12953526449) (lf 12953526449)) (node (lf 15369576617) (lf 7674728336952530599984) (lf 15369576617) (lf 15369576617))) (node (node (lf 83418980840614172431630340) (lf 3482023) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 105015240155279) (lf 1112496869495832588) (lf 105015240155279) (lf 105015240155279)) (node (lf 745539) (lf 6493920523659648335884) (lf 745539) (lf 745539)) (lf 2007251)) (node (node (lf 10404369013426366930962) (lf 94568200896536) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 1515671) (lf 882803943590625306) (lf 1515671) (lf 1515671)) (node (lf 12544308438262509879364) (lf 6936696425724523053070) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16980599005)) (node (node (lf 10551816850933027127318) (lf 138551887888456) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 106115557187757) (lf 990899682174271556) (lf 106115557187757) (lf 106115557187757)) (node (lf 139103053717661) (lf 108861583835156) (lf 139103053717661) (lf 139103053717661)) (lf 3227925)))) (node (node (node (node (lf 9518817198302440767492) (lf 3375401) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 35736342732825) (lf 6346436651858344083484) (lf 35736342732825) (lf 35736342732825)) (node (lf 9298023808193998979228) (lf 1071965574978715718) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 15101206689) (lf 7231970438291049119770) (lf 15101206689) (lf 15101206689))) (node (node (lf 1155211) (lf 3342673) (lf 1155211) (lf 1155211)) (node (lf 12416524425) (lf 693629112828510216) (lf 12416524425) (lf 12416524425)) (node (lf 8412670172896167502018) (lf 6936696422425988169736) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1957999) (lf 108864268189756) (lf 1957999) (lf 1957999))) (node (node (lf 2080579607) (lf 3416479) (lf 2080579607) (lf 2080579607)) (node (lf 11215908654132681343016) (lf 1112473779885522958) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738445) (lf 8117288045344570212364) (lf 14832738445) (lf 14832738445)) (lf 7852564533)) (node (node (lf 51131384569883) (lf 94569274638376) (lf 51131384569883) (lf 51131384569883)) (node (lf 8120639529) (lf 882793495881351200) (lf 8120639529) (lf 8120639529)) (node (lf 1108003719927611542) (lf 8781532962685419290638) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 17114734817))) (node (node (node (lf 1409392645) (lf 3326257) (lf 1409392645) (lf 1409392645)) (node (lf 1008911880453079192) (lf 8855211861385427648542) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 1071977664975962163) (lf 12819325087) (lf 12819325087)) (node (lf 1876195) (lf 130852219371546) (lf 1876195) (lf 1876195))) (node (node (lf 1216014782356905990) (lf 3293533) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 499757) (lf 1112503466297262088) (lf 499757) (lf 499757)) (node (lf 8486466157489704943750) (lf 103363220307976) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 9372026984762366017710) (lf 114362497499206) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 18143619768329) (lf 13087752250) (lf 18143619768329) (lf 18143619768329)) (node (lf 483379) (lf 1112510063769780238) (lf 483379) (lf 483379)) (node (lf 53331750412361) (lf 8781532961585907662860) (lf 53331750412361) (lf 53331750412361)) (lf 2023639)) (node (node (lf 86322065875085) (lf 138550008840236) (lf 86322065875085) (lf 86322065875085)) (node (lf 105016045559963) (lf 882802288551682096) (lf 105016045559963) (lf 105016045559963)) (node (lf 6241869907) (lf 8117261028144852451348) (lf 6241869907) (lf 6241869907)) (lf 3252619))) (node (node (node (lf 2617319431) (lf 3277117) (lf 2617319431) (lf 2617319431)) (node (lf 1026919682631073954) (lf 9371810772940340330536) (lf 1026919682631073954) (lf 1026919682631073954)) (node (lf 106115691421873) (lf 76974940848136) (lf 106115691421873) (lf 106115691421873)) (node (lf 16040911015) (lf 7674737335355692335136) (lf 16040911015) (lf 16040911015))) (node (node (lf 14161191059) (lf 3178861) (lf 14161191059) (lf 14161191059)) (node (lf 61027123601455) (lf 693631316415168524) (lf 61027123601455) (lf 61027123601455)) (node (lf 13490512009) (lf 5460875833932270125068) (lf 13490512009) (lf 13490512009)) (lf 132507191877809)) (node (node (lf 12416458905) (lf 1134990677303123992) (lf 12416458905) (lf 12416458905)) (node (lf 12416622741) (lf 936830094340128788) (lf 12416622741) (lf 12416622741)) (node (lf 6107603027) (lf 8117234003248553295886) (lf 6107603027) (lf 6107603027)) (lf 17114816731)) (node (node (lf 6936696433977169445004) (lf 12080578612) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 35738221977645) (lf 891816092325429308) (lf 35738221977645) (lf 35738221977645)) (node (lf 51133398294557) (lf 8781442893991406600212) (lf 51133398294557) (lf 51133398294557)) (lf 3293453))) (node (node (node (lf 7305658333200028598407) (lf 3227975) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15503515783) (lf 864793391090106426) (lf 15503515783) (lf 15503515783)) (node (lf 565315) (lf 6936642379230459625480) (lf 565315) (lf 565315)) (node (lf 1080990369708572840) (lf 7674737344151785357360) (lf 1080990369708572840) (lf 1080990369708572840))) (node (node (lf 117108257235091) (lf 3424627) (lf 117108257235091) (lf 117108257235091)) (node (lf 131404458745999) (lf 1112497969007476748) (lf 131404458745999) (lf 131404458745999)) (node (lf 1794253) (lf 7674512144379207122956) (lf 1794253) (lf 1794253)) (lf 2056419)) (node (node (lf 120409073901723) (lf 10201530392) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466519) (lf 1112497969947000858) (lf 1466519) (lf 1466519)) (node (lf 121510330785989) (lf 8117288046444081840142) (lf 121510330785989) (lf 121510330785989)) (lf 16980549821)) (node (node (lf 105014166282395) (lf 131956697071716) (lf 105014166282395) (lf 105014166282395)) (node (lf 139100906021037) (lf 13154803780) (lf 139100906021037) (lf 139100906021037)) (node (lf 9298167940976811344028) (lf 8781587009179482718228) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 3408153)))) (node (node (node (node (lf 1597573) (lf 3506473) (lf 1597573) (lf 1597573)) (node (lf 10625612834976808796184) (lf 756690507358601244) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 4362592287) (lf 1112510068198965328) (lf 4362592287) (lf 4362592287)) (node (lf 6778806307) (lf 7305793443383040573466) (lf 6778806307) (lf 6778806307))) (node (node (lf 147336437276676) (lf 3539285) (lf 147336437276676) (lf 147336437276676)) (node (lf 11879653513) (lf 1112477078017802248) (lf 11879653513) (lf 11879653513)) (node (lf 8412670172895966150788) (lf 8117288043145546956808) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 69826438291503) (lf 130854501072956) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 5838725143) (lf 3441023) (lf 5838725143) (lf 5838725143)) (node (lf 11216124835161333661736) (lf 1112485874513608718) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 7449747535) (lf 7305703363693911605260) (lf 7449747535) (lf 7449747535)) (lf 16980549813)) (node (node (lf 33537319477261) (lf 109962437656616) (lf 33537319477261) (lf 33537319477261)) (node (lf 12416622745) (lf 936836688792412192) (lf 12416622745) (lf 12416622745)) (node (lf 15101255833) (lf 8781541969884674048014) (lf 15101255833) (lf 15101255833)) (lf 16980517057))) (node (node (node (lf 10000343173) (lf 3473717) (lf 10000343173) (lf 10000343173)) (node (lf 811043) (lf 7084333443002902364200) (lf 811043) (lf 811043)) (node (lf 17114325151) (lf 15973376110) (lf 17114325151) (lf 17114325151)) (node (lf 1876165) (lf 96767761055776) (lf 1876165) (lf 1876165))) (node (node (lf 96217938911367) (lf 3440993) (lf 96217938911367) (lf 96217938911367)) (node (lf 4094009357) (lf 1112510063367127048) (lf 4094009357) (lf 4094009357)) (node (lf 44535120453641) (lf 107761266884616) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372022478413690945710) (lf 130855172161606) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 31338296188937) (lf 14362894422) (lf 31338296188937) (lf 31338296188937)) (node (lf 1532083) (lf 693635709898276884) (lf 1532083) (lf 1532083)) (node (lf 1513262256791076936) (lf 8781541968785162420236) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056315)) (node (node (lf 121506572230797) (lf 105564793733166) (lf 121506572230797) (lf 121506572230797)) (node (lf 9224227824150620029082) (lf 936845484885434416) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8255135771) (lf 6936696429023057936404) (lf 8255135771) (lf 8255135771)) (lf 3514795))) (node (node (node (lf 4764852231) (lf 3375425) (lf 4764852231) (lf 4764852231)) (node (lf 1026919682631073924) (lf 1134999473396580392) (lf 1026919682631073924) (lf 1026919682631073924)) (node (lf 12953575601) (lf 5903597689503081414664) (lf 12953575601) (lf 12953575601)) (node (lf 16175128805) (lf 8117504229121800667168) (lf 16175128805) (lf 16175128805))) (node (node (lf 15944596496403) (lf 3309933) (lf 15944596496403) (lf 15944596496403)) (node (lf 4228243471) (lf 792710503654096908) (lf 4228243471) (lf 4228243471)) (node (lf 13490495625) (lf 6936615359831718608908) (lf 13490495625) (lf 13490495625)) (lf 16174948529)) (node (node (lf 32437673631771) (lf 107212853674012) (lf 32437673631771) (lf 32437673631771)) (node (lf 516153) (lf 9933086740) (lf 516153) (lf 516153)) (node (lf 14698602707) (lf 6936669404126758780942) (lf 14698602707) (lf 14698602707)) (lf 9372081034554964132026)) (node (node (lf 8117414157133615890572) (lf 12483231802) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 68723570810925) (lf 990895280101228604) (lf 68723570810925) (lf 68723570810925)) (node (lf 68725987057693) (lf 103364025614356) (lf 68725987057693) (lf 68725987057693)) (lf 3244303))) (node (node (node (lf 40134926082057) (lf 3539273) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 98416626425882) (lf 31339370061833) (lf 31339370061833)) (node (lf 1614019) (lf 8117233999950018412552) (lf 1614019) (lf 1614019)) (node (lf 16040943843) (lf 8117504237917893689392) (lf 16040943843) (lf 16040943843))) (node (node (lf 117108525703317) (lf 3252619) (lf 117108525703317) (lf 117108525703317)) (node (lf 1071961176731410574) (lf 9395658764) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 1794255) (lf 5903651734897633214476) (lf 1794255) (lf 1794255)) (lf 1859763)) (node (node (lf 8043618171440365453450) (lf 98966515908636) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1368215) (lf 990890334647713818) (lf 1368215) (lf 1368215)) (node (lf 14832803989) (lf 7305703364793423233038) (lf 14832803989) (lf 14832803989)) (lf 2089087)) (node (node (lf 105014032031887) (lf 138554572243056) (lf 105014032031887) (lf 105014032031887)) (node (lf 139101174472885) (lf 936857579513495603) (lf 139101174472885) (lf 139101174472885)) (node (lf 1843297) (lf 6936696432321592819738) (lf 1843297) (lf 1843297)) (lf 3195163))))) (node (node (node (node (node (lf 548869) (lf 3490077) (lf 548869) (lf 548869)) (node (lf 855771900802154638) (lf 8855193843688383250456) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 139100905971885) (lf 990900781685899334) (lf 139100905971885) (lf 139100905971885)) (node (lf 15101305041) (lf 6936768489915630878746) (lf 15101305041) (lf 15101305041))) (node (node (lf 9740205152083657170948) (lf 3293515) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11342766217) (lf 806222407751811080) (lf 11342766217) (lf 11342766217)) (node (lf 55531042054213) (lf 7231817306008113594376) (lf 55531042054213) (lf 55531042054213)) (node (lf 8389533741) (lf 130853695766576) (lf 8389533741) (lf 8389533741))) (node (node (lf 7822122132367603810436) (lf 3473785) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 35737416622121) (lf 1071955127001006092) (lf 35737416622121) (lf 35737416622121)) (node (lf 1925339) (lf 8117261023746805940236) (lf 1925339) (lf 1925339)) (lf 8121131109)) (node (node (lf 33537319477275) (lf 131951865233436) (lf 33537319477275) (lf 33537319477275)) (node (lf 3825639465) (lf 1071955127940530202) (lf 3825639465) (lf 3825639465)) (node (lf 121510330671253) (lf 7305757407988951777294) (lf 121510330671253) (lf 121510330671253)) (lf 17114816703))) (node (node (node (lf 1597587) (lf 3260715) (lf 1597587) (lf 1597587)) (node (lf 88521357631641) (lf 8412490002516081475612) (lf 88521357631641) (lf 88521357631641)) (node (lf 8523341871) (lf 1071971067906097203) (lf 8523341871) (lf 8523341871)) (node (lf 15504007331) (lf 7674737332057157451802) (lf 15504007331) (lf 15504007331))) (node (node (lf 774704907278172292) (lf 3490135) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 163831125213218) (lf 891787497708085256) (lf 163831125213218) (lf 163831125213218)) (node (lf 98531217821732469624815622) (lf 7674638242969750470664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13503584176538181550126) (lf 8117504248913009967172) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14429642899) (lf 10603749406) (lf 14429642899) (lf 14429642899)) (node (lf 8855301943827497320616) (lf 891811142040076302) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14027448519) (lf 8117414146134136815628) (lf 14027448519) (lf 14027448519)) (lf 2023543)) (node (node (lf 51131384569877) (lf 102266124582956) (lf 51131384569877) (lf 51131384569877)) (node (lf 1531963) (lf 990879886938439712) (lf 1531963) (lf 1531963)) (node (lf 123159665344712) (lf 8781641049076476379150) (lf 123159665344712) (lf 123159665344712)) (lf 139654889996480))) (node (node (node (lf 13221601413) (lf 3473719) (lf 13221601413) (lf 13221601413)) (node (lf 12148121769) (lf 9297969753449839362088) (lf 12148121769) (lf 12148121769)) (node (lf 35738221944865) (lf 5903588682303826657288) (lf 35738221944865) (lf 35738221944865)) (node (lf 13208400242012121219142) (lf 103364830920736) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 7600842271574514024582) (lf 3391845) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 103365905588364) (lf 1071955126732570632) (lf 103365905588364) (lf 103365905588364)) (node (lf 13490512069) (lf 8781541966586139164680) (lf 13490512069) (lf 13490512069)) (lf 7583965233)) (node (node (lf 88520954912905) (lf 16107044931) (lf 88520954912905) (lf 88520954912905)) (node (lf 64325524299797) (lf 882803943187972116) (lf 64325524299797) (lf 64325524299797)) (node (lf 1008921229322191048) (lf 130851279847436) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 8523833403)) (node (node (lf 103914654638221) (lf 131953073193006) (lf 103914654638221) (lf 103914654638221)) (node (lf 35738222026797) (lf 12013928496) (lf 35738222026797) (lf 35738222026797)) (node (lf 14698569883) (lf 87970862596116) (lf 14698569883) (lf 14698569883)) (lf 3227913))) (node (node (node (lf 11208302727) (lf 3195205) (lf 11208302727) (lf 11208302727)) (node (lf 6912598055) (lf 9297969755648862617644) (lf 6912598055) (lf 6912598055)) (node (lf 12953559217) (lf 7674485120582419595272) (lf 12953559217) (lf 12953559217)) (node (lf 15503794345) (lf 130852622024736) (lf 15503794345) (lf 15503794345))) (node (node (lf 83417800140907063963435012) (lf 3309935) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 91277957943850287122137102) (lf 846753703746043916) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646729) (lf 8781289767206029213708) (lf 1646729) (lf 1646729)) (lf 111830139851395718072385586)) (node (node (lf 10404224882845128286226) (lf 1135032463510175844) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1515699) (lf 846761396367941658) (lf 1515699) (lf 1515699)) (node (lf 64327672045637) (lf 84671925010446) (lf 64327672045637) (lf 64327672045637)) (lf 8389566525)) (node (node (lf 18144022421519) (lf 125357748158536) (lf 18144022421519) (lf 18144022421519)) (node (lf 95509714830349899919622172) (lf 891820490371940420) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 12839492374438441811996) (lf 107762072190996) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 3522835)))) (node (node (node (node (lf 286739) (lf 3211553) (lf 286739) (lf 286739)) (node (lf 35736342749209) (lf 8855392002071987912728) (lf 35736342749209) (lf 35736342749209)) (node (lf 9298023808194401697948) (lf 13289021510) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 123709890896033) (lf 8117360110635189665818) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 7379454317793297612932) (lf 3244369) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 12416589993) (lf 806225706286743560) (lf 12416589993) (lf 12416589993)) (node (lf 11953940559313576148996) (lf 84671522357256) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 200119438671916) (lf 8781532987974186729532) (lf 200119438671916) (lf 200119438671916))) (node (node (lf 7822230220957885309060) (lf 3219847) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 62125695672361) (lf 666610818162524174) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027432077) (lf 7231844329804901122060) (lf 14027432077) (lf 14027432077)) (lf 8389566549)) (node (node (lf 51129237069845) (lf 123155906297886) (lf 51129237069845) (lf 51129237069845)) (node (lf 4362543129) (lf 1112485875721568288) (lf 4362543129) (lf 4362543129)) (node (lf 1540295949585891350) (lf 7305793436785970806798) (lf 1540295949585891350) (lf 1540295949585891350)) (lf 17114833137))) (node (node (node (lf 872488965) (lf 3178801) (lf 872488965) (lf 872488965)) (node (lf 1008894837821505688) (lf 6862972507520915324956) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 12953575583) (lf 14764703795) (lf 12953575583) (lf 12953575583)) (node (lf 7852564549) (lf 114359544709146) (lf 7852564549) (lf 7852564549))) (node (node (lf 7527046286980775231620) (lf 3178845) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 3288702989) (lf 936823494652878856) (lf 3288702989) (lf 3288702989)) (node (lf 7896134315035445444742) (lf 7231970428395444469768) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 140203773485287) (lf 8781641078763290329156) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 1253401) (lf 13087637548) (lf 1253401) (lf 1253401)) (node (lf 1080969475564863656) (lf 936826795805245454) (lf 1080969475564863656) (lf 1080969475564863656)) (node (lf 13893165199) (lf 7674728317161321299980) (lf 13893165199) (lf 13893165199)) (lf 974935)) (node (node (lf 88521223397517) (lf 125355869110316) (lf 88521223397517) (lf 88521223397517)) (node (lf 4228341787) (lf 16577200160) (lf 4228341787) (lf 4228341787)) (node (lf 123159665246360) (lf 7231817312605183361044) (lf 123159665246360) (lf 123159665246360)) (lf 3162371))) (node (node (node (lf 1105927) (lf 3506491) (lf 1105927) (lf 1105927)) (node (lf 12148121733) (lf 9297996775047603634216) (lf 12148121733) (lf 12148121733)) (node (lf 11806208975238779502624) (lf 7305541231908302716936) (lf 11806208975238779502624) (lf 11806208975238779502624)) (node (lf 16040911075) (lf 8117450185926272122912) (lf 16040911075) (lf 16040911075))) (node (node (lf 82814444134824463330082835) (lf 3424615) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 3288719375) (lf 666609718650896396) (lf 3288719375) (lf 3288719375)) (node (lf 114912455614601) (lf 120955406614536) (lf 114912455614601) (lf 114912455614601)) (lf 16175194289)) (node (node (lf 12416393365) (lf 17047249022) (lf 12416393365) (lf 12416393365)) (node (lf 11363716799950764785684) (lf 891794098066341908) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 1080987069898653896) (lf 7231790287708884205582) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 16980599003)) (node (node (lf 121506572181645) (lf 109963242962996) (lf 121506572181645) (lf 121506572181645)) (node (lf 33539064504349) (lf 882808885621522483) (lf 33539064504349) (lf 33539064504349)) (node (lf 68725987057755) (lf 7674638249566820237332) (lf 68725987057755) (lf 68725987057755)) (lf 3195149))) (node (node (node (lf 13355835527) (lf 3342661) (lf 13355835527) (lf 13355835527)) (node (lf 15503515811) (lf 837765196256067630) (lf 15503515811) (lf 15503515811)) (node (lf 12953526433) (lf 5682263782215928414216) (lf 12953526433) (lf 12953526433)) (node (lf 16174882985) (lf 8117450194722365145136) (lf 16174882985) (lf 16174882985))) (node (node (lf 83418980840616371454885892) (lf 3506545) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 131404458762415) (lf 891789696731340812) (lf 131404458762415) (lf 131404458762415)) (node (lf 181425459019842) (lf 6936642381429482881036) (lf 181425459019842) (lf 181425459019842)) (lf 2007219)) (node (node (lf 102815008792731) (lf 102264782405656) (lf 102815008792731) (lf 102815008792731)) (node (lf 2023609) (lf 882790197346467866) (lf 2023609) (lf 2023609)) (node (lf 12544308438262509879316) (lf 7231844330904412749838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 16980598973)) (node (node (lf 10551816850933027094542) (lf 131955623329876) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 139101174472891) (lf 990899678147739716) (lf 139101174472891) (lf 139101174472891)) (node (lf 139103053652125) (lf 8781541973183208931348) (lf 139103053652125) (lf 139103053652125)) (lf 3277077)))) (node (node (node (node (lf 1106053) (lf 3408169) (lf 1106053) (lf 1106053)) (node (lf 53328528777241) (lf 6641584557038233780252) (lf 53328528777241) (lf 53328528777241)) (node (lf 1564735) (lf 1071965570952183878) (lf 1564735) (lf 1564735)) (node (lf 1843361) (lf 7305757414586021543962) (lf 1843361) (lf 1843361))) (node (node (lf 1171595) (lf 3391829) (lf 1171595) (lf 1171595)) (node (lf 1515689) (lf 806229004821676040) (lf 1515689) (lf 1515689)) (node (lf 7822338331541218279556) (lf 7231844327605877866504) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 69826572574823) (lf 114361826410556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5838675991) (lf 3539325) (lf 5838675991) (lf 5838675991)) (node (lf 91882494649641645491191848) (lf 806232303759261710) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 990906280989720716) (lf 87970325725196) (lf 990906280989720716) (lf 990906280989720716)) (lf 7852433461)) (node (node (lf 18143888187405) (lf 95668786282536) (lf 18143888187405) (lf 18143888187405)) (node (lf 8120639513) (lf 1112496870838009888) (lf 8120639513) (lf 8120639513)) (node (lf 15101255893) (lf 7674737325460087685134) (lf 15101255893) (lf 15101255893)) (lf 17114734785))) (node (node (node (lf 4630618117) (lf 3375413) (lf 4630618117) (lf 4630618117)) (node (lf 1008911880453062808) (lf 6420241649148895789096) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 17114325179) (lf 1071977669606621276) (lf 17114325179) (lf 17114325179)) (node (lf 15369789637) (lf 7231916398394055458848) (lf 15369789637) (lf 15369789637))) (node (node (lf 1216014783430647814) (lf 3342685) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 368653) (lf 990866690986631176) (lf 368653) (lf 368653)) (node (lf 1646665) (lf 8781496930589865377800) (lf 1646665) (lf 1646665)) (node (lf 8855513644349823500462) (lf 8781587036667273412678) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143619751945) (lf 13087801408) (lf 18143619751945) (lf 18143619751945)) (node (lf 417827) (lf 12013649934) (lf 417827) (lf 417827)) (node (lf 62128917192783) (lf 7674737324360576057356) (lf 62128917192783) (lf 62128917192783)) (lf 206716307161204)) (node (node (lf 103914386186389) (lf 139649520484396) (lf 103914386186389) (lf 103914386186389)) (node (lf 138001394393243) (lf 882803945067020336) (lf 138001394393243) (lf 138001394393243)) (node (lf 8255152219) (lf 84672327663636) (lf 8255152219) (lf 8255152219)) (lf 3293443))) (node (node (node (lf 4764803079) (lf 3309885) (lf 4764803079) (lf 4764803079)) (node (lf 1026915284316078212) (lf 8855337967672552390696) (lf 1026915284316078212) (lf 1026915284316078212)) (node (lf 106115691421857) (lf 8781280757807751200776) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503777959) (lf 8117459193125526880288) (lf 15503777959) (lf 15503777959))) (node (node (lf 10403111059) (lf 3195245) (lf 10403111059) (lf 10403111059)) (node (lf 61026184060943) (lf 720652909616037900) (lf 61026184060943) (lf 61026184060943)) (node (lf 14027399365) (lf 5682236762817187397644) (lf 14027399365) (lf 14027399365)) (lf 1974481)) (node (node (lf 12416393353) (lf 878300893853155356) (lf 12416393353) (lf 12416393353)) (node (lf 12685058197) (lf 990890334245060628) (lf 12685058197) (lf 12685058197)) (node (lf 6107619411) (lf 81373390077966) (lf 6107619411) (lf 6107619411)) (lf 17114816699)) (node (node (lf 8117288054694580748428) (lf 138550545711156) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 35738221977629) (lf 1112497972228702268) (lf 35738221977629) (lf 35738221977629)) (node (lf 68725718605853) (lf 7231970434992514236436) (lf 68725718605853) (lf 68725718605853)) (lf 3326221))) (node (node (node (lf 1122313) (lf 3342663) (lf 1122313) (lf 1122313)) (node (lf 8486285992611741450374) (lf 8855446071655795523656) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 581699) (lf 7231790284410349322248) (lf 581699) (lf 581699)) (node (lf 126459139653800) (lf 8117459201921619902512) (lf 126459139653800) (lf 126459139653800))) (node (node (lf 99516339626131) (lf 3473779) (lf 99516339626131) (lf 99516339626131)) (node (lf 855780697969049742) (lf 936847138179645452) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 1925325) (lf 8117234002149041668108) (lf 1925325) (lf 1925325)) (lf 2056403)) (node (node (lf 6862900449933387776138) (lf 138548666662936) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1564839) (lf 936847139119169562) (lf 1564839) (lf 1564839)) (node (lf 121510330785941) (lf 87970459942926) (lf 121510330785941) (lf 121510330785941)) (lf 16980353213)) (node (node (lf 88521357582479) (lf 15301804132) (lf 88521357582479) (lf 88521357582479)) (node (lf 139100906021021) (lf 16577495108) (lf 139100906021021) (lf 139100906021021)) (node (lf 9298167940976811278492) (lf 120956211920916) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 3490073)))) (node (node (node (node (lf 1204359) (lf 3522857) (lf 1204359) (lf 1204359)) (node (lf 10625756950164884652056) (lf 6420241642551826022428) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 8523358271) (lf 13959299123) (lf 8523358271) (lf 8523358271)) (node (lf 6913024035) (lf 7674728324857902694426) (lf 6913024035) (lf 6913024035))) (node (node (lf 147337511018500) (lf 3359063) (lf 147337511018500) (lf 147337511018500)) (node (lf 12416524425) (lf 806241099449761800) (lf 12416524425) (lf 12416524425)) (node (lf 1630279) (lf 87970057289736) (lf 1630279) (lf 1630279)) (node (lf 13503584177088541540430) (lf 7674737355146901635140) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 10671562903) (lf 3539327) (lf 10671562903) (lf 10671562903)) (node (lf 106114751783085) (lf 846775145766289422) (lf 106114751783085) (lf 106114751783085)) (node (lf 5436465167) (lf 8117360102938608271372) (lf 5436465167) (lf 5436465167)) (lf 16443547861)) (node (node (lf 51129505521677) (lf 11275272232) (lf 51129505521677) (lf 51129505521677)) (node (lf 12953526441) (lf 936847139521822752) (lf 12953526441) (lf 12953526441)) (node (lf 14430052505) (lf 8117504219226196017166) (lf 14430052505) (lf 14430052505)) (lf 16980385985))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 1368227) (lf 9297942731852075089960) (lf 1368227) (lf 1368227)) (node (lf 1581121) (lf 16577839214) (lf 1581121) (lf 1581121)) (node (lf 16443547845) (lf 8781442900588476366880) (lf 16443547845) (lf 16443547845))) (node (node (lf 783713206178758790) (lf 3490145) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 12685025453) (lf 9127223304) (lf 12685025453) (lf 12685025453)) (node (lf 44535120437257) (lf 8781532959386884407304) (lf 44535120437257) (lf 44535120437257)) (node (lf 1974385) (lf 120960238452816) (lf 1974385) (lf 1974385))) (node (node (lf 10330428900450345598996) (lf 15033524320) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1466531) (lf 806229005626982420) (lf 1466531) (lf 1466531)) (node (lf 1513271052884099144) (lf 8117504218126684389388) (lf 1513271052884099144) (lf 1513271052884099144)) (lf 8523849851)) (node (node (lf 121508719730843) (lf 109962840309806) (lf 121508719730843) (lf 121508719730843)) (node (lf 1126003273486450842) (lf 936845487502917680) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 12765696388745191374874) (lf 7231844334202947633172) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3547567))) (node (node (node (lf 4764917767) (lf 3440961) (lf 4764917767) (lf 4764917767)) (node (lf 3154452519) (lf 1144006672785539112) (lf 3154452519) (lf 3154452519)) (node (lf 12953575585) (lf 6493893499862860808200) (lf 12953575585) (lf 12953575585)) (node (lf 15504023753) (lf 114359947362336) (lf 15504023753) (lf 15504023753))) (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 806241099718197260) (lf 7449600047) (lf 7449600047)) (node (lf 13490495625) (lf 7231763265011608305676) (lf 13490495625) (lf 13490495625)) (lf 974965)) (node (node (lf 50029859676187) (lf 107214464286772) (lf 50029859676187) (lf 50029859676187)) (node (lf 466983) (lf 1071955127537877012) (lf 466983) (lf 466983)) (node (lf 8043744303020015894674) (lf 7231817309306648477710) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2072701)) (node (node (lf 1302559) (lf 131954281152576) (lf 1302559) (lf 1302559)) (node (lf 68723570810909) (lf 1112510066856788028) (lf 68723570810909) (lf 68723570810909)) (node (lf 68725718556701) (lf 8781496937186935144468) (lf 68725718556701) (lf 68725718556701)) (lf 3260687))) (node (node (node (lf 9740061028098481635332) (lf 3162443) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 1333096279248805926) (lf 114361222750288) (lf 1333096279248805926) (lf 1333096279248805926)) (node (lf 1630403) (lf 81372987424776) (lf 1630403) (lf 1630403)) (node (lf 16846282987) (lf 114361021104176) (lf 16846282987) (lf 16846282987))) (node (node (lf 117108257235077) (lf 3375481) (lf 117108257235077) (lf 117108257235077)) (node (lf 8781505959783715618958) (lf 12013633548) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1925327) (lf 6936669403027247153164) (lf 1925327) (lf 1925327)) (lf 1728691)) (node (node (lf 8043618172539877081226) (lf 102265050841116) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2023591) (lf 1112510064575086618) (lf 2023591) (lf 2023591)) (node (lf 16443416773) (lf 8117360104038119899150) (lf 16443416773) (lf 16443416773)) (lf 14093884496544902529086)) (node (node (lf 7010483411371519295630) (lf 139654083887216) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 106115557073053) (lf 936857586157355078) (lf 106115557073053) (lf 106115557073053)) (node (lf 53332555735073) (lf 7231844337501482516506) (lf 53332555735073) (lf 53332555735073)) (lf 3244315))))))
set_option maxRecDepth 524288 in
private def p37703 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x282802cfff1d29400e28a8097039202a2800ce431fff0ae43474ffd805e027a7fdc4f709e2194c36786b69ff3072c11b4ff7868609627fac02f01053fc67f38d109fdf0adc050480191ca20027f5c0a10f9a3c6e48687fb03df0eac0b5411982d605b408c8f1b03dd3e2e020808e9de71dbc3ba8700967309cc17c453791aa237448688b90ff61f547c545359fc6027a258c51b0a6e147428f84eb0bfa3bcc28985110a6a12c400f80171fd61314034807300de01c46358da519ca2cdc59c8da9005e117c7f78ff1030206946ab81491fe716040834ff189e602743ea87d71172216c46e88b70d161794315856109353fbe2fe8fec9fd714442898c131b363af475c8c0f1a7601b403582b71fd6117c05087d5117223747f6868e8963144428985fd09623af475c8d3b056e3fac05087d511723f9c46e8e950d1e11a47f6c75f1fd13f9e3b48fe69fd706040d281931bda38a40a4858101a6012c0834fe98d961eb27f3c2bd03521a3c7efcedd014112c628885130bfa13cc27884c5095e16442c98fdf0ac2166c2c0857f1fae12c2237cfbd1169117e22f846f070113e627984f91fcb0d0419f802a9fc73b7434744b189e613c425787350962351c7628c3d1bf600d40d2809d0fae216c45b85e50ebe1da474e84690f4e1eb432b86510cca1c043c383811fc30d441d24fdf89e613c426284af0e6a12c47ef8da90cae17f42d88c3d09f213c40aa8fc501813f7e2788fd69fbb3f1476945358a3614dc29a851d0a3e13cc2788fdd0bfe39647338d77098a01bc7ed84b09fbb14442788ec51d7236940378fd69fb73c4c35589e89fb305440454fd78ca6131c78c4ef38a36147428f8d931d623a8c278806f09e613447794fd5825e086c047827906393f4e3af868e9fa31eb435687a69f9f22e44194fcd912a22dc29e84eb0bc13e0e01b8f829f970a7c0a5808e9f93012c2888587092d3f1e01a819701393f160fb81f907013f0e13082489f8317fc2a14fbf806a028c76e868c9f7b22e446e4fbb8a2602ba7dcc04d09350ee619e83f106b60ee4024824501a600aa7dbc04109ba126a7dac73f0e561a6c3bf4fb3867603ec1ce835a9f3f0cf47cf4fb18da2152a7d7c6170f591f6604087d9121a1f0a7d6c7d710b6222644484ee9f57219c4464fa9806e3e9e04f8fa58a7a3e8e3eb885b11293e8630585f69f3f10d41dc4f9d89c2151a7cdc09f0fa2020c3e3c8fd0f8d3d8e7b189189f331a3c7cbc7db1f2b243c46b4f938532094a1d9c33507653e4648d89189f1f032c0b44f8d9efe027a7c5c09d000605a27c4c7db10cf243c4334f878af2125a7c2c6cd0a893e0e04e8f81891a3dfe3eb885b10dd3df643a88fd0fb9245e77380b490c3218443189169ef7241441d434b81c60d2a425c91b10951cee394873a9ef3047444f432186420bea7aacf5506953dde0a9808a9eaf0ccc3858f569eeb054c1184f738ae21c027abc72907163d5a7b8c14902093dbe21d86b69edb04042f9489f8e521c2407c87391ec6227a7b5c27f1df30d9477c88149e370d9478d8808907f069c68347bf8f7e20fa1a5c33306953da648a88969ecf063c6ff4f6586760ff41cc871d06b53d8e48d88fe9ec31ca47b0481b91da206a7b0c8ff0e713d7e42f8903920a240a7aec81b11da241a7adc33b07320d6a7acc3950e520ccc3858f578e720d247aacf4d120108162be810c840308041bc82049ea736b40c98dda9ea30eac7024f4f8f7e2182478c8a511a323b446847f5922a1fd23e0c7c111e21b9a7a6c915107121063e0884106c93d2e42f8819920a2062465c91b11953d2609f83651df21fca77fceff01f13d1e37c83809e8b139c7a1c153011d1fde25c8aa88f7b1ef43fb4f41867a1cc43ab87009e7f05340474f3d89ce023279dc8cb12361fca79cc8cb1236205279bc2b70d1d0dde48d889e85fb314462684b9189d0bee17d837705f93cd62468f3501d109de11f82769e6b21ac3f7c8e50fdd3cce2e281789e6307d40f8817d067a0eec37883809437286c52183cf14913cbe19e8751077d3cb619e83b89e571c6c3bd4f29883611441b28ef910b93c9e0228eda9e4b0704791c095008602a2790c7890f553c7e236845d07013c7646c886991fa21a2768c5150086073c054482d808e3b42173c2e706ca20b478dc90510893c6623f84b09e2f0254023851301553c5616080aa9e27025c0614f1186321f3c48788309e1f025c06080c3011a022c09584391dab0e8c76a4edb812a3b6a786c90d10411ed604f87d10f6a21a42474f0b8fa63c2647288b28f731ee44144823921e208a783c2d7016d3b7e76f88229e0b14a436685489e070b441514f018b1e3bfe37388a11dfb24544794871921a21c277dc6c30d193be648d88409def0b2435f83289deb0a440464ef38ca612c2778c137043d3bbe410890d0f993bb602e80b69dd70a640464ee98a521522773c7cd1dcb24343ec4ee3921a1fea770c7fd1dbf243c3ed4edd91ba22e43ea4edb8a1e02aa76cc52b0185153e27b84ff0a8d15362a684f10a9d3b5e2ec870f0ed522fe46088be81f3154c2c740f381e603e40154ed58e6609b41c04ed38a62031a768c51309313b3e20e821308a13b3639886b11d9709cc32d4ec98b2a048c2d8428b85360a2c1c04ec7870a0f1422542498c361922121c243049200aa39bc7290e6d) (ReplayFast.packedGroup 6 0x228a83bc26905f141d600f817f20e70cf41dd50718dae151282bd0571d6941be09b8f8f043a1fec486880ca0af0f9482b90618ed23ae282ec6cb0f45415e28f905720ba366c82fc0452005417682b851505620f943af8e5920ba077c82f9060a0d3018c01d808ca0bf111c28f8d9b0a2a061c82f8f8f0ff62434417880d063a087413c812f026e41a4662505d9cb214543af905d20c338a40de85c50c1217da82ec51f1b3614543af905d20bf37b40e7860920c1204e42d8812a0bb061c28c900b198a111c04a84eb019604dc018905f11fa1fb4073834307a205b43fd8045121a2354417868d06360c7431582c904f2417412c505f8ffe417a836c50920d719fc33e8700a0d3018c01d8088a0cf025c0625065888e088280fd01f0756209c400816aa0c7161c2fd50618afa17ea82fc4eb01960eac0b6505d8042031a82bd0572009416e22f87aca0b30f2c152505785720c0c3659050a0970b1c12b504788fa010426e8498a04322e44149020a00b3ad444bc51d1d791fd63fa889687cb0f9474a453785621a3a1f2c2b907c91366286860f0a8d0f961f2851909d6136429b850f1e4a410c8028eb91bda236c0d388e51166178c2f285fd0ad2151c26b8ea2a087143c04a81c9209114de29b8eb4a02f04bc08344d989b214dc75a9043202e0c0c16389b10da20c0c17d82cf1345405e67085351fce00dc01a8d991b1e411c6a84fdf858e28a21f2c2ad202e39640d08199030e111c0c08fdf09b20f94167904aa0ab1d441dd504d89061c021f2c0951ac235441f28d98a02f0ab47ef84d90a6e396480b868f11b6239445982cf209a143c28c84eb05a2367436684e10a8a17f430385e31b3141361678d96a02f111c18d8831121e405a7f8c13700fd3f7e15c85371fbe3fc40ce8d3a9fbf0ae426c8fdf088e405c487883106361a3c46e88b90faa02841678ce0a05f39540cc81a120ad40b60d7901da05a02a2402d01f100a1a3a429c90f10a53b6e52783c5148d20861d5901f07ce208448688509d230d5408548d988be08d2402cf0d11a9136604b853709b22364748850f205e236480e84d90a6e3a442878f251bb23b6c0ef81f31c2e3e3c15888050d1e216c46f4edb8a1e3c946ec80970a3213ac81380c11d26005c76d82ab0d1e236c47288b30bca178c2b485fd1d12136c2a348d9a03a136404b85370a3223640c0904d012e41540f98e27032a063482bceb31da237aa82ac181012e409c0608eb3003e005c0ca80a91c4e40b627a817891b3407426c8537057223640ef81f3205a41527c7c4eb1f1d41562758f1b1c4d236629b84d9203a2364816c50f0c32406e28c8f9c91b31464813900b057213ac80d8cc11d661a3c21f88d511b2236c48688fd11ca1fec3f688b30bc617f41198235038206bc0978deb1c4e032c018816d078a039a26cd01d0a6e40b46928e910576402429a8cb1005a00dc01a80631d12376426c904f828e022a816d01d205a413c0f98d3b032238a2829c2c9087e0c6a816c2b9203a413c0ef81f30d1e237481688b91a061f54050504f8572413a828c2c71361413e28c900d208734ec8048cc4a03b407474a502f8302412280ed02f012e14dc15c901d0302413c223904d034206640c090431bd63acc1f2c68f0086034c2e288db02fa23941d3885507ca0d0c102504f812e3954826c50f20930114054501d8a6e40bc15c8e59088e40740ef8eb5209a41242878097101e20c410e831b05923b6400b8063015233147148137036a37b2826d01d03be40b4802504b863620c4824c90f11ae401280dc2b9012e146480d502f8a3240bc69282bb201214d43478cb1000a2354031890d1e262084822c2c9054540be04b8537057241140c08ff1088e40bc0ce8199034233cc69c868f01a6171446d817d11ca0e9c42a83e5068601241024ff19caa34447f881a3201214d472b8dc1193200dc725904788fa13647e450458572401446e88b90faa028469d50439caa061c713500187560f9a7efd0011fbe3442820c85b0fad14de29b903f8a3e366a0f7c4eb03dd40ae0c880a0a04b15e42f94537a056077c275902503e63a548028e2911aa24343fd903f0a6e34ea81fc09709d60eac0b58195031a3ae47688deca04b3a5415885191cb2401422388d7121e20c418d82c9204a331481dc0631e25409672c900511b6239445990251d72111c28e82b111ae243c418831b059221544078c0f1d7a025c81581df0a32402469d8045207606040c381991c5237b40fe80d30b8a05f41dd8759207b1b2c3c286b8a07708741f4812f026e0d0c6f681cf0afa043a81cc8e510213c6e78d868ea06f20c418d50358592408418d9033904240c6486882ea05f06740c38d02a05b13ac78dcf1b11a914de0c885369077243c45846df908a20ec1b286df069940ae28f902b1b3540962759024a0573a5428c900d198a407404b851d0562146475e90052012235446b8d3b121a243c4108831018a0b2418d82a507920eac3658e29035e261a814c8cf120a2472813c0972006005c060501d85624072812c5ff2029408e46d8f090bc54086164901f87560a9280ec0970a323964223901ba02e243c418901986360b24062501791ae1a3a805c095201540560d085e2a02711f428980470c7a1262808c099201f034c799500d812e402e03180c0a01300bc29a5007833a)) (q (ReplayFast.packedGroup 6 0x21223fec90f0ff93ec6012810a9dab16c433d8ed50ce1188e33d86790c46196a42ac4e911be21dc348862b0cf619cc25b88549f0f11f428884df00823e1a701c47d0a16125a1f2c3e51a1a33fc0c48d2687cb0f940c2819f1c310f9672281931bf9021e043811907ca148474e8fb10a32143c7014fb18a423a747d88d28a0af1f14828c90f0f9d412627090358c1a15125efcbdb17be0e027d8c6cd05763ec2818c12f204f15842d8502388fa013424c5019807213ac27485690bca1234459c8b311ca21aa7f5c7690d1d3ec618190509c07184c7d840878232021c15c83e50a42380c08c8feb06061b44828500f80c600f404450018f120bd435c4feb9d8a3f9c6a34e038232181c7014f1b874241b40ac43bd867a10d41de4e03a102046267ec01f004605fc284842b0cfe41d25bcc1bd209123ce04a9048919f233c0ce81870342341a467c8cf0352065467e48cf9a2a064470148558c82129a38bc4eb0ed21c5a41ac33d07792016223831a82330f9428d81191d2d111631e825882330f94291851b023236821ddc1c1029208ba08cc3bb07ca146c08c8805088a07cc717905f032a3afa402c3bb02320f9428d84eb088a077c0f98e2f20be0ab475f87691e3511161dd8119012e0f9428d8519204e0304062801f002e0b2481682ad1d7e111471747ed82aa08d2300c905119d11163b4880482330eec1f2851b0232077c0f98e2f055a35040c884eb1fd504661f2851b0232111475f81a91a8111160c080971a8206440d18e2f201e37ca220c85b1069046628c900d07ca146c665811907ca146c1dd82ad08823afc6a087692011110628d88f3055a025c28c8d411842309480480a10ebe1f5445c861110660c6c16480c700da01ac365905a82330f941dd80970a360ab428c900d0c02146c6658441088a10fc28d8d41201200bc30880a10ebe0f2c3e687cf0fa2243448788fd0ff61f143f681191c5e06cc2e285f51e6608c42b080c901a604bc0748df28233146c6118c1f00ae082c29184eb023205b413d80cb00fe21546f948f38a42146c76148db8ab21c0242ac12f038a08c238bd0230d1d0eee1f2851b07763a5a36fc8f30dcd0eee1f285230a36146427583bb0dbe3afc6d08e5f0ed2068415c84470d1e235c46d890f11ca203c418885511660fa41f385e50686158480081df0e2e20e45bc8df28e2f146c29187171b4140062b08447012a0eac18d831d1c5e0b2413c8839018e37cc00b802104b215a47c0c63d1d5121461d5816b89d605aa413c3e710aa2144472890d104e1fec79ac16d001e0a9a5bcc0e3043920e602181b501a6043238bc44707d21c5c1f3851b0a320c6c18e821d0592038c81d88392002322a41cc3870842097c1998135069a20e448a884306ca0eac5bc4a338c8219ca392c02104ad1b7e1dd83e50a36180675f8fe71a810eee30483ba8bd3061c682416b87ce05ac771885087770f94291851b0bd228cc6d0809505721a3c46d88e510aa235c4878831101e146c6108e5f0e4a1db43008181030e06647178df30b8a034c0be8f33086a0eea300c4470b9614641f383e91e6a077c60f831b063a087411082c904be10841c3903b199604dc09a86df0c02241445e4f35888e025480c4a33857217a434788dd11721f541f287a98a3635048038e5e8bd30f94291851b1b4217a43af83e50e4b146c28a8e5f2062111c6128c210a423b0c04a82b90a323cd40ef87251d52415c2e28e2f206a40ec665906f1be6073c83147258a36397c79a81df0a2a40c422385211d860ae418185190e4a141c2e28e2f206a40ec665906f1be6073c36586b90f12080c1b6847314651c9628a851b0bee1c940e781bd199637cc3d48e2e9e6b146c28a8447184a30842908ec3012a0ae428c8f811d523cd482b4f818a36145481882b91f0140c60c081870bee17147174f818a3614648058ccb088e02543928f358b8a38bc81a80c48e4b145428d85f70be2073c0de85611be638bc06587248f531464805903b03be0b247c7831b20621fea392c03909d204dc25d8f348bd30f94291851b1b420f9484587670ec61d7c15c85210a36146404b8ec31a82397c223819d200e1f543e788b9121e20cc407831b0592419c0ef82210d96146c6a08833063a09e418d82c911ba1a346128c210a423b0c28c87251d5217a482b47258c56148428d8ec30c5a42242e583030a3213a47c08f830a0e170c3d486b70f121c92845c5230a36368428884f70ece1d8c3af82b90b96148428d83030a3213a47618d411d52397c01b8447033a027c3ea87cf1172243c36588dd1066203c34687a906360c74315862d0f0a1e24164827920ce1adc0ef82210e4a3e0c844c4b70cf51c963658c251846307c2b08601117a241439288f50aa21b9a043c613010d421e121808887cb0f9474a505391ae243c44647a98f52414c35c506185920c6a80dc51120ad3f7e3e287eb921e1faa043c50f20350216043800101090f961f28fdf20c14216270854ca10701ac82d506d86f211ca82bc47d20da17c27c0c03709d217dc2f881810ac23e040514fdfa0ae181c84090568bd3171418188dd0d1a18ac84185e91fbd420e23e85fb093a012c0ea47258c9e1eb4239836707321c9438050818a1a406a836c5850aea41b283fc8fd0fd941f6065816ca0f7240c45e50798ff6243443248a3920a) (q (ReplayFast.packedGroup 6 0x243447046e791f61b9a443c8f90dcd221647a86e6910723dc3734621918618822dfc8ad0b7d220645585be89df2214277487f910613ba423c88109dd211644384ee908721fc2774365908e0d923f3c84506c91f964218364819f1f9c06747b18fca033a00ac7b100291eee3dd80148f6f1edc00a47b38f6600523d7c7af002940860d780a909ea05e2776c5231dd9407e02084989f6f11f47db4fbb812a3eea7dac4271f693ee623e8fb89e670264799417b813205ea0bbc09902ed05f604c817c82ff02640bf44b588fe12d2256c47f095902fe04b80be9da7025c76940c7812e031a1e0c33d07811e36398878c82f302640bc455f8902157a056c095015902be04a80ae814f0254053449788fa125a1adc33b06b53b2e3998eca8cb71ccc32d44b388fe12ca257c47f095d18a62418628892b11f424a449d88fa127224dc47d0935126623e84988183025c0604ed9812e3b62055c095015502a604a80a88b2b1cd42ca458588fa161205ec53101793f2623e8fc8a03b14ac8064ed1812a3b42416c47d1059406e2b085f29e730d540824efd90ce1f1276ac6510e0118fe36c87aa8b0b013428885850c7e1272700c60b16f1209e2e1882699fb1f3c3ed4b798a2240924cdc4f109fa17ca4cac2e904ed26063af85f488b7025c0f98f330466007c06b845b08d602fc4b8c2e90701239e45c88e6923318cc31c870091cb0adc7df48dd8a620bc435b47cf921e1f3a46bc4e7012522de02e84770f8a1f6c4398081010602d405b84a3022e109412f88328f9f1f3c42a48b18f8a1f6c04080b5025e077c117485180ca214242ac2b7013d2146033838090673fd4040882187263daa408c75f0b6617c2407cf3904fd1fee78e868c8faf025428a81c9007602a2237c4b9006e11bc29f465f805e197a3e5c0810f53216c3e5465f88de0efa274c58d025e16a2237c88d20a202721dfc4bd0a7d024e0a9829d0123024400b809284bb11f42888579009a125a12ac50d2091031627587690bc5021e02b8ff480f301e40438e96814b0d943738efd1085021e363808680f3021c363900500f2029428c80bd055a308461280c503be07cc7e28e2f04aa417c75f819510660c2c275901e84ab146435f8c21077e38bc15683031a820b1c0c88255106503166128c210a3202f415680970d7e031406082c905ea007c00b806b08be0e0412e905f205a3afc71783bf032a20841d58313052e266a12ecc2106060b1c4da89a920aa095618989a7132a0f141cd89a483df0a5c1c040c384ba006c12a40a580f2021c36390050a321d7c2748611017a1afc6108c25014a07dc82d40bd812e01b417980c2814b025c06280c105e6420a03cc0870d8e401415686bf0a3207bc27490751842309472f8ebf088e068403c80a503be20cc0fe81fb017a3c4c81d806d199611bc1c040bd83f607f40ef8c2518420bcc05e83810cbe11bc665465f80760a7c044808d029612dc26f8df320323aa2237cc2100ae20446f98043036a034c0a7898107320412052cebf0342111c6128c21055a025c28c80c501821fec80582f305ea007c00b806b19960e0480e8ebf0042005c00f8c210a3206d46f981370f520e641d0839f12da25dc05287930f3e33f412c846f0a0e197c35947a993c225c482a83a3073a05fc12c85c9062b1c643bd40799cbe068422382ad060613ac3d487d70f9e0c5442d890f03be22dc40785e30bca08742fe8561025e0b1c4d4842f08e616c42d5839f09ce16344ca8ccb00f22152408c4eb026e00c410e880f1022243c47288d711621f2434885e30bca020431585fd0ac212dc76a483390a238ba414c1fb070113a63b48ebe83df021c3639005055a025c41481df03de420472f88331cbe111c1568695060635043d4819d0faa22e442b83e7074e0b1c4da89a90f2624620f7c82903be021c3639005055a025c2748e5f0d0607bc419ced10a2a37cc4198b791c5d20ce0cc84470a3241bc7c79021199507be3af81df03dd13a63af882903be021c36382ad012e395434184e91da214548178deb10662de47134833888e14648378f8f20423302274ce55088e300c5ff81df200a0c0c28c84e91a6e401c0ce87d70f9e216c487886f101e0874832812f0bfa41747f4878908e60db410185c52036409c74f4829810e1b1c15680970a32030400f88292102397c22387fb062a06f479948298a32025c060806b00c6005c04386c7200a031417a82f305920ab435f90811842309472f8ccb0702111c4148ed10a2a02a46f981bd026e38bc1df83ab13b20e844b7482986061ea416387d5135222e41cc88291c022692413c5c10e011fee2758e2f030e0eac41343159cbe111c15683030a3235043d49067033a1f5416488b9058e2374419882910ae0a8c348831507d208e43158279068609520f7ce5f088e309461082ad012e14642748d410f5206743eb87cd0f9e216c486890f10de1fec407821d20ca04bc2fe81ef1c5e171480d8ea9204f00dc3da8493096e409a1dfcf2d077e19fc8005081810e41d63638eb4a00b40142908ec2a0db139c045446f89d616c433d85610c5617942378690a0c70a7c1c04e0187a20a922f4ce01033a17a2700cd13032238024dbc2a512371ee4401491992f626dc4d385ed0e56108c3c189ab123226cc48d870911fe1cda810c803204240ea424c36510c6) (ReplayFast.packedGroup 6 0x21bc3f787a9236b46d407451b18072015c25d91b0a36f13443db51b5801202028d9c6bf0cf546c67eb8efd222d46be21a817ca22f00e488b50d980c6132429790d8a35b077c10f51ab8d46239c3f0516580a245928d4c03100a23f5c3e287c30ffa3b948b251a783c6422a8d2c579098a125a8d1c0470a2615e48d0c4db092d467e26a87b6a0c70a34831519d82ae05141c04971818225c4789519b873a0d6a8ccc2f305ea0e024b8c43912e1465e01f80631de946560dc919381a605f28c8c1fd0eb314240be875920e5463e24b84990c66440a8c6c63d1f71462e30485b0a3130da410151878c1217c2895c19722563f5a748c14f1d21461617a9066a30714c4060518180d601b41c0482983fa20a28bfc5bb0b7a45f62b7917b9136221a8bcc26122ef203c47051758aa6163c2b78f69114145ce2c08496a1d716e40f190eb02d145c60108258a2df0e9c11c916c8283053c0a08380a2db0adc1538eef014145ae09e884911511f7e81c87de9e7f00f479f5049837241228b4c03f0115459e0398380a2cb078c7c780b4a2c7032c074516181a600f42be814d020d457e02e852303c60614773c0b51dce02728aec58d0952456e3208676a2b317e40be9157886a23028aac051010145368a6809c9faf04dc04047b78a5a3f5a1d8c03b01510ebe3dc87b6814b0ebc1d880a4a2a73dfc85447ffa0fe1ffa892c037224941b601f906ca2a304143918106a29f14c405e8fc5201942462989090a29b3dfc247514b894a0b248a4c6410d6d4496892809ea28f18ac2475145851619e28a1c27901053fce0258ff2a28309043288628a27f009412b513d852619ea087c4a51efa3bb2084c10f0032042289dcffd20ae3fd289cc7db226f414489ac2af013d44ce037852f1f3a3c4c1748fc508d6055411b513183e6031a897c5c70e0144b683a82f1017a07e40fb8fc5051611ac19650b583e642d2893c641094910ce21988c090ef449c04e47cb8f9621da895d057013944a60d285691f05449e3e887c70101449676487cca24714c480551218ad203a288fcee71dd9447626e808aa237018c26f8f769e2b1f543e687b91dca3c5288cc00b016d445e2b4848ca22b3b1c3ed90510141444e30b87578f5a1eac3a5878c886f10dc3ab878ca223230c441436591a20d92887c2c90631443677782a2a21703040358380a213160424e510789b6126285dc5252175441640084eea20715cc2bf8700a20316e40b650ff90de410404e50fd90e2219286ec0410b02437287dc0470a26131c87cc63d093143de00580b2a1eb010c08650f3808a0b0405350f18c2e16c23adc0cb031e05a21dec75b077943be0928129005543b677280b4a1d720043ef80b4a1d33b7c15150e78e3e162a872c01f0115438e32984aca1c321942dc8842a1bf02f4060906700d60bd43f6c3810c2e117c3f650dd89ba125a86dc0690055436624b808b21af166c25750d585620b3c86987db016d434e41182cf108e004c15150d18f762222867cefd091d433627880a8a197054c04850c990862352863c2a3218b20ac44450c388e2430636c82c105260cba85fc513008e02a285ec471046542ee0288f06a103090484050b98c2e16ba85bc6df119942d60d69096a16713f43ad906705da41ca858c52f00de0b2406350af847e00aa856c4710da60cb2855c1a5006a028a854c5690925429e7a786e6a14b3e5442385d70d1d428e47386a2a13f3b8c2dc909f02d1428677185b902da427e0088842a0fb16e483e509b807e426a84ec6410efa1a7a84dc291011142661d382a6a12f034c0bc5095805e0272849c5110096161c24e509185e23c4a847c28b0659423629686530d6d422e02880b4a1130aec7fe5083856e3ff2840c6350c9e18a283ac2f120df14c4833505b80a202da430c8610ed54156297806f018d41260698106a07b16cc423502f813e000405b502d859e0a92813c757086e41ca812c2d71dd9401600480b4a00300940824fdd85ae1a927edc4d11e313f5e3298f189f8701bc43140bb801602ea7cec52f00de0302798c0510f9a3b9405b4f15816e3c3e00582a29d933b94763c2cf1dd9245645c876a92270b3c05b4833805e20ca487c0991e61243604b8fdc920b14c47ed48fd80c63c3a47dc18320dd1ed601b87b491f31cd4764465f8a36197a1dfc51b077d23de298900091eb184c7ce48ed8cfe40f2470c72d1f85232604a8f1484931cb4124464b8e5a192a326c72d0c99191e39686468c931cb4324448d88ea1232248c4750921124e23a8492891711d4245448f88ea123a2c7c72f0b1d03e639780f88e731ca439c47818e561e023c1c72b0f051dfe395877e895311dc25444a188ee1282253c477094d129623b84a4869f0ccc1a7434986660d221a6c3330699128e23b84a2918f106476348c1867a415244bd005110b146c44b48638a5a3f5a067c863019d207e431881e9017218c40547f990c61fe242dc90511091f9e48287e68f77216c3dd485990b62162415c85b10551fc642d87f08fc7216c3f14847921e211a00ac90f002916fe46085be914f2304453489b9182226a43dc8c110f5201e4608806918723b446446df922a1b7a440c91511011ec648a87b09173245448948ad922a231a310c8b90c41215e45c88568f6723f43d9487591fa21d2421c90d10851ebe48687ae9157)))) (q (q (ReplayFast.packedGroup 6 0x169a98ec0570976020298dc29301854c66012801b02153ec60248fb104b5498e13f8f5d0e710d361a68f4d24c54c5e2a9856ea4c72404931531583fa41ca7d2cfa501394c4e037852f095d438e29690e2892b131424a5311897e14f2987c01722e14c36268867aa6171474362853ea613182c93353078092042c0128258a60b148c94a498592d625f40718984a607147c29e53018a22125297fc515039202b2535c1d10211299e384873881ff14540e980ae81eb03fc07a802a94472464026849c840b0cec1a08204879f0cec51183cf14ce0f4c5104a6580de3f6a1e7ca2307a20f3c5164a23867a0cec5358a6507be288a973c33d06764b9a97ec7730f594bee8678080a5f3047c10452f78066433c97ac4bf00660202979c037013d4bc628f80b68fb301443ec80b6a5df014402b8b26a5db1b2c33d50f586760d0487a52eb83964ba63bb85f4a5cf072c2348777081d4b960c085f4a5c7222c29f52e1a0a2223429f52dfa0f205a296ed19f1d29453601b914ca5b7049c01552d9807e096296bc50709fa1ccc39886bc8167014405948bb9f2222ea794c30704be3ca296ac51f01714b4e28f853ea5a300e424652cf8a7e00e493f4a279452289c3418a2ca59b1c2c8df52cb89ce16ba964c0371f1a1232963c51b0a7d4b1639987310d654b0e0288082a58301c478c52bf809204123dac4750f694af6363924ea3ef0c6c08c8fcf23ed03460248109020e0cec06852bb90a2023a95cc595095712ac2d84f858a523e1295bc56125614ad628e8842a5671b1c2a0491780a2245a958c5430d1a12dc315849aa55f0fc40be52ad85761b0c34752ab8076022a954c1a525124a9e78585e0a54b4a2c25c92a3911a219c88b45fb80ba12922fac5f509ea17ea950c43905f143de15882cf063620c441788231dca43dc8e451a9830646a294fc1850576028290ac03724294a76045808d04d2467294dc52b0a8d4a660e982c301593f8e7f180a2a52f06cc799529580ba128a47ec041099223f286cc04121b14a4e83e80ef07a217923adc5b90eb54a4630b8469046d22ce24688b30bc14a3e7d18540a51b00bc028905b016a3fd40408425022a0c1412f8832a51712e48ff435386a604124c0c037013e414444687d110d213d424685430ac217f44c08534a51300d40d2809ca50f015c251528588ea4a0e2dc9281908e223293fcfab091949f601b809c9f5b11d401b81a51f5a02728b2c1370306032c07487e91dca3b8c8b250cd8076433481d527b8a623c4a93cc81b110549de298903aa4eb098414152738e0e1cda3a7cf4b08a11d363a6874f0a1149c6213877ea4df0bd40fc9066a4db0b44152526b897214f2934c47d0a221422933c515039217ca932c475097e1ed2931c70b0e7120d621588348bbf1c3c2ef876aa4c301bc2978f12a4bf1cfc3bf434b8e1e0e3c1ec834aa4bb01a4257859d0115496e20f844ca4b31074226440988123eca92bc3910e7249567af844ca4a7185c2d552518d8e0efa927c51f0a7e481405b51798fa241444349179091d482e8fc83bea2ef3a5c90591771969493621e878ca2ef49148bb524b826a492647088d3114e03e291bc117027e48dc3f9524790e21f1c2b35245919239a2921c5f30bf616cc3af92419086235434748c9808a232291fc60111461b9632486e50b1d48f611d8267054548ee16080aea47309fc40a923786ee03e2907d20f04ad45e602b87c510e6020404184a5072645e291ac7c7202d48ce85b88e08acf015c2b351ef903620f28d7d1af212d45de8f791771d2948c62e6848ca25b1b3c8965177896e45dc694522f827e3cec470517780ae00cc15b809f0f9a1f4482888710f8e2234252808101060efc1c986c122ed116e0d9845aa45b206c13f522b8c5648a632082790ce5489e2e285f2a2ef098423a82b722ee1ed2912c5070be5488e342848ea44301ac78f521f8e723d7c225521d8086073c0574fd780623f5a90dc1b5212d486690b8fa323fd485e0179215833e0272909d1fd0a7948460aa8143070143b687687c2a133208c82882b7108e027c2d98005213205f20b0c82320a20adc42380a1013e058400282a6a41f08e400a520d8f661f42905c4db1d1903b67fb80eca41311c411b520788e20cba902c7e31129480e4458ee5211548060f180b4a3ff17fc29e51fd8f5222528fdc057225700bc89551f990ea223a8fbc8930a7d47d6017868d1dba027a8f9cfa3013d47c62dc8846a3df146c74a51ed806a027a8f5cee5105d3f2e095802b02fa09bc21a8fcb070147a61678ee51e1a3c1c8f3c00b2391479600f808ea3c70db41b48206a3c300cc29184bb21163e267c4848e96f316945bc40d181a20e028efd0a3108947763a88834a3b718ac41640f7805603dc12d42e788420b9a8ecc521108d43f687e848ea3af010c2899172a1930ac4864868ca3ab017429180b4a3a7164c25750178066123480b80808acf16dc2da80330976128c04081170acd405e2b090168acf123424784a3094a159c30d8f00a3a3139c048517389b645ca8e7c4db1f91473680584392075472e16b80b8a3930ac4151515782fa455c0bc51c789a623f629780691e3223f4257519f80d2467a8e2c00f05453c1e2928f06a38714540de80a8a3833b948de51bf87161ce28dec2e11dd946ee1be82f8a323464479951b990d6) (q (ReplayFast.packedGroup 6 0x1ce29aac02f26a945960189164a0570af4815512988ea44a2310c47b0c41033e19c80ce8f630ce43d850a9807242a29f1c38b27c50a1e01f8286a79f107c9ef45fb8a4617ea975c61125d54a6628a9298a2e7012c8b9526f8a6249ba83ec18f20f91fee3fd848ea43b145490e53b98a2a4ee2996c3fb279d4c8e023932ca103144c99144098e3a102233ec67d2101513619a8337054d3bd6a26853e9ddf3bbc15344cf80d2133c77a544d9f56123aa25c4e70cf5512619a833705660a9a8b0c1b922c1511e08f8206a88b04bc8b454438b8a06cc2fb54418a4e40d2a1fc6c30d4550f614c809086a7053c1a94ef5807e3bd2906c339066e00dc906927c9edf3dbc35953e1807e4f827e5c4af007a11fc04c80d30b8a3f2c799537180924dc28a9c03722a64a22a1dc5812319406e9a5901b24f93e0e23a8f828f77147c23a8339066e014425f80330a7e1eec44a54398a2623227ddc0471f7550de19c8333286b04dc073501183724042a19c4c9203d50c602b92f4a5474a8c8ff542f8a3612f49a2542d8a1a181c94d542b9f5614eaa14c1b1076a07d40bb504f807a413a80ed01d25423b62a13cf7f215550968ce808ea8470aeca10d39f1f464efa7bbc0631eed507e01b91349f1f060c7c74ec99d92222a8f3c88b1dca223441182cf23ce244aa0ec17909fa0302a0dc4e1253522c602888b0a833109412f81151065505e03791b6a82b06e480b54138f8224443b5504d89024132a08c2d1137d464600c801d2321456628a81cf01a617148ac921aa81f013c80b51b5836a3f3606990168fe317fc25f80330ad204dc0cd8fcd0f521fc48da540d89b6404aa05c13722c7060c8b15409a6a20efa461c883118618c2a03c51d0d8214faa02c59709593ba636a8ee8a2ef131c8bb510980964422a01c5c5036638028d2c5112349480e28f920323fd489e432886f10d23b943d4888f016e020c184853e877b1454913417582ea0ef2a00c88d0016208c8e453ffa22e04fa94ac4bb25294ff6023857926591aee28f91fe8d6b18542a643f587ea10ca27fc6bb09fe1ad29fdc0d302ed42be23f8073215d233e3a1876a87cb233c1f241018e4604048cd53f984ce1a6412453f78e0e4fd61ca8738a7e70e5c53353f1872a1cea9f7c85f12061cea9f6c3910e754f4e21193d2a7d73e449ef53dba7b623fa104c12b04114fa608b813e906f212c41b51bf8e1646fa9f3c38d243f1c2c90f53e58e0a1ce29f1c70b06914f86148825687671d0c1d953df8e7e1e028dfcf5f237d245e28f891721294f7639f841f106e4f6e7c88780a7b33c3415253d78ed622e4480538b8a4a4e2a92bc70524ad4f563bb85f6a7a71d1c3c047b7899a1eda3f3c05900b61f9a3a7c2d9071a1d3c13f48018a4620029e8c2c906594f3e39181031eb54f3678f87a4a7973e4440a50d18f8e01fa150c2a121a14f2615b80a2a22b0abc88a487f90d221fa49fc941127e00aa810c1f3035e4084054801f09e2030294ec43925394f1e2dc83ab26f2246c93653c587460e029e1c57d0b614f0605c91eb06354efe0cf80a0a77b00fc1a8829504a54eee18c838d06354ee60e9939aa76f06f405753b58ab216529d9d13711194ec6144865704ed4ebe3bc8700a75b12dc9b753ab80de00aa791c1b51e454e8e85d82d727454ea648992e39dca4b8a3efc18d03c6111c09b87dea74f147c48953a592264e8e8f58318a73701149cd47df91f608743ef908aa743143c792539f8bfe15029cec045058a02aa9cdc2c5015d3bc60cd8ef09023032c3f587fd10a603a40b683e70ac220429c0c057097a4e029ccc6150a8d4e069c083bea7174e2c05b539780d202328e0d1c111154e561789260a727032c3f587fd10a6039c0b3820f07c54e4602c81e701694e3e0a68090a71b08cc028812f03be43b687680808e4b005c392538b8fc2239c35253898a424d12415c6a3105623a29c3c0691e314d1e2939346a70b04bc2fe8234a707147c028853f270347f4041537f897a0efc8fe80869db3018c76c537d9e2202827fcc4651ff113b6276801126f20eac40187b9054d4dee0e382c3014d4de61d5819502d94dde28a81bd07614dd606b81f102f14dce0e380a6a6e30d5c129536f80de1eda143c287047e094a9b6c62b01854dae9479288896314fc2588542a6d3147475853678082126a9b2c7691fc54d8e13093618c36192a9afc1e921154d7628e86c10a8113a63e887c70f9a21c402b8521010213a4251514b8a3a14fa79ac91d0f01200602e8ee510e2452c05b44ef856a0eac277884510021ee479a535b874e1d7c2095359888e0c729abc50f11914cee271803b0a4e497499d41698b7206240b45355833a028a9a9c2b10d8e15049a8d0530d194d3e01984bf09194d3681d91cd25394d2e01b848ca603136c2bc9300a69348f412450358a1a40d29a3c4cb0a8d4d1602b84a4a6871d7c345501b8302406a9a0c2bb0a694cfe309854ca67b184c2d8533b8a1e133c2a3533988c24cde147832ea66b4a9c05042e785ce0a9a811c4c720454cce28e8dfaa663047407c532f8a1e0ec28b3c07122cd4cb62898496a65700d404e8fa3258d489e0de9226a6531634993c12f0b554c9625f80510a3e1f343e88ee50f8e02dc05a808325ea0454212825f07263d22991c04709394c86028851f2427484c040531f91f2) (ReplayFast.packedGroup 6 0x2b46568950b2a422be2a85d5212a692f5e7e788231f2a0ac4a6c91c90632542c315823904f22f5ca9cc2c504ad54de3bd87a4aa6b2b44571949115ea146c3639467111a3e5439994d90c560a64a99c4e70ced2b46a908ad095ab052c56a4ad195a235029a6c53126992b46a908ad0aa6316e495a51bb86f246eaa97d4d90ff62354002952d9e1a4722a95c42f07fe11ca079c4f301e554a61ec8f56936f26dc0b3552784720a8aa92c8230545548e19d833f04b1548627394c6aa3f1b04743551d8a3639e2a8dc2c52a2d54662ff8e82a69b139c9a65517839a029aa8ac6bf2895544e32094aca6b30ab49ac551185960b343f2550f874e0aa2a84c4e71e7d488e005800124460a8a568cad11a41462e27381572315104621f8410a9e306dc0be4eff84ae09641ab82c695a32b4468b44a1894a128434f805f256a1d1477f4ad1a9e252c4a848ad0aa173f3c4118f952796542aa86c44723ed542e15894d923920c649dd800b04760a0c252881511964d22a84c2c90a361b1ca33888b10e222344118f950532139ca6c91c90c56002c8938676aa0b09648c2c62b29b1412e420881505052b4636394f10a36519c4468f9529b218ac568889311ce0a6427386770c8252b46a34ad586aa4afa568c0631da61b1ca78851b28ce22347ca94d90c560a6401f94b115aa542c568904a95ab0a6403184e71e7e0ac428d86c728ce222c4388893111a01dc5678acb2a092b4614c803f00c6139c047812f0a361b1ca33888d1f2a0ac4347875f29b218ac0ef8531112a204c4458871112601dca85825904ae0cec1fc91852a12087c56a818315a1542e14c803f00c6139c047812f0a361b1ca33888d1f2a0ac4347875f03be14c444a8813111621c4411889300ee08e419f823f054e46148ce8335085e2b54a84c5fd1fd12b561589505043e060c56a480585722012a12c4e72849541e98588930a3a4f2aa78d4f11a7505ce0928172aa0b219c4118f9508ea5364423868f27961d04158862d0c5e5404246800109461294a81c557216e4d22a80c74105621554a7fc6df119a22849a484a50942017c2c754f18a5e11fca4e94f109a64d32a7ec5b929f7065427754f98b72530aa7bd3d911a953c6a788d20a9eb158424554bf855a52fa858c1df216153ce012825294d70d5c53554f1a96253c4449930b233e351aa78c6c71f7a11fca4e803f09a614bc0318f19095e0ac4347875f0532195c047859d233a53bea769055085e10f43d354ed887610b43d354918a5e5242890c189006604dc0659120a9d70ae47f554c59982531466654e9890e1792a73c4bb1d695366158868ca98b14849e5c6c311ce3f3c7de82b105a21a3c35286a306320c6c9dd93cf279649d2a58d4b1298a5364a6d52418d8649024acc5f3294215c42bd8f2f0e0225643a654e58c1217d2209c2c506ae0734209440d86ae1032a71c00f01dd53860da94df808a0b1405351598afa4ee48ac54dd9d2e01e4a614ca7994e12ec73a54db9d6a52d625d8cca9e6752d4304876d0ee63dcc1de40d7823e035c79953b78a2a4edaa6cc4b7298e53146a054d7851a195433c52e9837e182497454d58b724e7ca69d2b5111553461629370944328847ab8a2a83df0a240f754cfa73e427e84f888aa99b035c0bf54c5897212fca5894c51989532e0de94c98b8a17e2a62d4c5096e531e14c9068a98b12e4a588d3aa30b018c01f808f0532018c8c282f304ef195413b518582ae46744149184a987061c27754c18a5e01bc78c8657254152fe22383ab06364f644174a6d888e0eac53654bd81a606d408354bb81a606dc95f545b858a516aa5cc1bd296f17140bd54b58a2a06f4a59c609294152c629784b700de3c6432b936f254152be9dc8cb4a5433e74950926090570b444158f02a95b0b4435154ab885e11ca0b9c43502e6080a9a6c06300764d32a54c8ab105d529ea5085f30ef2209aa52d4a129471dcc41354a18bee17d42bd8826a32b17148ca549f833a068c6e1549d812e018c01f8fe486570bb4833842f065544fe00c913ea9370cec19f825aa287013c8a18724a93306740d48e5c9e1700dc0c994991e16028aa2bc38128ae047c2d554998b72064c2f1549788ca1052a4ac06d12e1524e0378f9d03ee25c2a48c7330e6a01bc25a548fa91e06a40d28dbca91f39140d18dc4a91b06440d18c6ea9170bb40fc80bea91316e46475079a22e41e43ad54878a3a3b12a42d10b266f11ac99b500f828e403aa41c51b1989509ea139116a90300dca3fd1f30a7d51f66e091171cad51ee28e851b1cb551e639984b4a8ef14849434fb186ae3ec40619475825e09e40425473826e3f5ca38c00901cd51be147945aa8db16e4717546b86820cf40be5469818207ec4b85467897214faa32c4b9258d0a5614a8088a8c7034c0db804906ae0432897c5c9225d413e031904e9f5712347d585429ddf0cd419b8037055e3bbc89a5461a51e0272a2fc5910e01517600e802904a5516e1a880c2a8b310ac460510b9f8a442aa2bc73502560e02a2ac7330ce5514e1ab80c2a8a33e8c9cf5365857a4d92794c38d1e51463e26d918ea1d7062487550d38562434a9f3c31327cd40be28f902ea78f0ab49e3528b8a364a2a97bc4bf25ed4976269925c9fbb1b0c7ee5437806250da94ac52325294de62dc937889db004c276544f8e0e))) (q (ReplayFast.packedGroup 6 0x223c3e3889311ce3f3c2e580790fca2be475e4589844216243638b5924a23f04a0b8eb896b316245ac85890d2a505c55dc6c7111a3e5429b803310ce123c316934f0e2611d403c8abb108e174c3a0855515f23014604917c96b30b1444787c700662234433848f0c56450c9a785611f621a548db82b100662234433848f15762d645ae89bf1bd92aee363888d1f2a14dc158803310ce123c316934f0e26223c3e388230fe204dc7eb856515f23014042800b00a6302413e91c9054e54443a186de8b134ee43638abb0b1214fa47dc447297e42c447d4abb8d8e1a542e58af908ea2234433934f0ac22ab49dc888d0d8e41949dc888d17ae1b1c7ca85370ebe224c7e782b9100a0b2422394172772145403c8b4d157619f4304818129412f5e3638bd720cb16246eccf950a6e211c3af85b316092f5ea0b8dd895f3146c02b8af8955b2234433934f0ac22254409888f0f8e208c7ca86c7026e3f5c042800b009e0ac48e4868f05920c1c3af8ed30447077c111821d0bfa4b92551d4ad0c823c6254ec2d1297d2a3613c825894f7158498342cb8afa1824165441387562042165c5f5294617ca110c22129222a7455686c70a3614fc446889311163e5443882cb157a4a8ca758a93154607349cd84f109ee419402294910e621ccc35e82c917ad0b2ea488aad0a361b1c29f888b10e2224c7e7888d10463e5453d872708ea4ee42098aa30d2a2a3415c8805000a000416594d9054e128c2528843049218bc31683ad22f7155c85b42218442327a853c0452a3542968bd931684430884852930b19a5429665b889320cb4f2c6694413882632de28e8cd288274ee4446886710460ac4209856125a212340028f03054e32dc64083a7075646546484413911a11d442385b30d8e22347ca82b10d1e1d7c28a918684431b1c110853f1f82146c832941719850886110888d10ce208c7ca86c705625364347862b0ebe419485290a7091a001415383a718fe104c2c450a78ac231fc5488cb50ed2333a852d117199d41969dc8589a82e01e2110ca8d000a00e444688231f2a1b1c23a82b123920a9c347884705920e9c3af85b3044231fc2098cb507561da43838c8c84431b1c158888d1f2a1a3c3af83a7112a204c29894af088e0eac1e9822120ca31bc54b85890aee23b433e8700a0cb1454a5c81bd03be17dc2fe906495772254409888d1f2a1a3c423875f0b660882546c88d10ce123c316848d0e2615847ca86c708ea0ac4423868f0b6615543af87410ba62a3406d8b0515762adc8be4b058a2a073c2fc4a91808a0b145824a8da82e223423a884710ce12343638f9505621a3c2e987410aaa123c3168713214a2a34548917ca14b223423a884710ce12343638f9505621a3c2e987410ebe15542d9848f0c5a1c4c2b088951026222c43888931f9e1fac34a90a5196a111c402935903320b24165822119862aec55b86e70dbe207c46682830c9204e41c394710949088629885150be217f411081df20cd42964468475108e219c24686c71f2a0ac434785d30e821554247862d0e260f0c9dc8abb156e504a7b0c44716130b44156831a960b07341ab8ad9821a009412d4ad781be1eba383c1b52325198e69086630e0e3464a588ad1188e11d43638ad715b21474985888b111a3e5441188931f9e239c433934f0066123c389862d138b0ac4168926d10861a3c18d93bb0d4a1d0c1e58555214e496a383c66329621c1c4e28033160a1474985888d1126223c4338fcf11ce1f1c9a7848f0e2618b43f24a658a5e2992582c2c90d8e2c2458282b12a5e26fc69e806f1a2314bc95082731fb52716a5887070cc649844e29251261634f24e2d26100662234449888f10ce3f3c47387c7269e123c389862b0c5a271400b8021009e54847eb80830a3609e477f87e519f52716019888d10ce123c316934f0e26223c3e3889311ce3f3c78985191a8e1f96433934f10463e54363847505620b44a2691c9054a52b4423868f27760c6c91e800b0e861064396855525ea1b7c09a87e48e0f198c56894b12a0e315a331c6c715a252c434a866315ae311c56c870705920ac4a9789bf282e34424e1c0491dfd26fe316862f00661b1c23a92510a364e04446888b1f2a219c42388710d1e4d3c2aa874124664d12383c03315b22b5c29886950d8e11d49308f131a22005c01092510a364e04446888b04f23e544338871269e123c9a292870e2618ac31688e10aa6095c46682ab0dbe1a3c3a088468cc72b44a58866305921c1ca0b89bf24a234ea4dfc695111a223c41187c72392002c7eb89bf009233e24dfc033111a219c247862d0c564d3c389888f0f8e222c43888931f9e208c7ca86c708ea0ac48e4868f0632002c11c833704f23f5ca908eff159e146ca8088468e0f1a54a0b86c7189e540c28d940128cd198e5688531296249847899067009e077c34a86c72a0642944df89c70cc619a433789c51392270c4cb88e10e0e09f44658f60a14b1a548528d3aaa433f5c0418cf304f23bfa852c2b100661b1c23a92510a364e0457c888d112a0c1c2ff90a510260882a81c6c708ea2a145408c4f0a36519c158888d1116210c7ca882310e2536434784a3094a18bc31687412a05542e1bb858e95f300cc1df9381111a222c447827b10ce21c43e3848d091e4d149438fd70e26092498b889b11a5) (q (ReplayFast.packedGroup 6 0x3120b5c5891d65031622382b9008600cc23a8ebf03421da40628e2f01a606d40b5812f020e4afc2b08343091a0fa442c886e82d706d40698043012e020402780571d6a11fc29784d1005612bc5128a05048a166c41c40c5888e0ae43e48769034253e41d583e7018a05aa3e4c0810012015c75a9417278e3b0a165c5150afa073c8ac90f50afa11d46128e2f0c120b2c2f982410c6a141c2d986290ca25372209c0331522396c43688650016013c00487b91dc6104a2c4d4171d81104e0e6939b09e24ee475f94e11c5e05a40ef8589018d0ef66658fc11dfa3a5c28a8447057200cc6f98137033240cc3e287c910ce40e424682250ac217f41de84131c5d40ce22382b91fae002c02b8eb5282e3b0c3618f0320662c227e0d3b91dfb3afc5eb8df29cb700cc5488efd0106020413c812f1bb122d60cc80e8818b215c10888b50189392623a88710ace210a6ecc1cd06ae53446e4c025257d306629088429813229c9984bd7806604dc88b8569033646e25d9c357039a0114084810d025e0094042827929a12a46247848d0c5615845484bb185721da49204ba78102020c0978279260d29ae2be8a6a96bb014c6a046638016013c789858985924722111c0211dfd014e56894b10cc6014c111858910231474743458980a638f40298223008a32ac0198475012e2044446888b111e162443387c7269e123c2b0862b1d0e2d745d38dd31522034c0da8839202e43d41aa8057256a16cc90d817d03fa41cc3788829215e39e25d3ce83174b54c47084b5d8fe23a0a408d51f0a7d16260298223195600cc23a888d1116223c7ca87eb10ce1f1c9a7848f0ac218ac74385891021256628a81bd0b8a02bc3f285f890231b047ca8dd311f616cc95a45898d8214545eb82ab0d1e162495a45bf8b7e221a111c22300a6505c71e85310d2a025c408951d12b247fc7414959aa3a39e4019888d10ce123c44787c7111621c402b93452862020c407c8e104c204f44074811aa3a20444458b5d10e216349438e7890234ee428a951d006611d498885fd17962f1c73c8e6900ae19f415a8f331c22530c1d581870b6625640e78dd3026e3f5c06587c50ffa2044109816696bb223444788670f8e4d3c2b08b05025e50c473c4abb859213fa556c88d1116223c4339247108d088e0298caa844318ac32082791bf1014e029822104462ab498594171ccd2ab6110805304462234449888b1f9e239c55694171576505c0198867091e18b4317934f0d8e11d44118f950a6e211c2e98ba5174e27147324aad8442014c1119417155a2aee28e8e66955b2ab411042238446494472c42238d8e00cc446889311163e5441188671f9e239c9a7848f0ac218ac5d8822328f62aec5ae947d1cae2a44a758e4296bb00cc247862d0c5e4d3c4388b5c957751ec019888d10ce123c315934f0ac2399455d911715223722111cbb100662234433848f0c564d3c2b08f950d8e11d434a822328fa395c548853700f2174c423422380662234433848f269e223c3e3888b10e21b1c28d9381250e4d14a18827d0e5e045c47088d30f7a088c09f4bb1a77201e45564b5d8d8e11d45a8d2870e5e2be2582c6090b552be6158944d13892aee019888d10ce123c316862f269e222c4388f950d8e2ecc5d88e5b1c924e04943934505721a3c2a988e10ec642da556c515111a219c9a785611f2a1b1c23a8537108e16263af8b5c8447037c02b8033111a219c247888f08ea0ac43d98337137d014e110805329221b1c111858924a23f04605458980662234449888f10ce3f3c47387c7269e123c389862d181252442c487f100662234433848f0c564d3c2b086c715762a445828b508b13162460542238442014ca4886c7277201e429f8aad0d2a088a556c6c729224ee403c853f111a219c9a785610b9611d457c8c19155a37645a84df98d9619ca582c033111a219c247934f111e1f1c44588710a364e04a18928724964d1247dd21d160a1f961558fd28b1300cc4468867091e18b49a78713111e1f1c44988e71f9e1b1c28d87e515f1014e110858911f6014a61cc6c726b130d60da80d300ae405a029c6c700a64c2c7e08ec480a71b1c01982b10ff618b4317888d1126223c7e788e70f8e014c604c51d0fc9014e363803305621fec315888d10ce4d3c2b0862f0c5a224c7e788e7111e1f1c0298c0915223e5429b8475186a211c74e8769290d30d62e985550e8230d461c917c9813219c9a786c71f2a14dc23a93330fca211c2e98df880a72234433934f0d8e3e5429b888f0f8e208c01982b10ff618b431787f1026e3f5c2b280850016014c13e91c9054e3c0c19a874318721b7ca8848fb8b121b1c11093b918124c2c29f854300f217f447d4fb18c561fea47dc6c700660ac43fd862b1f620114037809708fe3f949dc851511f64ccc0e7857d0be6141c8a094a4a0cb09043144fb18a2a1b1c0de85c5077a17dc2b0875f269e3c7429b48fb9d3a23ec71a4c098b12088e11093b904452f5e09b808504f2011405780c303020d0ca394b598c124a1c994943084471b1c4468f950a6e1d7c433934f0ac22254409888f0f8e208c28a8b5904462f5c0e794e497af1b1c7ca85370ebe219c9a7856108ea4ccc4238b5d8b66461a111c1371fae021400591c905920c1c111905496b31b1c446803310ce123c316934f0e26) (ReplayFast.packedGroup 6 0x1b2c7f483ff136137363d687ab0e961e34926843b20a930ce1cc838083f307e45e39062978303145e08c33282e547c0298bc1186600dca0b885520a22234408853e98672f0429784d300c612bc2c98f192922014c01b86c7057644d496487cd20a21584771888d261614fc2a193410bfa1d7c2ec9417187a3b14733918b20da195c1c0814d29da37ec82a81df10523e3c71a4bc180c6014c5e08c331c5a38e473d86c10a3a14fc446905120da3f1c0a68dcc9c5b0adc2738037013e1ed4828862b111a4b1c35f82990cf530ce15b8c330f69383601b92c71b671f3c4464ca7856e18ac3da4c338c562e925e0c053006e1b1c15d91350f6a4144315888d0a7e22145d2c4e7137f0a64976487f8b1a169a2c1c4e7082700fc77543bb8c5619ea0b5d3b3258d014e0298583077612dc2098ba502d621fca608ca690ff05ac02983bb096e160c5d287c9082621fc64584bb2982389a43fc16b00a60eec25b8583174a104c23a905f10fe12eca6089bf1673011486449bf9d2e3acc03c94fc90ff333466486c305620b4402290c91d2e0eaca7b94ea82d7014c1dd84b70b062e943e4841310fe05aca0b8ca690ff322c25d94171c4d05ae20983bb00a612dc2c18ba5008a400c8648e970d2a11d466584bb02d616e40ca941710fd1fb601f8f768f9326fc81043bb8b0601143f687c900a6160c2099021200638347168bc11c62432474b8b391b66185c1dd4bc18fda014c2c1902108261f245bb8b7b0a62437a3f6c583008a1fb402985830f923e74209847521923a5c61985b9032a3a5c43f8e811cea1484277487f9d2e01e427747ed80a6160c3e48531018201ac05e926f20063e74209847521923a5c3f685b9032a1da4277887f00f23c745e08dcf242240cc1c047ed983a306c3f647c980a6104c3e481f31c5d21fe23a9117034e406443f47c98b06011402981df0b06104c80187c91d7e41e42dc90c91d2e1da46f981c1014e0aac73f847522b2344444b5159a4823b0a7fbc3ab24d91f2602985830826077c61990791e3a30943e44f1d86823fda3e4c7c9006630cc2dc80bd03f2077c7e2921122b2070485383551e3a042474b80c90ac2065496f848ca2b341e46f94ff786762d4c79cc1490382041278ec1c11e711f263e48cca9867400c75f4b398d86445c78e94ea8d5b3d941184583882635021acc58306b2042a2edc6ad0d6219ca209c0530826176c61984b9097e12dc7fb801700762ce46624ff7986612e425f84b71eee33140378b398a5e3e749308f1903f22ce2619c4bf097212dc0228f77282e33125d2c03b1eed176e02984130bb63fda5c1c51d0a3639ea2edc0450bb527162b0934e91b3070405345dba042271446c847517063a1c360851d174a14ec70895310b7221949a791170bb6374c27790a71cd12e9623a8ba511152e0e8018e82938b011436388d90066082c23a902120062714548851d26162234449888b1f2a208c4338fcf11ce54c49a7848f17061c4c3168af895232a446888ebc938b1b1c019820b08ea3b146178c33290e0ac498587fb111a224c445862f0c5a3e5441188671f9e239c4e2934e937f005c00c81f3035e507246cc045137e2362819c1c122b123668be806b017a49bc5e58bc7242240cc0ef88d8a2fb02f493785310182077c0fb9033a00640845e58bc71d06384490890791ba6070430b845f046d26fe0229021137e40cc035806f0d8e02f493785310d2a00cc23a8a911c52304c60785b922160ac43fd862b03de516c03c94fb1d2940ce2988f13059203040ef869520422a44a0b8e290b7241e48198ded214e01e2548c057152126fe80186c70d2a00cc6178c330562505c3fd89bf1d712a4636380330a360efc446888b111e219c43887c7269e2a4424751598182007c0828399045943d62dc8569031e178246cc61711b141ce1aa8108a0670ac43638475108e210c863888d11aa2194002853b206614da7fbc05308263fdc65580530f92104a7fbcff7008a1f248109003196e41ca688c06f1a2249827fbc0451fee505c03c90c9858a4dca7fbd0030f923fda839c6c708ea334c6478ccf05a216e4a9882b1218e21944459241000a14ec819c5d909193fde3638ccf204202f4937853108ea2b1456094892216432442182970c562354a2d94eb19691f2601d84e71eed104e0298413097e12e425b8d3b00de14bc78c8c5502a6403432b8091053e1f22209c4131a413f6e45487f927fd3f060e28106921b0bd44864f3ba50e50c42c6812f24a53bf64708f3b27fd2b4602b8a908827104c56880529cb741ac7b74a9180662a440414ad195a214746a3851b282e34ea5aed2870b1a16aa568c0330d8e14fc4468867091e18b49a787131116224c4738fcf10463e54105847515a22c0457c8d46961314bc7ed4ad1806614fc4468867091e4d3c44787c7111621c434a94171a76015c9c08a91a50e1294a18811724912896940853e8827104c62a4a0583e64a5a42cd42b222d0a563bb87ac82a300fc0a882948f932c0c57f8fc48827014c062c06302a641b2029d4b115a2014c5ae80c51cfd0f9e2478f1d0d210ef611c8ff6859713ac2de92330949031672f83bd199600cc2098e97018a1f144298867091a158416583e68b131b0c58443e7888e0ae475f81a10ed20fa41f38343075620e471740c599960ef42098e970596))))) (q (q (q (ReplayFast.packedGroup 6 0x1ee44738fcf1f7a1b0c2908b50814b014c25d92c90ac200dc02b808105e621c477180cd013611d46fa942713da159406f813301c23b0411c860b184e30ac3158279139e00645028e31014a0b2c0b640c582260334062813b00a5088e02980cd018a044c09d8037226a1f4483f87d50f723f3c7de82bb0136088c72a8eb70d863bec1688f030c560c64005800f047209e433189c31bd5198e01b8137032e44ac24380e88447014c06680c5022604ec04d8037226a1f443e387d50f720aec25d805705e61ed496482790c56158411180491dfe2e9c11c8021048a0d5c1aa9045017e268c18394ab1351088e15d84bb0f6a18b43178037226a1f443e3805701024b2443487cd10e21f543dc88e71f9e3ef423a8eef0cc64d1494388430e5a045c2b38223225645d2331c5211bf604dc73042239cc21b0c57c413b806e44d4a6287d48227198c111813b0292082c34a80cd1d6a01e60298037226a1f443e387cd10e2012406d82bb013611d425d805705e61ed4964808104f209f43158561260e3bfc1ab823900f21ebc2528113245d10060a4857d1f8104ee06280cd0276332c6f98223019a539c20046ad8c2e117c79081ee880301b40278021002e014c01b91350fa21f1c15d80cd01361ed49648ff5284e0204315856104f22b5c097872504b20b1c20283f90462182c75f413b80a600dc89a87d10f8e0314066813b04f2332c75a82f38976021a09dc0cd0cc6539c0668df324f60b2402982bb259215843da862d0c5e18ac01b91350fa2198c3e387d50f72088c066809b08ea509c2b282f317fa300475982a3054a182c0058239047602044e7813b026600640528a051c4d0bce2b091350fa21f1c3e688710576026c02b808113da04bc070823905e63afc305840101861ab403c8b5c8d5b072c3568a9088030b1c0e58a91080208c2179c2f301362b5c75f860b130a093c5ae897b039601e24c2c0c3130a072c1634ad784ae096460e82c70676182c56b4c1d84ae09644e782c706762b5e1a88c1d1f8927b656b8080939f095c12c82c7080e2a42111c0cd0446539c331481180923a42331c0cd018a332a111c0cd018a014c01b91350fa21f1c3ea87b9013614c415d87b50c56204411182791996198c7fa42238092088c02485311e263bfc1649526902303346f98053019a031401b88111996013c89a87d10f8e273a408c2bb2592509c2b087b50c5600dc89a87d10f8e1f3443887d50f7202f429880c11e260b2421c82a30016273c55a8ab11992204414b860928ad273e7eb8e5e9023330466486cb1bf218242ed86410f4612943bb8078818b03144e7852f09a6018c2578053019a20442ce8037226a1f547de8f190cae505ca48847f007e0a64a4e94251d861b0c4f649cf939e033472f4f1da2de05fa788c483048200aa775c4e7113939d62ca85ac9c5b0cec08549cf80a603344e788111c5a00dc89a87d500ee39d2716c0631da60bd41798c25184246724e7c053006e44d43e990390faa01dc0668811029a38b44e78e759d86225c9e54e2d832e37ca4e7c12f03be139c10f821d0bfa10fc6128c210d961eaca6b878923392046031906c83f317140bf40e584f24bb2066c0e5097e033465580cd01ca12dc0318e2d0a5e524425785931022054c80681f90121204602980e5019a39d4716852f096e018c25785910b263c64a4884751c7a3a1c360851d1dd61f543e687d120a23ef495a907f111a15049cf85fd1d0620446e98197056e2f245e289cf025e41b2775cbc71e3200dc7e39215013a374c7418181030a3f2c7084e818c1608ba4e7c0370d1a273c3474e75a82e38b607284b91cf2033636380cc91773d8c3bf40cd80a6039425f84b7006e11d4066820b0fda38b4037852f1e32190415d91350faa1f348288fbd11ce22349d68cb711761502735c75f1e6d22ee66992b51b9a1a3c34f874105aa173c3c088bb0c0538b607284bf096e12e406687ed19892f067889134819b014c07284bf096e00dc89a87d511ce03345e0806f0a5e3c6493094170c820b246698dcd8a3a1a8a5e0c0cd01ca2e0e25c84bf198927b64f68f36819b033423f949d01ca12dc29780631e3212bca488053006e44d43ea8fbd0cae41b42ce919d0a6e27b63af94ee8273053453540cd80a6039425c8e5900c641b40a68037226a414444687d51f7a1f3415d84b9097e12dc23a8c11181a37b409c88851d7a15049cf92ad256a3bec38684870c5a033209cc29925da18ac3464131829a4f0a066d1350faa3ef495687410fa241fc7e782bb032e0334074821b027204c418d831d05aa0b4c82549cf8e1a1d04243862d01d2033606680cb0b7d227631592ec902305342be92b88f7f16c4a3a867a8bb347cc963434f88be185c6e640e58bb22f040298e2d2a3e014c5e085d91c5a20440298bc10bb238b45c1803708ea14fca40888d11260af4828886711ce02749a5848f0c5e1a2442385550baa0d3c07289ce869f15bc44e87bf069e273e93082c9292214bc0378b0909a2190432884af13da273c351859106763bcc7354b8397060adca404e2da82e0adc34a80371c5a027a71cc51b22f138b601b951d195645e473c4a91839617d22ecc053006e44d4828888d26162f042ec8a9119a517663638037226a4144446854305764b2429f93410bb24b1c2b094170ebe17f403c8eb90bea) (ReplayFast.packedGroup 6 0xb240938303006e3cc415b83ef24ca027c31587d50fa238e43dc87c71ae22ca4592829305460a94005823b225602046a88135209620cc1d48d86a49b1b64149924d05560af492384671d2d49363da862b26193e2615582bd248e119c6304ca78db20a4c2688ca70cf53bfe15b8efe9e6300dc28f8f891e62027a889c293065942b637486f10e6254da116c1b10459049e093911305e20a4c8565113a2260a4c23886d90659444e09382ed08e21b64889524b8df21e32924c6d9266d491e14986d9065d490615f946ea47b0e5493152379b9a48be4738893280d48b636783289eff42ac7bf90a8a3e72e1c5c48380a3730afc193519b8042006c04551938e42466a3bcc7710ef2209c38085710b22266c2af801f095d462e30581531ff143868709116a2ff183c28685f6a1db014487644ff8e6213fa6b1cd630316354a8bed4d3280d45e616486411b9937261ab8dc8a2df3b943e3928c9523182c5484e319ffa4144718515989fa13d42a44dc99b924dc2897c43f07d1437e01b90dea23313444f4510f8346028a86fc52322f143267fe905722a941c67b98ffca0970afca295045911a3e5434950338e621eaa810c51f28fd3dce29280510f9a1f4477287c7016a02dc7b98080a01b08dc08f82329e4318ac8a94f158346038c1e28081001645b2666cc6903523182545c6d90a5a194c78a92c11f820a2a349c6c10d1d076e360868c824f235c15b81db024e3c8423886d90526184425b854d15161a4c55a8ab1201a00dc666901b8a4a40661708da2a01b1b6425b861108e24bf4149867d1fd21eac33c876d0f12195438092110ae216c278ac6d91f951a4e30886d908e24bf425b8293006e12e478a869305560c9c7f6c7ab0f5a10ee3a5843b0f191a4e14986d9006e027c3ea87d11f7a21a43d587ad0cf61cc43a5875f0c5618d434984930d8215845638cc728be169a78ac29308e20adc04f87d51f7a3c52545cc6715162a1c97e84b7097231943d587ad0cf61d2c31a87010ae216442d34f2191ae3c82785c7691e153e3e897817e9e430adc0ed81271e423e3c25b86d91fda1ad46654fed88e20a4c36c832d059200dc77f4f8f83b612dc14981270db200dc6348c6d08e20cbc15f8c6109561b0435a8c669e43076c1498471006e027c3ea8fbd096e3c56976862b0d22185c7f64eff8a3e368e78a809e83b70adc0ed4c178e8a42da30cd27f0a7d076e46b86190c221b64842812703b6305c36c8293006e027c3e68ee50faa1ee46d18ccd05c20a8c29291189b4700dc04f87cd10e21ed431583ef0cf619cc26886410bf6331a60bc293006e1ed404f862b0f9a3bfc4388df90ddb19042fd8cc48c330adc0ed81270db2186446b86ec965713549cb46ed999600dc23a851f013e3ea496487cd1086173466744ab83524d920edc12711ae31aa093c127056e11c47fe87d51f7a185c7c74127982e34442558da3056e014414986d908e200dc04d84751ffa1ed496487cd0fa218ac2b088710f8e020409786171fd24bb46fc92530f562cac26886410e960c9c2fd82bf0ef6409c376871d25722e9c093812b0462076c0bf85b31e423acca138dea9e43147c4214da3856e3c82255c2b71b46014468886d9060600dc7fe87b525921f4431585610f8e020404186170955368e15b8da2982f0adc60b4f8980a200dc28f924f20b61a147c44c178c2211c401b809f0faa3ef47c78c169f97194c33c4fc185de1e2427f4f8f896e1b643d6875f0d2218ac89e4c17806e027c68887b5259218ac7908c17006e027c3e68ee50fa21f1c0288081010609e43da862b072621c41818eff1bf219042fd8eb50a3e02d482d8115084a097c13f8815181a30444204c178fa21f1c01b80510102020c2b086111a221b6418184ab84f204bc02887cd10e2494c339858d0c82129c255805120a222343e887c70f9a3b947bb851f280e02d482d8c3b182e50627bbc0510fa21f1c3e68ee517fa300475b8525016a416c7b9c115084a0b8c4194e39806e38e2790cda30f6a18ac01b809f1a220a4c77f87cd10e237e43208da1285e366a77fc6d905263bbe32986729b471ed431586d9052619ec14987b50c5600dc04f9051111a1f344388d110db213443398641165e501ca178d9c965f368c9c48d969657176c3d541119d2e2cac5968b2f07020a8c1528111001608ec1d488329d234144433901a9c6301443e287db1fea416c13c93d09a231b6430cc619210930ae27d84f30a9515ee2bd8f72984f1434306c60d1f09307603784ae98171b5c99f4b5d8e561cb434f4b518dae19ea57cc3572975188611e862095af1b5c30987be94f7018c20949cf8a1a270e3069070930b06e4a6448c1a922302a44cc6c10ff5198e01b848f269618ac53d43ef8d821474a3f42cb803e503a111c279221d03b6007823901d905460318151229d05b60dc85f4827709e41a180c2826716e48bf4113913204f491640cd829a41b2029c0cd00a639fa070c77d0f4d037e22f8756818b185c3d540a5836652da029c0531a22505c029407987de2302029c0cd1d6a0314111820b00a600dc89a87d10f8e1f3415d84bb00ae0bcc964808104fa04bc05280db01be148403c40df90e248dc94340a580a60aec06284bb0f6a18b43178037226a1f443e382f304f609f4964822304161f340898475014a44d43e688710faa)) (q (ReplayFast.packedGroup 6 0x30244694b5187022d4419684310d713836273938e9bf301a4a844d97a93e3a5a5a8c2eb16a135ce1a08e2c8f6b017c15b87b50c5635ca6c3c2bf174d35ce14e86d9289535c63ea87b918160a8a6a8c197014533f60db9096994f11544284c67806e406a619ceed18170b240884c0189ce465a5fec33b067e094a5d3c467248d2e8636e933e973b1ccc33c429588ce0a525aad371004203325a8c2ef07012cc635d8b2f9f464852594c197033a31d256bc48f091a18ac2b08ad695b31b6c29582548d333bb434c85fa95af012415f835703a22b6202fc2b70f6a18ac02f4a7f833e065c63e405f8526215c02f4a33833a067c65949958db6225e266944090af13845a8474985160ca2395c4e11815152626685270a911a9e0699414882b017c15b8037013e1f443e384e1259215843da862b15ad0e0e19d8c3285cf13342a2414fa4f209fa059c137016504ee04f9051111a1f34772851f2192422c10893028167021409d947280c3119c20a405f80be332c02f80b300c20adc14983830d4e4154173814f2256013c02b8ed31d6d053e1818037013e0e0c14986a70fa21f1c43487d50f721cac02b82f30102308c60f8c21184a37cc7618135165e3b4c0a7806b0702105c5d0472ba0aa3ad2173c0370166018415b87b5013e1f443e3805f07060a4c353905520fe1f543dc87cd0c5a18bc964830308ea1a5444b88430aaa0b9c0cb8137225650dca3980850016015c02a8387054e300413f874924f10b9e9648037013e1f343e888690f8e1f543dc87b50c5e513401b8eb500ae0b9c09a80808d4f00dc3da862b05e21cac3538ec28e570b2404f87d50e4f1ee4787912a8d4f0b2404f87d10f8e1f543dc88e7289a0a8c152800b0476020409a8df305e20b24181904b1d2e0ea47ce8833112e1cac39686a687070a4c01b809f0fa640e43e8907f0f8e4b242b087b50c56077c1c187271d2e26543678b2f28aa2e9c5198c2110ae37ca519c19d006e198a4cac1df006e027c3e990390fa241fc3e387cd259228cc0fe81fb174e3b0c4388561012e30846128df30092034c408838100da2654857864127123ad2393c293057e04421c1c1df006e027c3e888690f8e1f543dc87b50c560c0c16482e907063a5c519944905460a94005823b0752020409a88330e4e29fc414814f22562d52519c19d0cc7027c3e68ee30faa1ee43768e2e87070b2404f87d50f72412c151800b225637ca173c87127121cb4438852128ee39248ba41118db20442165c6d90ce5018602f81271cbd017e14982cb173a520c05982cb173a0adc3da862b006e027c598853105e2017c063804f0d9e1f344388cc51466129202fd48316620adc3da862b006e027c3e888690f9a21c477187d50f720fbca3f8cc51582077c1788b2f0d9e515405883030cc632d45618abf165237e46478641105212941c1800b00c2017c1739222973b0b2c0599417166300dc15b83ef19a52c9615b83ee859702cc1818037056e0fbc04f8e39164a2cc45ce82f10a620b2c5fe80c7009e44ac6f64bfd81660adc181803707de027c71c8b2516620a4c5ce82f10d9e198c16581df0fa640e43e8907f0f8e4b246f68e95174f065c09b94731e2a0872331c2bf02210b2e15b92650c5602cc01b83ef0606027c71c8b2516620a4c5ce86cf28aa0bc459785310fa221a43e387cd1dc61f543dc84750092412ca91814f0cc6031c027806b0596020c97a8381030204d420b920d18222e86419823b04be0a8a331c1df10523a545948e28829f0d540a78662973b00dc04f830307de38e475e4b31964a0adc181803707de027c71c81271cb12cbe0368276965306443764b25856e0a4c932862b15671344557c6d90cf5215e41480d310211bb61d583e9854e003c0b3411188ce0c9a059c03708ea04440598c6715662abc15b87b52592027c317862d0faa1f347de8ee510e21bb466085231dda47542fd93051086154c99888a51142234436f93f90e821a3a059c11101660c0c01b847507d2014415b90c91ffa1ed4964862f0dda215c8958135164a437c75a4b258f9a21c477290c906061a542928f77268a4a1c421905b0d3245d42e9900890af3ff40938303006e2e745d08e5520e2437a376c1112499129e8258867228d0fa609380371ae60a4c15b87b52592027c315862f0ac21f543e687d110ae21c43e3924d1b2e015c89580811aa604d48258ba71d2e0d0c0ce86d9065a19cc21f864107d2129c3b49174822300dc0888b25056e1ed404f90210c561f3435f887105262ca4376867296531ed4315803720421afc1f782931dde334a592cc6b02230c0c01b84750222147c0288f31056e43247fe92c91f523e6c1c987cd2082097c13f8ee51112207405a85cd117e08443014111860600dc15b83ef013e38e46cd8037056e499431583ef05261b647778da8816700dc1648ca7164a02cc6338cc10a46017467e80b681670b2409383030222014415b8ffd0f9a1f4477287c71dda02cc72a8c0117fa079c0f4883304764432088c2c9024e0c0c01b8d731662365c14980572256354c15b87b52592027c31585610faa1f343e8904b0f7221c43e38ba706aa1b64339864104e62cbc1778110964b329c1648037164a3bfc164803718ca0a4c28d8e0d0d8231b47c487b5013e18ac3ea87cd0fa21ee443888692446449c6fc4b25994e) (q (ReplayFast.packedGroup 6 0x1d042aa90a49b7b12ec3da8d40955b4d143158aac9aa30b0c78b4b439802333a567c88d11162b3c447453b8d8217fc3b490450a752b3e43387c71c910e1e02b83bf23fa3f5a165c46d0f5904f6099884680bf04f402f88c90a2a50e416090f3070e0b2c6df84b9159e300463894391b7e00cc46485151b8a2d0c160804505262ff427890f3037636f43b482b507ce18ac39280c3248e0e64a3442cb827a300464f838700be04f4a1c82cb1ca212f44648515058243cc88b886d1f7a2b3c0dd8e470ed2216615a869285970e1c01884bd00be0b0409e88c90a2a43cc24f8acf11921454a1c8e4f05260b0487980450d2a025c0dd8e45056a22643158725227e095c788823f0cb60b2a09ecc0110b231fc1c384bd10b2017ca1c86c1280e2234445888f10e21f1ca1794770c8a379c4338057060600cc9a792f5270204f409a923890b3017ca1c838718022b2c42c8ba7897232f242cc05f070e0b044648515159643cc29086950d822164567cba703b121664648515287243cc60081bb159e32bc65985ff10b12b3e46484f128720b04022849f056a300465e811300723ec2089c29302252b2e02b84bd260d0e1e56783870c7618ac02f9439058201146008de318f612ec0198aca959f017ca1c8acf1d523004a5a4acf870e18ec315805f28720b040228c01159e32e401c8aca959f017ca1c8ea900620e1c31d862b00be0b040228acb891e21b43dc82930db22e9c92383291d2e3d6c164825304720ad4151438780be0b040228293119213c424f86950227025c392913f1e223c4c76582ca80bf017c600811318a233d401880571a2604dc56593651a5e12ec1c3862b25f51f2e06c910c870f2b2c089805f26ca34bc6008c510976344c1498c0118a233d409b803100ae0b2c32087cb2711053e1c3814e9597017c0898cf5180231446898d3f271e46c46974a81896e0972089c05f093e1a54600829302262b2c55a8c9b18f62b3c540862b192f1ed425b80370db21824311829506fa0dac74b8159057a16c46a88561188749bc3e84a8195021ed2567cc0118f633248a384b71e421282565c113180212ec20a411380be3004089938f19712a1631e8aae8227044c02f8f81150312dc250c293155d044e149805f02264e146f14113a3f60a4c02f8e4d0c7a4f2c02f863d1b860a4c9b282b70a42397485587cd10e22ab49a2405f80be325c6008113188600e46008a8515020a4c25c9407111a224c445886711ce1234247856b0aca18ac31684a1155b190416544a190e21b0429084770941044e02f8c9709720c0c02b8033261a2ab42e586c1280e4e04446888b111e219c43887c7269e123ca1794771fae50c4389864502264c5a556c0570972148423b930715962b3c67b8aad280d4c3664b930d0972501c446888b111e219c43887c7269e51dca18856125bd4c3602f9343192d017e64b84b91802017a64bcc97261a4f1a9e5c4b7155d4f1e600938f18994ebe14993c2a61b4ebc64b84bd271e4c3467853c389b62aba9d7cc971a2d230e36081db0d1e1d0438688c2992f325c9b993aea76717fc9b553af8a4230049d78c770d820adc9b28a7f18fa514405053af8a4230047e39051111a065c1499407096e4e3c360935d0db24e7c2fe867b19760a543158caf057a3efa64bcc0126e6325c9c7c293270b1b649ac5373805e12f459253658c7a4c029acc63d09b619ea9a5c6d9052948ae02b84b9111a222c447886710e21f1c247942f2456020a9a1cceb0972148468a911710d2223c935853ca67b18ac9a1533389b619d21d0c4db0af2182436c85b10b4e048c0ac836907421d5a969c60925a54ca63ea8fbd03b64c963159300a61b015c8fd8d2f260f1b047eb91fd229542763d1909d0ce14c0e25d91fa8f631ec4450858ea5cb2f5c69f5229a4524d1296fc58d160b04bc58252d380ae1b642d385b10b1a04bc254807f0c8209e433c51918a2a025c8e185c5037a464295fcc0119954a86882875a87771b641dd5297872a09fa947c7690bcd4a361e882a69aa300d46a8511b8082446a940c1b5217d407e23e80411fc91d6627e817e82eb12dc315901e82e705cc0ba8758a0a7414c0ed527f8586545a48dc2b50dd9059e48d8166a4f700fc5fe527989ce19e2937c869092549ae2ff8d16a4cb0a748e8526383163862929c4e3285908b60f9822ca49b1cd42d54f538c2208da6dacf53032206a46da4b2f965e4a2a911c771275d48360cb9197833e37c27a3c6f11e8d4326947809e96532ca48648c70a3275234642818b18e9451e664912918f5449e0288fd6a21b15c42af50f5a326094a052c1f5076a0292802c1e3200a05a283cd11710d63c243f7856920f2032c87a81df270a03a287ec51b24d5437e6d4919f1b35432659481a31929428e3159514a0e3190431590fd0bf5406e27186070a990b9e29382e6a0131584270933c921f243c0bc4fa9a62e045c3fa4f898a3a36a234cc037013e1f44434848f0f9a21c477292c90d3240827bbcee510e21a62798cffd006e04ec99247f58fea04fa5a8d2c516a1266e270857d0c0e266c81a4f15835a041277fc14d15f11a6634c8c08842f0d5c9b88025029a0412106c20d042e43b22e8c5d110853bbe02892c30a3e4b4c05b82791ded38e6851886c9c5b18aca254abb8c822aea604c5fb260a475477682670492) (ReplayFast.packedGroup 6 0x198c0eb81731406284c091918902b1198e6008415096e14ec09b806f0a5e3c6432b8c1d29221a542c982bf07860a4c36c846702222abc17687570c5616748a98a0d18363d5c6ff8351141114ee7548c01082a12dc34a86d90eee36f203ec29318023a5c3fd807d18f6314465c8cc9057a14ec3da407d8ff63a5c149805f180201f46f58d371d3e3acc08982bd0a773dfc28bc4b7077501f674b82b500fa1fec74b886d02e6145c67a8d2f1a7e34143ad87ff2241145e74b802f0cc505ce0ef8f9c80fb3a5c15a87fb00fa05cc67a92e51a5d05ce60084150a7501f674b886d0ff6145c0ee8d410d2a00bc05187d51f7a1b6429784b7183a0a4c6008173142a01f450181230b3a05641b4846d0ead05ce297847f1d2e0a4c04b926105da3e7433d81730c5609444bf869107a225f23fdc05f0d2a30043fd8c5119822ad45588cb90f6a12dc037852f1e32194432b8dc518391fee74b82b50ff5378e2c887ca90db527c0cc8cf48ff70a4c02f8c010ff621b425b8e971bc64d543ea86d90d2a37f26ffc82907020bb40634dfd9f7a12dc250862b0d221d7c6dec06f0a5e3c643288657183a52442c985910c1236f43d194ef2495378e037852f1e32194432b8c1d29221a5457b8dc58b2616446dec2930db23c7c55786090c761eac3ab87870e012d0e1dd868c95673c7c3ab486d896e1a546f58d371d3e300c1dd8c968ff7300402f81131d2e1fec29d47278c561c9a29dce97180234bc6f1802f1b2e4d5429d813722561f443e982c90016002483f903920aa45b407381df078a08723fdcc010066105467a81990e4e18ac24783e710da21ac43787b90fde1ea47eb947300164a32393c293156514ee9aa84150faa1c9c6f141139a6e105474f405f980203cc64f8b4300be475c6de84bd1686017c021927f1da203cc23b849f0d2a43cc46482c1036a13c473187fb022618ac15a8e411bfa00cc29d848e8ff711dc02f80f316863b440218dbd097a1b0416090f3036a232473184f1093e1a54089862b03b62354a988dff00661fea5eccc01193d2d0e60080f3193e03cc02f80db17b236f415b8b429b7b03cc72f4bdd8d263ef444983be97b303cc68b4b43805e12f402b852108ee3e6c04f87cd0fa221c43e394770102045c1c98843027e155c461d50b0fe514eea988864823700bc1f740f381e650e408d42dfaa62222a08dc0f300be0b7c08d852118022e9c021927f1802230c29d8cb491873b445a140f380be2b9416f80f3023630045d3411b98020b7c66540f381e60b7c46192be819f046c06748c38a4230044618c4d1976067c8ff888d20a23fba461c7b50be9226631594f481e7017c16f80f3113230044618caf18962de625c87b491870ad4149849f1802230c25b82fd033a02843ea8fbd16cf0eec0ed48c38bea1b040ce80a11f46452a2facc0118a903ce16f805f1802314465c80370f6a12dc2be80f31d2e129e0e8885881e715f41498c01156a11dc24f8695012e067415e80a30faa1f347de8c190b661b643048aaf0c4616c4315806d047e1a443af85f101e617d216fc2df00be475c16f805f094e2d9c7688043097a49fc290847721e606d43609407111621c4a17864311863a2ca6a8e149187148436094071126239c5ae888d0a76208c7ca84771c420ad48ec85bb11852d9e16f805f008649fc76884a70a4211dc7538e9729f243cc0da8e1e95cf2de482442df80be2b9416f48c3a89a230a572c63d15092b5e3609408950b012c2c084db09350b7e25382df26e634ca535c1851c41216602482bf05260d5c42c42df894e017c16f86a71d5122660e88357057e01242be829310b304340129370810f00bc1ab804900ae021c0408279025e40049b846a7852618f482543a986ae07447e485872126144408486370b4a529a16fce97094e017c18183a91a820acc16f93550faa3ef425b82b30d4e1da434888338c561282353cea705262a121d4ce970a420c0c1d4802f05660b7c9aa84b70f9a1f4443887c70afa4b4a1d4d1cf1a5d0b7e02b8521005e0acc9aa87d50f9a1f443dc88710f8e51249a280810e5a191409a883305be0ea415244a780be1a9c25387b1808649fa253c6a700be1ec401984bb280e0a4c253888c8f631a9c02f8c0110b20afc01984bb00ae036c290847711320a4c9b8904b047218ac247886510e2210c3d794770b6a16e408d87b09133105469f4859806612ec56b886f0f5200cc25d8057010204bc53546a780be1a9c42c8ed10976036c290847721e606d444c8ae523fe2234449888b111e1b04a6a8867108e239c43887c716ba2d9c2b34ae580662f745ec8e19280e22344338dc5108d226625d8521113214ee15a853a9133036c44c48598d4e017c74b852108ee43cc0da885929f238ba42cced11d7d1a9e35384bb00be30046de841501b612ec29088591a4e2b945738f11959e501a42cc4bb0a4211dc44c91ff111a3e544338847269e174c42c4e498ba61a4a6dec4bb180210546a046a780be36f425d8c01082a1a9a722c29317f91a9e06d85cb00ae12ec3538033097611dca038899111a2b945738cff10ce47646e2d34f1b8a123a353c049280e223444788670f8e1a9a44cc2b511313716317862d0265226601984bb0a4211dc3608899280e18bc316888d1126222c7ca882310ce476447388710d2651349a78b5d28ee)))) (q (q (ReplayFast.packedGroup 6 0x22340978867138a35ca222c33f0676111243bc29124f521b65d58bc710da22d423e8097067e0d0443b806f009a00aa43bc877119e12f4607487798022b0423e809712a6012c7f2804f15fe012c19d8341005e1604085810d025e060443b4953981e233c57f91fb16b51fde3fb8aa5097a2f9a3fbc4bf0fed22d643688b5178d233e6008ac0916b2fd46008ac1082a2bfa436cbc718021be4377833b068221b41789075212249840ef8017116a233c4a991c316b630c493f81b5107217fc5f0877b020a168c3b489f292a7254c5a68b3f168e280c5ab89858a2a23224a9ced124fe254c4c28b6917aa2f445ed8a038a364a2c0c4909e930b0cc415a8985075629f45b98b6d16fa146c567928a930b0cf416089a692a72a5c5548aa1157211dc28d94f8919f22d44678bc71e2e0b0c2899173217e468c0ec48cfa5022d6a45acbc728723004436909120ea005c1b883751582080c5fa91c30fe230c2436cc01012e14cc19f834110da30f456080f3181e11fc037802b008e010c5fa8b5b0fe21ffc618486d86e20dd41018c3d1f3a14cc0798c0e906700d47d24811867e0d0423f90da8fff06f408947fb88fe0cfc1a0803d21b519862be86608cc7018c80f4661807a05346b945f18e22233a1d4c0cb21d5044e2e2946a820f041c1ce810c81673b740ed407d822602cc03e805f075234ea29dc58128c50ea66008cc50d8214742b2853b1d721b0428e8fc90b0e424c28884b70c5614fc08d888d057a41447ca90950d1606143af89851c2e2dd45b983a88a771054751440d8312533a089c07d15ca02cc0898c0118aa01f405981130a7610322b6c00d256914ee69986c11126239c0378b090c823734164905515fe223443380db08ea12fc019934f091e18ac316862f0a7634240fe852f09a230742c9949105162aba29dc51d0d82224c4738b5d11164ad457e8132881b501c25f8d3282271034089888d20a2300442a80371979044e037852f29221a54600935d280e17f456084b716121b6460e86570226164c78f440d805e36cc2064415897e1ed2206c52f09a230742c9806f1612195ca4886c10a3a1a5429f935d097e17f45fa86d9082902ce02f80b31d690e8606983b729e102ce0598d4082e7068494740b380fa02cc262943a816701bc297949100fa1a54059817318423afc58484d10cae19447f38c1d1d2e164c2c886d91e3e10320b9c06f0a5e134478c8c1d0b22164c35f80b329221a5461086570ca205cc78f81130bfa0e8474b840d9de61e9421b82bf08190e8615e8e2f1d523c2c75f4173984214bc2688c1d0b2601bc78c86bf0d2a195c0b985970a7505ce2688c2100de14bc78c865701a630742c99491102237fa059c6090a5e134460e859300de2c2436c94910d2a195c610841480fb02cc02f807d02e60e8469d4565a8a2485a1d0c6c1180237b428e869527660e8475c40b3816605cc03e8c0118fe300462a86c10a3a1a5460093b30742333a059c0b302e601f467c802f0ad615946d9935c8acb17fc6fb40b380fa05cc331813700de14bca4886c11802025c2638c1d1e3219042b6935d0be2224c0cd818311ce373416490550a5e131c60e812b00de3c64a488c01012e02cc57d8d0703fa0a2c2b2456d816615b22f8c6c126ba224c44a881311ce087c8588dcc8adb17fc6a140b38b261b0424285cb01664c042bc85fd0b3a19743308a0f26ba28444a98a0711161c2495a83950e7215544808f690ad902ce3288591016515ae02691a482e730046658df302e635022b2c6d9098e15920b9c17300be3ad214ac28b0c4505ce7e387d32072065c018813700fa0a542b58173043d15ae29784c7183a16442c9806f1e321944a4886951802025c2fe80b31d7e12ac74b84670db2044a14ac06f184214bc2638c1d0b263c6432b94910d2a1afc14a40b388fa144498085790c7202ca2b2c63d0cf514eea4884159e3e044a14acf1f022617f410f81df0181044e3ab87ab05da10f482a40b3a57205641b388270e021d342f8407d80fa017c60080b3197a300463f86c10a3a30040898c4f0f6a3f1c0cb93b3096e4144661888d0a8217f436c829519620af44198fbe822717d4037852f29221b0428e8c010f6a3f1c25b87d520a2307478c88e7111a190432b85411b9a1a7c2fe82c90efa41540958ac11e3e18fa059c07d0d82147402f853b016637846968fc7032e4ecc3ea90511d423ef4473888d0a7e150425b85fd0db20a5474482bd1f7e1a3c315875f213902ce360851d18020c0c23a84bf0066105429f8af319e622343f888671a724d3c24785610ad61594315862d108e02cc0cc81831a4a4ba468140b38d82147429f888f0f8e22343f58f95022602cc3a082ab0d2514ee29d8de70cc634ca393c19b1a61198e09b806f0a5e1b0428e8fc7032e1f543e9905111ce40e4446853f0a8212dc2fe8f190c82373434f82c90efa41540ef821d087e18fa29dc6c10a3a12fc019814f8a7e22344338727091d044e7eb8055026e0214a399437029d035e45a80e7090e0f64348407d9802332c6a082b71a8201f4149805f180200bc04f87d120fe14ec6f58e9f022604dc25b80d71d660eec7bf40d79bd6065c60182bf05261a5406b8e27019603a42438c9681af0f0c0df8a0301ae05641a88a208a773aa403e853b241a14bc15f8c01082a12dc60e8df3026e) (q (ReplayFast.packedGroup 6 0x4f741a4486d85a221b248bc11915fd22ce019922a90db0b3c59d48118bfe00e4951856909d622ca1d7c4bf1e6104661d781bf0232035c1818533102221b45c98b990dfa2c5a43bc51b254921b629980d7060604641d78811037e00ec1b8836710da11cc48b887717e9245e181837306e20bdc19e8b2717aa1b1c28f82cf23ce29b49cf8b730ffe301a43bc33f0676146c37e8b1f0d8e519c44688931f2a3f3ca6c8c390c562a3237ec4b900ba1bf2436c03b067e0cec1628f92902300ec04a8367067a0cec03184f91fca0ec405584fb126a24cc805952b126e0f14029939d17a11bf636382cf249d1a061eb8a40875f035c181837106ce0ebc23981190df21bbc19e868117262f4422389d910221dec3ff83ab16d91a0606b83030a660dcc1b8805305ee0dcc1ba8095008a21b47f280d7060614cc0298075009e0dc41b383af08e61a0425f8a9b15422a1c22388768d03035c181853300a60dc41b384730dfa1be44928917059e1a0458b8b1f088e1b1c36589de924b0cf419d89b9137626f41e292bd163d245e16782d1167622d6365908c90db035c181837106ce0ebc239811906e611fc27d80230fee21b415588b505ee245c23f833d067624d4499893712620f14183830b15422f540199380922f2c845f38aa5119f147c8f39250916b035c181853300a63c4c5c98bd105921b1ca86486d82320254022833f068200ac23f87f701ae0cec12d82530cd619b43638964875f011419d833f058a094c12d80d70cd60f0c19d86c713f63d5c4e94119867e0cec0238119058a18f412d4387897a0e1a0b4c4bd1fad04660b480d70a662eac43686c7075e06fc0318119163e479c9cf91a317b50ebe06b886d0d8e05a402788b517aa01bc58f82cf075e493a45ac0d710da2a8415886c71756502425e862b070e42042c08b4490ef0b3c4de486d81ae2eac181837106ce11cc02385130df21bbc22390bf10221dec2f691a090230cf419d89cd13b20f444f047fba3d620121d7c4b7202507fe1d782a683f318ac82340d7978e21b406b8baa837f02544c54169812a11f40238fe481af2cdc0df816901ae061405081f90a3e078c3e68ee5016a013c1b8837502b607fc01f8929124a3f920fcc0d703c605a40c289171581035e0b480d7037e017423b81f917010876233877a83f3147c19e8341140e060405087cd1dca02d40ef821d02fd06fe15b816881af2e0406b8169140e06040fc87cd20a23b9444681bf158108762d98842837f147c19e8341122e416c0ef82c9037e05fc61885070bfe4e7c607935d0d7e423461e41f983023f1c84a80a1151e06dc15e8aa081af05a406b87cd03f2281c0c088cf014107e643b82bf0556401c5b440d78ff6035c0b489f3037e3e1c4088b6c837f0cf41a081f881af1fec77281690a3e0cf41a08b730132281c8ca85c5030206fc5a6817f17aa00d47e381df057a1f543e887d3016a3ef483f9039009e002480f8be70f6a12dc5f38bd5288a035c10e47fb9dca147c45a80b5181e30c40b4851f170201a40ef833d068202640bf901f0ff616cc5fa8fad16b522d60b488b5009e249c80f80991701249e0b4851f10222db45f680990ff62d1c9d986c1233e2fe2408c37306e20d9c1ba8877007e467c15588110132319c8f948b5809e30c45b98099203e2f9c3da84b7053a3cfc5578f21169905a657f8169101b0b0443b4169901a30c40b48aff101a22d449380950a3e1be43778367067e0dd41a08979036a06ec0ac877b12aa013c02e8051155211fc022802a92ab3b9419e8341016a077c0bf85b315822f845ad8769026e2554421497982d22e0245aca0716fa2a5c85f8b6d0fe212fc45a4927901a2bfc0b4851f0f86222c457892712f2281c5be8a970bfe4c4485f8b6c92f325e45be8ab9036a01445ab8fd7096e12fc8098bec92f32e0435d84b70bfe06041b88375067a0d040da81bb12f24c8c2b085e10b6627124bcc5ff0a3e25e45a39311151d25e65fa85ff0fe215a40b98aa0924f222c432880d15fe02540b4803b1022249c50381b5037650e44bc898d169a4a2c5a3498d915e147c5fa85ff254a15a40b98bd492f30cfc19d8c0716ae2fb401c84b9091e18ac14e8258924f025401d881116fa2dcc9458b6d0a263c5c85f90dd05860762406caff02d21ffc5c041698a3e078c506816915f606242dc8a13150628242ff86ff06ea203444588af043e1aec9ae85e1025e12dc5838561233e39d20b4c37106ea056c0ff81e30a3e249c06589790b7243ac0b4800d220925e604a81e30a3e25e477291a723aa2ae4603898b807620424bcc18301b6078c0ad87c313162ae44bc81d9058621da4c5c051026e46a48b292f5096e15849918bec924f02540f1851f0df21bbc19f833d06760d04510803b1252249c4c6898b0056013c05a87db156a2d5c93f877b13262f6a55ac51f23e128865108b5714262a3a510c1e30a3e010c5108ab90bfe06242dc8a09101a22bc10f85e1025e15846b94a219862284e28f81e321161f6c02885b921d60044423499387a2264a506c37106ea056c0ff8a0d15fd284616080451c8928369dc8a0d03c60cf44c64a0f91164d72506c3ab17c128267728ee32009281e1b88375067a0d04103817693e70dc41ba8206938b081c0bf49538566319a467c2ab10ed22d62ff803316262cfc35d93210086) (ReplayFast.packedGroup 6 0x3b945848e95016e3a7416488b481af38c474685131a5200bc2888e99125a362c3958e970a3e035c74e86c10aca391c15b8f318a6a1d7c78ac4710db23eba06bce311d1a144c694802f125a362c028872b1d2e147c27b84f11e62027c3e68ee5016e0b2406b8ffb1d29035e01780d7013d38c64968d8b0e563a5c28f84f709e22f8c5f084bf1c6234a428a8e991e2a39a479c86bf0d823a745ea8e95100222cc43291ff222e391c6ee8f69838243ca79cce311a521cac74b84bf0a3e14fc446928510ce386c88b8ddd036a43ca78ac72b1d2e3a7e25f8e758a3e1b1c8f3853e9c6300cc3958e97097e105473482bb0d8e4082496c92d1d3a13dc278872b1d2e39d4694802f1c623a3474f8e6921220bc4798804f00de027c74a80d78f9a12f443880d69d3f1cac74b802f226a41444469251282e3a5273ac92d1d3a13c43958be317c2144c746805305823916848806b05e21b3c3a4c32b0e9124b6395892d0556391469485131d1a0b040294e458e563a5c360851d005e51fc04f84b7097a1f5474a88e724c245e44e4492d9c8a24b46944e458e563a5c28985151d1a3a6425f805308ea1cac74b86c10a3a14fc446888b21e6219ca9891171c3606d46ee492d8e563a5c360802f1c623a342888e9910aa0adc3e690510a6a24b495a888d0b9e4d72718c41500a52f562688a8a922f245c7348cb50e563a5c5f18be11d3e1afc3608e9d1cea3a3478a8d8b17aa38c42388e471e62391409dc02f02753cc61558f171e430adc6944e31996a245c734872b1d2e3a7c3608e9d17aa2f845f186bf1e2a362c28f8f211a5238c4155924697ab1cac74b8be317c22f52790c91724893c5617891131e17424405e92209d3f1cac74b89171cd232d474f8e9d1e16501c44690511192420c6944f0b9cd239d474684b7009a43e274fccb5122e39a43958e9717c62f8474f8bd5896e12f45ea4e9f996a245c7348e751d1a1cac367917713d139d63958e97097e1ed4722c8c91a51245e65a872b1d2e0c0c7228e8d097e014c36389171b15391665a940d1a52389c3958e97005e0abc04f87cd20a23b9444683bf1d2a131c5848e9d10c64dbc02793a71b152c263958e97005e027c828888d077e3a543e68ee50faa239c85d8d8b00de49848bc8b089c4f1cac3638e969c333fd432082792665380e28d84bd242537fe77d8dfd9f2e40926f0c4e51e0937167b782f69b7b1b5c4e34db385ae447a6b9c4bb100134de29488f497ab2a2c74a404b80962f525edc50b17b534be286860f283534b62668f849a4b14948e544d789ae4ff2683c2b72031330626b825c939f149c26689ce9973010488e46b589ca1b5c35a4cb1807241e264bc01921c931462b481a5254e42aa621c33b07363f124d7c9b1136a1a0c4d74c319efa4c1221cc43925f1006e010801b0119307650682f8980f00dc62180a297db00dc87f849297ab135c5ea4bdb89ae4e625eac5811c0517262e281b90be50e862e483a093db00c44f64b9985760b3c6d14b938ffa3b948024b738f9a3b9485d8f7296db1b0ca754b69a7a62d5e7b192cc964f1b1c9cf888d1f2a53aa58fc6c50a3a1502274c56109d12c5e0dd939a95a3078c8ea4acf81421f547de86909553070485f420f841e4962550c34923de0a0a54dc72d0c3648ca54bc04906ae096a090c11f02420302536cd2719de063c67f4a21856e319a506cf1308720302504c03f22e2023a1d8c1c10761281e297949293e7011491d49e1855e4efa4edd20b285d057628f81610fb60adc42a80a1000a000400380b502ba057c4e249d9809a0a4c22249cda0a2147c15b88550142001c0c0909882c3414442a800702c11aae09786aa939301bc2978f18932707140a48992937b00f44de49c5a18a0a9a4dec33b0682051c78a49bb86760d047b849b9a6161b14446947f1046268e0028f02932715f4084498d89a23f2a4c5c33b0682010c79c4979867e0cec024825892cb16cc9334955897e4c2c90290ba924b0abc63349178a3e01449d44905911e1f1c445887115a120f604b833f068211fc9d541138366044a358c59521711aae2b090f08d53054c27390f08a87054c27385a882e3235c01641199802014a06bc51b0bb2129435f9148805b035c19f833b0d8e00b401f81190faa3ef414c95048233046401680d7060614cc0298663293a140c5c989170576028494f818128d62db2016c0d7122e0aec18185330232014c19d834102e2223482880a123da3ff404f8181151e2a940168581021905c606b83030a66245c363811900a625549858543258e14fc2588c0f0a320aec04b837106ea11fc03792611f3a3f94164802d013e4d043ea8fbd1f9e1a349dd831b06321c344b289050d5612d435886a90a122eac101859f043608640b8896a8d630cf419d89db13a627e41e2834911c2234441e46ab867a0cec35586b113b6274c4ff83c51249241603789051e31255606b83030a66245c15d86c70232014c04b84b712aa11fc03792610a5e3c647f282c90c8200b404f87d511ce37349b78965809a2fe24aac4b701ae1b1c4aa8c0f01ae1b1c28d92510a822a6c2ff825d1571255606b83030a66046402987f7258e2f9a331c0970cc5046659b80d7059e0462493c88d11164144772902e8233035c15880d7060604641b9837105ee0cec4dc89a3058e0f0c7ab89c8924b))) (q (ReplayFast.packedGroup 6 0x29b60a4883f907e29b46da81a524c529b641f8a6c9fb7097c7ed4c9980be3262683c5251a0d40163998676a003196c33b45e98bd23a5a7eec4f11e3133a639887a2907f3f7441f8ce9032a33da41fc18d107d3f760d18db49ebb4a5c3828f5c9fb71c2491e4f5d9eba1cda567c769159d3aae03682e9017d20d63a888349cdb3aac73986c11cd93aae36386c31d55227e1ca889e9fb3167c78c85949f97054c8e84fb182a601a426992aa9f5b163485c4e038a3600cc25d805721fa380c446888b111e219c43887c7091a4a1c0418563022e0e4c7ed858e821f0174291810e9f4b147c8f392b2956b147c0f190eb016a004455a87da9f37208c42382d1002647227c9c03b01553e062988063017a022c0468a0d02424f127bfc69b084e1ce47b187829efb0a6470648578532215a7bbc26905fd32c60c78cb09ee702cc0504f5589ee4892376c7fd10461bb279cc4e3267d3c867ca86909e031a5476549a18ed22682769c51f17261aea74ed2850a7d3a668ea920521f93a564339234912f1b3444b4a0fa56a283a746d05326b93a0602b8e029cd3045c7804e4782a63a022b2cf83229a11bc7bb87cc88a7024404680672339113e27b856485eb0bd4769430584be0c1413f439b86760e6c1c0435d88a60d742274a3b8e163d54966441b8836106451d4ddb833e065c6ed45f187a217c2107c38f041d38c641e91c681e7082c079435980920d6213bc28904ed389e15f9338940f52445034e1b88ee4762703c5251fb9378e06991ae888b013422247cb8b821f2a2e3c5c71bc523f633188fc94f7139453d4df9872a4f925cfc02d173d22de29188b69bbb14cc8fb4dcd83324e4a07bc04901ed362e41783189a53010431e82990936030c0808f8a98cf1e143594c1983e63e72604c4711f5d2f8e31e8fb697c3014417092f096573b944388c08821f1ae435982c90c82043a584c6c11b9912c623b8c18824b381c6008d5c81af4cd43ea90510ac23ef444692b08127024c6ee8b0915ca3a32049c72b1d2e319c74c84b11c8e049469480931b16035c5848e8d0a3e4ecc35f86c71cd2178614e93588963024c6c580d70e563a5c28f81251a52235c73484b11bba00d45cc44b181ae2c24746815309be1604878409396123a3406b80931f0e3a62049cbe117c6035c0498e9d16123a3402084b1096e2cac7238c011cd2389c3958e97024a34a46fc87d50fa641447de8f09111a067c9cf85ff09d617842b082bb25612cae0318fd9229d12c606b8c011cd2389c5848e8d0e563a5c6338e991bf2414444684b1258e2caa6fcc0d7180239a40498e9d024a34a45f18be102a227847234c6781ae2c247c38e8c9657436474a4b09824a34a40498e9d01ae1cac74b919f1d2a12e43da8e6916561b1c65c40938126049479040938e563a5c0928d2901ae2c247348c011b16147479c8e1b01ae319c746872b1d2e3e1c74c84b71e7238c474a8b091cd214740928d290522024c6fc8e4727663772633c1251a52035c5848e691802319c6c54f398e561b0474b4e318e563a5c3608e308d3312e434c4e318e563a5c0928d2901ae2c24734851d19723a34718809f20a222347c388d70a823a642ff8e469c631cac74b81251a5232e47188e8c9c3714fc170892696131cac74b81251a521b145848b2b19723a3470d8e31806a2b946ee4e1b81ae1cac74b81251a521b145848b2b19723a3423b809f0a6a1f3482892b5111a3e1c9ae85cf1d3132e601b84b90bb12cae09282af1a512c2606b8e9516123a34264c4c900d20a6431e8f8b28664d9c27890d696133a540928d29006e1cac74b86c50a3a035c26a82af226a319c3ea8d8b11ce05d6a8989c8824b035c0ba8d8b0e5604647468f170556144c74b8125180239a436280630a3a411c3158b0882eb1cac74b81250a3a035c01d8b2b055632e473486c505ae05d474691e923ce20bca039467063212dc74a8279272d05d62898125197239a43958e9716560aac06b91e911aa222c0ed8175280d32e61608b2b81ae00ec5958e990a2a02aa595ccb91c8e1cac74b81250d8214749cf888d11161ff477290051c361cac74b81250a3a035c01d8f17014e3a340da8ddd254a3a5414c8b2a997304943958e970a3a035c01d87d71e2e029c74c8e8d035e070423a8e1b1bba438425b84b91d2a280e0348412824b035c0928e47131f054c273943c824b263c7348e9d01ae1cac74b81251b16147c5018e8d19721b1ca3392dc9407280c74c8f8701ad32e63958e970a3e263c8f38e68824b280c74c851504163a7406b803b012a1cac03191230a62473408c937701563a34101847d024a04848434a0381ae280c7468cb589be404a501c0d70e563a5c08c8d8b0a3e280a5c9c88d1726222a501c72b1d2e17fc4c78e6901ae4acc08c91e71b15263e74e80d700761cac74b8c01052243cc46494391b1613c428a8e8d0a3e3a6465a8e470bfe32e46ee81b51c3608040f1898f1406497474a4cb981ae1cac74b92a525b932d623a872b1d2e035c6008d8b0a3e06bc0e08cb51c3643846ee4cb581ae12dc8654b0981ae32e40a98e4701ae1cac74b8f871d324d449cf492d8d8212fc170924e922f14fc8fe9154916b136c33c45658cfe463a06bccb50e563a5c48b84f7125a362c28f80511c623a342898d29005e035c73482bb226a1b1c81087cd097a) (q (ReplayFast.packedGroup 6 0x254022949b05f211343fb824300ea014c5db941117f1090e04a83411272090a226c47f13923f9402785f1089a00c4207444d976e2fe42268b208be32b1c54f8a87089b147443693a4881f12fc04193830f8e2cec447914a844f089c4e4840f15062b245758031083712fc9c1440f806a47b43e687d11dca1f1c2078bb717f22a9485d8b20881f103c1f784bf153e47a4543440f958e2cec25f92c2844f1fdc33f8227007232e41f78c14837f01ec36586650cd619bc14c802d20263ee4026949b093213c427c811b139206fa113ca8315e200c49c041bf8d961afc016837306e21bfc1ba859521720be40169067058e089c207875f15fe00d429a411b8c2e1be41b9837106ea01d425682c70b361e3423487a7081608da03dc1bf023601ea18bc51d11aa22ac5ae88df08823b9416b8e071e0e0c6c9dd841f0ada1f9c3a28f3485ff14745ae8ee505ae381c783831b27761cfc20f81c38fce3cd208dcfcb005901ee36581bf03862f1c17f86bf062e01ec5638a8723d223543e6811b23da2a0a08dc5f103b501ee018811b00f60efca0484bd0bb2222c3158ee52176106a08dcb3b088a01445fc84bf10da493a03dc07b0236501c446888b1f2a3b940ed90bb0c56106e87f8ac880f712fc03d90e51e0e0b5c3ed87e11f2a239c0ed869316121c341e7d3630793186c19fc8cd115a18c218bc44500a62fd20dfcbc70d961afc61481bf088a2fa40298ab1165a42ec3ed90511f2a3ff457b918521fd06fe0df8663165906fe3658bc71852070c19f833b05ae1494222803f17d2096401c862b037e3bec6fe8bfe837f06fc6d18af683872f1c36581c318522d4c18b8ab10cc2306c1e78b2d079211145f443cf80c654221e4cb5312f21b2c614862b0a4a11d419e8efb11aa237c42190410b6616e45bb89bd0e0e2e7c90a8af6862f11144bc8be90c56014c77d8b2d11aa3b9485d41c3978e1b2c35f833f067600b40e192e702260c5c0c081c503922d7c5a28b3f159a40ac7b990510c5622348a583c925b22a3a1e4c4bf088a2d1a18bc02d0d961afc5e381c325ce0cec4c98b5f168a0c5c347868d0ebe18ac1e790ff058d0c5e0168113167e235446f8ee5208240ac56687d7151e42ec82f8b0c83872d6c01683c9062e070c0494317862e00b2207c33d067611a420743c9805a0f244c58c371fce2c1a1e4c02d0792262c57d831703023dcc3158978879300b4a7588d51fce0c5c01681c1035a2b4ca988475088a2baa18bc04913750bfe5e386cb0d7e30841e4841b0786060401686f90dde0bfc2228bf900a60c5c58381c90ef6268461b431790da4df217fc181005a0dcc1b8844d05a20c5c22282ff15d50c5e1e186f90dde07243bd8edb062e20c47ca868d0be318ac87f444d81421f547de8fcf0d1e447c18e441b88360b442228bf900a621b220dc37306e2106c2228bd105ff014c17f8996883700b4105837306e211a417c833d067628f451b841b14720e14205844d147e217c3888f7b06910f262f8833d06760f2450d8a470d020f441e98a168d030cf419d8a4107be28622f8c33d06761a042f88a49148228643cb879d0f4229445268a4f14961cfc38592cd0bba4f5a2f8c681005a1b2c42e89110be2108c7ab8a530f2e297a488c79d14a917c634086cb005a21747ab8a530be229743cb891127d6297a2f8ca530f3a294c50e8a5d0f4217c42ee8a5890bb0cec521846914891a06016820b067a0cec340885d148129165f2837306e20cec16882f91471217620c8a4507224fbc2264681805a082c1c28b690832113442f885d1ef6240c7c892cd17be1e3c3404bdf94ba1c441a44b69887e00b410586cb06e60dc41b38375067a0cec50c9121149e103c5b4912b17bd2da621f833d005a082c89086110df20dc45b4512b867a00b42ee8617149544861c2878f14a229348df925a8d034f4c52f43c9867a0cec89083c90d01448619e833b142e0f1450c4b698f1a1e9a530c05d0a460b5c9d2476b8bba1daa52aca530f1e1c2c8228a54948f0cf419d87970f3a29845278a4716d2297276dc33d06763b6c88fc33d06760f2c1ec8a40a23b18ac889d4d91f2e244a886cedf25e1270e28684e31385198e08c866317d143fe0229522a1f3147c9d250e5888a2c8286ec51f17312f9e99294d88cff2a945758be917ce12f401785d8892f218c00b84c721c613dc33f84970932156448c4305897e00cc028851f0d0a14fc92789172706222c12f83931dca0c1405a881521b7109408a884082cb00540b282a6a1b312fc48b50858db6421286bc2b1056e346a7c6c0371f1a124a840c7090e6d37960ef908094d729ac69847279bca343c3938cf09ecf435c7b38dbea1af06240cd8daea19700ec0534de5a19637940cb8e4ea197067c0d28dbea18b067c0d282bb1b7542fe25d87b4a1630a4485549178a3e245a07fc03b01fd42ae392841286ff0dfca4a4a6b94d6393a852d1971b85427e25f9480a13b252449883091255426621493dea10f1cdc83dd07b0c05181683d8604a103018c05f469b8d3649c283cd3eb11fd416e7c893d2a0a73a5c65784bd1d1107667b1927281f703ec0ec504981520b1a822c7371ec73d8c9e9501f808a029a0c8cc8d18a6064465942f785ee460c17c46278c4e134432d5019856a024a138c42d04e20e0a803cd1700fa351a6dac23f04ad) (ReplayFast.packedGroup 6 0x68c0c0823300a6182c049877708d2054c27390b91eea1e9c21e8208846728dc0cb818b1c0a068c0c086111f0e38542348153046d08be89a8fa3256505560368197031638140d280db013606040aa883f191a2dfc5be815309c61854117823708c610bc428916882ab01b40cb818b1c0a00d40c081550466143430793471912138494d84d918b614a489a8db3192108ce307815309c6391c9298237085e08242d741558a1a065c0c58e050c1e01b40d181810a020554119809316ca054c27185710122466c2a7854d0cca19ac3144233824e3e1c8c58e1482ab320c0938233190d01b60cb818b1c0a00d40d18181146e0b9c03681551a5e35720aac50d0c1e34bc58a8b130ae205546ad81271abe08ce70084fd17b5055637a86eb0df644d43ea8fbd05762c4c58a850d0c1e13844c08f851abe35a495682431df61d7c6b0862b0a0e45fa036c2e7146e01b40cb818b1c0a068c06d81811ac63a5c3058b7b16ee0cc423281271ff208cc8068e1f02aa38047e284fd06fd0cc65bd8b7700a60cc2173c06d03160b9c71743318b82387a173c1a301260b9c21c84e10302062c01a81971c0a28dc660850d0c1e3e1429387790fb215c41988a7d0a8e2e1a3ecc73516ea2e242d7852305ae04bc3ec4571a942529c2b892228ef301443bc4527946e14342708197031638143078f8505ce10e401a8cc100a2149c3bcca3f22723c1a293c1970316381451b86350a1a13843078f85087200d4660852716d62dbc712854796e644d2293c181032e062c7028a3705ce10e43078051006a149c8328641226e1f6c4398f070bf638aa293cf550ac20aec96442e7830228dc0cb818b1c0a183c28684e10a4e28f417380750ef21bac21c80351f0a151c31a86510a0e4b0425685f30b3619dc0f784570462077c89c908a8a8f149471a443989c206040c58035032e381451b8cc10c1e2904521850d0c1e01440588547148a0afc2328ff9046604bc0ef8439016a0c943ee827921a1291670484bb1c152906286860f1f0a290c2a38a411c122d8c5b08e0b1c2611d445b8e910b664762521c50d1f0a26547048a211c251de63bc94a09483183c232938d1ff1151e28c8546947f389425d8e2a947b1cd439984ac94730abc84f406d80da28de0c581a51c6501b60d1806d0125170670085c10b862602036c19703163814036857925d5260648c930080db062c03684bf1c4522c63208a648a0f13f428388270ca218a40108f1880db065c0c58e050c1601b40c58035032e381451b818113020aec5b18b611c12356c28f88b1137b219c182848e930328dc04f9051111a26f45898d5b1abe2c5498592c90d8e35a42b089810cfa529a51bc53300a6388a036c1970316381401a81810606140415f877708ca3ebc23294970d7e28dc51c8a3d05e2424483a832524c201b413c8c4327022dd251ec7b51abe0adc8104a398f6a2c947124a37897e12f45b88e1d0c161b3c8998e25132e357a2bac8270aea41ac9344a1d859223b2435c71d06b51fbe06585b90ad2445c432886b1dc61fbc78492929437146c25e91fe942f06ec1618fba94231454057430984be0c2494b49d984ce1a7412449cd82463f62437c25f060e09fa3d4c869111e21bc3d488651dca3bba4dec51f1161268e14e8e0c9343138c5d0401b852242c400d809104a61c847d949978a3e0adc1708da3000a000488682a293170aec77d88d511be3b948208f07000244d24bcc06909aa023a488c0d3139922b6028851f006612fc9134889911a223c2bbc0d3036a010c74a410d8c7a136c7dc40d581aa01240e883570aee0432101ca0d040521b601990cf2585196603986591e31218653d805290bb092c338480d8d8a29823fbcf850ca650123f3c6c327451e3636383168e93139437fc50f1e09142e2858d3681f71c9406180fb21351be615a8fea8de714c472246ef855e268c89a4681a53a030233fcf1300d61d2210ac21524ad19be10c85dd10c2496a330c39104324954533462382de3e7a096c12d25b50fde1fb91dc8be3147c28e8ce68a030d042268bf489f312ec9a244e980ea133e270933e896303f40ac43418e560d021bac52511110d066108bc714222f1c016812715fd05c65e3817109622f1c2678375068230045968a2115ed133e4068bc686eb0d0434a8bc700ea0dcc37984e9099e0a44272862286830dd41a044e9978e11340b88be886eb235c5e34341868200b42588c29233e2ffa1a0cbab06ea2f1c6008371040e00b42268075067a0d045fa8c21166e4d5c57f803722be2e040bf84e322b112c603a8f38889b27645e3440f8c822c220dfc4db21e101d636c840f00ea0aac15b82b515be024c02281bf0cd62ff2207c2b100e90bce2e784b080eb1b6403a4243805e12ec27492c880f700bc03d809e844f3ff476e8efa80eb1b5c03a41bf808a0b14a4d411b85ae14949d2407580ea308203dd05705e501d603d82790d961afc01686650cd619bc14c80750236272411381bf150a2a3a113c053168e262c33f41bf8d7e404c5428b4d26fe2b3208dc02d044e06fc12190131f720134a4d849909e2046c27c4243976e2fe4590851d05ae01449d24227958e2a7c54382d723d2362a0dfc033097e103c9c1804f25de2c3478c847f009214047f240758d7e1b2c03d86650cd619bc14c81bf06e609e41b88375044e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xbde3ce821484e708543ce892b0ac20854282848109f611fc13986b30cce1e7c98f42738f260852125c37108e508561258a5904e6092c495894d00520074011802712960e543828739121222fc1cc893705ee248c10a893f04321774301421587b61c1439c890111721e544a7841f0bbe085449d85a312410bde125892b04e625341cc893712960bdc4a08795129e1c141ca873911fe3e449e742f7849624ac17b8273129a0f7c4988399126e0c34497894b0e0a0e5439c890111720d2c2fe8fd10f4e0f4439185fd126e252c49a874308323b5c92b8689237624ec105868706d612c21e8c3c30796409c49a439992962534382824b12560e5439c88ff1f2209cc1a58029003a008c01387970f42253c49f909912524f4c49a83d1125e0fb41f083c307ba248c217839912650fb639f8705072a1ce448088b91eb23b5c37d893312764cb449143d189e600741e843df860e24dc3cb894f1296109c1ca870520f21ce21e8c3ed0c4641221a4c5cf108d0c3e2e7884285ef2534125892b12960e542d2873a84e7092c241848104e60bdc495894d129224dc1c687a512961cec4858f4f086a24d47a0872108450bde13982f707f216844a642f784960c3c17b892b129a24c412f8f5d12950c3e1398399069610b423982f7049624ac4a686170f46252c52e8f5c85ef092c495894d04e62524187892f04a21a0a139c24b1256252c1ca894d0d3a24cc9fa89011e9a0d244b4824b12562524187892f062642742168933129a0d2c282802309f60f0c1ef83d1126a409c31180c105ee09cc17d4969849624ac4a6894b12664b342d2c8ff1f2216947ae496780a6346a4b0c6c11a450f7e4a6893307be248a211c68312990c4e4958949062624da125c423129a092c4a684230b41092e12586828d13008c27d86888b4316844a4468392861a0c4a4495f80a639b245dc7470e2322ec966426d890611fc136445988b20b1a1a6c38b06991a76388870512bd1a063408f128d0f00a400e8023004e24dc49f821b1241108e34384230f2e253a211c687129a1b2c211842b0cd619941a5873f12c23ddc4a289431262276434e902924e125861a58a5e88471a1c3358797129e108c4b4896703b22582211c66b0d0e1e5c4a7873f1296250c49a842327b649ca52fc02309f63c4c50686cb20ed1a2660e82fa8d0f1a1c1238937129a24cca94894a8d0f19ac4a689430d1224ba1a5c29306951696241847f06c6097c1308a5d126225144a78ecb0d2a497a1a5c94d12561b644a4894b1bf223fc7c88a5f06961e944a78fb512620c7c2d0c687125d0d2e49586d91292252c6fc890b1e9e24047a68483090211fc3cc8937065a10d476689350cf219cc7a085a50b421c84490893b069624ca52fc94d12561b644a5870506061e8c91e8a5d890611fc12f826112623b344a24a59803a008c79e4435871a10641e5843494ab00cc98e4269980209a2119c2ad1fed072e0e5823290c33004430486f871a21ba529c037091d294631a9140949f18f4811462784de189a525c0432979292603993b08cb314b432c4a4786822eda2b3c4eb0acd22de01788b6948b1b04a6a4a4389ea5292237c51b08dd290626f8d289023066c40847ff806250d203ec20b00f9116e3ff8f328227044c22d4a3f897e330a3f9c2671261151e13083c50a8d18a61c786290a4e097c4a2866512551c8e1f9902686bf11f424087230b150a161c987f284b300a400e871904b10a06142835f050128de1bb93308c03180417082d11af52606398874b209920de41b834892370abc89249138a460cc2482c7db0ffa208c48d465b8d8a51fa136c26d0cb51a5e4a28697129d096638e8258915b138c04644d98bfe1362427c933078a24d2420c801111520fe01988ad091a123c28f890524a1201e36294668fe7097c3f7d0db0fb3205413f45658972148c2b2927c8f9f1f3c45b47799fb6493a1d2d2110749022613c812f01111dae2b492ce8e2b063401c87ee849f00f40da80a6848b0914127802a8dd70b8496a455f9a0a33d40c78d3e892b14442bc84948a0f4094902930a850f0dac1ad828683e307c4a6641998dd6141c0ce81a1033233da27ec017003216442af84fd095d180673982cf1b29046e36182bb02360b5c0008bc086c3186c300885b06c2092237dc7050e7e1daa217c42f045211ca2efc73f0bbd1146189827f06c6114237ac2c51f750c5e36183170d251baea47850719d6069c68a46e18ea21dea283c6e11bb6141c69346e1a91e3432314c115083a21021fdc3fb1eb510d6189844a87ef17b4795416f82de10d41fb462387e6188a1cfc39f064611ca307c39907f211ca2e0c39108a23d7ca27457189ba3e2a2a7d2e1014115361cb811727d21fcc3fc83771216163c370873883570ecc0d58807109d031e8c080c68a8f1c5455045278e5a099c86d42738d6609cc35c45078336068467744d98a3e2e4c2a04439a1760b5c29291aa86630aec1678b99000a00041518edf122509a676c82692039090e1688f030632082611c8a8c837f11a47d7418b829216040df41558a3e4322036c0db032e062c01a8e0500da055451b82092326322c1218c8321ba0cc462d8053190d0cc689a87d51f7a0b9e3638be684871ddc0938c870af22a42119c61127a9082610481970316235c7024209946e05540cb818b1c0a) (ReplayFast.packedGroup 6 0x9a014c01d042a1e444a7894b00461904125801d042a1e443cd841f005208dc1158747129224cc34b87108053252c014893316ae092c20f894b0722008c320801d042a1e443cd89490d2e24d43bf92cd243e1b8c47f83d5119624bc32483f50fe500a6125841f129624cc1c883c5243d008e4a58023042a00743cd89488047251401180290496007410a8791129e24cc495841f259a4f9c48383d5109e206c49783f5061224c2014c02300521ccc125801d042a1e443cd85050906120427d826d0d72140477980a9126624bc1ea8f568153092c10a83f5109e024a014c24b003a08543c8879b00f20c4c11b826d0456253c4998695083222ea013c313048e08da011c01d042a1e4412587330e3a120c240833b0e021d44188873d08fe008c47f8f91129e1a6c3bf8f011261008e9f6824a803b01e449b801d042a009c2f6893b090612043b9876d004624cc1c28029078a24d419e816f0e0224a439a893d1ef2252a014c215003a1ddc0494027803a08544918777004624cc1eb80928047085400e876d0ee61ddc241848106761c041b7886b004615f492640238a0613cc2048f6c803b085400e84f301c602ac054840b00f2120423f89370046252c3c78729004e24cc1cc8333259a1d440b783f511fe0fdc494893106ee24ec9988629127a24842cf88f8804f038c011821509e6007405480ab0f1e253c03c89370816252c38e840902061dec490893b0e7a09649f940238052009c00e8023127e01e410a80fd12660cec38e89810f5503f603c89370332085400e84f3015602a420580fd0455038e0ec80e2845309444a141d98052009c00e8023127e01e41818215033224cc19d871d130218fa0ccc079126e252c1c88215259a242c7a78ecf118e24a449a816f124608641eb835c81fb0f1404940e380f224dc071821503b2102c04980e303b203f40cc820b045208ac10a840b126a1d440b783151252250c20e85c1129508ae10a893512920fd4185893084530f1411480fd042a038c0ec840b0ef61d2c4a4821501c607641e281990416253c49993d30812091c48e891f124224ac40c8f4f071e11420ecc07901fa40cc10a848308fa120411b8a471de6076438e86e10455076607e823700f2085423e8a47005200743d589810e32096a07ec19901c608543c7824b04e619940ec8079042a120401184fb073205bc11a80fd139a252c494893b05ee24f20ecc079042a102411a824d02de0762188c41f0832258a0ecc94b129e24d40ec894284e709cc10a819901c600a400e83110e3a102408182570cd243c2188c27328b90bde1c88f7884e70854071840b058d040e081827284b3107c9ed41998332252a11bc92f06222522115c093125e0f1c49a41998332038c03c8215045609644c087ab0d7e08dc0c0875f090611f42408ef3171e2e5c56d82af006e3f8a11bc22b046e0b1c4974237846e342c15e8092846f0abc15c8d0c8457085407180790d0e03f42048941126e08541c88213127624cc5338929120205bc7a68935078a4f8a0ccc0e3033208a610a871d1265066610a877503ba252c06d87030699038e03c8215003a009c114823704561c0c38d87750e3a45440cc895112b625744ab80e3069908ae03c82290d0e08dc12c821512462ebc24184811de608ac380425980ea30ac5cf424b80f224da114c22900f2140c23e8029003a008c0138937124624fc10c824b00ea291ca35894918562e7c4dd86c70abe01b45a9424b8052009c00e8023127e092c03c8937124608641e18215090612047798981129e252c20f8661175e24ec0a4835f04b1092e3ba821484530854281802722ae08a4536892284530f94491407980f20854014801d0046009c49d824b04160bdc11481011eca248406d894b0f3a1e7c1cb8949127e153449e8599127214e4302873a845300a4013801d0046085403c893b04521c6c12582590bd624fc2e58933041641ec1a542f7842a0f0c1fe89331eae252a12cc47d003a12040138f710b15092e10a807912761c6c114892309e60074054825904960ff449983c308fa12043bb894b0b160e2c06d8a3a8497120c240822b05ee1c041b3824a85ef0dbc1bd847284b313cc00e8229015201e410a85050906120427d83030f3a1e4c23884670a0224ec49189490e3608ac3808733258a0bda115c503004e1d443b6817d07c908a61158229042a0e24996871b04e609644a580db124224cc49a892f072e0f3451d4259842a100ca2c422b842a01e41154229842a01e4114822b927603f607e822a845308543ce83d100f208a418f893b124225244a58931265a0e5c7bf870b126508a610a840304520dc41cf83d10906120422c84730c1e0dbc1b382590e021d441ca439f88060c8c22c839e87a308543c9894e86e3085420184f306e23c8c1c4932d0f2620d41ccc94f072b24cc49a8f6306950e2603c893a86e301e410a893b04571c6c1394229845208ac105821500f224ec4908929265a1c6c13981151266036c1c4813f0ff2242c1a5d2cd129509ce23e84810bda162a03cc273042a1e743c98949129e252c1ca87091efe41144988935085a01e217bc697187d09ce2b08215125609cc3c9826d05ee252434b894b0e121cdc47f88cb1f220d2c4a1866d042a008c3cf848109f6169c4e685b0869709b44a282150f26253c12483630f05)) (q (ReplayFast.packedGroup 6 0x1da415a8309136a1afc1978793021d02a61ae839107160d9c72c83c707aa0b0c86581bb1c0a16e405483950fb63bb414e8c0a8153381423b853309720b7c05443d5807643cc16084e700350f4616486bf249d0b7e16f9406878f393c1dc8e648723396471e839107150e1628f8384878b412c44c8858877312e415642d9a966290c3b6857b0be5092625c82ad056a017428d847728ca493c446888b05b23e5442388710d1a1a3c2fd93050c5a18bc124876322f50ab68de9205280d07ae16b924e83870ab416b82330f723c3441187e1108a20bc4718d251e0e16f49dd86a503d6070a1d7c67d08b50e7e320953287330bec1588fa50f1a1a4c2ee82c5143d0e5670d8e5287231b1c1c484b91ca10e2e1b38d768713146c9718ec6870b4094902880686cf021c5ec836686f70b0c19e436786ce0dc665a835c86df13b4a7e43678a66014c728435f859237921aec087193d0d3616886c5261637744468f9510464164349434b84663812067c03300ae11dc3b482b507ce18ac317862d0e4a095c789823905920a8c86388250b6e16d42dc886910ea1ecc3739117019e4a1a19fc73309fd0cf684880170a621b3c37980ab09ee4b1219dcee5186504f62e287cb0af2288c3b885f8810f04f49c780868673015c772887125e22aeca1741ff93b6099c25e9381122e0e4c3f7413d9ca204f40ff430b8a3612f423b83bf13b63bd430c9381111a222c44788e1108e21c43e388d30aaa4a1c52a88a7022e163a0ffc0871cb22de468b413f8a3612f423b83bf111a0cdc701413d9ca204fc04382c1008a4edc702851513e6060490e93b91cb2146c09e86bf11664c4472c84770a36015c01984bd1c0a172c30188bd17522eb40498dc71ea20ad427780cb03fe16ec2de823d10b61d9c31783e6827b00cc022851b097a11dc1df89db1dea1864188888d0e5a18bc3168339019604f209fc13f1ca10a1616082f10a6219fa09fce59010e04fc3608e59010e0a4c09f86bf05820c0c28d8e670616398c6bb88b3262200cc02b851b097a11dc5d48bad066e1f143ed8a5501064bc414291d4866f219c918884686170bc4194416b823a0c2c0f6413f897a146c1df888b10e24a1c77282c10606015c23b8533052604fc727816b1ca6017ca988d6f249e475442182e5023a07b42da830b9012228c2c7416b97222e5c1df888b1dca22347ca89db0e5a0b04181851b097a11dc01686f31ade1be442380b523aa39042d985b90062077c7028cfd1b7d04fe25e851b077e222c4389287111e1f1c4ed804500ae11dc0198ef50c3229549c0862b0726045c130825704fe08e440e87bd13da04fa043ce3d0d8e3964043936502d5088630d833f269105ae11084bd0a660c2c0b58d0f24a2014c4458cd91dca409441f42218a3612f41108337172a2e4492893b913b622344458e410c863e5443882b90d1a4a1c5ee870d0ec618c446287c10aae386a19bc51b097a00cc30c94650ac2222c44788710f8e4a1c96f8a548443146c25e847704422e545c88333a4a2276c446888b1f2a208c43882b10a6e53644239349250e1d04386861b22f50886199851b097a00cc77a89db04424e02199c4bd0a66394c029883f1af10c4602b851b097a11dc1df93811dea223413c862b241d021e72c831100ae12f41998d0b1c760cdc71b80870d8238fc31e84db25da279c13c86852275021e01784bd077e176432f888f05560af40c090c50f8e021a19bc02f171a2e2c25e853300a644a46b588b7137a0eba199d251111a41448448d1686233964a0683111c790c7e05a83be8627146c25e8f1086230c4418986950a3611dc18f8033172a2e44363925113b622347ca88230562211c29b94d9269216dc2da87650c3642da18fc6c70d2a015c28d84bd08ee4e041df89db04fa2234445888f1f2a219c43887c7250e020408b83151722211c29b94d90b6e16d43b28a9a862b3bf477a4313862211dc36383bf111a224c4458f9510463f3c18a803306250c563638311097a146c1df888b10e24a1c02b888f0f8e020408b88931f9e223443388231f2a4e0413e8477062618649ff856311850c4e729953129d60ac416882a50a6e3814720831b074e1d7c16281bb08210c4628d85331c9e38ec029925123ce35d2043c08701250c2e01780331a1d02d6028851f1116223c77287c7016e02d4961915505ba0b6408a8820861314fc17bc88d1f2a1be213ac05f1cb109ce6008c99194106b60d693fa84df0cdc19c87ae84db3e1c6c9425b8e3e236a094c1cf243a02542e280f0823f39c4082c0531b0103c600e80d300861c1c0bc8de3040e478c08f812922a20ee408240eb8d8610e2001c0f1000603aa12cc4870f69094642583b2849700741378275005508de03792610a5e0b2420784b4846b0fc4080422b8bfe20ca114c5ff1f49085615881d98f1a1a320ccc4bd05f905be3c2905c8207146c87e91f9094903f61ed866e81c700cc86c40a99d863b146d48e671da638d203ccdab012606546e840299706536a013c4690125008e39a85a6803b007403c82150a0a120c24084fb0f361e4412580230c821acc4a5839100520cec38e80271292253c34b841f0152112c07187010e7a1d443bf8935123a0f1c481892f289e08a2071cbcd0526491c12886728153217c481824b27da252a013c0290496085400e879b00f2) (q (ReplayFast.packedGroup 6 0x2254409888f0f8e222c438888d10ce20ec23b8a450a7215346318d5f00ae05a46a781b513e613d490d81df0abe0d9c6c2455f85263e548258dd90c5604bc34588470bae087a2a6c6c10a3617fc9ae889311ce2d7444a8813111e1f1c4458871111a219c41d8477148a21dc2a38c5916160c4a2a3c4b90bfe151c62d81b513e613d490d81df078a31841b3c1a102e60d9c10f43c585260f122a3c4b90bfe015c9a792f50ac204bc5d98a4b162235742b384088a7317fc28d8539164e10246bd8c5f1632159a29cc50918c6361402b8169214e353a284c4b910ee13ec6a485059a9a140e0dd94de89f701148538c61186a357207ac5ff0a36365443b928b1ab2223441d8f9509f631b414c85031b0643cc85380f51b1a16e420445038d8e2c9c6c682c506ae4db4a6c44fba516223c3e3888b10e2223443388771ab212e42ff851b269e0fe42b08b2717663632276cd911b4e12e4a03888d1f2a219c27d829909da35fc16085030c56076c24780391aaa1ec415a8d888a070a64392858289db12e4a0388931f9e22344118f950d82011427683fd29b2362411c862b2a7113ee25c9407111e1f1c4458871111a219c28d8c6900ae00cc9a7928702d24bd424781170c5e45d2258c419072903d66ac81b51ad103be043853301de140c2ff84fb0a0a351c02f935d111a01346908c550c7a137c03180f505324d9c7c584b119f1141627d80571436223c3e3816915ca33e227dc53309f610e4699450381de350a258c561025e13ca077c0870a06503428d85330a0a142402f84390bfe4d7444688231ce212c40cd82d101dd14262998eb10232334a282c51b0a66015c50d888d111e208c3e381690a0a017c21c84b18bfe39c46f38b2701260b1425845059436223c3e3888b10e2223443385ff1d6211fe299847f00a5140ea0685331d8a10e475640ef8d824d7444988e70d463f3c44688230fd63e5415893531f360ff429b926d06360c649dd8005001e174c2a380ee81eb025c03180f489ff18f402b8a1b111e1f1c0b48a8519f513ee2ff85331a6a4a2c0298861111a222c447830318ae219c43887c707f113ce3f5882307fa03b600280ec89db1b147b044b1a6a60ff43158239152d120e58b8c74890332a443b8c7288ff0c0c1fc41358972112c8aa8211026a47548ba8c3088fb158400143e98ffa208c1f443c7830e0f1a239c4b723b50e161c2851b0d8212e4a03889311ce2d7401987bb03fd11562be921d0556073c36085150a3611dc92185fd0a8222347ca845488b311648d18dca88b31b041df888d1f2a15f422ac8fb0b66386a228d1a31ce5112e02e84b91fae04dc3e287c325ee219c59592d081f3099c07c88f10c9110e602f8052886b468c651431da0d23e4c13c82ab063910be3638960885b47049ae4165904605944234427a07222448ff442385ee4e7a20fc229010d10766008e70811300ec031903b20160b240ef83190112087a20cc2c30376432a1e3cad103c60f1a208c62b073d0e361c68ef910dd103e178833e88131da480a4407a04a0b5c3fd4403897a0ab21fec2d123910fe625c805700663a04a178083101e123a0ffc05d280e1b04445924f1dca07fc8ea43f788ee00cc740934f04de45ac9984367825e0d9a1fac01923c90f8674d91bd1b110d9e2b08a4a86bb12f462a427380763e0211ac4dd00820fda0d5c89d22a5021e72c8235010e1b3c0d585e106b905ae367867a810f08d4043829d270a06aa054c6c100ba146c23b940705be493c446888b05ca386c77288710b6a47540b584a2810f08d4043853304e602a46238c5d132e328211ace3d06ce0f8411a81ab010e0fd21fbc581029a3edc0488c97049a042a1fac02d0c7a0fd426f8101053240121fac91318b90f860d58087193e0b3603182cc848b0c6450e9102846b0d9c11a83e11ad6265c71f401d803a09121f6c01d21dd04b600e812c87cb00743a640f7803a03da179c01d0a1100ae00e802a846b0f8471f808703560d9c17980631f0e38ec360851b019a36ec01a936b25120adc11a40f5803a137c0208299011e18f49b380f5047e0906120900087c3021c0d5836705e613747c386c7055e146c31e82990cee19047338e6307c2001441543e18d8e146c117823522690bce6498ca10d8e0abc28d93650c7a32745428c71006a4dac94482358a6a0bcc3e6410189be18f433e8299059a50f4823936721564c3c27a84f7020208d41ce840710a2440c3c5875c87bf137c31e89be859b137c20941ab86ce0f7c1b383e11ca105864118f950a6e058442382a3054e175c16681aa87c30adc299805319721a643638d6a87bf2de472843d78d8e51fa13bc2c923721154230885104ee50921e3c6ed0fb50e56148803f0b06268c932802121ea1c9210bc03d042d0e46985888d0717414441186ee86e30a64a2543678152345a07dc29101f502a6054898501520e447c3835c83d71b140f540a986e20d7401d802d072202a41b38b9b07160b0c273829d0d9e114c22a832e87170d741c883670716147c1608e571c861da4725847529fa0ad470289b5049e37042b489ab0e36162c37b8f2a86cf02a41ae839107160d9c16190cb0376381473185b908ee147c42387db1dda0a44164922c86cf39441ae838b072202a4160836681e313d407843678076398c25c851f015613c427b82910126) (ReplayFast.packedGroup 6 0x49410b8135010e0224a0686cf058209c40d082b506c21da4149888d1116214c7908ee50c563bb498d82c9068644bc193427184e20d8650d928b197909c61b082930d9e0b04181805d008a146c23b888d1116223c43388471dca21c43e385b31dda475416481df064e486c1388421037605ec0bc83eb29e5108665781691bad09c62ff869510ee09c41fc848286c3017455a836114364a2c643436185260b04181805d156a17fc34a888b1dca3bb41648111111e1f1c4458871111a219c64283f91c2909c627b84f1097221049454217826a021c04485ff042e32d47d28271251639c2138c5ff1f4a32d4738888b1dca47540ef84770a36223442385b30bfe3e9402e8ab510ee384490d8dd2842f503402e8ab50bfe1a5428d8477042e2234445888f10ce211c77288710f8e479c2d991d503be09c46518c8324361202138c3f902d2382490d8dca842f17fc28d8a1b25164acc6514089826a146c043802d0112085c092c8c909ee13c4879818105220b042ff80450d9e049419792c5087e09c484d8413025e12dc213822484e30084032827104a5085ea0680f5042e286c9458c62842f1a5418185ff0a3611dc446888b111e225441d886723e221c43e38813042e0fe46c9421798c62a2443b854718b10226a068087026a085c25b84b9067a17fc28d8477053241a46bd92b3111a211c8f88088867b12f45d342218d8e088210bc135010e146c8ff888d0d2a11dc016833d0532211c8f882171ce202264468f950bfe1b1c59385370562175c71180891b0a1b2c16281bb1451085e23b851b23fe223442385b323e2208c299811910ee0d846ad8d4b163a085c80c840286c311dc28d91ff111a211c2da85b723e2222c43888231f2a17fc3638b2729b214dc158862f0ba63eac0028001054e0a8c252842107661cb41b0884c8113225440988931f9e14c404444538a3647fc446847723e10cf609a80870a3647fc2ff8695067a1b1c738888f0f8e222c438888d10ce14cc02983f918bd0cf609a80870a3647fc446869508ee108c8f8833d08a603ec34a82211979114e44787c7111a219c29980530a110cf623b851b23fe22348f88423111e1f1c4338533067a32f4738822188ee146c44688471f2a536429b82b10eca174c110433d80a613ea110c88b10e222344338823285e4d3c1104135810e0cf4a068045005a04d425b84b9097a2fc465d829908a639bc09282ef078d114e14c805d0a361b1c44e9112826b01140168135053210b4367812511920bbc27884f7258a0f1e2738452878b0ad41e34135885a04d46678ead0d2a112c6fb4135999e1a5428d83c51c66078c56887db0fba3b9443387c7111614f4756803323c24d3c3178134878b1b3c0da80d313e613c427a84f702fa2004087902710ca0f14756430b80660c2a216ce751d050cf6a06802d067a09ce25b84b9097a36445f8827319750cf6022802d067a0a6421682c118021b3c0928b3505de0bac1ca8e2710a25092216c02d085a36445f8934c885b0a6429981191afe1b1ca32888d1f2a3baca6c4403808a02540da80d30e0e2b546f183a710a20a9c11c802a86cf1b1ca32888b10e222344118f950a3611dc15888470a6e53642dd85bd0e1a18b4a7f433d866603d46d243338d2a146c23b824117de2fac65d8e6f0d8e0cca120c53300a631a46bf80330d8e0c2a0b9cd6500a63882092c299058248b207ac2c1067903be7ef91628037021c077801b01ea04940b985ff085a021c2ff804d09fe18f462b84df05320d9c2018d2b057e4f846da82408807137c31e82990a3646cc21143679f4a348a0b9c12501ea01346a2863d055a12dc25e849b18a62a1414c8cf72786158468f8091204a04bc27987da824b03d40268ce319ce17fc9ae863d111a20ec3f581251882137c14c93670ac205cc66e83670d4e0afc66a87250186066c0478343025e000a1b3c63d09be4d9c14c8ce719b60bec04882d10b462702092c63d0d820e1c5428cd481eb03d40928d470bfe10b2127c6c1070a0e1c67841b79a020e1462241259a8a0ee469840f58a3611dc6718ce719be17fc3608a4526ba12e443b8cd7111a3354433854d19b6108c66e81b70789006e043940d01ea04942ff842d0035040e64383871b5d03ee6e583871945006e07a805d024a2ad461d8367003638941148e73058212c200dc05d156a0d9c14c85ff097221dc945810311161cb47728eed0592006c6dc8ec71baa0b0420c83291bbe1afc124401ba516222c7728eed05920d9c14c804508063a1c16090f3049e429c194801b0cd203ea201cec925150d9e75885ff00ba12e494581031d322234445872d03ce07a44338ee510e23bb4982826707ee334a092c0f5008a3b1409283b906ce39bc16090f3055a12dc6c3801a86cf0a64360805d0a36409416b87e111ce2c24320911d2a6504961dc8403197503d628d847709da03d43608a4506ce0a642af82c1024a158c2588d5e8ac70b0443b84b11a9104961608303049e429c21181248abf146c23b8a450abe357c6bd8b271b0a0b140dd821705f618046a782b10336287a2afc5ff26ba223443b855f0a72352a2afc51b08ee2914360854d1ab6085c2118092842f06d416282168a9b17fc9ae888d0a7312e44118f950d82146c23b83fd108e14dc00285d30c310d9e360851b0bfe4d7444988e716ba)))) (q (q (ReplayFast.packedGroup 6 0x2d0414682c126f623246d684f1049231bc1498325019e3522192c3851b721b3c9034249851a040c022937b1b5a0b0429981191a922d0459e845304910a36081853300a636ac73a8d4880f3082c081851b08ee01e414682c1052611449419464851b11dc16f828d1ba501e623b80450206146c299807905824dec8798435064a0464a7e8d4c864b0a4402e8f4500421c94129872107f60cbc1e8832488a70a44228c6bf240d10d6a7e8c7480f3040c299805300f2263c62c407988ee16e4081851b086a2ce403c84ef012510d602e85b90a364352212c8cb06ee1b92146c6c7051910868ea8eed0bf64c142128267023a07b491f880887ef11c465843eb9ba6040e768810284fb00cc02b851b0d8e49449c086191dea222c447827d0e2621c43e392871f524bd21f0ce751cdd0ec673a8e08844714cc0298ca91cea31a2068d07301a1040e04d849f0036263c04d849f00363da48eb833d0206088c8eb8e75195639c428d803300ba026c24f801b0416036c23b813f0d7e22cc87e833717922f143e287db10e64bd404191d51dda17ec1c98261022a0b747a44103a3ae040c199434998be014c65143338a66047a081d1d7020614cc65e831580a631aa081c22302060a7e34a80fa851b146c29f888b10e24a1c4ed888f0f8e2234433803328624e0408b827d0629088e08191d70086026c24f801b038226ec111842d04e712e425e8cba844709cc19941479cea32a2081c223028e0fac04d849f00360704021851b0a66475c4dd828d020612e465f8e6d1ce63654865805d1f960aac13c860127490a360298f25197e2fec278900f239a0a7c146910a8207026c24f801b07d6051c08183491cea3a1a1a4c51b1b061b1c59c83091b19040e2998e8519a22aa475784b90232040a0a3c1470447026c24f8f690035051e1f591d70136127c00d81c10a3614cc23b83e1044612dc25c814707621f248278c87194616e40a48bb12522414a0a3c349028e328a1a4c6c10a3611dc81287db1dca3e5444592b3069214da1d8c4b707ee051e0a3943c8447475c360809b093e006c0e080430a6611dca0382df11263f3c1fc83b10f92014c64380a71c12403c86682ab04450fe610580a88763501c446882308ee0b7c021809b093e006c0e089bb07f2317c58e8d5b0762432c27a82ab08050fe6a03888d1f2a11dc16f809b093e006c8eb86c129d614e4631814707f10f861f591d70136127c00d81c107c212dc25c8cbb1cde413c8658fcb1b220aac13c880c87c314cc15683e100a63ab21f0d40711163b946348d7f21962ce4155812507c10fae04d849f00363da48eb853307d610840298eaf01f639ca210d1d707d6108407d8e86884312f47428da7107e3aba1f5c4bd0136127c00d81c1008614cc23b86c107d602c43e48053014e0aac56b8bdd0e1a108416f8769084f2ce470a44218d82276c321872d097a501c446853302e62fac70d86310b7616f488843eb897a501c44787c7111a219c02b809b093e006c0e0820b0086036c23b83eb05be052405484211ab63f346bd442188ee12f416f9407111e1f1c44688671f2a1b0402b804329d60fe401990172702034c13c8dd91ab90fe66af8af91b090fae25e851b280e222c4389287111e1f1c44688670d820fac6bf8d9100661234247943127021c4c98b811704fa1fd21f5c4bd280e222c77290bb070a39ba092c49f0699040e73a8da681f7088492840aba34602aa077c057006204dc0778168815726149dc8045010e14cc0558ed12386040c0928e6d01f5049625c8125055a32b2092c38508963752081c0b10d8e1bf43008103297e09c2055d3b9008a145404381251da202ac15583eb1b06317c5658d4a87d70fac1fbc4b9097a318a1f5c6c706c20efc1c3834d18d90efe1a68d5886c331841c38d4c824b04941b0853300a6257c1df8ca286c314cc0299251197904964498fcf024a14cc029895f086a11441c38458824b14cc02993b90d8e0d8422381250b1237a41c38cbe86c33a3c22a82719bae0e1c657412588aa3ac2044ca9d1c45006e00d8135011200b414c863d09be40140804091858e2902044c135010e049400d808901224a2c69940918122085e25c8d328123085c4458ee50a364e4443882990bfe4c14273809113ca26742d189eb113e278a10bc5ff0a36085c9458cdf18024acc68d42178bfe223444a881304e2085c6008ce484e30a6401f802d096e12e45768cdf017a018c83694251e7e04bc17a87272359085e433851b174a18ac10b8cdf19b621dc2458b2708a633542b08cdd28c6335a10bc5ff0a66014c9a98d1a826b006c0448c55097a021c0928a1b111604d400d8089042e18f402684db093213c427b86cb1001085e62a805d0bfe146c25e8a1b2406223444581e703d2219c77288711dda4a1ca1782670e5e0fdc6994135810e04942ff801b0112146c09a8a1b251647fc62684b70c7a4acc2508c48826b021c00d8089024a04d44458871042e09c4320942f18a909c614986cf1169085e043801b0112049409a8c55111e1f1c092801b01121a54043805702d22b941108cec826b223c3e3888b10e2223443385ff0d2a146c09a8c4119be12f402b816907f250c466a8b2708a604bc66e8af919ad04d644787c7111621c44468c5510ce17fc34a847f1a65049600d8d430113146c0438135042e) (q (ReplayFast.packedGroup 6 0x145408285f70ebe3b1c7cb8536820b17f47d24103820a02aa067c4b727fa01e2055d40d0a66033c08f8079015606f42e285150a3618242fb875f0d8e14fc4468f950a6d033e73a818d00f202ac73a8bcb075d01e603c80cf0136127c00d898f096e404c13940798136127c03c8103003604d60d790f28207026c24f801b0a6604d402980cf0206146c09f8d7f1aaa1b1c01c853f0c32222c447856110e21f1c4c78f3b044504fe067842c826b026c24f801b00f21f240678135281a364209ac0cf281a0f82067c09b093e033c00d40dd8562017428d86c721aa3e9476385cf1f31033e4c780cf281a026c24f8135008a146c2998477093e4dec87981af015612f425c81e520a5033e04d849f026a0414067401581ba0052082d40d0679033e105940d019e1f240d78263027e04141328d7b16322c6c6c1831318bd099617d851b08ee1b1c29f888d1f2a219ca7591171b0a180416281250562088629b85d7143d04162998695044204146bd42218a361b1c29f888d10ce445c1108c62827f040c62c8d4f1a9600cc363813e84c71f240ad820b0a360174131827104ca180488b85690072219430c86c1030509960ad820b0d2a39d40c1886504c909c605b924f0fb61b1c4338265a22e39c2131c1031cea374a0f2d4fd190d07869da90b8831b0ab474341839dca21c421041698b0a19f431e8575093902ae03c8515119202aa077c515039227ca055c0ab04e23842055c079130a02ac0c6827100f24ee404983eb030e015c28d847701960e1c0b480ef00621b043e287c304de00543f588710ffe4a1ca1783470e5e154c132861f0c92233436f85bd09dd02ae03c8515119201e49dc827101260634146818304fa01e428d853308ee0a8405594c3056a0eac2de85bb03c2014c0f29407111a222c376835f27b107967c38e7283c30eac15a818316362c646c19407111a222c7ca88230dda4f6434981db054e07940f082630ece187400286e71b9a0d1442440ab841602aa150c271012606341468183019609f465582b50756360493b91230592077c4db428d84fa09c403c81030a6631cc6a580531f0e372a13ec18d00f24ee40ffc3c50125063613e81ff00f2127c04392990a2a072428d8477012606341d584ef12fe16cc7978fa083ff01e48d1853303fe09c408f41ffa81a09f4138828d00620a841848bb9176a07fc739430985420a3413883851d0d0a8603c849f010e072413885010a2a182c5e58240851b01e424f80870fae09c4655427d80f2127c04381c90a2a27cc1f582718542146c363853f11163b944498fcf111a214c4118f9504fa01e4184807704e21b1c24f827d010e0c241c3830302060a32138d3b9008a1b1c24f80870606040c5688271088e30e40c38324861301e49dc851b0d8e14fc4458ee511263f3c446885310463e5413e853306120d84188830b1c2a046473a8d5c861701e49dc851b0d8e14fc4498fcf093e09f4043853305722014164830b023249dc1a68e2486170c0c18586c70a3614fc4498fcf093e09f40438805187209e444688670072123c3158e7509ce0b449768d68862301e49dc80930a361b1c29f888b1dca127c13e808715a222341b0818300f23e54411885311263f3c18488670a2a111c61c8279063a0ae4136804500720c4424743618606040c1b0828d851a36ba1b0c07904fa146c363853f111a3e54411885311263f3c4458ee506124ee424f8087020614cc56883611a9a04646eb436180f209f428d86c70a7e22347ca882310a6224c7e7888b1dca0c2424f80870a2a111c1b0831d89ce0c721b0c6c70a3614fc24f827d010e0ae44458ee515a201e49dc8103077e040c28d86c70a7e222c7728ad116162c3c6a7869506cd0c269dc86c7093e021c18181030a660c241b08c87190a014c40282cf18b50d869dc86c7093e021c181810303062b441c482718a6609c4029836087130114363844718720c9615c827929b20c461d5862b054e0ef41f1430998de31dc568805318b10a868d180788157127c055427d80f2468c03c81c9060609f415080452772400c50882ab06120c2e1d88d5e86131b1c24f83091aba0d34185430980ae07ac41f427d8d8e01e410585cb02060a840c7827d008a400c1c48d4e8543146c03c81c90fae145408184770d8e14fc44688671f2a049429b85b30ebe17e463f856125a232f2120c67d05b1063e01880570a3611dc92886c7024a0ac4446888b111e276ca0485bd0b763e54438826f0f8e1cb430d8537250e02043868e6880f3503403c8ead019f033ca1c8240819f026c24f801b00f2388c120807916720b04081851b08ee0c240c782911802033ca7e8d84819f032c28d80cf0fb622347768ef70a7d063e23b851b02062ce418482a10582146c23b8057031d0a86a7e8cae831f00c40c780cb0b720c440e382a112f50c4606787c5111a020c29f827908a10a86150910520f90c26a7e8dd6848301e404d849f00360904a068e708483090428d940d0d8e0c242134249838e1bd2120c5b90a3611dc09241738bfe021a092c6c71449033e3fe9379012501e604d849f0036430c03c84850a66033c7078e7502e5033e2998053008a040c2168d551afe00e406586c7131e088c120831105560b140928d8880f3146c23b8079007215a430c86c721c2430c7084079808a040c28d8079167a) (ReplayFast.packedGroup 6 0x315402b8cf91fae04dc3e192f710e22ab2072d011262a465206ac0790a66046467240d180f234cc03c85330153014c6724061857e074406a83572446018200dc49f0092082c00d404981ca127c043810f0c16172c06884bd00920c0c28080a900f2146c369847116022bf4581811d0a7a180c33e9365052604fc60480c525fa22f46998093204e1d7c3b68701120600cc15a855107ce18ac317862d24e6176c42d83ad14de29d452682dd0e9d047625e851b08ee2234445888f108e3b9443883390f8e3bb48ea93050bf61e143c4826705ba04742ab858f1152228c4058849117a07b4301815b02c60f045398f29071e0212087c0e501a2015c25e8049060602a434a80790a3611dc3698d4315fa043c29e829326b234cc01983370f8a1f6c439943101063bb48ea85fb0726149c13087d8821f146c23b888d111647c40c140e5809202a424f808700f20d3434a834681a3012424f833d010d012603c8d2100921bf402488cf093e021c087807901f63132024c10f00f214cc024896719b501260c684bd0a3649444458871250e163444787c7111a219c08780e5093e021c03c860b0092337c9a794310ac24c9a024c0e5021e127c043860b015201e42998053017a2bb4575818f19e205240248993038a15f4200835501a2007c486418f8a66014c0548531031a494444787c711263f3c3638057097a043c072849f010e01e4018818f0102340409781f3140a06cc118801f087e44c486b9060821f4d94072c0a90d2a01e407281e1097a043c0f28d1f107e34c20f2c1e501ba0392087c0e503c212f4054804d0cfa18f426d810d150a12642b9857f1cea12f403c8bc715c62b745708ced0e0200c418f84f709e21afc3c2810e83c3127c043807903c203ec62941e181ca127c043807901ba312407dc03f0532054c273808f00ca139c0a981e10d510396054869500f206340728cdb01f6338a072c18d01521a5403c853300a6039468d80fb1a6103960c680a900f218f426d8a85053e347c67b86c7006203949c0429f815201e414f8d20831b02a424f808700f2146c0c68cdb188200fc14c815309ce023c02786c707be337c25c9465111621c47d684a2831b02a424f808700f214cc0c6805315d62bb40a88c4c84fb10ec19640a98152044e03c8d468153127c04380790a6609f408980a9055a12dc25e825d11ae0bf2156c6c1280e223c3e3888b111a219c181936511ae0a9415688710a364a1c4ed864500f2337c019934f28624e041c98117247102a624f808704fa044c05442a580f20ab462040a9893e021c03c88d7271e066403c8ce50152350a089c2a526ca1b0428d807918020664a03889311ce2d7444787c7111621c44468867054a11dc2fa89db250e190c089917d1a662bf42ab85bd00664d3ca188ef50e2639a2089c07918020664a03888b10e2146c943858d0c16223c3e3888d10ce044c9a794310ac22c12089caed02263402152c6c10a360d14a03889311ce2d741528c0100f231546a18d3315fa0c4a1a2cc0100f20d72152c6c10c7a3004149807909b631548ad89da84fb127c0438079054a0d9c2179365068a09f466d83b91a3509f69b2807904fa12e486b826284fb01e428d853f11163b94438902519be0a6401f80790a36054c273906d07ea013c20084a319aa1634967856104f90d1603c8199068a0e1c66d83851a350666299849f03310e1e03c849f010e146c29f8345111a222c447805710ce21c43e381eb0946337c2c6934f28621584097860b0b550d9e03c8367097234cc1528367097a12dc1c3863d009a126c24f81530ae641b403286b0870f01e46208c5301ba31221b3c079054a0d9c1c38d1f07f2336a1c3d40711163b944468079204a338c29c8cde86cf0a9403c8367068a137c1c382ad19b50e1ea03888b1dca22347ca8079085e146c23b902519c60b7ca758cd719ba06c417d812505a214dc2eb8a3086cf01e46908079054a015c0f58ce4868b01e4620850718910a96299805300f234cc9b28079054a12dc25e87ed18a90a9603c853300a634cc88d80791a4201e457f8079085e11dc28d82a513b619046a1863d009a136c086849909ea13dc8329407111a3e5421782df29d62c0c6848093220607cc0d883b702f50a96a03888d10463e546298c4905be53ac6228c4b03e606c47cd82b105a216cc1a282a486c3347c7c38d1a86bf185c9044347860614041a3434d80f233921a3cb03225a351a1a2c3a702f50cf603c88d718a90c9600c9156863b0a745ce832708565092188cacf01250a36367828c861f1b644c8430b8d5e49a2184c87f09510a8614e8b66851b0bc419f912c84fb182c2a1427388ee210a138c2b70d3101ee97987d110d2294c31587cd10e248a403d41bf8ebe06fa132c5ff033e518207ec2bb0d8a146c02e902505ae37fc3ed87e12716249c8288f951c363f3c95980a10d261d1418d93bb0e1a03f2131c6c500f22ba428d8cdf204a076416b880d0fc218ac13c88e7073e1a8a111c30f1e6d07fe28d84bd005e02aa0f2c0791a41063688d8c54827f1ddc0df410387fe102c7d740cf8a360cc2055c2bb07ad01e603c8515119202ac08184b9019e39c2082cf610125033e06780aa820702ac25b8103298e01e405581030fae3e1c25c8d9300f2127c9dc8087097204140ff8e22820b01e40de85c50d8e))) (q (ReplayFast.packedGroup 6 0x941489384804b012424f81630202033c00d80db1f8e1f347728eed0a36065c02e80351dce082c0478049052201e42738025155e0a4401f862b0556065c2738fc70faa3ef4181817111ca1a4435f875f173a18243d6845d078d009616481df052200fc07e81d50b8a009412b913f1e39009631d86d9050e139c1818171052200fc1938f5b04a60094010831d02fd0406024829109ce0eec024801b011e082c06d8197019e017428d80351dce3f1c3e6807903ba03f415581e70faa457c148803508ee09bc4388fbd11ca210c34886bf0e8249e4320862109521cbc2ab858f11421b7c3b2888081fb0a4403b82b706062854140881f121628549f88a2a81b7006c0248b791bcd033e0248291270a0124600801b16f2364a047c04905220afc0688049093e058c00d804916f2033c0cb8b49011e0c0c0b88291007e265c15b8de90d9e09dc00d851b1b463bb400290e8811f012415f829101a2012424f808f02c5033e024849f019e058a068c4df0c7a42aa067c0cf00920afc00d8291056e028419d87cc819f012415f8291007e006c047863d04ae08e415b8d710141023e024801b16f230046a78fc70faa3ef43dc801b00922de46008b23056e139c150806d1b2901860cf806080db1b4c1818171052200fc15f846723720b2417582ef054608e48ce93bd257501267be804880c306740c28181029a01840368e8b22c23852036c14d02722be4535406189ba16047f980db1f6e09341fa40498036127c024808f019e2f1c26f82990c7a4014068806d0346065c03040d18532012426f863d200a3e1c0678bc7011e006c24f8dd1032606a40cf8dab00c3024c043829902a601841fa9428819f023c0c080490036127c15d8f8709be18f482384f5019e069403681a3032e47b404387cd22363b9414c815320da0fd4504872502f205f40ef83f123aa3622067c0cf0092023c00d849f0c7a411c27a829909be3e1c0c080d12236054c6aa906d07ea28240c981a90e4a35249578d4c81a33e1c043819f059a3552052c2bb20a2027c00288231f2a14dc15383d302c1023e04780490c7a137c14c801b0a36054c8368725055602843e688710532054c83690b9009e4572047c0490c7a0a647c3808f0036146c24f8087014a512c35f93b31d050296047851b00360a64024863d1fde41444468f871ba254549cf408f8092006c28d849f057605ac05084b70f9a4144438888d256617f4047805d01fa0a6431e900522ba02940a985ae814b0a642228f87010e17fc0808ec4811f0124047851b003605ac15d80a10f9a4144446863d096e0a6495985fd10e2054c836804f22ba4b2a047c51b003605ac25b804905760284828888d2566127c04385ff0c7a411c2788299088a3e1c6d28299200a00fc03186808093006c24f8049014a023c5e38dcb1776069403681a3032e04cc737408f811e033e067801a814b023c138801a811f01240c0803f0036127c04780d1178e372c6bd8bbb034a01b40d1819700c639bc2e28093010e4dd405290631e8903460478049003605440b2810f096e1fb45918d4f164201b40d180d11b090596024808f0036127c04381971a9e018c2c14151803601e4393810f096e1fb46a781a51b21043e00d851b015600d46f3408f8092006c28d8533093e12e401b805301562f1c6a58b1d034a01b40d18197026635fa024c01b011e15947388049011f043c25c8e71093e03ec28d801b021e12e40a8826d096e01dc08e86c705760284828888d25661f5401f80630532023c2fe8fbd028a055c7588bf7017a018c0168299007e4664a12906f087a39ac82e410f8036146c0b58e7100360a64087415182a212dc25c81650fda364a0b2c1510972006c28d849f010e39c436382bb28423ab20a8c01b0a3614cc24f816b02ca2f1c04381831b9635ec5dd81511cda4caa0c1c0531f06352c2b48d7e82cb146c00d816b02ca372c1158e6e82d71b1c15d854e82cb146c299803700a62cbc0558d7e82c7235c043413381260344043411d8d8a0abc16880a10faa3f3c47387b906324eeca5686a524da49d482d881482270abc4dc410f88de428c8a64109852218f426f816a81cb0a649ac40db8b02053408440d1814a018614c803f09ce054c83692bb00ce118c1a883a48093445400dc01b26ca018406880b10036012403c80db0332501c4458ee523aa2b440ef81b72022093c15240db80c201e403b80db0522139c10b830300920344360851b08ee501c8be888b1dca21c49c893050aae163c452881b05021b6452b40db81a2018403b80b10036172c03c8f7d0532139c06d84b906c20ac413140db81a201e402e80610d82146ca0381eb133a222c68d8ced05023b9443892cf102a475451b930480c3018408940d58eda461a068c0d126ca006a068c34d00f234cc0308049041601e429984391a8d018600d936500f2085c00d8049041600b403c80d1160634cc33e80d501b633e40308093078a34242e29011232a034c0dc81df204e455c74c85fd20b9036e024807901aa0a4c3678695089600e462a84e725da41c493c40d580f239d469040d180f234cc068810f01aa036c00d804900f2146c23b857d094e315402b8ce516022bf4049853105e20ad447680e51a12530c08e87c510e62d6208ec03310ce05949a7848f047a18bc099410f81aa0a4c02480790a36) (q (ReplayFast.packedGroup 6 0x211a127cda1233e3ad476387db0562219c14c8ebf049e512c0a6862b1bb2024c3b48f20849f3afc7548df3049b38b4854422b9d52014c6d08e7f1a8208ac4928ec28457350475480531b4239fc15d8c25184208ac66580791d6a090e329852d236e263426881930ce201c411ec63b1cb607ba03cc52300f108ae02982199b4239fc6a081a9a33e246c75a4057a6ca015a072c7df1c5d015ea068ebf1cfe350402b80e51d861b0c1018e7f0d86350415d84690352332c01781ff8a6a07c63af8fae835339fc6a0911b03fd039673f8d41035236840728c251842194c29682188353309461085312236332c84487d31e1208ac04987690352013431e867d017a08c42f285e70b6651b42fe84db021a113c976910311ee0a5c3c288ed1e8e1e8c21981f084631584086422b984a3084234867d1f5e04343b7910280af015c75f8e7f1a82397c15d93bf0faa3ef45b68e971df618ac36187b91f9e067c02689b1130e101412140579d86350473f8c251842015c6d083311226146475a86530433125c26382178cb2006a072c9131d69015e75f8e5f05764efc3e887c71f863ad431e80e5199600bc02b84db25da2a1413c8ff11be5023e049844705720b3c87b831b297e077c4188e2f1046023ca5c42058fc60dd2101cfe7012507fe6d08525066107b60b0910a83cb0b44157838b206d078601984bf1de90776a4485b90fe236da0eac4d12625074600a93691d623a8c089838b00de14bc25b88e3154507161c588e28373134ca6041b785f6271a0d6c4bf199d068e31590a88333334c7628dfb1c6a12fc38a410f89a2043c09841938b2212b20c8c1b102f5063e4ef83d913a5024665a8090831b147432d40d18532034206ac5c301a9060e39a825a82ff12fc436416186e605820bbc6d31f8105be28d903e82d71b0c17f41658e12421a0b1c51d148905861be837e82bb40fc75a41539d6628fc7504151810e39520a3c7310eaa1c042ae855b0b5904b60968594827b01a42698f428273364c72881e31c4504cea8c8e3c8263459c8e9838080330064a79411d879628641838a2e822f07f417a410f8e6a51e2080c073003503f62ff8c9e81bb46dc038828b131902ae10180c0814b17fc6d2408f874e40b2040c2c90d7901ee315849080f312ec03d4049806a443a012c1f30359006e6e286b6802b020407e8117009218f400d802503fe023c6e880150d7e01e48414015803600940178057097a0124026851b08ee4dfc32f853f28fe09e4446888f0556095c3e38239002901e6024863d0036009402b84bd0a3601e2047c4770a36006c01284bd005e07fc04782b710aa3e9c2e887cc81032b9402440798f9a1f4443887c71c324d12030c6cf227900960248ae5009201e454080a50c7a02049d7801b004a012403c8a8118fa00d466886c119520aec89a85350faa1ee400d82bb0a3602ac0304081809218f49d7804900f22a0405280250036146c23b808120a222343ea8fbd0f9a040465686c104464d72040c025003602046408c730d823f9c03040a580922b9408b80dd0faa3ef423b851b00360094052888d00f212dc024863d0cfa3ee40878ab919522af436392b322063cdc2fe875f02dd043e00d84770a36009465581018faa3ef43e686c704464aca06ec0250036020463f40a5a0a20adc42a8081014200146398c7d14fe06a4363816080f3045c03c4081806a215203cc0fd010201740128079014a32a40f58cd0814b020400d802500f202944cb8cac814b03740404079804a02940408049004a006c03c888d111641447728eed23aa077c08e81011fde2444087410185920b3c226810102ba320a08ec88d20a202040128147004a006c94480dd18e5040667e83a128c613d42ad92d70201045e9c78048810301249c780808203246488440fda6ca0122040c0250102414444680a5a58e1b1c655408180920134012801b00f2146c23b849f01023fbc0c082b7013e47b400280a501fa021c08085850b0e424c70082050c16052431b924d104d040608781011999043e6478193032104060c090b501a607cc2d98177074e271207ec181009a06145198c8f1f9217142c38ae6814b0124012801b1652464c63a81a9280631f2040c01b010203f404f91ed000a00040528101004a32ac1e1801b0a3611dc36392c702c22232080c049004a006c0c2853b191d0296012801b0a3611dc63986c7258e2234445887109461634080820b014904060128a93151e0604024801b093e021c0c28a7f191e144409e40fd856e006a040cfef0035012607e801b009207fc0178057097a146c3e687d120a221c43e3888d250e4d147fa8081280e0e4c130811704fe109440a40fd8036420c0244015802a020206dc2930a2d02ae08e83d324d90186360801b0576146c1c5811d05a220c444688e30d4a2c2418c93bb06364d74322828304323d2c92d40498092006c0308b79004a1bf46554061803612e4012851b00c212e43da801a80c300dc2998060811f006c0178057097a146c84a87cd0fa221c43e39287268a3fd404082610726045c13f881506ee163c2da827280c302ac1a44049997a00960128ae50092127c0b18025003601245bc8079041601840478025019f139c3048130811f012414884e7155e006c0248b79011e18ac15b83111d59023e012804905220afc5aa40258092) (ReplayFast.packedGroup 6 0x26c4762818b1bf606944c38103040505a626386530c7a19c207fc4c71f864c4c4e494910cae164c07f8aff069d03fe7e184c71392195c989859301fe1904a4886c70576013441e935904f20a5c7e2905505920c64a548b0881ff524461e834e811300e436380fb002a34ec66282bb01123a8c029816f213d022601c80fb002a34ec02b80890d8e005469d8eb9198a00bc84487d51f7a05a475e84ab01fe4ab20b4cd3b21121f547e782bb1826303c298810d26b219f413c824481f7015c09e80fa8237046c13c82d70576262c31586750c822c2447188e920a21f8c817413d807e0a6409e413ba33e06e207fc1bf012503ee07d8056815302a4699408982de0cc46cd40578072015c0448e3d01fe090465580151cf2468c738811f097e00cc28f8ed11ba6134430491a913ca384410681bd130503fe71e802d1d0604cc07f8d810a3e04ec6558051142638440b48e71097e1fc498888891ba505a600a8e79098e20b478b862b05563a340e5413b802a39e40998e8300d2467c743935d111a219c65a8e7105320334a2581a31ba503fe01680b1023e01e406ac0151cf1022609d80d50112015c01c86c7030635dc07f91a302d103fe5d486c7233e03fc73381d90c560dc20c1c0390d8e04ec06a808900ae074476893b9008a024c8e184470402277c4c88f1b0c1225cc10889f081ff0aac15c80ff012504ee06a808900ae00e404380151b361b1c09d8cc51da237b409b80e323463a8a09dc087002a1b1c14c813b0c6a512a09dcd9b1826116c1008e2903c6264206ac1830072015c044813b0d8e085406a816982d2446206ac6c7128e13444f480d50bfe27c40c782290a3a058c5078b270126429c162901f03760774711418f93f6134424f86950ca614b432c90e3131a27e451e9405258216744f78973210223fc48588cb1f223d3c326864706c61b8c3bf89ff0f121e443cc8207073627f44ef8991031e083a10ac0390d8e060c044813b00d2467c10a8e511cc635dc733851f05ae0a64066944b24f2090c6e342158072022409d919f00d21b1c0c18299019a08a428e824d0c8208f49cf8c2f1b4a512c3158214847b2234449886711ce08f4129c2d71611093626a8678847b364c6d2824d1aad08a66d481b784523b120c1c03900ae022487d813b810e005475c82291b35022602b803900a604ec8d18bf71ca21b1c00a8ea32772024c53294170ca23ac422d80888277014c01c813b1d5a394436385ff002a3a8c0c18eb126d24d7444988e72a2629920c1c015282e3a8a0a3c03b1c6104eea06805680f30254289852f098e4c8c416806f1e32194498981830b3618e41f285970f461d4c0a382f280af00e402b8e3d1a4206dc6c08079047a39c41208cab097e0adc09d4241802a074473c423d802a15ac73c40798a3e005473c8e3d005a3a0c099819f00f239c401b8b3128c212fc3608cab0433467c74340798a3e01e436081cb81ca3a1a0dbc0151cf206b6058806f023e218c0474079856e508202bc0390d8e015c0d681b703a2134403c89e9035205ae15d81cb097e4bcc6698abf18d61f543e683171f9e239c0b541cb85762fcc6c98eb1197a0c5c0e5908883a3135450141cb8faa239c7e787cd17e6364c0b58eb0836f06b400a8d9b02de0cc469d41ad8d8e014c69980151d46505c0e841a99a6612fc62a41699ca212fc64f40d5835a3ab203cc4d1005a2634329852d03264b043388a3d0479015e01c802d00ae144403c801503523e1c0b484c7004718249808579234a18cc31c80d5004613f438041a9805a3e1c0728015010e366c69d8cc505762a0409d407980f23e1c00a808f02d33af469d8cc505764ca48444079812e144401685311f860054609804d02d1015e01c86c7005a005402b84db13f601e431e8a4f1f724d644fa867109e215cc2bf8289052e49cc39986510e0204c447f873d0f0e105c7c8878113fd039626d886321c6194c29680170e6a1644338844f18ce246203cc6c7010e3ae469d816f2845015e01c801500ae01e4047c4c7298101e63638885010e3ae4a118d3a80af3f0c02686c7010e005475c8d3b02e60aec0cf93bf28421f5482884eb1f7a223495b9334807339fc02b8ea908ea014c6d081b70072184403c851503921f5c665808f1d861b0c29290bb0fb63e5442385b3039617dc049875f1ffd023e0e485150c223094610824080f3014c6d08e7f183e308c6128c211a8200dc15d809f0faa1f347e788e71dca016476181a9199601e41298eb480b30aec36182d70a4a262c08d8f071c0e409469293bb0d4609849b1805908520d9201cc1b71d52014c6d08e7f1cbe086401c8ccb1da237cc9dc80450126470c0724039836e3aa410c8e7f00a6368472f80391d861b0c9dc808e80733aa40db8e7f00a636848cf8eb50a46017414c8ec70fb61f7443388750c12033c273944b24f237cc31586410072124c12bc4a90ac221fa10cce7f00a636846a080370576027c3e887c7124a3b0c10c8ccb00a2182403c8eb50ca613444c6867104f218ac03f90311f19094e8db898d04d601c4356424f83de1e24062422ba4221dec87881c706a6439a0dbcea900a6368473f822b1d861b0c16b81b6848718ac3208e39215108ae73f8ea900a6368475f822b184a30841278243199611d460f8c231d6a148c76387db0fba219c3e388750ace))))) (q (q (q (ReplayFast.packedGroup 6 0x4e360851d005e0adc42a85350faa1f3482887650ec23ef447387b9111a2d74a2685410446004c23d847905460a9c42d888305b6247446893d30c961a7a10fc46503e608b475592112916007ca1440bf817e419c00f8758841b00bc15b820c842f1be467f4019a71e0062102c2bf1b91075629684c5147a1b3c32984971ede03720e6c0151b35044600a823d1b35006600c8cbc80ff05e40ea4019840a430c10b851d040a006403f81111c0a073410a8e40839b021c7ce81df1c0a1ec46df875b1006239c11b81798a5e01bc2c980aa822314cc02f811102f238540c4c51d0d82108a088c53300be1ec47b3811102f31474360840d03be3e7475141118bfe38746d78f9d026e077c10f903911224d7203fce51040a085c00c85ff26ba223403f8f9511163b9436086f917c2361203fc2c30bfe4d744458ee5111a20ec28e807f039a2f846af85b9031242841ab935b0bc501fe28e86c10bfe4d7444988e716ba2254409888f0f8e222c772888d0fd63d9c0bc811114264d7c9c882e300fe36ba0bcc51d0d82357c09c840c8033006409e853300be3944360851d0bfe4e7c44688951f2a204c87981b50df23a246eb8f9d03be3bc209ec1bb21e5006600c86c10a3a04f40bc407f80a200c409b943700fe0e34112411180a204420bccd6f0846361200cc019027b014417081118d8214749788ee511164e7c728401983760b0c00a86c10a3a1a5404a8d6f1b1e011458b85ff273e13d444688950fd6204c14980191a9e034c6f190af0602044200cc19b1de2077c0bc80c9027a0062120cea3047b14b4268822b947a2a2a114d1b7002e029a10bc501037e3ac45fb8bd4842b0ad41b7420d8d823cc2102cd871a6632f4102802f041a024a108d4171d61081600a8ea305260814758420f84fa0312106c6c1095504c67f08130840f0a4c102c6cf1319036e06d8f7282cb059467e42038d862db416b88df088220120ffc6cb004d07de3618406835300540d441f5802a34ea0f8c0151a71077602c816e839713c49c341bf802a3a8a02cc7d500b21f320dcc8d50a6d06c600a8d98835b118c22b83808353366428f8330834716e47144191802a3aea0c7c51f1f1104b601986c1280e078430c888f0c56158409641838e6612ca01cc039111905fe25b8641139101667e788e71dca01620b7c2bb23d905ae019841a82d300dc86e41659bc6511c57c4021a33e0084836413f853225e207fd11311aa002ca964021804203fa09ec3430ffd04ee85d9205163d04b63e3861709a21efa07fc5b101fe16ba092c475040a42ea08dc7db0171040e3d684310f4503fe2ac812c8047131c01140fb8ca6085a06fc22f111a0226003884680471444011407983ea0ed40c84047808e20f403c401b89ee006a02bc73b259a42041cb80028073002ca9240278072009c02b80151cf202240d68d810a3e037c7388fb109a232ac25f803300a2039474386c114f218643bc938281cb134407d40df802a43ec73c4089804e00e400a8e7900ae34840448d8101be39c40728cab097e13444f486c11d0e03ee329898d0ce209e4315817e81cb005409e8e7881bf348400a8e790a02082c06f8cab005e062c30b80e51ba63a1c36089f113f603ec74181650af227ba07dc6c1128e12ac94481a501261f344c395310362384206fc015099239e2044c0151cf22f2c28080b100de047c43184c711fa3a1c4e48cab0d82195c017814308be0adc0ff402780720224013805701be07243eb851520be03fc3058103023603ec73a84d1097e2b1456082d90ca218d433840fb8fae31ac25f80fa823707248db801702362842081c4d10c161b1c5fa8bf71b2632f416c813f00a2194404986790ce20ae413c86250fce43e475882c9211903ee23a87d70d8e31ac6d486110066147430c81250ac2259206fc0390d8e0054044805701be263c0b486c71a7605bc6628a391d45037e01c80150112015c0298bf51a662fdc75182bb027632f484487d51f7a050c53294170cae3ac422f81f10d2502269b2802781be03ec04480570072263c08180271d8a36947568955199d009e00a816b09a21b1c0c1818f0a3e014401384bf0066038c3558618804f009c758418f9b2636a430b8475097e00cc28e917d14ee173430c41838d8e2afc6358cbd19a6185c28f82d708ea009c00582fb14e20ac486385cf062d050e26881430b2642e2013c2d71e0e4e2c3ed877d1f2a03145b6802682d733146cd8ea312aa3af2081c98f01fe060c73a816b236e005c00f84d10a5a28f432992c10326196425f861717ea040a0c1c4d10a5a28f432992c10cb22cdc22f824f131905ae8db8017003e13442968a3d0ca64b040c986591582185c081c45f0ce23fa406287190f121e14115916681ff00546cd8ea3005239d206fc0fb0072015c0298bf717ea0054751852f00de3e7450681f714ca505c30b865701bd03eea068089807203ec363808901fe040c0b4c4d113d206a436384d113d20aec0b589b10237194c268885d1319040e07f808901f6015c029949117ea34cc65e90890faa3ef42688a65282e4c4c32b8eb10b264ab422f81f081ff022401c86c701f6015c07f810315fe339462a80e500a2351c16b80eb138e4e2c320877d116a0c84062410381fe131c36382bb136205a4081811b1b4a3f9c9ac89fb1eae091c4e941038576) (ReplayFast.packedGroup 6 0x2234445827f10ce3b9440a881d21161ef486d811527fe2f0a012c025130a02d2072c5150b8a06f48e183250bed02d600c80b5002a105469d40b58a02006401280b501ca505c299807d029d0396072808705260a3407a40e5882a12fc03780e50d82498416488b1246d039684881551a3102d605a82c10032009405a80e502220054105921d008a4ee49db8d57026e12fc6cd80931ace0ad41d584d1141629a4796837906d20562088c2c125fe35da072c0b5004a006408882c1097e0054280921d008a4edc07291a91c522e1403f8bd51c69039600a8ded00fe03946fd4111816a0b0400c8025016a4bfc043807f01ca399a05ac019097e1ed405a8ce481eb11c478a86d9041d02d600c807f002a34ec0728d4680ff1b0428e84bf280e224c4738b5d11163b94028816b01c61eec927908b022a0e4c17282e31ed50096012807f0a0203d4012807f012a006425f8111016a04ac3d88045119243cc27881bb033202ac0964199802a12fc23a82df1c0a20440558db082570064012807f022202d404a84bf008a232487982c109e204ac0cc81b51cce20446fd4199802a3af4055c06f1f3a05e405584af096a189c1f6412b8066005425f84750a3a0b7c360940703c21864446888f0c5615a441d87c722863c4c16492370c8204ac0da8a651bd904ae06080151c0a02ac2ff812b046e068c2048e16816b1404a4380b5058623242788ec5002a230401984bf0d82501c0f0888f0c561f1c920914312e2030409582371d7102d6a438501058202d476288c909e20b040198015118212fc360940703c2223c31587c722863c4c50680c128d20ba40fd828f01860e0c86040b5802a02d2096c015010e20446f74111804a2ce42808019004a01fc08887c9097e3da404981990d820bdca034111802a230408882c326f6071c056801709e2522c92481ec82231f2400a82c1016b38cc75c809307563e7415a8f9f134d01fe05a807f0a02044205ac019025a01fc012821703e2081c00a8033097e021c40886bb16962d3c05a41f1803207c401240e58d9e039210bcf690066005425f86cf0526263404386bb1822303405a412d825a01fa0f8c051006612fc1608b390f52123c31586cf05264cdc98d832910d60b244d78685249d04b600a82071d7101fe03f8025003207c46d4818f042e04b46ab8033097e11d416f86c10c32359c25f9407112a204c44787c7111a219c2b0888b036a087c52589f30ada04bc27a85cd0baa425c8d68d76825b063c10b812d1aad085e01984bf0ad21b0430c412d9e4a07043d884f5097e11d416f812d01a6455c78a412d8a3a005425f8d610db204b20f8c07f004a006410b81f11cce014425f88111da61aec71a888d111e15dc6fd41f183e2006210fc0432369085e0f88033097e0b047b487a9222e37ea0f8c51f006612fc23a86c1280e45f430c81e10f76223444985d31f2a239c3498b5d060901fe03f8da481973f5c2b7407f80323b14028892c804b006420a8025002a140411e8d3a804b0064280807f0196105401984bf08ea14cc00a8d391a7a2bd428e86c100fa0b7c30c80871a0615a410f802519e5032e20a81f10be200cc25f8475002a34f45778af319c21b04a038ef50c3222348be83051f2a392203fc0190a0201fc065814f882a351a065c415006612fc23a85330a3a1b0403e94071dea22343158f951a860b7c68b8c19140e490410b407f803210546a38019082a17c401984bf0d82053a00cc07f019600546528ca3003215ac65440cb80fe39c412391a30195091e299824700fe07fa123c0cb00fe093400a8d1d1cf600bc123424d8ad6032e03f80191d0501fe03f8cbd00fe032c11240fb989e265c6324049857a0122065c50100fe00640118cce80ff006407d807f019606fa120c501047901fe280823d00fd08a616181d30451083687480b68273061c0f18905240101fe07d801900fe032c4c28eac8197468c106407f819603ec280801928723ab494c852f232201fc297926105d201bc5069491140e072423592111ea5032e07d8019281a3ab46c98eb10a2a032c073c1bd13e5032e36080ef0a3e145409c820121161f6c7728f950fd6222ca0384b71ca20b049dc89f30526388c90e809303022abc36c8de70c5628d4018813701961a2c1ee80e683ab010c46c40fb802a03ec280824101f60064280936503aa083600a8eb881f700649c780fb1d6234cc756820d0a6601f4728420d802a083475281558c2211c436c806f29161d5a07dd38f0032096c7588d3301f6093c6c8802f10aa4144446935d0bfa4d2a07dcd330a3a005401780fb1b1e35bc6c284d10d820af40ce80b30a6a5184315875f0bfa1b6455789b106461eb207dc24d096e024c36082bd005e05542fe86d901f626c212dd38f1d620834699424f932e34ca126c51d005e0fbca0382bd1116223c5e98bcf22dd031636c80c4846f4c4c25b922f046d05fe3ea905111ce2234584817f280d091e12e84b7164902ce0598ffc830714442c39093267a17e207dc6d9005e14d48fa875f0c561eb41918aae81ab1cd40c1408f8b0e172200cc01901aa023c00c8e70811f006407d8fc3011d03ee00c90fb0a02091c2968bcb092e131c36580fa848f34846c089971d0d091629982438d7e009a012c1f3216a42cc012422d802a331a112c0151989088e049836f191d)) (q (ReplayFast.packedGroup 6 0xac28f8025001201fc02192b3111a4144a0f8c5480ff005401280e31989002603f8303001600ac0128009045a315c0b4812a80570094299802b0606014c00481ff18d900ae0128055016a1404015807906f6005411e8c6480f300940048cd2805704ac1128025804a3a7c0128303001214cc02981ff1b510076181800b8a6607fa004c0fb0012145400581bd11e5002e07d802b001302140058009003a010c7d24009801603ec04280090a2a072403c860b28861d7c0228a1105561a4c8f488d480f3002407d802b80564ee4049402b810a002c362801d0a3a11d41e181668013021401584b700160054299830300a6007407d8695001206bc0538cc3157a2ae40568cb3162e0bec27884f514924dd403c81ad03de484409840ad95722adc55e801519860b5c36283030d2a0ae43c686930ebe185c0a182fb149247a422f882f0f4e162418c843707b609e408e40a780160b5c299830300a6007407d8695157e05ac1cc80928013021400e8009199e12dc0058085002a0b5c362801d01f6147423a9489198a0dd45d891df0fc6024c32092f1008a0b140e3804f1fba02ba042c53300160c0c02980a6805739d4005400980160b5c362801d08ea4c2c0f5917d246e223444580090e5a1ff4772814f1a4a0cd455b8a9502be4402005c0b500aa002c34a812c80170074667802b01f602d404281bb0d82036c00e851d08ea327c2ff939f141e223444585b310463b9417086eb25e2077c005950f02f500ae01580a7803a31aa042c01d199e007423a808502c6323a042c01d01b6327a015c0b501f6015409e802a808703f4667402b81b603ec02a80b52532005400e848508ea14cc021802b010e054c0b18c888087036c07d8055016a1ec494c8015003a0214661802b82f208da00ec0fb0a3a14cc25f8033004a4c2c18186c5111a014c30c8f950ac200ac00e8515008606f4a6587e50159010e07d8533004a0c0c0158053003a12fc362930b11263f3c446882312aa4ee4082834b1ad9007625f80330a3a1b1430c85612616223c3e3888d10ce208c7ca89550086032c6ba801d1aaa041c7eb401d808a02540da821f01a620e4053804f0039032e5b6856901e21412021c4bf2616224c473851d0d8a2d740f0862d00661864389888f0f8e2234411895508ea010c6ba8b331aca45f42aa85bd110e226c065810780160ff2021c4bf0066147436286190ac24c2c44787c7111a3e544aa847502ea0662015c4bf0066147436286190ac214cc181805300564c242d9847522f900ae0ca89551b4a12fc019851d0d8a18642b0930b111e1f1c4468867111625542b48d57035e12fc04a8043043e034c41c804f0ada00ac08383570b6608fc4874195897e00cc28e86c50c3225540ca8da5033311d416f85691a91065625f80330a3a1b1430c85612616223c3e3888d10463e544aa847502ea35945d982331b1105d616f8b6d1766357207dc17501f631520a7c2d70d8a005428e8475261607ac8be92371126000402d88e71dea1864703862f0c5a4d842aa8c1681f714cc07d830300a61b140ba814f0a3a00dc15d9135045e1f543e68fcf11ce3b945ae8c6b05ae0164692831b04262a6207dc01502ea053c29980550256021c03e80fa82eb14742428533004a255418186c5147202a20a7c07f029e3154492853306060c520a7c9550a660c0c242814f015105ae15c8769062d059e55f80931586070c6474155896e05d20a7c4bf072104ae05a8055004a006428080e318aa1ed4095812d8eee119c36c860902061d5a071c02518aa140400c802500aa036c0718c9f199e1ed407a803704ca1b04669812b896e0456296822a81c7009406d8c9f00aa038ca0b802519a50446367908e81eb147c63540db816a2ce403f40b581ea015408a80b50a2a039a05ac015004a331405a824100a902d60498019004a015405a812b0222036c62a895319a504ae6238ca1192a1ed415e86c1096e4bcc14987d51f7a2d0a06dcc4118da067415980db0f69047e1d581e307d21f6c900800b0012059c153411580aa03d44c2801500aa009400c8501022a331462a852d0f6a12dc1154115816a045402a80250402327c6478cd318d6078c360830e822b005402a8025003204546628c55275a1ed208ac0b500aa009464f811181c6334a07ac025199e0154012850101ea005411e8cc481eb02d40128c9f19a6062404940e38a6601f205ac0b500aa03bc03f40b5812601fc02a80250032140409a8ccf0222045464780b50ed2038c669828d056a03d208ac11103aa0aac6478769032a038c669828d01eb03d463541119ed2323c38a8c7e81eb147c11140e38d8211d42dc953111aa22bca74868a816b06540d38c6e810b1b0428e847505be1dac637407f80aa009400c812718a901566558025804a14cc05a860903fe14cc0128027003201fc24280e3097e1afc29f888f0f8e078401986190e26158426885b113d604bc97a808500aa48f203fc53300a600546be807f1cf502d605a80f5004a0064741853300a612fc242813301c64c444468867222e04446e980f1808602540da8f2301e2029a088ce11090a038c25f82451d3903d60128d21004a02d400c8e83097e121407192191c79038e299851f023d02d60128019041614cc01386bf0a66014c25f8d810a3e0144071924f02d61eec29f825f0726) (q (ReplayFast.packedGroup 6 0x3b2016c07f000d009600580070a66015408c81cc802701e4040800b800e01e44c7824500b2002c0098025005a001c01c919f036d00b60238006804b147c0038299005a0ac4012802a8073005420f8eb8805b001c01d898f010e135403480d505ae1a540588299005a398c5d4816b01260b1417d8a49056247a4a12882f082e0c5c18d925714c5004e0058059002602149dc8038810b001c4c78047810e467c733401380b24ee400580130073024c15c8046802701649dc800b00f20914003898f0562145428f80091ca22eb45d4809308ea1e347d281c30a6e17f401c400b80f209140038059010a005400580130a3e001c4c781330a82224c47380151d0639e426c84d51c220624170809316122c5c32081ca8017005403c80070016004e10c8e78801701e402c8089010a4ee40498015000e0a6401d8e79179601a409f812f056a0b84005801311aa1fa40ed80cd0c5612242438dd32a66458c328845b1c21022603c80091ce1021603c8007131e38f2040c009066501fe0a38d7680731d7c70285c5007101e602c8d8707aa001a02cc015000e074469d401980320cba02ac009037d00762ff86c7003900962088024808f1b1c1678805002620ba021c9d10cba274a01cc1bd0bed0096360851d05ae094c47488e708821f8c449831b1a4a084c95940139dca3c3478792f080170b8436094070072493a004c533001607fc004400b801204240034009800e3e1c00a800900163ae2004c015004a002c00380131802263c0b980871cf61b1c00480431a79002636382bb0011010e28980630082137c823808d01164c8c2d1866b13e100960038013180200940318090804b00540058013000e009460086c10a3a263c0b980870a82223482889e11cf10096009800b004a144c9ce40258a3a001c600898f02e634743628b1f111a224c7ca882311ce121403c4013801600940c8800b004a06c4009800b004a005402380250086002c04380151d2650e473b8447002a3a4ca1c8e7705ae1b1460282b903b211cc6ee4043804a002c0d881910016009400a80551cee010c0d48d3880ab002c00a8d51008f265c69c4025804a002c0098086804b4e3c2ff800b002a009473d8fa51b3900960128043996a001a012c6c10016005400380d10556002469d401988c2329a009c98f000d002e264800680134efc828888d0bfe1504275800700824efc0cf80d6800f00240098cbd0026002ca41800b000e004ca0b80f4801700540098cc500fe0094004801900260cc463540078016002400c8025002a0aec0098007154e2aac1168c6500b247b45728c78800f011c003800b00120064012801303162b0c6358abf03ba31fa003c0470016001c01280130012006402184950c56262c63540438026010a005c05500120064023800b0049011e0098cd2800f004c65b80070012006401282bb00261b1c11792b3010200d444688930b6641447ca8fcf11ce1a3434780a10c561c342eb8181014e02141648015002649849808cc2800f002400c80250576004c3638047111a222c8288f951dca47b404f80a10002001c0548a0f18da147c04440a9830216cc34785d7014e3c1c62c818318d1029e640818319a1022600480190576004c3638047111a4144044809e810b002400c801505761b1c18c83cf161102060048019004a037c9594025804a01560098224804b004c0128c55002603d400480190d8e0154262882d0c5600aa02ac01318d500ae16780ff29b10096009802b18a9007615c808080270074042801303ea021402a84c7231a15cc52784f714a213c451e856b004a004c00480190d8e2bf457f8ce51a8e350c028813b05ae05ac93585fd2716024c779846901c1009601280150026021469d4025810a01542639313231a1564026883d0c7a27243288657001200641818533150a15fc2cb80270cca498401282f8810b002400c83030a6607fca068085014e0144042818f281a002400c83030c0202dc3ed87e11f2a208c47380150012006436380791d61029e0048d92810b002400a940d1d461344a0b800900320c0ca604081964e068438b4079a9b214dc38683fd295a08ec0374075821a19f488140138012006404d82bb005e027c02a87d51f7a004c00482e70031004e0048019013601d400a801d002601e475d4013802a004c75e401d8012007400c40758012006484487d51f9e0aec02a86c7098e0214053863d149e463427884f7147a294405488630ca601c4338867700ea09e40f7910306321e2c04040a9805e43746d440a78012006403cc2d100f1021602a807f898e002400c83031f86530202ac009037e002469980550012006401790dd1b2501e615d80b321121f547de92ad0e1a239c7e780150d8e2c2418c827b00dd015600482110012006405883030a660154054406f87924d8202ac06f0a5e002400c908902fe0b247894047801200642a08b1f0a3e31b2005c1c5001500ae263882d139219740234025a9220da4a778ef3058e0d6c061400b8a3a1b140aa81128013002c0128015198a015401580b5001208a4095402b816a01540968009804a333c012807f008600ac7d28055004a002425c8079198a01fc016823c801300ac73a802b0a3e009403f80430a7a22344339117016a002423a80b1108e16cca448c7f0376059203fc0db00170c0c00580788013) (ReplayFast.packedGroup 6 0x8fc19482ef0282081498c81810ac22fb2010c019004201249d08d330032015c01080490a524e8435a86150d9a13842a284f718aa00cc0a480b100e634ec25d8d7310ca4024246405780423444024c1ff003200840a480b503820d7a010c04901ae008469940498152008601e802100924d5c0594021807a008400c8057009200cc03b80b106064d5c1a080ff01c202640348bd500a2011c291813881334d5c07f830306821b3c09481b501a608f406180290286068431582b5058227cc513806189ea455a02bc0190f62012606b81fe807b1cac05a402180ae035c02b8049014e315468b8021025634246908d430b7211d40308523233e34ea010c0190132053401e84e30c260082053c05718aa0c0c1a080a70031015e02b81fe80c30ac416790d3218e1f6c05d4057815e268c00c40498092006476880b48033006439580a8803b12ec2918033026e449c87687c50f86079c4338ee510e2123c2468eed252a13e431680f880331cac052801900c2049c0ff4019814a007400c8061016a030c03b81ff00ae00a409a83f700d1015e07e805680c3007400c807701fa02cc0618bd7096e00a408a81fe803b012400c801d01ce0d04030803309761ed406880cf0f9d0076024801d01cf0c0c0ff401d809200741a0806180fe011c02bc0e117a9007602480a5003202d403f84bb003a03bc059401d8a2a46a407380688033006465e801d003204fc02b891b1989015e00e8019015e32ac3da84b718fe1b542949035199e454c3158060803b007402b80d78a1e34da02bc01918a9012629486cd04a900760578019827e006400e80491d46244c738404981521d24699401d8032053c0544019827e006400e8057009237b448d8dd280af04fc00c801d00ae052c75c91530c56215a02bc019003a01242718c2700ae454c31589be80af246c74140498f6a1b5425b8ee909ee14a40a2401d814a006400e81ff0f6a12dc14e81ab018500760ff88d7053a1b3c00c87b5096e04fc02b81510a46017400e8aaf0c1249e407f81070c56190415e8049180e1f342b088710611015e3da84b702a6035c43d88ef121221f440f8fc70fa241fc0cb86cf053a0c0c34a805701b60a0452d41539f8e1f3443881970d9e0a74291805d056e2abc30492790c56190412b8c06803300643668f38829f1b5429484e31dd213dc0a2c30302e20a749328157028a535c5a8414b8a1a138c3064019803207fa0a3c5b903c64a8200cc3030a0202d446482c109e213dc00c414381861da415a83e680330a443678583072a4b1400c4005800a02ca09fc207027e050c8cf8cbd18fe32ac15d80b1112e333c19884eb18a217f40394143a33e02ba09fc13f233e132c37f8c54827f081c0ff4101931e02ba039c6cd1a5a13dc294865302021eda00dc6cd0a52194c3db854900e6006a09ec0990b8a0bca00cc2bf003104ee29484cd0fed029e36a82910a521394209943d1bc2019c032814b09ee2d42015c0df173e1494158802b014e11d409d8e05042a429c07f413b82763bfc07f413b96da2ec446a85b31e1a100a015c5130d8614940fc802a80b71b0c16b8525088e0ae40fb8805278220c441781e91f2a3b94455868f1df63c1ca1f8e070c5a016c9ef90290c9500160f18068800314941708d07056e0014000820c8227065c0894133842a3812098c1bb01fd02e677080b8815714bc055408f8a22023a096c36b02c1037636780dc823f047c02c412b83c6342208fc187023d04768f481b8800f001ca364113800e4292086c0070bd104260038662820f001c6cb4105800e526207fc0071d2d03f60038c2081f7001c61140f5800e307a078c0071cc103b60038d1281c7001c61640e1800e309206fc0071745036e00386c881af001c26140d5800e39f2068c007177d033e0038bbc8197001c69f40c3800e3afa05ac0071a8102ce0038e5e815f001c66540ad800e3a9a054c0071d51029e0038e4c814b001c6f9409f800e37d2048c0071be102360038c7a8117001c67a4089800e370a043c0071b9d02160038ec28103001c760407f800e39fa03cc0071cb901b60038e1e80d3001c7174059800e322a02ac0071d6d011e0038eb48077001c6f54039800e3aca016c007180500960038cc8802b001c64d4013800e354a005c0071b4100266cf80078012001c2998119002607440e640098072001c0058013004a00b403182bb0d8e002402a91b714ca4da43209421002a3ab40678de6802b002400a8eb080730024003898f1ca100b60048d92802b147400a82bb0d8e001c03b80351f8e063429a87d511ce1304584869f10f20b549f540258012001c20e80091b26004e005851f0662001c0e880151cf2001c005801500aa004c01292f30faa1ee43da84b7182628840368ebc804b005409380870a3e001c14892f30faa3ef43e687b5096e11d46088c0d0126210c0ce811f0db22abc93c862b0c823e3434886210aaa174c38787410b7d0076304934a80270adc005c00700b201e44c78245001600b40098025093e467c0a382fb0012001c6c98d7721be369423a80a502c64d7400e82b105a2359c4468093141e3e5416281bb044100b60058079048a001c4c780590026009424f814721be001c01d813f025e051c14c802d2772024c08282b9153a20c46b38f950fd6208c094868d12b20ff46ab862b0ac2)))) (q (q (ReplayFast.packedGroup 6 0x82c005811901523e1c00480190b02005401f856118020adc9df87d50fa21ee483f807f010a029400f83fd006a004a001c0af001604640548003281a02d2001c0af0016300403f8003015e002c08c80570151000e057800b041604640548f8709ba00642c0811300061f547e787d120fe007401a800b023202a402080190ac2018c60080c3000e4aa403491630576090c7ea401d815e002c600824305760064105811901523e1c2c08113000603843e8907f0faa3f3c01a88e50c56002c08c80a909ba018c08b8019008204242b08097003a15c4097919d01d203241258676803b002c0318117021209e418c82c920de07ec8314003801600749448002805752440164025a81a02a200ec0a3277e00d4048401b801602a400d8001015201f402940018152009400e8000804b02a4012800b023202bc8d88046804b0214054800b023202bc9d68bd6803b027c08c8053011a0c0ca0b803b09761ed4019808a8037232402940138686538a000c001002500665f1800b023202a200ac1130336022a004c00901010046059807d0109002e000800a8013004400a8009000235fc53d80d48013000400a8c011342002200ac025002232a400a908480230044158801900360464056940d01960b4400d8019023202b426e898f00f2018c01f86c3071620c418c82791e7e15c40488113025e3efc0b7801f0c561f441a1849b20fe11f200dc019007e1a54031826911590066361800100120b4434a830305f636f2008c011002b184c01240118002005463480250032314c3618010803314ac287854a802b1b5c0124011856200443ea8fbd255a3bec38687b91f9e0b440f283fd24da0c649dd823b0e860f2c1418915102d0046012816f283e31f40258cba80070aac1818053015a0aec78b80ca80030004001872b01850006000803d0032004400a808519a6263c99d932f13864ddc7338ebd03a6146471a805d0272024a00ac72b002a004408080af01663e1c05493b900b6024a008c0152772024c15c801b0d860b5c85d80650fb61f843be8f951f9e201418d843f002202cc305804e8023005400d93b901260ae43f3827901d619042708010803700549dc80930572145400c808509ae181c758847500623af429190431cce00746fd81cf003615f401540318032273c0424015802a1cac03f402b8d7e490a00ac02b130a00540008d20802b000405a802b000200544ca8d3a802b00040158015198234ca00ac02b0c0e00c400084e10db6406c00a8c5480630064743802b003200c4042402b8056014400193571d05014600180c2809f3f4c3d340339192021a018c607210900ae00180011a85005600a91bc8037073c4cd40158fba21d402e85230976129494a86410b1a00cc3ed87dd10ce1f1c8aa8083025e16a413c856100f619d2008c6d70cf1000e3958002801f0db41bc8071021d000e00180010169003630b86d908e23fb2002c4710189000e027852500062ce407f82150006003409a80688007003c0528003000a00443ad80688023013c17085250171000e0598011002a013c29282e1000602a40578051016e1f6c3ee8f950f8e449c25b801a802b003c0524011801a0f54059800d0832003c00880a50007013c17084750a4a066c2b480af00a202dc3ed903d000500460068a170151003e00780ff0f620032007c00f034202ca007c00d009e14940078769026606d40698010801f003c879800c80230f0c15a82c113e60184516400f809e0b840da800d0a4a0ad43b4800f00a202dc3ed8f9510461a44151862b0472003404a82c105261c9407b400f856a14944d1811e801b003c07f90a70019003e03f800d009e003c101802b0029003600680ff002201fc027820301650056027803111aa3b9485d8203002900c65b6804e8023003407f807f001f013c5b688d51dca42ec080400d80fe00344c78031058a0924027800f02b6013c36182d7003202c400885d7023900c6027803100b20924003812500d900c602785b90492003e057812501510036052800f001a066c058801900fe013c16b82fb058a0ac450f81bb00d1004603481bb05f60ac450f400f801a140c702400d80fe013c16b852500620224007800d002243aa018c04f0a4a02cc0a3800d0751006e289882d0c56006c3488769162e03fa00dc2ab056a04c47dd4003806204dc001400f83c647c408d400390461fac00180e90036032400782a9074e0f34098817c80cb014416b938a80af08d405240018e560004027c019010900de13a80f0804302cc04280f3008d007e05087d505a21b0c7de8fcf0f723bec18c8f030c56082200dc7eb1046471407440198032142c00c938f03fd006600c80210152132c00f4019806e008400c80b10035007e368933e803300dc010801906060d0436a852d099628f43db865321c6037400f801703260bbc7b78ffb20d634b409d859d0ce21c8408540498ed21be434880db0c5a18bc24388eb0bca16d42db885a806f0084268802103fe14b451e830306822f52014c97d1eae2622010c6cb099e009c0108029024e02a2014c021003202a43da802905261ed425b8b9d009203fc01b80570cfa0c0c280814d019a0fd4027806700ca0d640399161020a3b9c0ef8f8f204e1b849e64073813600140868ee680af02c4291815c80930a4c181850106ae0afc82593710c56) (q (ReplayFast.packedGroup 5 0x3639586d90606140405a800d130a23241608b3909e2001c096832b08e242b4a42400d800e00ac1818501001a0a14010400d803e001c0009395008a02aa000c00700021824007800d03e606cc85e400fa5320392006c0010c121714016800d0152023c003801f0af2182418185011802008c36c84db0056169c2d8812302b20dac1b4846d05360a543d588b50a620c2a006c001001a1dcc3b68303005a140400780ed01be00140098150801f003c01680b4801f00b4000800d0ee61db418185010db200ac0098017001e12dc3da4017800e01f400280548027001c2e38ed514c9003e00380010ee61db43bb86090b8a0c0c280853105e200d400780d90026195478f87ab0d5e04f42f79156802705dc8a2400f800e1c04835864f11b9003636c802d00021824181850100560034003852f14ca2f5432b800f02062aca006c02d0002171400980a9001a03b40028150802715e42889186801b001c0008609059600b40158013060614046008019001a005c981807d00aa02f429882f1020600ca00bc0050075004e2be816c801b001c0169007000e0c0c280853105e200d400086091fd202f478f4001805a00040614005800e300485f8018800300b400280b3005a000405a8007001a00b436c800500560c0c2808c01003200bc0cf803708ba23dc3c481170f4a1eac00b875f0bfa113c00980a8806f001c6008019242e1f4c78487d51f7a067c181802d0a021b64002802b001a14c41788035051600e48dc80368073001c18185011e1500de00386d900560c0c280828b0a620bc4476832701fe0aac07d80f50d2a0c0c2808075015201243da4035800e0db41bc81fb018d0036003802d000a00040084005800e0c0c28081f3000a0a340068437017d00ce0038829018d000636c80008057001c015805f081e038a000d439000e0c0c2808035000200dc1789075067e07f40194037800e1f2401680370056017c0714037800200d418185011e3e4302000c0070f9200b405e812d09e214bc0004035800e1f24016806b03f600c48488f9d09e200067918000805b001c56c800709d214ac018802d025a1b743098037006a2aca01bc6e90de240cc10e8ce8806b001c309852b0dba152c27b84e9006200b409682f1258a3c7c84740339e3e0442018c00700d607ec060402d800e14ac17681fd20cd007e04b8006803b0aec113401b85a609ec18c4013856e4f243ea87d31f7a3c2400940198e5602ba009c5e704b21a42005c63d009a441a004c009271e02a2004c00b024e014a000c001006e017c00d80388003020400080f0800f1cac0054003815e002c00181190049000e05a8003015e) (ReplayFast.packedGroup 4 0x1c395800f001a111c07f8011087e0054205879b001200b200ac0070e56003c0018019000a003c105872b001a111c07f8025003e075c0ad8443089225d44bb87050e7223fc42583b312de0fcc0194007804a0054003801a802b0014395801f001e082c01380150195006e395800f000625ac00cc1370045001e007872b00060034223801f0416001c015839d0051003e395800f0027009405a400f806a004435f800f006e003421f8019005e004c30b80850046007415d9089034a3f8c38687d50ebe3f3c47387a70efa0b4400d86a50d4214840374037800a030a01ac72b0165008600383a3005500169b28021000a14340544005800a02a2010c021001d00ce004896c805b26b44b6821b13510096395800f0049002600482b10019002600482ab1e4d002615b82b1001100ae03b81588033263c00c40158b960052013c20b0225008e00f80a480431434002401f95ca005e00780a8800b001447a40018002090a009c00103fd00460008026800f0484003400f800e0004029400d800201fa004c0011a410016295800680030004688800100120032000c72b01661cac002800100d10016007872b000a02a45728010800b001c0068005282e011a008c007180200640068185005e02743e8907f014a08c4a05400f800e0034395809b0021))) (q (ReplayFast.packedGroup 2 0xfcc0048018803b1cac007800d088e03fc00e830d0032102c01180431eae27da011c00f0e56003422184470892008c50089d513ba1c3441b83b28047003c395800d0886111c9fb8f5711fe272c12889d6803b1cac007800d088e267c7ab899880371cac31e80168033003c395800d088e26cc7ab89a4802b) (q (ReplayFast.packedGroup 1 0xe3958017000613c40054003800a1cac007800d088e03fc1058017004a000c00f80110d7e001c0eb815b00620054010802b073a136c00d8677003a) (ReplayFast.packedGroup 0 0xe56004c00886cb010a000c006800103c9)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37703 : (runProg 6 (evenMask 217) (s37703,get4 s37703 0) p37703).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1.H1 := by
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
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
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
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
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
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
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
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
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2914 := (m.upC 56 0 [57, 58] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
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
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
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
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 49, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [24, 58] 0 1 (by decide))
  have Z5891 := (m.poolC false [12] [24, 58] 1 0 (by decide))
  have Z5923 := (m.poolC false [39] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5959 := (m.poolC false [3, 6] [58] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 29] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [24] 0 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6055 := (m.poolC false [5, 23] [58] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [58] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 29] [24] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 29] [58] 0 0 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6101 := (m.poolC false [6, 9] [24] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6103 := (m.poolC false [6, 9] [58] 0 0 (by decide))
  have Z6105 := (m.poolC false [6, 12] [24] 0 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 12] [58] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [24] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 23] [58] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [58] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [24] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6135 := (m.poolC false [6, 34] [58] 0 0 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6145 := (m.poolC false [6, 45] [24] 0 0 (by decide))
  have Z6148 := (m.poolC false [6, 45] [58] 0 1 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 46] [58] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6169 := (m.poolC false [9, 12] [24] 0 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6171 := (m.poolC false [9, 12] [58] 0 0 (by decide))
  have Z6176 := (m.poolC false [9, 15] [58] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [58] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 39] [58] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 45] [24] 1 0 (by decide))
  have Z6213 := (m.poolC false [9, 46] [24] 0 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6215 := (m.poolC false [9, 46] [58] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 23] [58] 0 1 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6253 := (m.poolC false [12, 33] [24] 0 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6255 := (m.poolC false [12, 33] [58] 0 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6272 := (m.poolC false [12, 45] [58] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 46] [24] 1 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6276 := (m.poolC false [12, 46] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6303 := (m.poolC false [15, 23] [58] 0 0 (by decide))
  have Z6304 := (m.poolC false [15, 23] [58] 0 1 (by decide))
  have Z6309 := (m.poolC false [15, 33] [24] 0 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6311 := (m.poolC false [15, 33] [58] 0 0 (by decide))
  have Z6312 := (m.poolC false [15, 33] [58] 0 1 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6327 := (m.poolC false [15, 45] [58] 0 0 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6331 := (m.poolC false [15, 46] [58] 0 0 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6473 := (m.poolC false [23, 46] [24] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6475 := (m.poolC false [23, 46] [58] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 46] [58] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6493 := (m.poolC false [29, 33] [24] 0 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6495 := (m.poolC false [29, 33] [58] 0 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6509 := (m.poolC false [29, 45] [24] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6511 := (m.poolC false [29, 45] [58] 0 0 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 45] [58] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 46] [24] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 45] [24] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6579 := (m.poolC false [34, 45] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6581 := (m.poolC false [34, 46] [24] 0 0 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6609 := (m.poolC false [39, 46] [24] 0 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6611 := (m.poolC false [39, 46] [58] 0 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6621 := (m.poolC false [39, 54] [24] 0 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6623 := (m.poolC false [39, 54] [58] 0 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6653 := (m.poolC false [45, 46] [24] 0 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6655 := (m.poolC false [45, 46] [58] 0 0 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6667 := (m.poolC false [45, 54] [58] 0 0 (by decide))
  have Z6681 := (m.poolC false [46, 54] [24] 0 0 (by decide))
  have Z6682 := (m.poolC false [46, 54] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 29, 45] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [9, 29, 46] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  intro h8 h21 h38 h47 h52 h54 h72 h82 h85 h108 h111 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u53 := (R u54 (R u37 (R u21 Z2710 21) 37) 54)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u64 := (R u128 Z3264 128)
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s37703 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3446,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z772 u111 111),(R (R (R Z4901 u8 8) u72 72) u124 124),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1541,Z6571,Z1541,Z1541⟩,⟨(R (R (R Z2456 u44 44) u47 47) u64 64),Z7299,(R (R (R Z2456 u44 44) u47 47) u64 64),(R (R (R Z2456 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z163 u8 8),Z3663,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R (R Z1012 u18 18) u52 52),Z5953,(R (R Z1012 u18 18) u52 52),(R (R Z1012 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6762,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2748 u85 85) u118 118),Z7665,(R (R Z2748 u85 85) u118 118),(R (R Z2748 u85 85) u118 118)⟩⟩,⟨⟨Z501,Z3859,Z501,Z501⟩,⟨(R Z1200 u85 85),(R (R Z6083 u47 47) u111 111),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u101 Z1897 101),Z6922,(R u101 Z1897 101),(R u101 Z1897 101)⟩,(R u121 Z2945 121)⟩,⟨⟨Z671,(R (R Z4757 u8 8) u72 72),Z671,Z671⟩,⟨(R u91 Z1393 91),(R (R Z6274 u47 47) u111 111),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u108 Z2158 108),(R (R Z7113 u47 47) u111 111),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z3234 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3517,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z801 u8 8),Z5089,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u27 Z1564 27),(R (R Z6610 u47 47) u111 111),(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨(R Z2511 u53 53),Z7356,(R Z2511 u53 53),(R Z2511 u53 53)⟩⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),Z3718,(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u21 Z1047 21),Z5986,(R u21 Z1047 21),(R u21 Z1047 21)⟩,⟨Z1786,Z6791,Z1786,Z1786⟩,⟨(R Z2828 u53 53),Z7735,(R Z2828 u53 53),(R Z2828 u53 53)⟩⟩,⟨⟨(R u91 Z546 91),(R (R Z3976 u8 8) u72 72),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1232,Z6130,Z1232,Z1232⟩,⟨(R u37 Z1970 37),(R (R Z6977 u47 47) u111 111),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u121 Z2981 121)⟩,⟨⟨Z687,(R (R Z4797 u8 8) u72 72),Z687,Z687⟩,⟨(R u91 Z1426 91),Z6319,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2260 108),(R (R Z7147 u47 47) u111 111),(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u128 Z3310 128)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3572,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u82 (R u65 Z866 65) 82),Z5340,(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,⟨Z1608,Z6713,Z1608,Z1608⟩,⟨Z2594,Z7434,Z2594,Z2594⟩⟩,⟨⟨(R Z348 u72 72),Z3763,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u82 Z1133 82),(R (R Z6010 u47 47) u111 111),(R u82 Z1133 82),(R u82 Z1133 82)⟩,⟨(R (R Z1842 u44 44) u52 52),Z6848,(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨(R u54 Z2862 54),Z7806,(R u54 Z2862 54),(R u54 Z2862 54)⟩⟩,⟨⟨(R u108 Z595 108),(R (R Z4024 u8 8) u72 72),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6171,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R Z2035 u8 8) u38 38),(R (R Z7011 u47 47) u111 111),(R (R Z2035 u8 8) u38 38),(R (R Z2035 u8 8) u38 38)⟩,(R u57 Z3111 57)⟩,⟨⟨Z708,(R (R Z4819 u8 8) u72 72),Z708,Z708⟩,⟨(R Z1499 u85 85),Z6464,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨(R u101 Z2307 101),Z7193,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3341⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3619,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u27 Z945 27),Z5417,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1643,Z6737,Z1643,Z1643⟩,⟨(R u116 Z2677 116),Z7466,(R u116 Z2677 116),(R u116 Z2677 116)⟩⟩,⟨⟨Z472,Z3818,Z472,Z472⟩,⟨(R u21 Z1164 21),Z6055,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u116 (R u108 Z1861 108) 116),Z6892,(R u116 (R u108 Z1861 108) 116),(R u116 (R u108 Z1861 108) 116)⟩,(R u57 Z2917 57)⟩,⟨⟨Z628,Z4508,Z628,Z628⟩,⟨(R u27 Z1368 27),Z6245,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨Z2117,Z7059,Z2117,Z2117⟩,(R u54 Z3166 54)⟩,⟨⟨Z725,(R (R Z4857 u8 8) u72 72),Z725,Z725⟩,⟨Z1520,(R (R Z6514 u47 47) u111 111),Z1520,Z1520⟩,⟨(R Z2351 u38 38),Z7248,(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3388⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3463,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z776 u111 111),Z4953,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1545,Z6579,Z1545,Z1545⟩,⟨(R u128 (R u108 Z2473 108) 128),Z7333,(R u128 (R u108 Z2473 108) 128),(R u128 (R u108 Z2473 108) 128)⟩⟩,⟨⟨(R Z188 u72 72),Z3670,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u116 (R u82 Z1019 82) 116),Z5959,(R u116 (R u82 Z1019 82) 116),(R u116 (R u82 Z1019 82) 116)⟩,⟨Z1728,Z6770,Z1728,Z1728⟩,⟨(R u54 Z2771 54),Z7688,(R u54 Z2771 54),(R u54 Z2771 54)⟩⟩,⟨⟨Z508,Z3863,Z508,Z508⟩,⟨Z1208,Z6095,Z1208,Z1208⟩,⟨(R u101 Z1904 101),(R (R Z6927 u47 47) u111 111),(R u101 Z1904 101),(R u101 Z1904 101)⟩,(R u57 Z2949 57)⟩,⟨⟨Z675,(R (R (R Z4765 u8 8) u72 72) u124 124),Z675,Z675⟩,⟨(R u27 Z1397 27),Z6288,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2162,Z7122,Z2162,Z2162⟩,(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z806,Z5098,Z806,Z806⟩,⟨(R u27 Z1572 27),Z6622,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨Z2537,(R (R Z7365 u47 47) u111 111),Z2537,Z2537⟩⟩,⟨⟨(R Z295 u72 72),Z3724,(R Z295 u72 72),(R Z295 u72 72)⟩,⟨(R (R u21 (R Z1068 u5 5) 21) u53 53),Z5994,(R (R u21 (R Z1068 u5 5) 21) u53 53),(R (R u21 (R Z1068 u5 5) 21) u53 53)⟩,⟨Z1791,Z6823,Z1791,Z1791⟩,⟨Z2836,(R (R Z7743 u47 47) u111 111),Z2836,Z2836⟩⟩,⟨⟨(R u91 Z555 91),(R (R Z3984 u8 8) u72 72),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R Z1250 u72 72),Z6135,(R Z1250 u72 72),(R Z1250 u72 72)⟩,⟨(R u101 Z1987 101),(R (R Z6987 u47 47) u111 111),(R u101 Z1987 101),(R u101 Z1987 101)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z691,(R (R Z4802 u8 8) u72 72),Z691,Z691⟩,⟨(R u21 Z1449 21),(R (R Z6329 u47 47) u111 111),(R u21 Z1449 21),(R u21 Z1449 21)⟩,⟨(R u108 Z2271 108),(R (R Z7165 u47 47) u111 111),(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u128 Z3314 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z3579,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u82 Z921 82),Z5352,(R u82 Z921 82),(R u82 Z921 82)⟩,⟨Z1623,Z6719,Z1623,Z1623⟩,⟨(R Z2616 u52 52),Z7442,(R Z2616 u52 52),(R Z2616 u52 52)⟩⟩,⟨⟨Z406,Z3780,Z406,Z406⟩,⟨Z1148,Z6030,Z1148,Z1148⟩,⟨Z1848,Z6857,Z1848,Z1848⟩,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u108 Z604 108),(R (R Z4036 u8 8) u72 72),(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1329 u18 18),Z6196,(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R Z2060 u72 72),Z7037,(R Z2060 u72 72),(R Z2060 u72 72)⟩,(R u57 Z3124 57)⟩,⟨⟨Z712,(R (R (R Z4823 u8 8) u72 72) u124 124),Z712,Z712⟩,⟨Z1503,(R (R Z6475 u47 47) u111 111),Z1503,Z1503⟩,⟨(R u101 Z2322 101),Z7200,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3355⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3635,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z967 91),Z5444,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u128 Z1648 128),Z6742,(R u128 Z1648 128),(R u128 Z1648 128)⟩,⟨(R u116 Z2685 116),(R (R Z7638 u47 47) u111 111),(R u116 Z2685 116),(R u116 Z2685 116)⟩⟩,⟨⟨Z481,Z3825,Z481,Z481⟩,⟨Z1180,Z6061,Z1180,Z1180⟩,⟨(R u37 Z1878 37),Z6901,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z640 u5 5),(R Z4724 u124 124),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u91 Z1379 91),Z6250,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2135,Z7066,Z2135,Z2135⟩,(R u54 Z3178 54)⟩,⟨⟨Z732,(R (R Z4864 u8 8) u72 72),Z732,Z732⟩,⟨Z1526,Z6538,Z1526,Z1526⟩,⟨Z2362,Z7255,Z2362,Z2362⟩,Z3412⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3472,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z784,(R Z5051 u124 124),Z784,Z784⟩,⟨Z1550,(R (R Z6583 u47 47) u111 111),Z1550,Z1550⟩,⟨(R u128 Z2477 128),(R (R Z7338 u47 47) u111 111),(R u128 Z2477 128),(R u128 Z2477 128)⟩⟩,⟨⟨(R Z192 u72 72),Z3692,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u82 Z1027 82),Z5963,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨Z1736,Z6777,Z1736,Z1736⟩,⟨(R u54 (R (R Z2778 u38 38) u53 53) 54),Z7697,(R u54 (R (R Z2778 u38 38) u53 53) 54),(R u54 (R (R Z2778 u38 38) u53 53) 54)⟩⟩,⟨⟨Z512,Z3873,Z512,Z512⟩,⟨Z1216,Z6105,Z1216,Z1216⟩,⟨(R u101 Z1936 101),Z6937,(R u101 Z1936 101),(R u101 Z1936 101)⟩,(R u57 Z2953 57)⟩,⟨⟨Z679,(R (R Z4780 u8 8) u72 72),Z679,Z679⟩,⟨(R u27 Z1401 27),Z6309,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2198 108),Z7131,(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u128 Z3293 128)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3546,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z826,Z5105,Z826,Z826⟩,⟨(R u91 Z1586 91),(R (R Z6654 u47 47) u111 111),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R (R Z2565 u18 18) u52 52),Z7375,(R (R Z2565 u18 18) u52 52),(R (R Z2565 u18 18) u52 52)⟩⟩,⟨⟨Z300,Z3743,Z300,Z300⟩,⟨(R u54 (R u21 Z1099 21) 54),Z5998,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z1814,Z6830,Z1814,Z1814⟩,⟨Z2850,(R (R Z7761 u47 47) u111 111),Z2850,Z2850⟩⟩,⟨⟨Z566,(R (R Z3996 u8 8) u72 72),Z566,Z566⟩,⟨Z1254,Z6140,Z1254,Z1254⟩,⟨(R u101 Z2000 101),Z6995,(R u101 Z2000 101),(R u101 Z2000 101)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z700,(R (R Z4809 u8 8) u72 72),Z700,Z700⟩,⟨(R u21 Z1467 21),Z6341,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R (R u108 Z2275 108) u124 124),Z7179,(R (R u108 Z2275 108) u124 124),(R (R u108 Z2275 108) u124 124)⟩,Z3319⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3598,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u82 Z927 82),Z5362,(R u82 Z927 82),(R u82 Z927 82)⟩,⟨(R Z1631 u64 64),Z6723,(R Z1631 u64 64),(R Z1631 u64 64)⟩,⟨(R u116 Z2623 116),(R (R Z7448 u47 47) u111 111),(R u116 Z2623 116),(R u116 Z2623 116)⟩⟩,⟨⟨(R u65 Z434 65),Z3789,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u21 Z1152 21),Z6037,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u116 (R u108 Z1852 108) 116),Z6872,(R u116 (R u108 Z1852 108) 116),(R u116 (R u108 Z1852 108) 116)⟩,(R u128 Z2893 128)⟩,⟨⟨Z608,Z4052,Z608,Z608⟩,⟨(R u82 Z1344 82),Z6200,(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨Z2064,Z7044,Z2064,Z2064⟩,(R u121 Z3138 121)⟩,⟨⟨Z716,(R (R Z4832 u8 8) u72 72),Z716,Z716⟩,⟨Z1507,Z6494,Z1507,Z1507⟩,⟨Z2333,Z7232,Z2333,Z2333⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3642,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u91 Z979 91),Z5568,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u128 Z1652 128),Z6749,(R u128 Z1652 128),(R u128 Z1652 128)⟩,⟨(R (R u116 Z2694 116) u124 124),(R (R Z7647 u47 47) u111 111),(R (R u116 Z2694 116) u124 124),(R (R u116 Z2694 116) u124 124)⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨Z1184,Z6066,Z1184,Z1184⟩,⟨(R u101 Z1889 101),Z6907,(R u101 Z1889 101),(R u101 Z1889 101)⟩,(R u121 Z2935 121)⟩,⟨⟨Z648,(R (R Z4740 u8 8) u72 72),Z648,Z648⟩,⟨(R u91 Z1383 91),Z6256,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2144 108),Z7073,(R u108 Z2144 108),(R u108 Z2144 108)⟩,Z3194⟩,⟨⟨Z751,(R (R Z4885 u8 8) u72 72),Z751,Z751⟩,⟨Z1531,Z6548,Z1531,Z1531⟩,⟨Z2376,Z7266,Z2376,Z2376⟩,Z3420⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3510,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z793,Z5076,Z793,Z793⟩,⟨(R u27 Z1554 27),Z6596,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u128 Z2481 128),Z7347,(R u128 Z2481 128),(R u128 Z2481 128)⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3712,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u116 (R u82 Z1031 82) 116),Z5969,(R u116 (R u82 Z1031 82) 116),(R u116 (R u82 Z1031 82) 116)⟩,⟨Z1761,Z6784,Z1761,Z1761⟩,⟨Z2813,(R (R Z7718 u47 47) u111 111),Z2813,Z2813⟩⟩,⟨⟨(R u27 Z524 27),Z3880,(R u27 Z524 27),(R u27 Z524 27)⟩,⟨(R Z1224 u8 8),Z6121,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨Z1958,Z6944,Z1958,Z1958⟩,(R u121 Z2977 121)⟩,⟨⟨Z683,(R (R Z4786 u8 8) u72 72),Z683,Z683⟩,⟨(R u91 Z1421 91),Z6314,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u108 Z2251 108),Z7139,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u128 Z3300 128)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z830,Z5327,Z830,Z830⟩,⟨(R u91 Z1596 91),Z6667,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u116 Z2581 116),Z7425,(R u116 Z2581 116),(R u116 Z2581 116)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z3756,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u54 Z1110 54),Z6006,(R u54 Z1110 54),(R u54 Z1110 54)⟩,⟨Z1819,Z6840,Z1819,Z1819⟩,⟨Z2856,(R (R Z7782 u47 47) u111 111),Z2856,Z2856⟩⟩,⟨⟨Z577,(R (R Z4012 u8 8) u72 72),Z577,Z577⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z6152 u47 47) u111 111),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2028,Z7003,Z2028,Z2028⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z704,(R (R Z4813 u8 8) u72 72),Z704,Z704⟩,⟨(R Z1494 u85 85),Z6455,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨(R u37 Z2285 37),Z7186,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3326⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3604,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u82 Z933 82),(R Z5400 u124 124),(R u82 Z933 82),(R u82 Z933 82)⟩,⟨(R u128 Z1636 128),Z6731,(R u128 Z1636 128),(R u128 Z1636 128)⟩,⟨Z2639,(R (R Z7456 u47 47) u111 111),Z2639,Z2639⟩⟩,⟨⟨(R u65 Z450 65),Z3813,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u21 Z1160 21),Z6043,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1857,Z6886,Z1857,Z1857⟩,(R u128 (R u116 Z2903 116) 128)⟩,⟨⟨Z612,Z4144,Z612,Z612⟩,⟨(R u82 Z1353 82),(R (R Z6213 u47 47) u111 111),(R u82 Z1353 82),(R u82 Z1353 82)⟩,⟨(R u121 Z2093 121),Z7051,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z3149 121)⟩,⟨⟨Z720,(R (R Z4838 u8 8) u72 72),Z720,Z720⟩,⟨Z1513,Z6509,Z1513,Z1513⟩,⟨Z2341,Z7239,Z2341,Z2341⟩,Z3382⟩⟩,⟨⟨⟨Z149,Z3652,Z149,Z149⟩,⟨Z989,(R Z5783 u124 124),Z989,Z989⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6755,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R (R u116 Z2698 116) u124 124),(R (R Z7655 u47 47) u111 111),(R (R u116 Z2698 116) u124 124),(R (R u116 Z2698 116) u124 124)⟩⟩,⟨⟨Z496,Z3840,Z496,Z496⟩,⟨(R Z1196 u85 85),Z6072,(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u101 Z1893 101),(R (R Z6912 u47 47) u111 111),(R u101 Z1893 101),(R u101 Z1893 101)⟩,(R u121 Z2941 121)⟩,⟨⟨Z666,(R (R Z4751 u8 8) u72 72),Z666,Z666⟩,⟨(R u91 Z1388 91),Z6263,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2154 108),Z7080,(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z3203⟩,⟨⟨Z758,(R (R Z4894 u8 8) u72 72),Z758,Z758⟩,⟨Z1537,Z6562,Z1537,Z1537⟩,⟨Z2380,Z7281,Z2380,Z2380⟩,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3447,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z773 u111 111),Z4906,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1542,Z6572,Z1542,Z1542⟩,⟨(R (R (R Z2458 u44 44) u47 47) u64 64),Z7301,(R (R (R Z2458 u44 44) u47 47) u64 64),(R (R (R Z2458 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z164 u8 8),Z3665,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R (R Z1013 u18 18) u52 52),Z5954,(R (R Z1013 u18 18) u52 52),(R (R Z1013 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6767,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u54 Z2764 54),(R (R Z7673 u47 47) u111 111),(R u54 Z2764 54),(R u54 Z2764 54)⟩⟩,⟨⟨Z504,Z3860,Z504,Z504⟩,⟨Z1201,(R (R Z6084 u47 47) u111 111),Z1201,Z1201⟩,⟨(R u101 Z1898 101),Z6923,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2946⟩,⟨⟨Z672,(R (R Z4758 u8 8) u72 72),Z672,Z672⟩,⟨Z1394,(R (R Z6275 u47 47) u111 111),Z1394,Z1394⟩,⟨(R u108 Z2159 108),Z7116,(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R (R Z3236 u47 47) u64 64)⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3519,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z802 u8 8),Z5090,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1566 27),(R (R Z6611 u47 47) u111 111),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u121 Z2516 121),(R (R Z7357 u47 47) u111 111),(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R (R Z272 u5 5) u38 38),Z3719,(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z5988,(R (R u21 (R Z1065 u5 5) 21) u53 53),(R (R u21 (R Z1065 u5 5) 21) u53 53)⟩,⟨Z1787,Z6819,Z1787,Z1787⟩,⟨(R Z2829 u53 53),(R (R Z7736 u47 47) u111 111),(R Z2829 u53 53),(R Z2829 u53 53)⟩⟩,⟨⟨(R u91 Z548 91),(R (R Z3980 u8 8) u72 72),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1238,Z6132,Z1238,Z1238⟩,⟨(R u37 Z1971 37),Z6980,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u121 Z2982 121)⟩,⟨⟨Z688,(R (R Z4799 u8 8) u72 72),Z688,Z688⟩,⟨(R u91 Z1428 91),Z6320,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2262 108),Z7150,(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3574,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z910 82),Z5341,(R u82 Z910 82),(R u82 Z910 82)⟩,⟨Z1614,Z6714,Z1614,Z1614⟩,⟨Z2606,Z7435,Z2606,Z2606⟩⟩,⟨⟨(R Z349 u72 72),Z3773,(R Z349 u72 72),(R Z349 u72 72)⟩,⟨Z1135,(R (R Z6011 u47 47) u111 111),Z1135,Z1135⟩,⟨(R (R Z1843 u44 44) u52 52),Z6850,(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R u54 Z2863 54),(R (R Z7810 u47 47) u111 111),(R u54 Z2863 54),(R u54 Z2863 54)⟩⟩,⟨⟨(R u108 Z598 108),(R (R Z4028 u8 8) u72 72),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1307,Z6176,Z1307,Z1307⟩,⟨(R (R Z2037 u8 8) u38 38),(R (R Z7022 u47 47) u111 111),(R (R Z2037 u8 8) u38 38),(R (R Z2037 u8 8) u38 38)⟩,(R u57 Z3112 57)⟩,⟨⟨Z709,(R (R Z4820 u8 8) u72 72),Z709,Z709⟩,⟨Z1500,Z6471,Z1500,Z1500⟩,⟨(R u101 Z2310 101),Z7194,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3620,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z947 27),(R Z5428 u124 124),(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1644,Z6738,Z1644,Z1644⟩,⟨(R u116 Z2679 116),(R (R Z7474 u47 47) u111 111),(R u116 Z2679 116),(R u116 Z2679 116)⟩⟩,⟨⟨Z475,Z3820,Z475,Z475⟩,⟨Z1167,Z6056,Z1167,Z1167⟩,⟨(R u108 Z1862 108),Z6895,(R u108 Z1862 108),(R u108 Z1862 108)⟩,(R u57 Z2923 57)⟩,⟨⟨Z634,Z4512,Z634,Z634⟩,⟨(R u27 Z1371 27),Z6247,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2122,Z7060,Z2122,Z2122⟩,(R u54 Z3167 54)⟩,⟨⟨Z726,(R (R Z4859 u8 8) u72 72),Z726,Z726⟩,⟨Z1521,(R (R Z6516 u47 47) u111 111),Z1521,Z1521⟩,⟨(R Z2353 u38 38),Z7249,(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3390⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3467,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z777,Z4956,Z777,Z777⟩,⟨Z1546,Z6580,Z1546,Z1546⟩,⟨(R u108 Z2474 108),Z7334,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R Z189 u72 72),Z3689,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u116 Z1022 116),Z5960,(R u116 Z1022 116),(R u116 Z1022 116)⟩,⟨(R Z1733 u38 38),Z6771,(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨(R u54 (R (R Z2774 u38 38) u53 53) 54),Z7691,(R u54 (R (R Z2774 u38 38) u53 53) 54),(R u54 (R (R Z2774 u38 38) u53 53) 54)⟩⟩,⟨⟨Z509,Z3864,Z509,Z509⟩,⟨Z1210,Z6101,Z1210,Z1210⟩,⟨(R u101 Z1932 101),Z6934,(R u101 Z1932 101),(R u101 Z1932 101)⟩,(R u57 Z2950 57)⟩,⟨⟨Z676,(R (R Z4771 u8 8) u72 72),Z676,Z676⟩,⟨(R u27 Z1398 27),Z6301,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2168,(R (R Z7123 u47 47) u111 111),Z2168,Z2168⟩,Z3252⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z815,(R Z5099 u124 124),Z815,Z815⟩,⟨(R u91 Z1580 91),Z6623,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2541,Z7368,Z2541,Z2541⟩⟩,⟨⟨(R Z296 u72 72),Z3735,(R Z296 u72 72),(R Z296 u72 72)⟩,⟨Z1095,Z5995,Z1095,Z1095⟩,⟨Z1799,(R (R Z6824 u47 47) u111 111),Z1799,Z1799⟩,⟨Z2839,Z7746,Z2839,Z2839⟩⟩,⟨⟨(R u91 Z557 91),(R (R Z3988 u8 8) u72 72),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R Z1251 u72 72),Z6137,(R Z1251 u72 72),(R Z1251 u72 72)⟩,⟨(R u101 Z1988 101),Z6990,(R u101 Z1988 101),(R u101 Z1988 101)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z694,(R (R Z4804 u8 8) u72 72),Z694,Z694⟩,⟨(R u21 Z1455 21),(R (R Z6330 u47 47) u111 111),(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨(R (R u108 Z2272 108) u124 124),Z7176,(R (R u108 Z2272 108) u124 124),(R (R u108 Z2272 108) u124 124)⟩,(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3589,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u82 Z922 82),Z5356,(R u82 Z922 82),(R u82 Z922 82)⟩,⟨(R Z1628 u64 64),Z6720,(R Z1628 u64 64),(R Z1628 u64 64)⟩,⟨(R Z2618 u52 52),Z7444,(R Z2618 u52 52),(R Z2618 u52 52)⟩⟩,⟨⟨(R u1 Z411 1),Z3784,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u21 Z1149 21),Z6033,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u108 Z1849 108),(R (R Z6858 u47 47) u111 111),(R u108 Z1849 108),(R u108 Z1849 108)⟩,(R u128 (R u116 Z2890 116) 128)⟩,⟨⟨Z605,(R (R (R Z4040 u8 8) u72 72) u124 124),Z605,Z605⟩,⟨Z1330,Z6197,Z1330,Z1330⟩,⟨(R Z2061 u72 72),Z7041,(R Z2061 u72 72),(R Z2061 u72 72)⟩,(R u121 Z3132 121)⟩,⟨⟨Z713,(R (R Z4826 u8 8) u72 72),Z713,Z713⟩,⟨Z1504,(R (R Z6476 u47 47) u111 111),Z1504,Z1504⟩,⟨Z2329,Z7228,Z2329,Z2329⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3637,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u91 Z970 91),Z5452,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1649,(R (R Z6743 u47 47) u111 111),Z1649,Z1649⟩,⟨(R u116 Z2686 116),Z7641,(R u116 Z2686 116),(R u116 Z2686 116)⟩⟩,⟨⟨Z482,Z3828,Z482,Z482⟩,⟨Z1181,Z6062,Z1181,Z1181⟩,⟨(R u37 Z1879 37),Z6902,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 Z2932 121)⟩,⟨⟨(R Z642 u5 5),(R (R Z4733 u8 8) u72 72),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u91 Z1380 91),Z6253,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2137,Z7070,Z2137,Z2137⟩,(R Z3181 u64 64)⟩,⟨⟨Z738,(R (R (R Z4865 u8 8) u72 72) u124 124),Z738,Z738⟩,⟨Z1527,Z6545,Z1527,Z1527⟩,⟨Z2367,Z7257,Z2367,Z2367⟩,Z3413⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3475,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z787,Z5058,Z787,Z787⟩,⟨Z1551,(R (R Z6584 u47 47) u111 111),Z1551,Z1551⟩,⟨(R u128 (R u108 Z2478 108) 128),Z7341,(R u128 (R u108 Z2478 108) 128),(R u128 (R u108 Z2478 108) 128)⟩⟩,⟨⟨(R Z193 u72 72),Z3694,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u116 (R u82 Z1028 82) 116),Z5964,(R u116 (R u82 Z1028 82) 116),(R u116 (R u82 Z1028 82) 116)⟩,⟨(R Z1737 u38 38),Z6781,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u54 (R Z2779 u38 38) 54),Z7699,(R u54 (R Z2779 u38 38) 54),(R u54 (R Z2779 u38 38) 54)⟩⟩,⟨⟨(R u27 Z515 27),Z3874,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1219,Z6106,Z1219,Z1219⟩,⟨(R u101 Z1938 101),Z6938,(R u101 Z1938 101),(R u101 Z1938 101)⟩,(R u57 Z2954 57)⟩,⟨⟨Z680,(R (R Z4782 u8 8) u72 72),Z680,Z680⟩,⟨(R u27 Z1402 27),Z6310,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2205 108),(R (R Z7132 u47 47) u111 111),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u128 Z3294 128)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3550,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z827 u72 72),Z5144,(R Z827 u72 72),(R Z827 u72 72)⟩,⟨(R u91 Z1590 91),(R (R Z6655 u47 47) u111 111),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u116 Z2570 116),(R (R Z7383 u47 47) u111 111),(R u116 Z2570 116),(R u116 Z2570 116)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z3746,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u21 Z1103 21),Z5999,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z1815,Z6833,Z1815,Z1815⟩,⟨Z2853,Z7770,Z2853,Z2853⟩⟩,⟨⟨Z567,(R (R Z4000 u8 8) u72 72),Z567,Z567⟩,⟨(R u57 (R u27 Z1258 27) 57),Z6145,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2011,(R (R Z6996 u47 47) u111 111),Z2011,Z2011⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z701,(R (R (R Z4810 u8 8) u72 72) u124 124),Z701,Z701⟩,⟨Z1470,Z6343,Z1470,Z1470⟩,⟨Z2276,Z7180,Z2276,Z2276⟩,Z3321⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3599,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u82 Z930 82),(R Z5370 u124 124),(R u82 Z930 82),(R u82 Z930 82)⟩,⟨(R Z1632 u64 64),Z6725,(R Z1632 u64 64),(R Z1632 u64 64)⟩,⟨(R u116 Z2626 116),Z7451,(R u116 Z2626 116),(R u116 Z2626 116)⟩⟩,⟨⟨(R u65 Z437 65),Z3791,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1155,Z6038,Z1155,Z1155⟩,⟨(R u108 Z1853 108),(R (R Z6876 u47 47) u111 111),(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u128 Z2894 128)⟩,⟨⟨(R u108 Z609 108),Z4107,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1345,Z6202,Z1345,Z1345⟩,⟨(R u57 Z2067 57),Z7045,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z3142 121)⟩,⟨⟨Z717,(R (R Z4834 u8 8) u72 72),Z717,Z717⟩,⟨Z1510,Z6495,Z1510,Z1510⟩,⟨Z2335,(R (R Z7233 u47 47) u111 111),Z2335,Z2335⟩,Z3376⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3644,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u91 Z980 91),Z5656,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1653,Z6752,Z1653,Z1653⟩,⟨(R (R u116 Z2695 116) u124 124),Z7650,(R (R u116 Z2695 116) u124 124),(R (R u116 Z2695 116) u124 124)⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨Z1193,Z6067,Z1193,Z1193⟩,⟨(R u101 Z1890 101),Z6908,(R u101 Z1890 101),(R u101 Z1890 101)⟩,(R u121 Z2938 121)⟩,⟨⟨Z656,(R (R Z4747 u8 8) u72 72),Z656,Z656⟩,⟨(R u91 Z1384 91),Z6258,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2145 108),Z7074,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u128 Z3196 128)⟩,⟨⟨Z752,(R (R Z4887 u8 8) u72 72),Z752,Z752⟩,⟨Z1534,(R (R Z6549 u47 47) u111 111),Z1534,Z1534⟩,⟨Z2377,(R (R Z7267 u47 47) u111 111),Z2377,Z2377⟩,Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3512,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z796,Z5077,Z796,Z796⟩,⟨(R u27 Z1558 27),Z6606,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u57 Z2490 57),(R (R Z7348 u47 47) u111 111),(R u57 Z2490 57),(R u57 Z2490 57)⟩⟩,⟨⟨Z247,Z3713,Z247,Z247⟩,⟨(R u116 Z1033 116),Z5970,(R u116 Z1033 116),(R u116 Z1033 116)⟩,⟨Z1762,Z6785,Z1762,Z1762⟩,⟨Z2815,Z7721,Z2815,Z2815⟩⟩,⟨⟨(R u27 Z528 27),Z3881,(R u27 Z528 27),(R u27 Z528 27)⟩,⟨(R Z1225 u8 8),Z6123,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u37 Z1959 37),Z6972,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R u121 Z2978 121)⟩,⟨⟨Z684,(R (R Z4787 u8 8) u72 72),Z684,Z684⟩,⟨(R u91 Z1422 91),Z6316,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u108 Z2253 108),(R (R Z7140 u47 47) u111 111),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u128 Z3304 128)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3566,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u21 (R u1 Z842 1) 21),Z5328,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u91 Z1597 91),(R (R Z6681 u47 47) u111 111),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u116 (R u82 Z2582 82) 116),Z7428,(R u116 (R u82 Z2582 82) 116),(R u116 (R u82 Z2582 82) 116)⟩⟩,⟨⟨(R Z326 u5 5),Z3758,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u54 Z1111 54),Z6007,(R u54 Z1111 54),(R u54 Z1111 54)⟩,⟨Z1822,Z6842,Z1822,Z1822⟩,⟨Z2857,Z7785,Z2857,Z2857⟩⟩,⟨⟨Z579,(R (R Z4016 u8 8) u72 72),Z579,Z579⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6162,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2032 u38 38),(R (R Z7004 u47 47) u111 111),(R Z2032 u38 38),(R Z2032 u38 38)⟩,(R (R (R Z3077 u44 44) u52 52) u64 64)⟩,⟨⟨Z705,(R (R Z4814 u8 8) u72 72),Z705,Z705⟩,⟨(R Z1495 u85 85),Z6456,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨(R u37 Z2294 37),Z7190,(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3327⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3613,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u82 Z934 82),(R Z5412 u124 124),(R u82 Z934 82),(R u82 Z934 82)⟩,⟨Z1640,Z6732,Z1640,Z1640⟩,⟨Z2646,Z7459,Z2646,Z2646⟩⟩,⟨⟨Z459,Z3814,Z459,Z459⟩,⟨(R u21 Z1161 21),Z6044,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R u116 (R u108 Z1858 108) 116),Z6889,(R u116 (R u108 Z1858 108) 116),(R u116 (R u108 Z1858 108) 116)⟩,(R u116 Z2904 116)⟩,⟨⟨Z618,Z4156,Z618,Z618⟩,⟨Z1356,(R (R Z6214 u47 47) u111 111),Z1356,Z1356⟩,⟨(R u121 Z2096 121),Z7056,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z3150 121)⟩,⟨⟨Z722,(R (R Z4845 u8 8) u72 72),Z722,Z722⟩,⟨Z1516,Z6510,Z1516,Z1516⟩,⟨Z2342,Z7242,Z2342,Z2342⟩,Z3384⟩⟩,⟨⟨⟨Z151,Z3658,Z151,Z151⟩,⟨Z995,Z5874,Z995,Z995⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6756,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R (R u116 Z2699 116) u124 124),Z7658,(R (R u116 Z2699 116) u124 124),(R (R u116 Z2699 116) u124 124)⟩⟩,⟨⟨Z497,Z3841,Z497,Z497⟩,⟨(R Z1197 u85 85),Z6078,(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u101 Z1894 101),Z6915,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R u121 Z2942 121)⟩,⟨⟨Z668,(R (R Z4753 u8 8) u72 72),Z668,Z668⟩,⟨(R u91 Z1389 91),Z6264,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2155 108),Z7108,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R Z3209 u118 118)⟩,⟨⟨Z761,(R (R (R Z4898 u8 8) u72 72) u124 124),Z761,Z761⟩,⟨Z1538,Z6564,Z1538,Z1538⟩,⟨Z2381,(R (R Z7285 u47 47) u111 111),Z2381,Z2381⟩,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3449,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z774 u111 111),Z4911,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1543,Z6577,Z1543,Z1543⟩,⟨(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R Z7302 u47 47) u111 111),(R (R (R Z2460 u44 44) u47 47) u64 64),(R (R (R Z2460 u44 44) u47 47) u64 64)⟩⟩,⟨⟨(R Z166 u8 8),Z3666,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1015 u18 18) u52 52),Z5955,(R (R Z1015 u18 18) u52 52),(R (R Z1015 u18 18) u52 52)⟩,⟨Z1712,Z6768,Z1712,Z1712⟩,⟨(R u54 Z2766 54),Z7676,(R u54 Z2766 54),(R u54 Z2766 54)⟩⟩,⟨⟨Z506,Z3861,Z506,Z506⟩,⟨Z1202,Z6093,Z1202,Z1202⟩,⟨(R u101 Z1899 101),Z6924,(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R u57 Z2947 57)⟩,⟨⟨Z673,(R (R Z4759 u8 8) u72 72),Z673,Z673⟩,⟨(R u27 Z1395 27),(R (R Z6276 u47 47) u111 111),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2160,Z7118,Z2160,Z2160⟩,(R u128 Z3239 128)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z803 u8 8),Z5092,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u27 Z1570 27),(R (R Z6612 u47 47) u111 111),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u121 Z2519 121),Z7360,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨Z293,Z3721,Z293,Z293⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z5990,(R (R u21 (R Z1066 u5 5) 21) u53 53),(R (R u21 (R Z1066 u5 5) 21) u53 53)⟩,⟨Z1788,Z6820,Z1788,Z1788⟩,⟨(R Z2830 u53 53),Z7739,(R Z2830 u53 53),(R Z2830 u53 53)⟩⟩,⟨⟨(R u91 Z550 91),(R (R Z3982 u8 8) u72 72),(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R Z1248 u72 72),Z6133,(R Z1248 u72 72),(R Z1248 u72 72)⟩,⟨(R u37 Z1974 37),Z6983,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R Z2998 u124 124)⟩,⟨⟨Z689,(R (R Z4800 u8 8) u72 72),Z689,Z689⟩,⟨(R Z1446 u124 124),Z6325,(R Z1446 u124 124),(R Z1446 u124 124)⟩,⟨(R u108 Z2267 108),(R (R Z7158 u47 47) u111 111),(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z3575,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u82 Z914 82),(R Z5349 u124 124),(R u82 Z914 82),(R u82 Z914 82)⟩,⟨Z1617,Z6715,Z1617,Z1617⟩,⟨Z2613,Z7438,Z2613,Z2613⟩⟩,⟨⟨(R Z350 u72 72),Z3775,(R Z350 u72 72),(R Z350 u72 72)⟩,⟨(R u82 Z1138 82),(R (R Z6012 u47 47) u111 111),(R u82 Z1138 82),(R u82 Z1138 82)⟩,⟨(R u108 Z1846 108),(R (R Z6851 u47 47) u111 111),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨Z2869,(R (R Z7835 u47 47) u111 111),Z2869,Z2869⟩⟩,⟨⟨(R u108 Z600 108),(R (R Z4032 u8 8) u72 72),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1319,Z6190,Z1319,Z1319⟩,⟨Z2058,Z7025,Z2058,Z2058⟩,(R u57 Z3117 57)⟩,⟨⟨Z710,(R (R Z4821 u8 8) u72 72),Z710,Z710⟩,⟨Z1501,(R (R Z6473 u47 47) u111 111),Z1501,Z1501⟩,⟨(R u101 Z2311 101),Z7196,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3352⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3632,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z951 27),Z5431,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1646,Z6739,Z1646,Z1646⟩,⟨(R u116 Z2680 116),Z7477,(R u116 Z2680 116),(R u116 Z2680 116)⟩⟩,⟨⟨Z478,Z3823,Z478,Z478⟩,⟨Z1168,Z6057,Z1168,Z1168⟩,⟨(R u116 Z1863 116),(R (R Z6896 u47 47) u111 111),(R u116 Z1863 116),(R u116 Z1863 116)⟩,(R u57 Z2926 57)⟩,⟨⟨Z637,Z4576,Z637,Z637⟩,⟨(R u27 Z1377 27),Z6248,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2126,Z7062,Z2126,Z2126⟩,(R u54 Z3175 54)⟩,⟨⟨Z727,(R (R Z4861 u8 8) u72 72),Z727,Z727⟩,⟨Z1522,Z6526,Z1522,Z1522⟩,⟨(R Z2354 u38 38),Z7251,(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3403⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3469,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z781,(R Z4963 u124 124),Z781,Z781⟩,⟨Z1548,(R (R Z6581 u47 47) u111 111),Z1548,Z1548⟩,⟨(R u128 Z2475 128),Z7335,(R u128 Z2475 128),(R u128 Z2475 128)⟩⟩,⟨⟨(R Z190 u72 72),Z3690,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u116 Z1025 116),Z5961,(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R Z1734 u38 38),Z6773,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u54 (R (R Z2776 u38 38) u53 53) 54),(R (R Z7692 u47 47) u111 111),(R u54 (R (R Z2776 u38 38) u53 53) 54),(R u54 (R (R Z2776 u38 38) u53 53) 54)⟩⟩,⟨⟨Z510,Z3866,Z510,Z510⟩,⟨Z1212,Z6102,Z1212,Z1212⟩,⟨(R u101 Z1933 101),Z6935,(R u101 Z1933 101),(R u101 Z1933 101)⟩,(R u57 Z2951 57)⟩,⟨⟨Z677,(R (R Z4772 u8 8) u72 72),Z677,Z677⟩,⟨(R u27 Z1399 27),Z6303,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2170,Z7126,Z2170,Z2170⟩,(R Z3263 u111 111)⟩⟩,⟨⟨⟨Z35,Z3539,Z35,Z35⟩,⟨(R Z824 u72 72),Z5100,(R Z824 u72 72),(R Z824 u72 72)⟩,⟨(R u91 Z1584 91),Z6624,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u54 Z2547 54),Z7371,(R u54 Z2547 54),(R u54 Z2547 54)⟩⟩,⟨⟨(R Z297 u72 72),Z3739,(R Z297 u72 72),(R Z297 u72 72)⟩,⟨(R u21 Z1097 21),Z5996,(R u21 Z1097 21),(R u21 Z1097 21)⟩,⟨Z1812,Z6827,Z1812,Z1812⟩,⟨Z2841,(R (R Z7754 u47 47) u111 111),Z2841,Z2841⟩⟩,⟨⟨(R u91 Z558 91),(R (R Z3991 u8 8) u72 72),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R Z1252 u72 72),Z6138,(R Z1252 u72 72),(R Z1252 u72 72)⟩,⟨(R u101 Z1996 101),Z6992,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z698,(R (R Z4806 u8 8) u72 72),Z698,Z698⟩,⟨(R u21 Z1456 21),(R (R Z6331 u47 47) u111 111),(R u21 Z1456 21),(R u21 Z1456 21)⟩,⟨(R (R u108 Z2273 108) u124 124),Z7177,(R (R u108 Z2273 108) u124 124),(R (R u108 Z2273 108) u124 124)⟩,(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z3593,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u82 Z924 82),(R Z5360 u124 124),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R Z1629 u64 64),Z6721,(R Z1629 u64 64),(R Z1629 u64 64)⟩,⟨(R Z2619 u52 52),Z7445,(R Z2619 u52 52),(R Z2619 u52 52)⟩⟩,⟨⟨(R u1 Z415 1),Z3786,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u21 Z1150 21),Z6034,(R u21 Z1150 21),(R u21 Z1150 21)⟩,⟨(R u116 Z1850 116),Z6861,(R u116 Z1850 116),(R u116 Z1850 116)⟩,(R u116 Z2891 116)⟩,⟨⟨(R u108 Z606 108),(R (R Z4044 u8 8) u72 72),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1331 u18 18),Z6198,(R Z1331 u18 18),(R Z1331 u18 18)⟩,⟨(R Z2062 u72 72),Z7042,(R Z2062 u72 72),(R Z2062 u72 72)⟩,(R u121 Z3136 121)⟩,⟨⟨Z714,(R (R Z4827 u8 8) u72 72),Z714,Z714⟩,⟨Z1505,Z6488,Z1505,Z1505⟩,⟨Z2330,Z7229,Z2330,Z2330⟩,Z3372⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3639,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u91 Z971 91),Z5521,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u128 Z1650 128),Z6746,(R u128 Z1650 128),(R u128 Z1650 128)⟩,⟨(R u116 Z2689 116),Z7644,(R u116 Z2689 116),(R u116 Z2689 116)⟩⟩,⟨⟨Z483,Z3830,Z483,Z483⟩,⟨Z1182,Z6064,Z1182,Z1182⟩,⟨(R u37 Z1882 37),Z6905,(R u37 Z1882 37),(R u37 Z1882 37)⟩,(R u121 Z2933 121)⟩,⟨⟨(R Z643 u5 5),(R (R Z4736 u8 8) u72 72),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u91 Z1381 91),Z6254,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2138 u44 44),Z7071,(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u128 Z3187 128)⟩,⟨⟨(R Z747 u47 47),(R (R Z4866 u8 8) u72 72),(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1528,Z6546,Z1528,Z1528⟩,⟨Z2374,(R (R Z7260 u47 47) u111 111),Z2374,Z2374⟩,Z3415⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3508,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z789,Z5073,Z789,Z789⟩,⟨Z1552,Z6594,Z1552,Z1552⟩,⟨(R u108 Z2479 108),Z7343,(R u108 Z2479 108),(R u108 Z2479 108)⟩⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z3696,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u82 Z1029 82),Z5965,(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨Z1759,Z6782,Z1759,Z1759⟩,⟨Z2806,(R (R Z7700 u47 47) u111 111),Z2806,Z2806⟩⟩,⟨⟨(R u27 Z518 27),Z3875,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1222 u8 8),Z6108,(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1940 101),Z6940,(R u101 Z1940 101),(R u101 Z1940 101)⟩,(R u57 Z2955 57)⟩,⟨⟨Z681,(R (R Z4784 u8 8) u72 72),Z681,Z681⟩,⟨(R u27 Z1403 27),Z6311,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R Z2222 u111 111),Z7135,(R Z2222 u111 111),(R Z2222 u111 111)⟩,(R u128 Z3298 128)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3551,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z828 u72 72),Z5218,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R u91 Z1591 91),Z6665,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R u116 (R u82 Z2571 82) 116),(R (R Z7390 u47 47) u111 111),(R u116 (R u82 Z2571 82) 116),(R u116 (R u82 Z2571 82) 116)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z3747,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1104 21) 54),Z6000,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z1817,(R (R Z6834 u47 47) u111 111),Z1817,Z1817⟩,⟨Z2854,(R (R Z7771 u47 47) u111 111),Z2854,Z2854⟩⟩,⟨⟨Z570,(R (R Z4004 u8 8) u72 72),Z570,Z570⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6148,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨Z2016,Z6999,Z2016,Z2016⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z702,(R (R Z4811 u8 8) u72 72),Z702,Z702⟩,⟨Z1476,Z6453,Z1476,Z1476⟩,⟨(R u37 Z2281 37),Z7182,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3322⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3602,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u82 Z931 82),Z5372,(R u82 Z931 82),(R u82 Z931 82)⟩,⟨Z1634,(R (R Z6726 u47 47) u111 111),Z1634,Z1634⟩,⟨(R u116 Z2627 116),Z7453,(R u116 Z2627 116),(R u116 Z2627 116)⟩⟩,⟨⟨(R u65 Z441 65),Z3810,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1157,Z6039,Z1157,Z1157⟩,⟨(R u116 Z1854 116),Z6884,(R u116 Z1854 116),(R u116 Z1854 116)⟩,Z2895⟩,⟨⟨(R u108 Z610 108),Z4115,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u82 Z1347 82),Z6203,(R u82 Z1347 82),(R u82 Z1347 82)⟩,⟨(R u57 Z2070 57),Z7047,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z3143 121)⟩,⟨⟨Z718,(R (R (R Z4835 u8 8) u72 72) u124 124),Z718,Z718⟩,⟨Z1511,Z6498,Z1511,Z1511⟩,⟨Z2336,Z7236,Z2336,Z2336⟩,Z3378⟩⟩,⟨⟨⟨Z139,Z3645,Z139,Z139⟩,⟨(R u91 Z982 91),(R Z5660 u124 124),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6753,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u116 Z2696 116),Z7652,(R u116 Z2696 116),(R u116 Z2696 116)⟩⟩,⟨⟨Z489,Z3837,Z489,Z489⟩,⟨Z1194,Z6068,Z1194,Z1194⟩,⟨(R u101 Z1891 101),Z6909,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R u121 Z2939 121)⟩,⟨⟨Z660,(R (R (R Z4748 u8 8) u72 72) u124 124),Z660,Z660⟩,⟨(R u91 Z1385 91),Z6260,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2148,Z7076,Z2148,Z2148⟩,(R u128 Z3197 128)⟩,⟨⟨Z753,(R (R Z4890 u8 8) u72 72),Z753,Z753⟩,⟨Z1535,(R (R Z6550 u47 47) u111 111),Z1535,Z1535⟩,⟨Z2378,Z7270,Z2378,Z2378⟩,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3514,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z798 u8 8),(R Z5085 u124 124),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u27 Z1559 27),Z6608,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u57 Z2497 57),Z7353,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z3715,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1034 116),Z5972,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1763,Z6787,Z1763,Z1763⟩,⟨Z2824,(R (R Z7725 u47 47) u111 111),Z2824,Z2824⟩⟩,⟨⟨(R u27 Z531 27),Z3883,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1227 u8 8),Z6124,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u37 Z1961 37),Z6973,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R u121 Z2979 121)⟩,⟨⟨Z685,(R (R Z4789 u8 8) u72 72),Z685,Z685⟩,⟨(R u91 Z1423 91),Z6317,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2256 108),Z7143,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u128 Z3305 128)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3568,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u21 (R u1 Z849 1) 21),Z5329,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u91 Z1598 91),(R (R Z6682 u47 47) u111 111),(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R u116 (R u82 Z2583 82) 116),(R (R Z7429 u47 47) u111 111),(R u116 (R u82 Z2583 82) 116),(R u116 (R u82 Z2583 82) 116)⟩⟩,⟨⟨Z343,Z3760,Z343,Z343⟩,⟨(R u54 Z1115 54),Z6008,(R u54 Z1115 54),(R u54 Z1115 54)⟩,⟨Z1825,(R (R Z6843 u47 47) u111 111),Z1825,Z1825⟩,⟨Z2858,(R (R Z7789 u47 47) u111 111),Z2858,Z2858⟩⟩,⟨⟨Z582,(R (R Z4020 u8 8) u72 72),Z582,Z582⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6169,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z7007,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,Z3105⟩,⟨⟨Z706,(R (R Z4815 u8 8) u72 72),Z706,Z706⟩,⟨Z1496,Z6461,Z1496,Z1496⟩,⟨(R u37 Z2296 37),Z7191,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3337⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3614,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u82 Z935 82),(R Z5415 u124 124),(R u82 Z935 82),(R u82 Z935 82)⟩,⟨(R u128 Z1641 128),Z6733,(R u128 Z1641 128),(R u128 Z1641 128)⟩,⟨(R u116 Z2674 116),Z7462,(R u116 Z2674 116),(R u116 Z2674 116)⟩⟩,⟨⟨Z460,Z3816,Z460,Z460⟩,⟨(R u21 Z1162 21),Z6053,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R u108 Z1859 108),Z6890,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u128 Z2905 128)⟩,⟨⟨Z621,(R Z4180 u124 124),Z621,Z621⟩,⟨(R u27 Z1363 27),(R (R Z6215 u47 47) u111 111),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u121 Z2102 121),Z7057,(R u121 Z2102 121),(R u121 Z2102 121)⟩,Z3155⟩,⟨⟨Z723,(R (R (R Z4846 u8 8) u72 72) u124 124),Z723,Z723⟩,⟨Z1518,Z6511,Z1518,Z1518⟩,⟨Z2345,(R (R Z7243 u47 47) u111 111),Z2345,Z2345⟩,Z3385⟩⟩,⟨⟨⟨Z161,Z3660,Z161,Z161⟩,⟨Z1006,Z5891,Z1006,Z1006⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6758,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u101 Z2738 101),Z7661,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z498,Z3854,Z498,Z498⟩,⟨(R Z1198 u85 85),(R (R Z6081 u47 47) u111 111),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u101 Z1895 101),Z6917,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R u121 Z2943 121)⟩,⟨⟨Z669,(R (R Z4755 u8 8) u72 72),Z669,Z669⟩,⟨(R u91 Z1390 91),Z6270,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u108 Z2156 108),Z7109,(R u108 Z2156 108),(R u108 Z2156 108)⟩,Z3211⟩,⟨⟨Z764,(R (R Z4899 u8 8) u72 72),Z764,Z764⟩,⟨Z1539,Z6569,Z1539,Z1539⟩,⟨Z2435,Z7296,Z2435,Z2435⟩,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3456,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z775 u111 111),Z4948,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1544,Z6578,Z1544,Z1544⟩,⟨(R u108 Z2472 108),Z7332,(R u108 Z2472 108),(R u108 Z2472 108)⟩⟩,⟨⟨(R Z167 u8 8),Z3668,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u82 Z1018 82),Z5958,(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨Z1726,Z6769,Z1726,Z1726⟩,⟨(R u54 Z2768 54),(R (R Z7680 u47 47) u111 111),(R u54 Z2768 54),(R u54 Z2768 54)⟩⟩,⟨⟨Z507,Z3862,Z507,Z507⟩,⟨Z1206,Z6094,Z1206,Z1206⟩,⟨(R u101 Z1901 101),Z6926,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z2948 57)⟩,⟨⟨Z674,(R (R Z4764 u8 8) u72 72),Z674,Z674⟩,⟨(R u27 Z1396 27),Z6286,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨Z2161,Z7119,Z2161,Z2161⟩,(R u128 Z3241 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z804,Z5096,Z804,Z804⟩,⟨(R u27 Z1571 27),Z6621,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u121 Z2529 121),Z7362,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨(R Z294 u72 72),Z3722,(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R (R u21 (R Z1067 u5 5) 21) u53 53),Z5993,(R (R u21 (R Z1067 u5 5) 21) u53 53),(R (R u21 (R Z1067 u5 5) 21) u53 53)⟩,⟨Z1789,Z6821,Z1789,Z1789⟩,⟨(R Z2832 u53 53),Z7742,(R Z2832 u53 53),(R Z2832 u53 53)⟩⟩,⟨⟨(R u91 Z554 91),(R (R Z3983 u8 8) u72 72),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1249,Z6134,Z1249,Z1249⟩,⟨(R u101 Z1985 101),Z6986,(R u101 Z1985 101),(R u101 Z1985 101)⟩,Z2999⟩,⟨⟨Z690,(R (R Z4801 u8 8) u72 72),Z690,Z690⟩,⟨Z1447,Z6327,Z1447,Z1447⟩,⟨(R (R u108 Z2270 108) u124 124),Z7161,(R (R u108 Z2270 108) u124 124),(R (R u108 Z2270 108) u124 124)⟩,(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3577,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u82 Z920 82),Z5350,(R u82 Z920 82),(R u82 Z920 82)⟩,⟨Z1620,Z6716,Z1620,Z1620⟩,⟨(R Z2615 u52 52),(R (R Z7439 u47 47) u111 111),(R Z2615 u52 52),(R Z2615 u52 52)⟩⟩,⟨⟨Z352,Z3776,Z352,Z352⟩,⟨(R (R Z1145 u85 85) u118 118),Z6022,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨(R u116 Z1847 116),Z6854,(R u116 Z1847 116),(R u116 Z1847 116)⟩,(R u54 Z2875 54)⟩,⟨⟨Z602,(R (R Z4035 u8 8) u72 72),Z602,Z602⟩,⟨Z1326,Z6194,Z1326,Z1326⟩,⟨(R Z2059 u72 72),(R (R Z7029 u47 47) u111 111),(R Z2059 u72 72),(R Z2059 u72 72)⟩,(R u57 Z3118 57)⟩,⟨⟨Z711,(R (R Z4822 u8 8) u72 72),Z711,Z711⟩,⟨Z1502,(R (R Z6474 u47 47) u111 111),Z1502,Z1502⟩,⟨(R u101 Z2320 101),(R (R Z7197 u47 47) u111 111),(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3633,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z954 27),Z5441,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u128 Z1647 128),Z6740,(R u128 Z1647 128),(R u128 Z1647 128)⟩,⟨(R u116 Z2683 116),(R (R Z7481 u47 47) u111 111),(R u116 Z2683 116),(R u116 Z2683 116)⟩⟩,⟨⟨Z480,Z3824,Z480,Z480⟩,⟨Z1173,Z6059,Z1173,Z1173⟩,⟨(R u116 (R u108 Z1864 108) 116),Z6899,(R u116 (R u108 Z1864 108) 116),(R u116 (R u108 Z1864 108) 116)⟩,(R u57 Z2929 57)⟩,⟨⟨(R Z639 u5 5),Z4688,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u91 Z1378 91),Z6249,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2134,(R (R Z7063 u47 47) u111 111),Z2134,Z2134⟩,(R u54 Z3176 54)⟩,⟨⟨Z729,(R (R Z4862 u8 8) u72 72),Z729,Z729⟩,⟨Z1524,Z6534,Z1524,Z1524⟩,⟨(R Z2355 u38 38),(R (R Z7252 u47 47) u111 111),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3410⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3470,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z783,Z5025,Z783,Z783⟩,⟨Z1549,(R (R Z6582 u47 47) u111 111),Z1549,Z1549⟩,⟨Z2476,Z7337,Z2476,Z2476⟩⟩,⟨⟨Z191,Z3691,Z191,Z191⟩,⟨(R u82 Z1026 82),Z5962,(R u82 Z1026 82),(R u82 Z1026 82)⟩,⟨(R Z1735 u38 38),(R (R Z6774 u47 47) u111 111),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u54 (R (R Z2777 u38 38) u53 53) 54),Z7695,(R u54 (R (R Z2777 u38 38) u53 53) 54),(R u54 (R (R Z2777 u38 38) u53 53) 54)⟩⟩,⟨⟨Z511,Z3868,Z511,Z511⟩,⟨Z1214,Z6103,Z1214,Z1214⟩,⟨(R u101 Z1935 101),Z6936,(R u101 Z1935 101),(R u101 Z1935 101)⟩,(R u57 Z2952 57)⟩,⟨⟨Z678,(R (R Z4777 u8 8) u72 72),Z678,Z678⟩,⟨(R u27 Z1400 27),Z6304,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R (R Z2193 u44 44) u47 47),Z7128,(R (R Z2193 u44 44) u47 47),(R (R Z2193 u44 44) u47 47)⟩,(R u128 Z3292 128)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3545,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z825 u72 72),Z5103,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R u91 Z1585 91),(R (R Z6653 u47 47) u111 111),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u54 Z2558 54),(R (R Z7372 u47 47) u111 111),(R u54 Z2558 54),(R u54 Z2558 54)⟩⟩,⟨⟨Z298,Z3742,Z298,Z298⟩,⟨(R u21 Z1098 21),Z5997,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1813,Z6829,Z1813,Z1813⟩,⟨Z2843,Z7757,Z2843,Z2843⟩⟩,⟨⟨Z565,(R (R Z3992 u8 8) u72 72),Z565,Z565⟩,⟨(R Z1253 u72 72),Z6139,(R Z1253 u72 72),(R Z1253 u72 72)⟩,⟨(R u101 Z1997 101),Z6993,(R u101 Z1997 101),(R u101 Z1997 101)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z699,(R (R Z4807 u8 8) u72 72),Z699,Z699⟩,⟨(R u21 Z1461 21),(R (R Z6332 u47 47) u111 111),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R (R u108 Z2274 108) u124 124),Z7178,(R (R u108 Z2274 108) u124 124),(R (R u108 Z2274 108) u124 124)⟩,Z3317⟩⟩,⟨⟨⟨Z88,Z3595,Z88,Z88⟩,⟨(R u82 Z926 82),Z5361,(R u82 Z926 82),(R u82 Z926 82)⟩,⟨(R Z1630 u64 64),Z6722,(R Z1630 u64 64),(R Z1630 u64 64)⟩,⟨(R u116 Z2621 116),Z7447,(R u116 Z2621 116),(R u116 Z2621 116)⟩⟩,⟨⟨Z429,Z3787,Z429,Z429⟩,⟨(R u21 Z1151 21),Z6035,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z1851,(R (R Z6869 u47 47) u111 111),Z1851,Z1851⟩,(R u116 Z2892 116)⟩,⟨⟨(R u108 Z607 108),(R (R Z4048 u8 8) u72 72),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R Z1332 u18 18),Z6199,(R Z1332 u18 18),(R Z1332 u18 18)⟩,⟨(R Z2063 u72 72),Z7043,(R Z2063 u72 72),(R Z2063 u72 72)⟩,(R u121 Z3137 121)⟩,⟨⟨Z715,(R (R Z4828 u8 8) u72 72),Z715,Z715⟩,⟨Z1506,Z6493,Z1506,Z1506⟩,⟨Z2332,Z7230,Z2332,Z2332⟩,Z3373⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3641,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u91 Z977 91),(R Z5529 u124 124),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u128 Z1651 128),Z6748,(R u128 Z1651 128),(R u128 Z1651 128)⟩,⟨(R u116 Z2692 116),Z7646,(R u116 Z2692 116),(R u116 Z2692 116)⟩⟩,⟨⟨Z484,Z3831,Z484,Z484⟩,⟨Z1183,Z6065,Z1183,Z1183⟩,⟨(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),Z6906,(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53),(R (R (R u37 (R Z1888 u5 5) 37) u38 38) u53 53)⟩,(R u121 Z2934 121)⟩,⟨⟨Z647,(R (R Z4739 u8 8) u72 72),Z647,Z647⟩,⟨(R u91 Z1382 91),Z6255,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2140 u44 44),Z7072,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R u128 Z3188 128)⟩,⟨⟨(R Z749 u47 47),(R (R Z4872 u8 8) u72 72),(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1530,Z6547,Z1530,Z1530⟩,⟨Z2375,Z7263,Z2375,Z2375⟩,Z3417⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3509,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z790,Z5075,Z790,Z790⟩,⟨Z1553,Z6595,Z1553,Z1553⟩,⟨(R u128 (R u108 Z2480 108) 128),Z7344,(R u128 (R u108 Z2480 108) 128),(R u128 (R u108 Z2480 108) 128)⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3708,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u116 (R u82 Z1030 82) 116),Z5966,(R u116 (R u82 Z1030 82) 116),(R u116 (R u82 Z1030 82) 116)⟩,⟨Z1760,Z6783,Z1760,Z1760⟩,⟨Z2811,(R (R Z7707 u47 47) u111 111),Z2811,Z2811⟩⟩,⟨⟨(R u27 Z522 27),Z3879,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1223,Z6110,Z1223,Z1223⟩,⟨(R Z1957 u118 118),(R (R Z6941 u47 47) u111 111),(R Z1957 u118 118),(R Z1957 u118 118)⟩,(R u57 Z2956 57)⟩,⟨⟨Z682,(R (R Z4785 u8 8) u72 72),Z682,Z682⟩,⟨(R u27 Z1404 27),Z6312,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u108 Z2250 108),Z7137,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u128 Z3299 128)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3563,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z829 u72 72),Z5313,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨(R u91 Z1592 91),Z6666,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u82 Z2577 82),Z7424,(R u82 Z2577 82),(R u82 Z2577 82)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z3749,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u54 (R u21 Z1105 21) 54),Z6005,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z1818,Z6837,Z1818,Z1818⟩,⟨Z2855,Z7774,Z2855,Z2855⟩⟩,⟨⟨Z576,(R (R Z4008 u8 8) u72 72),Z576,Z576⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6150 u47 47) u111 111),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨Z2019,Z7001,Z2019,Z2019⟩,(R (R (R Z3073 u44 44) u52 52) u64 64)⟩,⟨⟨Z703,(R (R Z4812 u8 8) u72 72),Z703,Z703⟩,⟨Z1483,Z6454,Z1483,Z1483⟩,⟨(R u37 Z2284 37),(R (R Z7183 u47 47) u111 111),(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3325⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3603,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u82 Z932 82),Z5378,(R u82 Z932 82),(R u82 Z932 82)⟩,⟨Z1635,Z6729,Z1635,Z1635⟩,⟨(R u116 Z2630 116),Z7455,(R u116 Z2630 116),(R u116 Z2630 116)⟩⟩,⟨⟨(R u65 Z443 65),Z3811,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1158,Z6041,Z1158,Z1158⟩,⟨(R u108 Z1855 108),Z6885,(R u108 Z1855 108),(R u108 Z1855 108)⟩,(R u128 (R u116 Z2902 116) 128)⟩,⟨⟨(R u108 Z611 108),Z4140,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u82 Z1350 82),Z6210,(R u82 Z1350 82),(R u82 Z1350 82)⟩,⟨(R u57 Z2076 57),(R (R Z7048 u47 47) u111 111),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u121 Z3144 121)⟩,⟨⟨Z719,(R (R Z4836 u8 8) u72 72),Z719,Z719⟩,⟨Z1512,Z6500,Z1512,Z1512⟩,⟨Z2339,Z7238,Z2339,Z2339⟩,Z3380⟩⟩,⟨⟨⟨Z141,Z3651,Z141,Z141⟩,⟨Z985,Z5770,Z985,Z985⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6754,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R (R u116 Z2697 116) u124 124),Z7654,(R (R u116 Z2697 116) u124 124),(R (R u116 Z2697 116) u124 124)⟩⟩,⟨⟨Z491,Z3839,Z491,Z491⟩,⟨(R Z1195 u85 85),Z6070,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u101 Z1892 101),Z6911,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R u121 Z2940 121)⟩,⟨⟨Z665,(R (R Z4749 u8 8) u72 72),Z665,Z665⟩,⟨(R u91 Z1387 91),Z6262,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2150,(R (R Z7077 u47 47) u111 111),Z2150,Z2150⟩,(R u128 Z3200 128)⟩,⟨⟨Z755,(R (R (R Z4891 u8 8) u72 72) u124 124),Z755,Z755⟩,⟨Z1536,(R (R Z6552 u47 47) u111 111),Z1536,Z1536⟩,⟨Z2379,(R (R Z7278 u47 47) u111 111),Z2379,Z2379⟩,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3515,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z799 u8 8),Z5088,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u27 Z1560 27),(R (R Z6609 u47 47) u111 111),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u57 Z2503 57),Z7354,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),Z3716,(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u116 Z1035 116),Z5982,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1765,(R (R Z6788 u47 47) u111 111),Z1765,Z1765⟩,⟨(R Z2827 u53 53),Z7733,(R Z2827 u53 53),(R Z2827 u53 53)⟩⟩,⟨⟨(R u91 Z544 91),Z3886,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1229,Z6126,Z1229,Z1229⟩,⟨(R u37 Z1962 37),Z6976,(R u37 Z1962 37),(R u37 Z1962 37)⟩,(R u121 Z2980 121)⟩,⟨⟨Z686,(R (R (R Z4796 u8 8) u72 72) u124 124),Z686,Z686⟩,⟨(R u91 Z1425 91),Z6318,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2258 108),Z7146,(R u108 Z2258 108),(R u108 Z2258 108)⟩,(R u128 Z3306 128)⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z3570,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u82 (R u65 Z859 65) 82),Z5338,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,⟨Z1606,(R (R Z6684 u47 47) u111 111),Z1606,Z1606⟩,⟨(R u82 Z2587 82),Z7432,(R u82 Z2587 82),(R u82 Z2587 82)⟩⟩,⟨⟨(R Z347 u72 72),Z3762,(R Z347 u72 72),(R Z347 u72 72)⟩,⟨(R u82 Z1132 82),(R (R Z6009 u47 47) u111 111),(R u82 Z1132 82),(R u82 Z1132 82)⟩,⟨Z1831,Z6846,Z1831,Z1831⟩,⟨Z2859,(R (R Z7803 u47 47) u111 111),Z2859,Z2859⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z4022 u8 8) u72 72),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6170,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2034 u8 8) u38 38),Z7010,(R (R Z2034 u8 8) u38 38),(R (R Z2034 u8 8) u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z707,(R (R Z4816 u8 8) u72 72),Z707,Z707⟩,⟨(R Z1498 u85 85),Z6463,(R Z1498 u85 85),(R Z1498 u85 85)⟩,⟨(R Z2299 u47 47),Z7192,(R Z2299 u47 47),(R Z2299 u47 47)⟩,Z3339⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3616,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u27 Z941 27),(R Z5416 u124 124),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u128 Z1642 128),Z6736,(R u128 Z1642 128),(R u128 Z1642 128)⟩,⟨(R u116 Z2676 116),(R (R Z7463 u47 47) u111 111),(R u116 Z2676 116),(R u116 Z2676 116)⟩⟩,⟨⟨Z463,Z3817,Z463,Z463⟩,⟨(R u21 Z1163 21),Z6054,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R u116 Z1860 116),Z6891,(R u116 Z1860 116),(R u116 Z1860 116)⟩,(R u57 Z2914 57)⟩,⟨⟨Z622,(R Z4460 u124 124),Z622,Z622⟩,⟨(R u27 Z1364 27),Z6226,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨Z2112,Z7058,Z2112,Z2112⟩,Z3158⟩,⟨⟨Z724,(R (R Z4855 u8 8) u72 72),Z724,Z724⟩,⟨Z1519,Z6512,Z1519,Z1519⟩,⟨Z2348,Z7246,Z2348,Z2348⟩,Z3386⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3661,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R (R Z1011 u18 18) u52 52),Z5923,(R (R Z1011 u18 18) u52 52),(R (R Z1011 u18 18) u52 52)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6759 u47 47) u111 111),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u101 Z2740 101),(R (R Z7662 u47 47) u111 111),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z500,Z3858,Z500,Z500⟩,⟨Z1199,(R (R Z6082 u47 47) u111 111),Z1199,Z1199⟩,⟨(R u101 Z1896 101),Z6921,(R u101 Z1896 101),(R u101 Z1896 101)⟩,(R u121 Z2944 121)⟩,⟨⟨Z670,(R (R Z4756 u8 8) u72 72),Z670,Z670⟩,⟨(R u91 Z1391 91),Z6272,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u108 Z2157 108),Z7112,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R Z3233 u64 64)⟩,⟨⟨Z771,(R (R Z4900 u8 8) u72 72),Z771,Z771⟩,⟨Z1540,Z6570,Z1540,Z1540⟩,⟨Z2450,Z7297,Z2450,Z2450⟩,Z3445⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37703 ok37703)
