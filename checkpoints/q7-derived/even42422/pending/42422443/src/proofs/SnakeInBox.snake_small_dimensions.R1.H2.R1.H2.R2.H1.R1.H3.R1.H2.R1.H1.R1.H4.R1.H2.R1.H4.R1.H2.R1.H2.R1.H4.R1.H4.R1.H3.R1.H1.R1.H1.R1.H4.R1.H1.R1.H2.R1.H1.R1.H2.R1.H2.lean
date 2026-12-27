import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1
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
private def s24682 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1035935129564659776) (lf 57349) (lf 57349)) (node (lf 15503515783) (lf 98415686975500) (lf 15503515783) (lf 15503515783)) (node (lf 647235) (lf 8191147083631627206676) (lf 647235) (lf 647235)) (lf 2040055)) (node (node (lf 9740205152083657170948) (lf 756688306724732952) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 12819226767) (lf 14899634270) (lf 12819226767) (lf 12819226767)) (node (lf 16711753881) (lf 7305703376888051138596) (lf 16711753881) (lf 16711753881)) (lf 3547567)) (node (node (lf 86321931657349) (lf 8412580075608140677150) (lf 86321931657349) (lf 86321931657349)) (node (lf 516119) (lf 891787497708158984) (lf 516119) (lf 516119)) (node (lf 13134604257418382180388) (lf 8781650087062056714310) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3547567)) (node (node (lf 6375596047) (lf 9371846808334429126708) (lf 6375596047) (lf 6375596047)) (node (lf 12953575583) (lf 8707863078881247084556) (lf 12953575583) (lf 12953575583)) (lf 132507192090855) (lf 3441021))) (node (node (node (lf 1335443) (lf 1135024766928781398) (lf 1335443) (lf 1335443)) (node (lf 828755251310133384) (lf 891794098066341908) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 16174882961) (lf 108861583835156) (lf 16174882961) (lf 16174882961)) (lf 16980599003)) (node (node (lf 9887652997285959254020) (lf 8855148809891132719132) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 11216124835161333678124) (lf 7305541231908302716936) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14967070875) (lf 122056797306916) (lf 14967070875) (lf 14967070875)) (lf 3293455)) (node (node (lf 14429708439) (lf 864783493874843688) (lf 14429708439) (lf 14429708439)) (node (lf 9076653869361316282518) (lf 8781650052977196253192) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 131407143297191) (lf 3490133)) (node (node (lf 6509813785) (lf 1116998268757999680) (lf 6509813785) (lf 6509813785)) (node (lf 106115624272048) (lf 84671925010446) (lf 106115624272048) (lf 106115624272048)) (lf 132507192107185) (lf 139651064135806))) (node (node (node (lf 10000343173) (lf 1144046259834699888) (lf 10000343173) (lf 10000343173)) (node (lf 59926672416805) (lf 90163980427300) (lf 59926672416805) (lf 59926672416805)) (node (lf 1531287650685304900) (lf 90170288537626) (lf 1531287650685304900) (lf 1531287650685304900)) (lf 2089087)) (node (node (lf 95668115996815) (lf 7896071240443822080028) (lf 95668115996815) (lf 95668115996815)) (node (lf 132504104607917) (lf 6493920521460625080328) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825498701855) (lf 8707755012281399296048) (lf 69825498701855) (lf 69825498701855)) (lf 3277089)) (node (node (lf 85232590957989897477251082) (lf 8412499018511429255212) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 16711622809) (lf 8781316788803793485836) (lf 16711622809) (lf 16711622809)) (lf 1958123) (lf 3391845)) (node (node (lf 1351717) (lf 1117024657037197408) (lf 1351717) (lf 1351717)) (node (lf 11953940559313576148996) (lf 8191237152325639897102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 2056439) (lf 878307491728326696))) (node (node (node (lf 9597689991) (lf 864793392700719162) (lf 9597689991) (lf 9597689991)) (node (lf 130304007577741) (lf 2023484) (lf 130304007577741) (lf 130304007577741)) (node (lf 52232641470535) (lf 8707745992987516633114) (lf 52232641470535) (lf 52232641470535)) (lf 70927023743041)) (node (node (lf 10403094675) (lf 9298275991627431346204) (lf 10403094675) (lf 10403094675)) (node (lf 1482805) (lf 8781343808202534502408) (lf 1482805) (lf 1482805)) (node (lf 6913040483) (lf 15838576700) (lf 6913040483) (lf 6913040483)) (lf 3391797)) (node (node (lf 1946329101) (lf 1026915279752134700) (lf 1946329101) (lf 1946329101)) (node (lf 35738221977629) (lf 8707655913298387664908) (lf 35738221977629) (lf 35738221977629)) (lf 139104396091621) (lf 3342703)) (node (node (lf 8412490009117514285188) (lf 999873890375589896) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 963880284776317062) (lf 7231817312605183361044) (lf 963880284776317062) (lf 963880284776317062)) (lf 7852564565) (lf 107214061436974)))) (node (node (node (node (lf 286727) (lf 1144021520621748288) (lf 286727) (lf 286727)) (node (lf 26940786647049) (lf 12013649934) (lf 26940786647049) (lf 26940786647049)) (node (lf 876635) (lf 882786895388966932) (lf 876635) (lf 876635)) (lf 2039929)) (node (node (lf 7379382255801213173892) (lf 810731502253277208) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8781505959783715618958) (lf 15838666860) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 136353804779672) (lf 891802890870947876) (lf 136353804779672) (lf 136353804779672)) (lf 3227913)) (node (node (lf 7822230218758660702340) (lf 9371810767442782191646) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1515687) (lf 7305793433487435923464) (lf 1515687) (lf 1515687)) (node (lf 134706081079461) (lf 8781713137456840015942) (lf 134706081079461) (lf 134706081079461)) (lf 3260741)) (node (node (lf 122606218076303) (lf 8855301948771138011194) (lf 122606218076303) (lf 122606218076303)) (node (lf 17114325179) (lf 130851279847436) (lf 17114325179) (lf 17114325179)) (lf 140203907735727) (lf 3441023))) (node (node (node (lf 1089541) (lf 131954482479200) (lf 1089541) (lf 1089541)) (node (lf 15772016813) (lf 16577101844) (lf 15772016813) (lf 15772016813)) (node (lf 1966224) (lf 8707863083279293595668) (lf 1966224) (lf 1966224)) (lf 17114816699)) (node (node (lf 85771571798148) (lf 7084324429206577840156) (lf 85771571798148) (lf 85771571798148)) (node (lf 106114751783085) (lf 8781280757807751200776) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698586269) (lf 130852890460196) (lf 14698586269) (lf 14698586269)) (lf 3195157)) (node (node (lf 1677893641) (lf 9371810772940340330536) (lf 1677893641) (lf 1677893641)) (node (lf 4362543145) (lf 9127854088) (lf 4362543145) (lf 4362543145)) (lf 1925227) (lf 3473751)) (node (node (lf 6510092317) (lf 9150666030031676768320) (lf 6510092317) (lf 6510092317)) (node (lf 106115624272048) (lf 738668408241160206) (lf 106115624272048) (lf 106115624272048)) (lf 1007733) (lf 878300893853155356))) (node (node (node (lf 11074117765) (lf 774702708455473176) (lf 11074117765) (lf 11074117765)) (node (lf 33538124849165) (lf 11006271524) (lf 33538124849165) (lf 33538124849165)) (node (lf 14295916693) (lf 8191147086930162090010) (lf 14295916693) (lf 14295916693)) (lf 1148555360443678910)) (node (node (lf 97316511015049) (lf 9371810766343270563868) (lf 97316511015049) (lf 97316511015049)) (node (lf 132503030800529) (lf 8191020976244990836744) (lf 132503030800529) (lf 132503030800529)) (node (lf 105784551419033653416149022) (lf 8781650074967428808752) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3309861)) (node (node (lf 120409073901723) (lf 9371756731943835041836) (lf 120409073901723) (lf 120409073901723)) (node (lf 16845856923) (lf 7305604284502109274124) (lf 16845856923) (lf 16845856923)) (lf 62129722662957) (lf 3424615)) (node (node (lf 55528357437477) (lf 1144050653250650208) (lf 55528357437477) (lf 55528357437477)) (node (lf 1026930679425286276) (lf 882783600880680974) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 2056419) (lf 1116999921246863400))) (node (node (node (lf 10134610055) (lf 1135012668878323776) (lf 10134610055) (lf 10134610055)) (node (lf 26941189316623) (lf 13154803780) (lf 26941189316623) (lf 26941189316623)) (node (lf 14967038151) (lf 108861986488346) (lf 14967038151) (lf 14967038151)) (lf 70926889590849)) (node (node (lf 1220629) (lf 7084306415907579953182) (lf 1220629) (lf 1220629)) (node (lf 93091568025198314593337380) (lf 8191093033839028895752) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 15504023779) (lf 108864805060676) (lf 15504023779) (lf 15504023779)) (lf 3359031)) (node (node (lf 86322065875085) (lf 9371972904725949218860) (lf 86322065875085) (lf 86322065875085)) (node (lf 68723570810925) (lf 9395732492) (lf 68723570810925) (lf 68723570810925)) (lf 1135039063399416036) (lf 3473779)) (node (node (lf 1368103) (lf 9127223304) (lf 1368103) (lf 1368103)) (node (lf 40136939708425) (lf 8781343814799604269076) (lf 40136939708425) (lf 40136939708425)) (lf 16712114405) (lf 107214464090164)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1135017070347386952) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10920724715757726105608) (lf 1112485874916261908) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 1925339) (lf 1071938082557100052) (lf 1925339) (lf 1925339)) (lf 8523849851)) (node (node (lf 7379454317793767399556) (lf 1116976278525444120) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 35737416622121) (lf 1466496) (lf 35737416622121) (lf 35737416622121)) (node (lf 6376087579) (lf 8191237164420267802660) (lf 6376087579) (lf 6376087579)) (lf 3244301)) (node (node (lf 2080579607) (lf 1080950779504492574) (lf 2080579607) (lf 2080579607)) (node (lf 1466535) (lf 8781532959386884407304) (lf 1466535) (lf 1466535)) (node (lf 1062975421309026468) (lf 130856782774366) (lf 1062975421309026468) (lf 1062975421309026468)) (lf 3211591)) (node (node (lf 999886538786652302) (lf 9298185936127558189114) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9371810785588751483038) (lf 1071933685718958092) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 1144046262788374702) (lf 107214464483380))) (node (node (node (lf 4630585349) (lf 1080989267981631588) (lf 4630585349) (lf 4630585349)) (node (lf 102266259734690) (lf 792718200235491354) (lf 102266259734690) (lf 102266259734690)) (node (lf 5704933395) (lf 130851816718356) (lf 5704933395) (lf 5704933395)) (lf 70926889492541)) (node (node (lf 1171471) (lf 7084333436405832597532) (lf 1171471) (lf 1171471)) (node (lf 132503030849705) (lf 6493893499862860808200) (lf 132503030849705) (lf 132503030849705)) (node (lf 14631469212) (lf 1062946276330930224) (lf 14631469212) (lf 14631469212)) (lf 3195163)) (node (node (lf 10268893321) (lf 1035920280117837864) (lf 10268893321) (lf 10268893321)) (node (lf 12416622761) (lf 78074720927756) (lf 12416622761) (lf 12416622761)) (lf 7449960547) (lf 3211615)) (node (node (lf 1297089473536049180) (lf 9372062987713613070400) (lf 1297089473536049180) (lf 1297089473536049180)) (node (lf 811075) (lf 8707601871202370748430) (lf 811075) (lf 811075)) (lf 1007667) (lf 1116999920441557020))) (node (node (node (lf 13221798021) (lf 900806796556959774) (lf 13221798021) (lf 13221798021)) (node (lf 11879686309) (lf 1062947929356861476) (lf 11879686309) (lf 11879686309)) (node (lf 2007253) (lf 882790193923850266) (lf 2007253) (lf 2007253)) (lf 70927023841401)) (node (node (lf 9731940489) (lf 8855401011470265925660) (lf 9731940489) (lf 9731940489)) (node (lf 434227) (lf 666607520231620616) (lf 434227) (lf 434227)) (node (lf 140202699579551) (lf 891820483057057852) (lf 140202699579551) (lf 140202699579551)) (lf 3457321)) (node (node (lf 981886983952621714) (lf 7379562415175108132908) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 35738222026781) (lf 7231862344203410636812) (lf 35738222026781) (lf 35738222026781)) (lf 13429788193594314407980) (lf 3195245)) (node (node (lf 88255274414894044227608610) (lf 9372081028500401651824) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 56630687899719) (lf 8707863079980758712334) (lf 56630687899719) (lf 56630687899719)) (lf 1859763) (lf 878304193461829676))) (node (node (node (lf 13356032135) (lf 136349106503776) (lf 13356032135) (lf 13356032135)) (node (lf 61027123585039) (lf 1112519962998456388) (lf 61027123585039) (lf 61027123585039)) (node (lf 14430150857) (lf 8707863086577828479002) (lf 14430150857) (lf 14430150857)) (lf 70926621089889)) (node (node (lf 46732801155093) (lf 8412490003615593103390) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025301) (lf 738665114269679624) (lf 134702591025301) (lf 134702591025301)) (node (lf 1876069) (lf 8707863109667572662340) (lf 1876069) (lf 1876069)) (lf 3506487)) (node (node (lf 86321998758028) (lf 9298023799943902789678) (lf 86321998758028) (lf 86321998758028)) (node (lf 95509714830349899516968988) (lf 107761535320076) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 1957999) (lf 3408249)) (node (node (lf 6912598055) (lf 74775381598216) (lf 6912598055) (lf 6912598055)) (node (lf 110514274869385) (lf 7305649324896429572116) (lf 110514274869385) (lf 110514274869385)) (lf 16980549845) (lf 878307492936286266)))) (node (node (node (node (lf 1597573) (lf 1117009268907638868) (lf 1597573) (lf 1597573)) (node (lf 101716168319113) (lf 882786895388893204) (lf 101716168319113) (lf 101716168319113)) (node (lf 5302181903) (lf 8707745989688981749780) (lf 5302181903) (lf 5302181903)) (lf 8255266875)) (node (node (lf 1155085) (lf 7084261378811794538524) (lf 1155085) (lf 1155085)) (node (lf 62126769446957) (lf 6051162634893771505672) (lf 62126769446957) (lf 62126769446957)) (node (lf 2056411) (lf 882795695508586532) (lf 2056411) (lf 2056411)) (lf 3162383)) (node (node (lf 14429659287) (lf 9150359772062875484200) (lf 14429659287) (lf 14429659287)) (node (lf 2023615) (lf 8707754990291166740488) (lf 2023615) (lf 2023615)) (node (lf 1892455) (lf 15838740588) (lf 1892455) (lf 1892455)) (lf 3195211)) (node (node (lf 2080612377) (lf 954868680561950784) (lf 2080612377) (lf 2080612377)) (node (lf 70922862567473) (lf 6493947546356924235790) (lf 70922862567473) (lf 70922862567473)) (lf 62129856946225) (lf 126456924602470))) (node (node (node (lf 2483200005) (lf 1117019164512288870) (lf 2483200005) (lf 2483200005)) (node (lf 128655344124066) (lf 999883787658313754) (lf 128655344124066) (lf 128655344124066)) (node (lf 8043744303020015894674) (lf 6493992588950267789338) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 14020102025498824900668)) (node (node (lf 9961593105864873598986) (lf 9150395794262824747036) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 106114751766697) (lf 8707502788712033533960) (lf 106114751766697) (lf 106114751766697)) (node (lf 1826911) (lf 8707746005082144538672) (lf 1826911) (lf 1826911)) (lf 3326235)) (node (node (lf 828746454143238280) (lf 9372026945722454507560) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 12953526425) (lf 7231790286609372577804) (lf 12953526425) (lf 12953526425)) (lf 16846266603) (lf 3375457)) (node (node (lf 6644080675) (lf 1144024264971386952) (lf 6644080675) (lf 6644080675)) (node (lf 1859779) (lf 96766553096206) (lf 1859779) (lf 1859779)) (lf 2056437) (lf 107212987695134))) (node (node (node (lf 4764803079) (lf 864785696119324716) (lf 4764803079) (lf 4764803079)) (node (lf 15906218149) (lf 108863664209980) (lf 15906218149) (lf 15906218149)) (node (lf 16443416725) (lf 1071941381091983386) (lf 16443416725) (lf 16443416725)) (lf 70927023808625)) (node (node (lf 1204243) (lf 1134992876326617116) (lf 1204243) (lf 1204243)) (node (lf 1482931) (lf 7305604282303086018568) (lf 1482931) (lf 1482931)) (node (lf 139652943757470) (lf 13288128572) (lf 139652943757470) (lf 139652943757470)) (lf 3260721)) (node (node (lf 4093878299) (lf 8855301941074556616748) (lf 4093878299) (lf 4093878299)) (node (lf 68723570860085) (lf 7231916387398939181068) (lf 68723570860085) (lf 68723570860085)) (lf 139104396091627) (lf 3162479)) (node (node (lf 99517413531813) (lf 1112485874110955528) (lf 99517413531813) (lf 99517413531813)) (node (lf 98531217821732469624815622) (lf 9530507278) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (lf 8121131061) (lf 1080971124496269356))) (node (node (node (lf 9740061028098481635332) (lf 6641530511643681980440) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 97318524477583) (lf 16577511494) (lf 97318524477583) (lf 97318524477583)) (node (lf 14430052505) (lf 10335813658) (lf 14430052505) (lf 14430052505)) (lf 116061638510494949099438144)) (node (node (lf 83418980840616371454885892) (lf 7084387480700872769566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1098977826827436180) (lf 96766150443016) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 13134604257418382426180) (lf 13154385988) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3309885)) (node (node (lf 4228112411) (lf 9150422829054728552500) (lf 4228112411) (lf 4228112411)) (node (lf 4228243487) (lf 108861046964236) (lf 4228243487) (lf 4228243487)) (lf 110621361578709332567834702) (lf 3219847)) (node (node (lf 15503532199) (lf 882803942651101196) (lf 15503532199) (lf 15503532199)) (node (lf 1646789) (lf 8781388850795878055956) (lf 1646789) (lf 1646789)) (lf 991351) (lf 900827140743299136))))) (node (node (node (node (node (lf 155653) (lf 1080971125838446656) (lf 155653) (lf 155653)) (node (lf 1384489) (lf 98415820636174) (lf 1384489) (lf 1384489)) (node (lf 745551) (lf 96766955749396) (lf 745551) (lf 745551)) (lf 2089207)) (node (node (lf 84122371432581) (lf 8855193843688383250456) (lf 84122371432581) (lf 84122371432581)) (node (lf 16040583343) (lf 16577708126) (lf 16040583343) (lf 16040583343)) (node (lf 136353804878024) (lf 96768029491236) (lf 136353804878024) (lf 136353804878024)) (lf 3383707)) (node (node (lf 6641530511650192507012) (lf 8855301933377975222302) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 93696104730989123072213014) (lf 9127297032) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 130307497681093) (lf 129755660517446) (lf 130307497681093) (lf 130307497681093)) (lf 3178821)) (node (node (lf 52228882915343) (lf 9298185932829023305780) (lf 52228882915343) (lf 52228882915343)) (node (lf 17114341567) (lf 8781650055176219508748) (lf 17114341567) (lf 17114341567)) (lf 132507192090799) (lf 3539325))) (node (node (node (lf 1597587) (lf 1144031966183538774) (lf 1597587) (lf 1597587)) (node (lf 828759099802173576) (lf 9932529684) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1966280) (lf 8707754996888236507156) (lf 1966280) (lf 1966280)) (lf 16980598971)) (node (node (lf 86321394720901) (lf 9371657643955939688476) (lf 86321394720901) (lf 86321394720901)) (node (lf 11216124835161333678120) (lf 8190984947447971807240) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 14698569883) (lf 8707863092075386617892) (lf 14698569883) (lf 14698569883)) (lf 3326223)) (node (node (lf 14429642887) (lf 8412580081105698816040) (lf 14429642887) (lf 14429642887)) (node (lf 4362543157) (lf 999873892657643528) (lf 4362543157) (lf 4362543157)) (lf 1108016365720846534) (lf 3539285)) (node (node (lf 6510092319) (lf 1135012667535917120) (lf 6510092319) (lf 6510092319)) (node (lf 106115624272048) (lf 8781343811501069385742) (lf 106115624272048) (lf 106115624272048)) (lf 16175194289) (lf 878307490654584856))) (node (node (node (lf 11074084997) (lf 1135043458626453624) (lf 11074084997) (lf 11074084997)) (node (lf 33538393350157) (lf 98417297031204) (lf 33538393350157) (lf 33538393350157)) (node (lf 1531287650685304852) (lf 8707601877799440515098) (lf 1531287650685304852) (lf 1531287650685304852)) (lf 70927023726687)) (node (node (lf 95668115988614) (lf 864776896805077020) (lf 95668115988614) (lf 95668115988614)) (node (lf 132503030833297) (lf 666607515668217864) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364451359) (lf 8781541988576371720240) (lf 69825364451359) (lf 69825364451359)) (lf 3457315)) (node (node (lf 85232590957988797898440714) (lf 7084360466799689891884) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 1531963) (lf 666609719254876172) (lf 1531963) (lf 1531963)) (lf 1925347) (lf 3457381)) (node (node (lf 29139809902627) (lf 1135039055815114848) (lf 29139809902627) (lf 29139809902627)) (node (lf 11953940565910645915652) (lf 107761669537806) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 2023651) (lf 107213658783784))) (node (node (node (lf 10134560903) (lf 900825488254632000) (lf 10134560903) (lf 10134560903)) (node (lf 130303739076749) (lf 130849266171955) (lf 130303739076749) (lf 130303739076749)) (node (lf 12618104422856248672278) (lf 8781532969282489057306) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 70927023611969)) (node (node (lf 14161191059) (lf 9372062967922403770396) (lf 14161191059) (lf 14161191059)) (node (lf 33538930286629) (lf 693629117995892744) (lf 33538930286629) (lf 33538930286629)) (node (lf 7181475939) (lf 15972810812) (lf 7181475939) (lf 7181475939)) (lf 3473717)) (node (node (lf 4093878293) (lf 1116987273641721900) (lf 4093878293) (lf 4093878293)) (node (lf 68723839311925) (lf 8781442889593360089100) (lf 68723839311925) (lf 68723839311925)) (lf 132507057823917) (lf 3482023)) (node (node (lf 8412526037914533249156) (lf 999897532694511624) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1035937878814244998) (lf 8191048004439824875540) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 7852564533) (lf 1080971124630487086)))) (node (node (node (node (lf 548871) (lf 109964249792584) (lf 548871) (lf 548871)) (node (lf 31338833158153) (lf 9530433550) (lf 31338833158153) (lf 31338833158153)) (node (lf 12175328519692063621130) (lf 891794094777925652) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1693419988264583224)) (node (node (lf 7379454313395251101828) (lf 864774697781821464) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1450033) (lf 15972810803) (lf 1450033) (lf 1450033)) (node (lf 136353670561944) (lf 11006345252) (lf 136353670561944) (lf 136353670561944)) (lf 3326217)) (node (node (lf 7822230220957683957892) (lf 900806793335734302) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1515671) (lf 8191237149027105013768) (lf 1515671) (lf 1515671)) (node (lf 130307497435301) (lf 1062958372301406278) (lf 130307497435301) (lf 130307497435301)) (lf 3293509)) (node (node (lf 122606218043535) (lf 9150449853951027707962) (lf 122606218043535) (lf 122606218043535)) (node (lf 12819226783) (lf 9396289548) (lf 12819226783) (lf 12819226783)) (lf 131407411994799) (lf 3309953))) (node (node (node (lf 872488965) (lf 136352529055840) (lf 872488965) (lf 872488965)) (node (lf 12550774947) (lf 1071955127537877012) (lf 12550774947) (lf 12550774947)) (node (lf 16107765904) (lf 8781650059574266019860) (lf 16107765904) (lf 16107765904)) (lf 16846119099)) (node (node (lf 94567664820356) (lf 7379472334386467536924) (lf 94567664820356) (lf 94567664820356)) (node (lf 97318524526737) (lf 630578723212591112) (lf 97318524526737) (lf 97318524526737)) (node (lf 16980336797) (lf 11006902308) (lf 16980336797) (lf 16980336797)) (lf 3227925)) (node (node (lf 3825410069) (lf 9371846801737359360040) (lf 3825410069) (lf 3825410069)) (node (lf 4362543129) (lf 8781713103371979554824) (lf 4362543129) (lf 4362543129)) (lf 7449976939) (lf 3490135)) (node (node (lf 6510092313) (lf 9298239982621621616704) (lf 6510092313) (lf 6510092313)) (node (lf 12953518256) (lf 7231862345302922264590) (lf 12953518256) (lf 12953518256)) (lf 958563) (lf 878304192388087836))) (node (node (node (lf 13221601413) (lf 900803498022076440) (lf 13221601413) (lf 13221601413)) (node (lf 59927477723173) (lf 12013830180) (lf 59927477723173) (lf 59927477723173)) (node (lf 14295916741) (lf 96767358402586) (lf 14295916741) (lf 14295916741)) (lf 1148555360443547838)) (node (node (lf 9731956873) (lf 900805693824106524) (lf 9731956873) (lf 9731956873)) (node (lf 132504104607889) (lf 81372987424776) (lf 132504104607889) (lf 132504104607889)) (node (lf 105785658228184424664121374) (lf 129754184122416) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3375401)) (node (node (lf 837756402579759250) (lf 7084387488397454164012) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1126004372998078618) (lf 8191048000041778364428) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 68726792429613) (lf 3457383)) (node (node (lf 55528894308389) (lf 1144052852273938528) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670170696942895236) (lf 8191246159524894654478) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2056403) (lf 1135014319756378152))) (node (node (node (lf 11208351879) (lf 1144019868133081152) (lf 11208351879) (lf 11208351879)) (node (lf 34637904994319) (lf 16577495108) (lf 34637904994319) (lf 34637904994319)) (node (lf 14967038103) (lf 8707755000186771390490) (lf 14967038103) (lf 14967038103)) (lf 70926889525345)) (node (node (lf 46730922074131) (lf 8412471989217083588638) (lf 46730922074131) (lf 46730922074131)) (node (lf 93091568025198314593337364) (lf 90169080578056) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 15772459235) (lf 8707755023276515573828) (lf 15772459235) (lf 15772459235)) (lf 3408183)) (node (node (lf 10537361557) (lf 7084360467899201519662) (lf 10537361557) (lf 10537361557)) (node (lf 95507501207548606221221916) (lf 1062926485121630220) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 1080994218402152620) (lf 3506547)) (node (node (lf 2751782947) (lf 12013600776) (lf 2751782947) (lf 2751782947)) (node (lf 180324806475784) (lf 6493992585651732906004) (lf 180324806475784) (lf 180324806475784)) (lf 16712114389) (lf 1026927929504596020)))) (node (node (node (node (lf 1106053) (lf 1144024269602144328) (lf 1106053) (lf 1106053)) (node (lf 10920724719606218145800) (lf 81367887405076) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15705260226) (lf 7305793440084505690132) (lf 15705260226) (lf 15705260226)) (lf 8389615707)) (node (node (lf 106507) (lf 1143997876692320280) (lf 106507) (lf 106507)) (node (lf 62125695688745) (lf 2023552) (lf 62125695688745) (lf 62125695688745)) (node (lf 12765696389844703002650) (lf 107763145932836) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3260685)) (node (node (lf 5838675991) (lf 1144001175227203614) (lf 5838675991) (lf 5838675991)) (node (lf 1466519) (lf 882780302345797640) (lf 1466519) (lf 1466519)) (node (lf 1099004218327990436) (lf 14899216478) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3227975)) (node (node (lf 999903581552459926) (lf 9372026955618059157562) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 1581121) (lf 81373390077966) (lf 1581121) (lf 1581121)) (lf 1144045712696983726) (lf 107215269789760))) (node (node (node (lf 1409392645) (lf 1117018065000661092) (lf 1409392645) (lf 1409392645)) (node (lf 128654538801314) (lf 84666422288410) (lf 128654538801314) (lf 128654538801314)) (node (lf 14430150867) (lf 9933160468) (lf 14430150867) (lf 14430150867)) (lf 14020102025499227619436)) (node (node (lf 9961448981879698046982) (lf 7084360458003596869660) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 106114751783057) (lf 639585917903945736) (lf 106114751783057) (lf 106114751783057)) (node (lf 16913219740) (lf 7305793455477668479024) (lf 16913219740) (lf 16913219740)) (lf 3244315)) (node (node (lf 10268876937) (lf 1080956277062631464) (lf 10268876937) (lf 10268876937)) (node (lf 12416622745) (lf 8707502790911056789516) (lf 12416622745) (lf 12416622745)) (lf 8255299691) (lf 3277151)) (node (node (lf 1297089473536049176) (lf 9372081002112122585152) (lf 1297089473536049176) (lf 1297089473536049176)) (node (lf 1614019) (lf 738668412804562958) (lf 1614019) (lf 1614019)) (lf 811091) (lf 1144021518205829148))) (node (node (node (lf 1105927) (lf 86871083057182) (lf 1105927) (lf 1105927)) (node (lf 11879686285) (lf 891809487940640816) (lf 11879686285) (lf 11879686285)) (node (lf 1745045) (lf 891797393312808986) (lf 1745045) (lf 1745045)) (lf 70927023841393)) (node (node (lf 11879456909) (lf 9371909845535072895004) (lf 11879456909) (lf 11879456909)) (node (lf 483379) (lf 6493947543058389352456) (lf 483379) (lf 483379)) (node (lf 139652943790294) (lf 13153894460) (lf 139652943790294) (lf 139652943790294)) (lf 3178801)) (node (node (lf 1286173) (lf 7822284272944942678060) (lf 1286173) (lf 1286173)) (node (lf 68723839311931) (lf 8191093036038052151308) (lf 68723839311931) (lf 68723839311931)) (lf 13429788191944845590572) (lf 3244397)) (node (node (lf 88255274378863047984037892) (lf 9372081032898448162936) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 98531217821735768226848834) (lf 8781650056275731136526) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 1728691) (lf 878307491996762156))) (node (node (node (lf 7305658333200028598407) (lf 139647641436256) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12819243183) (lf 999907976914124870) (lf 12819243183) (lf 12819243183)) (node (lf 16711868629) (lf 8781650062872800903194) (lf 16711868629) (lf 16711868629)) (lf 70926621089857)) (node (node (lf 83417800140907063963435012) (lf 7084333437505344225310) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 134702322458773) (lf 7231916385199915925512) (lf 134702322458773) (lf 134702322458773)) (node (lf 59930162520133) (lf 8781650085962545086532) (lf 59930162520133) (lf 59930162520133)) (lf 3522871)) (node (node (lf 1302559) (lf 9371846805035894243374) (lf 1302559) (lf 1302559)) (node (lf 4362592303) (lf 8707745985290935238668) (lf 4362592303) (lf 4362592303)) (lf 69826572574823) (lf 3449251)) (node (node (lf 11342766243) (lf 806222408020246540) (lf 11342766243) (lf 11342766243)) (node (lf 1646791) (lf 8191093040436098662420) (lf 1646791) (lf 1646791)) (lf 16980549813) (lf 107214866743354)))) (node (node (node (node (lf 1204359) (lf 1135023667417153620) (lf 1204359) (lf 1204359)) (node (lf 6789194545579406164104) (lf 882786898811584532) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449862223) (lf 8781532965983954173972) (lf 7449862223) (lf 7449862223)) (lf 8255135803)) (node (node (lf 1206980094170578948) (lf 7895918118056491204636) (lf 1206980094170578948) (lf 1206980094170578948)) (node (lf 62126769446953) (lf 6493884492663606050824) (lf 62126769446953) (lf 62126769446953)) (node (lf 1794203) (lf 8191246171619522560036) (lf 1794203) (lf 1794203)) (lf 3211535)) (node (node (lf 10671546515) (lf 9371720700947792756776) (lf 10671546515) (lf 10671546515)) (node (lf 1368215) (lf 8781541966586139164680) (lf 1368215) (lf 1368215)) (node (lf 13208400242012121219110) (lf 15972958318) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3342667)) (node (node (lf 4362330141) (lf 963875879816708160) (lf 4362330141) (lf 4362330141)) (node (lf 8657575997) (lf 693632411967373326) (lf 8657575997) (lf 8657575997)) (lf 70926084202545) (lf 131954482741360))) (node (node (node (lf 4630683653) (lf 1135033563021803622) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 10335182874) (lf 1417261) (lf 1417261)) (node (lf 1744981) (lf 738675005310926874) (lf 1744981) (lf 1744981)) (lf 16980599021)) (node (node (lf 96217938927759) (lf 9150422815860589019164) (lf 96217938927759) (lf 96217938927759)) (node (lf 97318390276241) (lf 8781289765007005958152) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825498701915) (lf 8781532981377116962864) (lf 69825498701915) (lf 69825498701915)) (lf 3178785)) (node (node (lf 1269787) (lf 9298275998224501112872) (lf 1269787) (lf 1269787)) (node (lf 16711688377) (lf 7305577262904345001996) (lf 16711688377) (lf 16711688377)) (lf 1941739) (lf 3514795)) (node (node (lf 10699552943005363372067) (lf 9371972920119112007752) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 1613893) (lf 9529950222) (lf 1613893) (lf 1613893)) (lf 2007267) (lf 1144021518340046878))) (node (node (node (lf 1543626759) (lf 900814493138354220) (lf 1543626759) (lf 1543626759)) (node (lf 15906218125) (lf 122052099407923) (lf 15906218125) (lf 15906218125)) (node (lf 16443416773) (lf 7305793443383040573466) (lf 16443416773) (lf 16443416773)) (lf 70927023808609)) (node (node (lf 1812111379) (lf 1144000075715575836) (lf 1812111379) (lf 1812111379)) (node (lf 1532083) (lf 8191047997842755108872) (lf 1532083) (lf 1532083)) (node (lf 1144036915530088606) (lf 1062958370958917692) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 3309873)) (node (node (lf 15944730714125) (lf 9150449846254446313516) (lf 15944730714125) (lf 15944730714125)) (node (lf 33539064438813) (lf 7305703363693911605260) (lf 33539064438813) (lf 33539064438813)) (lf 132507057873069) (lf 3211631)) (node (node (lf 125906229469349) (lf 882780298319126536) (lf 125906229469349) (lf 125906229469349)) (node (lf 98531217821735768159698950) (lf 6051225691885624573972) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 8389566565) (lf 1116999921515298860))) (node (node (node (lf 9740205143286557491204) (lf 7084252369413516525592) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 105015240155279) (lf 1062958370958917683) (lf 105015240155279) (lf 105015240155279)) (node (lf 16711868569) (lf 8781713113267584204826) (lf 16711868569) (lf 16711868569)) (lf 3162371)) (node (node (lf 83418980840616371656237060) (lf 7379562407478526738462) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 466995) (lf 8707655911099364409352) (lf 466995) (lf 466995)) (node (lf 13134604257418382426148) (lf 8781713136357328388164) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3326269)) (node (node (lf 6375596059) (lf 864790090944610356) (lf 6375596059) (lf 6375596059)) (node (lf 8523341855) (lf 8707754992490189996044) (lf 8523341855) (lf 8523341855)) (lf 110620845065368920025317422) (lf 3375485)) (node (node (lf 15503515811) (lf 891811141905858572) (lf 15503515811) (lf 15503515811)) (node (lf 13490495625) (lf 738671711339446292) (lf 13490495625) (lf 13490495625)) (lf 1040503) (lf 954870336271843392))))) (node (node (node (node (node (lf 286725) (lf 1116999922857476160) (lf 286725) (lf 286725)) (node (lf 22542605918217) (lf 882803942785318926) (lf 22542605918217) (lf 22542605918217)) (node (lf 876623) (lf 8707655917696434176020) (lf 876623) (lf 876623)) (lf 2023655)) (node (node (lf 92919001391241) (lf 774702705234247704) (lf 92919001391241) (lf 92919001391241)) (node (lf 16040452239) (lf 15838576691) (lf 16040452239) (lf 16040452239)) (node (lf 117661972889752) (lf 8707655926492527198244) (lf 117661972889752) (lf 117661972889752)) (lf 3178761)) (node (node (lf 7822122132367603810436) (lf 9150449838557864919070) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1515699) (lf 1062924286098374664) (lf 1515699) (lf 1515699)) (node (lf 130307497681061) (lf 130855172161606) (lf 130307497681061) (lf 130307497681061)) (lf 3195205)) (node (node (lf 87421577519247) (lf 9372026952319524274228) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325103) (lf 999876091680899084) (lf 12819325103) (lf 12819325103)) (lf 140203907735783) (lf 3359103))) (node (node (node (lf 1597603) (lf 125357412614240) (lf 1597603) (lf 1597603)) (node (lf 828759099802157192) (lf 12013699092) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1638544) (lf 8781541973183208931348) (lf 1638544) (lf 1638544)) (lf 17114816747)) (node (node (lf 95117487743109) (lf 7895963154052764991516) (lf 95117487743109) (lf 95117487743109)) (node (lf 11216124835161333661736) (lf 76974940848136) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16846119067) (lf 8781650068370359042084) (lf 16846119067) (lf 16846119067)) (lf 3391763)) (node (node (lf 1253401) (lf 9150449844055423057960) (lf 1253401) (lf 1253401)) (node (lf 3825639449) (lf 129751499767816) (lf 3825639449) (lf 3825639449)) (lf 1108016365720846502) (lf 3359063)) (node (node (lf 4362313753) (lf 1144019866924875840) (lf 4362313753) (lf 4362313753)) (node (lf 12953567416) (lf 693632416530776078) (lf 12953567416) (lf 12953567416)) (lf 16175177905) (lf 107212585041944))) (node (node (node (lf 13221568645) (lf 1144050657881211000) (lf 13221568645) (lf 13221568645)) (node (lf 59927477755949) (lf 882803944261713956) (lf 59927477755949) (lf 59927477755949)) (node (lf 1745107) (lf 7231916395095520575514) (lf 1745107) (lf 1745107)) (lf 115457138711704186634616894)) (node (node (lf 97316511015053) (lf 8412580074508629049372) (lf 97316511015053) (lf 97316511015053)) (node (lf 106114751733905) (lf 7231790284410349322248) (lf 106114751733905) (lf 106114751733905)) (node (lf 69825364418591) (lf 122057602613296) (lf 69825364418591) (lf 69825364418591)) (lf 3195173)) (node (node (lf 102815008792731) (lf 810742497369554988) (lf 102815008792731) (lf 102815008792731)) (node (lf 11585104751532957909018) (lf 6493947545257412608012) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 2056427) (lf 3359079)) (node (node (lf 55528088969251) (lf 1144046255204073568) (lf 55528088969251) (lf 55528088969251)) (node (lf 1026937276696404162) (lf 8707745986390446866446) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 2023635) (lf 1026927928699289640))) (node (node (node (lf 11208302727) (lf 105562780729408) (lf 11208302727) (lf 11208302727)) (node (lf 1062946280693858444) (lf 891820483057057843) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14967038163) (lf 882790197950447642) (lf 14967038163) (lf 14967038163)) (lf 70926889590897)) (node (node (lf 14161240211) (lf 9372080982320913285148) (lf 14161240211) (lf 14161240211)) (node (lf 33538930286613) (lf 6493992579054663139336) (lf 33538930286613) (lf 33538930286613)) (node (lf 6778806307) (lf 1048636) (lf 6778806307) (lf 6778806307)) (lf 3506485)) (node (node (lf 4093878285) (lf 8486529189186280128556) (lf 4093878285) (lf 4093878285)) (node (lf 68723839311917) (lf 792710508821479436) (lf 68723839311917) (lf 68723839311917)) (lf 139104396091565) (lf 3359091)) (node (node (lf 8412526040113556504708) (lf 999873892053663752) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1035945575395639430) (lf 84672327663636) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 7852433461) (lf 878304193998700596)))) (node (node (node (node (lf 286739) (lf 1080973874818842696) (lf 286739) (lf 286739)) (node (lf 31339370061833) (lf 16577052686) (lf 31339370061833) (lf 31339370061833)) (node (lf 1794243) (lf 9932603412) (lf 1794243) (lf 1794243)) (lf 16712114361)) (node (node (lf 7379454317793297612932) (lf 8855301930079440338968) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189365801) (lf 15973376110) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794139) (lf 1062939679261163556) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 7822230220957885309060) (lf 9371846796239801221150) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 2023609) (lf 107761266884616) (lf 2023609) (lf 2023609)) (node (lf 1099008066820260036) (lf 1071965571556163654) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3342661)) (node (node (lf 122608365592719) (lf 9371810782835944980538) (lf 122608365592719) (lf 122608365592719)) (node (lf 17114325167) (lf 8781713105571002810380) (lf 17114325167) (lf 17114325167)) (lf 1144046262788374758) (lf 107213659177000))) (node (node (node (lf 1409359877) (lf 138551552344160) (lf 1409359877) (lf 1409359877)) (node (lf 15772115117) (lf 1112519959777230868) (lf 15772115117) (lf 15772115117)) (node (lf 5839167571) (lf 999880489727410196) (lf 5839167571) (lf 5839167571)) (lf 2072701)) (node (node (lf 94568470151309) (lf 7822194192156302082076) (lf 94568470151309) (lf 94568470151309)) (node (lf 132503030849709) (lf 5682236760618164142088) (lf 132503030849709) (lf 132503030849709)) (node (lf 16980287645) (lf 882802288551755824) (lf 16980287645) (lf 16980287645)) (lf 3277077)) (node (node (lf 31337759285257) (lf 8855401018067335692328) (lf 31337759285257) (lf 31337759285257)) (node (lf 3825541145) (lf 1062924287440945160) (lf 3825541145) (lf 3825541145)) (lf 7315742819) (lf 3539291)) (node (node (lf 1297071879068287000) (lf 9372026958916594040896) (lf 1297071879068287000) (lf 1297071879068287000)) (node (lf 565315) (lf 8191093037137563779086) (lf 565315) (lf 565315)) (lf 958515) (lf 878307490923020316))) (node (node (node (lf 11074183301) (lf 1026904287588679704) (lf 11074183301) (lf 11074183301)) (node (lf 59926403915789) (lf 11006828580) (lf 59926403915789) (lf 59926403915789)) (node (lf 14295916693) (lf 8707655920994969059354) (lf 14295916693) (lf 14295916693)) (lf 1148553160883421374)) (node (node (lf 11879456911) (lf 954848889352650780) (lf 11879456911) (lf 11879456911)) (node (lf 7084346957107568115856) (lf 8707529810309797806088) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 105785658228184424395685918) (lf 130853695766576) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3408169)) (node (node (lf 981871590655615122) (lf 837764095133827116) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 35738222026805) (lf 84671790792716) (lf 35738222026805) (lf 35738222026805)) (lf 13429788193594314408036) (lf 3539303)) (node (node (lf 55528894341157) (lf 9298276037806919712880) (lf 55528894341157) (lf 55528894341157)) (node (lf 1026937276495052932) (lf 108861181181966) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 2056371) (lf 1144021519011135528))) (node (node (node (lf 13355835527) (lf 1144024266179592264) (lf 13355835527) (lf 13355835527)) (node (lf 61026184060943) (lf 1062957276212330564) (lf 61026184060943) (lf 61026184060943)) (node (lf 14430036119) (lf 891797397205205018) (lf 14430036119) (lf 14430036119)) (lf 70926889525313)) (node (node (lf 46732801122323) (lf 8855193846986918133790) (lf 46732801122323) (lf 46732801122323)) (node (lf 93091568007182266614972436) (lf 8707601867903835865096) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 15772475619) (lf 8781541999571487998020) (lf 15772475619) (lf 15772475619)) (lf 3424567)) (node (node (lf 10537361549) (lf 7084387489496965791790) (lf 10537361549) (lf 10537361549)) (node (lf 95509714830349899919622172) (lf 7305793435686459179020) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 1135039063399415980) (lf 3252619)) (node (node (lf 3154452519) (lf 16577003528) (lf 3154452519) (lf 3154452519)) (node (lf 13490512069) (lf 738671706776043540) (lf 13490512069) (lf 13490512069)) (lf 16712114357) (lf 1135014320561684532)))) (node (node (node (node (lf 1204357) (lf 116561319559252) (lf 1204357) (lf 1204357)) (node (lf 92919941079177) (lf 98416223289364) (lf 92919941079177) (lf 92919941079177)) (node (lf 6375989319) (lf 8191237155624174780436) (lf 6375989319) (lf 6375989319)) (lf 8389615675)) (node (node (lf 122891) (lf 6198817663272125448220) (lf 122891) (lf 122891)) (node (lf 62126769446959) (lf 5460866824533992112136) (lf 62126769446959) (lf 62126769446959)) (node (lf 1827035) (lf 8707745998485074772004) (lf 1827035) (lf 1827035)) (lf 3293453)) (node (node (lf 5838725143) (lf 7084324435803647606824) (lf 5838725143) (lf 5838725143)) (node (lf 1564839) (lf 8191246156226359771144) (lf 1564839) (lf 1564839)) (node (lf 9003074083391570215076) (lf 8781713150650979549278) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408201)) (node (node (lf 999903581552459918) (lf 900825485033406528) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 35738222010417) (lf 8707529813608332689422) (lf 35738222010417) (lf 35738222010417)) (lf 1974385) (lf 13087408224))) (node (node (node (lf 2483134469) (lf 1135032463510175844) (lf 2483134469) (lf 2483134469)) (node (lf 128655344124076) (lf 98416625942554) (lf 128655344124076) (lf 128655344124076)) (node (lf 14295916691) (lf 8781713109969049321492) (lf 14295916691) (lf 14295916691)) (lf 14020102025499227619388)) (node (node (lf 9961593097067773902854) (lf 810733701276532764) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 132504104607919) (lf 8190993954647226564616) (lf 132504104607919) (lf 132504104607919)) (node (lf 138553096568988) (lf 8191237171017337569328) (lf 138553096568988) (lf 138553096568988)) (lf 3277083)) (node (node (lf 12416393365) (lf 1134999473396383784) (lf 12416393365) (lf 12416393365)) (node (lf 16711622837) (lf 639588121490604044) (lf 16711622837) (lf 16711622837)) (lf 16040960235) (lf 3318163)) (node (node (lf 1297089473536032792) (lf 9371900862525073948744) (lf 1297089473536032792) (lf 1297089473536032792)) (node (lf 1630403) (lf 7231916388498450808846) (lf 1630403) (lf 1630403)) (lf 111830139851395718072385586) (lf 878307491057238046))) (node (node (node (lf 1006706695) (lf 1026907586123563038) (lf 1006706695) (lf 1006706695)) (node (lf 15906250925) (lf 11811577904) (lf 15906250925) (lf 15906250925)) (node (lf 16443416773) (lf 10335256602) (lf 16443416773) (lf 16443416773)) (lf 70927023841377)) (node (node (lf 11879456905) (lf 1026906483659112476) (lf 11879456905) (lf 11879456905)) (node (lf 417827) (lf 693629113432489992) (lf 417827) (lf 417827)) (node (lf 122610177982622) (lf 1062957271447273532) (lf 122610177982622) (lf 122610177982622)) (lf 3211569)) (node (node (lf 1946378261) (lf 864785692898099244) (lf 1946378261) (lf 1946378261)) (node (lf 33539064504365) (lf 90169349013516) (lf 33539064504365) (lf 33539064504365)) (lf 13429788193594314358828) (lf 3309933)) (node (node (lf 88255274414894044026257412) (lf 16576380979) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 98530627489893313900199942) (lf 129751902421006) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 9224480056518695862450) (lf 900827139401121836))) (node (node (node (lf 1122313) (lf 1144050654458658936) (lf 1122313) (lf 1122313)) (node (lf 11879702671) (lf 13288128563) (lf 11879702671) (lf 11879702671)) (node (lf 14430150809) (lf 129752707727386) (lf 14430150809) (lf 14430150809)) (lf 70926620958785)) (node (node (lf 83418980732527781374738436) (lf 8855220868584682405918) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1098979476296319140) (lf 7305703361494888349704) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 64328745918533) (lf 129755526299716) (lf 64328745918533) (lf 64328745918533)) (lf 3440955)) (node (node (lf 2080595991) (lf 837768493180338228) (lf 2080595991) (lf 2080595991)) (node (lf 8523358271) (lf 882782501369053196) (lf 8523358271) (lf 8523358271)) (lf 62129856897071) (lf 3473785)) (node (node (lf 11745435815) (lf 806234502648332300) (lf 11745435815) (lf 11745435815)) (node (lf 13490512009) (lf 90169885884436) (lf 13490512009) (lf 13490512009)) (lf 16443547861) (lf 1135014320964337722)))) (node (node (node (node (lf 1335431) (lf 1144030866671910996) (lf 1335431) (lf 1335431)) (node (lf 828759099802173604) (lf 1112496870032703508) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 6375989263) (lf 882786899415564308) (lf 6375989263) (lf 6375989263)) (lf 17114833147)) (node (node (lf 1206988890263601156) (lf 711654509474201628) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 11215908654132681343016) (lf 630578718649188360) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14967070931) (lf 108862657576996) (lf 14967070931) (lf 14967070931)) (lf 3244303)) (node (node (lf 14429642899) (lf 7822284270745919422504) (lf 14429642899) (lf 14429642899)) (node (lf 2023591) (lf 122054918258696) (lf 2023591) (lf 2023591)) (lf 13208400238163494748198) (lf 3375445)) (node (node (lf 6509813789) (lf 1026926274868412480) (lf 6509813789) (lf 6509813789)) (node (lf 8657575985) (lf 7231817309306648477710) (lf 8657575985) (lf 8657575985)) (lf 70926084186161) (lf 136352529252472))) (node (node (node (lf 4630814725) (lf 1117024662070427760) (lf 4630814725) (lf 4630814725)) (node (lf 33538393350181) (lf 12013748250) (lf 33538393350181) (lf 33538393350181)) (node (lf 46734814781461) (lf 7305649328194964455450) (lf 46734814781461) (lf 46734814781461)) (lf 16980549869)) (node (node (lf 86871083442310) (lf 7379562406379015110684) (lf 86871083442310) (lf 86871083442310)) (node (lf 132503030833321) (lf 639585922467348488) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825498701911) (lf 8191246178216592326704) (lf 69825498701911) (lf 69825498701911)) (lf 3211553)) (node (node (lf 85231410240267290920763402) (lf 9372080988917983051816) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416524441) (lf 81373255860236) (lf 12416524441) (lf 12416524441)) (lf 16040943843) (lf 3342691)) (node (node (lf 1351843) (lf 9372081006510169096264) (lf 1351843) (lf 1351843)) (node (lf 55531042054213) (lf 1062927584633257998) (lf 55531042054213) (lf 55531042054213)) (lf 2007251) (lf 878296496611885096))) (node (node (node (lf 2617368583) (lf 1026915282704957484) (lf 2617368583) (lf 2617368583)) (node (lf 97318390243469) (lf 491571) (lf 97318390243469) (lf 97318390243469)) (node (lf 14295802005) (lf 8191237158922709663770) (lf 14295802005) (lf 14295802005)) (lf 70927023808577)) (node (node (lf 5570207763) (lf 8855464061865049227292) (lf 5570207763) (lf 5570207763)) (node (lf 1466531) (lf 84671522357256) (lf 1466531) (lf 1466531)) (node (lf 8657838175) (lf 14898937916) (lf 8657838175) (lf 8657838175)) (lf 3326257)) (node (node (lf 33537051025429) (lf 9371810775139363586092) (lf 33537051025429) (lf 33537051025429)) (node (lf 68723570860077) (lf 8191147079233580695564) (lf 68723570860077) (lf 68723570860077)) (lf 130307900350637) (lf 3285391)) (node (node (lf 6641602578041397330052) (lf 882803942382665736) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 127008023060679) (lf 6493947549655459119124) (lf 127008023060679) (lf 127008023060679)) (lf 8389566549) (lf 1135014320024813612))) (node (node (node (lf 9740205152082650513412) (lf 702645111196188696) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 131403519221903) (lf 1062958371697426502) (lf 131403519221903) (lf 131403519221903)) (node (lf 16711852233) (lf 1062934183045595162) (lf 16711852233) (lf 16711852233)) (lf 3227907)) (node (node (lf 86321931657363) (lf 7822284265248361283614) (lf 86321931657363) (lf 86321931657363)) (node (lf 974905) (lf 8781442887394336833544) (lf 974905) (lf 974905)) (node (lf 13134568224772871192612) (lf 1071964472044535876) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3350935)) (node (node (lf 2080563215) (lf 9150449850652492824628) (lf 2080563215) (lf 2080563215)) (node (lf 12953575611) (lf 891789700623810572) (lf 12953575611) (lf 12953575611)) (lf 110621361578709332567638062) (lf 3391869)) (node (node (lf 11745419399) (lf 12013633548) (lf 11745419399) (lf 11745419399)) (node (lf 13490495625) (lf 7231916391796985692180) (lf 13490495625) (lf 13490495625)) (lf 974951) (lf 107215269396544))))) (node (node (node (node (node (lf 155655) (lf 1135014321366990912) (lf 155655) (lf 155655)) (node (lf 31339370061861) (lf 9529876494) (lf 31339370061861) (lf 31339370061861)) (node (lf 647179) (lf 8781442893991406600212) (lf 647179) (lf 647179)) (lf 2023639)) (node (node (lf 110512261177481) (lf 783709904489005080) (lf 110512261177481) (lf 110512261177481)) (node (lf 131404458745999) (lf 15839158380) (lf 131404458745999) (lf 131404458745999)) (node (lf 136353804877976) (lf 882795691481989156) (lf 136353804877976) (lf 136353804877976)) (lf 3211529)) (node (node (lf 7822230220957885309074) (lf 9298023791147809767454) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564857) (lf 1071931485487333384) (lf 1564857) (lf 1564857)) (node (lf 134706081079493) (lf 13288603718) (lf 134706081079493) (lf 134706081079493)) (lf 3227973)) (node (node (lf 105014032031887) (lf 864793389479493690) (lf 105014032031887) (lf 105014032031887)) (node (lf 12819325087) (lf 129751768203276) (lf 12819325087) (lf 12819325087)) (lf 132507192058031) (lf 3383707))) (node (node (node (lf 873787397950718084) (lf 126456924258400) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 12550791341) (lf 9933086740) (lf 12550791341) (lf 12550791341)) (node (lf 16107765904) (lf 122055723565076) (lf 16107765904) (lf 16107765904)) (lf 17114816731)) (node (node (lf 95118293082253) (lf 8412471988117571960860) (lf 95118293082253) (lf 95118293082253)) (node (lf 97318524526761) (lf 8707493781512778776584) (lf 97318524526761) (lf 97318524526761)) (node (lf 16980336853) (lf 129753378816036) (lf 16980336853) (lf 16980336853)) (lf 3178773)) (node (node (lf 1677910025) (lf 9298023796645367906344) (lf 1677910025) (lf 1677910025)) (node (lf 8120639541) (lf 130851011411976) (lf 8120639541) (lf 8120639541)) (lf 1108012517094375590) (lf 3408215)) (node (node (lf 6509797401) (lf 9298185939426093072448) (lf 6509797401) (lf 6509797401)) (node (lf 12953567408) (lf 6493992582353198022670) (lf 12953567408) (lf 12953567408)) (lf 132507124990128) (lf 1135014318682636312))) (node (node (node (lf 10000375941) (lf 1144052856904466556) (lf 10000375941) (lf 10000375941)) (node (lf 59926672416781) (lf 1112496871106445348) (lf 59926672416781) (lf 59926672416781)) (node (lf 14295916741) (lf 7305703371390492999706) (lf 14295916741) (lf 14295916741)) (lf 1148555360443678942)) (node (node (lf 9731956877) (lf 9150449837458353291292) (lf 9731956877) (lf 9731956877)) (node (lf 132504104607913) (lf 7305577260705321746440) (lf 132504104607913) (lf 132504104607913)) (node (lf 105785658228184424664186958) (lf 8707863098672456384560) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3227941)) (node (node (lf 120409073885339) (lf 9150395803058917769260) (lf 120409073885339) (lf 120409073885339)) (node (lf 12819325083) (lf 7231817308207136849932) (lf 12819325083) (lf 12819325083)) (lf 1941613) (lf 3408231)) (node (node (lf 29140078370853) (lf 1135043453861691488) (lf 29140078370853) (lf 29140078370853)) (node (lf 954873085387358340) (lf 8781532962685419290638) (lf 954873085387358340) (lf 954873085387358340)) (lf 2023603) (lf 1080971124227833896))) (node (node (node (lf 13355786375) (lf 1116998270368809024) (lf 13355786375) (lf 13355786375)) (node (lf 1433647) (lf 891820486345408580) (lf 1433647) (lf 1433647)) (node (lf 14430134471) (lf 8191246166121964421146) (lf 14430134471) (lf 14430134471)) (lf 70926889590881)) (node (node (lf 7748434236364146507923) (lf 6420223629252828135454) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 33538661720085) (lf 7305649318299359805448) (lf 33538661720085) (lf 33538661720085)) (node (lf 106993846205060452603936802) (lf 8191246189211708604484) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 3522869)) (node (node (lf 33537050976269) (lf 9150611975841031946284) (lf 33537050976269) (lf 33537050976269)) (node (lf 33538661785629) (lf 882782497342455820) (lf 33538661785629) (lf 33538661785629)) (lf 139104127590573) (lf 3391859)) (node (node (lf 8412526040113757855876) (lf 1112511162878771208) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1646665) (lf 8707556838504631844884) (lf 1646665) (lf 1646665)) (lf 16980582645) (lf 878307492533633076)))) (node (node (node (node (lf 548883) (lf 1117002671837872200) (lf 548883) (lf 548883)) (node (lf 10920724719606218145828) (lf 98415821193230) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 1925315) (lf 1062930883168141332) (lf 1925315) (lf 1925315)) (lf 136905708437688)) (node (node (lf 7379454317793767399558) (lf 9371846792941266337816) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 62125695688749) (lf 1048627) (lf 62125695688749) (lf 62125695688749)) (node (lf 8255168603) (lf 1071946878650122276) (lf 8255168603) (lf 8255168603)) (lf 3195149)) (node (node (lf 1677910035) (lf 1026907583170740254) (lf 1677910035) (lf 1677910035)) (node (lf 1564851) (lf 8707745983091911983112) (lf 1564851) (lf 1564851)) (node (lf 1099008066820260004) (lf 129757271130206) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3162439)) (node (node (lf 855771350710796430) (lf 9371846811632964010042) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 17114325151) (lf 1062926486464200716) (lf 17114325151) (lf 17114325151)) (lf 1080995317913796782) (lf 107213927612460))) (node (node (node (lf 2483101701) (lf 139651063988320) (lf 2483101701) (lf 2483101701)) (node (lf 15772115119) (lf 738675004706947098) (lf 15772115119) (lf 15772115119)) (node (lf 6107603027) (lf 129752305074196) (lf 6107603027) (lf 6107603027)) (lf 68727732019261)) (node (node (lf 94568470126724) (lf 9150359765465805717532) (lf 94568470126724) (lf 94568470126724)) (node (lf 106114751783081) (lf 6051171642093026263048) (lf 106114751783081) (lf 106114751783081)) (node (lf 16913219796) (lf 11811651632) (lf 16913219796) (lf 16913219796)) (lf 3162395)) (node (node (lf 3825410057) (lf 1026913080728879144) (lf 3825410057) (lf 3825410057)) (node (lf 12953526453) (lf 1071931486695702536) (lf 12953526453) (lf 12953526453)) (lf 8255283307) (lf 3162463)) (node (node (lf 1297089471254331416) (lf 9298276011418640646208) (lf 1297089471254331416) (lf 1297089471254331416)) (node (lf 581699) (lf 90169483231246) (lf 581699) (lf 581699)) (lf 1007699) (lf 107212853477404))) (node (node (node (lf 13221666949) (lf 864777999537930270) (lf 13221666949) (lf 13221666949)) (node (lf 59927477723149) (lf 16577232932) (lf 59927477723149) (lf 59927477723149)) (node (lf 1745093) (lf 8781442897289941483546) (lf 1745093) (lf 1745093)) (lf 9408965512754617893054)) (node (node (lf 97316510998665) (lf 963856088607408156) (lf 97316510998665) (lf 97316510998665)) (node (lf 1466419) (lf 8781316786604770230280) (lf 1466419) (lf 1466419)) (node (lf 105785658223678075989245982) (lf 11812208688) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3424553)) (node (node (lf 981886983818403986) (lf 9150422824656682041388) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 35738222026797) (lf 8707556834106585333772) (lf 35738222026797) (lf 35738222026797)) (lf 13429734148749317144620) (lf 3178861)) (node (node (lf 88253503491431971867082756) (lf 9372063014101892137072) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1630279) (lf 122055320911886) (lf 1630279) (lf 1630279)) (lf 1859795) (lf 878300894926897196))) (node (node (node (lf 13355901063) (lf 125353990062176) (lf 13355901063) (lf 13355901063)) (node (lf 61026049777679) (lf 1071964475467087940) (lf 61026049777679) (lf 61026049777679)) (node (lf 9076798001593970114710) (lf 122056126218266) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 70926889394241)) (node (node (lf 29139004497941) (lf 7084324430306089467934) (lf 29139004497941) (lf 29139004497941)) (node (lf 101716973625493) (lf 8781388844198808289288) (lf 101716973625493) (lf 101716973625493)) (node (lf 15504007331) (lf 122058944790596) (lf 15504007331) (lf 15504007331)) (lf 3473719)) (node (node (lf 10537312397) (lf 864786792409727022) (lf 10537312397) (lf 10537312397)) (node (lf 95509714816837451367415836) (lf 8191237151226128269324) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 1135037413930598572) (lf 3375481)) (node (node (lf 6912548903) (lf 74775381041160) (lf 6912548903) (lf 6912548903)) (node (lf 13490512069) (lf 7231862348601457147924) (lf 13490512069) (lf 13490512069)) (lf 16980549861) (lf 1144021519816441908)))) (node (node (node (node (lf 1335429) (lf 1080980471888609364) (lf 1335429) (lf 1335429)) (node (lf 97318121808009) (lf 135799618633748) (lf 97318121808009) (lf 97318121808009)) (node (lf 7449731143) (lf 107762072190996) (lf 7449731143) (lf 7449731143)) (lf 8523833435)) (node (node (lf 221195) (lf 6641539521041959993372) (lf 221195) (lf 221195)) (node (lf 62125695672361) (lf 5682227753418909384712) (lf 62125695672361) (lf 62125695672361)) (node (lf 1794259) (lf 8781532974780047196196) (lf 1794259) (lf 1794259)) (lf 3326221)) (node (node (lf 10671562903) (lf 774711501327269928) (lf 10671562903) (lf 10671562903)) (node (lf 1564823) (lf 108860778528776) (lf 1564823) (lf 1564823)) (node (lf 1099008066820014244) (lf 130857722298476) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3162443)) (node (node (lf 999903581552427150) (lf 9371846814931498893376) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362575921) (lf 6051225688587089690638) (lf 4362575921) (lf 4362575921)) (lf 70926084202605) (lf 125357412974692))) (node (node (node (lf 4630618117) (lf 1144039662764933220) (lf 4630618117) (lf 4630618117)) (node (lf 128655344107682) (lf 891797393312735258) (lf 128655344107682) (lf 128655344107682)) (node (lf 14430134419) (lf 1071938083765469204) (lf 14430134419) (lf 14430134419)) (lf 14020102025499227553852)) (node (node (lf 9961593105863866925062) (lf 8855247889082935050268) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 132503030849681) (lf 78074452492296) (lf 132503030849681) (lf 132503030849681)) (node (lf 16913170588) (lf 107763951239216) (lf 16913170588) (lf 16913170588)) (lf 3293467)) (node (node (lf 12416393353) (lf 1144006672785342504) (lf 12416393353) (lf 12416393353)) (node (lf 12953526441) (lf 6493920523659648335884) (lf 12953526441) (lf 12953526441)) (lf 15906726115) (lf 3342687)) (node (node (lf 1335331) (lf 9371909869724328706120) (lf 1335331) (lf 1335331)) (node (lf 1728707) (lf 8191147080333092323342) (lf 1728707) (lf 1728707)) (lf 2023669) (lf 963877533244899358))) (node (node (node (lf 2617319431) (lf 1026913083681701928) (lf 2617319431) (lf 2617319431)) (node (lf 11611185293) (lf 12013928496) (lf 11611185293) (lf 11611185293)) (node (lf 14295802005) (lf 1062934181703024666) (lf 14295802005) (lf 14295802005)) (lf 70927023841345)) (node (node (lf 792713258540826760) (lf 1116978477548699676) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 417811) (lf 7231817306008113594376) (lf 417811) (lf 417811)) (node (lf 139652943790238) (lf 1071964470836232252) (lf 139652943790238) (lf 139652943790238)) (lf 3244337)) (node (node (lf 1946378253) (lf 8412580083304722071596) (lf 1946378253) (lf 1946378253)) (node (lf 33539064504349) (lf 8707601870102859120652) (lf 33539064504349) (lf 33539064504349)) (lf 132507057873125) (lf 3342701)) (node (node (lf 88255274414894044227608580) (lf 135802974158899) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 98531217785703672605851654) (lf 130851414065166) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 2007157) (lf 1026927928967725100))) (node (node (node (lf 40134926082057) (lf 5829873772398985314328) (lf 40134926082057) (lf 40134926082057)) (node (lf 16040468655) (lf 13289021510) (lf 16040468655) (lf 16040468655)) (node (lf 16711868617) (lf 130852219371546) (lf 16711868617) (lf 16711868617)) (lf 70926084087873)) (node (node (lf 83418980840616371656237074) (lf 7084360459103108497438) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 1098979476296319124) (lf 8191147077034557440008) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 59930162274341) (lf 130855037943876) (lf 59930162274341) (lf 59930162274341)) (lf 3195197)) (node (node (lf 2080595983) (lf 8855274923874838855732) (lf 2080595983) (lf 2080595983)) (node (lf 4228341791) (lf 8191246158425383026700) (lf 4228341791) (lf 4228341791)) (lf 69826438291503) (lf 3187075)) (node (node (lf 11342766215) (lf 98415686418444) (lf 11342766215) (lf 11342766215)) (node (lf 13490512009) (lf 8707601874500905631764) (lf 13490512009) (lf 13490512009)) (lf 16443547829) (lf 1144021520219095098)))) (node (node (node (node (lf 1597575) (lf 117660831187030) (lf 1597575) (lf 1597575)) (node (lf 792726454291169416) (lf 891794094777851924) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 7449731087) (lf 8191246162823429537812) (lf 7449731087) (lf 7449731087)) (lf 16980599019)) (node (node (lf 1206988891270258698) (lf 8412426952121298173980) (lf 1206988891270258698) (lf 1206988891270258698)) (node (lf 11216124826914795126824) (lf 7231754255613330292744) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 16846151899) (lf 8707755005684329529380) (lf 16846151899) (lf 16846151899)) (lf 3260687)) (node (node (lf 10671546503) (lf 7896071247040891846696) (lf 10671546503) (lf 10671546503)) (node (lf 2023575) (lf 8707863076682223829000) (lf 2023575) (lf 2023575)) (lf 131407143526599) (lf 3391829)) (node (node (lf 4362330137) (lf 1080969471202164800) (lf 4362330137) (lf 4362330137)) (node (lf 96718788228421268288241712) (lf 7305604285601620901902) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (lf 16175194349) (lf 138551552508028))) (node (node (node (lf 9463472261) (lf 1135039060579942512) (lf 9463472261) (lf 9463472261)) (node (lf 26941055082509) (lf 792723697793630244) (lf 26941055082509) (lf 26941055082509)) (node (lf 64327135043605) (lf 8191093043734633545754) (lf 64327135043605) (lf 64327135043605)) (lf 139105000128748)) (node (node (lf 95667176464518) (lf 7822284264148849655836) (lf 95667176464518) (lf 95667176464518)) (node (lf 106114751766673) (lf 5682263782215928414216) (lf 106114751766673) (lf 106114751766673)) (node (lf 53332690001951) (lf 108863462883376) (lf 53332690001951) (lf 53332690001951)) (lf 3244321)) (node (node (lf 85232590831888008332066826) (lf 783720899605282860) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622825) (lf 8707529812508821061644) (lf 16711622825) (lf 16711622825)) (lf 16846282987) (lf 3375461)) (node (node (lf 1859747) (lf 1080981565830070358) (lf 1859747) (lf 1859747)) (node (lf 11953868501719538221060) (lf 7305793436785970806798) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 2007219) (lf 878300894658461736))) (node (node (node (lf 4764852231) (lf 864790094165835828) (lf 4764852231) (lf 4764852231)) (node (lf 130304007577765) (lf 1466428) (lf 130304007577765) (lf 130304007577765)) (node (lf 1761367) (lf 107762474844186) (lf 1761367) (lf 1761367)) (lf 70927023743073)) (node (node (lf 82814444134824463330082835) (lf 9150611967044938924060) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1466515) (lf 8707556831907562078216) (lf 1466515) (lf 1466515)) (node (lf 193522637217886) (lf 1062971565098647612) (lf 193522637217886) (lf 193522637217886)) (lf 3375413)) (node (node (lf 33537051025421) (lf 9371846803936382615596) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738221977645) (lf 96766418878476) (lf 35738221977645) (lf 35738221977645)) (lf 139104127639725) (lf 3309935)) (node (node (lf 8412526040113757855906) (lf 882780301741817864) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1035945575462789314) (lf 693635710502256660) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 8389566517) (lf 878307492130979886))) (node (node (node (lf 9740205152083657170950) (lf 711652310450946072) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 11745419407) (lf 108863664685126) (lf 11745419407) (lf 11745419407)) (node (lf 16711852185) (lf 7231916400593078714404) (lf 16711852185) (lf 16711852185)) (lf 3252619)) (node (node (lf 99516339626131) (lf 864777996316704798) (lf 99516339626131) (lf 99516339626131)) (node (lf 417831) (lf 882780298319200264) (lf 417831) (lf 417831)) (node (lf 13134604253569890156580) (lf 122059079008326) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3408193)) (node (node (lf 4228112399) (lf 9371810779537410097204) (lf 4228112399) (lf 4228112399)) (node (lf 12953575599) (lf 122055186694156) (lf 12953575599) (lf 12953575599)) (lf 110621361578709332299202606) (lf 3416479)) (node (node (lf 15503581351) (lf 16577036300) (lf 15503581351) (lf 15503581351)) (node (lf 1646729) (lf 7305703368091958116372) (lf 1646729) (lf 1646729)) (lf 974935) (lf 1026927930309902400))))))
set_option maxRecDepth 524288 in
private def p24682 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1141d9844f07fa0f1a74bc04d03c13a5601b824d09ee19fa749c623046d018e031806506413a46295857c8dcf37ec03d832d0dcd363e6c7820e9d1f1d4c2a74e8d807e02a2345c6fd0d15024622f81250909023e047801301213a2e2f7863e9d130ecc2278051078d3a1e2a082770465079e02c8dfa83bf079c00b81de8e03125c2ea46f386061c0437946b18ef21ac2742c021021138ce2a18e329d07179c31f4e8187660f1a738c4a1031239c273fc6870d1f1de43474e7d876e104a73dc3b300a20f2273cc39d19c939de24d84129a4f0b6c6934e758ffa202432d88049ce712542584e71829a39be00d80bc9cdb189c325493b927624d432d893c9cd708a42094e699ad20a82140c2810641113625984b10c4617c42264e678672374c09c4e658936383a1a5c2db070e0d2a731c5c90a7e149c2c94e61814e1e4a433c86b10ca196c4334583817a030400f85829cbf0b6c1a54e5d850a15041194e5b8d8206b272cc397054110061f484009caf08b42094e5587320db2729c2571c8306f411b46dd8dfa1b723b3c7670b6938f6023816901c2042a70ac01d03c1381e14285411c79376e2f98dda8ea31d443bc8e14889b11346e2ce4b0ba91aa60c48e0681031de4354407f8102000403f4689854a1a243b686d6880f0ecc72084ae880300dc2038401096612bc0a9843b1b8a0282728c6930d8206d2720c45b08963902727c0d11c591aae3b686aa9c9b06f40f14e4b8772150c2094e478a8a391a724c061019602f2723c5430ba939160948dd10d5f06b435787770d75390e00e82309c230a147084e41882614fc29e85d49c7f0e5c0d84e3d847200740614e3b876601141fe83c89c7304a401680db01e538de24a8da509ad38d609281049c6706fc11c45838b06104a70bc0491c2d38c62098e2f87721752714c5411c5138b61ff84249c5712547074e2984ae3622713c1bd046138960de81dc8def1de437b4e23866e0e8a6e8c40708063742710c4110471387e1d983fb1bc938761f384249aeb095c6ba4e1b80c2032c05f46978dfa1a5a70cc44f0961385e12b80ae8d831d743604e158daa0a82709c5411bef08e46fb82349c2315042c8478988a612c23a4c7490ee61e22707c541082538362f8863e9b0f03846c34e0b8056380a704c5410471381e07084a102993816015809c9c0710146f744db8c0e180c26d4e018c0e180c2694dff837a009a6fec3110ba214926fdc02b00f937e60ab8de301b6372a35ac75d0d6937de0de82649beb06f411c4df3837a07826f8c2471bdf37a404e4ded88ae04126f5c2df05ba009a6f4cd2d0aa1379e14280be8db71cd436d4dc7806e371a6f2c04f08ba0f1a6f1c0930066058404d4d1d83de34726f0c0330142377e696854e8eab1cd43aa4ddd882213526cbc6030712365a325c6030c95376e311863e879701141fe83ca8d331a643bb86848e371c6c2054dd98eda1a226ebc7790ea11e1e1858307031d1e163c387848c1f180419f860e9bab12440c1813e9ba70c5c1d44dd181b604fa6e7cdc30139373634d87058ef21c126e5c13f1b9334c43464dc7813637161df8dc38d2e1bf43864dc18e261db434e4dbf8bfa34726dec133011136ee07882ea9b7307e42934db79672055c5f04db58c02183a6cac6011b2936ce23484d49b6311142ea4daf8c020cfc6ca4dad871a163a6cfc5ef1b3d34ee19b8383058e0e8a373c20f060634ec36546818d021b9a175c2d105d536ae301861d0c8d36a622187710e3f1dfc38f4d998c0a3662368c7630da1369e6418c8b04862d5217cc2d905f1369630e863e9b471b443b187749b43055c5ef4d9f8ac218fa0cac38f031d06460c883170329367634787790d79366e1c183a88e531ca43a5c7630e951d9630085ed066a183a341c6830eca16d26ccc4e90a4d1b863bf86e09b2f18a432546e98d061ba418146cf8ee61b3a3a2c7870e8936562f3860e9b270b6c30186290ba90bd616c82f49b2304cc0464d8f8e8a1e1c36547258f0e1c926c6c61d0c91362e29d8d89837a08ca356c75d0d59361e24d814c8a2f172428745118c0a07ec2778524875714442dd8516874f0eac18383a6924b24a4490865b124936164d289c50ce627226c1c307062a08826c0c9a9139a195c4e74d7f81c205326bec5f50a1935ee19e82229af311a41f04d7784c635d602480aa8ea71d4c383c76d0e0d35ce18a83a29ae3011c0b780a89adf012c1e443e3876a0f8a12ec04b0155089612e80aa843f087c18482249adb07fc27485249ad70a7c6b4c68f0ef21b526b3c2770b1d19fe04e86910cfe1c1c1e04d65875a13dc1e04d63875a13dc01e83c09ac314ec2094d5f8a6a104a6aec1bf0ba9356e12d856a9ab316942144d57807a0eb41e081d51aab1c2c364c7350d91354e2cf85350ad5354613680b69a9f12842094d2b806a34ac04ec0930139353600b8d4b81a635126a4c03d04120fa402c807c9a8f096c05540b7812a02da6a2c2530155350e13a80be9a830ce41d4470f8eee1c3a69fc5990a9d34f618186df1a771e1c3744d39842e022a69bc05f016d34d63468d338eee1a62698c7770d5d34be35887790d3534b63aa87350d2934ae0e986c78d221db43634d29885a118a07ec0fd0202009a693c3890c520d2a692c1f90a49348e23781190915348615d8d1f814e099268ec4e10a35) (q (ReplayFast.packedGroup 6 0xf02777c5411ddd04d609a81049efb002403e4d4987d200c46a44f7b89e218b42b74f798c46397a6aacd5503a503fe01380ff03c9062e0c580bc9d3f006c0844d499a9213dc74f4f57893e3d5a7adc49f093a3d6a7bbc03d09ee0f0a7bac05f083202d27b9c46d07c13dc601883bf00f610ec71a4f6f892a3db60b787889ed709b405c4f6980ce0ed41fb8d78819f00fc0674d51883e3542367c16d0151084e36782129ecf13b41f24f65896612c42f8861f0ba93d8e06d8f3c871318a41c486489ec30e1c0a74f5f84c202aa22ac54508a93d76038852507bd3d6e28185070ba93d666eb81369eaf15142094f558af61d7c3504dd180aa37427a9c02d00aa3c5c34386850d6234cc6e84d4582ee37e2076c0ed03a9033e0678d449a7f13dc09bc52b1a7d032603080c8826304dc09883209ea31a3c6f14f4f892a12c42598451088a38c631d8efd1c613d362f7850e9e9712546b04279817a09e405f4f49877a1ffa140c27f050109e61c582789e8f123420940c98192350a7a2c16b01c2053a7a1c6870d1e37fa7a0c17b09221daa79fc30703253cf60bd8491027d070e0e1867a9dab058476a8f169e7701a403583208b6b1c842da4f399dfa104a6c7c1ef1b1e1cea231c42d08c6110c38f87269e6f00740f14f358dd21b2c1094f33876a357a798cf29035e3cbe360869e9b2301046c84f2d80e20c82794c41d1e5137460bb8dd101693cae06d80f49e53060405a4f2781c20104229813302093c961dc8edc9e47119421c4f2180be10640bb81571e3f02d469a809a9e3b14ac2ba854e9d3b06f474e4f1b80aa01ea78ccf0101353c5e094807a9b830f5c6e080b49e2b15046a74f13846608dc0fa8f11870a0a22787c263009202ba786c25b015d3c2e11f809c9e13060c3ac4f079dfe34da782c41d030602e2781c453020d3c066e183c09dff1a6c347809c9dfb14e429b85d485f317dc17c4efb81b6056c39e4ef9837e144a77bc1dd03c2142417b4ef587ae099c28c858e9de71a5c38d4ef18e02175429c84129ddf0a1411c4eed88161cc2775c3b308253ba6101807c9bdb013c6f64ee784aa15aa767c41d1d9d3b9675980b69cf7142c73d4e979d2e0bda086c3d71b8234da083c10d002a041a771c4990936397a770c53b04aa08ca76cc5090a0a3b6276fc7470e3213ea76ec5691cfb18f431d87011cfa175276dc04d03c200840824ed98e0212cc258863b1b613b5e0ad8eaa9dab39fc04d4ebd8a6a097c75e4ed3847e352473f8e049da31a446ec807a9d9f060c05a4ecd867e0872765cd351a6d3b2634d868f013d3b1e19882f69d8b34d40504ec3871218a43274ec189d21492376c4fb0e6a1bb275fc74b0d853af62d0856a9d4b107c7524ebb84ea362a22ac44708aa175275cc70d0d2e026a75bc68d01353ad610a82889d67099c6c54eb1870a397a6aec147094612946ae82369d5f141c2b785f10799047e315834a8237046c08f80269d5b34cc05a4eab81b604fa6e3c4f31b8d3a1e1298e869d5311a41ef4e9f9d3e0f02753c25304b93a9602a8d509d2b1cbc3a34e6380da099c0614e458bd213a42874e0b81b6050a6ffc02b01351176027845d079937f624887589bf3015405a4de1848e38126eac055016d372e03680c29b8f06ec3614d2984da34da691c1830e7a347600380b48f1714ac136857c8eff01543468d33016d1df603383b51bfd1de639686348eef0d0c7034773892a36ca373c02b0dcd113616d844c8b831704731476d8126371a3b5c0971bf11da60aa8e448ecf024c6f0467f806e19fa3b1c6071a451d660198dca8e87091c7054741875a3a5239ec0971ba91cee2fe8d1c8a3b17f428e451b8bfa146a1dfc3ad077d0f0e1d683c287830eb41e0434585a60d12231c5ff08c51bf62ff8d288c1717e430546458bf619121edc3af07b504f604b813c8287025c0a14141812e05021e9c3af07a50f661d783d887af0ebc1eb413f812e04fa05cc09501710ba616882e885db0b4417640b3812a02ca05ac09501690f561d783d48137024c04d409f8126027a050c09301411a963b986a48df71bf437d46b98dfa1ae2351c6fd0d45102e3bc840a8d8b1de4362472b8e761caa390c73b0e4106ee3b181ba8e6b1d8c3a1472f8efe1d9a06fc77f01bd1cb63bf877c8e331dfc3a047178e6a1e2a37cc7350df100463b680108e271db438946eb8eee1baa33dc7770cf51bc63bb87588ddf1ddc39745b58ed616d2376c7690b69139e39e84e689271cb4249440b8e32102a375c71708150c0e37883028d871bbc18146a58dda0c0a33ec6eb060506ee36181ba81bf1a9406f40118cfa004233dc67b002134de20c80951a6d0f2e1d983ca9b7318146dc4d8d8c0636326b6c6051ad90f961da83e487bf0ed41ef46478c06191a327c6030c9d1926301864888730edc21c464d8c061932073c2df01cd0bde16c82f68a4f181429345238c0a148a692c6051a491496302852487c30ed41f043c587660f121e6c3b307990f261d983c888df181c23745c78b8e37f26f2c3b31bc9362e12c8d8a9adf0ecc6b74ea3887612c23aec06d1a851cce3ae87329b97024c0ad80db1b960282115c0210456053a750c2511b113a7e38286869d3b09440f0470189321c026ffc0431bfd09e613c83208ebf1cd43af4e9b84a2077a74cc6430af9070e0e180f2878f) (ReplayFast.packedGroup 6 0xe9c80f82b3058a0a2c44288871102071c0f6903a86b7054c092835b06ce05b40b58b3f073606d435e868f1ba2306480483cd17ee00a48094367824a0d6c0a988b50d7e0d9c0b78be718520e6c0da86bb1a46031c5ca4367916a1afc092835b06ce0e6c0a988bb02a62e045a781b50d76348c0668b3286cf054c1cd83670736049445dce511ba122e664281bd03c922de7268264916b04941ad8153014605c422e810116e60e6c0da86bd0d1e22d41d38cb9048625540508265005639340428b0e916b054c1ad839b036a1af4347809f013608ec124802b192a2c3c10b81de8147028c0b783cd18311afe092835b02a60e6c0da86bd0d761afc3478d331bb237441b380d301aa03345a78aa7166600c40bb80551bf201ec20c83e716f622be234848286cf0e9c3fe897b134226644ce83bd132a10844cf8659134a349c4c3835512aa029c5b08e0f0b362e321adc153181e11740b7816b19aa2dac62b8dd10d261b040da81af206605dc0668bbc85c740442f9863d0be217bc81a84b1092a126c81b845d18c20b8c66f8c5709ba05ec45a815716d6011c057901f06b623fc054819086b7034c81942e38be617c42f785b905c622b41b3839b12f6407c7d5894506b625d21b3c5b90bae0d841ab8367115e26644ce8987077a047c6cb899511fe269423c9027133522be80f8fab129922b62f985e70b7222b445788b7035225f245bd01f1f56251c1ad8978915f0d841ab8367115e407c7d5894e915f262c08f819d120922b62f985b90cea196c33888ad06ae0d9c45783a7116e263408f819d121122de7d18d97071e067447c48af915e22dc6cb89890586252a45bc9ad05862572457d0231f560b2c1c18992915b22b41d3902305960e0c4c248ad92fe3e8c1c7819d11ed0b8e2f985e7116a0b8c45c86750ce222cc45288b685c717c42f785e705c60e6c2f385b90bae22b4463901f1f5622bc1aa88ba915b0c9c17688ab8dc233c2171c8ab039a0b8c45f83e7077a19d445690249157237c33a8671118a2374452c2cb074d0b8e17185d70396073445f8675115611e445248ab917a407c45548bf915e407c1cd88c6914b19d432d86710c161dc438f88a5118222fc456d01f115923062168442914b229446088d31a76234245ac5f30be217bc2f385d711ae235446688b5064e0ef44658479119e10b46d44cf18ee23eb2630ccd519e23184816839b09ba05ec461889d207b0e04811503b841e1b441765039856608ca81bcc0f0736125424d8c2917ce13740ac817b118622741c0819306160e9281ac107185d40ce1ce8cb0a0630ed4209487982520b9c43c502f81a60e9a816c16502b22dcc71e8c60a057055c6e8502980da0f82813c4c5022a118a6d4cda91f59409645e88bf077a2312811c339074940860e481cb06e10fbe1f783c49e6f004c79b501f857e0e9a80ec04d0212406e01081e2a03310647e25017830637e280ac1670135404e12480a0a02318f468c49518cea196c4a8895f201f0e0c1d2500d871e1932805cbaf178613dc5ea500980a20f32803c0551f2201f2646c0db006632340a15005897e118a801cd270b21018e0318026a00300dc04e4fff8a1a09642894ffd848e3212691cd311a6610746914f19806e3c627fdc70707813fe608e80269fef0b740df87009feb06f402181e2991b1ad434980a0990b3234658824919093236121823f19193fce1c583871c113fc625e86fc9fdf00dc6e783be9fdb1814301858c95eb017c02a8af49fd7015403e4fe982be027a7f3c06f07c519fe1d6867e9bd701cc6f54fe585423e1c69b4f059a6634da697cf050e7b34bc39e43dd88de0f742454fe3876a3da46bc806d01ad3ab602a8ead0d193f861f98c9c9fbf03345d74fdd848e16642a84fdb82e613527ecc06d1af1347668e813e9faf11cc1f04fd580be0f5a7e9c52b1fa30a1465440a9818e02a27a9c1551ea53f3e0ab8247013d3f36208814904713f2e044808b03ea04c27e4c64309953f1e34b87609bd337a40504fc580be0f527e1c25b1f8314ec11b4fbf8c86236a7dec02b00aa375405a8dfb00f60de4088828d03da1b9a7ddc16519153ee634a86a1013a000405a4fb39f6602727dbc05907a9374601b809a8d4f04a40aa80db01ea1a9c6998d311ba13ed6009801b093605b4209814f045a02ba7d9c24f191518863b281dc8c3f161c0ff852483ef07d410e41f38c3e188420940fd83ee07cc07e4fb1802600740f24faf8a823a827d6c5d90c153eae1be8e5e9b7701b405f432b8bba0cac1b18dba9f530e342c48d8c9f4f05141a54fa58a6a15b27d1c61d0c953dfe06980ac9b1f02540c184911efe02d26b2c6910d1e1c1c6b28d8f07813e8624a84129f3f00d47cec24d01391e0612881bd0822126c24c8d89046e09cc72f421384261e027cdce950a353e6625884b7091a18b4375874f0aa1089602482249bbb37747b0c4d3071e19226c7c0590d0e1c4403d807d07ae0cb46c74f258a6a3c9420946d18da21b8a6bfcf611afd13ee10786cd09f53e5e24d84b08d9b1c643664f95882212c27c9c04702de02ba78bc02d1e2d3e4675686848cfb004434840df81be19f27c7c0591dab00ac76a4f8d806602727c5c19b05413e2614f80b91f0f34cc3694f859a663dd27c1c01b01193e0625081969eff1a8c38d4dcd806210641f48df91b9a))) (q (ReplayFast.packedGroup 6 0x107480b49639f0e0a7a4adc769035a3cbc6fc4959818e35d24aac40f0b25254e294857a92a315042c948df91be02da4a7c4690589031612980c4929b0ed47ec494b80b605f405a49438266023a49fcf9100f524264628524920b004c70a48df8d421d7c2be4511803a14441f148dd89ba0604321891291ab010c74e48d187ea233603383e29197018405f48c7807e02aa462c4ed046522fe6b5809e917b05b474648bb8a1214142ea48b983de138428e48b582fe37e2457c06d0a3e0f8a456c4190ec5024603d809107a922ae12c8e40912314ac29986ec9113017c699870f1dea02da062c0c504ea02ac00980be844b034c112488782ca0282442c037077d2206270852f1d2a36fa3b1c70f1a66017c7e280b508be3f6a391c3f308490f5e02c83d68e3b18b42a646f7848e0272374c405049a153a36fc1531d451afe1238e028bf334f4195437787ea034421243679b92026a1adc1150df905d60378f2c823305b47cb40578c7a0b8c66583e70be2179c2f7863d0be60b8c808805706ee0d6c35f85f90916120c08c823b01d21b7c1d3808506ce077c26e8ffd19be2dac0ba80d119b60fa458246df87ce17c42f385ef0c7a17cc171901100ae1afc2fc848b0906046411d80e9048608f436f8b57010a077a36fc5f10bce17bc31e85f305c6404402b837706b61afc2fc823b01d20f9c245848302320e9c1b3808503be137465180d102ea2bb41f48c9e810b021419e81388d7f1afc1cc90328d7f0e6c658461b9a461a322fcc63d05c617e4665460b831205422fcc3e700ae18b42f385ef0be218f42f9901105c60ddc1ad803b01d2122c1d3860b06ce186c81280a7095605c435f85f90db3165421146bf87ce122c09286d50db21a3c37b86c101422dac1b684dd035a0d0c5c0817302ea05445bd801507d222dc0428aa68bf30a942fc820307ce17c42f3848b202217bc31e85f300ae0b8c1bb835b01d20e9c30583670c3640940538265116e12ac0b88ff5002a006470780d7082608b426e81510312345230dc953077a255a305c5ef0be218f480882e306ee0d6c0a984b1092a126c30545f987ce17e2305c5f10bde0e9c1b388ad09ba337a2fcc5710c7a0b8c1e6c5a708450d6e31e8cf485c7015c31e85f10bde0b8c1ad85f906ee034c0668b73079a2f122fcc0d506ee2c3a1adc2e300ae40442f9863d0be217bc2f3860b06b60354582435b8bf2186c0928163073600ec06980d5019a2a9c55c90150d1a1a4c69986c11e5206b40da8b1f02e612541ad461b824a058c1cd803b01a603540668aa71572405402f869316321b040ba81ad03022c7a2fcc5f901aa033455c848b00be0fcc58c45f98076034c06a80cd154e2ae480a848709161a3422f83f30e1e17e458c460b8c7a015c17180d3019a2e1c1e68bd48bf310641ea43cd80aa3b52171c63d19c2015c2f7863d0be640441cd82e286cf26741de899885c70f9c21180d305860b2416581df170e329c173824912850b1624a84d2841f0b1471140a382be348a02bd0110be618f42f885ef0bce0b8c107805701460d9c59f84dd014e05b46148be702ea034c06880c7184630145668b9507d200c40bb8419200e080c10481df17ed0d9e0b78b868147028c59f845d16e5015e2f785f10c7a015c1b38c1906ef0fe41e2436788ba33d217ec3ff0266122a0bac3f3115d015e17e82e30bce17bc2f8863d0be640441078ce1095618b42eb8057019a04940a98dd10d261b04255839b09ba06b40b9817506b7135426b84790846168c16182c9059636340ef83070c160924653417598522f440b5817718e104063b1848280af054c67083a70736015c6e886950df20214041835b06cd015e1cd81531ba21a4c3608125035a05cc26e86911bb200dc02b8c29159a13542348c2301fb01641f4807a80af02641cd81531ba21a4c3608125035a0e9c3488dd90d2a1be436d803702d604041ad8367067a0f341b6837105a60ddc3058265024a070402b880501fa35ea02bc5f90ce20c9c15282ed15f6313436f807902ea015c374460b92ae254c4ad83bd0ce225442108958879b08ec45c4367813222dc0ef8c8512290d6e04c8203116e077c64289572042329a17ec2e30bce17bc2f8863d0be640442eb8ce102a637443488dd90d1a1c3c34a86f9075a12ac316848709160ffc1f9845f07ce340c78c876d185e2c9402c83d90736079c2709021194e07040a98dd10d2a1be434683ad0132024c0b5804d0d7e4074084823b0576006c01180d90736035c707841306da0dc4294822905a6030c0b9835b085e186c221871d0e461a0c34082fd05d90d6e698813f0dd631ac20b8c7a841f18f467085e70bde17c431e85f320220b8c255835b0bae0d9c1cd820f074e25ec4d0832511560bb40e088851a3e2552107c5e70bde17c431e85f320220b8c255835b0736175c1b3828b079a407c15d82ab12f626844ce892112de0c9410743cd8bce17bc2f8863d0be6404417184ab06b60e6c2eb83670b720f34617815308ba05bc0b586bf0c16220444282b31f5608c2442c97b039a2672440c021002e042235fc04d1d0a0792305cb57188632546e886930d8206c40b9817b02ee328c5d8827509ae030c6938e42879b0a2c4aa894512c6258415982c5064a24fc48b820f83da072c1078da30c150d9e448888906ce0e6c4454367864e) (q (ReplayFast.packedGroup 6 0x31047918c8a9f9710b42da88c09f8b14ac2a84df38092095c6f940eb81d619ea76fc4e11dbe146a3a5c74b0ee93ec636d8e5916d13ebe301860512a30a144a84fab8a5616647d54fad8eaa15527d5c03d09ee09042d84f7b85b20b740f14f718a52154210cc2d905ba16fc2e8850d03c5085610c821506413d1608b83209cb3091472c4f2382f63c8a796c52b0b610bbe021821905dd398e15081731cc53c8e0ac8e3e850f0a1c6e54f0b8b2a0a92784c2e706d539be0c48e6f02a13b9e08f82389d57055475546fb8df61d5a35bc1291af61adc3598ebb8d92074e6ec81d29d6b05bc70b41b1873a13740d842ef85de077274cc17b0922132274bc6431359275604b89d4991b12846464e8f870e064a746c4f70482153a724c50d0bee07726dec39d054936860b281b09b1f126c7a24d5d873606c253ac0531dd2241213cc16502c236820c5c069031501ae035827894c709ec0604a5d8a763b9a52dc60507c929562b48411095d290620b8fb693ab124437546a983be3ec416482b1017d0dbe0948f17000e03ca0a0c49102f6050217fc53b04ea08d2167c2df05b6053a109c2cf14ba084c11d803706dd0b3e52a825504270b3c10942d3837a3352167c0371aba0b4c6c7815702a613c417f82cf02ca05844ea853b148228cc509850909360384209814f06920cca169cd5d006e1aa404d86950df2392401b809b0d1a34c416b82cf05a6275429d856f0c7618f41998413091a126c0a18a328d53055c0a98a751b7a0e9c2cf8d5d02ca05845198a130a763394531849b0d5215bc1ce841314b636ac32188089b1f026c34a86f91c9229726c3c701095d357653a8a5499ab08dc7588232993f10442b74a7594ea084a646c0e102a12f462dc85c90a2529d62d2853b04ea08cc0df8ebb0776294e2b585130bde15b251fc41b1d31084e1098a06947700f466a4a37883a363a518c4111ab928be2488f0893d3056c646478b8b321e2a4ebc419193d221e2ed8bd08d4f00ac4434645805a1a9a273c24f1fd10ec61d884e683770b540dd437586ea1912455c4191fa90c9e1938fac8c67127479145b19d1e0f022d6c53b11550bfe01b8f0a8427084c51789d714ba3dc401b83ad012a0b5c16a8a75076a16b412182fe8b5b28c424d8d6085ff027434689e90cf5084e4eb8a5d0a8e01d417f823b04b200dc04e86950df21b2410942ff93ae3dc405882cf05fe16b451d8d8b0a7622ac1c2849b146e3ccc75a45ad945e275c52e803714a6090c1b7c09d0d2a1be472442ff8a76275c6c38a5c85f73a5c0ef421385f616c417f85ad05a60b5416881651c920dbc1b58a3f0736073c10986329b0f0b4c16881651ba21a5436486f91c9228fc1248e8d1ef60dba4ebc2551b0e362c62b82671516275c20f8037075a27a479649d784aa275a7cec49b2061275e7b88037145e275c6c34d3980ce0fd469c49d7842e010c1d682cf1b1606f462b826703c22a2c20f8f2d00a6275c51d8a378efa06f40218f9d01c20c3477b49d78a7622ac0de82cf146e275c1a488bb076e03940134f2d812a0b5c16a80110d3a02da6c3ca490a76297479684f10b4a15aa517ca5d1ee200dc1d6809505ae0b5402f84190cf6004433e868d0d3a054c0b3809d1a6e02d4511824904ce05cc6c38d8b145d3e76021853b0efa06f445580e503c20d2445d4f9789363caa796c03704923cb404e4f2782d63c9a7b8c2d705a6055c0bb8dd11b9204f271ec0d51c793d8e0c084cd89ba190c2664f43873a0a82798c5990af53c2e785823f1e5b1a543648e8c9e570ed46b04d39808634e2724c2431c913bd62fb850c9af30ed46bc49e980aa27a233ec2d705aa00dc33e8dd09b5b36b42c64ead80820ed40708511004d3a8e2748d249d2b0fdc6c84e8d85aa0b4401a81d48dbf221436f8dd09d0b0eb43b64e57825203ca728c16b1b0d392616982d102ca0e5c1b54d3f848234fa721c495095d390613982309197032c4654d3981aa34e271ec5a5084d38be13282329c2b04c40464e0384b6231a6e1c0d11d1936f629d856a9b530154794477b82d63dc2341c6830ef618d26d1c41306670edc71740a982da126c06380a9015a005400c8e57029d0bd67c9816f008e038424d8e3d020a12d42f9833304ae0bd26bdc1551ec535560b486a89a3f04a40aa8f2a99e3222434241d380f200240e944558766104c725845499bf168c2134cdb89e20f120a4c53b0465047e0a4811e99ab35541e04cb184a63dfa64fc3e91f893256025844f1d0132161f98469090931ee1fc8de498c3107405a499983023cc22e0c5c11cbd232e0308e491332232a62bc2771f5d303e30a863497ef178c175435b897e0d6a5e8c369039a0ba25e2c453095d2ef61978bb18be60bd25cac38d0c99191632b86118c2219125c6cead1bfd237e20f88de96f700dc7ce8dc31eed1b1e36381d496e700ac02a8f4300f92dae2788f1896c3016c02e86a496af0e041d242f7866a0bda599c3350bda0bd2444c41911111b2e3c286ca960b376403c499d8f2a009a4cdc3f3085526661c58fca932b05b40c848c781a2231a4c9c453090926360208dbc93170a946b4809e931307fc14449878bd2183a4c2c0b91f0e0a824bfc29f06520a824bec23d1cb125ee0b680ae92f300d47854975892a135a4adcea504da258a0aec15d02ee0e5c094895a92df) (ReplayFast.packedGroup 6 0x321a0eac2e703a9298601a803317dd1b1e0b382e70d8e0282529c2751dc129261dc840f14a5289e0218758944710242654a0b8e0e0f0a46ac15916d122d631d863d0abe368a431c0671d29216e02a8f1690973e040a7444d8a3211322e1d04f0d1a1c0c36f4439888a10e22bac3f51c7904b609680630b4a29742788f1902c2059460641eb80ce0fd41f041c581aa0ffc215412d80c603fc5ea80ff025a0bbc592412d81fe30bc14581c502c204b20e2c037075a02747f786911ff6178404e86911bb21a3404981c4825b00dc1d6812c838b412402a8feb065a03ac0e281ea825b3c643b6809b0d22376434685e1012601545b98f1b01d6072409681ea89f7019c1fb808d0c1e122a272ce9319a9022612a856c80c702242d28062821f169452e4063806e018c04e86910e0e2352044c06301fe00dc087804109ca04cc06a83ff0aea022402980671a06106404e884b10b61a3415c8d3310c6067c05a44e581fe2f52087c06301fe00dc145810f03822a145448bd5164a411c62b8d1683d707ac27284fa821f018c07480ff006e0eb40498a8515122f546538b252092381402a81250d1a1a447f78d331bb21c1c21d8feb07820cb410281c50cf610c40878f290b86343c20c8c851a05170e6a288b501bd16d62f7862311760ccc66a84a30825018e03185c30b4a297427881651e31018e2e1824901fe00dc1dd828b150a2a245ea8ca718ae01340318d17164a107c02a8ee91f7a057c3828c751ca216d40b98f908b87282c2d285c314c2054c0ab8c55206a363a505c0ff19c1281e20e893e91ab0f042788a5c8b872dac52e44eb883e12440c18fc881ff03fc177c0d51c59018e128821700861d6446a81bd03ba0bbc2fb850d0b860ee42e484eb19aa08cc070827300c5250e1c18590920b0b7c7a1477b8e4632723acc2d905ba0772373c189017915d61ff8942889b15046b3436f82c2059456140ff86de03fa217cd370aea22aa082c1770eb103fe07f8105160600dc04e86950eaa315c5938fc516510dbe12780ff1605041607f8037208604146b1870d0d2e02840b28b02820b2bac07fc0ff019a041401b844d013a1a446ec867f09e20dbc06680531a850dbe6fd8203120903fe0828037089a02743488dd90d1a34cc33f84f10e820a2c07f836f0dce01548248ed5024e289c5118c21085e3592373cb931f1e2f321b7c037013a1a346998fef08760dbc02a90491e523b540928c85184d10be02a841f116a1b9c05b436f806e027434886ab1bb22e4c0b0836f07e61c8c161842281ff041401b844d013a0a2c074804d01fe10bc62b877a885f00dc04e86911bb21a3433f84f309ea13c47f78a490e1e00dc5038a0b085e2f323bdcd051aca2f5a07fc037089a02743488dd9020a19fc278804d076a1dec62b8251037a2f5c53a80ff1db51dee22681050ae200dc04e86911bb219fc278804d0d2a1d543bd8a4980aa29246fd4a4d8c5a0dc2524c2031d391dee5eb8bbb1f8a2f622dac0e10ef510be02c842f1482044c03d442f8e1e024c1d6841714762904833842f1182123c2da4105806e113404e86911bb21a5437c8fef08761d045248baf019a09d405f801b0026014c03d8ed5024a2fd4084810505c2054c6459061195529263a08a49149a0a2c01b9041195235942d18c9d0f030fcc211454984ee3822226d069049e08ec01b8549019a09d405f80531daa113404d8f190d2213c46ec8a74889b054c6068275037a08c4750841114c211322a4cc57049e0a2c3c08bbb0a92338a3c0c24f02c230340ab815314c231543c0844d1b1d40d624d844c8a9314ac02a8741006e024c1d6867d01363c642a486950ebe410420f903486df04a41b75033849e2c0a1b7c07f20660dba834c24f0e82322a833c70f08c62902482c25104ea241405f506585c23a6a831c33b07494186318839b06e1417e08b813890e31904433865d0cc621c282ec2db05ba08e27e2c6311f89416e594905987d2341a82bc4f71955415627b854e9bbf38142958ddea0a71d940f14fad9f5a1a526efc4f71bbd414621c801b07c1235610b88d49dd3410404d49ed93da27ac1904edb806e015470290491fde1a44092843b1bb23ba476d493f80aa24fa7dec6870d363ef26b2c0371ac9413e24a88aca09b165c295904b8c62059c6f44fc58b2e3f12796c5971e59359620c8d64a093381473f8f1aa08f410470250458c62057c6f45043849a2baa820c41f00aa1a343488d331bb202d405b807b02220de4373c26f0dcd40fe34787050dbd40ee2578db188a236c281bc15702f606c281ac5fb0bfa15e2819c20305c2077a816c01b00260422813c3e903cd03ae075807aa04b016403d5021882a27521b3c15706ce40520d9c4dd073a06ca7a1c2d9021114ce2ce8f42891f14cc24786eaa02f126c0a8501582ae3cf2808c19f054140262f785149ad735ac37b50078266114c2454ffd8266114c1ee4ff58a8a08ca7f4c41b13a9116622c82f3021117067048d270b812246303860309b114c629888909fb70dfc1d14f7d8c0212226abc03102520b9c0b18f7d1aad38d60bd81591e7a06b406c8e349efb003407946af82f61abc6bd4a3b8a56105c375468b8062358c27b824104121c3451d868b1ef91dde0b9877688930e0c32640e38892038a7ecc3590aa13f560bd84910995038e07186329e47)))) (q (q (ReplayFast.packedGroup 6 0x324c01b803b16aa3e4c5fa476d80c61db435fcb5500561afa3b6cf9317ea00b435f46e7808e3c3219ccbd10ad1018e0318b55050300fc0698c8301a22bac0638baf149e292c24a833917ea0a04620816d1e9d0ce67c9816f11690a060ae8c8a80c7026c0a98a4f14963d3a01fc495050210ec0318c410ed2324c1d6803f16aa10941f3876d02be322a140c03f16aa1da46498037050214a429d8ca71c8610a431685951d32322a140c0630826322c1da8c9d004a007c6208769192600fc5aa815f1ba21a346998c41007e41ac5d78e43027602fc272827504c9018e3b48c93050200fc5aa8f251952322c0b28dd10d1a34cc19c8413076a007c64e8e1d0dce018c5d78d2919050ce601f8b550ed2324c0b28dd10d2a1d547928ca90a76329c74a8caa85ff004c0388ec107910a065fa82810ed2324a140c42505fe10947f0803f190a2d52114c53b00c3150c287403f9ae2322c7928ca9092a00fc367816d1ce200540568baf029a05cc114403f97ea322c7928ca9188221440b98061175e08a401f80aa845308ec036825304b6320c653826d072e04f62cc8984807f00fc5758e1d1ea501866458a4f1496062c03080ab0026006401f80bf15d604a40628f4b0502320c6538397048a216419c884880c3322c0b184951e4a018405f8c8b092a03141148c83082602061cb8dc880c308ec0b98c4101b6322c654801f00c2104c5758529005a04a4062825b1906329c1cb8599035a1af46eb80810d62395c7ec813c90a32fd424a8fd1015621445d780c1017a007c735485182ee38747a982ff10a13f465fa8013009600fc6498aeb017a2ebc7a983e91b663272792cf251906168c2144f3d8312135a799c0ab002e3352792c28b19560e742a08fa11b930e9c3c9476987f210923a1c247013a3e3401b8bf51bca324a35fc3c715d5160e2d18422882f167c2114407876a38aa200c0d319bd01b60368baf083232741da841f195210747158ca080db101c1f9840700da105c05f80cd1906160c5aa8401194e386c575802b0846165465586bf0c62322a20bc4171942106c7e84583882e328420d8ca9080e01b40638de6882f105c3c08406882f101c3919041080f10046538a4f1496327420a8417194232a46e485950b46320c2c180c701962d545758743048e18b424a8e43080e10ec64983e91fdd160e64e8417195237242d18c8319560e742ca8415194210046538405092a160c0b98189188238b4575876917ea35c45aa8247005641146454dc9993a10546508401194e101424a8429018e032c066842316aa2bac64183e70056091c7c78bf5178a18b46f7859d195510065278a4b1e66327420a84171b9232846548b550a6a167c7f180cb15d612547e090471e4a2924649856704761002799cf3d1942106c6548f330276126c6204f3da0da3cf4820c42112993cf679e9040a0db01b4373813b18813cf60368f3c9fc7167c2144f3da0de031c3738c409b93105c654859f2069232e1f48c9d1fc6109217fc3ff15d504ee8378b5520da322c09d8ca11c62369c4658dc905fd38c60668d58827741bc09d8a4f14963d3c71881709197293c5258dd10d4e324c4658aea85ff41b48378b5502f6050479e834300060bfc0508c830d261b040d88caa916b22d4259506f818e41bc35e86b11a8e00640238bf51af63d2c650506f818e41b4645825b0156231c009804715d602f45fa8173025206b41cb8d59190541b60ac8c8a89df00ac05041fb83f613bc293506b82ee3dd2834c0c902591b4617486d104210bb619280f105d9419e8338243047e321a833ccad049231fa830c4210ad9417682e9061134219844e450618cbe19dc4d8505d8ce619c432c89a4a09321c44394fd788fa3f5a823c3b31f41410e0af8243014141064cd83f3019a3f8a08ec437023a039a81ac0c70851318602a8c60a02701b41f14ffb8d6204fa7e4c2dd05b201340f14fc18a6a3e827c0c2dd05b2142c0f14d8f9f022a1a51ac53b20b9285616e82db1ddd222e16d816102ae28546c78a3490f708ec434c2dd05b63f02430c3970fa5067612b8311061e0b7416d8231046e15041444199833a06840cc88c2833b222c0ce887a90bf0b6c16c885f10c20d644344fc39f0e39627dec2dd05b63f0a4bbc36306a625da7c8c2db05be405a710ce2102a1075601c81d48a930b7416d85489f0b3e143464f8185ba0b6c12a8fc09e87099c7044a27842e289a78dc311061e0c1418989ec859f05b4167490588a62412737c4a11cdd241602081331209303e2ef8c0e859f126c1674ee9823e372a007c157001d3b6e0b2815715a93a860b2815718a1003e6988fe9001e3cf274cc24f1bdd3a561278fc49acb113c7218d6507893a4e276852481cb119c072445d8a161172249c6f3092538c624a8e01092a114c0718e430c7a38c221cc1890181039607284389c7b11946ee4a0b94161a426fdc4a1031213526b3c0e50c653596278871c8df7058c173824b0c621bea6abc53b1dd532360bd8dfc990b0fa47c74b7388be29025b5c18919190ec61258b68837306e41d846fba0c21bec2aa4a899ac61c2435684f70496355a35cc6b91af50bfe12a82fe8e6f00d480946b99d321ae439b48cb808a0fec4654a858f9e072c3eb49618b9618fa4a2c03902c62a1248bc945122e072c4b04a8585ce03ca53ac24f049a) (q (ReplayFast.packedGroup 6 0xac4bc8d2b0d2200245824ca79b3a3742086c5910b1a099c28c810c9943031c6b84a3b875e28ea64ec3f312993256272856e9927173c2874c8b8b1a36b47364c8384ae231a620c52b1fb92fd61da8f46888f111c7404baf8096352a5c8cde70a820a1400e801f0826030408f8e0896d706f42724b65883e3daa5aace5b0d3d2bae06680be94a7126c22784af07f20f142f78e8908463bac2b08060949f2e3c5b285991721292e67a8cb70b3a33e2505c035013916262c4838d871a192200dc0150036022a4c6c01d002e022a4b1cf050e9d232e4288d81116b214445a4859919636044288858919719643308653135d22d633689d290a319cc32e885090b3196432889aa90a319a44e848498ca2196c4d14743855e0cdc7ed46b5806e282c0504367849a091c63f41f7806e3ae41e140b792c602da03dc2b103ed00fe03d8b55007e324c17ac3f9192900fe1b3803f17e901b61fa898c807f01ec5aa8047007e32840368d7102de034c06880c719062bac5d781811bf21a6c34f86b10d82114c17a8c4119160e5c71a436780f62d5401f8ca106ce0f9c3a18c411af61ad434f842501a2031c575896f175d1d0e03d8b550e862bac3bdc0d111791d0e1b383e700f62d545278a4b07d23274359c3b502da126c07284131f6a3d9427683e286cf00ec03d8b55007e32840368367188205b46e18aeb02521acc5d78181127d1ace03d80a916a90d9e01f8ca100f62d546bd817b0d661ad46ec869f06ce393c575436780f62d540368df91e2e2ebc02c80c70ef505163468d331e5101ee03d8037006600ac6498bf51c3e2baa09dc0711d2501ee0a2807b192637945fa83c715d600fc650813b175e08a60c08c611ea21a6a03dc367007e328409d8baf0302051403d874315d631841f4869b193a1a3c3c085a50452329a3a1c03f1942035466f8ca9195602e626e864310a64034439407b86ce1d0c01f8ca102762ebc0c0814500f632747908f7518821a6c793868f1bc62fd203dcc83007e328409d8baf030201b41da88d100ce0f84236846710922fd40b08de30d1a34cc69180b9188201ec73b48499b223ff40fc8ecc8e8704ec04c8aeb01ae0fa43bd4367807e328409d8baf030201b41b38aeb18c224fc34d812917ea31ec649812d0e850d9e1b39069078e324a1b3c03f194204ec5d7818100da320c3a1869b016a3dd47b58007193a32a41b383b51cca31023a1c0990d1e369c04e414587ce04ec5d783f907fe0fcc6498aeb193a015409d8baf007e32847908f2918821a6c24d903e827704ec6498a4f14960fe43a18c83028a31ec227842317ea3a041e2859502c2004c27880c31092329c2ab85070a061c047754849848e3f4c3b347438276324c35fc3f90b17033421241458276324c1fc8c7b089e108c2128bf51d0202ec0b08017028a08ec1238149194d05161fc844f078a13c474080170b2a31ec5fa8145046208e42b185290ece329a0a2c173007e328463d8bf51bfa310424d81451c3104ee7dd86bf027506be0668428827706bc5fa84531ba21a4c360858b18821d0c641813b019a329c3b1c42507ce03fa3a1c03f19423c8c2c5c49b02d612c20d7cdd10d261b043468d3105022bac01f8ca10d7e1d0c6bd8c850252310464e81af09360ed480981730826372c2c581ff1d251d0e1408aeb07e6321464e46bf807e328426e8caa8503032c716422980563eca075c02d01d5018e0948998807f00fc0318c831fbe02c40318c83007e12541408b5501aa2bac02a86bf07ce108c2d1822919260fa464e83b508d2104c7ab8ddc845312542278eeb1c860f142f782288d7f00fc0318c8301aa2bac0968ed5192631ec5fa4281807e018c0698c8280f709b42a08ca880c7125403d8b55007e01b406880c715d62ebc02a86bf193a018c6548541208e324c1f487630d0a3c5c7b78bf480c7018c1408ca68d7f12540318ca7076a383c65482819d4a09b42cc86a10db63964645409184da0a8203dc07b15d6018c653824701320a2c01f80cb175e024464986bf013a1a347b48d33193a34dc8358d2904ce310465485411e2a0094717409180f62bac01f80cb175e018c653806d008a0fec71d8e810bea143c27488d1193a017c04880b70d361a3c3a1409180f62bac1d9803f01962ebc1368e2b195101ee1458063194e091c702868d0d223764383828119261c3c0158075013200fc25c806d01ae214442483c10876178404883f3193a01646428fb700f6044c231409180da253464e8059012121461f388ca8503018c65382471c0a1a543aa83f9084616540318ca7208e14a46b240638502310442c88511952167c1408c4100c61a3469988b515d641ac64e83f5084522d61408c4100c61a34699806d1a89214601f80630d1a34cc1408c4110a22bac0368d4510b304ec5d7485180da032c06a8baf190605dc7b546bf806e1afa424c885077e1afe5aa803101a22baa140c53b0eda327435f8bf50942018c3468d33007e0a047758b551926321457580cb01aa0ffc5d78c83084634a42cf8ca88d7f128403186950db61afc5d78d5516d6062429d8c8b1dd6104c00f80250186294c13382271906369c52483970b2a0a8235fc53b0eda327402f86be8edb128481846bf80c61a34699806d016a05cc728406380c61db44248c9304b61afa424c03704b62d523b6c0630eda) (ReplayFast.packedGroup 6 0xfc02780290496297a05bc0b7049a093c52140b793ea092c4fb4029816e00a4027c5a5150d00a605b804f04a20c141888313061e02dc01480c9009e08744f689fd00560b0c1568dbb14ee2a440ce822109a229a41f48f2c8443151c02785bf0ba2143c01480b7055a2bac00983f90791087612980b6809f151c05b85d10b7e0b7416d804f0a1e143402884a2809f0c142df80b71b6a00a4064831105b21aa4110821d009e2a4210ec967123238d44a3404f816e00a40648311060a0b643548221061e173410e8649009e25a44a48e351235013e05b802901920c4418282d90d52088432d82d9122e00fa014c19d016e08742e885cd0b7e0c3c18280290b4a171c3248db5009e289c2878e3b150e2a44268896512d2259c2bb865d12820ad44ab404f816e169454380b70b7e16942e6863f14be00a405b85a50b7e1744027850f1c760b0416d82d9152200fc3188751130513463a8803e807b1dfc7024029805200f402880b705ba0b6c02784a38eb209761588230809f094405b403d843a02dc2e3803d06220c3c182831314d228244f689fd00aa04b41f383e91d1229dc7548a80805302dc2d2803d033a16540148311061e0c141898a8714d227b44fe8ddf007d00a605b85a5007a06742ca825d0052013c54389fd144a2a44295904b14bd09761d985bf0ba2143c188831307920fb46f5403d807a02dc12980b705ba0b6c12e82b7046100f653480b70b4a128c0ce80b70b2a034c01e8311061e0c141898a8713da14ac27b85b107d21c8c53b44a3816e1016112803e833b087454640b7816e08742e388d10a9102de18785cd043a13443248a57016e0c4418283130752101406380cb13fa088c53b89ed1162217c251819d14d201346428a24880b134452b88690aca1012458c3050b7e36d4548839d124906760ce8f7a8a930c1418884d1044616fc6da830f0b9a08743248a5705b616b4434885f0aca0e8c54889251276195c334866f1391134610e85a68743190c26e891286af0fcc8094219805622fc04e40b7816e295a0cec5630eb102de05b821d0b8d02de10e859506220c3c182831304322a3450489ed04da107c7528055016e1a6c42f868f1c0a06744fe421991a20864188830f043a0a245468a0914ee28d4136803f0ba216fc2878a871c7629a44b18d3e84331344188830f043a0a2418280430a921d642b18a8d1412086452f826d07f63a041cb83a105b60b644b5896d06b20d5c4b884ad116113462ca821d04060c1418882230b8e234452b8a8d1412134453b499184da107c05b48bf9cfe409a2a4c0431ef514ce2788fc889a3017c20c826d016d087610e8fbd150e152452b84d11522295c18283110a66088c10e830f018e10841d4839d033a17442df885f0a1e00fc4918d6f0ea313dc53445e59a9200fa299c991043a167c06884d18b7e173431f840585160c1418783a31522134452f421d8b46295c20285a3142a165418883050a66080c10e875104060b7416d8e0904ce179445f475185ba0b6c16f8a0113e60e7415286d31c121df469982671a6e27ea299c595142a167c2028a8705ba0b644d3804303c613c450182dd05b60b7c704877d04ce14cc53f8ce51f8634da299c75114b234dc7c3853294070b7416d8a0f1c12099c3a88a02934f167c2028a870b7e17442878e3b05ba0b6c4fe89a70d2a1b6c5488f430a65269e37b8a0b006e2912202c59f142a16544c88a8714123c6c16e82db13fa378434a868d0eaa34cc4d384051e8637524d3c551152218c452f49918b46295a4c1c9a713060d344c8485f9bfa3c6a3a8c63107321d442aa44d18732217a090c4d1071e048432585cb08dd368e2838da28aaf00dc6e783c280c3155c030477587d203fa2d9c7750ee21cd438f84ff0b661102766c40d004d3ae624d849701cd3a6615a8ee080d70c7403548e5881e15ba471c6670caa238a46dc49b095d236632d88e491af235c46c865111b5389e67c90691715235620684b091a7094471348cf919e23545a648cf82ae059462a489b89b2226c66e414b8296063a425d01702e1052e425814a9147190c4e5489b9136228c46784c511b5228e26084bf11a5226e44e889b097a228a456c8ad0d09281e0c08a069d1300dc77f8f288b8712542e145b58a7609642d681bd0ad616d42b64e7780623c04702410d80be10640864e7183022d92735c6250c8d18e627b8638858b07d41444195892a11a46bc8db3058a01bc0ca41d78a7608d20e8c02f00f100160eb800503a139963158cd49cb7011c6a545178b72145a72bc18102ee31ba71ac1cb007d086e18a8307043538be12d8f929c57031c6a34da387663d6c79c463b8c76156431e8da29a4707fc29346b582ae348c346902a8c73093435a463788a2390a0a8c53b05a5023e010815080cb023c0458065026116a631b85a90c71360633089ca90a321646c088511359387e184831b18f604e21f8c3b30a063bc2046c04507e2019c0464dfd841200fa6f2ccd31b9313dc01f48598c822162424c65d1091303e1ac8c0e94930ecc52443af875e408222cc04d08b135fe00f8fb48f17107c3c5488b81c235fa2f2c1651115128e0288f8085db179417640e589460392530c03714c1070e01c81c2910313d44404da788223d926b2c625082535561fc8e8899571a346e84ca98d361a3c4bc4b058412))) (q (q (ReplayFast.packedGroup 6 0x59428087930f5a0a84101826720b62a4c11c80cb1b220d0c5ec817118660db402f834903ea18b46d88e431a25022e045905a817f033405f879a8b6336e42c745a99b721f021a9c5f303c502fe00f82ad058602fa055cb8b01030d4c2d88081205e00647af83a6810333941a98081086a103c00c83b520b61fe42e080ab0fa616a406984210fe2333c2b5880314920d5414b81db0f8117061a9808104c2098c667821f0f8237f459445a985b60ed4040843520b61fe41a9840f00320edc05587d320c2034c2108623199e15ac4018a4911760a5c186831d04461f021a9c3530b520e9c6678d190b62339412282570fa516a621a808106a616a22d8c35319ca0e5c66745a9876a333c5948d070bca3462040cce501a20d4c0408cce86bb3d243fd43538032352a1a7c35d069e0d4c3ee435d8fa60d7440343558b521f4c1aa87e68b530d3c1a687ce8a1306840cf87fc8a0b0a2c67283a7072e200a0e7c00d039d116e1da8d068897350c09644419b9216c221ac3b319f10ec62f7850c87530c2c6e9439f807e09341d8437982ce1cda1b1c4950766116c225896a86b716f44b042e984ee170212fc5350eb102d605a856106c502d64ff85050a1227f4380850b06b613c425784b3016a0de4598825f16f20ed48188ef10a7210d4174437982e237ec07881890866364c77880231095097e5b88b3d0076017c20c89ff13fa1c04257843b06f23b9205ac35b13fe141428489fd0e0212bc5bf84451dfa097c05a838189ba2e2a1bcc69b0e0a0f0a05acb6916be0e5c8188b79167a058c05a8b310502104c55287fd0252399c3d240b5882a017c0c080b51e5e38fa12fc25f0b4a15b21adc35b06c727fc4fe85b486b7114c2b089ff13fa14142848d8686073a7c6c841ff83fe36642c64301927212f449642e99b6218ca172cce50486333a15ccbb9025a2f0a154c3150a4e36b2000c599048e264413680011ad507d60a28de283d31e1c5ab41df8c3a3a0a098c4bd0f0a1c9430883011fe1045e2f4850c81e3128479e40858bbe021407883a9132d03c62f68981010a223c19285eb136a03c42f389bd06c626e433782ea810b26e4042890d022e068c4cb41178bd626d42f68981010a24342f389bd137211ec4db85d7055240141ad87270dc21cac25f84d90bfe0b442f489bb03be25cc1bc8117110e0c0c4af81ed057224aa08bc2e519b90216042903d132d02162f589b50262045c2f389bd0bda26042f489bb06460d8c1748bf7039603a4495808510d904c608b847b136e10b42f389bd0c1a17a44dd85ed1302175c2df86010dca1b8434087210dfe1e0c460844101d204e403a8381026207a41cf897303be07d44cb892b06460d8c2f1439f870217b44c0903d073e0c8c4cb43818bda26042f389bd07020e1c4cb898f1316303a1cfc1170bd226ec2f689810bce26f42df8601207a265c1b1898b073e16a482b8291042a24aa1d4c33b111e0ea45ab890c934f3bb426543a9834226e2154c111022a223c23d89b683bf1d941bf833b0bbe17a40ef892b055e0ea20efc9bb1302080c0e5803f03be0aa47ed498b868236544dc866f13790e7e1b9839e9307125425943e582ea0f924b8c5eb0bbd25b679d80c28ee301dc2f146d19b6e056c3b845e38bc6072c368477182aa2d1a2c8c771064d07fe2c681ff0b2125ae7ab8dc486530dcc0f683291e6905ae0b5849b0f111a66752826d083e3d522d5c6991fd514061cb8165131513f627e85ab0a0125360228e808bbb181c7be4195929a06520fac1f50bb925a601b86f6896b12640f984b492cf27044e18669133d002e699852b0dd6002c6a846058c0e18141ef49658dee34d46a8415b82b6059c62a4963847e2c124adc9c9139619a44d245a18b423e924a4c30b060e065a4a3c16d018e0642434c257037a21a46f9437d881e00941be837f0471250610d8e228e6b08240178734927707cc7064925862a0c1c11144eb89ba13aa48dc16d1961246621d8cda922f091c09b874f0eae34cc34b8d5100021bda489c241195d1c6e12082090e35232e272856c8dcf05a4373401b80360d1c1398e20917f1cf44b7452183ea148411148b19ff61a6a24ec49d082521ee1fc8e7a90d33b1c0f2477f883a09b4321857e87e3112c1f84521860e0a221f1c0710a420f8a3acc59f0b211d4612d81488e6b01547f586991aa11c6e2cc895a8dc7093470246a99a9a3a1a2efc33b1b6917761c58f4485d3177c1b182e88b5f0cd42f682fb16650bde2f682f68247048c7fc42b985720e9a176c5e105da13fc39a86e285d7177417586e50d021c843c184430b5e18d2305c015029915de0658428816f02dc2518a688a930fa409643d787d20f5a251c4a31b1e295a287c3f307c5128e0148a570946134606984288947097452b802913fa03fc4f583e90f0229da1e4c52b083e1c6a16fc055146d097652b80290389088606a8cde843b0b6c16f84a10c1502de1fc80290845013e42c88cb136500a60278a57005208ec43480b700522a1c120803e816f070401480b7150e091c4fe8029048a013c11d8311060a231c111819d148502de43d8028809f00a42d2804f016e27f41268a86816f1694014823b05ba0b6c05b821d14a102de2d2802904760b7416d80b7043b09740cec5d10b7e0b7416c81dd03be014428640b7809e02dc014404f844a) (ReplayFast.packedGroup 6 0x1ec1dc83b3022e070401280190eca078c1dc83b3076a183c6dc85eb10760bb4240847b05762042176c83509c2206c3f682ed0f4d13f62f4851489f309dc3d6808109f21ec433a87ae89f309dc3d6839300f602043d7866303be1eca1c9c40d09650dfe32d883c86a7009400c85ef06a50d96207837f12850d2616083a684ef09dc15ac3a70582103c01282b504650aa61dc83b50a4509de040807b07660d941a48cf50b2e33dc13b82a886cb0ac43cd4349856201ec1d98a4b0f350ac680f840f004a40e41d342a9881e0ee41da82a90692163a0e4c7cb106a38d43f6407b80f60ac41d340ab8156072441786511059072632d8667108d02ae42188450caa20aa03dc39300f6072405587d3052e200c1018081081e0ecc012801919a608f401f862103c208dc402856106860d92055c4f9015609645998393010218cc40340ab89f207241c9807b0a8e02041dc83b50ace15943ff88030526166c05587df038213f439f87450e76348c40044f9872601ec101840f07720ecc01280190fce13e42b385650ffe078c0e58a45148e3b7227cc3930fce01ec1018081004a006440384f903c6158c284c8030cd61ff227cc39300f613e471a87fe89f302041dc83b30ac6022c2f48ffe8157020420783b905b22ccc04580ab0ace180c76e41c985620ecc65b41c7950a071c0e487ea8897112c42386631059112e3378657105d0f462fb88430cea20b21c9c2b101020ecc19743378cee198c3e38fa90f990cc61c78d8c865f0e6c1ce8cac80f7020403d832f08960f441c9833b066e0cc42da87ca87a3020404585690f8e1f0433687ca86631f1c19b8802865f112c19783d111ca0cc4217c9870a110cc604082b1076632dc03d84f9085e0cc42c887e70b821f4a2c8c3b30b7d13e61d985e287a30cbc03d85a90a8e02042b185ed067e0cc41e88681108620d43f685d909c213e438c85908d0301ec19785ed067e02042fb8633900a183633387fc8bef19a4337882a8bdb02043e087cb0cde1f0a197c07b066e0cbc80f878c865f01ec19b844b0f960cbc3df83b30f7a17061b48cd280f701ec225c3b314d229ac1dc840f1cf90df640188050ce21ff203dc08100f6112c1be808a80f717042cf807b05620ecc65b8081073a0e9c04085e59012201c32a87fc80f70ecc67b82b1196e020403d8d3b073a1f7c1368bc31b16386c10f45e38b7e201a03dc58900f618a42d645c185620ecc65b808106fa1f042dfc39919a50df6158837d074516d633287c88b53146415883b3196e02042da8cd3073216a2291c5850a4516d61dc83b50a4e0c246b945a987720ed42d488008553103c1dc83b5055115a619f844a8a0b180c30e833288b71d0c69d8954869f419c5b38b59047a2d42158c02508b60ac422d85050ac2158c04083b30a1215a4669834f0b6a0d943e986690fb90d961dc83b706ca1fd4403835f0cba1fb42df884686cb0ee41db836906ca19443f387f1101216fe2fb8d928b6b16d43ed442f885e1f2a2dac84306ca20122b4c0251d3114261dc83b3004a006431085e90a25141622d83b3004a334c28282b71dc1141628283b300323d7c5b882551d3a00fc124878e8a0b0094158c2b11dc1116e14580b704aa29242da83b314d507764c381dc8897103c6ca8db50bd215a221ac3050b7e36d21e8c3d1107510be3e086690f910f4641c866910010aee41083d119d1022e045883f107a19a440142a7854e20ac416866510510a9e153883f0ce2210a153c66b0cce20f205fc7e90cc61fba055c0ab0cc219cc42240ab90121964402408b8116201c3328804811719cc3368842810f19cc4154081876633e40408b8b01160ed405f905b010e3464718812c810f02fc1da8087015610d482d80fe810f02040438b8a84fb09146724087886a02fc1da905b199e091c04387d508b602fc3c7842105761f6205fc2ef0156022e1728ccf010e33941d38860810f0ecc67c801f010e022c15580ab017e165421383e70895022e04380bf0b2a02041d9808b01aa109c1f38e268117007c0438aeb011602ac05f845b19ca08ec1d9827d07ce0a9c5898bc919fa1a9c3468d330e1e10ba153c3e7015604b4043427d8db202fa045c0ab010e02fc2ca83b319f21414155827d054e022c0964505876633e420783b9003e0ed4575858f025a36e482d80d501150e9602f8e8886930e941848526810f02045c580bf074e333c2ca845b19ca08ec1cb879305760d243e0808708450d261d380bf199e339411d845b072e1e4c15d80cb02ca0ecc149834917923b2469b4349852600dc7838bd885770e9c6678ce5072e1e4c2ca808101ae108c1f382bb04062ca40f3c6a71cfe079a15dc3970f260f9c1d987c105261f7c05d87b50a120aec589802b00b23b4435342bb87ce00dc80086911bb2409459440bf88b6339411d80810692333c05f85050f36407c15d82ab01aa200c3e387e30b82178c59a8aab083200c41f48829034606ac49f45e388b608ec800868d1a66333c2a489f113de2af420c894b0651170604083b316ea2f2458986a70d1a34cc7ba81a3105114161d982bd058633e4040808b025a2e2a045c019003e0ed41f3808a869302045c58505086a0a2c1d38ce506920e5c1b6c79308421fe21a4c45b07ce08ec80086950df21b6c014828b074e3394040840f0772009400f83b5072e)) (q (ReplayFast.packedGroup 6 0xcae1db849c839b19840e641cb8066072a192c03707810c8e2f385de857f0fec4a642bb87063632042c62d01090ab600b8d4685530fcc35942a7805a1ada13bc52b1101086e2e58e3c83cb092436341e38066412a0ecc3ad0cf907362ca88b48397093c82641c98836123a089c1550d5d03be3cf80858226020404282a701de0b2c0128019003e008c3ce86671339071e2078025057e08ca077c3a7022502fe0e387c50f7e07343de40ab81de2052042c113067602040558085201e02fa042c113015610340ec81cb039202120e5c33b1b360e0c2ef85b90395076608980ab0bbe0f9c08b833b00f616e42f581210706366c0e5c5a30c91044e055811100f602041dc83b71012072c3f381d90ffa19ac40181170552044c3ff88010f460c940f183bd0ff617ac6c9860f0fe21f041ac81ef0ee1078e08880810ffa19ac1b6880283b302040888632839704443b288050c1a0202089c1170ffe01ec23f87fb077a12043fc40bf908219ac41740ab817e020432080aa817f020405f81130ca619544144113907e197c41640bf881a072408b80bf0226204205fc11701021954412840d017e072623e84ae817f020432a80bf039225c440a41c98102195403d83bd101502fe32080bf010104460e580810222045c0ec4111822220b40888113102212040d587a682271d9441a807b004a00641de881b0bd6183c0f181c88223020433781cb0222112c0ec85890b72183c0f241118396044c0884121902620dc1de881c82270204337807b07720ed422587e102420dcc40f85ff0436261c3b2860f1b7220943f485eb104e0b44191881503e20ef440584810f4a044c2fc421b810207940ec41118396020433781d90fc21ee408881e583ca209408bc117085d079627887c3004a00643b281e31c6a1fa2088c373010219bc03d83b9076a261c3b2860f1b7220943f485eb104e0b4419188150bfa07c41de880b09021e9419581111a79045e2b1811683970f4404040ef877a2092045c831077a205a03dc08b02a601ec1c940bf8896179203dc1e50576072c300808b02a609dc03d8081081e103401280190bce12c4077847f04360ccc3118daf022e078c11c81a7055a02fc19b41a7834e1e8a197c1dd1012197c401421b8052077410d40ef865e07940e5808b02a609dc20683b309621ff43f4847f06c21e940778c08865f07940e5808b02a60064011810b08fe040a15dc2bb03960bb62f384350a090aee0458153072507963b281ca83b316a441f86771059072e04081cb07a2072c04581e503b202020f2c1cb03ca072c040866908f6072e13b8081100a0aec13b81cb10090af62848e748577183440342658c061874014833283970794040807b04ee022c10d81cb1012196c3fe421b876600a453688030b3a02da0e5c61d0c06054c20681ca83cb02041dc86750ce6079428488290c0618740148db083cb022c0a988d483b3054c20685091056180c30e85690052072e19985f10961022e03d83b30102072c04583b90a1a17bc1e8821a8117022c132821b0102009400c81e303ca0764339867507660af441441d981160994012801903ca078c0e5821b01020ecc41582bd0ad1022e03d8081076633d42918081039609dc03d821b0b22076404582650766145415d879e83b301ec1d980810396086c2c88cf504ca076c0ec84fd0cd220cc2a587da85770b0c19741cb84ca01ec01280190396414c08bc3b90766045a0eec2ed0cee198441741cb8102077410d82030396099415d85a98cda19bc41441dd84ca086c04083b30eca0af4012801903ba07922c8c0810be6369428440878ad2021c41445698cee19d441e4265843615a413242bd857a0cba2b4c07b076633d4040839b1bc91426284882f0cba20aa284c6750cc621120e5c21b010236bc0e542ed9082198c41441cb8f8e19dc3e140bf8bce18041d9833303be188c05f81cb190e0d343f986630fed099610d807b010214242b482ed04c915a61d983ab106a19a4419450987720ecc156900909f3209433a8832855b0bb4412866303be20da132c8350cde209210dc07b076615a41d5856909f209dc03d808107720ed43ff85090b22201c25687fd0ff6178415687c11b7236bc40088050cb620247d487df0b6a07c43f383270ede16cc3a281cd1b7e1f4c2b882bd1b1a0994727821a855b09dc3ff827709f2164440384ad0ff617843fe85690b6a1f9c0e582ad0b522012156c3b30ad209dc2c8880709f21ff42da87e70396321c284807b081e00942f3863f0c461fc41aa8239055a398413245b584ee01ec04085f3166618fc402861d0cb620222c8c277010218cc13b807b0766142467a854b0fa60204318856909f216443e082bd043e348471645918766321c59981cb0fcd142613b807b0102200c2c8880704ee142404045918ffa197c338880903be20122b4c27700f602041d985910ad2201a2c8c59109f209dc25687fd0ff609dc3ff81c1004a00642da88051b5e414a2dac5e104ee01ec040865b1012187431f85f30fce16a62d983268b2301ec1dc83b3076209dc03d8081100e0ecc2b4ccf50a4718c4669447b84ee0204045847b09fb0204421865d108e09dc045840f004a13f228ac07b07720ecc012801903c339240f044fd8466103c01285890c5208da23dc39d073632bc161879e85db0ee41d984fc8577) (ReplayFast.packedGroup 6 0xa6a07cc1cf01f111fe26e8d5c88f70e9c427447382520e74089445d91de029c42743b184b60ec4786436b840e0a44352834586d60dc437a86150689116e01981611d8a3ca222bc45d0a6a098c0288eaf0a1621a2225c3151b3236b221ac24f048e32ba207c24715f10f2e7658de283b7054c09981db1e4e31420edc3fd08ae37b420783cb03b60b52217c1651811104e3188e54881f115c099810685f715bc1c2863d05120b1418482fa881b005480d407b8bde01ea1f6cc4517fa3c9c57943d391623dd21e8c5ff07b50f0e173816701ed0ee606d819e876f125c25743b58a7a36c21d9c1bd03310ec600b8198833f017c0cf439f82b222521c9c25b0a760ab464a4383848208f4670437f9c2e00fa1bec31f0632063c26d43738b7a1144080436d968a394459b43658936071a1b0c49b04550d766bd8adc86ab2b741a9c6b11af50d462a0821a869b11142288e4686830e5c08941f183e21bf4394851a866b0aec667839b195d0cce0c888fe865f0c7c18c818f11210c9e31e8636864700340ea42ff8bfa17fc1e942f78252281a176cd2904da3f0a16ac0151f050b1e29d8d5a85770e5c73c42b586863c2200cc01909690ac600c896a855f006449d41238032048a14dc0191abd0a5600c8ef084cb00647a5422b8032383a0f9c01903e5086e00c8fa0841f00647ab41df8032353a0e3c0191ac1069e00c8412804f006401341a380323f020cfc73d1d9d066e7328236833314ec465414f8a7608e20a6c2d505ae19ea0a5c14b11d223cc14989028297052c473829511d9052e148829b11e9048647d8901077a23f208dc1990346067c0cd887c811b07ac4688e3b057e3a8c23a808c822305bc7c9849b0221045e01883c2822300640708047029a222c0cb822b023502e625c8181017103ee29585990d3103de07d800301ed040e18a83e30c9d03be00c8e6d1aca192a05fc03302b60282055c19312d9022e0ab8ec920d5021e1f683e105fe0f7a042cdfd198902061f9902880f708cc6c48ef8804b092c489401f872e334a00cc07b00320444158801e80470e0c8314019838e00641dc83b307610066011801f056a10840408087055e187430182c707060ee400c83b7004a0b6c6c98e5f05760d741078e4d0232372480f839f0fad009600f8023056a10840e38081055e180c30e82c7010e0e0c00f863f041e17c41a988d5069a02fc01f40238646071c040810303be0ccc00f840d01de0d446d78117010a02ac01280c7011612c423f8473081a008c0a784d30322086c66e832f034e1eb2045c4ad011500960128019081e22dc11b40ab838e077c0408351081a009417b85af02421e22042c1c703be02041a8808501de045c055847f095a0d82081cd95003e03340e381df06660064011830b060e0cd41a0808105da12b4077810306e6052c161847304ca226a176c1c703be02040778351022e022a0e3c32705da02041938603003e103c1dc81c70842021c1c183651cf90c9e00f8081064e0d5415a43278102009400c8351084615942b08daf0eca18841934351803e108419180ee869b0d4400f840f004a0db41a6433385b6188c19940bf83820d445de80be86e710341db8023076a053c0a584d708de086c66e816302b22f8a1b0c7af0f4a06943fe435588420aba199c6010bce0cca132c3550fe209943f2435d803e020404382e3074d0d461dc83b320110d3600f8019014e22da197c32f0f520d443f2432f86c20d343d5412181020ad400f901f095a04842b3811703be03ba090c01f203e0ad42f38081010a0d740908505011504861ce84a281170204042801f024202ac32f8663065e022a1b6c2ab04710d7e13682bd806e3c1a15ac1c701020ad415e4327817e00fa15ac081056a0abe1938845055e210210dc35f105e086c3dd435f86be1ee425e87b686bf1304262881e865f22941ae42c787720edc19742b389460a2c1878372838f108c15a81c683bb3ddc3a98e8c838f00a40ee81c7022107760ee808500521ffc1de87fb057604420eec029010a02041e88505057617bc27c83bd102a19d440c41c78bde1412042c423005202140e381dd058e04420eec0850ff2202c0ee880e838f1fe440588130cc60202042c80b010a071c1af83831a820db440682b306e70c141d1436d805214142f885e709150d7e042880b1026020432d8323101d071e0e3801e8567141404085e70ce2203a0e3c2b3038e007a042c08510210cbe16c85f30ba909961af87d083bb19d40404087810e0df200fc01f010209943ca40ef865e07743fe401f81de179c3ce87950102007c33a879284cb007c3c980ef0cee198c3cd82650f410c9e193865f0cb220aa193c37f10510b1e2f38504857717c428242af8cb219c4417401f855e03bc1dc802500320edc00f802301020b1c301861d07060aec4ce83270f360db433885d50bce1e72193c57101de187430183b9076e00a42c285d50f3217bc2f385f30f2e1e743c8873b0e960c9a1b6c07b06cb0c14251828b07450b1e3d08795010203bc32d83230f390abe3c682af01de0aec3d08daf01021e7432d8794855f1e341dc83b5055e36e422d42af8f1a0d94711840f07720ed416382af0b610cee1c285ac822304440428806843712fc41141e5892e086a01cc03903c90cde2088ddc83c7093c0f140fd806203f2098c6550261))))) (q (q (q (ReplayFast.packedGroup 6 0x2c42b4861d18b5042e08581351761069643f88ff034a227225fcb390da212fc5f0442f9622306c7a98c62868f0eac42a42d187ea019c756405d8b3214ac136841f072e09141768e59130a1b54369818102fe375c69986f10aa23f1409b8d51051a1e2c279805d0c221d2428e40f382c200cc136841f0b32091c30d89650dba1a44003857f0d5603cc168834680b7286460c8a1b00b6091c217809e8dbb1d6c3b0875f0d1e1b747dc8f8b013d1c96378800a8e43059412786311bd117fe02183858a7609642d68d8b037a3c4c1c285fe86f30de40198ac48dff14ec10781df02a10a362958f3083db0a340f6400b883e002a07cc24901f10df67de837c871f0b3c1c74207847a081a154c2cf0551054612c81508cbf1044645436b8062197a035c30900d507b60f6836a81f300cc07c40b98ae202e236cca6714ca0d1c609468180be015456346279b56191c31384ae886f146421b462b87ce1b621e1cca91d490de657989db13be16e458743238dee1a54346875f1a66107c3c5800b16ca190437f8680806b09241bc86950d221b2435583c312320c8c01a862a8e33093c05046ff82e625d237ec31b0a4a3f9a37ac4a313f119760c086f483c306f40f0425184a2197237ac17716950d8e1b182be8ddb39cc157898283bb16640ee465d9c961972372c5950af2190c66745318bc214c2199c33506651b1e0b783b082cf059c36346e1816204b2367c1771e3d1b1e173803701ee03cc1de800d00711af62808cd68d77056431b46b784a62172359c241048a323a357cced00be2f1a352cf6918511a667b48ca28d03279455a89e1068e2b2233ec49115b9002e699800a8cef18b47b8465197a20e4a30bcc9f095d17fe2ff8ef68c171a3c3198e048bf7150411581bd04ae3e740cd45ab9ac619422c8c16d0936182c367457d872e16ba2bdd02b02ee16420a4c53b003a01c411b8f1102910a5e2d68d8b038e0e1477141ad9cc606b2147c28f052e16ac6ea45318afe14c4205857d0af6185c27086ec8aff17ec2fe857e85d33fcc174467389ee1bea338cad5153a2acc35a8cdc8c1b183456d8177156919b604481990bde3be2335c24b20a919a612d853b1e65198619386608ccb37242aa46619c023bf232ccf5318d514f66c58ca487cb0e24469437d809614ec12d8659038e3abc7fb819a81cb03941be438f8436083c29e8db1023103960b6849b01ca11a43b68d7f1c023d9c6d3437d88d212541be8773129e069c3c3838f07ca063c18d8e928cbf00bc0168bee8c2b1854673465d9d3a3bd4712465980963c3412d853b038e3abc518460d83021832044c53b0111195e6c182cc8ca706fc119465198ae00fa31dcc57175518de6e483ab0c6e227c05388548c6f0eac6e488f085db1664176434780b6186a08ec77d068e0472319c243048e3382315c2e702ce03ca2abc2470aad16e6123805b0139164669a8b648a1b16e42e4850d0b21016e34a805b0d190e661cc85ae8c53090c734809e8a97362c1cac33b13110a761f085110a95081e1ca8207053918862a090031c2518767c2809e80b71b6c3af8d3300b5186e1238f8c87c73a8404f4215842a0f8a30acbbf19a2316c051c0a30d1a139a306c17b1559077629581dc8527086414982bc8bcb0eb42f28ea489870eb42f28e708017130c00546079b92215a1c1c05504120e0c4c844c38f16130c5b245ff86120a222fcc129022517de2de8c928be304a4441422d8252258a010ce47034d00560108014844f08b41138ee9034d17b664d82e7183d0dee191894480b7091c2cc852b04da107c48b80011aa21e2c6948b6512fe15ec0f788b900b60dec75f45e58d460f222f1c037048e3eb437b45158a2a36044d145d9883e35122e5d0371b3a40aa2e0c49102f6269a23fc1811b523cbc23f45bf9cd6191c31381a68b6b059465745b382ca335a224c4b502ca329a209c9c5089236ac209851a8b63057c6ff45af848616ba06fc43101bd16be7349000867339ac3238dab0671075e7618b9503ad13164e28911098a26fa0e6d05d039a16bc33a8663139d16be0e6905d135a196c4d445a988ce0f7a247c53b04b215b2162c33b0589104e3268647060e16e46da43fd848a104a1d9c3fd091d048e12c83b2802b005409142d388220b4a28ac66d0a29066e208819a80d70c4403541d98126076216bc5ff1f95002e04a800a81bf0b5c06f4329805218ea148c29106511406121850084ef17f413b4591809221a221bc59b0efd0f2604a83c880d70c6c0354123886e048c237456f96f204b467445698ace2f040bb8c5c8acf06040bd8b9c87c7019c27c83f707c638522b1c5631525148e335852282eb0f8c30281748ac7219c43890490cea21d21c3c387050d15864e289c30cae267a0bac1751ee60c82169c62b05a5152e08e80268a4719c433b89ae8a37259c28d89c70ce6268a28dc66d0cd619944d045158ca619ac4d24509871e03ba282c8d711c6236447044fd92b621244e38657134113e63038a5a839b41746c289c10cba267a027c859009e21440e686651361135e49089350cae24da25fc61b013d12d60c0816508fd12b635e86bb0d6234cc68e406d80ce01b224ec3971b41123e5f5824317d9111e1fe8c810486322207cc2e702ce03e21fec249047e32ba022c04507fa111a240cbd10896192c0ff41cf8936) (q (ReplayFast.packedGroup 6 0x29408e878108461cdc1ff8ad90d6a2c5208ec0a500de167c29a84230e6e0f9c0ad88891955029603780a50b3e14d43c084230e6e0ffc1d88aa0814b01bc1e7859f0a6a02c421187371fc60f9c1ff810d023a01ce29a81a70932167c32581ff0cbe0c5c18a8d5303f63ae403980a51d990476551819f152d01be1a8806e81d722b442d406f80de305c03780eb19de08a408e40eb80de33bc08e806f01d6083408e806f059e36a434d86b1071e35ec3688c64871f35ec62242cf81621b7453583b4841b00b403a80b101ae387417b40eb81d61aa45b740eb8b4600b429f406f81d630bc10680eb023a0b3c02a8ed500ea02c403781f0859f0834075811d00ea02c45c3806f03e21254700838f0cb2413c342885a841b03ac61780eb023a08345c382291a1d08363548d0f19961b4468c41f187d2340a075c35101d501be1f98d7900de3aa428f860508d21e0410780290b0a160426c876d06561e1c2ea8139090a17ac244415d87d21064018812910b624fc343868502fa1c14699870f07820efc69b89d707ae13cc0f841159aea00fa075c11d0062057407581150dee1a3469983610e95045603a809901620d5406b86990e462ffa075c11d02ba03ac08a41b387323372075c0eb0516026403a80b101ae06cc3918cfe836700c43a186f6822b0574058811506aa331208ac11d04520572075c0310dee1a446ec868d0e1e34cc1238055012a106415e8f7513ae09ac134811500620eb40a6870f048e0fa476982191cee3fbc17f80eb041a371a0aec11d00aa01d405884bf0516057459e84f9184e308416783f303220604794869f18661b0426e839d0366242c47f85fb00ee25041d58dc9125d13e608e84bf02ba2cf46a4803f05070124141415d823a12fc374873f09f20b3c637815d19b913e602a82cf1e521a6c3588d7b0da231e2167c2cf1afe0ed427c8a788e7f0a2c03a80b116f21cf606b87228dd304741f486e9084e2a0454183b51ea631ba374c42716fd1b4609481811b523cbc0d944bf823a12fc3688c030b461aa43c08b3a8da31b446628b5f00aa32fc1f9860505523ca434d86b11af6312a368c5a30da213443c08b768da3168c018853f88460f9c17b450d81b6055445f44bf823a12fc60186a9167912fe25f8427198912fe2d1842709a22dfa213c3e900620bda1dac737023214fc1da43d38a1a1cfa1aac5a3042a04b209ac1f5163904761a88135023a2c5c1aa813515950d5609a805f06c208ac246835515b60e0606d815502ee0f4a1aacf2906aa1a6a10ac3e7084504d610a813519e90a460688426826b047410a8381052204d43ac835119cd04d61a8805f01320dc4123808b026a30541b084be826b05841b0813486e32ff40fa8cb4852338b40688b6d167215041b0821b0da22d1c1dc8b6e842b047410a83710522308461783510d3300dc7908699048e0e941b08be28d33017c60084351d1114361f385c286e3047410a829106e2340c1a88de30d261b043468d3102c20d841158745091a091c0828c670d7231b21b8c21500be07d401b8f2106a20d846374291816204b41f38220800b13dc17383710522001210ac11d04290e061ff8220842b0bbc7278b3d1c9e15041b0822b043612341c0865d16b62d245bb8155083a08545be43818cba3dd434d86b11d562d321b3c1910c6d0a0e2a082571c52394c4bd850d1d61067e06d8155033d047608e82830e4602c404c83f30e790476141811d070233d446883f514c20264058822106ce3da4211875b0b021bdc7ce868d0d261b442b48d310d821a6425f8c148d3333bc77d81b118c90e0608e828307021ba43b08f6911a20fd421185811f3a1a6461486b517cd1a660ad8dd10d1a1bbc0f5845f0d3208fc5fa810518e231f420e84c88d331a6435a8c428dd3047414188d107ea3da437484230b023e7461386b517c91ba646883f5084616047ce815b1ba21a3437786950eaa3724818848d0b2a3da40f5845f007e0934374810518f231bc264c18109ba132235cc18103610e061fa8220850704741c08b0d023a0e04592811d07022b2c08e83810d7202c41f984070c0a100415483ab1b9206441418dc907561d2457b8adb048205dc0aa86368e93060448784dd16510a0e5748af103020a0a35cc11d154a0e061bb8b7106ee07ac22f88d107ea0e0459f8f69170210742118b8f0b0213747ce86b9169d0e061bb83ab11a20fd40588f69084616047ce819116fe37240c08381121d0a0e26e890e823b0a0c08e8b25080e1d223adccb517fa28bc3ad8c448ec33da44688cc70d6a31343adc7810b023e72225ccc50d6a312a141c11d0bf62a9208ec1eb08da019c27c80430f0200a408e4215895a06c208ec2150a820a0c08e8df483ff07fc22580ee8eb332cc6098247145e0d8462d4753996e2c3467780551bc21a346998ecf06c2317a3a5cc2712de2f923a4c36115ba2c740518b028e8b311c5ff8efb19790ec605383b08e871a346998da88e7f109439ec4230b46035a39bc49b034d1cae72b88988a2717bc2748512814f14d40d3859f09563f8c0538fa4834b09847bf411b823621dc0d288988e5307fc2258fa28e4f109421186f18b4a035a36ec313061e065c7c8447b85160aec23d41a5824a06ac0d246119b9233ba0b4c257037a385c1158169033515fe31b8b0c8a3b214c2108910826b) (ReplayFast.packedGroup 6 0x4ac0ef8c688257070437c86db14e6337410383970bda045e5b0834481db14ac2a7855307d61c542cb86130ef10046355801101ea06ec09586c2800b14ac1268b7b09ee358c21e843f0a9e154c78e80050b2e184c0dc8682801b003434887070d2a1b240768116800b093c0b0863902ce001421e812b0c5e124a1dcc16100661b3a0a7c643119104ee7548d790276086a047c08f029d0ec60398d10873f0eb41e4439980e633da030c423092a113c6aa83c51c8617bc03081a6871f0994680437587d2170a1acc467092e41421a4c423092a390c0d385950ced0bfe7238f9c85fb413c67742eb80e62c1a167c073164d0af60398b2a855718cc1af429184861a9a12fc59905420dd474841ff87f23a041e2848b090a004c2fb85e91b6a3914185850f08dd048604c812082230fe40884073800601cc17a812187f202c4088c3c70147035c212407380060fe42c1406f82ae2e32036c0a3195d000e036807300060264058873d00e6168c3c0406d80e6044403687810b3e33d2036c11100e601bc0368f69000602c479385690322035421a83e30d2a1a3437c8d3100da03541fb88cd10c604cc02084530f02241417e85870b0a0e9c3b28daf067e3c0c0848bc502ea054c06c848d072204fc1a18c4518a20ff4632411180de01cc0018111024105360588191074e0cd4395412180da035443182030f0216542cf87610a023382088c07300de000c08880b110c6080c1fb88cd026601047b484530f023c9c48282fd0b2a161c2c281910eca261c6d7833f074e10d47818109178a05d4800815301b212341c886950d1a0d0c36d8d3102860cd4152812103023122088c07300de03540364073800601cc2cf811119ea168c0a683510ea5044600181ff06c20d4408841ff80e6000c0a6825f03fd09de1f48b2484bf026405883d283ff000c2d180b10132035c2cf859506c210941f381ff006e3c8463a41ff8ae204bc225414d80e601bc00a80b100de167c1ff84531e4e390c8038d950bce1e1c71b401587fe04cc0208453200e264c3b28015021104be02f8419006e0eb404a82470dee3fbc33f82bd0d1a178427982690e1e053417f9019115610b46df8277010b1d1c6f786eb0c261cba039c12f19d202140d18003025e021429a809901620d9421480a5084615a41f380730a32163c1558d530e521682097c20d010a000c04c80b1084607fc7f1411d82ca2e32088ccff0d6a31a2042c08500060264011408586a20212086c1f11631021600180b106aa0d84211856907ce021430a8cea810b1134039c41900be3702001c0850346021408e8003010a167c011c0b10149000e042806f1cb601cc5b38b6f030227e42cf8365041a3f8c5a38a9f02b222fc0018022810b0434042812e821b0434039812f19ea044412f80b1032215a40378d7102de3e4c068823b02d2087c66982911bfa22540ac8c5e852315fc0ac8ad684bf311465a8caf02b201bc02384531ae205bc25b80d115e622fc06c8169021504be0398b70821b01cc0378e5b16e102167b7806e80e70d4403780850b3e01cc37386c680e702142cf807300ea02c408680d71336167c29a8291034d04360428fe316fe01cc12f865d0516128c0428031004736a434f8733083a02c40c8859f00de03a4229842307ce281c092812f0456123424b8499059e04343208d270996133c0d584dd08be121c59980231e0623dc47e88f90956241c1ac82ea859f14d42cf8fed11763af2148c65f0a322dfc20e8da90d3a1c4c1eb8b7884bf073c042410d8b3e14d412f858d0556354c28985a0810b043403980b105220b3c0c883491a1e01bc0b483ab01090d260588191052201bc0c0834919c205a40b78075043e332c63a8dfd073d0d266d4869b006201bc3828dd708a605bc7c9823b096e18b470b8dc90cca18ac1e042cf821a044603780b1022102160428075043e184472b88ea8523396c037410d96fe01cc08680b106c206445af818100ea02c406b847a821b2dfc2d182151b521a6c38285ab170d01ce0868073023b01bc2cf85350e6e1b1a086c07300de3e4c08683491ae210840688e5b01620d840c8829102ee01bc2298af9059e2c8c1ce811d02410b3e0bb819f16510a46058819115b62b4c5718181033f13741ce88fe821b01bc6b880d106c21e0421183e715ba01bc229816f1f2a12dc0868b16823b05a41d5410da0d6043434e8713115614646d68fa280e702c40378361032201cc0528595023a035c5518aab084a060426e851c823b02c40c8845307fe010409982fd0eca04241d382d5130e197419a8120814b083406b842880e7168c0e28aa480df01bc0d18073182e0294016819e814b01bc0d1807300de167c052820d15890296052807300de167c29a87370f02083456b815b16120ee4585407380de068c08e8073013201d4037859f0162108c21481ff87ce04b406b407380de167c3c0811d00ea10a40ff80b10522035c0398c20852301bc59e859f0a6a1004130822507e612046a941ff823a00c40cfc06f0a6a167c39b878108460f9c0cf40738b3e108c1f387810a6a02c4039810c833f167c29a82f710b63d4c6788c66823b04740d1806e823b067c08e806f0b3e14d439b81ff041b0ffc21141ff95921ad455f419f823a067c08e8aca833f01bc2cf83ff05222cf208ec06f0a6a086c037859f0a6a))) (q (ReplayFast.packedGroup 6 0x4367ae83e081f3001404c80b101f215d407940f9800a03e4029850f0a4a0c5432683f30dfa02c40cb83e108ce171c0038087007218140b08cef11ba333c14a826d0c7a34bc46d8c6481f300e408640f783ea2c2a06ec00507e6144406e40f38e461bc43c040dd80aa107c6f181f50d1a34cc6ea8ea504ce33147708d0f19ba072c6894087800a0fcc288803902c200cc21d808700aa04a432280f301f23494292820107c23f5c23380dd1afa045c6f181f703ea1a4468786ab1b92259407b90651989045e02a810c81f300141f98511010e03cc07c410d83ea33ba07cc00507e616a403a8605013202c4391878108a2035c01485d5056e0b0c7fa40f380ea00141f98605013202c42e785d10b761c8c3c080d7056e0b0c7238232810f00141f9841f010e07ac1f083df00a601c41dc8e931f3a07d456d40dd800a02c404c83f3084a108c2d280d7005218140b080dd08a20a5206ec8d10b9213b43238f9d2062129c254850518f1021e002847508ce0584074809901621c8c3c08451010e0b2c06e819101db05c408d40dd800a0fcc30287810052119c22882fe810f00143c0802900720fcc30282ff1bc6395c3468d3316ca112c65b4039889e00140438469011a0fcc04c80b11d020fbc009850f1d82387c1f98e8100a21e040ff85a5022100263c085a50b2a1c8c16482c3056e0fcc3028ff5046608c429484110a8636c41ac84af1c8e18b46ed8d9f05c637bc1f78e9b14e90016076800501ba017c1fc8009089e35541e383c515ce13c401c8b0081bb03b406e80051aaa0f1c07981f519ba092457440f3878e116c58e40ed81ba001402a812907f2355401f803503ea337206ec0610009023e1fc842280c70bbc21185a5163101861fc8060803706045c64005800a0e6400d82ef000a018c5864085888a359a031c063000a00cc04283e710b60bdc17e8684810b02140028cf519a6072c67c4085813202c43934063800a33a200dc073000a006c0318085011e05840198099016204446738e710d361a3c050824319a1023e13683ca810b006c031826d013202c408883cb000a03a436c826519e9018e00d800502c20264058808f00c604446764063897202143468062811f006c090800501621abc679845b0486335a042c09901621254700904f07ce108c014811102560192031c033013202c430d80a1047e018c088806584ca33ea031ccf31aaa329202bc6b91e5e3ca200dc00502c2333c02b801b1976330c66483c700be13740318afc8037001404c80b1003632cc65e83c701ae02e200dc05f0035015e24a81a71c02333c52b8005013202c408881e51976004465c81cb195d006e0748099016204441b84011864e3bf2002c005002232fc002801100be07d466280050776000c2e183e70846003613285a6800b00442518de30d1a34cc0198005001a017c6428f2103ea3dd40b98d3704ce0eec00180b1025a0f9c00d83e512e9006e7ba8173163a31bc54180d5042e010c032898d00350036058812d07ce0eec001809905de1c9c6838d031a0a072c66c400585de026405880050dc20f9c39340059bc61a4438386ab0d1a1c3c69986950df21b243aa86970776000c0b08033012a02c4096800d0832017c6428f211a6e09dc4a581d903ea0214593827104de001401f400d87ce378c34a875502c204346e4800d03ee1254211843b034e165425785290e3900366f186910d5637643468d33075a0584019809500ae01540948da900f2326c0e184f7049a003202bcde30d2a1b243aa86970776000c1d68b1515ce2c6c0fa8b7b09ee09341e48009087e07540764005800a28ea008c1610776000c6f1868d1a661a4c36080f30022037421d80f9022e099c34a86f90066059c6428f211eea05cc04782bd1a2a38b41078e430b86015c31f408f82c20994047839719b9023e6c58265194a31cc11f849b19ba0ad404740dd81e6378c34986c10d1a34cc1dd800302c2037407cc18103623dd468640dd82c207dc6f180330022045c135826904ce0eec00180f315161a343878d3302ce106402f8f211eea252c042817318ee126c7c881b901ba03e466e41b98d1a1c3c042826509b61354670845f08ca03e41ed82b10bae3b7a0b3c38f1a1103e634886ab0d2a1be436482e703da03e206ec53d1a29004608b826b04d20eec00180f31516378c34887070d1a1c3c69983ad02c200cc04a824702ce106402f83a51eea252c0b981b9077e07dc5bd83e709e613d400880858bfa0f42008c2470e1e0584019801101ba3444211849509aa165422f83db1b7e06ec04241b982ce091c1d283bb000603cc68881b902cd06ee296852f1f3506e621d8e430b8618b41f383bd084616542f141678776000c0798d0482570a2c01980990162029424a820f0b2a392c0d38db10a52390c3168df0822f03cc6f1868d1a660eec0018d371a0903ce1458de30d1a34cc7528d291ce215ec079823f025618ca079cde30d1a34cc5b2857b1ce234a4752828b0d2a1b6c08b812b1a0609b42cc901101e504ae1dd8003016214ec0958c9b03be30f2095c0e902560994633412b8a76077c1c280431629045e6f186950eaa34fc3468d3316ca05fc6a8857b1a5209b437c86db02c204ac53d8a7d19c2081c1cb82e7022d04ae6f1868d1a662d940bf857b1ce234a46a8826d0d2a0584074853b0426) (q (ReplayFast.packedGroup 6 0x27c0ab816503b6321a005c41d001201d400d824703023ee43aa86db0ebe016c036826d0b32000448b8c4100160a344bf85db0d1a07bc2708f9f04221b3427f406d98f60604039806d19da218c101820d0b2a1af2036c0730b66187202dc54700e60014036805b183501b61e38008803701d4037806d003501be00283c717f9006e0028c7b07d90026004801b0a5601c40378087083e05ac03d83ad18de02540c08da9171a1a6c0a9840b091a1e2203dc06f00e205ac043800918f6107c05880f90ace3a845c6401b803601bc63a816b00e303840438009083e00140388c01030216d45c6407180360014617806f000a2f94059808700aa01c40a28e0480e30014038824f010e00ac0598da90d361a3c04d80e1016e02c40a98bed142e126c6aa84b11812114422285491c8e3e746054071800a309c043805500f6021c00d8da90d361a3c0388ce080f70514371401b813202c403d8111020a01ec63d80870012107c002849b1c32054c00d8c26820b01ec1fc85a504aa066422780171d01037e622816b17f901ee082807b01bd03de2248cae81bf037c0b580e1011901ee08280df010e002420f8005016201ec6d481810d362e34347870501ee059404c849b01e61b7c1f48c0a81ef04140b580de80f7021c004841f020a33740b28dd10d1a34cc6ea826700f5037e1d6806f010e00ac02a8009083e001404a811b0b4a03dc66e8a3902ca37445c6810f04aa048c0cc868d02fe05f42788c3f036e07dc1248d2b0cf6081410580de81ef01540c08da91d122e3434d823b02a609e43828789082203da08dc0e100de312a082c0e100de041462285a50246043c12a866c820b0384043802b0012107c082809d007a1a341338d331bf201ec0c08cb480f7095403d4105810e00ac004841f020a026c3468d331baa099c08d8eb320cd046e11d807b8b4a14ec087807b01110416002810502d630241248bee820b038405b8153000a05ac5fe8a1d0b4a3b6452e40e180de021c004857101620a2c752869b0d1e041408b811b023a31ec0708e0512f2090c0908c86823b002404381051d4a1a6c347802b000a04746048243013904760048087022e0f0c43d803e8237001408d8be110f60f0c5ed411b98f6317a08bcea50c161a6a082c08700123a9434d868f00aa00ac4b28e05048633840048087020a046c08e8ea50d361a3c702823b0d421d7c14585710162084c08b812b088e0524287843705c904ae070828b02430134013cd8b037a0cec01381fd0511047604380091d4a1a6c3478e05048608ec4bc810500de18cc5198c3b022e16b462982d31e55045e752869b0d1e25e470283ad0d3a1c4c350875f0e0a0154015896504da107c04a811682373a9434d868f1c0a090c4bc83ad0d3a1c4c350875f0e0a0154015896504da0a2c20f8571000a025405883b30c66284c6c58385072a004c2878c0b022f0fa44eb8461064a22141478530820b021c0048ea50d361a3c1488cdc81f331ec0b58c5c81ef15ac2788215064901be04380f70306002420f806e81ef021c00480f70d1a34cc2ec40f78b623372076cd55007d02ce0028c26811b00146014087801202cc0438b23011a2bdc136859b036502360768087163e023458a85a50f01021e04380ed011a00145668ac7013202c407940ed816600140768ac91586112456840ed810e00240598099006e023458a852b016205ac3c0859516461c84338408781661ad404340dd98f62b32046c08d0167020c63d8b0c811b017c004841f000a00dc0468ac903020dbc78f408d806e3c84043c16b15b9020e0028aca80130b3c03980830012021c688841d02d61ad462c81810239021e0b5802b19e6318c4b7869b0d1e335c273815f208633ec2778cbb0a7608ec12485a50ada2dac64b408380e631ec004407184921a9a019cc7b17d100266188005800a00cc03983f300e204ec0048b21165e378c34986c1096a0baa004c0050106143c03983f30f0202c404c80330e46035c09d8511056e0b0c46280088107001403983f3006604ec0388053026901c6041807300aa378c3468d33000a021c3b981730166099c1f98d7900e2007475484250f020b0c484408780e6037403982291a21020e00280b101321cf4019c073006500e620f81811ce213346674033800a3da4019803f0072021c68b8039000a1e042ca80330106378c34a875502c23724126855516f61d9c316843b0812236c0828c76810f00142ba8de30d261b040b088d101d20264043800909da3e740b8814c810f344468d86b91999020e002808d19ee00e6002816111a20fd40f5806701d20264058846708da1c8c04380090b7613b47ce8191053a020c1ee85df01d900ce0398005006634e408b4033800a34e405888d107ea39ec001854a801300143c0859500661c8c06a88d10b8e00241f9810d08ce021c30280390b4e03dc136857d19b903de14a863d095e236c2468c4902ee1daa01cc033000a1c8c06a878111a214646f1868d0dde34cc34a875f07e6043422f841f1ce21b946678409099100ce0048de30d1a1bbc00283f3021a117c06e8087083e0264058803301e62c7c7b18b2c8067378c34b83ad02c20014019852b079212343c084af0b2a18b48198de8801300141f980dd0a2200e401980f70a1e171c00480f9000a045e2d3878081ef0014029806701ed) (ReplayFast.packedGroup 6 0xf4011808d0b4a022c132807300c6070419c80010cba02c40c883a1171502362d2808e8047099400d80730002008c5ae8181074e0cd466784dd0c8623fc80689a4804700040118b6880cf39c413680668047006c136841f0116000411e839700462e142cd8fe5130a2ddc7cb865c8047006c20f8397011608f41368181130a1654011408b807e02c404582250092023413180e31f260e1207bc1e5065503d66d883b71b6222ec30b40e388ae000a046c073011a022c02482250162095c6aa897b01c306f406f81e10a4224941188ff51cbd037e2e4854319a902d615480b387e61812046cc830115019e2cd8066811700040458b8680cf1a7c39986a10ebe107c32184dd0302288c51f404380ce114c0998d91008613ea045c073000202c405a853b04b236242d681bd021e0bea043c3e901d5020e32184dd134901ee09480f480df0cdc03784d280e3393c593406f893e18940d3406d84ae3292032cfab007d018e0008b7e80bf00045c540538b363a5a022ce470ca6175201ec0011711006e00080731711002e02a826d11bd00260008b70800b0fcc754400180020024132803d0036002c2b88001001200140588061008a05ac0298afb161e2b7c096803707ce3c840ca806280a702c400280010012002c2b8801b007a01140b5809900be0dd4029873d1981017e0008009007a018467a4053825a0f9c0ca81f0808b01845668c05008a306201ec03d0002002424a8bc50c5a1e240a9806100a6093c02f809b1ba200ac57f405f807a000400484950f12054c5e2862d00a6093c1268435001614ac34a868d0eaa017c21284230b2a0b242a684f103e618fc2f98e9b007d017e000800900c20f9c1f980ff209e3342029c00100120184005852b013202c404f86950d1a1d542a88595014a1e0421183e7209e15ba01ec0010012006c0058571000a018401e805317fa0dd45ff805b87e604ea029c001001201840058571000a02c460b8045825a15241f3813b184100f600080828037002c20f8001001202c4145826d0036091c01e804500c20c8c01b8378808b006c005800100121254013c2470f122f140a9862d003f027c6968c408037002c0008009000a006c566806102d62c3c2bd8ade8037045c005c07300163414058809900021cf4000800900360fcc2348ea90a2204342e484ed003e128421284230586335200fc4691ec236ca00dcd050017001400d801f0162002c2a48cf68017007c0138045001633da022c01f00563c840028c0702d6313a013c00500020024013804518f6038c5388a6f19f61254008c011034d01160308c1a804f007c00083750011007e0008b26803731ec618400b87d204bc123829280030bbc000800b006e0eec00180050036009c00f808d008a2fe4790823f0a762fa41d281df1855011600283b306bd007e013800b000a014c0228bff1ed2007a029c02700160eec0018005184a3da46158c3708923042022c0270036002c002804517e23da45f98bfb08922fb2022c027000a308400589790d1a34cc0138f6904da00147388335185a33742cd85ae804f000400583bb000604cc0208453004e13ec43188d1008716ec692402784ca005200dc01b0002002c1dd8003016217fa00dc0430002002c1dd8003016204cc1ff805a8003000421a8ccb0c6600061ff80270036002c022826d06be400434a868d0db634cc6a88b6500a636441018001053e166c68583ff1b22080c00083bb00063da416881810af631c2022cccb004e002c80086950eaa32bc74a8cce804f009c005801b006e0eec0018d051e423c9c63b402780160eec001801b1ed20b441dd80031a221ad463b401b80160eec0018037000a0ffc00d86051ed2009c61a8c07145630ac35a8be909361e048188e4b0b2a14a42a28db11be218b42574027883e002c00d88d10a323da400287810b2a009c13680330d4a1ad47388be70d423e743af8952806725a47e3828c804f001400fcc0101ee333a00dc00b006e00141ff801b04ba30145ff8f2100be2f7421a849b000a28448008e890d2a30043aa801e803700dc00280270556006a013c0370776000c0028c35145a28ac6128969048e3c841d2869517d230ac3aa84a1003f02141a484510561006e6118a1f144216e2005c3c7000a305c65b83ff00663644029801b001601d46a8869b0d421a3c6eb86db0ebe009c0228cf50846165400f823f04861bfc643401f9aa21a8436d826d003e0a82022c26d083e000412385991f3e310414681ef12fe0844365825e804f0ffc0198d9100a6006c6a8869b0d1e04cc16a80410016009c67a8fcf01f1009e03980b112f2009c648403387fe006c0058f2708a6401c2118203083e02c42ca8daf1c8632d42b48cdd04da090c7c4401b80e6002c002801b006631ec71d8045185628b45158da28067006c2a3807300160194679401b80e6002c002801b19e632ec67d8c1b1ed2091c676808b1e4e318a00dc0730016001463d82bf1856301c5168a2b186a3da41238455184a022c25080328017002c0378c7b000a060420e80df0922055c2568caf096a333a005c4b90012002c00d8005078e305a00dc18100e6107463d801b19ae05947938c63092212b481b8cfc803739c434d868f18f625e400d824319c2090c347897918f604cc02083ff00e602c4643805b9b16009c16282d48037)))) (q (q (ReplayFast.packedGroup 6 0x184004401b800201cc02d8b788023004401c801b004605bc00180471eda12342f2871b18f60a2c70b808a808f01540088453007205bc25b804700e6042c06c8ce3002205ac0398c770036056445f405580723ad400840398036008c0018039002201cc000816b171203dc5a6403980aa0042011c011004600e402ac00118f62dc201cc02300e600045c48003075a006c02a852b146e008c008800102d62d32011c01118f6396c65b80110302006c63086a31eda123472d80730046333200dc0390036004420e800300e6025463d8e5b02de05ac7c984531b8608ec57e8ad315e614ac1d68a371f322bd42ca87808073004463d801b083a000c0398001012a05ac01c8a9f15522a5c1d6852b0922102c39884eb155500e6008816b000231ec074841d0972000c039809501620ffc0998e2d0322264c06a836d08be2d645b18491075a14ac1e4840b0d461cc401c401b802231ec00d805f002205bc6e18b0c80bf017c008807302de370c593405f80060eb4008841d012a14ac2cc816f1f26114c11d8f9880af0bd467b4023873e000a008c05f0972000c2a380b100ae0eec008822501a6246c0c881811b920d1a008c01100ae017c25c80b10302018c66784dd00461dec1d38332804701cc02f802315fa015409484271332330c0aa80b5189d018e0c0806700ae017c01184b9000601cc05883a7066a1acc031808d0da216746e18aef0ce60baa033c05f074e008c25c80b103020cd40338ccf195e13740b188ff132a230a033c18100be018c26e84b9033e21944a38e1680c7060402f80230972000c03980b119ca09140b1808d00c6370c5974057810a015c008c3a70972000c03983350022333c65786430c6213744d28dab134500460c0841d00060044033827c811732640338c7e810b022c02f80d305ea071448d842b07ce0214039842e8117017c00180730a8e169c069808b1d4e0e62045c05f000601cc2a385a701a60bd4042c0b919f1004615d801080af017c03980b1010a370c1bb8153011632ec357805719f9022e17a805e810b017c01182f500e632ec58886d119f9018e0c0812916aa36a202fc05f00022d7c00dc01b0006166413680011ce23ec4350405f80e600045c480011716137401186430006165c0c0805f097201cc00080b1082602e416585bf074226944a4839b20be224c0948a9c80bf03540398001171202e402f402380022cf40318023044a300a011c063180600fc25c80230302021404582f501a6000c2a380b109ee0eac43788550356252482f884c810b02c44638dc30ef608ec0a98191010a022e17a8c16810b000c2a383bb0c6d018e01183971819008e0428073004608946aa808b00c630c2045c08b17f9018e01182251806033c011c2f5007e000c60b83ad00c6151c27b802301a602442958723075603e43408a3704a602b442e816d04962f7a07cc8c705820712048c0d3000613dc03985471822092c1d586b68047305c25c800300e6151c0588091180e09040c08023159e370c3bd815306cd0246601800304820242045c41d000601cc60d808b1811033e02480cf012103de24885e4819f000c039823b048a25ec6088bdf0922130a031cc0d00c60212048c0030b32024439286d280c7018c067803f04ae000c11282f517fa0eb40398c070a560124463897b15820b7c5ee40cf8006091420e84b900e602c40c0801117f2385c046c16d03221172045c24503020042042c0011679018e0008b3d05ea305c001824b00c602142958181075a13dc04580d301a22b0402a8dcd146e2ffc05a8bdc8117000c12580630e46308400184f70302373460180cf159502160e0800300e6151c0008b41180e0bd460d84f70756094c4ab406383021074039800100222d04039841d0302004425c80b105ea306c0118acf01a222f40c8884e8047000c039841d030200441048da91a921a8461286db1e161e02008c00304da04f2001c023011a034c0428003199a02c4011806300060234069808514ae0d94008808a81c7104429b85390ab240ea008c495065e03dc008408b80c60214011808d01a6333c1b28003016216fc662819111b902160018023011a03440428b27010a008c04680d100c62ca4132806716390216011808d01a6022c02a820901c61cd46a8826d07ce1a8421186db0109038e031802304ca096c29d8f930e6e000c63b8c310a1a3442001c0230006018a046c08b0382008c17a806304b614ec15680ad0ea208dc0b686511d61000e00185350b3e3fb41be40858b2a0cd415140638046018c1bb8b2500e6345c0458063011a1e042ca838280c7018c011808501c6393c57d40e3810a038c01180f91c9e0af207cc02301f2034459240f99a521a8436d826d01162c941ff842b19c216544be40e3810a008c7278b18810b0214046c0631995021601182f500e6345c045873503e233d2031c2ef164a008c03180d30dda05b421283e71cb630bc7a98c7480c7343c01180d30e4601cc0318d090172342a031c02305ea33d472d8063164a109c6174063819e008e0008023170d00f618f830d02721772011c03d0936008c2d281c50002018c0308e1902a62e2c5b48aa508fe2dfa031c03d0936008c14580010dea018c0ef80850cc1018e01185a50f0200045bc803d02d6008c2d281c500022a940008b7f16e2109c59e403d80e6) (q (ReplayFast.packedGroup 6 0x2692029c0530ab6086a029c0530846033c24a821b007215742af847114a9014e0678af9074e2ca4593839d0b7e014c58e40cf80922a9457c829b082e0f9c1fc8b0d019e354c11d90010d261b040d181cf15ba2ca481b8b1c819f13c478c849b1db502b61d78adc8093012457c80c50092043c35480ac809301b4063811500922c9421283e705ea2c347d58b27172201b2024c0cf0a76071c2528048819f071c12d82ad033500de01b802b161902ee25e81310e72137a05cc16302ca2d0a058c4f107dd02be057866f0cc624f2056c0ad00360442056c017022d029e19484ae812b0a1406684390245023e737838901e102260c68a6280cb08bc0604063850a379c060801d00d23fcc7e6819280bf35ec56f40578052017c04780630f02015c014842900ca108c1f3821d206a27f418883050446295c187831313da29a453b8a3d1da6055c642803f1e3214cc512406585160334251810c80c700a42bb805680bf017c16e82db1dde015a02fc0b7151a0c44182828b0052015c2bb82230ba60c4c2e3835708de40d418785cd0c9e0b6c02f82671502018c032830110be16b40ce823b00520c44187830506260b6c16c89fd13da2a1c52f802b0a5637846f789771cd101962cd8a9080c70c3c1458311060a00a402b85770446171c2e6864f05b60194031859910be16b454340658052171c18785cd0c9e017c2e9831300ae0d5c2378a81098a02ec2144063926624c42b9893680bf2a0418883050516015c70d82230626171c1ab8029206a0c3c4fe8a7713da108c1fc8a69190a28940b58a3d03260acc0bd814a80bb0fe4033404b85160f9c1fc81208007000c0258e2b002d000e00b805d0a72031c0d384a50726017400b800317a1017629d8049802e069c063825b055a08dc33481470159005e00b85350e6e005c29a821b002e167c701804901d2017c0318f0f034a13c417c8065012a03ac02e80cf016204a41a04065832203a4032816305ce225c04488790c1902267338335116501960c88caf0172042c66e8209025205540bd82a702260a644504063802e167c163405f814e005e00b806e809338bc0484017809209840698f5f034a169400b853b011208cc11b82730c463e9c2c88f7880930d94024800504b6231c031805f074e087c6fe83351229018e024800504b6231c2b8805f04ca0e9c03181d7066a019410f8dfd09ae02be4948655124d019629d84e5002e02bc25581c680bf06f402f406399ca08f4031405f8336071a024c25b118e01b200dc01b00be0bd4032816d007e393c2a385710092095c070406586fe017e02f82f500cd017e1dd83ad0382006c727852b0ae201b4002859903ba0194746843b07ce0fa43a7811900e2039c09d8fe90015006e202808b1cb6051404884f701a6393c09e801b00be1c8c82c4145975e019a09ece4f151201b209ac597008d0196032806680fb00bc02c83970d1201f2097c59f011d04b62cf80a4825717d41f8412384ea01ac3ae8d43018200741744001800218ea090c00105710476000900a823700045d2411780022ae2088c0011575043e0008ab0821b0004502410b80022e6a082c001173903ee0008ba281f300045cc40f780022e7a075c001172d039e0008ba081cb000450640cf80022e9a05cc001156502c60008ba8812b0004557409180022e4a046c00117a5022e0008bba810f00045da408580022f2a03dc001176d01ce0008bc080e300045e6406f80022f5a036c001156d019e0008bc280c700045d9405f80022af202ec0011759015e0008a0880ab16f420682f301cd013612b8f93050500b6016807a808f00045ec401f848e007a011c001166100460008bd4801700045e74009850200160008bb88007031c6bb4001800a01cc0008b890006002c0028001009a2da2001c00500120044001807300020f1c0308b831546355438d8b52801700045b8800585ea002c0028cd28017002c002805500460024001807301620bd472789dd01ca0bb4584400b8012015413680470005001602a804d0046000c00480550b3214ac24a80571d4a03ec005869d0a321904389800509a6117c4eb8cd880af393c581405580e6015c011807301623dbc02a805f00520394001801100e6017202fc003002201cc3c0805d9a0a0574618405580e601c2011c011000601cc011805516420bd40688377118e0ffc3bd8cf31ae234042158c73185633742ca906b070201b434d84091bae19aa02ac01119ba0bd401180090022000c0268b0b06ee0bb4673404d8012017400140238012008c136800300223374023c5991f863a92011c01107610026004802300223312004c009009a113c112891b008d0136004811900120bd4112804781a6000c2a383ab0046004430880b10322008c72b88548047002403980b1092a393c01182251236034c2688425007211ac2388e4303e63534129804712ea07a40c7838b0cad008e011804d0012393c24a8f6f15f2021c601404d80120bd465b40238046125400480730162246c06984d1084a00e423584711c8607cc6a68253008e25d41a58e41031d011e6938589046100e603781a68047295c00480730162039465f4009800200245af401b8b2e1bea004c01100022dfc00185470002125403082ef00360024552803107d203ac8278b3d0d0a1c0c7f58d63040600fc02682508013) (ReplayFast.packedGroup 6 0x42000c017000201bc006800918f600141aa8066800b003404c800902d6114c02b80a5000a010409983ff200e1d941d381070212054c06c82d5013e36bc307833f0d1a2f1472185bb1a6212340c8801511a205d430f858507220d0c0a180e6800b003404c8547001205ac2298c7b003e00dc06b809d0e46109434883e700ba37643a0867f000a039c0388047007e13c410c80fd0b96080c092800b203a390c10782f30c7d00060068247049a01bc002800918f60d5400040178ae200342a3800902d6114c63d801b002e18b45e28e43096e12340a980191c5a083406a85a6803314ac049803700321a340108073001e0412010c52b075a1bac20d800a8037093c0454017801a00240b58c7b002e1d5c34b900107c50066702801e802f14ac09a8550801b008c0198009004605ac7b781911f2608ec72d801718f6006c037800d00f6021c07c817b02d21aec657400d8046002400d806f18f6114c0b78019001205bc25b8d7101a23e4c72d8017203e3a2c026801f023a087c6fe88a7125e06a44914009801a007c00482f500460fe46aa8091007e04a401a808a801b0f1c004c0910012008400683ff0442014c1ff8221007601ba006c02100ce00342d183550852034c011400d80de003403380090042016c00f803b004615240428045003e15247a080f6808b246c022802280b71c8c3c080d30b46014e011806f0022011c0e5808a80430024033800d0042007c029872301ae02d4002800b01ce11cc0234053803e003402d8053004604a402b807101ca002c07e83b50d0e0d4c073405b803e01bc01d8053004500860048067001a008201dc01b002100861ff803b084638b42ca80d10046058404d868d1a62004400580471af6039c39b852903c6022a004c05700ce003400b802302c2012c024805b07fe00246e8805f0d1a18143c08d310dde038c7ce806100420232030c0570f020ffc30280e31f3a07ac22f800b083635ec08d84dd0c863cac24684c680bf005c052800d0016005c011816100b60034025806f0b2a005c0118dd10d261b0434a871707fe011c26e839d0c8606d433c81250c121224245843308de0c5c1d4864d1349016e00b8023003e03cc02940498b4a1e04024404b802e008c096804b082d003624a822b092a3804013800d07f6108c0148362801b019c00680231c9e12541158026801b1254115805b003e0834177800c80b701d401384070122014e6428070801f003c75b4049802e008c2d281c5003e0116038854900cd009e030802704ca0042013c06f003e006c011802700ce152402d8070804f01bc00d8023003e01141f383f300e200147c78495004e0242022c06f0036028a019c017002100866bd80fa803f01b40228033004212bc31684b102a6012455280e1164e2be4029801f164900ce02280330092123424d8add00be02b4552804500662c34029803702ae18cc050868d164e0eb40298fe90a562c92056c097161a0eb4070805300922a6c57d8caf15fa00dc0ab852b08363bcc38c4045804203c4070805300921504142822b06c22e443108e13092e10846938ee3023e164c18b8315060e0a1c293846f0b7636d4241403380a600cc06e8c7b008a294c0198abf01e22b240708ac11f9e1a34698810c808b00cc0248110806700cc0708049008a02b454d82411aaa2a62056c0e1048e09346aa8ae4808b03840298049154e2bec11f8d5515d900ce0788053009200cc5538b1f14a6323456f403394a6033c04980bf0d2a1a343aa8d310066017c33e8045004203845708ad3147604dc0588ad8808b036c6988093202a008407880e115ee2c8451d813701622c52019c15b0456123456e8e0b0eee3b5a010c0cf021e10ec2278b0d0226091c7f781170042033c2278037021e044c37b868d006601142298acf0a56045405641178042033c2278037021e044c37b868d1a62045c1ae4021819e113c01b810f02261bdc34680330126011407889e313ce2c8451d8451088a1234010411781d204561f3873708a2111402b803d1c8d044e067844f161a014c01b80330876044c13b83be8227014c2298acd019e043c38686970c663e340674033962e00cc02fc0f1163900ce0198045164d00ce067805308a61144222805707e600f40198acd1bc6391c34687371a62017a019c04901c21c8c06b83570a32033c2278b0d075a1e042ca80370836043c049843b0a56091c2ab896900663fbc6f784f50d2a1a34349826707d61d7c37581c90d82372c38a857902e61cb432184bb093a18d2088cc7b1529043e07880e115ee011457e841b00a62bec29580491536113c5868037075a043c76d8add13aa1a3421a80a0821f038452b89d9069a1cda086cd7b15950116022806c821716746de404580ae033c7d7828508a6114422283610456126438080451c6608ec1a1848d15ba27a456540f180922a9407080f1081e0d440708af901c2014c08583e70799042e078810b1c8639cc3168153003e2c9a085c43b1fde018458640f180a62c92032c21b0312019473740e180a6038459240eb819a350c00e827501823b9c0d340e1819e01b4066842507ce0fe407f8b0c80a70a5c01f8b0300da38c413280cf04922be41cb80531639033e0248aa480a7033c59384b90b7e0e9c59480530c862572029c0cf164e033c0298b29163a190c26e85bf074e))) (q (q (ReplayFast.packedGroup 6 0x18c0f38d0680c70a5c6fe405d8182026c04a861e80b730cc5c58f8f1a0d013618f830d009a177200fc045003e109202ac01b0149014e0fc833f0095014621081cc809b01d409c404b80ea014a024c0750095007e1ff801e808b013400f4043841201f201ec067012100ee0df80de805f00941f9802f008e02cc05b842301c63e74054815902ca01aa017c723004b00bc012800b006900960128070805f0094038805b004600941f4805902d601cc0ab902b03b23a1478c868d0d221784698870f1bb2409c07e802b065a049c2318a4107aa0f6420185fd03de1cec3a3874d0e3e1bcc2218179086204fa016c05508b100ae69885e1082a0ebc0a083d509c6186416b402580b60094023802c804b00ac042802504ca021a012c02b00b60094042821b0a5210a42ca8023190a0fa401a802302aa00c46ba8dc908820f0438587090eaa1ab42a68e3906d202a2012c02307d232140178023006210a4032821b0b2a01ac29482651aea01bc220802500d900be0448097009100ae02d802b005b00d464280228057008c1f480591e2e1a1c3588d7b012e01ca011c00500b9001e05784d6800b0bd400380050069004602380a2800f31ec00380570079001e1e3801f000a355417a8c7b000e004459e81291bfa008c278803f16f22e245c38059048207447ac8686802335540118517000e31ec1fc82f5078e007c6fe804b000a027c05084e91c8a14946b68f4d0612387c081809b16ae00640278b43002217c2003cc7b05ea0f1c00f8d551bfa001401184f1025e2e1c01f8b3d17160904017400598f6355400283c7003e37f403183c7003e00146fe803b00861a4435586950d9201c400283c7003e37f401184f1007e04a401d824d06f602a2002c3c7003e00ac01184f1000a31ec0538071010e05840948de30d223764355807f00f20f9c003802d08763a04028803f049a0112053cc7b000a018e05b803d87f2008c2838503078e108c01e87010256029a002cc7b01da008c1e3801f000a13c411f822d185e018c619400589e2142c2818507007e08b45128a290009018e6f08d69021500be094802f02150006031800080cb019400040c186ae0002004c0091bed02fe4ac8000817b089c00040bb835a000205ac387000102c6004833481030204000402580120092056c00905c902ae004834e8153002465740a58012333a051cb910001028664e8000813f404c000409da06a000204dcdcb0001025e0548000812b22bc0004093801222da048c0091c25023e7088000811b381c000408b81860002044c0091891021e0048cca810b0024662407b80123332039c009189501c60048c0280df0024626406d801230e2035c009168901a613f800080cf0a14000406180120e9a02fc009074501760048cb680b7002465f40538012088a026c0cb0001012e004821e809300245ae4047818e0002017c02f0daa1b5c36281d2808b1a5475d8690808700247cf8de317d501064a88000807700246fe8cca8073247c48e80bb125100d60048b5e804f3974000402387f2113c1e240198012169a00ac4fd002a199c32d86751365005600a86630cde274a00ac9af0caa26c2008c009149d003e24a8038801b106c32184dd1fa9002600080cd0ed2002400a800d0032343c68b801118ea000401380c9003e00ac01a800e80330004064801f004e033421283e700120054015801101fe33dc0118cef18be003e0ab800e802b000406687690032000401d8027019a356464e80410086005468b80010192007c01383e9092a40fc01c871116e5010e01d8001004e03346ac8cf50192007c2ca802b19ee33e4295872119a501066748d03000203343b180268077025400040278002031400080271c622e1a013c001019a009c21440358a520004066801104ea350c060801d00d23a3c11c4027804e00442d18035007601045b883ad171214ac20d8643169a137404b85c080831afc000403b804e2e2a01ac027006a2dfa01bc1711ce500d60008547004e168c066806b011200a40c584951c020c84000849500720334212801108f211c47218e7303e605c431f8d4305e240b2019c0ab000100861858f3e8037146c291801b0cde199c4d4401b8a4626ac33a89cc802f14542b04015800203243ba801e8023000401983f907e60f9c013801b00ae033400a800d002201ac064801f0012005c00c8595004218b41ad81f3055e126c39b816b08de367c31f84b10a5216dc2f385f302a60c8424382751a860cf48118f37059a0dac11d84411bd22dc2010c001019a002400b80110c9a00cc1fc83f307ce009c00d8595006a00dc0108b8916fe18c426e88a2806f000400d824f0192007c01583f907e6009c24d8737096614a40a98de90c62008201ac01b16d203fc66940338b160002013c0c50001008e000852901d5008600080c9003e341c67c87751715006e00080cd001a004400c85a31a32345c00b864d1a1e190c26e8872803306bc0004017811e000200ac00100d2061405e40118002033413d81870181003671880008017328400040098002168c0d740058e02355a000c001000a00440048c7b00910016002800d0132005c00a80d70012114c313816b03220e9c19a886510d6213c260800a802b002402083ff002a010c46840178012114c0138e43008204cc1ff90070eca36bc18140058096) (ReplayFast.packedGroup 5 0x8601080031a3100860528031003e00a40b580a51ba21a446ec868d0e1e1a5437c82470042114c0748c79151e4164683868b1fde3c6402c821901fa00fc278802b0406049480e8d1305c2390c0588a4d19c9008600f802902d6029422983f301021e04050846d0b2a02c467282450066374428086290d2a1a4c10182670db61b0404d80bb0042049403b848b1e3236d42f4802d1b9100ce01880a4805302940148737003e00bc019905900b500ce00180c10f02160400c4029805200c65c5802f80060eec00f80bf008e37f41d580490c0d00a66198c79003e32146e886910d56091c04c8031191a347c21d8029006e33fa014c247191a02846894023800e022a00dc009011d003618d831d06120c540348032801314246cb808c800f069c08f80088007007c00186030c020c64186800700be00342108562801b000c05986010b8a099402684530201000e0118003003600d40178153000e167c132849b1ba21a34377800d052e00bc00380230b2a167c001801b04ca00d424d801f0956054c6e886950db61a3437780290932125c01c8dfd01620a9201cc23b193e22ec01f823f001b0294039807b001a0212011c035005e12ac0a9801f000e001424d849900520994001801b0072008c27786930d8233e4677903718bd00e611d80ab007603d2017c02f000a00d424d800300363a8401c802f000e0014001801b008a30742298061016202b425b8565115101160178265000a33bc0178023073a137403088c28073007c001801b005e001c2cf8265006a16fc002849b02b633e46778023073a17e426e8fbf18c500be01780a9005e001c2cf8265006a16fc24d8003003633740308ce50162172c0418c58805f001c2cf82650b7e007c030803904ca001c2cf80a5005e01ec1cd814f010900e6003801f006a126c24c81510006006c2ca8dfd0a0100d6003802901c6069a00dc03517160e74003859f17122e2c13285bf16fe0184041400784ca018c0038423003611f46da85e914a9006e214804508460f9c030800300c6006c3c08064800f10a40228423060e03bc18580b100c2018c29d848f0e6e01240c9804f08fa1e0423b80251bfa001c4908039124d013e024804f00aa344c6fe892112521304474406380de01ac00f8781004a108c1f3806104ca0274058807100c6137429d81a70e6e01b2031ccdd0486018c0f34071816201bc035801f0f0200940308265000a33fc26e899f0b3633a468285cb039e31a2037c06b04ca0274058806f09ba2dfa037c06b003e1e040128061013a267c2cd8b890456073c036c4ab119e230a035c42307ce007c3c0809d00cb2e2c6728025015a)) (q (ReplayFast.packedGroup 3 0x3c2148423004a11c423c84771c8607cc0308051071a19241988315060e012c0a5839d133e068444640018022015c002801f00060d8403385410456086c24c8001001a018400d80090842010400580150eca014c003802300ba004c00e8d9901263352005c00b0a82086c00d822b0002108424c8003007a18fc05e85e706e5002e2a0821b00120104115849900ce0d84013823503f602d472f4005800a33e400f802d07e600940058099005e00a2005c02b004205ac00588ce805b00842128047005a05ac467402d884a011c015c02101723392014c0031a06000c00f81f1004a2e1c05f809d007e1654670823d0085) (ReplayFast.packedGroup 2 0x380010b7e002c00480050006018400781cd001a07cc741400d801a005c337866313a1003e00080030031003600b89ad0caa26aa005c001003e000c01280190f010026000800500060022003c0070002001400f800301420094004c59d0b36345a003c0030002001400c801f0142))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24682 : (runProg 6 (evenMask 217) (s24682,get4 s24682 0) p24682).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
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
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1366 := (m.upC 26 0 [27, 58] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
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
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2918 := (m.upC 56 0 [57, 24] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 49] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 49, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5910 := (m.poolC false [29] [24, 58] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [24, 58] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [24] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6011 := (m.poolC false [3, 46] [58] 0 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [24] 0 0 (by decide))
  have Z6027 := (m.poolC false [3, 63] [58] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6155 := (m.poolC false [6, 51] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [58] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 29] [24] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 29] [24] 1 0 (by decide))
  have Z6192 := (m.poolC false [9, 29] [58] 0 1 (by decide))
  have Z6193 := (m.poolC false [9, 33] [24] 0 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [58] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6197 := (m.poolC false [9, 34] [24] 0 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 54] [24] 1 0 (by decide))
  have Z6228 := (m.poolC false [9, 54] [58] 0 1 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6249 := (m.poolC false [12, 29] [24] 0 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6257 := (m.poolC false [12, 34] [24] 0 0 (by decide))
  have Z6275 := (m.poolC false [12, 46] [58] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6353 := (m.poolC false [17, 23] [24] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 29] [24] 0 0 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6517 := (m.poolC false [29, 51] [24] 0 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [58] 0 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6583 := (m.poolC false [34, 46] [58] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6589 := (m.poolC false [34, 53] [24] 0 0 (by decide))
  have Z6591 := (m.poolC false [34, 53] [58] 0 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6674 := (m.poolC false [46, 51] [24] 1 0 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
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
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 12, 29] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 29, 34] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 29] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h38 h52 h80 h85 h94 h102 h103 h104 h108 h110 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u44 := (R u108 Z2223 108)
  have u46 := (R u110 Z2329 110)
  have u112 := (R u110 (R u108 (R u104 Z2472 104) 108) 110)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s24682 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4536,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u91 Z982 91),(R Z6098 u128 128),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u37 Z1878 37),Z7233,(R u37 Z1878 37),(R u37 Z1878 37)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z167 u8 8),(R Z4945 u112 112),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u85 Z1188 85),(R (R Z6674 u52 52) u116 116),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2269 108),Z7503,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3339⟩,⟨⟨Z496,Z5262,Z496,Z496⟩,⟨(R u27 Z1372 27),(R Z6830 u94 94),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2567 u52 52),Z7789,(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3620⟩,⟨⟨(R u16 Z733 16),Z5616,(R u16 Z733 16),(R u16 Z733 16)⟩,⟨(R u91 Z1585 91),Z7028,(R u91 Z1585 91),(R u91 Z1585 91)⟩,Z2833,Z3876⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4644,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z1039 u116 116),Z6199,(R Z1039 u116 116),(R Z1039 u116 116)⟩,⟨(R u104 Z2056 104),(R (R Z7261 u52 52) u116 116),(R u104 Z2056 104),(R u104 Z2056 104)⟩,(R u121 Z3137 121)⟩,⟨⟨(R Z272 u38 38),Z5069,(R Z272 u38 38),(R Z272 u38 38)⟩,⟨(R Z1225 u8 8),Z6722,(R Z1225 u8 8),(R Z1225 u8 8)⟩,⟨(R u101 Z2317 101),(R (R Z7557 u52 52) u116 116),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3388⟩,⟨⟨(R u91 Z557 91),(R Z5366 u112 112),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u91 Z1393 91),Z6876,(R u91 Z1393 91),(R u91 Z1393 91)⟩,Z2639,Z3713⟩,⟨⟨(R u16 Z784 16),(R Z5735 u112 112),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1653 u80 80) u94 94),(R (R Z7064 u52 52) u116 116),(R (R Z1653 u80 80) u94 94),(R (R Z1653 u80 80) u94 94)⟩,Z2889,(R Z4048 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4720,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1108,(R Z6357 u94 94),Z1108,Z1108⟩,⟨(R (R Z2138 u44 44) u46 46),(R (R Z7316 u52 52) u116 116),(R (R Z2138 u44 44) u46 46),(R (R Z2138 u44 44) u46 46)⟩,Z3211⟩,⟨⟨(R (R Z350 u69 69) u103 103),Z5140,(R (R Z350 u69 69) u103 103),(R (R Z350 u69 69) u103 103)⟩,⟨Z1242,Z6752,Z1242,Z1242⟩,⟨Z2392,Z7657,Z2392,Z2392⟩,Z3472⟩,⟨⟨Z642,Z5425,Z642,Z642⟩,⟨(R u91 Z1430 91),Z6915,(R u91 Z1430 91),(R u91 Z1430 91)⟩,(R u101 (R u85 Z2742 85) 101),Z3776⟩,⟨⟨Z883,(R Z5847 u112 112),Z883,Z883⟩,⟨(R Z1735 u38 38),Z7132,(R Z1735 u38 38),(R Z1735 u38 38)⟩,(R u121 Z2935 121),Z4272⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4838 u8 8),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1137,(R (R (R Z6520 u52 52) u94 94) u116 116),Z1137,Z1137⟩,⟨Z2181,Z7359,Z2181,Z2181⟩,Z3273⟩,⟨⟨(R u65 Z437 65),Z5190,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1307,Z6777,Z1307,Z1307⟩,⟨(R u57 Z2490 57),(R (R (R Z7727 u52 52) u94 94) u116 116),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3564⟩,⟨⟨(R u16 Z682 16),(R Z5488 u112 112),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1512,Z6979,Z1512,Z1512⟩,Z2790,Z3825⟩,⟨⟨Z932,Z6009,Z932,Z932⟩,⟨(R Z1813 u103 103),Z7178,(R Z1813 u103 103),(R Z1813 u103 103)⟩,(R u57 Z2954 57),(R Z4396 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z4552,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1001,(R (R Z6154 u52 52) u116 116),Z1001,Z1001⟩,⟨(R u37 Z1885 37),(R Z7238 u94 94),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z3052⟩,⟨⟨Z189,(R Z4984 u112 112),Z189,Z189⟩,⟨Z1199,(R (R Z6691 u52 52) u116 116),Z1199,Z1199⟩,⟨(R (R u108 Z2274 108) u112 112),(R Z7513 u94 94),(R (R u108 Z2274 108) u112 112),(R (R u108 Z2274 108) u112 112)⟩,Z3353⟩,⟨⟨Z509,Z5267,Z509,Z509⟩,⟨(R u91 Z1380 91),Z6839,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2585,Z7794,Z2585,Z2585⟩,Z3637⟩,⟨⟨Z765,Z5659,Z765,Z765⟩,⟨(R u91 Z1592 91),(R (R Z7032 u52 52) u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,Z2841,Z3883⟩⟩,⟨⟨⟨Z35,(R Z4660 u112 112),Z35,Z35⟩,⟨(R u85 Z1072 85),(R (R Z6220 u52 52) u116 116),(R u85 Z1072 85),(R u85 Z1072 85)⟩,⟨(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),Z7284,(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2061 u102 102) u103 103) 104) u112 112)⟩,(R u121 Z3144 121)⟩,⟨⟨(R (R Z295 u69 69) u102 102),Z5091,(R (R Z295 u69 69) u102 102),(R (R Z295 u69 69) u102 102)⟩,⟨Z1229,Z6729,Z1229,Z1229⟩,⟨(R u110 Z2362 110),(R (R Z7562 u52 52) u116 116),(R u110 Z2362 110),(R u110 Z2362 110)⟩,Z3413⟩,⟨⟨(R u16 Z576 16),Z5372,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u27 Z1399 27),(R (R (R Z6880 u52 52) u116 116) u128 128),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2700,Z3721⟩,⟨⟨(R u16 Z793 16),Z5747,(R u16 Z793 16),(R u16 Z793 16)⟩,⟨(R (R Z1657 u80 80) u128 128),(R Z7084 u94 94),(R (R Z1657 u80 80) u128 128),(R (R Z1657 u80 80) u128 128)⟩,(R u57 Z2915 57),Z4140⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4736 u8 8),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1112,(R (R Z6385 u52 52) u116 116),Z1112,Z1112⟩,⟨(R u108 Z2147 108),Z7338,(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R Z3259 u128 128)⟩,⟨⟨Z385,Z5147,Z385,Z385⟩,⟨Z1246,Z6759,Z1246,Z1246⟩,⟨Z2404,Z7680,Z2404,Z2404⟩,Z3495⟩,⟨⟨Z660,Z5442,Z660,Z660⟩,⟨(R u85 Z1493 85),Z6923,(R u85 Z1493 85),(R u85 Z1493 85)⟩,Z2766,Z3787⟩,⟨⟨Z896,(R Z5851 u112 112),Z896,Z896⟩,⟨(R Z1761 u102 102),(R Z7136 u128 128),(R Z1761 u102 102),(R Z1761 u102 102)⟩,(R u121 Z2939 121),Z4304⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4857 u8 8),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1154,(R (R Z6554 u52 52) u116 116),Z1154,Z1154⟩,⟨(R u108 Z2201 108),(R (R Z7366 u52 52) u116 116),(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3277⟩,⟨⟨Z459,Z5197,Z459,Z459⟩,⟨Z1329,Z6801,Z1329,Z1329⟩,⟨(R u121 Z2516 121),(R (R Z7737 u52 52) u116 116),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3572⟩,⟨⟨Z702,Z5498,Z702,Z702⟩,⟨Z1518,(R (R (R Z6988 u52 52) u94 94) u116 116),Z1518,Z1518⟩,(R Z2800 u102 102),Z3839⟩,⟨⟨Z936,(R (R Z6013 u52 52) u116 116),Z936,Z936⟩,⟨Z1822,Z7186,Z1822,Z1822⟩,(R u121 Z2974 121),(R Z4444 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4584,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1013 u52 52),Z6188,(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1901 101),(R Z7246 u94 94),(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R u57 Z3106 57)⟩,⟨⟨Z193,(R Z5039 u112 112),Z193,Z193⟩,⟨Z1206,(R (R (R Z6698 u52 52) u116 116) u128 128),Z1206,Z1206⟩,⟨(R u37 Z2291 37),Z7526,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3375⟩,⟨⟨(R u27 Z518 27),(R Z5294 u112 112),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1384 91),Z6846,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R Z2590 u116 116),(R (R Z7844 u52 52) u116 116),(R Z2590 u116 116),(R Z2590 u116 116)⟩,Z3644⟩,⟨⟨(R Z772 u80 80),Z5696,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1603,(R Z7036 u128 128),Z1603,Z1603⟩,(R Z2856 u103 103),(R Z4000 u8 8)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4680,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u85 (R Z1089 u69 69) 85),Z6245,(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u57 Z2074 57),(R (R Z7288 u52 52) u116 116),(R u57 Z2074 57),(R u57 Z2074 57)⟩,Z3173⟩,⟨⟨Z300,Z5104,Z300,Z300⟩,⟨Z1234,Z6736,Z1234,Z1234⟩,⟨(R (R u110 (R Z2377 u102 102) 110) u112 112),(R Z7640 u94 94),(R (R u110 (R Z2377 u102 102) 110) u112 112),(R (R u110 (R Z2377 u102 102) 110) u112 112)⟩,Z3443⟩,⟨⟨(R u108 Z600 108),(R Z5398 u112 112),(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1422 91),(R (R Z6897 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,(R u37 Z2712 37),Z3752⟩,⟨⟨(R u16 (R Z801 u8 8) 16),Z5751,(R u16 (R Z801 u8 8) 16),(R u16 (R Z801 u8 8) 16)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z7092,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,(R u57 Z2925 57),Z4180⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4774 u8 8),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u85 Z1122 85),Z6390,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨(R u110 (R u108 Z2155 108) 110),(R Z7343 u94 94),(R u110 (R u108 Z2155 108) 110),(R u110 (R u108 Z2155 108) 110)⟩,Z3265⟩,⟨⟨(R u104 Z392 104),Z5168,(R u104 Z392 104),(R u104 Z392 104)⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z6763 u128 128),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2427,(R Z7688 u94 94),Z2427,Z2427⟩,Z3512⟩,⟨⟨(R Z670 u69 69),Z5454,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1503,Z6949,Z1503,Z1503⟩,(R Z2777 u38 38),Z3811⟩,⟨⟨Z905,Z5871,Z905,Z905⟩,⟨Z1773,Z7164,Z1773,Z1773⟩,(R u121 Z2943 121),Z4324⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4886 u8 8) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1168,Z6564,Z1168,Z1168⟩,⟨(R u108 Z2251 108),Z7389,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3281⟩,⟨⟨Z475,Z5216,Z475,Z475⟩,⟨Z1349,(R Z6805 u128 128),Z1349,Z1349⟩,⟨Z2541,Z7760,Z2541,Z2541⟩,Z3578⟩,⟨⟨(R (R Z718 u80 80) u94 94),Z5540,(R (R Z718 u80 80) u94 94),(R (R Z718 u80 80) u94 94)⟩,⟨Z1526,(R (R Z6997 u52 52) u116 116),Z1526,Z1526⟩,Z2806,Z3859⟩,⟨⟨(R u27 Z954 27),(R Z6027 u128 128),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1848,Z7206,Z1848,Z1848⟩,(R u121 Z2978 121),Z4472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4612,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1029,Z6193,Z1029,Z1029⟩,⟨(R u37 Z1971 37),Z7254,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u57 Z3123 57)⟩,⟨⟨Z247,Z5062,Z247,Z247⟩,⟨Z1216,Z6717,Z1216,Z1216⟩,⟨(R u110 (R u101 Z2310 101) 110),(R Z7530 u128 128),(R u110 (R u101 Z2310 101) 110),(R u110 (R u101 Z2310 101) 110)⟩,Z3382⟩,⟨⟨(R u91 Z548 91),Z5324,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u91 Z1389 91),Z6853,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2594,(R (R (R Z7850 u52 52) u116 116) u128 128),Z2594,Z2594⟩,Z3663⟩,⟨⟨(R u16 Z778 16),(R Z5718 u112 112),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1621,Z7056,Z1621,Z1621⟩,Z2863,(R Z4032 u8 8)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4700,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z6275,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨Z2112,Z7308,Z2112,Z2112⟩,(R Z3184 u46 46)⟩,⟨⟨(R Z324 u8 8),Z5124,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1238,Z6745,Z1238,Z1238⟩,⟨Z2382,Z7649,Z2382,Z2382⟩,Z3449⟩,⟨⟨(R Z612 u80 80),Z5414,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u91 Z1426 91),Z6907,(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R u101 Z2734 101),Z3758⟩,⟨⟨(R u1 Z840 1),(R Z5773 u112 112),(R u1 Z840 1),(R u1 Z840 1)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z7114 u52 52) u116 116),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,(R u121 Z2931 121),(R Z4228 u112 112)⟩⟩,⟨⟨⟨(R u1 Z92 1),(R Z4802 u8 8),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u85 Z1128 85),(R Z6498 u94 94),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u108 Z2159 108),(R Z7351 u94 94),(R u108 Z2159 108),(R u108 Z2159 108)⟩,Z3269⟩,⟨⟨Z406,(R Z5176 u112 112),Z406,Z406⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6770,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R (R Z2433 u103 103) u112 112),(R (R (R Z7701 u52 52) u94 94) u116 116),(R (R Z2433 u103 103) u112 112),(R (R Z2433 u103 103) u112 112)⟩,Z3548⟩,⟨⟨(R u16 Z674 16),Z5460,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1507,Z6972,Z1507,Z1507⟩,Z2781,Z3818⟩,⟨⟨Z920,Z5984,Z920,Z920⟩,⟨Z1789,(R (R (R Z7169 u52 52) u116 116) u128 128),Z1789,Z1789⟩,(R u57 Z2950 57),Z4356⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4908,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1180,(R (R Z6588 u52 52) u116 116),Z1180,Z1180⟩,⟨(R u108 Z2258 108),(R (R (R Z7394 u52 52) u116 116) u128 128),(R u108 Z2258 108),(R u108 Z2258 108)⟩,Z3289⟩,⟨⟨Z484,Z5247,Z484,Z484⟩,⟨(R Z1358 u94 94),(R (R Z6825 u52 52) u116 116),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R Z2562 u52 52),(R (R (R Z7765 u52 52) u116 116) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3603⟩,⟨⟨(R u16 Z727 16),Z5595,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u27 Z1570 27),(R (R Z7005 u52 52) u116 116),(R u27 Z1570 27),(R u27 Z1570 27)⟩,Z2827,Z3868⟩,⟨⟨(R u91 Z971 91),Z6062,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u108 (R u104 Z1855 104) 108),Z7213,(R u108 (R u104 Z1855 104) 108),(R u108 (R u104 Z1855 104) 108)⟩,(R u57 (R u27 Z3003 27) 57),Z4516⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4540,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z989,(R Z6126 u94 94),Z989,Z989⟩,⟨(R u37 Z1879 37),(R (R Z7234 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z178,Z4948,Z178,Z178⟩,⟨(R u85 Z1189 85),(R (R Z6676 u52 52) u116 116),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R (R u108 Z2270 108) u112 112),(R (R Z7508 u52 52) u116 116),(R (R u108 Z2270 108) u112 112),(R (R u108 Z2270 108) u112 112)⟩,Z3341⟩,⟨⟨Z506,Z5264,Z506,Z506⟩,⟨(R u27 Z1377 27),(R (R (R Z6835 u52 52) u94 94) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2573,(R (R Z7791 u52 52) u116 116),Z2573,Z2573⟩,Z3632⟩,⟨⟨Z739,Z5641,Z739,Z739⟩,⟨(R u91 Z1586 91),Z7029,(R u91 Z1586 91),(R u91 Z1586 91)⟩,Z2836,Z3879⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4648,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1040 u116 116),(R (R Z6217 u52 52) u116 116),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),Z7262,(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2058 u102 102) u103 103) 104) u112 112)⟩,(R u121 Z3138 121)⟩,⟨⟨Z284,Z5072,Z284,Z284⟩,⟨(R Z1226 u8 8),Z6726,(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨(R u101 Z2320 101),Z7558,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3390⟩,⟨⟨(R u91 Z558 91),Z5367,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1395 27),(R Z6877 u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R Z2641 u116 116),Z3715⟩,⟨⟨(R u16 Z787 16),(R Z5736 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1654 u94 94) u128 128),Z7066,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,(R u104 Z2895 104),Z4080⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4724,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1109,(R Z6358 u94 94),Z1109,Z1109⟩,⟨(R (R Z2140 u44 44) u46 46),Z7317,(R (R Z2140 u44 44) u46 46),(R (R Z2140 u44 44) u46 46)⟩,Z3219⟩,⟨⟨(R (R Z352 u69 69) u103 103),(R Z5141 u112 112),(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨Z1243,(R Z6753 u94 94),Z1243,Z1243⟩,⟨Z2398,Z7658,Z2398,Z2398⟩,Z3483⟩,⟨⟨Z643,Z5432,Z643,Z643⟩,⟨Z1447,(R Z6916 u128 128),Z1447,Z1447⟩,(R u101 (R u85 Z2745 85) 101),Z3780⟩,⟨⟨Z885,(R Z5848 u112 112),Z885,Z885⟩,⟨(R Z1737 u38 38),(R (R Z7133 u52 52) u116 116),(R Z1737 u38 38),(R Z1737 u38 38)⟩,(R u121 Z2936 121),(R Z4288 u112 112)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4849 u8 8),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1140,(R Z6525 u94 94),Z1140,Z1140⟩,⟨(R Z2193 u44 44),Z7360,(R Z2193 u44 44),(R Z2193 u44 44)⟩,Z3274⟩,⟨⟨(R u65 Z441 65),Z5191,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1318,(R Z6778 u128 128),Z1318,Z1318⟩,⟨(R u57 Z2493 57),(R (R (R Z7728 u52 52) u94 94) u116 116),(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3568⟩,⟨⟨(R u16 Z683 16),(R Z5491 u112 112),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1513,Z6980,Z1513,Z1513⟩,Z2792,Z3830⟩,⟨⟨Z933,Z6010,Z933,Z933⟩,⟨(R Z1814 u103 103),Z7183,(R Z1814 u103 103),(R Z1814 u103 103)⟩,(R u57 Z2955 57),Z4408⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R Z4564 u112 112),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1003,(R (R Z6155 u52 52) u116 116),Z1003,Z1003⟩,⟨(R (R u37 Z1888 37) u38 38),(R Z7239 u94 94),(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨Z190,(R Z5005 u112 112),Z190,Z190⟩,⟨Z1201,(R (R Z6693 u52 52) u116 116),Z1201,Z1201⟩,⟨(R (R u108 Z2275 108) u112 112),(R (R (R Z7518 u52 52) u94 94) u116 116),(R (R u108 Z2275 108) u112 112),(R (R u108 Z2275 108) u112 112)⟩,Z3359⟩,⟨⟨Z510,(R Z5270 u112 112),Z510,Z510⟩,⟨(R u91 Z1381 91),Z6843,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2586,(R Z7795 u128 128),Z2586,Z2586⟩,Z3639⟩,⟨⟨Z768,Z5660,Z768,Z768⟩,⟨(R u91 Z1596 91),(R (R (R Z7033 u52 52) u116 116) u128 128),(R u91 Z1596 91),(R u91 Z1596 91)⟩,Z2845,Z3891⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4664 u112 112),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u85 Z1073 85),Z6226,(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R (R u104 (R Z2063 u102 102) 104) u112 112),Z7285,(R (R u104 (R Z2063 u102 102) 104) u112 112),(R (R u104 (R Z2063 u102 102) 104) u112 112)⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z296 u69 69) u102 102),Z5092,(R (R Z296 u69 69) u102 102),(R (R Z296 u69 69) u102 102)⟩,⟨Z1230,(R Z6730 u128 128),Z1230,Z1230⟩,⟨(R u110 Z2365 110),(R (R (R Z7563 u52 52) u116 116) u128 128),(R u110 Z2365 110),(R u110 Z2365 110)⟩,Z3415⟩,⟨⟨(R u16 Z577 16),Z5381,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨(R u27 Z1400 27),Z6881,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R u37 Z2703 37),Z3722⟩,⟨⟨(R u16 Z796 16),Z5748,(R u16 Z796 16),(R u16 Z796 16)⟩,⟨(R (R (R Z1658 u80 80) u94 94) u128 128),Z7085,(R (R (R Z1658 u80 80) u94 94) u128 128),(R (R (R Z1658 u80 80) u94 94) u128 128)⟩,(R u57 Z2916 57),Z4144⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4741 u8 8),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1113,(R (R Z6386 u52 52) u116 116),Z1113,Z1113⟩,⟨(R u110 Z2148 110),(R (R Z7339 u52 52) u116 116),(R u110 Z2148 110),(R u110 Z2148 110)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u104 Z386 104),(R Z5150 u112 112),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨Z1247,(R (R Z6760 u52 52) u116 116),Z1247,Z1247⟩,⟨Z2406,(R (R Z7682 u52 52) u116 116),Z2406,Z2406⟩,Z3508⟩,⟨⟨(R Z665 u69 69),Z5443,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨(R Z1496 u94 94),Z6927,(R Z1496 u94 94),(R Z1496 u94 94)⟩,Z2771,Z3789⟩,⟨⟨Z898,(R Z5852 u112 112),Z898,Z898⟩,⟨Z1762,Z7140,Z1762,Z1762⟩,(R u121 Z2940 121),Z4308⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4858 u8 8),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1156,(R (R Z6556 u52 52) u116 116),Z1156,Z1156⟩,⟨(R u108 Z2203 108),Z7367,(R u108 Z2203 108),(R u108 Z2203 108)⟩,Z3278⟩,⟨⟨Z463,Z5202,Z463,Z463⟩,⟨Z1330,(R (R Z6802 u52 52) u116 116),Z1330,Z1330⟩,⟨(R u121 Z2519 121),Z7738,(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3574⟩,⟨⟨(R u110 Z704 110),Z5510,(R u110 Z704 110),(R u110 Z704 110)⟩,⟨Z1521,(R Z6989 u94 94),Z1521,Z1521⟩,(R Z2802 u102 102),Z3840⟩,⟨⟨(R u27 Z938 27),(R (R Z6014 u52 52) u116 116),(R u27 Z938 27),(R u27 Z938 27)⟩,⟨(R (R (R Z1843 u40 40) u44 44) u52 52),Z7203,(R (R (R Z1843 u40 40) u44 44) u52 52),(R (R (R Z1843 u40 40) u44 44) u52 52)⟩,(R u121 Z2975 121),Z4448⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4588,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1014 u52 52),(R Z6189 u94 94),(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7248,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R Z5041 u112 112),(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨Z1208,(R (R (R Z6700 u52 52) u116 116) u128 128),Z1208,Z1208⟩,⟨(R Z2299 u46 46),(R (R Z7527 u52 52) u116 116),(R Z2299 u46 46),(R Z2299 u46 46)⟩,Z3376⟩,⟨⟨(R u27 Z522 27),(R Z5297 u112 112),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1385 91),(R Z6847 u128 128),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R Z2591 u116 116),(R (R (R Z7845 u52 52) u116 116) u128 128),(R Z2591 u116 116),(R Z2591 u116 116)⟩,Z3645⟩,⟨⟨(R Z773 u80 80),Z5704,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1606,(R (R Z7049 u52 52) u116 116),Z1606,Z1606⟩,(R Z2858 u103 103),(R Z4008 u8 8)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4684,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z6249 u94 94),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u121 Z2093 121),(R (R (R Z7289 u52 52) u116 116) u128 128),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R Z3179 u46 46)⟩,⟨⟨(R Z321 u8 8),Z5116,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨Z1235,(R Z6737 u94 94),Z1235,Z1235⟩,⟨(R (R u110 (R Z2379 u102 102) 110) u112 112),Z7643,(R (R u110 (R Z2379 u102 102) 110) u112 112),(R (R u110 (R Z2379 u102 102) 110) u112 112)⟩,Z3445⟩,⟨⟨(R u108 Z606 108),(R Z5399 u112 112),(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R u91 Z1423 91),Z6898,(R u91 Z1423 91),(R u91 Z1423 91)⟩,(R u37 Z2714 37),Z3754⟩,⟨⟨(R u16 (R Z802 u8 8) 16),Z5752,(R u16 (R Z802 u8 8) 16),(R u16 (R Z802 u8 8) 16)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R Z7094 u128 128),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u57 Z2926 57),Z4188⟩⟩,⟨⟨⟨Z88,(R (R Z4777 u8 8) u112 112),Z88,Z88⟩,⟨(R u85 Z1124 85),Z6457,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u110 (R u108 Z2156 108) 110),(R Z7344 u94 94),(R u110 (R u108 Z2156 108) 110),(R u110 (R u108 Z2156 108) 110)⟩,Z3266⟩,⟨⟨(R u104 Z395 104),Z5171,(R u104 Z395 104),(R u104 Z395 104)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z6767,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R (R Z2429 u103 103) u112 112),(R (R (R Z7693 u52 52) u94 94) u116 116),(R (R Z2429 u103 103) u112 112),(R (R Z2429 u103 103) u112 112)⟩,Z3545⟩,⟨⟨Z671,Z5455,Z671,Z671⟩,⟨Z1504,Z6954,Z1504,Z1504⟩,(R Z2778 u38 38),Z3813⟩,⟨⟨Z906,Z5872,Z906,Z906⟩,⟨Z1786,Z7165,Z1786,Z1786⟩,(R u121 Z2944 121),Z4328⟩⟩,⟨⟨⟨Z139,(R (R Z4888 u8 8) u112 112),Z139,Z139⟩,⟨(R u85 Z1176 85),Z6583,(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2252 108),Z7390,(R u108 Z2252 108),(R u108 Z2252 108)⟩,Z3282⟩,⟨⟨Z480,Z5224,Z480,Z480⟩,⟨Z1353,Z6819,Z1353,Z1353⟩,⟨Z2547,Z7761,Z2547,Z2547⟩,Z3579⟩,⟨⟨Z724,Z5550,Z724,Z724⟩,⟨(R u27 Z1558 27),Z6998,(R u27 Z1558 27),(R u27 Z1558 27)⟩,Z2811,Z3861⟩,⟨⟨(R u91 Z964 91),Z6030,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u108 (R u104 Z1849 104) 108),Z7210,(R u108 (R u104 Z1849 104) 108),(R u108 (R u104 Z1849 104) 108)⟩,(R u121 Z2979 121),(R Z4488 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4616,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1036,Z6195,Z1036,Z1036⟩,⟨(R u37 Z1972 37),Z7255,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u57 Z3124 57)⟩,⟨⟨(R (R Z269 u8 8) u38 38),Z5065,(R (R Z269 u8 8) u38 38),(R (R Z269 u8 8) u38 38)⟩,⟨Z1219,Z6719,Z1219,Z1219⟩,⟨(R u110 (R u101 Z2311 101) 110),Z7534,(R u110 (R u101 Z2311 101) 110),(R u110 (R u101 Z2311 101) 110)⟩,Z3384⟩,⟨⟨(R u91 Z550 91),Z5326,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u91 Z1390 91),Z6854,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R Z2616 u52 52),(R (R (R Z7851 u52 52) u116 116) u128 128),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3670⟩,⟨⟨(R u16 Z780 16),(R Z5725 u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R u16 Z1622 16),(R Z7057 u94 94),(R u16 Z1622 16),(R u16 Z1622 16)⟩,Z2868,(R Z4036 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4704,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1095,(R (R Z6277 u52 52) u116 116),Z1095,Z1095⟩,⟨Z2117,(R Z7309 u94 94),Z2117,Z2117⟩,(R u110 Z3192 110)⟩,⟨⟨Z334,Z5135,Z334,Z334⟩,⟨Z1239,Z6746,Z1239,Z1239⟩,⟨Z2385,Z7650,Z2385,Z2385⟩,Z3469⟩,⟨⟨Z618,Z5415,Z618,Z618⟩,⟨(R u91 Z1427 91),Z6908,(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R u101 (R u85 Z2736 85) 101),Z3763⟩,⟨⟨(R Z852 u21 21),Z5778,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1712,(R (R (R Z7124 u52 52) u94 94) u116 116),Z1712,Z1712⟩,(R u121 Z2932 121),Z4252⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4803 u8 8),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u85 Z1131 85),(R Z6513 u94 94),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u110 Z2160 110),Z7353,(R u110 Z2160 110),(R u110 Z2160 110)⟩,Z3270⟩,⟨⟨(R u1 Z411 1),(R Z5177 u112 112),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6774,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R Z2434 u103 103),(R Z7702 u94 94),(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3550⟩,⟨⟨Z676,Z5461,Z676,Z676⟩,⟨Z1508,Z6973,Z1508,Z1508⟩,Z2783,Z3820⟩,⟨⟨Z924,Z5989,Z924,Z924⟩,⟨Z1791,Z7174,Z1791,Z1791⟩,(R u57 Z2951 57),Z4360⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4910,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨Z1182,Z6589,Z1182,Z1182⟩,⟨(R u108 Z2259 108),Z7395,(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3317⟩,⟨⟨Z485,Z5258,Z485,Z485⟩,⟨(R u27 Z1362 27),Z6826,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R Z2563 u52 52),Z7766,(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3604⟩,⟨⟨(R u16 Z728 16),(R Z5601 u112 112),(R u16 Z728 16),(R u16 Z728 16)⟩,⟨(R u27 Z1572 27),Z7006,(R u27 Z1572 27),(R u27 Z1572 27)⟩,Z2829,Z3873⟩,⟨⟨(R u91 Z977 91),Z6066,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u104 Z1857 104),(R Z7214 u128 128),(R u104 Z1857 104),(R u104 Z1857 104)⟩,(R u57 (R u27 Z3012 27) 57),Z4520⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4544,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,Z6130,Z992,Z992⟩,⟨(R u37 Z1880 37),Z7235,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z184,(R Z4959 u112 112),Z184,Z184⟩,⟨(R u85 Z1190 85),(R (R Z6689 u52 52) u116 116),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R (R u108 Z2271 108) u112 112),Z7509,(R (R u108 Z2271 108) u112 112),(R (R u108 Z2271 108) u112 112)⟩,Z3351⟩,⟨⟨Z507,Z5265,Z507,Z507⟩,⟨(R u91 Z1378 91),(R Z6836 u94 94),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2574,(R (R Z7792 u52 52) u116 116),Z2574,Z2574⟩,Z3633⟩,⟨⟨Z761,Z5649,Z761,Z761⟩,⟨(R u91 Z1590 91),(R Z7030 u128 128),(R u91 Z1590 91),(R u91 Z1590 91)⟩,Z2837,Z3880⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4652 u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z1041 u116 116),(R (R Z6218 u52 52) u116 116),(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),Z7263,(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112),(R (R u104 (R (R Z2059 u102 102) u103 103) 104) u112 112)⟩,(R u121 Z3142 121)⟩,⟨⟨Z285,Z5080,Z285,Z285⟩,⟨(R Z1227 u8 8),(R (R Z6727 u52 52) u116 116),(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u101 Z2322 101),Z7559,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3403⟩,⟨⟨Z565,Z5370,Z565,Z565⟩,⟨(R u27 Z1397 27),(R (R Z6878 u52 52) u116 116),(R u27 Z1397 27),(R u27 Z1397 27)⟩,(R Z2642 u116 116),Z3716⟩,⟨⟨(R u16 Z789 16),(R Z5737 u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨(R (R (R Z1655 u80 80) u94 94) u128 128),(R Z7067 u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128),(R (R (R Z1655 u80 80) u94 94) u128 128)⟩,(R u104 Z2901 104),(R Z4096 u112 112)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4728,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1110,Z6362,Z1110,Z1110⟩,⟨(R u110 (R u108 Z2144 108) 110),Z7333,(R u110 (R u108 Z2144 108) 110),(R u110 (R u108 Z2144 108) 110)⟩,Z3234⟩,⟨⟨Z382,Z5142,Z382,Z382⟩,⟨Z1244,Z6754,Z1244,Z1244⟩,⟨Z2401,(R (R Z7678 u52 52) u116 116),Z2401,Z2401⟩,Z3489⟩,⟨⟨Z647,(R Z5436 u112 112),Z647,Z647⟩,⟨(R Z1473 u21 21),Z6920,(R Z1473 u21 21),(R Z1473 u21 21)⟩,(R u101 (R u85 Z2746 85) 101),Z3784⟩,⟨⟨Z887,(R Z5849 u112 112),Z887,Z887⟩,⟨(R Z1759 u102 102),Z7134,(R Z1759 u102 102),(R Z1759 u102 102)⟩,(R u121 Z2937 121),Z4292⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4852 u8 8) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z1147 u94 94),Z6533,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2197 108),(R Z7361 u128 128),(R u108 Z2197 108),(R u108 Z2197 108)⟩,Z3275⟩,⟨⟨(R u65 Z450 65),Z5192,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1319,Z6794,Z1319,Z1319⟩,⟨(R u57 Z2497 57),(R (R (R (R Z7729 u52 52) u94 94) u116 116) u128 128),(R u57 Z2497 57),(R u57 Z2497 57)⟩,Z3569⟩,⟨⟨(R u16 Z685 16),Z5494,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1515,(R Z6981 u128 128),Z1515,Z1515⟩,Z2794,Z3833⟩,⟨⟨Z934,Z6011,Z934,Z934⟩,⟨(R Z1817 u103 103),(R (R Z7184 u52 52) u116 116),(R Z1817 u103 103),(R Z1817 u103 103)⟩,(R u57 Z2956 57),Z4424⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z4576,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1006,(R (R Z6156 u52 52) u116 116),Z1006,Z1006⟩,⟨(R u101 Z1898 101),(R (R (R Z7244 u52 52) u94 94) u116 116),(R u101 Z1898 101),(R u101 Z1898 101)⟩,(R u108 Z3094 108)⟩,⟨⟨Z191,Z5008,Z191,Z191⟩,⟨Z1202,(R (R Z6694 u52 52) u116 116),Z1202,Z1202⟩,⟨Z2276,(R Z7519 u94 94),Z2276,Z2276⟩,Z3372⟩,⟨⟨Z511,Z5276,Z511,Z511⟩,⟨(R u91 Z1382 91),(R (R Z6844 u52 52) u116 116),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2588 u116 116),(R Z7796 u128 128),(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3641⟩,⟨⟨Z770,Z5662,Z770,Z770⟩,⟨(R u91 Z1597 91),Z7034,(R u91 Z1597 91),(R u91 Z1597 91)⟩,(R Z2853 u103 103),(R Z3988 u8 8)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4668 u112 112),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u85 Z1077 85),Z6228,(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u57 Z2067 57),(R Z7286 u128 128),(R u57 Z2067 57),(R u57 Z2067 57)⟩,Z3158⟩,⟨⟨(R (R Z297 u69 69) u102 102),Z5093,(R (R Z297 u69 69) u102 102),(R (R Z297 u69 69) u102 102)⟩,⟨Z1231,Z6732,Z1231,Z1231⟩,⟨(R u110 Z2374 110),(R Z7633 u94 94),(R u110 Z2374 110),(R u110 Z2374 110)⟩,Z3417⟩,⟨⟨Z579,Z5393,Z579,Z579⟩,⟨(R u27 Z1402 27),(R Z6882 u128 128),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u37 Z2706 37),Z3741⟩,⟨⟨(R u16 (R Z798 u8 8) 16),Z5749,(R u16 (R Z798 u8 8) 16),(R u16 (R Z798 u8 8) 16)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z7090,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u57 Z2918 57),Z4148⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4745 u8 8),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1114,(R (R Z6387 u52 52) u116 116),Z1114,Z1114⟩,⟨(R u110 Z2150 110),Z7340,(R u110 Z2150 110),(R u110 Z2150 110)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u104 Z389 104),(R Z5158 u112 112),(R u104 Z389 104),(R u104 Z389 104)⟩,⟨Z1248,Z6761,Z1248,Z1248⟩,⟨Z2407,(R (R Z7683 u52 52) u116 116),Z2407,Z2407⟩,Z3509⟩,⟨⟨(R Z666 u69 69),(R Z5447 u112 112),(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1501,(R (R Z6928 u52 52) u116 116),Z1501,Z1501⟩,(R Z2774 u38 38),Z3792⟩,⟨⟨Z901,Z5869,Z901,Z901⟩,⟨(R Z1763 u102 102),(R (R Z7141 u52 52) u116 116),(R Z1763 u102 102),(R Z1763 u102 102)⟩,(R u121 Z2941 121),Z4312⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4867 u8 8),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1158,Z6558,Z1158,Z1158⟩,⟨(R u108 Z2205 108),(R Z7369 u128 128),(R u108 Z2205 108),(R u108 Z2205 108)⟩,Z3279⟩,⟨⟨Z469,Z5204,Z469,Z469⟩,⟨Z1331,Z6803,Z1331,Z1331⟩,⟨(R u121 Z2525 121),Z7739,(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3575⟩,⟨⟨(R u110 Z706 110),Z5521,(R u110 Z706 110),(R u110 Z706 110)⟩,⟨Z1524,Z6992,Z1524,Z1524⟩,(R Z2803 u102 102),Z3854⟩,⟨⟨(R u27 Z941 27),(R (R Z6016 u52 52) u116 116),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u104 Z1845 104),(R Z7204 u94 94),(R u104 Z1845 104),(R u104 Z1845 104)⟩,(R u121 Z2976 121),Z4464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4596 u112 112),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1018,(R Z6190 u94 94),Z1018,Z1018⟩,⟨(R u37 Z1969 37),Z7252,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u37 (R u1 Z207 1) 37),Z5057,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨Z1210,Z6714,Z1210,Z1210⟩,⟨(R u110 (R u101 Z2304 101) 110),Z7528,(R u110 (R u101 Z2304 101) 110),(R u110 (R u101 Z2304 101) 110)⟩,Z3378⟩,⟨⟨(R u27 Z531 27),Z5316,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1387 91),Z6851,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2592,Z7846,Z2592,Z2592⟩,Z3653⟩,⟨⟨(R Z774 u80 80),(R Z5710 u112 112),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1617,Z7050,Z1617,Z1617⟩,Z2859,(R (R Z4024 u8 8) u112 112)⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4688,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z6250 u94 94),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u121 Z2100 121),Z7290,(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R Z3181 u46 46)⟩,⟨⟨(R Z322 u8 8),(R Z5120 u112 112),(R Z322 u8 8),(R Z322 u8 8)⟩,⟨Z1236,Z6743,Z1236,Z1236⟩,⟨(R u110 (R Z2380 u102 102) 110),Z7647,(R u110 (R Z2380 u102 102) 110),(R u110 (R Z2380 u102 102) 110)⟩,Z3446⟩,⟨⟨(R u108 Z607 108),(R Z5401 u112 112),(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u91 Z1424 91),(R Z6900 u128 128),(R u91 Z1424 91),(R u91 Z1424 91)⟩,(R u101 Z2729 101),Z3756⟩,⟨⟨(R u16 (R Z803 u8 8) 16),Z5760,(R u16 (R Z803 u8 8) 16),(R u16 (R Z803 u8 8) 16)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z7108,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u57 Z2929 57),Z4212⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4778 u8 8),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u85 Z1125 85),(R (R Z6477 u52 52) u116 116),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u108 Z2157 108),(R (R (R Z7349 u52 52) u94 94) u116 116),(R u108 Z2157 108),(R u108 Z2157 108)⟩,Z3267⟩,⟨⟨(R u104 Z398 104),(R Z5172 u112 112),(R u104 Z398 104),(R u104 Z398 104)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z6768 u94 94),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R (R Z2430 u103 103) u112 112),(R Z7694 u94 94),(R (R Z2430 u103 103) u112 112),(R (R Z2430 u103 103) u112 112)⟩,Z3546⟩,⟨⟨(R u16 Z672 16),(R Z5457 u112 112),(R u16 Z672 16),(R u16 Z672 16)⟩,⟨Z1505,(R (R Z6955 u52 52) u116 116),Z1505,Z1505⟩,(R Z2779 u38 38),Z3816⟩,⟨⟨Z908,(R Z5910 u94 94),Z908,Z908⟩,⟨Z1787,(R (R Z7167 u52 52) u116 116),Z1787,Z1787⟩,(R u121 Z2945 121),Z4332⟩⟩,⟨⟨⟨Z141,(R Z4902 u8 8),Z141,Z141⟩,⟨(R u85 Z1177 85),(R (R Z6585 u52 52) u116 116),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2253 108),(R (R Z7392 u52 52) u116 116),(R u108 Z2253 108),(R u108 Z2253 108)⟩,Z3283⟩,⟨⟨Z481,Z5231,Z481,Z481⟩,⟨(R Z1355 u94 94),Z6820,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨Z2558,(R (R Z7763 u52 52) u116 116),Z2558,Z2558⟩,Z3593⟩,⟨⟨(R u16 Z725 16),(R Z5591 u112 112),(R u16 Z725 16),(R u16 Z725 16)⟩,⟨(R u27 Z1560 27),(R Z7000 u128 128),(R u27 Z1560 27),(R u27 Z1560 27)⟩,Z2813,Z3862⟩,⟨⟨(R u91 Z967 91),Z6046,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u104 Z1851 104),(R (R Z7211 u52 52) u116 116),(R u104 Z1851 104),(R u104 Z1851 104)⟩,(R u121 Z2980 121),Z4508⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4620,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1037 u116 116),Z6196,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1973 37),(R Z7256 u128 128),(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u121 Z3132 121)⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R Z5066 u112 112),(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R Z1222 u8 8),(R Z6720 u94 94),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z2313 101),(R (R Z7535 u52 52) u116 116),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3385⟩,⟨⟨(R u91 Z554 91),Z5364,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u91 Z1391 91),(R (R Z6874 u52 52) u116 116),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R Z2618 u52 52),Z3707⟩,⟨⟨(R u16 Z781 16),(R Z5732 u112 112),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u16 Z1626 16),Z7058,(R u16 Z1626 16),(R u16 Z1626 16)⟩,Z2874,(R Z4040 u8 8)⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4712,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1106,(R (R Z6278 u52 52) u116 116),Z1106,Z1106⟩,⟨Z2126,Z7311,Z2126,Z2126⟩,(R u110 Z3201 110)⟩,⟨⟨(R (R Z348 u69 69) u103 103),Z5138,(R (R Z348 u69 69) u103 103),(R (R Z348 u69 69) u103 103)⟩,⟨Z1240,(R Z6747 u128 128),Z1240,Z1240⟩,⟨Z2388,Z7655,Z2388,Z2388⟩,Z3470⟩,⟨⟨Z639,Z5417,Z639,Z639⟩,⟨(R u91 Z1428 91),(R (R Z6913 u52 52) u116 116),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R u101 Z2738 101),Z3774⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z5788,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1726,(R Z7125 u94 94),Z1726,Z1726⟩,(R u121 Z2933 121),Z4256⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z4807 u8 8),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1133,(R (R (R Z6517 u52 52) u94 94) u116 116),Z1133,Z1133⟩,⟨(R u110 Z2161 110),Z7357,(R u110 Z2161 110),(R u110 Z2161 110)⟩,Z3271⟩,⟨⟨(R u1 Z415 1),Z5179,(R u1 Z415 1),(R u1 Z415 1)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6775 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u16 Z2445 16),(R (R (R Z7723 u52 52) u94 94) u116 116),(R u16 Z2445 16),(R u16 Z2445 16)⟩,Z3551⟩,⟨⟨Z677,Z5463,Z677,Z677⟩,⟨Z1509,Z6977,Z1509,Z1509⟩,Z2786,Z3823⟩,⟨⟨Z930,Z5990,Z930,Z930⟩,⟨Z1799,Z7176,Z1799,Z1799⟩,(R u57 Z2952 57),Z4364⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z4914 u112 112),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1184,Z6591,Z1184,Z1184⟩,⟨(R u108 Z2263 108),(R Z7396 u128 128),(R u108 Z2263 108),(R u108 Z2263 108)⟩,Z3321⟩,⟨⟨Z486,Z5259,Z486,Z486⟩,⟨(R u27 Z1366 27),Z6827,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R Z2564 u52 52),(R Z7768 u128 128),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3613⟩,⟨⟨(R u16 Z729 16),Z5605,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R u91 Z1580 91),(R Z7008 u128 128),(R u91 Z1580 91),(R u91 Z1580 91)⟩,Z2830,Z3874⟩,⟨⟨(R u91 Z979 91),(R (R Z6086 u52 52) u116 116),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u108 Z1859 108),Z7228,(R u108 Z1859 108),(R u108 Z1859 108)⟩,(R u57 (R u27 Z3014 27) 57),(R Z4528 u112 112)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4548,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1000,(R (R Z6153 u52 52) u116 116),Z1000,Z1000⟩,⟨(R u37 Z1881 37),Z7236,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z186,(R Z4972 u112 112),Z186,Z186⟩,⟨Z1194,(R (R Z6690 u52 52) u116 116),Z1194,Z1194⟩,⟨(R (R u108 Z2272 108) u112 112),(R Z7512 u94 94),(R (R u108 Z2272 108) u112 112),(R (R u108 Z2272 108) u112 112)⟩,Z3352⟩,⟨⟨Z508,Z5266,Z508,Z508⟩,⟨(R u91 Z1379 91),(R Z6837 u94 94),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2584,(R (R (R Z7793 u52 52) u116 116) u128 128),Z2584,Z2584⟩,Z3635⟩,⟨⟨Z764,(R Z5656 u112 112),Z764,Z764⟩,⟨(R u91 Z1591 91),(R (R Z7031 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,Z2839,Z3881⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4656 u112 112),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u85 Z1070 85),(R (R Z6219 u52 52) u116 116),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u104 (R (R Z2060 u102 102) u103 103) 104),(R (R Z7283 u52 52) u116 116),(R u104 (R (R Z2060 u102 102) u103 103) 104),(R u104 (R (R Z2060 u102 102) u103 103) 104)⟩,(R u121 Z3143 121)⟩,⟨⟨Z287,Z5082,Z287,Z287⟩,⟨Z1228,Z6728,Z1228,Z1228⟩,⟨(R u110 Z2361 110),(R (R Z7561 u52 52) u116 116),(R u110 Z2361 110),(R u110 Z2361 110)⟩,Z3412⟩,⟨⟨(R u16 Z570 16),Z5371,(R u16 Z570 16),(R u16 Z570 16)⟩,⟨(R u27 Z1398 27),(R (R Z6879 u52 52) u116 116),(R u27 Z1398 27),(R u27 Z1398 27)⟩,(R Z2644 u116 116),Z3718⟩,⟨⟨(R u16 Z790 16),Z5741,(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R (R (R Z1656 u80 80) u94 94) u128 128),Z7083,(R (R (R Z1656 u80 80) u94 94) u128 128),(R (R (R Z1656 u80 80) u94 94) u128 128)⟩,(R (R Z2907 u116 116) u128 128),Z4116⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4732,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1111,Z6364,Z1111,Z1111⟩,⟨(R u108 Z2145 108),Z7334,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u104 Z383 104),Z5145,(R u104 Z383 104),(R u104 Z383 104)⟩,⟨Z1245,Z6755,Z1245,Z1245⟩,⟨Z2403,Z7679,Z2403,Z2403⟩,Z3491⟩,⟨⟨Z654,Z5440,Z654,Z654⟩,⟨(R u85 Z1487 85),Z6922,(R u85 Z1487 85),(R u85 Z1487 85)⟩,Z2753,Z3786⟩,⟨⟨Z894,(R Z5850 u112 112),Z894,Z894⟩,⟨(R Z1760 u102 102),Z7135,(R Z1760 u102 102),(R Z1760 u102 102)⟩,(R u121 Z2938 121),Z4300⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4856 u8 8),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1148,Z6535,Z1148,Z1148⟩,⟨(R u108 Z2198 108),Z7365,(R u108 Z2198 108),(R u108 Z2198 108)⟩,Z3276⟩,⟨⟨Z455,Z5194,Z455,Z455⟩,⟨Z1324,Z6797,Z1324,Z1324⟩,⟨Z2511,Z7736,Z2511,Z2511⟩,Z3570⟩,⟨⟨Z688,Z5496,Z688,Z688⟩,⟨Z1517,(R Z6982 u94 94),Z1517,Z1517⟩,Z2797,Z3835⟩,⟨⟨Z935,Z6012,Z935,Z935⟩,⟨Z1818,Z7185,Z1818,Z1818⟩,(R u121 Z2973 121),Z4428⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4580,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1011 u52 52),(R Z6166 u128 128),(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1899 101),(R Z7245 u94 94),(R u101 Z1899 101),(R u101 Z1899 101)⟩,(R (R Z3100 u116 116) u128 128)⟩,⟨⟨Z192,Z5020,Z192,Z192⟩,⟨Z1205,(R (R (R Z6697 u52 52) u116 116) u128 128),Z1205,Z1205⟩,⟨(R u37 Z2290 37),(R Z7520 u94 94),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3373⟩,⟨⟨(R u27 Z515 27),(R Z5292 u112 112),(R u27 Z515 27),(R u27 Z515 27)⟩,⟨(R u91 Z1383 91),Z6845,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R Z2589 u116 116),(R (R Z7843 u52 52) u116 116),(R Z2589 u116 116),(R Z2589 u116 116)⟩,Z3642⟩,⟨⟨(R Z771 u80 80),Z5671,(R Z771 u80 80),(R Z771 u80 80)⟩,⟨(R u91 Z1598 91),(R Z7035 u128 128),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z2855 u103 103),(R Z3992 u8 8)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4672 u112 112),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u85 Z1083 85),Z6237,(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u57 Z2070 57),(R (R Z7287 u52 52) u116 116),(R u57 Z2070 57),(R u57 Z2070 57)⟩,Z3167⟩,⟨⟨(R (R Z298 u69 69) u102 102),Z5099,(R (R Z298 u69 69) u102 102),(R (R Z298 u69 69) u102 102)⟩,⟨Z1232,Z6734,Z1232,Z1232⟩,⟨(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R (R Z7639 u52 52) u94 94) u116 116),(R (R u110 (R Z2376 u102 102) 110) u112 112),(R (R u110 (R Z2376 u102 102) 110) u112 112)⟩,Z3441⟩,⟨⟨(R u16 Z582 16),(R Z5397 u112 112),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R u91 Z1421 91),(R Z6883 u128 128),(R u91 Z1421 91),(R u91 Z1421 91)⟩,(R u37 Z2708 37),Z3750⟩,⟨⟨(R u16 (R Z799 u8 8) 16),Z5750,(R u16 (R Z799 u8 8) 16),(R u16 (R Z799 u8 8) 16)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z7091 u52 52) u116 116),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u57 Z2924 57),(R Z4164 u112 112)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4773 u8 8),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1115,(R (R Z6388 u52 52) u116 116),Z1115,Z1115⟩,⟨(R u110 (R u108 Z2154 108) 110),Z7341,(R u110 (R u108 Z2154 108) 110),(R u110 (R u108 Z2154 108) 110)⟩,Z3263⟩,⟨⟨Z391,(R Z5165 u112 112),Z391,Z391⟩,⟨Z1254,Z6762,Z1254,Z1254⟩,⟨Z2408,(R (R (R Z7684 u52 52) u116 116) u128 128),Z2408,Z2408⟩,Z3510⟩,⟨⟨(R Z669 u69 69),Z5451,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1502,Z6929,Z1502,Z1502⟩,(R Z2776 u38 38),Z3810⟩,⟨⟨Z904,Z5870,Z904,Z904⟩,⟨Z1765,(R (R Z7163 u52 52) u116 116),Z1765,Z1765⟩,(R u121 Z2942 121),Z4320⟩⟩,⟨⟨⟨(R u65 Z129 65),(R (R Z4883 u8 8) u112 112),(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1167,Z6562,Z1167,Z1167⟩,⟨Z2222,(R (R Z7388 u52 52) u116 116),Z2222,Z2222⟩,Z3280⟩,⟨⟨Z471,Z5211,Z471,Z471⟩,⟨Z1347,Z6804,Z1347,Z1347⟩,⟨(R u121 Z2529 121),(R (R Z7759 u52 52) u116 116),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3577⟩,⟨⟨(R u110 Z715 110),(R Z5535 u112 112),(R u110 Z715 110),(R u110 Z715 110)⟩,⟨Z1525,Z6996,Z1525,Z1525⟩,(R Z2804 u102 102),Z3858⟩,⟨⟨(R u27 Z945 27),(R Z6025 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u108 Z1846 108),Z7205,(R u108 Z1846 108),(R u108 Z1846 108)⟩,(R u121 Z2977 121),Z4468⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4608,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1027,(R Z6192 u94 94),Z1027,Z1027⟩,⟨(R u37 Z1970 37),(R (R Z7253 u52 52) u116 116),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z5060,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨Z1214,Z6715,Z1214,Z1214⟩,⟨(R u110 (R u101 Z2307 101) 110),Z7529,(R u110 (R u101 Z2307 101) 110),(R u110 (R u101 Z2307 101) 110)⟩,Z3380⟩,⟨⟨(R u91 Z544 91),(R Z5320 u112 112),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u91 Z1388 91),(R (R Z6852 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R Z2593 u116 116),(R (R Z7849 u52 52) u116 116),(R Z2593 u116 116),(R Z2593 u116 116)⟩,Z3661⟩,⟨⟨(R Z775 u80 80),Z5716,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u16 Z1620 16),Z7054,(R u16 Z1620 16),(R u16 Z1620 16)⟩,Z2861,(R Z4028 u8 8)⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4692,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z6257,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R u121 Z2106 121),(R Z7292 u128 128),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R Z3182 u46 46)⟩,⟨⟨(R Z323 u8 8),Z5123,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1237,(R (R Z6744 u52 52) u116 116),Z1237,Z1237⟩,⟨(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R Z7648 u52 52) u116 116),(R (R u110 (R Z2381 u102 102) 110) u112 112),(R (R u110 (R Z2381 u102 102) 110) u112 112)⟩,Z3447⟩,⟨⟨(R u108 Z611 108),(R Z5402 u112 112),(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u91 Z1425 91),Z6905,(R u91 Z1425 91),(R u91 Z1425 91)⟩,(R u101 Z2732 101),Z3757⟩,⟨⟨Z830,Z5767,Z830,Z830⟩,⟨(R u101 (R u65 Z1703 65) 101),Z7113,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,(R u121 Z2930 121),Z4224⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4793 u8 8),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u85 Z1127 85),(R (R Z6478 u52 52) u116 116),(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u108 Z2158 108),(R Z7350 u94 94),(R u108 Z2158 108),(R u108 Z2158 108)⟩,Z3268⟩,⟨⟨(R Z400 u80 80),(R Z5175 u112 112),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6769,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R (R Z2432 u103 103) u112 112),(R Z7695 u94 94),(R (R Z2432 u103 103) u112 112),(R (R Z2432 u103 103) u112 112)⟩,Z3547⟩,⟨⟨(R u16 Z673 16),Z5458,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1506,Z6956,Z1506,Z1506⟩,Z2780,Z3817⟩,⟨⟨Z909,Z5918,Z909,Z909⟩,⟨Z1788,(R (R Z7168 u52 52) u116 116),Z1788,Z1788⟩,Z2946,Z4348⟩⟩,⟨⟨⟨Z161,Z4904,Z161,Z161⟩,⟨(R u85 Z1178 85),(R (R Z6586 u52 52) u116 116),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u108 Z2257 108),(R (R Z7393 u52 52) u116 116),(R u108 Z2257 108),(R u108 Z2257 108)⟩,Z3284⟩,⟨⟨Z482,Z5236,Z482,Z482⟩,⟨(R Z1356 u94 94),Z6824,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨Z2560,(R (R Z7764 u52 52) u116 116),Z2560,Z2560⟩,Z3599⟩,⟨⟨(R u16 Z726 16),Z5594,(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R u27 Z1565 27),Z7004,(R u27 Z1565 27),(R u27 Z1565 27)⟩,Z2824,Z3866⟩,⟨⟨(R u91 Z970 91),(R Z6058 u94 94),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u108 Z1853 108),Z7212,(R u108 Z1853 108),(R u108 Z1853 108)⟩,(R u121 Z2981 121),Z4512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4624 u112 112),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z1038 u116 116),Z6197,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1974 37),Z7260,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u121 Z3136 121)⟩,⟨⟨(R (R Z271 u8 8) u38 38),Z5067,(R (R Z271 u8 8) u38 38),(R (R Z271 u8 8) u38 38)⟩,⟨(R Z1224 u8 8),Z6721,(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R u101 Z2316 101),Z7536,(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3386⟩,⟨⟨(R u91 Z555 91),Z5365,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u91 Z1392 91),Z6875,(R u91 Z1392 91),(R u91 Z1392 91)⟩,Z2632,Z3708⟩,⟨⟨(R u16 Z783 16),(R Z5734 u112 112),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1628,Z7059,Z1628,Z1628⟩,(R u104 Z2888 104),(R Z4044 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4716,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1107,Z6353,Z1107,Z1107⟩,⟨Z2137,Z7315,Z2137,Z2137⟩,(R (R Z3206 u94 94) u128 128)⟩,⟨⟨(R (R Z349 u69 69) u103 103),Z5139,(R (R Z349 u69 69) u103 103),(R (R Z349 u69 69) u103 103)⟩,⟨Z1241,Z6748,Z1241,Z1241⟩,⟨Z2389,(R (R Z7656 u52 52) u116 116),Z2389,Z2389⟩,Z3471⟩,⟨⟨Z640,(R Z5424 u112 112),Z640,Z640⟩,⟨(R u91 Z1429 91),Z6914,(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R u101 Z2740 101),Z3775⟩,⟨⟨(R u85 (R u65 Z875 65) 85),(R Z5819 u112 112),(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R Z1734 u38 38),Z7128,(R Z1734 u38 38),(R Z1734 u38 38)⟩,(R u121 Z2934 121),Z4264⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4827 u8 8),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1134,(R (R (R Z6518 u52 52) u94 94) u116 116),Z1134,Z1134⟩,⟨Z2170,(R (R Z7358 u52 52) u116 116),Z2170,Z2170⟩,Z3272⟩,⟨⟨Z429,Z5180,Z429,Z429⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6776,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R (R (R Z2456 u40 40) u44 44) u46 46),(R Z7724 u94 94),(R (R (R Z2456 u40 40) u44 44) u46 46),(R (R (R Z2456 u40 40) u44 44) u46 46)⟩,Z3563⟩,⟨⟨Z679,Z5472,Z679,Z679⟩,⟨Z1511,(R (R Z6978 u52 52) u116 116),Z1511,Z1511⟩,Z2788,Z3824⟩,⟨⟨Z931,Z5991,Z931,Z931⟩,⟨(R Z1812 u103 103),(R Z7177 u94 94),(R Z1812 u103 103),(R Z1812 u103 103)⟩,(R u57 Z2953 57),Z4380⟩⟩,⟨⟨⟨(R Z166 u8 8),(R Z4930 u112 112),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u85 Z1186 85),(R Z6598 u128 128),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2265 108),Z7502,(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3322⟩,⟨⟨Z491,(R Z5261 u112 112),Z491,Z491⟩,⟨(R u27 Z1368 27),(R Z6829 u94 94),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2565 u52 52),(R (R Z7787 u52 52) u116 116),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3615⟩,⟨⟨(R u16 Z732 16),Z5607,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u91 Z1584 91),(R (R Z7027 u52 52) u116 116),(R u91 Z1584 91),(R u91 Z1584 91)⟩,Z2831,Z3875⟩,⟨⟨(R u91 Z980 91),(R (R Z6088 u52 52) u116 116),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u108 (R u104 Z1862 104) 108),Z7229,(R u108 (R u104 Z1862 104) 108),(R u108 (R u104 Z1862 104) 108)⟩,(R u57 (R u27 Z3015 27) 57),Z4532⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24682 ok24682)
