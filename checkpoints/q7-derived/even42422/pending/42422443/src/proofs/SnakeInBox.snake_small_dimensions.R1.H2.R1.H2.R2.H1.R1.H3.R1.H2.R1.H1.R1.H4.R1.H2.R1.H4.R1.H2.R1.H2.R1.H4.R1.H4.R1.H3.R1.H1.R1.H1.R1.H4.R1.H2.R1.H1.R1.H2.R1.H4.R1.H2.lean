import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1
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
private def s27707 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 878294296514854936) (lf 57349) (lf 57349)) (node (lf 417811) (lf 1117024660258488360) (lf 417811) (lf 417811)) (node (lf 16711868629) (lf 8707745992987516633114) (lf 16711868629) (lf 16711868629)) (lf 8523849851)) (node (node (lf 10805715081) (lf 878300895061114926) (lf 10805715081) (lf 10805715081)) (node (lf 35738221977629) (lf 9150621013826612281444) (lf 35738221977629) (lf 35738221977629)) (node (lf 9298167940976408625308) (lf 8191201142220318539824) (lf 9298167940976408625308) (lf 9298167940976408625308)) (lf 70927023841377)) (node (node (lf 1286173) (lf 131956428505099) (lf 1286173) (lf 1286173)) (node (lf 9445602264933595480224) (lf 1153057306910392380) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 7449927719) (lf 990899676335702084) (lf 7449927719) (lf 7449927719)) (lf 3244321)) (node (node (lf 8264866511433774596240) (lf 7379400274593406222360) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 14832738501) (lf 8781442887394336833544) (lf 14832738501) (lf 14832738501)) (lf 140203773452463) (lf 3277149))) (node (node (node (lf 1105927) (lf 878297595318222876) (lf 1105927) (lf 1105927)) (node (lf 1564851) (lf 131956831207468) (lf 1564851) (lf 1564851)) (node (lf 16711753881) (lf 8781650062872800903194) (lf 16711753881) (lf 16711753881)) (lf 70926889558125)) (node (node (lf 5704687645) (lf 1116999922052169780) (lf 5704687645) (lf 5704687645)) (node (lf 139101174472885) (lf 98415418146824) (lf 139101174472885) (lf 139101174472885)) (node (lf 9371954918371161194654) (lf 9445624775231123537968) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304358904033)) (node (node (lf 12684894365) (lf 136355549569144) (lf 12684894365) (lf 12684894365)) (node (lf 125908377215173) (lf 990900781685899334) (lf 125908377215173) (lf 125908377215173)) (node (lf 8120999977) (lf 1071965570347958342) (lf 8120999977) (lf 8120999977)) (lf 3408183)) (node (node (lf 15503532199) (lf 1080981568514342936) (lf 15503532199) (lf 15503532199)) (node (lf 16040845519) (lf 9445615746041636225032) (lf 16040845519) (lf 16040845519)) (lf 2023669) (lf 3244397))) (node (node (node (lf 9740205152083657170950) (lf 900827138461597726) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 8120705081) (lf 9150539925943575281722) (lf 8120705081) (lf 8120705081)) (node (lf 14832853147) (lf 9445579730438756728864) (lf 14832853147) (lf 14832853147)) (lf 141304224719085)) (node (node (lf 14429708439) (lf 1026927930309902400) (lf 14429708439) (lf 14429708439)) (node (lf 8523341855) (lf 846773490995847216) (lf 8523341855) (lf 8523341855)) (node (lf 12987084341976450695200) (lf 882808886426894396) (lf 12987084341976450695200) (lf 12987084341976450695200)) (lf 9482770506746634698944)) (node (node (lf 14966595743) (lf 1116978479159509020) (lf 14966595743) (lf 14966595743)) (node (lf 44535120453701) (lf 1112518865097424988) (lf 44535120453701) (lf 44535120453701)) (node (lf 2056427) (lf 1062971565098647632) (lf 2056427) (lf 2056427)) (lf 3547567)) (node (node (lf 1433647) (lf 1080990364875931676) (lf 1433647) (lf 1433647)) (node (lf 14430134419) (lf 8707863076682223829000) (lf 14430134419) (lf 14430134419)) (lf 8121131109) (lf 3424633))) (node (node (node (lf 1671312) (lf 1035935127954047016) (lf 1671312) (lf 1671312)) (node (lf 94905178124558541550665754) (lf 9150611991234194735176) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 12839492374438441861148) (lf 1062937480238071840) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 2089087)) (node (node (lf 32437673631771) (lf 963886881576763476) (lf 32437673631771) (lf 32437673631771)) (node (lf 70922862567473) (lf 1062947930162167856) (lf 70922862567473) (lf 70922862567473)) (node (lf 1876069) (lf 1153024867290447932) (lf 1876069) (lf 1876069)) (lf 3227925)) (node (node (lf 10625756967207516209176) (lf 1116994971833925690) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 745551) (lf 6936696422425988169736) (lf 745551) (lf 745551)) (lf 1135039063399416036) (lf 3342667)) (node (node (lf 1369129474381430828) (lf 8265006128515753967656) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 134705007206597) (lf 7231916395095520575514) (lf 134705007206597) (lf 134705007206597)) (lf 16443416757) (lf 107212585435160)))) (node (node (node (node (lf 90119) (lf 954870333587488792) (lf 90119) (lf 90119)) (node (lf 1482805) (lf 837768490630152236) (lf 1482805) (lf 1482805)) (node (lf 15101255833) (lf 8117459189826991996954) (lf 15101255833) (lf 15101255833)) (lf 17114833147)) (node (node (lf 11879456905) (lf 1008913530592428078) (lf 11879456905) (lf 11879456905)) (node (lf 68723839311901) (lf 1135043461646352504) (lf 68723839311901) (lf 68723839311901)) (node (lf 69825498701903) (lf 7305793455477668479024) (lf 69825498701903) (lf 69825498701903)) (lf 70927023611969)) (node (node (lf 4093878299) (lf 1135030264486920288) (lf 4093878299) (lf 4093878299)) (node (lf 581699) (lf 107764152664132) (lf 581699) (lf 581699)) (node (lf 1108016365720846534) (lf 1153029265336959044) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3440943)) (node (node (lf 15369412777) (lf 810731499300421656) (lf 15369412777) (lf 15369412777)) (node (lf 1810637) (lf 846751502105542664) (lf 1810637) (lf 1810637)) (lf 9372022478413690945710) (lf 3211615))) (node (node (node (lf 1122439) (lf 954870333855924252) (lf 1122439) (lf 1122439)) (node (lf 1564823) (lf 7084387492795500675124) (lf 1564823) (lf 1564823)) (node (lf 1117015867253129368) (lf 792721500716531744) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 68727329366109)) (node (node (lf 10182981059645553131524) (lf 900827140340645946) (lf 10182981059645553131524) (lf 10182981059645553131524)) (node (lf 9298023808194401697948) (lf 806241101060374560) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 1843297) (lf 1071953475720052784) (lf 1843297) (lf 1843297)) (lf 141304224751841)) (node (node (lf 990895282853224602) (lf 1144050657881211000) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1630279) (lf 1071965574978715718) (lf 1630279) (lf 1630279)) (node (lf 1621361843396739112) (lf 8781641079862801956934) (lf 1621361843396739112) (lf 1621361843396739112)) (lf 3391803)) (node (node (lf 3288670217) (lf 1117024659184746520) (lf 3288670217) (lf 3288670217)) (node (lf 1513262256791076936) (lf 8707754990291166740488) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2007219) (lf 3211631))) (node (node (node (lf 92919001391241) (lf 1035935127282958366) (lf 92919001391241) (lf 92919001391241)) (node (lf 12953526453) (lf 1080980471687053376) (lf 12953526453) (lf 12953526453)) (node (lf 14698569883) (lf 8191237162221244547104) (lf 14698569883) (lf 14698569883)) (lf 141304224653501)) (node (node (lf 2214797321) (lf 1116999922857476160) (lf 2214797321) (lf 2214797321)) (node (lf 17114341567) (lf 882802288551682096) (lf 17114341567) (lf 17114341567)) (node (lf 17248821471) (lf 8781532987974186729532) (lf 17248821471) (lf 17248821471)) (lf 3416479)) (node (node (lf 8191210140627843104918) (lf 837756401773658142) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 44535120453641) (lf 1153057310131617900) (lf 44535120453641) (lf 44535120453641)) (node (lf 68726792478765) (lf 1153051255569743952) (lf 68726792478765) (lf 68726792478765)) (lf 3260741)) (node (node (lf 16040468655) (lf 9372080982320913285148) (lf 16040468655) (lf 16040468655)) (node (lf 6241820755) (lf 9445795890026731372552) (lf 6241820755) (lf 6241820755)) (lf 8389566549) (lf 3187075))) (node (node (node (lf 11745239175) (lf 1144021519011135528) (lf 11745239175) (lf 11745239175)) (node (lf 16845856923) (lf 1135039060915486792) (lf 16845856923) (lf 16845856923)) (node (lf 121510733455517) (lf 8707854082677108604960) (lf 121510733455517) (lf 121510733455517)) (lf 115457138711701987074490430)) (node (node (lf 85232590957988797898440714) (lf 131955624009812) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 96718788228421268288241712) (lf 1153019922709741616) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 130307497681093) (lf 8707863105269526151228) (lf 130307497681093) (lf 130307497681093)) (lf 3490073)) (node (node (lf 106113677910169) (lf 1008916277358231624) (lf 106113677910169) (lf 106113677910169)) (node (lf 12175328519692063621130) (lf 8117288043145546956808) (lf 12175328519692063621130) (lf 12175328519692063621130)) (lf 1135039063399366860) (lf 3260753)) (node (node (lf 97318524493969) (lf 8412616109902717845544) (lf 97318524493969) (lf 97318524493969)) (node (lf 52232641372183) (lf 8191147086930162090010) (lf 52232641372183) (lf 52232641372183)) (lf 974951) (lf 107214867136570)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1026927927625547800) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1098981675520925874) (lf 864793387331960876) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 16711950549) (lf 9445624763136495632410) (lf 16711950549) (lf 16711950549)) (lf 17114816747)) (node (node (lf 679955) (lf 878304193998700596) (lf 679955) (lf 679955)) (node (lf 95509714830349899516968988) (lf 806241099449761800) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 105784551419033653416149022) (lf 8707746005082144538672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 70926620958785)) (node (node (lf 6241394717) (lf 1117018065000661092) (lf 6241394717) (lf 6241394717)) (node (lf 1630403) (lf 1112510067393658948) (lf 1630403) (lf 1630403)) (node (lf 9076870067985174806694) (lf 9445723865418042146884) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3244337)) (node (node (lf 1867956) (lf 6862999526919656341528) (lf 1867956) (lf 1867956)) (node (lf 6376005711) (lf 8781496930589865377800) (lf 6376005711) (lf 6376005711)) (lf 1153054011731837104) (lf 3375457))) (node (node (node (lf 1368199) (lf 131954482839580) (lf 1368199) (lf 1368199)) (node (lf 2023575) (lf 1080969475765305396) (lf 2023575) (lf 2023575)) (node (lf 6241869907) (lf 8781442900588476366880) (lf 6241869907) (lf 6241869907)) (lf 114852675792889672121417788)) (node (node (lf 5838725143) (lf 1035935129162006586) (lf 5838725143) (lf 5838725143)) (node (lf 4362592315) (lf 87966299349024) (lf 4362592315) (lf 4362592315)) (node (lf 70925010329681) (lf 8781641067768174051376) (lf 70925010329681) (lf 70925010329681)) (lf 141304224555201)) (node (node (lf 52231030448159) (lf 837753103238774808) (lf 52231030448159) (lf 52231030448159)) (node (lf 98531217785703672605851654) (lf 122057803939920) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16040960235) (lf 9445732873716808532038) (lf 16040960235) (lf 16040960235)) (lf 3522875)) (node (node (lf 12416524425) (lf 1080956280014962716) (lf 12416524425) (lf 12416524425)) (node (lf 184724396580936) (lf 999873890375827464) (lf 184724396580936) (lf 184724396580936)) (lf 2056419) (lf 3482023))) (node (node (node (lf 900803498022609030) (lf 1135014319085289502) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12953526441) (lf 1080989267780206656) (lf 12953526441) (lf 12953526441)) (node (lf 53332555817045) (lf 891800692518862880) (lf 53332555817045) (lf 53332555817045)) (lf 139104664395965)) (node (node (lf 10805780631) (lf 963880284506996808) (lf 10805780631) (lf 10805780631)) (node (lf 12819226783) (lf 891809487940640816) (lf 12819226783) (lf 12819226783)) (node (lf 15101304993) (lf 8191246184813662093372) (lf 15101304993) (lf 15101304993)) (lf 3178761)) (node (node (lf 35736342749209) (lf 105562780467244) (lf 35736342749209) (lf 35736342749209)) (node (lf 4899512329) (lf 7231817306008113594376) (lf 4899512329) (lf 4899512329)) (node (lf 1639378441399517228) (lf 9445732885811436437596) (lf 1639378441399517228) (lf 1639378441399517228)) (lf 3211591)) (node (node (lf 16040452263) (lf 131951998894110) (lf 16040452263) (lf 16040452263)) (node (lf 7852433477) (lf 7305631313796454940698) (lf 7852433477) (lf 7852433477)) (lf 16712114405) (lf 3416479))) (node (node (node (lf 95668115996806) (lf 109964249595948) (lf 95668115996806) (lf 95668115996806)) (node (lf 35738222026797) (lf 1080987070233313366) (lf 35738222026797) (lf 35738222026797)) (node (lf 139103322218701) (lf 8781650066171335786528) (lf 139103322218701) (lf 139103322218701)) (lf 141304358887647)) (node (node (lf 102814874558611) (lf 1008923977362178134) (lf 102814874558611) (lf 102814874558611)) (node (lf 96718788228420168508112928) (lf 1112497972228702268) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 16443613413) (lf 9445795918614033694780) (lf 16443613413) (lf 16443613413)) (lf 3277083)) (node (node (lf 123708011454623) (lf 131956428898400) (lf 123708011454623) (lf 123708011454623)) (node (lf 1925325) (lf 9445453616455050592264) (lf 1925325) (lf 1925325)) (lf 13503516619794991923246) (lf 3375445)) (node (node (lf 106114751733905) (lf 1080987067146305576) (lf 106114751733905) (lf 106114751733905)) (node (lf 14967038163) (lf 7305757414586021543962) (lf 14967038163) (lf 14967038163)) (lf 2023655) (lf 126456924602470)))) (node (node (node (node (lf 13020315782) (lf 1116999920173121560) (lf 13020315782) (lf 13020315782)) (node (lf 1564857) (lf 131954280759340) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 1071941381092147226) (lf 16711852185) (lf 16711852185)) (lf 9372081034554964132026)) (node (node (lf 945853788618670227) (lf 1008913530995081268) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 103916399665309) (lf 1112496869227397128) (lf 103916399665309) (lf 103916399665309)) (node (lf 140202833862815) (lf 8117459201921619902512) (lf 140202833862815) (lf 140202833862815)) (lf 141304359002305)) (node (node (lf 10805813403) (lf 131956831969382) (lf 10805813403) (lf 10805813403)) (node (lf 55531042054213) (lf 1112519962998456388) (lf 55531042054213) (lf 55531042054213)) (node (lf 8121016393) (lf 9445795923012080205892) (lf 8121016393) (lf 8121016393)) (lf 3424565)) (node (node (lf 6912532515) (lf 9297996766251510611992) (lf 6912532515) (lf 6912532515)) (node (lf 7449862223) (lf 8117450172732132589576) (lf 7449862223) (lf 7449862223)) (lf 140753663525040) (lf 3539297))) (node (node (node (lf 40134926082057) (lf 878297595452440606) (lf 40134926082057) (lf 40134926082057)) (node (lf 3825639449) (lf 1144046258828066868) (lf 3825639449) (lf 3825639449)) (node (lf 8255135771) (lf 846764696245076000) (lf 8255135771) (lf 8255135771)) (lf 141304224768189)) (node (node (lf 14429659287) (lf 900827140743299136) (lf 14429659287) (lf 14429659287)) (node (lf 4228341807) (lf 1112511164489383968) (lf 4228341807) (lf 4228341807)) (node (lf 53332555735073) (lf 9445732861622180626480) (lf 53332555735073) (lf 53332555735073)) (lf 141303419248833)) (node (node (lf 10805829787) (lf 954848892573876252) (lf 10805829787) (lf 10805829787)) (node (lf 8486430125394151096454) (lf 130853897093200) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16040943843) (lf 999920069864292432) (lf 16040943843) (lf 16040943843)) (lf 3375425)) (node (node (lf 15704998062) (lf 1080969474154692636) (lf 15704998062) (lf 15704998062)) (node (lf 14430150867) (lf 8191345235418162102280) (lf 14430150867) (lf 14430150867)) (lf 1728691) (lf 3539315))) (node (node (node (lf 221195) (lf 900827139132686376) (lf 221195) (lf 221195)) (node (lf 16711622825) (lf 1144046259633373248) (lf 16711622825) (lf 16711622825)) (node (lf 68725718556701) (lf 8781541979780278698016) (lf 68725718556701) (lf 68725718556701)) (lf 9445872513900345000124)) (node (node (lf 12416458905) (lf 131954818703432) (lf 12416458905) (lf 12416458905)) (node (lf 35738356260913) (lf 98418102501424) (lf 35738356260913) (lf 35738356260913)) (node (lf 15504023779) (lf 990895278289190972) (lf 15504023779) (lf 15504023779)) (lf 3293449)) (node (node (lf 53330676293657) (lf 131953476108340) (lf 53330676293657) (lf 53330676293657)) (node (lf 13490512009) (lf 8191047997842755108872) (lf 13490512009) (lf 13490512009)) (lf 139104396091627) (lf 3195211)) (node (node (lf 35737416622125) (lf 1080987066475216926) (lf 35737416622125) (lf 35737416622125)) (node (lf 121510330785989) (lf 8707583863400931000346) (lf 121510330785989) (lf 121510330785989)) (lf 16980549845) (lf 3383707))) (node (node (node (lf 113261375897734) (lf 16106676268) (lf 113261375897734) (lf 113261375897734)) (node (lf 68723570860085) (lf 1080990369439334496) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265136760400524181660) (lf 7231970450385677025328) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 9445881518900173848766)) (node (node (lf 981871590655615122) (lf 1117010368419266646) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 141300197695649) (lf 135802303152188) (lf 141300197695649) (lf 141300197695649)) (node (lf 1892455) (lf 8191246189211708604484) (lf 1892455) (lf 1892455)) (lf 3490079)) (node (node (lf 123708011454621) (lf 138554572406908) (lf 123708011454621) (lf 123708011454621)) (node (lf 1794243) (lf 792708306576998408) (lf 1794243) (lf 1794243)) (lf 132507192058031) (lf 3490135)) (node (node (lf 864788446912512144) (lf 1080989266169593896) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 14430036119) (lf 7305793443383040573466) (lf 14430036119) (lf 14430036119)) (lf 17249018101) (lf 136352529252472))))) (node (node (node (node (node (lf 90117) (lf 878300893584719896) (lf 90117) (lf 90117)) (node (lf 1482931) (lf 1135039058768003112) (lf 1482931) (lf 1482931)) (node (lf 14430150809) (lf 8781532969282489057306) (lf 14430150809) (lf 14430150809)) (lf 8389615675)) (node (node (lf 11879456905) (lf 878304193596047406) (lf 11879456905) (lf 11879456905)) (node (lf 68723839311925) (lf 1117024664285020260) (lf 68723839311925) (lf 68723839311925)) (node (lf 1826911) (lf 8707709976285125509168) (lf 1826911) (lf 1826911)) (lf 70927023841345)) (node (node (lf 2214830107) (lf 131956428505155) (lf 2214830107) (lf 2214830107)) (node (lf 9445602264933327044768) (lf 891820483057057843) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 6912794663) (lf 999906875724660804) (lf 6912794663) (lf 6912794663)) (lf 3277089)) (node (node (lf 8265006124671624773776) (lf 8264843990133075312664) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 15906480325) (lf 9445525674049088651272) (lf 15906480325) (lf 15906480325)) (lf 9372026984762366017742) (lf 3293533))) (node (node (node (lf 1543577607) (lf 878300893853155356) (lf 1543577607) (lf 1543577607)) (node (lf 1466535) (lf 138554572242988) (lf 1466535) (lf 1466535)) (node (lf 1117015867253227720) (lf 6936768493214165762080) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 70926889492573)) (node (node (lf 10182836931263069306884) (lf 1135014320561684532) (lf 10182836931263069306884) (lf 10182836931263069306884)) (node (lf 139101174472861) (lf 135798813491208) (lf 139101174472861) (lf 139101174472861)) (node (lf 9371954918371161129118) (lf 990888681219424304) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304358904001)) (node (node (lf 14832378013) (lf 138554572824700) (lf 14832378013) (lf 14832378013)) (node (lf 954875284611965122) (lf 1112510067527876678) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 6778593321) (lf 1153030364848586822) (lf 6778593321) (lf 6778593321)) (lf 3424567)) (node (node (lf 11745419399) (lf 1080987066072563736) (lf 11745419399) (lf 11745419399)) (node (lf 1827023) (lf 891787498379329544) (lf 1827023) (lf 1827023)) (lf 2056437) (lf 3260781))) (node (node (node (lf 9740205152083657170948) (lf 954870333990141982) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 3825541145) (lf 1080987068354265146) (lf 3825541145) (lf 3825541145)) (node (lf 14967070931) (lf 7305793446681575456800) (lf 14967070931) (lf 14967070931)) (lf 141304224719069)) (node (node (lf 7895918115861830975622) (lf 1035935129564659776) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 12953575611) (lf 846775148047990832) (lf 12953575611) (lf 12953575611)) (node (lf 12987084341976450596896) (lf 8117450201319434911804) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 9482761497348356702400)) (node (node (lf 14966579355) (lf 1134992877669023772) (lf 14966579355) (lf 14966579355)) (node (lf 4899528773) (lf 1153057309057876060) (lf 4899528773) (lf 4899528773)) (node (lf 1941613) (lf 1071978764487606352) (lf 1941613) (lf 1941613)) (lf 3178821)) (node (node (lf 11142328850567662002214) (lf 1117024659453181980) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 14698569875) (lf 8781650052977196253192) (lf 14698569875) (lf 14698569875)) (lf 8121131093) (lf 3449251))) (node (node (node (lf 13691486352) (lf 131954482937896) (lf 13691486352) (lf 13691486352)) (node (lf 12819341499) (lf 1080990367828721736) (lf 12819341499) (lf 12819341499)) (node (lf 12839492372788973043740) (lf 1071944679627030560) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 70927023726687)) (node (node (lf 85231410240267290920763402) (lf 1008922877850550356) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 70922862567457) (lf 1112518862144634928) (lf 70922862567457) (lf 70922862567457)) (node (lf 59930162520133) (lf 8191345264005464424508) (lf 59930162520133) (lf 59930162520133)) (lf 3277077)) (node (node (lf 106113677910173) (lf 1135009370343440442) (lf 106113677910173) (lf 106113677910173)) (node (lf 876623) (lf 7231844327605877866504) (lf 876623) (lf 876623)) (lf 1080994218402152652) (lf 3178833)) (node (node (lf 1369129474381430824) (lf 1080969474959999016) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 1098999269653364932) (lf 7305703371390492999706) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 9298276040562678857908) (lf 107212853870620)))) (node (node (node (node (lf 155655) (lf 1008889885857349643) (lf 155655) (lf 155655)) (node (lf 11363716799950966136882) (lf 864790088797028396) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 16711868617) (lf 8191246166121964421146) (lf 16711868617) (lf 16711868617)) (lf 16980599019)) (node (node (lf 11879587985) (lf 131954482987054) (lf 11879587985) (lf 11879587985)) (node (lf 68723570810925) (lf 1144050660901109880) (lf 68723570810925) (lf 68723570810925)) (node (lf 69825498701855) (lf 882802289357127728) (lf 69825498701855) (lf 69825498701855)) (lf 70926889590881)) (node (node (lf 6241361947) (lf 1144037463741677664) (lf 6241361947) (lf 6241361947)) (node (lf 680003) (lf 135802840023108) (lf 680003) (lf 680003)) (node (lf 1108016365720846502) (lf 8191345268403510935620) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3457327)) (node (node (lf 1474728) (lf 837753097467297816) (lf 1474728) (lf 1474728)) (node (lf 1941709) (lf 8117414143935113560072) (lf 1941709) (lf 1941709)) (lf 141303419363565) (lf 3277151))) (node (node (node (lf 10134560903) (lf 1008913529384468508) (lf 10134560903) (lf 10134560903)) (node (lf 2023615) (lf 8264979113515059462196) (lf 2023615) (lf 2023615)) (node (lf 1117015867118911640) (lf 8117360113933724549152) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 68726792364093)) (node (node (lf 10182981059645553180676) (lf 954870335869190202) (lf 10182981059645553180676) (lf 10182981059645553180676)) (node (lf 1135012671898730652) (lf 891800691847618592) (lf 1135012671898730652) (lf 1135012671898730652)) (node (lf 53332690051153) (lf 1153018270220681264) (lf 53332690051153) (lf 53332690051153)) (lf 141304224751809)) (node (node (lf 1302559) (lf 1144052856904466556) (lf 1302559) (lf 1302559)) (node (lf 56630687899719) (lf 1112519963132674118) (lf 56630687899719) (lf 56630687899719)) (node (lf 1621361843262521384) (lf 9445723866517553774662) (lf 1621361843262521384) (lf 1621361843262521384)) (lf 3440955)) (node (node (lf 3825541129) (lf 1135039057694261272) (lf 3825541129) (lf 3825541129)) (node (lf 1513262256791076936) (lf 8781541966586139164680) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 2056439) (lf 3260783))) (node (node (node (lf 110511187435657) (lf 131951999082526) (lf 110511187435657) (lf 110511187435657)) (node (lf 12416622761) (lf 1080981571198697536) (lf 12416622761) (lf 12416622761)) (node (lf 16846119067) (lf 8707745996286051516448) (lf 16846119067) (lf 16846119067)) (lf 141304224522429)) (node (node (lf 3825475609) (lf 1135014321366990912) (lf 3825475609) (lf 3825475609)) (node (lf 12819325103) (lf 882803945067020336) (lf 12819325103) (lf 12819325103)) (node (lf 15101321377) (lf 9445615774628938547260) (lf 15101321377) (lf 15101321377)) (lf 3514795)) (node (node (lf 1318945) (lf 1116979578671136798) (lf 1318945) (lf 1318945)) (node (lf 4899528713) (lf 5903651732698609958920) (lf 4899528713) (lf 4899528713)) (node (lf 68726792429613) (lf 1153052355081388112) (lf 68726792429613) (lf 68726792429613)) (lf 3293509)) (node (node (lf 1433767) (lf 7822176178857304195102) (lf 1433767) (lf 1433767)) (node (lf 5704933445) (lf 6493974574551758274586) (lf 5704933445) (lf 5704933445)) (lf 8389566517) (lf 3219847))) (node (node (node (lf 11745353873) (lf 107214463729708) (lf 11745353873) (lf 11745353873)) (node (lf 9224227824150620029082) (lf 1080987070099095636) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 139103053766813) (lf 8781641058972081029152) (lf 139103053766813) (lf 139103053766813)) (lf 141304358985967)) (node (node (lf 85232590957989897410068490) (lf 1117009268907638868) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 96718788228421268288241696) (lf 882808893070671932) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 15906676963) (lf 8781650081564498575420) (lf 15906676963) (lf 15906676963)) (lf 3162395)) (node (node (lf 123705863954585) (lf 131954818285640) (lf 123705863954585) (lf 123705863954585)) (node (lf 1695949) (lf 8191075019440519381000) (lf 1695949) (lf 1695949)) (lf 1957999) (lf 3293521)) (node (node (lf 106114751783057) (lf 8486403086197690269736) (lf 106114751783057) (lf 106114751783057)) (node (lf 12618104422856248672278) (lf 8707655920994969059354) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 974935) (lf 107215269789760)))) (node (node (node (node (lf 1204359) (lf 1035935126880305176) (lf 1204359) (lf 1204359)) (node (lf 516153) (lf 1008908577555300396) (lf 516153) (lf 516153)) (node (lf 15101239449) (lf 990876586591518746) (lf 15101239449) (lf 15101239449)) (lf 17114816731)) (node (node (lf 1812127763) (lf 878307492533633076) (lf 1812127763) (lf 1812127763)) (node (lf 106115557187765) (lf 1112485874110955528) (lf 106115557187765) (lf 106115557187765)) (node (lf 105785658228184424664121374) (lf 8781532981377116962864) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 141304359002361)) (node (node (lf 51131384602653) (lf 1135032463510175844) (lf 51131384602653) (lf 51131384602653)) (node (lf 1728707) (lf 1112511166905303108) (lf 1728707) (lf 1728707)) (node (lf 8121016421) (lf 8707863109667572662340) (lf 8121016421) (lf 8121016421)) (lf 3309873)) (node (node (lf 1368103) (lf 7379508360984463310872) (lf 1368103) (lf 1368103)) (node (lf 7449747535) (lf 9445579717244617195528) (lf 7449747535) (lf 7449747535)) (lf 132507124990128) (lf 3440993))) (node (node (node (lf 1630343) (lf 1116999920441557020) (lf 1630343) (lf 1630343)) (node (lf 9076653869361316282518) (lf 9298059832039456702516) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 8255152219) (lf 9445525687243228184608) (lf 8255152219) (lf 8255152219)) (lf 114852675792886373586534460)) (node (node (lf 10268893331) (lf 131954483085370) (lf 10268893331) (lf 10268893331)) (node (lf 4362592303) (lf 98417028759584) (lf 4362592303) (lf 4362592303)) (node (lf 53332689952801) (lf 9445723854422925869104) (lf 53332689952801) (lf 53332689952801)) (lf 141303956250849)) (node (node (lf 52228882915351) (lf 1008889889079164952) (lf 52228882915351) (lf 52228882915351)) (node (lf 127008023060679) (lf 135804584968272) (lf 127008023060679) (lf 127008023060679)) (node (lf 15906726115) (lf 8781713137456840015942) (lf 15906726115) (lf 15906726115)) (lf 3277117)) (node (node (lf 828759099802173576) (lf 1008892084880769052) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 5839167571) (lf 1062924286098538504) (lf 5839167571) (lf 5839167571)) (lf 2056403) (lf 3359091))) (node (node (node (lf 900812294115631238) (lf 107213658357800) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 12953526425) (lf 1080990367291850816) (lf 12953526425) (lf 12953526425)) (node (lf 68725987057749) (lf 8117459193125526880288) (lf 68725987057749) (lf 68725987057749)) (lf 139104127525053)) (node (node (lf 10268893321) (lf 1008916280780783688) (lf 10268893321) (lf 10268893321)) (node (lf 17114325167) (lf 891811144321777712) (lf 17114325167) (lf 17114325167)) (node (lf 17248821409) (lf 8707755018878469062716) (lf 17248821409) (lf 17248821409)) (lf 3211529)) (node (node (lf 53328528793625) (lf 16107307052) (lf 53328528793625) (lf 53328528793625)) (node (lf 5436416009) (lf 7305604282303086018568) (lf 5436416009) (lf 5436416009)) (node (lf 13429788191944845590572) (lf 8781713149551467921500) (lf 13429788191944845590572) (lf 13429788191944845590572)) (lf 3227975)) (node (node (lf 16040583343) (lf 1144001175226777630) (lf 16040583343) (lf 16040583343)) (node (lf 12544308438262509879364) (lf 720660608143589402) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 16712114389) (lf 3441021))) (node (node (node (lf 113260302041222) (lf 123158389325868) (lf 113260302041222) (lf 113260302041222)) (node (lf 35738222026781) (lf 9150621006130030886998) (lf 35738222026781) (lf 35738222026781)) (node (lf 139103322218653) (lf 9445732852826087604256) (lf 139103322218653) (lf 139103322218653)) (lf 9445881521099734106334)) (node (node (lf 120409073885339) (lf 1026938375871692886) (lf 120409073885339) (lf 120409073885339)) (node (lf 141300197744801) (lf 103359462211635) (lf 141300197744801) (lf 141300197744801)) (node (lf 15906676933) (lf 9445804925813288452156) (lf 15906676933) (lf 15906676933)) (lf 3293467)) (node (node (lf 106113677893785) (lf 1135030261064368224) (lf 106113677893785) (lf 106113677893785)) (node (lf 1695939) (lf 6936768480020026228744) (lf 1695939) (lf 1695939)) (lf 13503584176538449985582) (lf 3490133)) (node (node (lf 132504104607913) (lf 9298167911833444024360) (lf 132504104607913) (lf 132504104607913)) (node (lf 14430134471) (lf 846761397710192666) (lf 14430134471) (lf 14430134471)) (lf 2023639) (lf 16107307019)))) (node (node (node (node (lf 73733) (lf 1135014318682636312) (lf 73733) (lf 73733)) (node (lf 1515687) (lf 1135012667535654956) (lf 1515687) (lf 1515687)) (node (lf 16711950537) (lf 1153006175592775706) (lf 16711950537) (lf 16711950537)) (lf 2072701)) (node (node (lf 3557007385) (lf 1026927929504596020) (lf 3557007385) (lf 3557007385)) (node (lf 139100906021045) (lf 891811141637423112) (lf 139100906021045) (lf 139100906021045)) (node (lf 140202699579551) (lf 8191246178216592326704) (lf 140202699579551) (lf 140202699579551)) (lf 141304358969585)) (node (node (lf 121506840682651) (lf 1117019164512288870) (lf 121506840682651) (lf 121506840682651)) (node (lf 11953868501719538221060) (lf 1153057307447263300) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 8121016361) (lf 990900775847329862) (lf 8121016361) (lf 8121016361)) (lf 3506485)) (node (node (lf 6912598055) (lf 1080969473886257176) (lf 6912598055) (lf 6912598055)) (node (lf 14966972615) (lf 8191237149027105013768) (lf 14966972615) (lf 14966972615)) (lf 1007733) (lf 3309929))) (node (node (node (lf 9740061028098481635332) (lf 878300893987373086) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 8120639541) (lf 8265006138411358617658) (lf 8120639541) (lf 8120639541)) (node (lf 14967087323) (lf 8191201133424225517600) (lf 14967087323) (lf 14967087323)) (lf 139105067180253)) (node (node (lf 10671546515) (lf 954870336271843392) (lf 10671546515) (lf 10671546515)) (node (lf 4228341791) (lf 1062947929088426016) (lf 4228341791) (lf 4228341791)) (node (lf 70925010313249) (lf 8781713125362212110384) (lf 70925010313249) (lf 70925010313249)) (lf 9482770506747171700960)) (node (node (lf 122606352326811) (lf 1008892088102420508) (lf 122606352326811) (lf 122606352326811)) (node (lf 8486466154191170060422) (lf 135805658841168) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 16846282987) (lf 1062970465587003472) (lf 16846282987) (lf 16846282987)) (lf 3408193)) (node (node (lf 1917114) (lf 9298023790048298139676) (lf 1917114) (lf 1917114)) (node (lf 14698586323) (lf 8707854069482969071624) (lf 14698586323) (lf 14698586323)) (lf 9224480056518695862450) (lf 3252619))) (node (node (node (lf 13758603409) (lf 954870334661230632) (lf 13758603409) (lf 13758603409)) (node (lf 16711622809) (lf 1080987069293789256) (lf 16711622809) (lf 16711622809)) (node (lf 12839492374438441861204) (lf 9445624766435030515744) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 9445872513899808129212)) (node (node (lf 12416393353) (lf 1117002671837872200) (lf 12416393353) (lf 12416393353)) (node (lf 70922862583841) (lf 135801497845808) (lf 70922862583841) (lf 70922862583841)) (node (lf 15772459235) (lf 999902477678149692) (lf 15772459235) (lf 15772459235)) (lf 3326217)) (node (node (lf 10625612834976808796184) (lf 864793392700719162) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 13490495625) (lf 8707556831907562078216) (lf 13490495625) (lf 13490495625)) (lf 139104127639781) (lf 3244363)) (node (node (lf 35737416622121) (lf 1144046257351671838) (lf 35737416622121) (lf 35737416622121)) (node (lf 14832804037) (lf 8781370839695903424538) (lf 14832804037) (lf 14832804037)) (lf 16980549813) (lf 3408255))) (node (node (node (lf 1187977) (lf 16107724844) (lf 1187977) (lf 1187977)) (node (lf 68723570860077) (lf 1117024664016584800) (lf 68723570860077) (lf 68723570860077)) (node (lf 9298167940976811344028) (lf 7305757426680649449520) (lf 9298167940976811344028) (lf 9298167940976811344028)) (lf 9408965512754617893054)) (node (node (lf 981886983952629915) (lf 1135024766928781398) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 7121298999747529801888) (lf 1062952878165819452) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7449927779) (lf 8707755023276515573828) (lf 7449927779) (lf 7449927779)) (lf 3522847)) (node (node (lf 106113677861009) (lf 139654084034686) (lf 106113677861009) (lf 106113677861009)) (node (lf 1925315) (lf 8117360100739585015816) (lf 1925315) (lf 1925315)) (lf 140203907735727) (lf 3178845)) (node (node (lf 1080969475564880040) (lf 9150611973642008690728) (lf 1080969475564880040) (lf 1080969475564880040)) (node (lf 9076798001593970114710) (lf 882790194729222170) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 17249018041) (lf 138551552508028))))) (node (node (node (node (node (lf 155653) (lf 878307490654584856) (lf 155653) (lf 155653)) (node (lf 1532083) (lf 1144046258022760488) (lf 1532083) (lf 1532083)) (node (lf 15101255881) (lf 9445615755937240875034) (lf 15101255881) (lf 15101255881)) (lf 8523833403)) (node (node (lf 11879587985) (lf 878307492130979886) (lf 11879587985) (lf 11879587985)) (node (lf 35738221912093) (lf 1117024664419237990) (lf 35738221912093) (lf 35738221912093)) (node (lf 69825498701911) (lf 8781496952580097933360) (lf 69825498701911) (lf 69825498701911)) (lf 70927023808609)) (node (node (lf 33537319477275) (lf 131956429316192) (lf 33537319477275) (lf 33537319477275)) (node (lf 9445602263833815416992) (lf 891820490371940420) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 61029808365639) (lf 1062957271447371844) (lf 61029808365639) (lf 61029808365639)) (lf 3293473)) (node (node (lf 8265006124671624741008) (lf 8264898033328603856920) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 1679557) (lf 7231970428395444469768) (lf 1679557) (lf 1679557)) (lf 8855513644349823500462) (lf 3342685))) (node (node (node (lf 2617319431) (lf 878307490923020316) (lf 2617319431) (lf 2617319431)) (node (lf 1466519) (lf 1144052852273938476) (lf 1466519) (lf 1466519)) (node (lf 1117015867253227672) (lf 7231916398394055458848) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 70926889492541)) (node (node (lf 10182981046451145162756) (lf 1144021519816441908) (lf 10182981046451145162756) (lf 10182981046451145162756)) (node (lf 139100905971869) (lf 1112510063367127048) (lf 139100905971869) (lf 139100905971869)) (node (lf 9371954918370892693662) (lf 999895880608383024) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 141304358772929)) (node (node (lf 121508719763613) (lf 139654084452478) (lf 121508719763613) (lf 121508719763613)) (node (lf 1026932878649893058) (lf 1062958375723958342) (lf 1026932878649893058) (lf 1026932878649893058)) (node (lf 8120770601) (lf 8191345269503022563398) (lf 8120770601) (lf 8120770601)) (lf 3506487)) (node (node (lf 15503581351) (lf 1080989265095852056) (lf 15503581351) (lf 15503581351)) (node (lf 1958095) (lf 8117459179931387346952) (lf 1958095) (lf 1958095)) (lf 2007267) (lf 3309933))) (node (node (node (lf 84122371432583) (lf 1008913529518686238) (lf 84122371432583) (lf 84122371432583)) (node (lf 8120639529) (lf 9298167921729048674362) (lf 8120639529) (lf 8120639529)) (node (lf 16846151899) (lf 882793493264105504) (lf 16846151899) (lf 16846151899)) (lf 141304224719037)) (node (node (lf 1253401) (lf 131954280783936) (lf 1253401) (lf 1253401)) (node (lf 12953575599) (lf 846773494955343920) (lf 12953575599) (lf 12953575599)) (node (lf 15101321437) (lf 8191237177614407335996) (lf 15101321437) (lf 15101321437)) (lf 3227907)) (node (node (lf 14966579351) (lf 1144000076923781148) (lf 14966579351) (lf 14966579351)) (node (lf 40136939708425) (lf 1112518865231642718) (lf 40136939708425) (lf 40136939708425)) (node (lf 68726792478821) (lf 1153043558988234832) (lf 68726792478821) (lf 68726792478821)) (lf 3195205)) (node (node (lf 1360147564766552102) (lf 1144046257217454108) (lf 1360147564766552102) (lf 1360147564766552102)) (node (lf 8043744303020015894674) (lf 9445732839631948070920) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 8121131061) (lf 3506553))) (node (node (node (lf 1671324) (lf 1116999921246863400) (lf 1671324) (lf 1671324)) (node (lf 12685107355) (lf 9150620998433449492552) (lf 12685107355) (lf 12685107355)) (node (lf 12839492374438441811996) (lf 1153009474127659040) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 115457138711704186634747966)) (node (node (lf 85232590831888008332066826) (lf 1026937276360065108) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 35737953509409) (lf 1071955129416925232) (lf 35737953509409) (lf 35737953509409)) (node (lf 7315693637) (lf 8707854098070271393852) (lf 7315693637) (lf 7315693637)) (lf 3326229)) (node (node (lf 123705863954589) (lf 1144016569598197818) (lf 123705863954589) (lf 123705863954589)) (node (lf 647179) (lf 7305631303900850290696) (lf 647179) (lf 647179)) (lf 1135039063399416012) (lf 3211601)) (node (node (lf 1369129474381414440) (lf 9298023796645367906344) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1761367) (lf 792718202181648410) (lf 1761367) (lf 1761367)) (lf 991351) (lf 107212988088350)))) (node (node (node (node (lf 548871) (lf 1008889885857701912) (lf 548871) (lf 548871)) (node (lf 12685090997) (lf 1008905279020367916) (lf 12685090997) (lf 12685090997)) (node (lf 16711868569) (lf 8707755000186771390490) (lf 16711868569) (lf 16711868569)) (lf 16980599003)) (node (node (lf 1204243) (lf 1116999921649516590) (lf 1204243) (lf 1204243)) (node (lf 68723570745373) (lf 1144052859924365436) (lf 68723570745373) (lf 68723570745373)) (node (lf 69825364418591) (lf 8117450194722365145136) (lf 69825364418591) (lf 69825364418591)) (lf 70926889590849)) (node (node (lf 51131384569883) (lf 1035953271707844708) (lf 51131384569883) (lf 51131384569883)) (node (lf 811075) (lf 990899676335603763) (lf 811075) (lf 811075)) (node (lf 1108012517094375590) (lf 8707854102468317904964) (lf 1108012517094375590) (lf 1108012517094375590)) (lf 3178801)) (node (node (lf 1867944) (lf 864774695634173976) (lf 1867944) (lf 1867944)) (node (lf 1695823) (lf 8191201120230085984264) (lf 1695823) (lf 1695823)) (lf 132507192107185) (lf 3318163))) (node (node (node (lf 13355786375) (lf 1026927927893983260) (lf 13355786375) (lf 13355786375)) (node (lf 1368215) (lf 8265006135112823734324) (lf 1368215) (lf 1368215)) (node (lf 1794139) (lf 8191147090228696973344) (lf 1794139) (lf 1794139)) (lf 114852675792889672658419772)) (node (node (lf 2080579607) (lf 1008913531397734458) (lf 2080579607) (lf 2080579607)) (node (lf 1135011022429913244) (lf 891800695136108576) (lf 1135011022429913244) (lf 1135011022429913244)) (node (lf 70925010329693) (lf 8191345257408394657840) (lf 70925010329693) (lf 70925010329693)) (lf 141304224686305)) (node (node (lf 34636831121435) (lf 83572547747864) (lf 34636831121435) (lf 34636831121435)) (node (lf 98531217821735768226848834) (lf 1153057307581481030) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1925227) (lf 8707863110767084290118) (lf 1925227) (lf 1925227)) (lf 3473723)) (node (node (lf 11342766217) (lf 1144046256949018648) (lf 11342766217) (lf 11342766217)) (node (lf 184723389923400) (lf 9445624753240890982408) (lf 184723389923400) (lf 184723389923400)) (lf 2023635) (lf 3285391))) (node (node (node (lf 110512261177481) (lf 131954482855966) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622745) (lf 1080987068756918336) (lf 12416622745) (lf 12416622745)) (node (lf 9224371956933029675162) (lf 8781532972581023940640) (lf 9224371956933029675162) (lf 9224371956933029675162)) (lf 139104664527069)) (node (node (lf 3825410057) (lf 1144021520621748288) (lf 3825410057) (lf 3825410057)) (node (lf 12819325087) (lf 882802291974373424) (lf 12819325087) (lf 12819325087)) (node (lf 141302345490593) (lf 891816085681651772) (lf 141302345490593) (lf 141302345490593)) (lf 3547567)) (node (node (lf 18144022470681) (lf 837761899331797032) (lf 18144022470681) (lf 18144022470681)) (node (lf 5436416069) (lf 6493947543058389352456) (lf 5436416069) (lf 5436416069)) (node (lf 1639378441399517284) (lf 8707863122861712195676) (lf 1639378441399517284) (lf 1639378441399517284)) (lf 3342661)) (node (node (lf 1564847) (lf 864777994169057310) (lf 1564847) (lf 1564847)) (node (lf 6241820741) (lf 6936696432321592819738) (lf 6241820741) (lf 6241820741)) (lf 7852564565) (lf 3375485))) (node (node (node (lf 13892837521) (lf 107214866432044) (lf 13892837521) (lf 13892837521)) (node (lf 1548349) (lf 1080990368634028116) (lf 1548349) (lf 1548349)) (node (lf 139103322218709) (lf 9445723845626832846880) (lf 139103322218709) (lf 139103322218709)) (lf 141304358985951)) (node (node (lf 87421711769747) (lf 1135023667417153620) (lf 87421711769747) (lf 87421711769747)) (node (lf 96718788228421268288176160) (lf 1112496872717058108) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 15369789637) (lf 9445732868219250393148) (lf 15369789637) (lf 15369789637)) (lf 3195163)) (node (node (lf 106113677910161) (lf 1008922874427998292) (lf 106113677910161) (lf 106113677910161)) (node (lf 1679555) (lf 8707583853505326350344) (lf 1679555) (lf 1679555)) (lf 69826438291503) (lf 3342673)) (node (node (lf 132504104607919) (lf 1080973873006575656) (lf 132504104607919) (lf 132504104607919)) (node (lf 12618104419007622332438) (lf 9445525683944693301274) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2040055) (lf 109964250185800)))) (node (node (node (node (lf 1597575) (lf 131951596077067) (lf 1597575) (lf 1597575)) (node (lf 93696104730989123072213014) (lf 1135009369000722476) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711852233) (lf 999883785980477466) (lf 16711852233) (lf 16711852233)) (lf 17114816699)) (node (node (lf 14161207443) (lf 900827139937992756) (lf 14161207443) (lf 14161207443)) (node (lf 106115557187741) (lf 882803942382665736) (lf 106115557187741) (lf 106115557187741)) (node (lf 105785658228184424395685918) (lf 9445615768031868780592) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 141304359002353)) (node (node (lf 6241624093) (lf 1144039662764933220) (lf 6241624093) (lf 6241624093)) (node (lf 1859779) (lf 1062957276212330564) (lf 1859779) (lf 1859779)) (node (lf 6913040457) (lf 8781650085962545086532) (lf 6913040457) (lf 6913040457)) (lf 3375413)) (node (node (lf 3154452519) (lf 9297969744653746339864) (lf 3154452519) (lf 3154452519)) (node (lf 6375989319) (lf 7305793433487435923464) (lf 6375989319) (lf 6375989319)) (lf 1153054011731837104) (lf 3490145))) (node (node (node (lf 13356032135) (lf 1135014318951071772) (lf 13356032135) (lf 13356032135)) (node (lf 4362543157) (lf 9298167918430513791028) (lf 4362543157) (lf 4362543157)) (node (lf 6241869851) (lf 7231970441589584003104) (lf 6241869851) (lf 6241869851)) (lf 141304224768237)) (node (node (lf 10671562903) (lf 1116999922454822970) (lf 10671562903) (lf 10671562903)) (node (lf 4362592287) (lf 87968916832288) (lf 4362592287) (lf 4362592287)) (node (lf 70925010329633) (lf 8707863098672456384560) (lf 70925010329633) (lf 70925010329633)) (lf 141303956250817)) (node (node (lf 86441664369572614550798358) (lf 711654512695427100) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 8486466157489772093634) (lf 129754385449040) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 16846266603) (lf 9445795924111591833670) (lf 16846266603) (lf 16846266603)) (lf 3309885)) (node (node (lf 1523886) (lf 7084360458003596869660) (lf 1523886) (lf 1523886)) (node (lf 6107603027) (lf 1071931485487497224) (lf 6107603027) (lf 6107603027)) (lf 1859795) (lf 3391859))) (node (node (node (lf 900812294652502150) (lf 878300894658461736) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 16711688377) (lf 1117024661869101120) (lf 16711688377) (lf 16711688377)) (node (lf 53332555767837) (lf 8191246169420499304480) (lf 53332555767837) (lf 53332555767837)) (lf 9445872513900345131228)) (node (node (lf 101715631349897) (lf 1026930679290298440) (lf 101715631349897) (lf 101715631349897)) (node (lf 17114325151) (lf 891809491229130800) (lf 17114325151) (lf 17114325151)) (node (lf 1153045214564941984) (lf 8781541995173441486908) (lf 1153045214564941984) (lf 1153045214564941984)) (lf 3227913)) (node (node (lf 53330676293663) (lf 864790094165835828) (lf 53330676293663) (lf 53330676293663)) (node (lf 13490512069) (lf 693629114774667272) (lf 13490512069) (lf 13490512069)) (node (lf 1639378441399468076) (lf 8781713150650979549278) (lf 1639378441399468076) (lf 1639378441399468076)) (lf 3293511)) (node (node (lf 1450033) (lf 1080969474288910366) (lf 1450033) (lf 1450033)) (node (lf 14832804051) (lf 8117288053041151606810) (lf 14832804051) (lf 14832804051)) (lf 16712114357) (lf 3539325))) (node (node (node (lf 113261375783046) (lf 126456924258348) (lf 113261375783046) (lf 113261375783046)) (node (lf 68723839311931) (lf 1144046261109768278) (lf 68723839311931) (lf 68723839311931)) (node (lf 139103053717661) (lf 8781713116566119088160) (lf 139103053717661) (lf 139103053717661)) (lf 9445881521099734106302)) (node (node (lf 102815008776339) (lf 1035945575126450262) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115557105825) (lf 103366106153020) (lf 106115557105825) (lf 106115557105825)) (node (lf 16443547845) (lf 891820483728162884) (lf 16443547845) (lf 16443547845)) (lf 3326235)) (node (node (lf 106113677893777) (lf 1135032460087623780) (lf 106113677893777) (lf 106113677893777)) (node (lf 1794255) (lf 7231916385199915925512) (lf 1794255) (lf 1794255)) (lf 13503584176538181550126) (lf 3359063)) (node (node (lf 132503030800529) (lf 9371954888128416448552) (lf 132503030800529) (lf 132503030800529)) (node (lf 14967038151) (lf 8707709964190497603610) (lf 14967038151) (lf 14967038151)) (lf 2039929) (lf 16107307075)))) (node (node (node (node (lf 4630585349) (lf 1144021517937393688) (lf 4630585349) (lf 4630585349)) (node (lf 1515671) (lf 131954817695788) (lf 1515671) (lf 1515671)) (node (lf 15101141145) (lf 8707854079378573721626) (lf 15101141145) (lf 15101141145)) (lf 68727732019293)) (node (node (lf 5704491033) (lf 1035935128759353396) (lf 5704491033) (lf 5704491033)) (node (lf 139100906021021) (lf 891787500996575240) (lf 139100906021021) (lf 139100906021021)) (node (lf 9371954918371161194702) (lf 8707755012281399296048) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304358969569)) (node (node (lf 12684861595) (lf 1135033563021803622) (lf 12684861595) (lf 12684861595)) (node (lf 11953940559313576148996) (lf 108863664291910) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 6912811049) (lf 999907975236288582) (lf 6912811049) (lf 6912811049)) (lf 3522869)) (node (node (lf 11745435815) (lf 1080973871932833816) (lf 11745435815) (lf 11745435815)) (node (lf 16040714439) (lf 8707745983091911983112) (lf 16040714439) (lf 16040714439)) (lf 958547) (lf 3178861))) (node (node (node (lf 9740205143286557491204) (lf 878304192522305566) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 4362543145) (lf 9298023806540972556346) (lf 4362543145) (lf 4362543145)) (node (lf 14832853203) (lf 8707709967489032486944) (lf 14832853203) (lf 14832853203)) (lf 139105067180221)) (node (node (lf 14429642899) (lf 963877535526600768) (lf 14429642899) (lf 14429642899)) (node (lf 8523341883) (lf 1112518861070893088) (lf 8523341883) (lf 8523341883)) (node (lf 70925010214945) (lf 9445804919216218685488) (lf 70925010214945) (lf 70925010214945)) (lf 9482770506747171700928)) (node (node (lf 10805829783) (lf 1026906486611935260) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489704943750) (lf 140749501890640) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1958123) (lf 1071977664975962192) (lf 1958123) (lf 1958123)) (lf 3440961)) (node (node (lf 15704998062) (lf 8265096193911231774748) (lf 15704998062) (lf 15704998062)) (node (lf 14295916691) (lf 8781641045777941495816) (lf 14295916691) (lf 14295916691)) (lf 2007157) (lf 3375481))) (node (node (node (lf 1278096) (lf 1008913530189774888) (lf 1278096) (lf 1278096)) (node (lf 1531963) (lf 8486529204579442917448) (lf 1531963) (lf 1531963)) (node (lf 12839366271999406669852) (lf 990879885126402080) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 9335178535360133824700)) (node (node (lf 828750302635278472) (lf 1135017070347386952) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 35738222010417) (lf 990890336124108848) (lf 35738222010417) (lf 35738222010417)) (node (lf 15772475619) (lf 1062952873400860732) (lf 15772475619) (lf 15772475619)) (lf 3178773)) (node (node (lf 10625756950164884652056) (lf 1008908580776837178) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 110514207752328) (lf 8781343808202534502408) (lf 110514207752328) (lf 110514207752328)) (lf 139104396091621) (lf 3260747)) (node (node (lf 35737416605737) (lf 131952669982760) (lf 35737416605737) (lf 35737416605737)) (node (lf 16443482325) (lf 9445453626350655242266) (lf 16443482325) (lf 16443482325)) (lf 16443547861) (lf 3441023))) (node (node (node (lf 1319057) (lf 136352529055788) (lf 1319057) (lf 1319057)) (node (lf 68723570860061) (lf 1135039062526099552) (lf 68723570860061) (lf 68723570860061)) (node (lf 9298167940976811278492) (lf 846773492338098224) (lf 9298167940976811278492) (lf 9298167940976811278492)) (lf 2105473)) (node (node (lf 981886983818403986) (lf 1026943873429831776) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9445602264933595545776) (lf 1112518862949941308) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 6913024071) (lf 8781541999571487998020) (lf 6913024071) (lf 6913024071)) (lf 3178785)) (node (node (lf 123708011454617) (lf 1135043455203901560) (lf 123708011454617) (lf 123708011454617)) (node (lf 1925339) (lf 8191147077034557440008) (lf 1925339) (lf 1925339)) (lf 140203773485287) (lf 3195229)) (node (node (lf 434227) (lf 1080990365681238056) (lf 434227) (lf 434227)) (node (lf 15101255893) (lf 8117450182627737239578) (lf 15101255893) (lf 15101255893)) (lf 1153058410315284664) (lf 139651064135806))))) (node (node (node (node (node (lf 548869) (lf 900827138058944536) (lf 548869) (lf 548869)) (node (lf 1466515) (lf 9372080988917983051816) (lf 1466515) (lf 1466515)) (node (lf 16711950551) (lf 891797393983979546) (lf 16711950551) (lf 16711950551)) (lf 8255266875)) (node (node (lf 10805715081) (lf 900827139535339566) (lf 10805715081) (lf 10805715081)) (node (lf 68723839311917) (lf 1144046262183510118) (lf 68723839311917) (lf 68723839311917)) (node (lf 53332690001951) (lf 9445579739234849751088) (lf 53332690001951) (lf 53332690001951)) (lf 70927023808577)) (node (node (lf 51129505521691) (lf 1117015865977405536) (lf 51129505521691) (lf 51129505521691)) (node (lf 565315) (lf 1112497972765573188) (lf 565315) (lf 565315)) (node (lf 131407143297191) (lf 1071964470836330564) (lf 131407143297191) (lf 131407143297191)) (lf 3326241)) (node (node (lf 8265006124671490523280) (lf 1080956279746527256) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 15906611405) (lf 7305757404690416893960) (lf 15906611405) (lf 15906611405)) (lf 9372026984762365821102) (lf 3162463))) (node (node (node (lf 4764803079) (lf 900827138327379996) (lf 4764803079) (lf 4764803079)) (node (lf 1564839) (lf 9150422825756193669166) (lf 1564839) (lf 1564839)) (node (lf 1117010369560772760) (lf 7305703374689027883040) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 70926889361469)) (node (node (lf 10182981059645553180690) (lf 878307492936286266) (lf 10182981059645553180690) (lf 10182981059645553180690)) (node (lf 1135012671898730676) (lf 806241100657721370) (lf 1135012671898730676) (lf 1135012671898730676)) (node (lf 9371950412022486253726) (lf 1062946276331094064) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 141304224751857)) (node (node (lf 14832607389) (lf 1135043458626453624) (lf 14832607389) (lf 14832607389)) (node (lf 1026937276964839618) (lf 1112518863621029958) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 1621351947657871400) (lf 8707854103567829532742) (lf 1621351947657871400) (lf 1621351947657871400)) (lf 3359035)) (node (node (lf 1384489) (lf 1080990364607496216) (lf 1384489) (lf 1384489)) (node (lf 53331750412361) (lf 8191246156226359771144) (lf 53331750412361) (lf 53331750412361)) (lf 2007251) (lf 3162479))) (node (node (node (lf 92918464454791) (lf 1026927928028200990) (lf 92918464454791) (lf 92918464454791)) (node (lf 8120639513) (lf 1080973874617188416) (lf 8120639513) (lf 8120639513)) (node (lf 14967070875) (lf 8117450185926272122912) (lf 14967070875) (lf 14967070875)) (lf 141304224653533)) (node (node (lf 1677910025) (lf 131954483134528) (lf 1677910025) (lf 1677910025)) (node (lf 12953575583) (lf 1112492473865175088) (lf 12953575583) (lf 12953575583)) (node (lf 141302345490653) (lf 8707746011679214305340) (lf 141302345490653) (lf 141302345490653)) (lf 3318163)) (node (node (lf 14966841503) (lf 756691608480841758) (lf 14966841503) (lf 14966841503)) (node (lf 5436416071) (lf 1112519965682810988) (lf 5436416071) (lf 5436416071)) (node (lf 59930565189677) (lf 1071986461069115472) (lf 59930565189677) (lf 59930565189677)) (lf 3227973)) (node (node (lf 1450159) (lf 9372062967922403770396) (lf 1450159) (lf 1450159)) (node (lf 1744981) (lf 8781713103371979554824) (lf 1744981) (lf 1744981)) (lf 8389566565) (lf 3539321))) (node (node (node (lf 10671497351) (lf 1135014319756378152) (lf 10671497351) (lf 10671497351)) (node (lf 16845873339) (lf 1117024662405972040) (lf 16845873339) (lf 16845873339)) (node (lf 139103322218715) (lf 8191345248612301635616) (lf 139103322218715) (lf 139103322218715)) (lf 115457138711704186634616894)) (node (node (lf 85232590957989897477251082) (lf 1035944475614822484) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 70922862469153) (lf 1112519961656279088) (lf 70922862469153) (lf 70922862469153)) (node (lf 64328745918533) (lf 9445723861019995635772) (lf 64328745918533) (lf 64328745918533)) (lf 3424537)) (node (node (lf 88521357598865) (lf 131954281414720) (lf 88521357598865) (lf 88521357598865)) (node (lf 876635) (lf 720650712538939400) (lf 876635) (lf 876635)) (lf 1135037413930598604) (lf 3244369)) (node (node (lf 106114751783081) (lf 9371810772940340330536) (lf 106114751783081) (lf 106114751783081)) (node (lf 52232641470535) (lf 8117360110635189665818) (lf 52232641470535) (lf 52232641470535)) (lf 1040503) (lf 107214061830190)))) (node (node (node (node (lf 548883) (lf 1008913529116033048) (lf 548883) (lf 548883)) (node (lf 16443220149) (lf 1135006070465789996) (lf 16443220149) (lf 16443220149)) (node (lf 15101239497) (lf 8781541976481743814682) (lf 15101239497) (lf 15101239497)) (lf 16980598971)) (node (node (lf 221203) (lf 1135014320159031342) (lf 221203) (lf 221203)) (node (lf 95509714830349899919622172) (lf 1112477078017802248) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 105785658228184424664186958) (lf 8191237171017337569328) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 70926889394241)) (node (node (lf 4093911069) (lf 131956697751652) (lf 4093911069) (lf 4093911069)) (node (lf 1614019) (lf 990899682174271556) (lf 1614019) (lf 1614019)) (node (lf 1108016365720617126) (lf 8781641078763290329156) (lf 1108016365720617126) (lf 1108016365720617126)) (lf 3211569)) (node (node (lf 15302295720) (lf 131951596240920) (lf 15302295720) (lf 15302295720)) (node (lf 5436465223) (lf 8707709954294892953608) (lf 5436465223) (lf 5436465223)) (lf 141303419347121) (lf 3342687))) (node (node (node (lf 1237127) (lf 131951864864796) (lf 1237127) (lf 1237127)) (node (lf 2023591) (lf 8412580087702768582708) (lf 2023591) (lf 2023591)) (node (lf 6376104027) (lf 8707655924293503942688) (lf 6376104027) (lf 6376104027)) (lf 114852675792889672658288700)) (node (node (lf 5838675991) (lf 1026927929907249210) (lf 5838675991) (lf 5838675991)) (node (lf 1135012671898681500) (lf 1112497970349654048) (lf 1135012671898681500) (lf 1135012671898681500)) (node (lf 53332690051105) (lf 8707854091473201627184) (lf 53332690051105) (lf 53332690051105)) (lf 141304224686273)) (node (node (lf 52229017165851) (lf 810731505474502680) (lf 52229017165851) (lf 52229017165851)) (node (lf 98530627489893313900199942) (lf 135804450734160) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 7449976939) (lf 8781650087062056714310) (lf 7449976939) (lf 7449976939)) (lf 3506491)) (node (node (lf 11879653513) (lf 8264898035527627112476) (lf 11879653513) (lf 11879653513)) (node (lf 184724396580942) (lf 990866690986868744) (lf 184724396580942) (lf 184724396580942)) (lf 2023603) (lf 3309935))) (node (node (node (lf 756688309946753158) (lf 1116999920575774750) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 16711622837) (lf 9298167925027583557696) (lf 16711622837) (lf 16711622837)) (node (lf 1810525) (lf 9445615759235775758368) (lf 1810525) (lf 1810525)) (lf 139104664527037)) (node (node (lf 10330428900450345598984) (lf 954873085252239432) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 17114325179) (lf 1112496871911751728) (lf 17114325179) (lf 17114325179)) (node (lf 17248821469) (lf 8117459208518689669180) (lf 17248821469) (lf 17248821469)) (lf 3383707)) (node (node (lf 35736342749213) (lf 1134999474738790440) (lf 35736342749213) (lf 35736342749213)) (node (lf 44535120437257) (lf 6936669400828223897608) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639370194860933164) (lf 8781650099156684619868) (lf 1639370194860933164) (lf 1639370194860933164)) (lf 3162439)) (node (node (lf 1958063) (lf 1008893184392396830) (lf 1958063) (lf 1958063)) (node (lf 7852499029) (lf 7231844337501482516506) (lf 7852499029) (lf 7852499029)) (lf 16980582645) (lf 3391869))) (node (node (node (lf 13892968593) (lf 107215269134380) (lf 13892968593) (lf 13892968593)) (node (lf 35738222026805) (lf 1144046260975550548) (lf 35738222026805) (lf 35738222026805)) (node (lf 123709890928797) (lf 8707863089876363362336) (lf 123709890928797) (lf 123709890928797)) (lf 141304358985919)) (node (node (lf 102815008792731) (lf 1144030866671910996) (lf 102815008792731) (lf 102815008792731)) (node (lf 96718788228421268019740704) (lf 891816092325429308) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 134706081079493) (lf 8781713131959281877052) (lf 134706081079493) (lf 134706081079493)) (lf 3244315)) (node (node (lf 123705863954577) (lf 1135023663994601556) (lf 123705863954577) (lf 123705863954577)) (node (lf 1794253) (lf 8781370829800298774536) (lf 1794253) (lf 1794253)) (lf 13503584176538450182222) (lf 3342675)) (node (node (lf 132503030849681) (lf 9150485872852442087464) (lf 132503030849681) (lf 132503030849681)) (node (lf 12618104422856248573974) (lf 7231970438291049119770) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2089207) (lf 123158389719136)))) (node (node (node (node (lf 1597587) (lf 131954482806808) (lf 1597587) (lf 1597587)) (node (lf 1515699) (lf 1008911876090232876) (lf 1515699) (lf 1515699)) (node (lf 14295834777) (lf 1062934181703188506) (lf 14295834777) (lf 14295834777)) (lf 16846119099)) (node (node (lf 14161240211) (lf 954870335466537012) (lf 14161240211) (lf 14161240211)) (node (lf 139101174472891) (lf 882780301741817864) (lf 139101174472891) (lf 139101174472891)) (node (lf 123710025195679) (lf 891809488611885104) (lf 123710025195679) (lf 123710025195679)) (lf 141304359002337)) (node (node (lf 10478164998020239958042) (lf 131956831207435) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1613893) (lf 1071964470836232243) (lf 1613893) (lf 1613893)) (node (lf 6913040425) (lf 8781713136357328388164) (lf 6913040425) (lf 6913040425)) (lf 3391797)) (node (node (lf 6912548903) (lf 7084387477402337886232) (lf 6912548903) (lf 6912548903)) (node (lf 7449731143) (lf 882780299124572168) (lf 7449731143) (lf 7449731143)) (lf 140753663541424) (lf 3514795))) (node (node (node (lf 1122313) (lf 1144021518205829148) (lf 1122313) (lf 1122313)) (node (lf 3825639465) (lf 1080990366486544436) (lf 3825639465) (lf 3825639465)) (node (lf 6376087579) (lf 7305757417884556427296) (lf 6376087579) (lf 6376087579)) (lf 141304224768221)) (node (node (lf 10268893319) (lf 1135014320964337722) (lf 10268893319) (lf 10268893319)) (node (lf 8523358271) (lf 135800424103968) (lf 8523358271) (lf 8523358271)) (node (lf 70925010313297) (lf 8781650074967428808752) (lf 70925010313297) (lf 70925010313297)) (lf 141303956119745)) (node (node (lf 10551960982613844549654) (lf 756690508969213980) (lf 10551960982613844549654) (lf 10551960982613844549654)) (node (lf 7896134315035445444742) (lf 135805524607056) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 1941739) (lf 9445804931310846591046) (lf 1941739) (lf 1941739)) (lf 3350935)) (node (node (lf 1917102) (lf 8265006121918684200988) (lf 1917102) (lf 1917102)) (node (lf 102157552558725185994768402) (lf 1152996279988125704) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (lf 1859763) (lf 3506547))) (node (node (node (lf 900812294652559497) (lf 878307491728326696) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416524441) (lf 1135039060378615872) (lf 12416524441) (lf 12416524441)) (node (lf 68725987057693) (lf 8707755003485306273824) (lf 68725987057693) (lf 68725987057693)) (lf 9445872513900345131196)) (node (node (lf 10805780617) (lf 1035937878545055816) (lf 10805780617) (lf 10805780617)) (node (lf 1581121) (lf 1112497971423395888) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 9445624781828193304636) (lf 6913040483) (lf 6913040483)) (lf 3260681)) (node (node (lf 53330676293661) (lf 1008905282241953844) (lf 53330676293661) (lf 53330676293661)) (node (lf 110514274869385) (lf 8117261021547782684680) (lf 110514274869385) (lf 110514274869385)) (lf 132507057873125) (lf 3162443)) (node (node (lf 26941189365801) (lf 9150539910550412492830) (lf 26941189365801) (lf 26941189365801)) (node (lf 14295916741) (lf 8191075029336124031002) (lf 14295916741) (lf 14295916741)) (lf 16980549861) (lf 3359103))) (node (node (node (lf 113261375897744) (lf 16106487819) (lf 113261375897744) (lf 113261375897744)) (node (lf 33539064504365) (lf 1080989269927690336) (lf 33539064504365) (lf 33539064504365)) (node (lf 9298167940976811344076) (lf 9445795903220870905888) (lf 9298167940976811344076) (lf 9298167940976811344076)) (lf 9445881521099733975230)) (node (node (lf 120409073901723) (lf 131955758227542) (lf 120409073901723) (lf 120409073901723)) (node (lf 141300197728417) (lf 103362079621180) (lf 141300197728417) (lf 141300197728417)) (node (lf 1099008066820260036) (lf 8117459212916736180292) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490077)) (node (node (lf 123705863938193) (lf 131956831551590) (lf 123705863938193) (lf 123705863938193)) (node (lf 1925327) (lf 7305703361494888349704) (lf 1925327) (lf 1925327)) (lf 140203907735783) (lf 3424599)) (node (node (lf 132504104607889) (lf 8486529186987256873000) (lf 132504104607889) (lf 132504104607889)) (node (lf 14967038103) (lf 9445579727140221845530) (lf 14967038103) (lf 14967038103)) (lf 13872528070710259515448) (lf 16107724944)))) (node (node (node (node (lf 565253) (lf 878294296783290396) (lf 565253) (lf 565253)) (node (lf 2023609) (lf 131956428505132) (lf 2023609) (lf 2023609)) (node (lf 16711950489) (lf 8781641055673546145818) (lf 16711950489) (lf 16711950489)) (lf 68727732019261)) (node (node (lf 5704687641) (lf 131954483036212) (lf 5704687641) (lf 5704687641)) (node (lf 106115557138589) (lf 1112497968739041288) (lf 106115557138589) (lf 106115557138589)) (node (lf 8265145767599913156766) (lf 8781541988576371720240) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304358969537)) (node (node (lf 14832345243) (lf 1144040762276560998) (lf 14832345243) (lf 14832345243)) (node (lf 11953940565910645915652) (lf 135802974240838) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8121000009) (lf 1062958370958999622) (lf 8121000009) (lf 8121000009)) (lf 3359031)) (node (node (lf 11342766215) (lf 1080980469002698776) (lf 11342766215) (lf 11342766215)) (node (lf 1695943) (lf 8781532959386884407304) (lf 1695943) (lf 1695943)) (lf 111830139851395718072385586) (lf 3195245))) (node (node (node (lf 9740205152082650513412) (lf 878307491057238046) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 4362543129) (lf 8412670162993851039802) (lf 4362543129) (lf 4362543129)) (node (lf 16846135515) (lf 8781496943784004911136) (lf 16846135515) (lf 16846135515)) (lf 139105067049149)) (node (node (lf 10671546503) (lf 1008913531800387648) (lf 10671546503) (lf 10671546503)) (node (lf 8523341871) (lf 1112519960582537248) (lf 8523341871) (lf 8523341871)) (node (lf 12987084341976450695248) (lf 7305793462074738245692) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 9482770506747171569856)) (node (node (lf 12819112095) (lf 131951865495580) (lf 12819112095) (lf 12819112095)) (node (lf 1646665) (lf 140754065293392) (lf 1646665) (lf 1646665)) (node (lf 1925347) (lf 1153042459476590672) (lf 1925347) (lf 1925347)) (lf 3522881)) (node (node (lf 59927477755949) (lf 1080987066340999196) (lf 59927477755949) (lf 59927477755949)) (node (lf 14698602707) (lf 9445723832432693313544) (lf 14698602707) (lf 14698602707)) (lf 8389599349) (lf 3408249))) (node (node (node (lf 13691486352) (lf 1026927928699289640) (lf 13691486352) (lf 13691486352)) (node (lf 11585104751533025091634) (lf 1080989268317077576) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 105181121531399715726983196) (lf 999887084515360800) (lf 105181121531399715726983196) (lf 105181121531399715726983196)) (lf 9445872510601273245884)) (node (node (lf 1269787) (lf 1144024269602144328) (lf 1269787) (lf 1269787)) (node (lf 35738221944865) (lf 999897535378866224) (lf 35738221944865) (lf 35738221944865)) (node (lf 1053968771944571074) (lf 1071960072789819452) (lf 1053968771944571074) (lf 1053968771944571074)) (lf 3195157)) (node (node (lf 10625756967207516225564) (lf 131953878761530) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 647235) (lf 6493974564656153624584) (lf 647235) (lf 647235)) (lf 9298240007368016167116) (lf 3293515)) (node (node (lf 1369121227842879528) (lf 7822257249148155150376) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16443416773) (lf 6936768489915630878746) (lf 16443416773) (lf 16443416773)) (lf 16443547829) (lf 3539327))) (node (node (node (lf 1450129) (lf 138551552344108) (lf 1450129) (lf 1450129)) (node (lf 35738221977645) (lf 1144046261780856928) (lf 35738221977645) (lf 35738221977645)) (node (lf 9298154428528259072156) (lf 8117414165925346115632) (lf 9298154428528259072156) (lf 9298154428528259072156)) (lf 70927023841401)) (node (node (lf 981886983952621714) (lf 1035951072684589152) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9445602264933595545760) (lf 1153024870713393212) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 7449927751) (lf 9445624786226239815748) (lf 7449927751) (lf 7449927751)) (lf 3211553)) (node (node (lf 123708011454609) (lf 702645107706527768) (lf 123708011454609) (lf 123708011454609)) (node (lf 1053962173398220994) (lf 8707655911099364409352) (lf 1053962173398220994) (lf 1053962173398220994)) (lf 131407411994799) (lf 3244381)) (node (node (lf 483379) (lf 9150620980841263448104) (lf 483379) (lf 483379)) (node (lf 14430150857) (lf 8191237158922709663770) (lf 14430150857) (lf 14430150857)) (lf 2056315) (lf 878287699444989976))))))
set_option maxRecDepth 524288 in
private def p27707 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x397c26686711cc3128c250844500fa01cc03b8e4b806200bc0e982f31c952ca63a3839307220e347308b291a5e39be03e8e6b839e01da730ce3903aa196c03e859912f12ca61c98e590e8e0e34266807d00e601dc018802f0382073c5944e4b8be6061420680d90d7e08cc2d4865c96530d941b18361165634cc59482f30aa206140c1879d0f3e1e84062810102321f243e587bb181e1bac38786e1011e006c05181e104de03a23d2c1a9007d1d1e1c98e5912e60e441c6836306c239443a38e4b1752397c2a88e6b17491d1e1c98e5907221d1c16f87a51cde38ca3d2c7471cc20d8c1c98e5905be1e9473885508f4b349c25c87a49ce30b7c737c79f0f961c3c7244e6d8972393a3d2c3931cb21e946934e6b8972044c734c7a31b021182730c74705be0e4c72c8973071a0d8c1c4843b1cc234dc69a85510f3e1f2c38781e10382399e03c80151ccb14f41bf4e61871a0b7c1b18e5d0ce234cc2a8879f0f461f2c3d6870f0e6607940d3818b0412043c1484747872639644b98391071a316c62b8e3518aa316433887a10f461eec3d687470f023984731c4c9094539861c6839118aa0e4c62c86711cba314c557836106f20dbc1be844717a204342308463074e0f1c0e780790b1200c46dd8d85064e310a72fcba717562eb472dc43b0ce2396a72ec43b1cb7131c2514e599cb2395466a4e59837e395e6998e55839e394e29e81b69c9739445b24e3d8bb2195a4b9c3631c7a15443d187ad0f021e7c3e5870f0cfa07541c689731ca22e1c17081e1038201dc03e83011c953946014807b00e5392e387838d06c20b840f081c100ee01ec5b284bd1c962e94727c11308c1392e5b284bd07222e9c2628a1692e70d8c71e85510f3e1f2c387867d07220e34725807d00ee070471c81e10cb60b846688ccf099612dc4b94e4b86c638f42a8879f0f961d947258c37097a39361a983b09c970d8c71e85510f3e1f2c38782e11c9306a40f24e47805202040394e3d99a60b8471e8e391a4e12dc3d24e3d99a60b8471e867d03aa0c0462b8e45897a285a721c28f1c83097471fc53d037938f666982e1072234b425487a5098a349a3d2ccd3022a0e341b084610f061e043be878d0f5a1f2c3d287130ed21bfc0f081e50762070403b807b00fa2ea471a803902c138ee66b867119a938ce1b18d2d1c66334271cc3891c6f01f46d14e3586c6315c61b8e33837e1542718c3b103ca38be704876a9c5b17cc2f784a69c5717cc2f7849c9c530dc40e581b69c4f088c2db850a8f371e6c18e4e25839201d2711c14102862f42378c7ad0de138861fa849c8c8b19c425146398c7219142dd4e1f8f921bac6f24e1d839206da70dc5511c3337fc3c142f385e60be41194e1786da385610380189c27073c03c4e11834e0792707c1cf1a293836361857b0d7d382e0e780749c131e343894e078eda1e14702c3ab06c21172701c38b00c935fe1c38d7e827b04f409f82329c0312e41d84dff8f1a1e92252c38500c912862528375094137f61bb837d093d36e62f782cf1b7119de2f786769bf709640d94df98406093410847618ec20da26fbc7450ec937d63dd86d49be71f2c3cf4df185921a8c181426183fe03841304def83fe09826f6c7d90fad17f62f682590bf937ae11483029bd305e41804de782ea0c026f2c08f01c91d163e587449bc71e1c3e487628e331f0c38c47278fb21c9a6f0c24b0365377e0d0850c87db02c41d983ec9bbb17b42fe4ddb81ae0142374c5ed0dd137661fa849e9baf0f542dd4dd58bae157432a4dd3858e0c0a6e5c5ed04b21ba23bac251059207cc17e471d9b961dd2366c6cd0e3937462f786090ce5373e10182a10492176c1084dcd8be236ea6e5c7d90f791b26364872904bd372639e8dc78f861f026e2c6090cad370e1018249042137063e586fe9b7f176c32c473f8d9a1cfa373c6e7019d36f62f685d11b76086c2fe47b38bda175412785fc8d9f1b3c3d9859e9b77136428647178e761f4438b4db98c2a19da373c6e70f861cf2374c5cf0bf9030e06182328d971b2c3744db7840a17bc30a85ba9b6b0ae46d9c60304bf07fc12f4db18fb21dd26d7c6090ce936b629b81b69b570c6c6d4c0a50e92369e3d686e28cbf110407c465b8cbe168c32d43058bb21972180c30504320c026d2ca5515121a0c5454da38246017a6d0c5dd09ed367e12b81b29b3b0fd419b4d9b9b0a13943cdc74b0a4e1b1e363879a9b330e2c0304d979b0636146cac7a11b271eec3a34d91844e0bf21f7c5eb07dd363e0e182150e131c243e1872286730c4419c4d8d870a01823d8c25104ae0612385c7b10e15362e0d0850e9b13069426c850a9b0f01cc03a805300a2030416882571ac935e61a58d789b0b0c1c272801d0639360e272854e9b031eb43c04d7f8a6e0dfa6bec53106fd35ee223837e9af3009c01f4d77838e01d26bac25306051d3e3e887b48e3f1f243a747158416085438a87d90e3d35ce064815c9acf0b543048d669ae31b446b7c7c90dd535b622985c90c5d1e563cb87949ad70ac40ff827104bd35a61d983ea9acf17bc24c86970ced35962f881a10465358e167861504d535861c283249abf0ad40aa82ee9abb17bc2c08d5b834a1442517c23b048228ba6acc1a10a1529ce1fd80b9085517a62f485eb14e5289e15882b3144d355e11a826f05d1) (q (ReplayFast.packedGroup 6 0x2c861c089ce93a71b4c36fc7cb0dbd010e0218001008108a611482fa93a3079436a87bb0e21273e187847707c20f6475146e18f761b823bbc6eb0f921d0a29fc7c30eed133618a853f06fd12262a0853f0b750e9e075861b074e347c74d81bf0c4a348c2668e391d2a0e2430d84891d4e04ac62882df071a3a0c60381cf1c462e8c4e6c0c912e61c4e0ad87058dd61f2437e448987123a9c68e8c5105be3a0c603812f091212a469b4489939a273c4e884890d46274a266cd23098e0e2421d847d0246314416f811f180e040423b83c7071a133409589730dd61f2438686fd03c2056c0e080c91c462e8a266c11f180e023c0918c5102022c747288e5d1746358c064801b014a1b843dd871103c207040da43a781d60e341c98391074e1c4c3828e9d0c3601f40a0807700e600c40178b210c562c9c5928d33099a34d2590c14116422c8c6948d2b099b0bcc0e984cd0ce21afc0c2825b04651c4e692862b1a591c1607583a7072639641c68c0b0256050c6048c571a4e34cc16f84b90226073c74c8e230e0a2ea43c687131c9130261c9838d0c5634a46298c0905be04140e78e23174a06a40f2870f0f961bb47464c0b81d60e9c74e83931cb20e347288c0b1822315c6938ba905be34c26ddc1cf1ce134c60d4835303ca38bc7004c118c5634ac5d283931a5219c4591838d06c6073c03c80150062132425184a106fa16246dd83531b2e33dc19283ff064d302e1c68e9d07260dbc6058d330dc634d2605c36f07260e343158d291a561b8e3388e62874f38e41c483931cb20e44075861b074e315469686251a6230440958c0b05be0e4408289730dd61f2438686fd03ca056c0d380c501921b8c5d34c11872218946988c550712186c6088c0b98163a9e08f8441099e11f2608c39118223a52752c1611d431db4383c7370e0d3046082838d1ca22e9c16f836506c60d8404780c9003630443dd86e10146082413c80e90dd61f243ce870d0a9e07942708e97834e063a608c7110dde14f474b43a787263964075861b074e04ac0a381431822189462b8c0d097a041469bce990dfe1f2c376897298230e240ea838d1a6e399c62d8c1105be04147504ea39cbe0dfa750c9730dd61f2438686fd03ca056c0d380c501921b8c5d64e678876131c3388477093a17cc1dc840107ba1afc17d82170436397c1bf83150a1a073c2c44e5f8a7614e42dd4d3798b2303c16f810512e61bac3e4870d0dfa07940ad81a7018a03245d586e3805201ec02743a781d6186c1c98e59074e1894699843b0dc50e9e21d83a70dc70e241c681cf1ccd0e9e1c683930722394472f843b071234dc62c84c705be11f423b8101023e0f1c60780c9011e006c05286e10dc61eec3d687110e021b5c0f0816103820e9c03c8e9f804200f23d2c3530f4919160a086449d3b18943138d269d37347c3158d1a9d330b7c0af4e9786ca0d8404780e904ba09d40f081c103793a567498d2107323472749c393072234ba748c20903213a3e222853b06fd3a364b98c089d170e246d14645899a1912744c5a50b621972742c3150b753a0621d8e649cf33a042a847a182321e8402f4e759ade1e72720c4ad08c1060e179818481d703ac6668e7901d60e340c18e41027204246034e41820201f471c80731a36004c086805f180e1e861b780f8830703ac7428e79030604ac0a0813906ca0d8c1b08d1f1a3a301c2a883990f3a3904690418381d639e41c68e391ca23a1403e836506c60d8468f8e751746346c2a882d70f3a1e843d187c90f761eb437586e10f0211842548183030a04640628c07011e006c074826f01453a1e16b81e09ceb3a1473a4e7981d639e46664e8398a204146034e799d06043c73c4e8381d633340758e851cf20b7c7414e85837e347a741c0eb1ceb0d8c73a8e818f3e1e8c3e587ad0e1e1ccc0f0828f1cff070473ec25d036939e60758c509ceb154468f4e338f5a1cca3a3c3db08f103ae3a3812b07220e4c0758141027234bc6688e3318161e743e486eb06ca0d8471a810901cd37960e78e3e81d71d1c09583931cb20e440758cd119a630dc0a18bf106c615443ce87c90dd6040c4b9c36506c23792075c3931cb20e441c680eb18aa38cc16f879f0f961c3c0f081c112e62e9c711c0291ce925ce075839118aa38cc3d187ad0f0225cc69282df0f3e1f2c37f874702560e247118b2982020192075c0eb1651387e3d6870296530e4c72c87470256050c70f8e7905be39f40828b289cfb0e341b18c0d16a61544014807b0f3e01d43e581c10e1e0782594c38d06c62ca42a88e77175139ee3e4870c96530d941b08b289cf30e4c72c87470256050c70f838d16ca39de01481cf1ceb01ec03a4e738f961df2720c7c90dd6039c71ac1cf1c8103ae3a38143072639640958e1f06ca0d8c1b080eb0aa238d460682df020a392438787cb0dda3792738c53d0b0d03ae095879d0f3e1f243e586ff01d60b7c0878e238192056a075c6eb02560d941b08e23039e390404780ea9cdb1ccc730c1cf1c85387e1c9836506c60d846998c59181e15440828b299c3e1e724b9c3611cd91d1e1c98e5912e60e441c683630e8e334466b8cd319aa2bc45778e3b0aa2396c3d18ccf0f5a1e045948c37099a3982594c361097204442304747872639644b98391071a1d1c7238b29174e2eac54d8a9f175a) (ReplayFast.packedGroup 6 0x392626887469c8b0e741bf4735887e1cd23a3c3810e8d1ebe1b5837508f11e363c687ae9c870e0418783db064d38ee0e381b5036e0ddc2a0826b00ed38be33185729c4b0e947124e1d87020c3c1ed835b0645384e30781ba9b8306bc0c64dab810e3a2a6d1c31d1b2f36542a746db8e6e1b6a6c1c3811b45358e1a383ac9a6f0d241d64d2b89620eba608c60b1817175c32b4b25861e0e041ed8322964714f470e49cf8c5611823a7c2150b3e1d3c39049cd8cbe004c70949c98062074403a4735887a16ea381ce95072a0e5c6a1428f8f1a097439a828e8ddb1f2c37643a7874e1c0a4b9c973021a044c5e9497398ba041460947d9846600c40e580788efb37043be47d78352010a3e0c31306fd1ed63118a56864b0c3c192479f9986188c6654793840a358a1afc01f06c20d7c1e6846306361e063c087ad0e911e4630986768e6718ac2a8470d839a08ca114c0c9131e094c11480dc84d70814166826a85b30d8c1b0862b05b11c262d8853b0a1a162237cc0770af6128a375c4bb08c114ae102826a83c31bac05287c90db903ae16f81e0808303ac1c7852b071a01041ca8cdb02820e5c7378cde8dab0704729452b808203ac1ca838f0a561b540a08139182a38e40868d388dab0e34075838f008201f471c83970a5601cc00987a11cd634f40868c188a5701040758397072a0e3c29581410cd339546a1452b808201f40758397071e0e3403b81cf071a01f40398077038200bc0188e3906c60d846a38b39167634f40df862b0aa21e7c3d187cb0f5a1c3c3c08461095207341198e8701b206121b2c3b90b750b760d4803a846f1384295404181d6010411b42d99cd2154211bc397071e337c729838f072e073c66f41c58f6a167a020c0eb072e0e541c78363038a010469c8d431a82317c3158113037e0b7c16e404181d601041c78397046d01060e280eb05b201041c7814306ca04140898c1286cb01040a1812b05be06fc1c783630cd20b7416f81bf06ca0d843158c131c6a039c37587c90e1a0e340f081e5038206a47118bae8cd306fc1cb838f06c634f431585510f3a1f2437589cc8083043c16f81bf072e0e3c1b1866905ba0e34728838f0c562ebc01382df037e06a41a581e50e221eec36a80c9008119a616f81bf06c634f43158e7885bb15443d187ad1cd90b660df81c501d60e3c1b18c5d0c5615443ce87a30f921eb437587330f020b64095814317a604344b942d981d60e3c1cb8c63038a317408a8e6101d60e3c1cb8c6305c2319433882d905ba2ad40e28c5d072a0e341b084610952128c22384450252130c3c987910f861f643e087d70cd227244e286a70cba271c2de85f68c8b1e5c37c41c581d60e541c7838d06c607142548709139e35146a08c5f0c4a0b840df85510f3e1e8c3e587ad0dfe1c3c39986450256043c0af49cf898a0712384c4cf038b03ac3848395071e0d8c0e28d451a82317c31282e1037e15443d187ad0e66043c1ca8397071e39846a1464583c2070403c8013164a0404082865f182907161cb838f038a08de72a8d46838b10ec0ea830106c606fc0e282370aa21e7c3d187cb0f5a1c3c3998644939b0e5c1c789731831191616f81d5143234ac2ca423787120e5c1c7838d0c36189423e8477167e352c59e8101023e0f1c4e78c1b1a12023c3228e77176d07160df838f071a0d8c632862505c215443ce879f0f461f243e587ad0dd61c3c39982370256050c5e9838f156a07940f08109038908de7288e4916cd07160ca839706ca0d84147829103fe08dc15c80e501260712384c0eb072e0e541c781d5071a273459a8d411a8e396c0a3814307122c8c31b826b1bc9071610a8709038927360758c0b06c606fc2a887a30f5a1ccc3cf87cb0e1e0e541c789cd18be043c6084d31899a16ea608c2df164b0a4410482df03ca069c0c549cd86c606fc2a887a30f5a1ccc3cf87cb0e1e1e743e486eb072e0e3c5928c11139a34ae08782df03c2070472149cd85be0e340f081c11c462ed4695812b0286306408289cc9a57397434a8699143130461cb838f071a318c72d812b02862f4c08489729817186c0758b25071e0e541c48c5f18160b7c5998b31072e350c1c68d2b0256304468189cf088230540e78e23139a2ec2608c38f072a0e5c6a181bf071a0d8c0e78e2318222ec2695c38f072a0e2416f81bf071a0d8c7288bb11a56340c18781a903ca1c3c1ed87cb064e1e7c270854e9a570e541c7838d1ca22ec40df836318230d146cb4c0b8202041423e844118292c961c481bf072e0e3c0ea838d08762c8c23e847718c6040408f82df1832023c1e38397071e2c945da864507b6341a592c38d1ca2388c09581c112e6078473d86ea8c8b007c1af80c9068a36aa1d3c7ad0dad03ae1d38cd301d633341c88cd1164a333c3118cd709921912578c45d15df39cc3b24645874e33341c9839119a2334c0758b25199e188c71d8cd719aa39645778af1071a302c03e81410c8a01dc03984a1088a392a605cccf072233441c68c370972302c65f8385022230443e587651c020d4c5c38e5100f6050c094805e98230c3c1b183610f3e1df42a7845d09c20f1c1934c0b86c60d346c183b118131e7c3e58764964b0e9c666839119a20e4c66a8e5901d6186c1c68e39098a30dc1c481d51646335c18082e71c892c8e72d81471ccd))) (q (ReplayFast.packedGroup 6 0x9c1c2830f15ea2be41ed82dd06460c9c36986d1067e1bb438f8f0b1a6e336c66f84c508762c841bf85d70c16156c72f865707e2396277ec3851dfa3ca61ed835506453bf677e8bf3023e129277ecccd1e523bf2796c3851e5702240304f299e523c9c63e4f29804e151461c80c900360b74047854518721b4c3768f0b0746336a793c3851e4b01fc0304f23898a11da790c52f0a9d3c7e06d80d30465398e21a8f0b095e35bc7314f1d887635fa78dc3990e453c661738ce09e2f1b943c24f1590b2148446d41d183a2074c119470d83961c32789c145028e08ca758c4af1d613c46225837e9e1f151461c812b028605742578cda9e1b03140ae459f8e62167a785c12f086e0392784c4cf08ed3c1e017803104653c16296837e9e071c140ae4e4586223912780c08f01493bfe1f883c49dfb38745c44efb8a7a35ea77ccdf51def032401e4ef5810e017a723c1410746391a779c081074a272409e8e469de300a4705c3a51c153bbe27f8a20865b0e5c27f832c9ddb14d4775c5330b753ba60c5818d09e20842773c5350a663ad2772c7350b7614d41bf4ee3861e0e0c1bf4ee187e60f1276fc3831dbd39162988e449dbf13cc1924edd887e11042954edb81b2061a76cc38309d213bc190873508fe156c1bf4eab9d56077a76bc1cf1b591f06326863b8c761cd43e085ba9dab13cc7214ed38716021c0304ecd864a0c8c766837e9da30f340524ecf879a0c6a766c44509d23ad2765c3271d93092c2f082109d8f13cc193467b859e185433d4d37872e34da762c4d90a153b0e039802f04653b0637883689d7f13842b145458a8a3af603e8d989d7706bc06b804e9d73071c6d64ea789e614dc7538eb78322063412582109d6b0f5c1ef85ba9d6710d40744eb1885e1172757c33f1bb53ab638f87428cb3384c32c4eab838236b2754c2cb0a5503ce07981ba9d4f0e0c27785670bb20c9a725c71f0da11eee2b38475064d151603e8545071a1eec725814119be336c0e7839500ea00cc66647bb8f76151274ec357005a01423ddc7bb0f86010463e4e598ce212722a2ccdd1cb204e403e85450a5a14bc66f83a51392073c03a8033037a09ac3c987088a8b38e466c807d0a8a397466083071cb2050466d813917e610dc02c812b06d21bc4749c08f021603922a2ce590282336c09c8bf3086e016403e812b19ba04040918e9319b21bd46c685449d37185c1354e95846602fe05d80bf0031151666083070a8a1d82749c1010232399c5f94e8d8bba0f8a743c7451b0915161e6801f0dde35bc6c9877b063e15142314e83879a007c2a4854708c61e0418f4e6f8026014272cce59074a39ba6bdc3a11af539ee0438d8c9cf30d6c1914e7781320062738c6230aa139b61fa83349cd70e240324e699ca60c72733c08f01c9396603e8e5b00fa017472c807d0f8633341848cdd1c72336466f852f029604645f98059086a023c3b087230dca1bd43ce874301ca15443148d8d1982007c1e680a501520c6c056823903fa0d1438d86cb019d396671c8cd900fa337466f852f1b1a330402e811917e6016472c4e638ef61172730c08b1b1939761c2805e9cb3007c72c4e5b8202017272cc30719ba04645f98435079a1c8c3a1877b063e152c2314e4b8732050466d4dbb873e00cc0e080789b3b1cc43ef43c98aa20d9c23043b789da13d42dd431f879a0c7a048c3c907ce02441db4d9b8f1a15c26b4cd6f086a35a40724d879ade10d40748d69801e1c8a6b1c4351aaf023c0744d3789fe082a539c1c900ed1f461a5803c8f9f0e7c0198e0a8f9710ec24f83e5065e0d143a38cc08f930e7c01980788f870e7c01980728f770e34042807700e607240198cdf072e333237cc3a50df11e6e183879a8f7300a46c347098b561c223dbc5f314e51e9e1c78d628f2f0e3c69b478786a2366a1f6c5eb07d9199e1cd8d9c86370c1c18d431f860e0c7a18ec30706390fae2f583ea8ccb17ac6b445f78bca17da2f3c5e70ccd0cc62f3866481c7016407140e980b203a2073c05901cd0cb6184832c84170c2419840e580b203920fec1fd04150cbe184832e8e6f0ac46ab47038e6e1c0a3a0c3a51b751cde1c78e928e631d0439846fb8e821bea390c7c30e411bd639b86f48dcb1cdc37247578f961d5a3bcc7970ef11dce3cb87728def1e5c37b41c58fa207123b7c7d10f9d1ca63e8872880231eec00847538f761d4a391c7c90e451d7e3e487a68ebb1f243c3459f8f72167a3adc7b70b3d0ede3b783b686d31d741b447598eb60da23abc75906d11c963af83688e471d5c1b442158e4a0852390c72304291b16390821480231b140084da3860e0d44272801d1b45377e2f88dde9b5f17bc6d747758d461dd26c4c5f11b11362e2f88d8a9b0b0d446c2433d86220cf219ac311066919ce2f786728cf717bc33d46758bde19d21e2c31307890c8e18783228cf317bc33c4099840e0262108c203042114362f8850c9ab717c46ad45118be21442284c5f10a1135662f88d588a1717c4285450f8be2143a19dc31106750cde188833689bf0c5426f4327861e0c9a1fdc5f307f5389e1878e4a93930e944e445af8b5e389a6bbc6a71b9517a62f285e89ac30c3c6b047ad810a071c09c80770f570ddc0db478b80660e7c6bb45738ae6124c3d587ad0f15394e3a286d29c970e041f084f5064d) (q (ReplayFast.packedGroup 6 0x3dd618d8f738f0211727b8c3411d9d3dbe1b8826584ca06ea7b6c027065d3dae6fb831a9e570e2c7954f69874a388a2b4c7b3031515862b083710ad13d9e0d2850a9ecb02b40a980ce8c1b182c306837e9ec70afc19841d383a604fc03b46978c121a5c32a4f61858614aa7afc179053e0bfa7aec033073e01d27adc60106613d6634a82d30af636ba7abc60f0a560b2c6d64a658d06298615b82ea94bb15dc33c49ef856a0baa4f5c2a51bf109ae077826a93d329744f789eb0a2627a252eca610a42146c52e4a6194ca145c5304de387220ea46f1848e9eab0ad47a9c68d048217dc7a8cdc905d53d3e6c28da31b260d8c3b383ac9e9b14c42b24e41885e39027a5c43b07420dfa7a1cf4316e63c9c1ae4f4386ba3d0c7938c7a9e933b3c3b38df51ded3d1e1d285849e8b0e4c1d64f43867e02447a18f4487730c241dc4f459c7639546424f4381220d7419f8d8d01162c8c71d8c39187d3d0625583a89e7f13842934e3b804e3cfc69b47ad8f5a38ea79fc71f0ec61e5a6bdc4cf1af53cf6296861b0ac93bf608c8efc9e771c8c3ce85509e730ddc79bcdfd093a0b5433a4f358876336a799c37d0ac53cc608d8f2f888211e277bc01b1ded3c661ea83dd1dd93c4675183aa9e1f036406882329dfb04ec0c04ef986d2360422d4eeb8ad2158c3058eea87c30e8c0a0807287b314d429983e107b216ea767c4b907550ee669b852f07713a8e36d876c9ca733bc6788ce919ca19c41d0843b0939363e33884a096432c841054d7b8c8e11da66fcee70ac533763a9876699b70e8c24f4cd98ed60eb2666c4350ead30e600d80270f4e3be43b34b218a2e35e22a2c311164102460488545187233641c48ccc99b32ca40484ccd82223362660cd9b0e4931f676080e897e7183c29542b98572363a0a2c14500e52bd61b881b68eb713642dd455b888a156a274c445088613a21dcc7530eb1024657a809119820ee43ad833f00f61ee41a18ccc971339441688e2296430e747514af986f606ea57bc3590f730e7c01683390f720cda579c02d06220d64333475b87720244660854518721d6c03d81c519b6273466c8a738712047c02f49cd879a0b943c08eb08fa3188c25d84648eb70ee43ad87cb87120b723adc3b900f62fcc04780911982151466c812905ca10d402f874306d635bc728812b01c915f621d83f50afa0dfc26e833c8afb0fd4285833c87730ee40488cc10a8a30e45c480c906a20f3400f82e50a0b1d243a68da70db612fe25f80a4874f007c0138345074d12fe005803c877333641c483b917e60f4608f806487730f44019839f19b22e240488cc10a8a30e41dc84bf06220e2421d837f09df10ec1fa84c5067a15f424e43b98a8a30e45c4809119820ee425fccdb08721bbc6fa835109dd0ee604783d100660e7c1888cd9171212fc36983b909df33641c4854518722e24064804303523c9463e44bf88760e242a28c3901920244660801f0dbe1d1405283c707ea131424e8477093e0b546d78d850c8e33721e8cccd19b212fc66d83a307a213bc08f8143139913be6668545187202446608b89068a009c00f8ef70da61d1436f80c917e6023c0518209063a13840c844bf8a8a30e40488cc117120d14013801f1dee1b5c70f86d30e8a1bb41c480c908722fcc08f844100be01fc63e84bf08f20f1c18d44bf8a8a30e425484cf1e32058221cc08f1e150f465c48027012233041a285451872007c77b86d10e3e337c1cb832f07ca082c28286d71c3e1b4c37686df19b20e8c21d83d117e6047c0a187cb01f6129c26382cf8c2a0b3c33a43d199b210ec1d184830712151461c8b8901920244660801f15e62bdc04780a5078e0f441e584c508ee127c24e812b028e182433a815d01ca19f421c84bf08bf1e543ad43b9867e199a1d3cef71ca60b9600f8ece81230e1404882dd80f601820e2c3a302863942048c09100660e7c2a28c3917120b7466c8385061e2bd457c81c51ac20c8c19b8339078e17741dc84d90b76199c66d8efd1e222fca0e2c355012104c61d3815c81232e241c28ccd1642024419183c70a8a30e4064801b05ba33641c28af515f204c466f81c505ca336c75880270efe37d43e842e5861e35ec29d85391d69071601385451872032400d8bf3011e02946d386d70fa104c62a28e5918710246666854518723cbc2a28c39067e006c66680271dee1b5c70f86d10e3e1b4c73986db0612032416e8cd9070a0c3c57a8af315ee2be47988f0f14e631f477d8cdb072a10bc257832f041602440ae816107d204c417382e519c2140c27e86c5038a3374298858b06fe112c22484e9064e157c1e3861b08bd13a627484ef0b750716257842f1d6211841e7861d038929ce03f8a729e63151461c833f00363bdc36986ed05ba33645f98e351ac53cbe72c8cde9e2315047884e59804e006c1a58e589db3136c29d8eb4964333345c482dd19b23b645904f299b020da277ec42f0192006c047812f03c23a4a76cc3a519be0cfc013801b0a8a30e472ccef718231b4438f8d3696430e1419183c7004e006c2a28c3906963bdc36986d11ce61c7c7588cdb074234dc66f455b8a820dfa16ec3851e52387477e838515ea2be416e8bf3023e1104187837f07b61d1c191832708fe133c76c8c1085bb2e242a28c391e4e31f466680c900363bf404785451872) (ReplayFast.packedGroup 6 0x28a74dc3891e5d03de07b8e9a9bb700b46ed4f1b885e3c6a818c3471a6d40be1a58d368e131c242954d9d857a181412f8d9d066140b60458d9887ef0fdc24f502b8c0618ba13dc5c704f540a62f08df884f7152c301827b0c591b9e056823f0dce27ba2e2c5c503f93f262e28fc8a04f0b4c33c50258d06408e30085e6a04317dc31790118ede1efa7a9c5bf1ea54026325847ca00b0b1c17f424f849e0842800c6530ac91d666c987588fdf1fbc00c4ffd827204643d0805f00260dac0394f1f85a23c7a7b4c5d10bf9038e80780e31d022e7274fc12b1d253a060e78f689cfb08340d8818a8ca319442dd40e584661c3413181b48127024c05680e49c9700cc00c49b7818a3a7a4d9c3111d010abe2dd8e5f062a3d2a155c4b9075d038e07182af1801038e7f18c91136e312c155810101c612a408f811d1a1a331c06482df02c2387c3b489b2855f26dc62582ab01c612a47258cc71cfa0abc6864e7d936e312c155810101c612a421a89b30eca1db4739870708c24044313812f1a3213246894e4b8202049c68684351366006c064808f0eca1db473986df0dda1c1c23080a31ac6058430d820904ba0b5c15349b780fa018407182ab1fde33ec08c8c010246343408083711a0a40143cb42ab8556312c03e805c935f0dec2c442ab8556038c157cfe3099e1662155c0e3095234344d987650eda1b7c37687071ae601941b78fe3192212a40959001135e331c00d80c902c20b5c1738d190d5a0abc155820904ba028c6b1808d01f230024d7c4a92015038e804807d1a0a312c4d789b70256038c68684b913661db4383901100c9038e80489b700d604ac4d7807d18963f8c64880650202049c08f8cc718020b7c064808f02b61bfc3768e7d01c526de4d7900900fa312c6828fe319223ff468680650202049c08f8cc718020b7c0648e4b02c21bfc70f86ed0ed210e41d88d13069226dc67d4e4b9a0a3f8c64884b31a2626dc79a8cfb00820f940138349065e392c77b4ffda01201f462589b30eda1c1c68284b9135e3f8c6488065020240447fe8d13025e300408e8cc72017032416f81609ffb3f8c804807d189626cc68289b71ffa33ea4dbc3a3006626dc03c4ffd8ece37d401383491ded26de1fa900b067926ce6828e010f2e3fac19f8ffc935f402403e8c4b1a0a00dc7f18c9106d60dbc1c4805b1a1a12e480089b3019226dc0ee89ae936f312c25c89831fc626dc0b082531c3e03746f88769017212747f58d12935f312c0648983006e3f8c7e189ae9ae704446b950099fc601841b89009036d407e0ce81b29d47009c1a48ea2a03b0e7c01987c3066e04ac1f284909d473a8c3cb501b8192312a80cc3b1202f1d9c80acdf5202703240215011820235ca807cfe30b25403629e8588a01715e42c95009839e164a7f8c0330ed63fc43c683670add39b61cd8e6ca00f0dc40dd50058eca1bb46b1900384ba06ea577caef08c1018e03f8062a00304040888e6b1a193ffe1bd80189ffb33ec7c38d129ff7136428449d393a6028a7fcc0c509520612751cea3007d3046013834b182235e27fbc12100b91b8e1d086e29feb06b40c542658a6e09927f9c4f109d616ea2b9c07300ea04ac0e085729fe30e7c3b587630f1a1d74249848f02560f9403c833d038213e42ba4fef82ee05943e14fed8cc215d27f5c4ab1fd30e441d74f3386de3cca590c01d0eca1d8c3b387450e3e37d4590831c9fcf0e4c1d74fe5869a3e447d14fe380fe01840e38af49fc30e2c0314fdf85be079273cc3851cf1273e08984af085e273a7eecc090a9d3f6e00e834f06353f66014807b1faf388c5c48f1e8ab30e1c1be855908fd082e013820a9fab09440d94fd380e60614017803105e53f4603e8fcf82821f0a7e6c31106aa199a6f0c18d032206846f04fcb887635ee1c38d7a8ccb02c43324fc9847617da7e3c38506453cbe08f8f2e9f8b01247e1c2571f7e3f0611681b29f7f012412b80dc9f7b050c07f4fbb88760e6c24e4f119e2200f27dcc7b708453ede0f581b69f6b1d941d844d789ae1d3a4a0c033073e0cda49ec10f02c124de4a0893d0a4224da7d9c34f07553ec619f83ac9cd30d341d64a1b8b8617da50ac49905aa19e2508c389024e0192507c5e5048e02b43904a0b876e0c9a504ca091436283c1378a149413282450882791415282613a8283141102de00e8e691f5902ce05b80b300313ebe1aa8b249f5b0d3c00e803c9f5708146f24fa986f200627d3c6f10ed13e963b283ac9f4713941a6831c9e9b162c7a64fa184d63d840c24f9f8be617b421245298d8e14a27cec1cf06fa06da7cdc0bb00313e6639a864307ba11ea7cbc3dd0e693e4e7c98f95172e0d0c5d14f9586a20d2c67a4f93869a0d1c1a98b949f2337dc1d64a5f803e0c6a4fcc9f914bd3e3e36687d49383146c4e04f8d8e4e1f327c5c38f07593d3e2f885ef0b0533667048cd895070d3c7a749f993f228042918a8293f3149428f89f894bf27b452f852114cd0cce1fd833308553e1e1888f869f1314bc1c98722892b04ac1f284949f0f00cc3334f85805a3e0e06b8f81810e01427b8cf7106823dfe3b2874505c93df621783910ead3dee2008336890312a423dc47b06de120278fc05100a6067478f47b986ae1ee27bccd63015209e42314e93886a3a4a7bbc5370375061e26982f7030d)))) (q (q (ReplayFast.packedGroup 6 0x427c5518345163d427e1a78341153d41ae1cf906aa13b2c742f885f3067e00a419d909b869a0d0c58f4ed1820e0074064808f1da11cce0df8732a1333e445d7509586a22eca838c35116f1197e21a865e963b41c41a6909515420d1458e9097862200cc70a509580523854188909386862c72848c3c7079a2ebc2628e9a9e7714bc79d508f939e3dbc048465f820e1172033c0130712047c32f806700bd41ce83984cf0c6e190c6eb8e9a9d83016421b8ec087ef10ec1c484c507462844032806121163cd425183f707e21e4c04c81bb06f642360da80690031422e03581b7036a150413550899f121d8a843c4c5071210ec0938478a10b0aac6b48762a107111c0a183a3039e01e403b8013002a03e402d8e6483c3032421c8103011e0782840c12f086e124283fc059086e3b0421c507da0fa079270dc9cf0c56386a7b7c11d1ede019283ecdf30e1d1ca639486c4a0f3044483c507b8cc6296283cc3cd1d6141de08f844101f541ce1c4811f1f2f133c7cb504f80b2413a838d07106d60e7c1a682dd20dd41c619f831720e200cc19c90731bc339546f084d919ae41d627b85df031541ce19f8fd881eb0b3407a8148a0e30cfc1a68fd920df0d0c1a88ba29fbb3f747f44f9788fa3e5c23d4145805e05123f6c31106ba1fb2836c36f06fa1592835c5f10be600cc19e4f73879a3dcc172506985ca1ddc749506787260e3c5d5506596e212dc5b4506385ca314a830c393071e316282fc4990936109282ec4ab096e31ca82dcc6b095631c282cc5f106793b961c38ee4a0af0e5c7b65055804e2c82702ce052071414e5aa8439176141461c8904f886e1c8a826c1a70085412e0648ef70016028a60ac435085e3052073c437025e039a156c203040a0ab2824c207040a03f2823c4b3097a3542822c3411f1541060958661092540ce0d8804ea04b177c6fc4ea983763aa40db429b83220a6c2b34fe989663fa26fbc31b1bee0ec2800c5370acd3ff61b7837d0acd3ec63b28fea9f5b0fcc2dd4fa78746050403b4ec3827a3b0a7d1c5f3018208ca717c3991c5d3e56331897a81e70df40794d8780b2361a6b4c0591ad11b9e0a886e69f230e241e840b7869e02da7aac5bf1ea938ee1a98e3a9cc7041c73144ef873613ba741c3671d053e0e1a98f948f5b02143d64f5f84923d7a18fc01f063d171611d85c49eaf01f47fe4f41856e409214dc29b1ead074e1d281d29dff110c77f4d638216358a6cbcd9706393c7e1c2832693d7176c4f54eb39c0a0eb2742c387200138166fb831c9ab30d3418e8cf19bee3d12676c34d1e89339e217849099c3177c27b46678622199a100c20103fe3aca66bc4d91ab1332e25b83ae988303240514bf7804e3eb25c9cf7f1d9d2c061c7834904152bfe21d8f22939b04444e649b78a6e098c0dc497780523e0a2acc4ff12ed0eae670855907562e4c57f838f136d2bfe57f87650e8a339c2ac83ab17260d6c665801f1f4636646784aff9f6215666708ce719ae15645fb83ab17262c0457f802900a2035c6208fd9074633b46ecd0391f4e10e2673c3ab00f62e4a66bc3ab172601ec048855907562e4c1a3834d19ae332c7d78e9d1cba035c0944c8787360dfa4dbc35919ad15661d58b9300f607147fe8ced1882156471189b700be0e241c5809109aa12cc7f181cf0b2a25c24dbc3ab17261564728807b1ffa00a457f8b011c463c7c19f8c41038a33b4080811f01da339c4e68ccb061e00622acc3ab172601ec1b580608757156462083ab1d7a33c21d5c5590756410467343ab990e332c1e68559188201f41d58c87199602441a7801d1fb61d346c986db0ece37646798ced02820f844db81809bb302446438ccb1fb6364c3b38559188201f40808e05095633b47e7879719ad36be7c882e4875712a46438ccb01220d3c2ac8c41003a01f46d787c319ae0e3c1d587650e8a139418e4daf8ab2310403e8da982ca0172233c46706fd33ce1c88f40936710bc230499386263a124c0c517041515666708c8719960d3c8228ce70712156425484b319da10ec4c08bf7023e11e41e38fdb0e9a1b6c77b802719ae0e8c0a18dd8930303246438ccb003a023c0818981078e36a47ed4981990e332c1a7904519ce0e242ac84b319da032421d84a9003a11e44c08ef70dae02dc6d3903293030084013814719ad15666438ccb13663ecc3b287451fb60f1c3b38df50dda41146738389069e032477b8043004200240138cd7073e051c676855908822fdc21cc103087115661888745190e332c1e3801d063a0e241838b0115fe0dfc2968757086e2fdc08f847f08f2182c2ac833706720fcc20484dd0b7626042ed80a1132515666438ccb083a106c6c2852119e215644d4414786220e7c21d84c507ea0dfc6fe849d08ee13bc0a38dae936741146738389071a0e441c7839319da335c4d98cf2a08b321c81b8cca9c0b0d3c7ed87491b2636043b38e04a06f12e41a7801d079a0324703c1110dcb381c36d86e5097d321e04883531b1a40dc6c6904500fe321a822d045019202441d687671bea1f5a822c09107220e3c676903d19ad410e0648f0182063c02820ce39188140fe1a9896aa07b00cc7e6503b893219da1dcc34b077140e625983b0a06f01f46204ec787063b1a81ac74d0db61f5a819c4e10202047c5fb808f1d22028a797c2090202) (q (ReplayFast.packedGroup 6 0x3b406380e8863718ac2aa40e981d230a418d8431194a0f444e68ca287a332941c48c2908be0f445f2445f94220244082801d08721bbc6fa86e11b260c74270904a886303a4614831b071a139465140e9863610c422f80e918bd154e2978f1a81d3318418380e918ba0b943a587431bfe3954631852f07321ccc82780911ede2f4a074ca11071203a41e88bd28a0b0b8463240e998c202440df801d060e016421b8109011e3954631852f07320da46cb87251e761bc42708e0901d2063413a8e1089cf1c1484f445f863610c4699845e89c71b24362445f9a8203244e68d3b0712284404882df021e10cc1e88c16886704bc38984388863260418d8505156a2ac4241801d0c3e317417283cd0e961d246ff8d8101262f4c7b78091037e18ac08a846308ca0d9c21984311ce2154c26184e709c6117a049c2e50e9236046d387431ade0f34085808f086a41a46b180a508ba118c04982bb0c4604dc26186fb0f31187e7c8861f17a5274e08780a493030c6c69985048f3714b480147878a5e0e5c39146438a5e0e5c3ab461f81be0fda282c31b18c20e3469d84e5803a032417283cd022214121c6cf9107ed0c6e00f8317071a0c6c3a18bb316f22d9c1838e55176a14bc2728bb1209e2d547b78091037e386c84c44e5976a0e8c3cd84e5219a2e8a18dc31706360e361c68e55176a0e641cb8bb11bc22e8a18dc01f16ce0c1c18d8e55176a187c5d889cd175e2ecc2978f9117622d5476090528c3f42441fb82e5175d13be0df83cb8c563cea0a3c2c90cf1031e0768b1d018e13bc72a861f07260f2c6188147196212e47438fb4828f0f2c1c98c31142232140a383c70192043c867414787260e4465b838f028e327a30fc4ef018e395486083cb860e2d7c5c083930a5e0f2c5be90390ec6413c5a68f91139a2dea1e5c3930c3e2dec1e58fa48c3f0e4c5c945519efe0ea21e5c745098a0f2c52f45079b261d9c7d942af8c6e190c15744ef818e39542774493825e10dc24944ef99763d145bf8c2f197638ec64e801d0eca1d1418e84e109de40dc65744ef80660c446178b7f071203244e941478712051a1e5c3c721850d8e283833c83bf0e447f240c789de0d8c5b880c700660e7c0ef8f4507620f2c72a878720b50f2e7a28a111caa30fc0df8a8283bf2dc485d84ee818f031c3cb8f451caa3162063c7650e8a031c831801d1e69031e00e87650e8a0c7427184e709c23f6c3b38df50ed638246f98a11008239544c0852f1f762ab45558c37037e15440c6861f034e010c01f81e503be0f2c06680c7004a0acc3a74fbb803a1d943a28f35863a138486a4981803a1d943a2831d0ec61c7c4c08c5889df0d8c5b884ef18d23cd462b8f7f1e8a33cc63a8c6f076212a425b8c7707ea19c4250812b028641a45ec44ef86c62dc47dd8033203e3d1463a8389075a0e442778c6ea03f28441c4801d0eca1d1418e84e1031a019403081912116092c80f87c89f77315c79acf351e8a395463a4f35804e00743b287670e8a37d418e803f1c031384863498193023a8a6c2c3a5039e1d0482080789a67032481a8d848afb0e44854414788760e7c019831107ea13140a3857d1f763cd423b822d04361a4c06e905e86c72dc418b8d331caa0d8c85d87971e8a40e41d68e011a52353c1c68de09fbf06fc7ef43639caa34cc5b88a1121a23d1481c83ad06c601040648033062228441c4801d00ca274c2708d97023e06fc1fb8cea93a7063403281910032069c0808209011a274c02150d5a18e3a8a867c01d0a0a3f6a277c31109dd34ce5b88e551a66433c7a28e011aa5434e0838f0aa19f1d943a287671bea007418e84e1219d34ce508838916e243447a2903919de355416f83a30f2e34cc18880330afa0fd42c9821b044e0cf40d482fb0342278a868d00d16e1433e06490c70085430e74d83f6a0970324825804304123a5a5b8d0c316e22da472a8b6f19e333c41724f9b80b23e6a791c4ab16d52dc65b68e5516de14bc1c98a1116c206fc7a28389060e1d943b18df30e8a154452f8625078e2dc479184cf16d63a6c8278b4aa19b13e4865c0332195430e8618e55062e428c1c683930722419c5e18de180663784865c3f5067943260df862b0a5e1542863c1a703193c8e21d861b1e4543160df862b0793044c1e450c39caa2f1c7a287650e8a1bb41728bbb0712019408f8b5b07ee10e45e044ef89de3d2a860c01d1fc942fe00e83931fc942f61d9874e8f0f0fd419e81a909f21e1a85dce870ec942e601385aca0a30164828500d8ece37d406487d6964308340c845ad96421e5a076c0d30b5a08c403d802900ba01841b5836d1ca2006407680989b37073c806479b89fe1396272852f063a365c3cd874b03ae366a7cdc4351f111eae0959068835b37fc2aa40d3835a1eac014807b01b6034c0e690ba835b00a403d804f036206b43d581cd217201841b5836d1f3639423d5c7ab1c4542ee0e590b99c2e08ca85bc41d082e11da85ac38f0722326a859c4b91959385e70b8060a1630e2403050af840616a42db84f7031d42b61138148a15706c40d68232a15314bc82740eb837e03aa853c4ff14c503d603a837306ee0e8c00c81bd00e202ee05d80f4a13f04bc84f50a5871e428e00f8fe4a143126c35f4dbb825636ea84fc1051d31427616982c50d7d2c7658e909d20d6) (ReplayFast.packedGroup 6 0x2b0c110821705f6081410189b51452265c3238a3d051628224cbc2051552085c1128a17152203740648996936b2aa450684b315be12e456e8ac30442085c17d82031ce2043c4da811f07ed39c65548a0d09722b7425e8ae91586088410b82fb040a080c13b8e710c8e2822738caa9141a12e456e84b315be088410b82fb044a285c54880dd0192263250bcae1142738745798acb214a2b4a506cac30442085c17d8205040628345168a3b04ee285a506c20504062834515827f14252836101826f04e22832733c029003138a60148cdd159636640494e11820e4212004c009001a3e22098c1310085021608980849bf713842a64de189ba142a6ebc5df0b75351669f84af1a890f161f983c49b473e6c3b14d8b9b163fec0c646518ca21d52326c37f0c9a3bb217acf211bfe0bd26cbc3c71f8d0f1604b83c499b7111c0a18cda9b2b025c77f4d8f8e3e3556013902e9a6714dc7714aad87463c72375c435020e1baa1dcc027072e0ee2232c623155902163158464810706bc04280290106071c07a4cbb997610e266ec30f1c2932ee840878f8dea1e3a63ec4bd075d30867c58cdd1a6d30762d98656981330247904be7869a0d0c68f414587460512119cabb157a08ca328c78d0add18fe31f865096e312e48234b59897634e2533ca6714c6146c4f643c587aa0f125abc2e50e9236046d383cd20d2023c37d812b1ff202925a4ce131d512d1e1d584bd096230ea5a2c5610c9e3baa5a0c37d08fd2cbe1d1814300e5031e10180c6963b37b42f34ae5816a0372571c34d20dd2ad61a6909283f30d441a18bac810b02140e381f88f5b04343c682f58ed63d120fcc7ad05ea07e2558c3691b02118a19dc02d06752ab6297854c955742247a2445b86ce116a52fc62512f128967b583ac93930f746eb46eb8c461baa4d9c3cd177925de25789b28f5706746fd40d58052020406a8ef28e9f0ac43a74759872a413a384c1a918211c0e1ac89768aa30b9c0b043cb862a00620efc4c91b1d04e61a18d20821b0e4c0ef40c7849208ca049c0c701260cfc09c897720e2031c049833f12ee3d5c09c810d16aa0d14603831106bf00cc1cf833707f20fcc73b410d821a031c049813906be0cfc4bb8e390aa20d14183807d1fee02440df80591eae01843c98e2906d60db41b881b703763aa40e682050b5616cc761821d1cee00cc68d8d210e060f2a2a8c05900fa0c1c5da8baf086a3fdc04881bf0c563cec02083991fa22ec21afc0c701260cfc4bb81392129043609c8093018e0cfc4bb807d039e3d7483740d38732413a049c0930e12031c03e81391eae38e45f28c131caa1542049ce5501be0164063807d0e1204e40a58ff70122034c21a810d0c5601843c98371003e024c834871306be06ec754848b1d0619ec3078a2481a701f47fb80911c7234f46518b2f0a5e06fc0698da3175d154660c8ff70aa10d7e18382e5022a0d7c3ac47098272031c03e8f571c72305c69d87ab0f86347c3848d47072e10d402c830705ca1d0c6b787230f371e6c6b147099eae305c71c8d3b039e01f43e18d1f1f4e01c403b8d4100520e945d98d470e2641a417284870e111eae09c80c71c7234ec7ab87ab182d1d2e1d1814100f11c2675690568aa3024429782e51b2a1cca09cc34d0271077e29785708273031c09c81df0aa2074c00e807d1eae38e4384839101d23fdc1838cb117ce14bc8278743063a13840c680610322092c1b882110b463aa2384ce391eae077c2a881d300fa0c1c7fb870913921e4c3a58be893932b945738cb7190a0e8c0a084cb07c205147d3862b00621c3406c81830b2a32f432d84b714f91c2671c87931959077e2a881d3003a077c03e8ff71eae272452f8f45075a1c246758c210c5604341af4a5f9efe272685f8e390f26353a389c2e50f021bea2a8c71307220eb43b2874505ca0e441d687650dda38e47ab807d183a10dc2a88d270f8604ac02e81011ccd26060e68f0f03051c4e0e987130f2633c46aa47139c721e4c6a641d38e2600cc0e9470980fa3f447bf83ad1fee010237dc435079a042c22e418389a6060a09cc0c70272395437d870917020c1c7ab8e39169a2dec3a5cf9b0e860b92384c74b018d1bee5bf8ae301a504e637d8e5502721d2c4c083930722419c7e88bc2827301f43848ba90f8604ac09c8e3916b641a45dd470992ee0d6459380d28df70e3c37d874b0e12260603e83071eae38e47fb805d00c204041b88793130203a48018bbd16ae14bc02c8437011e31f24c0cb8d17862d645dc81bf13011e4e03e806106d63fdc7ab814109961e4a4c0c059079710d41e5479380c20dbc1b884a30376185475447098652074e03e83a503a627240e7807702723fdc71f87930e111e662f985ef09411d2e03e8f571fee1d2a18dc1bf06351d2e06985ab00c20dc4754471380fa382a37dc713065201f418b86fb06ba39542c9896a8df71bec2c98329005201f406b804f0df6362c6d580d30bde2d1c5a084ff095629e454384d30cc62d22392c4ff12311c4e194807d062e1c4c2c9872517820d745e383e109fe00c42878a628e4b391c5a280d28e2701f437d8bc1039e3e9a37dc07d1de11b2625b83b08d8b05040e787c88c3f18ac08684608aa30e4485c40d581aa40ca22fc2c505f910c614a81ba87a317b421440e989560e442a840c7963a))) (q (q (ReplayFast.packedGroup 6 0x260e1c58b92878b11241e247b993161ee2406c03d1565202e2db8b348ae70e642b9478987323fc225fc01b097d00ae0158090855f18441bf41839cda00d426c8ec51d6a11142a240578eca0aaa015c02b00ae2e3c7418cc706ae0e7c57e8afb1fb1015e0c18c3d00563a0c663830f15fa2bec1aa839f1f0e250419c8551072212cc02b8ce5085e0e146b08fc709b20f1c20183fd1d6a04440648eb11306202c406877b02521c8c2258f0483073a0c663805719ca060c2a884ab085e0e440158f5700fa2fd43e1812b1d261bb41aa87892039060e0158e83207a331a02bce83198e3ebc015ce83198e0abc0158f2d190500ae66983471d06331c1578e1d19ca0e1473c83c706b60e3c0ea83ad0eca39cc376802b187a044425c8eb108ba154421a81c517e900ae57e8afb010e3ab406b8f8112d62fd402b819f00561664749812b03050abe1578c3d19a62e3c7418cc7003626547308c82855f334c5c7802706920e3c7a48e83198e0e146698afd15f633945c683db095212cc25e855107562bfc72c8cef1ca60fc415746e3888e050c3714c3b87123c925c6c091004e3e2a5a3c4390966040c0648f0285f30be476d45718a5e0e642b8478786121e1a2a8c55100f62d1c6cc8ce8968f15442a18989198a15444c2c07b1b191f5e4c4878b80f636622a8c091171a1e2c03e8c3b1ee215446688027071e1f5c7a48ce28faf1544668898519d22e3404885ad1daa33122a8cf710f1601fc640807d187626146748b8d0122381c6628fb519c603243eb8df50ece3d141d88ceb0aa22d1a7dacb8d0f1601f461d8f710122381c81b8cc49f4b0d5476f4fa380fe024a7c5c01b01923c42703cb8d01220d547d78fc719c6006c06483c70972381a7b8cf8b171926164c28e5519d526163c58b8d00fe32040d480910f162e342a1807f0126331403e8c3b0ad6261471d8cd0930b02441aa8faf1ac23f1c19c894119c6032466b83fd080612e44c2478b971a3dc43c54f7b838206da7b8cf711ef63b5c6754f7b870a3a0c6624f7181220e141c48cc519c60d3c67880909c170e94705478b81223dc46408b8d1ef633ac71d878b19a13e2e1a980909ef73dc45918c809ee32e346c68cc501220d3c2d687ed19a21f0c04885ad19a20e7c0ea809301ef3ddc29b80f706fd3dae5a485669e230e3c1a48f109e970ff44a04f3b85ce0eaa79ac4ed1d6938fe1eb83229c17382c29e81cf002a0dfc03b80f71c7d1f5e1a887d69e3b0e3c1a290549e370d6c0284b57803e2d5a787c4ff0a5e0e5c2b84eff8af60b4c33a4ef5858a0b440c24ef39dda3692778cda51de23bb63438eec9de319fc52b4eed8d1a2a32775c2d11f453b8e0f3825108bd3b3628585b11d5115fe2bf81a51bc13b06255842f08ba36043b48fea9d5b046477a4ea587e61132731c08f1cc53a1e2708f1e9d073f8c0494e77a0da11f22c2c3a10b12161433885989ce3136475a4e67861e3b32643c4470622321a597c029165d392e19f8b249c53050c251475b888611141be83a10ce2162c7a685630b0619043ad4e1789720aac3b28e731be643125c9c6491e992c5608e806495d31ad46ee4ae182a227ba26fc53309bd2b7e20a8f7a95bb26742098a5a8b5b009c1c7834f0b592b4e18783811e951816302825e8aa30e1c3238f4c878312ec2a840bd878202f404c4acb899e4022554c03d16112a9e10281b4867300cc1cf8338952304847014a3d82423f82519c531070e3d2a2dbc9570b6d262604180928b6f2624570803d011616da4c4c98914122c52514c3c71cf1285e08c805e86c312e400f8b93079a0d847ba403d807a284e014807b1c2d28361c78f7094130754049403d807a07544dac223042e080c0d9818a9333401c0304047808e06ca4cbc01b132b06a4751498999ba08146c6895b80d206d24abc2051eed16de2db85a90406363427b819092ab0d4c77b4933869230e2497c7631fcd22de10184f3032100f67f1803c80cf3a947d9403d807a2a4403d8e28807b24bc56f88b709522aa4103803d06922b4c1888e4a807b24cc565830f0192006c1038019004200f43698df50dda1d9c21c8cf3154e019c56e4933872227347d98add0eca1bb421c8aa71263047c4c4492f955224c456e892f152224cc5698951871e0d240138f48926700cc554892f152224c456e90371f9a2b2a497c92f071e0d1c0148cdd159624c456e8b93155124c626288b6925f2bcc56948b7916e088410b893305f62aa41128205040e24bc4ae895b0fd20564498801900520372497c8b70442085c49982fb15862aa4112820312a2255c4aa8159125e38a406e495184ee09bc4a84933916e24cc4c8c1270712017a499caa915ba12e445b85a90b7224cc4c58acb07c60f344b6498b840e0c3c7334933916e2aa410b8225152203740648932916f2aa410b8225040a081c45b8add097201ec54880dd0192203c846498988824122156c1270ca60ab245bca111552085c11282031586283425e84b909662ba456e8adf132e056445b826f04ea09c44c580dd1311262e21d82031c3a2bcc5658ad306820e245098ae10c8e265485b8a32916f2b0c1028203116e264410b822500f6037245bc217044a0814141827f116e2b8450980dd131522de10b8225040a081c32388b7133203740228018932f2aa450684b915ba12cc56f84bd15d2) (ReplayFast.packedGroup 6 0x1454291851f13fd06660cc85190a3a27ea0ccc9f70a4a2a020c2c52110c5060e22c845711c503d601880f480270934161801303060bea009c2c3049a08442d080c70bbe0614009818d033a05ec0b48070830b05a40b9824d042216842d18f61040603e41be870d036d060e126821101ba177c6e04133833e0062066c07b0f7100460488183038a308c1e28c791cba04645ef808f00b2199c5b9801b030a15446c18c7f085e04045628ac1072212ac3268fc7078e11743bd877f1ade1c7c3ae86e11aae3a4c80e80a5057604cc63d80cd0612009c58087590022066430384e2830b071461184cb0cce060c0e28c231f9e31ec5b9809106922b1c56184f11e860f847d381a3074605140a08fcf030a06cc76181d11dea0b4c28784a1081a299a0c2c7b1030a299c6e689f8830b095412d818489e3199c0c181c518463f3c63d84f118f20f847d381a3074605140a08ac715861b947a183230aae16642c982f30ce22bdc0c24557864a155c73346e586de0e0c37c85928ccf060c3338d8d18f1199e0e28c231c8e154404881c5184636ac63f80e9038a308c0c1833f0682376c63d41c5830607148588c7e838b02440e28c79078b024c0c18d98838b060c72e8101097207145b9801b01920d4c372864d1b2d07160a581831cba113c09481010f72071463d8551216a0d1c76787651ce628a4758418380f6060a1d0c6231c81060e048818318f22dcc1a7807d1669060e3cb8b731ac202440c18c7b074213cc01543a186920c241e28c7f074232147a287631f3612945ef81191cb2308a1d0c7a71ac23f1c1c2830f158e2b0c333855107422ca41bf8443088a0eda594cac715863b62333c7651ce60f1463f8fc7078e0e14255842f0ccd060e0488b7306a60f1463f87971f8e0f1c1c281830aa212ac2178cf30eca39cc333cb2908b9060e3cb8d611f8e17741c28ac71586199c1eb81828f2f0cfc5b983c518fe193463c807d0f2d2cd65b983c518fe1e5e2728c228c9b0d547a143c5878a31e43cb83290c9a01ec7a1464d878a2c9463c43dd824639221e2c07b078a01f461143c589e231ec5b980911f460e7c188834f07122b1c56183dd0aa240e43b287451fb60f1c6ec8bdf0882047c1e2864d08fd1e5e7d78c7a89e302445b9879716e63c7404844498a6e3ddc2b1856509e213ac5a4860f132616ec224837e8a0f184433943dd87160e6c18884c50876141c1bf8d7b0a660f541ee8ee495ff0edc50585bb15fb17840c84ad3874a35f2539c10b16ad293e23982a30cb528d630b8ea893a728d41378a4e92d316d42d8844c925f02d424c81488f1f13a47994755897239323a6c53d15a51b6e03d8ae88c673e2449746058e3e002481841818e4e181209dce930f1e339a016c02d00fa1d5205bc11900c900b631985971956060461980b7192a1b6c5c18e7906b635840168cbd02763282319ccab030202dc64a8e5d186618cc539812717da02dc64a8385061e38741ed8b83064e2bec65c8ad314662bfc29d8c0a8c6732ac0c080b7192a32cc3198353068e2e0c3dc8ca08c6730cc25c8181016e325472e81010e9a2e0c00d80c90c66365c372474d897239e41ad8969082600a478d46fb98123f9a36dc0b7192a32f465586db097232cc7d78e5919411b6e0648cbd195602dc64a859706a63964650835515ba3f1a0c0c6db030232cc05b8b2519291b6e05b8c95030232cc6558c33067e1b6c5c18faf1872328236dc0b706b632520c0ccab186602dc64a81810c660d6c5c14633897202dc64a801b01920d5465080271e2106066558c330972044405b8c9500f62e0c00d80c91f8e0f1c1a986e482773fec1a390a6816f02dc619813b1966024c1c38e36816f06045c1813b1966007c06483891956024c3198bed0206023c57d8cb9087613141d185071942009c5fb80b70da6138436f8e911881141e1888e4507ea0dfc29a8f36830304ec3e58cb2827732ac09d8cb9030230cc231c34d1399060609d8cb9095606043a6846306823e146504463830204ec65c842f079a007c59a8f74830304ec65c83cd170632ac1c884ab0a0e3f6a09dccab02760d3c4e98b8282771bec254813b0db62e0a09dcafd08c6021c06b81010216060409d8bec8df70b943a48d8115fa1bec7ab8bec95fb30cc5a38afd05ca1d246c08cab09721bec0e28bec968f30cc5c187a186a21392231cb471956274c04384cb01ae39bc2318bed02761e825a3c087067e132c06b8b46966b021c72d474d8e9a10bc19f83cd003e3dd42558caa8db71b6c3a6c10b022a2fb47b783aa8db72cd481b8c3305ca1d3436d87491b4e0f3425f80c509962d1e2318efd17d9118e17287491b02369c3a18d6f079a007c21a808f20d2355c23180a9025609e40c0812107552cd681b807d1865274e1a089d295fb2bcc1a18ca095ef100c25049d395e632823aacd990126363464a46338c6629cc659805d023230cc81b8caa8c670d443198e031f4518ce08f81191966139461946319f1a37ba1bac19d1dd50bc6318859b0c650bb6178821305d90d5e06489d286770dd41bb861880a72bdc6d28eed14b100b601683571d3a014c2018cd7067503de1c580f68a5314a43aa4afb825e2d1a17cc4d305f12bde3308ef095c308fc5704ae9a12e2bda3acc3090eb1078600d81e0956712e482e498b84aa2ba2302c2bd0c09)) (q (ReplayFast.packedGroup 6 0xd7c0548047164239f41068b6d031606a412b8259026609742708abb157a006c6b187770dde312c6fa84ed076e35e462b83f31d6a0d54213413381523dbc0dd8999036a0ddc1bd853d1bc231d4034801b00321c2405e833d18ad02a605481cb036902a65088c691ede0d7c09980a9032104ce12e8a1118d23dbc1af84e10466312c18784a50532062c7fa8d63034e06740cf81a102662db437781b7017a006c6fa8377067a35e462b4233942231a47b7877706bd011e5088c691ede0d7c0ea897d09c211c412e8047061e260a023c263046609742708a1118d23dbc1af8abb157a011c4c1cc4b0eef358c3bb831e808f25946c684a5076e0a6404a818b008e0062238c97d03760dec0da899912ca2aec55e8fa308e20edc625497d942231a47b7835f03aa06340c880a9133201ec0d9447181ca01a423840a98216023c104825d0532358c25286ef18961b841e6801f015125b60498c4a92cb150413381ba88e3025400c424b8322092c2ed821086bf3f8c1af8b4b08e226140498bce88e30d7c3c58b4a86bf0d7c5e7801d1fc62f2c4b2896d179a06fc5ec853707163ddc754860f0ace13845e98d5908e125b61af8bcf1fc628445ea80931c0625b45e949759ac23cd47e3435f9fc62f2c00d830f17a626541af429b8a6e0e0c7bb84f3053525964b28bd292df089c0a487c887532bc41d4496592de2f3c1c2896505ba2d2a4b7c9650fae2d2a4b2cfe3179625945ea896f179e3ebc4cb8bd092df25945ea8fe3179606a41a985ad15062f445ec831112de38243b58947075a2f6c1c88a3317ad25be7f18eab179525964b28bcf15062f64701896d803a113c1a983cd05ca04a46fb8d93096e1d9c5ee894713062f6a4b2cfe3179606a4187801b1d460d7e5e8835506bd258e845806488e33b5c5ed446788e2119a4b0c5bf2041053e120814f13dd1c762e186650e3a17da4a7c691129d257612a8ddc929f09040ab8f5114350b461688e94929b172c14181fc819f02bc067424f8baa093a4a5c29d17e525262838dd10ac9251e1a98f44928b0e4c66543d99c060e242798ec707b211d42b34943878e3a1a49dc1270ca639da103c205040e111c7de4939899238820e3c939038e2a9a49cc20515b200f403e8998926f088c10b81b3215d1ec67f187b0926b0d5419c482d89fe235a3d8cfab12ae164a3cbc51912211d660908e5c8937126c16a80c10cee16cc1fd4731985a27a461546f986260c3c1b6847d07c519c62ef820300323ffc7d486078c32264a2d0c7591d09138e16281eb0605122e16281ed0605004e009829f0526401c032445785921a7c181424da02240aa109c03701b907160498c9082d30a4c0dd40fb85263dda063c0bd01320ef4211404586da0dec2b3401380260114063819d0369031e6e7824d0df209340e28045044e0bec0bd801301f6084c4b1824d038a011411382fb02f6004c4b084e3049a0714022822705f605ec009894d049a0714022822705f605ec0be801312ba004c0e2824d008a089c17e82fb029605ec0b48459129219f406387c50f2a1304245824d038a011411382fd05f605ec00989650d46257a109c0fb049a0714022822705f6138c17e867d02d205ec22b84590b9209f430186070fa61f346e3872704c2084c0e2824d008a089c17d816902f6252a130c2bb04c1084e0638a1b042637bc070894688af09340e28045044e0bec0bd894f038a0934022822705f605ec10885df12ea14844be40fb849a0714022822705f605ec814896f049a0714022822705f605f4814817b12da138c12681c5008a089c17e867d05f605a4009902908ae03ec4eb8a410576038413e86031bde1cc43ea82110b7a181a07dc4e308ae09340e28045044e0bf433e82fb02d2004c81485bf0b42091429080fb0c0e1f4c6e385f681f740a412680fb147d18c624582c12045181e13e902a8b43272c4ef82bb01c209f430186312055138e12686f9204a09340e28045044e0bec0b9817b126d0bce41680188347209c00c419986e626ba07dc5df042101c60148070808b01141c489f71361031e1228a1a808b01142ed89eb1c06196c35786ab1d1227040e2819905e603ec0d189c1018e08ac2d086072052080c338850d09c6142a179c24d009206ca0ccc9eb127d01164e080c7058e181c0e28045060205cc0bd902912720c040b9817b02fa093410885d500be1e5c49d894308a606643458681138d066649a8d50808b03ec10180c704560bcc09481a30026401c12680dd0422177c2ea85a5128a017c025804500320c440cc40fb818e0b1c00987b106e20df407d89f782e637e42ef8945031927a625784ab185125167df8060833314340cc4935927624d424589449387311c2598d00938304044d8c7b106e201923dcc38b0abd1ec600985a103711e7e30581ba8f2f0dac1b784a2818f093406345a1849a0b14063c0c70b4208421b1c2c70291068e12681a2806b00d41ce83628eb30dc45a04665891a1992386c70d0f3e00aa386c6270c4a343237cc5d504211b9618784f689e313c453385190a4a27f2338c9c3138226c2333c30f0c9b157427b46078bde0b24063455786221432278ca67150a147450044e3873a161c1be8ee11cbd0f1612680dc830b061449041c5838a093404180dc838b05cc0bd805c833306644f441a38422169c04c41998332) (ReplayFast.packedGroup 6 0x3ec7f180890b12246c596891d10c219fc3458251123e23fc6f8817f0fe1162618a83110b1214225edc315062224346ef885e8b130c541888ddf0aee2194433867f10d1063e18a83110f6616246ef8dbd031d2f6647684210e4b027c40d4589889216242ae86e99b9606322c4c0fb123a11241bd836d0b12230c2ce85668b131ecc44e80890d1e23fc20f84111026027c473444981121c9407d8fe3062a0c4448c8ddf0a1a088c10d82270dd206142c488c706060bf431e865902fe1fda07dc0fb0e4a150c1878bd7054211225ebc37b06da1592392c37b06e63d3c392444986da0dcc31e844897072e0c4904b3f8a2e218a2c4c92105ae150c044830f062617d43438749121e24942f786091fe60a862db8b0881f702243d880fb0b1201140c88dcb0bb60a845c98b3f0a261a1c48a8bd58bde18244c94b3f81f616240228dcb167d2e4e46487758a262302150c0fb0b1201140c884f91fc60a843ba8596967f1e5c5e987f88eeb3b8c3ba81988f2f2cfc3cb88d4967f14545c948e5919e1454472485590aa23922c4c0fb0b12145c28d851d122223543d98415113623942108855813e20422c4c85f0a2a144c42c8865082a1ecc42a885b0842162207dcfe301f6165a2c4c09f100115a628d851d11b503ee07d8dac88bf114c41540fb8b12062c2b4855d1fc602242bd8b3f049203ec22f4b3f967a146c4938b3f1251162658c8f690aba13e4044837b06e62f542c48bd70ffa1fec33f87f897af0224187831117a62f447c985190362249c49486830d022324483817f03cd2f562bd8dac97a70c3c188804d06b92f4646d88dd0cfe237a58ccfe30b2d28fe1878311160e13fc58c4885947e22125e7c30f0622324c27f8c88979b2f3443e4b3d967a219a5e6c927050e23225e5c30f062232fc27f8cc89727144c46d472586220c54284830f160e1c9458c4b8f9ed2062a5c6c92112322e0e28d88628dd30dec1b686e91bba17442af45a9842e16a46ee4b2d965a2472429c87d10ea146c4294b7391b62d0628d88d6967f1a0c4644b3d90ae1a344324b2d92361a34461498386ba3e4c416c8b911b61a3446e47ed924a248434388c68e93248c490868d118d196648289230d16248231dc015002e1fba0fccddf10ad02265a080891f462d5a044cb570622260c6918b41062a0c3c3f6808903f218ec2c6835d0a1220b46a5463b93061d2459e8b3f06f60db418a83730ac615942eb863b0cb11fb603d89830e920eac01687ed18ca0b7c1808b41062207e459688b88e930db40328983167a2cfc3f68c651682284408e896d1a7e306c270831f0e92369c76882dd176d2d5e1b6806096970a740dd4b4392fa062a5a0c983061e342259ac51711ad260e4c18b35005909de5a0886f04ee224a5a0c27104de21aa59ac36d1e492cb6187831116ad260e4c181d50b3207544c18b1b9dae165a4c1c7ed007a0c3c1888b4b166a2d045088983165a2c6c5068b42966b2cd446c830f06221fdc5abc07b06b92d2e0ea87ed061e2d2c0498c4e969707540498b4116960c3c1888cff071e0eb43b286ed168e0dec1878127023a344460290031ac52d2e18783110fee282467f834900f62e825a3c36d00c92d060ea87ed07560c0416f88c6966b1fb4187831118b60d0462747ed80fa0c3c59a8d09168e1fb45a0802d002a3aea59acb41005a005475d8b34968f0c3c1888b4703f233fc1a48ba0968f00547574b4183aa1fdc6cc8598966b0c3c18881f90fd91d0e084801f0e852ca62eb84f696032094453827d11952bde1d18e8e95e308746f54ad98b4e3072563c3e512812b167b4856886770cec3b24ac18be22b02561c5ed08452b062f684f0957b3e5467e4abb8d0a29e2553c39f06b9166e2cd85e6950b18242e786930cad2a0e12881f31be12a0615086af049207b422f414f8e2e053a533c60f0cb929062e884f6947f223c346888c9453111c1d18e28858b0b1c162807692bb16fc34585f683cf0b140f38302929b0a7c6e1494b8d5625721f5cf8f03f90b3611a894c81df03bc166894a829f0acc17440b18162121c348814f04821cf46e3853f07d5262e7b485608b3b17444c5447b87b611ea1f5c3eb0b3a17da3bcc10b19310fbe2e9895c842b17ac10a877907dd04d6070813493ff3c1c03c458781c2161a4fdc09f105127e640c89f7813620ca4f4c17b1ae9277e6e38fc88b0f02b409a41a58b0606942c349d78ab634c21e5c3cb0a190f462f983d0887f10fc306847e939729ec53e868d1499271e33183990ca313fc3288d54938314dc74243358be617c419a45a18ca616824d8c32909fe3fec54249af86f60b0c16281bc93070dec1b6863d0ac925f614c81ba92db18f4022464f8c6a19044c9463d8c7a193c4c9496386ce153249ac1cb1b59092e1c585370ace380c7bb818d053a092a3a1c08f086a0f3417287430e9235bc6d38d811ef11dde3068e3c8e47089c10c81b2826b0aec6f781350c8b1914397447185663d4a183c3cd060e11743bd877f0e46364c2968ebf063d0cee73987571e7a1182119c347184108365a48564833f14dc1c5837e8267180c13040a9888a19b419d84a2808f07544b680471caa31d42528d8d070a0c3c03d896316da06a400d8c1118ae0e7c01987c90032072c05480f10376378449a40a9817a0cf46f08ecc808f284463489651ede))))) (q (q (q (ReplayFast.packedGroup 6 0x8f40cb80af065607fc10a44d790b2233c46a880711a222a446b823d032e172405785eb076607fc15884d689332b1407d88230931126e3d9889e838706bc03980fb0386126c208868d0e16106c56286448e1703ec50a841b158a1c2c46c885911aa15dc59a470b904615dc385831910be1474486470b91ca239a346c0fb1ed2106c322896d0b4617f2322c8df122a0c64477449b81121a3c07d849b011210c45fa85e98bd22b1447e45e990ba07e428b88fe89373da43d985fd11fa22642e988e30632234c210809f101d126620d88d8838700541b9807883270c3c1888f9282d7211c18c884282cb0c541888a8080e7022434682d7002a0dcc4198749076a01cc0b288b50c2a3bfc03c416584ba2be209bc1370aee15ec596819b110904de0c98089062a0c442888b2d033622148138483026e191412f407381120ed40cc82d70e921a3418882d502ca1f046058499093629742b5857b116a23e459685e9110a289c0ff860304ea066c390808905ae1d240cc83b509320b5452e8b2d033605ac05a80df1bde01cc3968fbf0e162cf40ed81c28e43206411f80af0e421cac6da416b85aa05ac497496d85aa40ea485c31911f9208e487831911d11a5e18783130bc20f8a310cbf5119a232c34088be8863248c347890481fb104c40240f986f2005c07e8c0b01f10ed64b6868d0d0e24aa07dc0fb035f04045a340fb8d2e0ed421880fb01120dec18a830f035e13dc2d185d70e9218844b687739dfe06da38dc03706b9188607d830f01121a5c0d7831509ee175c1da868d130506be0d7819085530c541878ce0835f208c07d830f01121a5c21882a9035e0ed4310874901c606244c1868d1222152c43e46e9862a0c3c52046e5971e0642310c08908e60a942ed8dc50c42242c34389068c431a4434489288b8b027c20f881688db23f43488910876b10c41da88c101f60c3c23688cb1686038c2a5886e88db0ed40d782a9086211cc45f88c70862230423686e9119111b621880890d0a23340fc851311850ed60d780fb062a0c3c2368b29086203ec0448315061e0ed45208748876b10c407d808911960c3c07186210c4a113c1bc836d062a13dc6d085df0ba222ec23b8893119212a433f85c5119a1c6c0fc8773098a230c1e98551012214641da83b31bc511b6154843106f611b44be88cb01120dec0c58f6911921d2433f86e5119911b61bd8b4a835f0aa44fd837b086206bc54288ca835f11b404480fb0c3610c43a488c90cfe23340fc88c30a362cf40d7859888db0c3c07d8315148211b25a1c431118d27ee15489fb061e022407d870d06f62d0c187808901f61c341bd8c231ed225f40c84c2381121a3430d843106f61d24372896c93f70dec4fd82a9150b03ec5a5865a93f71a5c4c1c089124e1a1c49584310e92209e1bd86e4835f0c3c18881af1305208e07d87ff862a0c3c83a818c8dcb06dc1bd8eff0c2a06ea039c01506e601cc03a857b14291a5e562846d8f660642179c3150dc90aa621880fb0112209423682f310660aa43478689106a20dc2e786090ca90aa6154882305e620cc12785ed040617544b28992855320ac179883308da0c3c18986970ffe0aa441a85cf07c627ea154c20905e620cc2368431104a03ec0448315061e0c4c30d86830e1a20dc1548db70ba627ea34bc2f3083e20ca179c46d0862209407d8089002a005c34686910d0e20d4415883710621a5c3048dd50bb2176c17988291046027c3ff841d0a3e209a236c431104a022400a8373184611b441986910d0e20ac41b88311eb2359c03c446d8862209461180fb01120c5418985ed08da20ac3448831106e1ec431f8a8488db10c44128c230bda0c54187831308da107c41487ff09a22aa431f824f013e208a611c08906f20db423e883508fe1a34208883298432484492867f12453076342892098370dec0db4c0b893236e2218c43118160dec0f6c1ed036d07e618a831103f1302e07d859908631fdc1bd8fb708620db46f3806488630dec2188b469813219c46e8523122521ee43d890f0a96248a0c2c185121d083e18a830f09ee083c0c54b8d862a0c4410d82510a1a2e32271c08906f606dc0dd84e30af60a5c12a8bf797ee3024485867f12113026342868b12552fde49389290d02241a2c3c845105622b42c3880e8af30c5418885791ab52fd65fa892b0d1224225fac68f0d06242a0ccc199124e1a444844bed881e23a25efcdb7037525b64948683124d1f0604481990d1a1a0c50a89288b13022446588c90cfe1a2c4668a15117d11264318251118d0666346868f120d063e30c8ff312d903ee07d8449031e16242ae81990f812a0646b8ddf10b11f0618a83111236377c0c64199889216242ae87b101f63f8c1bd836d062a0dcc5ef8521033217bc30487c10c7a36fc0c841f98aee14220ccc55d0f6202245f6868703f22fd454081990b2d2a06540819097eb0c5418885f10a1a18f45f9c21b1b212fb618a8311123e377c43441f9862a0c440fc88c297bf15743d88089062a0c4448685f10a1214342bb863d0436089c48a82fd0d0e23025eec5230a4a24422c4c37b06220c547f180fb0892063c2c48bdd0a1215e40db4bdd834e022418780150622246c596891d0a4a19fc34588d7123e23fc164841d06ba103c409804f11ce05fc181809f049222722c4c18f0892) (q (ReplayFast.packedGroup 6 0x209c070c117015a017c03a8015124a0b2420281350bca23dc0b481d502de227c0f68f5f116620c407c81ff083a205c12380af01c2213450a856b1c4a07240f8888b10c6065415c40e1829a03841af416f822e05bc20e881682df05bc08b4171813e23a20b7c09f17d905a6056807501fa2494164805f171a0c0a09acc1b01fa02b409a81eb0ff104d607e80ad00ea2494164805f06060c4418a8d5d123609445c1411781fa045c490811711b204d42928862826b02b402f807311b204d41bd81e7036d04d62928448822f03f4056805f00ea022418a8311022e2a0c6ef892917a2146448f411781fa045c0fc813510ca216409bc51910c104d60fc8b7303f2149428e891a822f03f403a808912522f44292886881fb02b41f780fd022e236405681350dca17444a68b46826b208c07d41339216238a08bc421082a03f424d80fd086223a207ec0ad04aa02b402f848b183502b603a8073119a02b44638ac503f22304461851500e602b408b88050266224c45c841501f902b603988c9011201d4466813311261d2434588bf026a02b44164135883a103c07e880482671ecc039808900ea23343a488c903f22cb45c981890a362cf2056c1f90429017e02f87b30159045e56288c101f6106445d8319084222e207ec09f117502b6372805f811203f4056811700be1a2c03a81350c75045e0fb817f0cb102b607e808900be1a2c03a8073062a0c3c3a488cd117e02b42c4896d0aee16342d18b2d09ee1dd2056c07300be022434588bf015a01d40398117119903f6044805f0d1601d40398133119a22fc07e8117899636e207ec08900be1a2c0398133117e03f40b787ea81fb01cc099808900be1a2c45f80ad829602b40bb87ea815b01cc41f88a70c06022434588bf104a2c0413080e10e561cbc37b811708b222ec07e82bb03fe01d403988cd01121d240568137141d04ce044805f0d16052c03a8015002e05a4080813517ee19643f782c902da27a44398845101e0a340cb88ad03fe180c15d81330b0e1cac2418a0f028e29742bd88ff0336222209ac0890d1605a40a5817102fe05f43fb87e50ffa1f8409a81970fd104d605682c90fee07fc301827d0576098409a872b0906283c0a38a5d0af61fc40cd87e682d305a40bc817f0fc505a600a8017105605d43f7405f80ea01cc1bd88c912520b2402f8249031e05a417e418f80e6232404481f304a6196202fc0731192228402f818f1031017e03988c906da05ec0b9805e832f0dec30a8772831f1fe40ba89f680eb01cc0448661032e2fdc61080750cfe23240c7823104a705fc3fc4231811219fc0f98af9058622841808303052a094c4fc418f832e01cc04480750cfe23243308c2117ee0dec124818f091607b40de41f383ee1fe20f6c24905860a4c17f418f8492022433f837b029605c40be8179109e206441980ad031e22d4161829303da0bf20c7c60104fa098407081350e5e123437b88f9022e11641fe88ea80eb02240cb866117ee01cc46581f311da08c420e881b00ea05e404e883480eb02240cb866118422fdc03988cb031e01d414f84991bd101d604481970cc2308403988cb031e09242458bf7046207cc1bc836d002a0dcc23f84d5080a129c163830303ee01d2118c1f311da01cc465818f049202240cb866118421ec45fb80fb002a005c5e883191226177c1da8f5f09ae05f400982ff04621436149867089af20d4476809d103507ce0cb8073119602243308c2103e612660fb87fa83e71984044819718421ec403988cb031e17841da8bf7049207cc18143b586f60de411582c30c0d07ce0bf87fa831f065c49380890cc20c5418881f31bbe24745fb818f11da103c28c8bd083e7063c4768197011219845fb80fb002a0c442078bd108260154571418f9146063c1da891d032e249c28d8866831f01cc4658089032e198461087b117ee0dec1bc831304a207cc24c859906060c0411582c3031d12660be8724876b065c03988cb011219846108bf7062a0c4428687fb044e086c0fb81c382fe0c0a0cbc6610386065c169c2030769065e044819705a6104447485c5113d10c604f881685a7248c3408904832f0b4c0cb8421082a206c3d988ed013e228a0cbcac505a6065c46e42d3958a1ec40e1866101121a0416988fd076a107c562889b08222152169c0890d020b4c210841b082a203c3d988e3013e2262169c0890d02070c169843109320fbc471449988220c54188852310b6377c28a88e68863234c20888ce85a7022434080fb06320b4c46943b58bda0dec1bc85d513261864149824e85a703ec18c841f0f66201c04f88948387198403980fb0112188420888bb158a106c4608319117101ce07d808905ae01cc33086830c420ed420d8411158a23740d7c8ed0632244a039c073035e249c04482d7038620b4169852516790b4e4938089105a0c541888ddf042b146459641c380e606bc493808905ae1d2449581f9165a146c59e8bd30ff506be56280730f66228c0cb88dd082a2f620cbc91301f60cfc18c88ed0ba617f4604407381121a3c0d780730386065c5fa84311dfe168c2fe85e8832f070c0d7807301f610445628499083615e4322840705a615ec77f8a150cf2168c2ff86150906107c2fe84d702d60ad410a885b11ce202447081971155085618c885f121a204447988af032f) (ReplayFast.packedGroup 6 0x2e446d869104820224060869511ba03bc0ab873d1b8e25720abc015002e08c41768d5f115209b414488410c2a09ac0d140ef91722d5c1bd8155108201ac0db40c19172234c05c88db0d2202241208015002e1afc060815702aa05640d18841100e27ac07788950b0622a46e487368183237c15b88d311b61a4404482410f622d5c18a830f06260bbc39e8dc71436233c2ec80c102ca17cc3278639002207d427b81ee82cb1ce46f6873d1b8e236c46884850b3617da060c165018102e645c81670172237a0b3c7b102cd02d646c87b1002605e405880b502cf1a6c2918072816b05e400988d9016222e446988db0d220904044869511ba05bc0c0895d0f8e1cfc0ed80b5108227bc13682832052225205ac179002622e446c80b102de02d45ab81670329076e5ab814b02aa210405a81959f7e21640ee88708303236c46e88b90482234c34888cf08a6286c3e2879503020554420827d084506064698313062213042418fb882df10ac45c88d311b61a44044869511ba0c54189816f050609d444a88a90bc236da0b7c8d311b622e434880890d2a2374403815916ae3d54238824281631ec445c88d3062a0c3c46f8689056e022405c88db0d7e09040b780b1100e10ac0ac85d905d61cf41e88dc70c9e0d842e084f711a902c646988df0d1202245ab8379062a0c4c00a8373002e060446784d70806068c24e88d102ae12140588551108218e40b38ab88303090415b8689002a005c50d894f0f7a1f1c0d1873f14c2055442080ef030222a20b7c8d311be02e446d82410d121ec41bc831306e60c440608165119e286c3de8db102de27ac44a826f115203bc25188410f6e1994468416f802a005c0d1828510e105961368015002e135c81481a305022252060c3150626005400b842b0bb20f442dd860f115209cc0ca40b98d12022435388dd0bca1a2404486a711ba02e43ef873f0fb61dbc3008d6d119e059453281590181059611f80c18832201a05ccf41031e120c242884101822342009c17916ae004c05c816505921a644f488d90f622f542ec85cf08550596009817911a6237c46c86af01121a140b788da81732d5c0f58c1a8027237402f80130d462362009c8dd00be05e4009885902ca02e446b416582ca237402f81db11be234c468848511ba180402f867d11b61aec122857912ba221c3de82bf1639059646e88df0c02017c33e88d302ca235c0ed88db0d7609142bc895d110e1ef415f8ded0bce063c24180c11081076e35a849882cb237402f80b98ad21ad446c401391ba237c300805f0cfa05e446981a704a223643d886b502ca236c2df81db00261ef46f682b9031e221c1ba884080273f241b08895100e02e400941db91b6017c33e88d103b61f746e38fc90f2e062444a41db8c02017c33e8b570572076c121c88700d621020bcc17911b107fe0e381d50605076e160848d2045065624d81a282f317a442c819511b609140bc867d0d721ab435088b911ba237c15b85bf0bee1f1c39f8f1511aa076c17441798bd2065446d805f11ba05e40f7c8db10b2148446a419590b22d5c3d88315062617b4359841f080e017c40388d111ba090c05785eb0b9e2f542dd88df0bfe183c45481ff057a181c45c827103de221c43881950e5235aa138c05f11ba17b43d883150626173c2dd860f1152166431e887103ba09c4008460796ae0db40fb817f06020a8c03245e98bd2236c3598d7700be23722f4c1a702ca17d4204805f11ba05e43cb4409834e05945ab867d0d721ab435088b911ba237c12085bf0c0217dc3de87c71bda1cfc7a082b9110e01ac420848d11a2102440385e515c1076e0bc88dd00be1ae445c81db110e15e45a042e985d2179614388708abb150c6d041798f620db435685d70aba02245ea88df0d0e22e40bc80648bbf23ac2e2c8db063224422c6c3150ccd162610185db0b75161e13f886c8b07135c7e485f70b86225a2bdc8bd090a23322bbc21f04560bea2abcc1d1209148e2e78bd489c717645ea44d78bb2126e187831308ea0f8a24cc31506220694284448b8bae193223fc9250ada246222cc22f0446193a22bc9110a362432219c34508651126432851310bd10ce1a08b7884171c7c10541a586f600541b98017062206941e5858288630c5418982031bad0fee437828310d50fbe2f685ef0d7905c640b8171113d0f6618a8556876b08747e040c186260c4406083fa86c3091c2fb43578b9616fc45042ff99fa0d1c68342bb8f2e2f6c46b851f12350ae62b68f628527232445a825f8c060ac413a825e84fb01cc189831101820fec26490a080e701cc02f88ca80eb017c03a892a84c30dec1b68315061e17442b284f684a709d44584231856209d4174421580360d5a0f9c37d1e71079e16483b4839322dc1ec419b8716159a07ac1cb01e9065e16b8ef2831f1a04318417d84aa115a0bcc6b1149d05be2e7894a80bf186c02f416986de1d6a0a6c11106c104e600d8c40826b0e4c63e4117869a04e207ec103086503e6498907281c30c2432140ad862a0c446ef405f815a022407e80e10cb2017c0fb80f880bf022407e80e10cb22fdc056805f06f60c0408b84e3059e06ea08bc08901fa038407cc015002e1fe434587ee81c3045c20e80e1015a017c03a80f9103a04d41808af903da0a54452809b106d04d60fb87fc81f3))) (q (q (ReplayFast.packedGroup 6 0x24220c1c18308be20a20fbcb5706f60db40fb8564802707fc009420f80960d720ffc30f06220d7403d8b5683df02240c541ed8aca1ba40c841db810e2d5a0d7c315061e2ca20bec04d03e206ca0abc2050c1e01ca08bc4570a42145c48d40b596ae0c3c188808106b902265e98b5680eb23240ee886480e717b42e7899280bf09dc45385871121004e0098b57010e055a022c37906e619b424e401381122d5c022805f002601d4039817d03ee248a009c0890b9e004c02280150bfa01540ab4013802602241bd836d016a173c2e88566802701140448117002601cc2e780b48027022420c805f0bda004c18a8313033216ec37485cf035d045e2d180b58112096c6ee80458622004c0448ab5168e17b418a83130bf217ec2dd85ff016a193c02281170bda0dec1b68015002e1594774818b0d360a6433841178112150c188801315c600dc33e8b5706da02b40c4804904c23d3434d859d022e03bc0e1892b123a232c40d856d0dce223c035885083872d5c0e181db114a2274401856d0dce2204035883a83b7172c1668f8f0c59070e44988050b9608e41f5862c81df070c46580ef1125070e0e188a304fe21fa0e1c28707f50116188801301122ad42f680b50c9e011205ac0890622004c18a85f9061e2f9c27b80b503861a6c43d41c3816a0c540448013062217e418784f70bda2ad418985bb0bf62d1c1bd83790c32064414c821082d707d40c640b58622004c18a80890bf217b455a8313038616ea044c315061e05ac044819502ea122c05a417b92e602420bacb5703ea163c0d140b583b602d40c540b996ae134c35f817b02ea02e205ac16b055205ac0ed80b50026005400b831115c6426c02a8671204a0a6470141db802606540b583110112024c84d8b5715c601241b687b1016a0dec1bc831303623c2421584d31fe61864133806504d204a20d8cb5706f60de41b68315061e0c4c2ee83e30b763e5c26781b10c321afc0ba829503ce0bea0e1c37b1c25068e154818a832b004c0c0c0c1124105fe00a80170a1a062a044c16b016a2d5c18a830f011201d42eb81950fda06040bf8199034607c412881c3060208ac31e84f6834702d404481950fda06045ab817f02d601d42eb8315061e13dc0c581ed1eed066610b822103fd06560b580b500ea064e2eb858c8303155c492417982ea0bea0b5c01302cb0c541888bdd0f2e0aec5ed8ddf0a3e21920abc193002504ce18a83130b1102d605a8013018202d449040c1862a0c4429285190182218a077c20905160fea060cddf123102e62158379018102d600987b1016a1a8c02f80b903f2059448e8519124d02e605a86a300be004c05c89270a3e244a05cc37b1eb206da05ac7b1002602d4350807309c6059407785de816b060405a80b9050609d409988a102ae22d2099c0b5030202e41418275050e21ac00980ef0bde10c430a886c8183177437c40b9816a03041ab80130f6206040ca8315062602e40b588a1026622d46db85dd032104ce099891102f209ec43e41798fa61c641664133861e0c4c2ee82cd0d9a1f54099902a82d702d4060835700261ec40c08195048217dc05c80b501820d5c00987b1030206542f78315061e0c4c3df876f034617742dd85ff0c5e04ce22783e2817302d4060835700261ec40c0819501121a5418a831302d60c640bc85e3026617145178db708a602e412681ee82f3060405a80c100261ec40ca81790fa61c646e382cd1132228412080b882f3004c3d88181032a02d40b581f902f2022434a82f10a860db41bc847700262d5c188834306a2333c5d2842b0092083a0bcc45302f2241a0b5c01311d607e428c88e6818302d400987b103020654060819903b604cc11888eb048216fc2fb87bd0f8e1c9c39f825f03de18540b54231802617142e182410bee1ef43df87c70e4e1dbc39f825f1ada07bc2ff816b853209ac0b5815513dd07be4558319115d076e2f78315062617846db85bb0d2e17fc22781db048225820edc697089e24442e3862f03b61f320ccc0c100261ec40c0819501121a541bc836d08fa06642e2869711d5066600980ef0183060405a80c10332062443281dd10f9076e3938292833317bc21885ff00261ec40ca82410b7e17dc3df876f0c5a150c15440b580261ec40c0819501121a5405a89268303060400940c1802603040c0c8c903f2146446140c1802606040608159033220640fc891b00262d5c1888ae300921474432419980261ec40ca80890332004c18a830f0622068c6d0858f06860d3464b41a3802603be29280ee8333004c3d8819501820554044869503f2108c13e8519109106560cc8bd509c6175c236831911c61a4447540c1802603040c0c90703f205e628c88fe82cb175c5ea40c18f6203040cc869117aa17642eb85de8183022434a80c1047a090411a8865124e22840ab88b504ea0bb439d876f031221f413d891082af17bc18a83130c2a36dc21885e10bbd0306044869501820bb46af82ef04da0acc1588157111e20e444182890c2a09ac41041578026022434a80c105da0bbc1588bcd01721f143ca8d5f16ae38340ab867b00d620f20abc483069a130a060c0c1002503be0fc82ba81831cf46e380b903f2246c5ab83110a3a0d0c1a6886503ea325a05cc0890d2a257405ac51903f22472009c17911a6004c45c88d9016a) (ReplayFast.packedGroup 6 0x2c4a077c055016a004c07d86ad123102d603a801301f611641ec40ad80ea004c07d8311016a1abc22c80ef015a37340c240ef802603ec05a86af00aa246205ac075002603ec1bd836d016a1a8c2b240b580922d5c1878311041e01d400980fb062a0c4405a85090b16126205ac0b500ea150c02a801301f619f448d891d123e204c44e85bf0c020d843df876f0c5a0a2c43a40b5862201d40fb854300aa004c07d867d16ae0c541248bd70b161ae4284891b123a247c40988ff0b7e18041b087bd0f7e37b43b7818f0c5a212413682c702da0bea058c579183501d602480890ffd015602a84f900920224429405580aa13e402481170112112202ac01301f60dec1b680b1034e015407781370aca3d340ba8bcf00ea075c35c888d213a0dec1b68565002603ec35180491e9a05d40c58249147e05fc05a82fa826f02c40d38193170503be28d80b08173004c07d8649061e2bac576864e8163012400980fb0cfa2d5c187831100aa02c43d88089032605d42c5835d10ce219451f804b0b7e20041b087bf0ede150c00980fb0cfa2d5c189818b1fe617fc316826d050e0a3442b881f135e09240bc40b1802603ec1bd836d062a0c3c1898373170615942eb8649031202c47a781a50c9e1a646db805f15d502c600980fb0c9211640248b57147e2f2c3278205042e05f402f405580922d5c5e981a28093015400980fb01de012405c86b50d6602c205cc055062a0c4409b8ddf034e0aec0c9813700aa03bc46d801301f6102407788db026e069c02a83150622377c15d830f0312225411d887111ba0a2c2df804911be18045ab81f5002603ec33e80b90bee1efc3b78fc50c5a1574215404981de015418a8311026e377c5ab81f5034e004c07d867d0d461a6c350869511720aec46d816f11ba09040248d9f0b7e21c40c4819d050e225444381fd03b2053a077c055062a0c4409b8ddf034e05ac00980fb16ae0c3c1898f93068e01240b286a30d361a8434a82bb085617740c48db701de0a9c65f416580260154188830f02d60d1c58387b101f60dec1bc81650d4e1acc2fc89930c32059c0c8801301f617e41bc836d061e0c4412782990df22b2c0c18cf682cf004c07d805502ca1a9c3d8830f062205ac1a38b070bf2264c35a8137031203bc4b28cbe82cb0c3c188801302d60d1c5838055062a04dc6ef81a70f6203ec15d81650c9e06ba0b2c30f026e01540d383150622377c15d801302d60d1c5838b571f2601240fa87b101f60db40c481b1017210ac2138c4309521ae426483e501de33e465f839119762c545fc413782ce05940c081370a4a15a448d4137826e21920b2c013062203ec02a818102ca3fec2c581a28303015400980fb0cfa0c4442c88db0ad2148446b88d50af207e47fd888711be15ac2c582bf035e0aa446e88951eb6277c3ee416780aa004c07d86b502ce1acc05880550bda1ec4187837306223f647c9416b861e004c0b58c8b062233d402a80fb062a0604071858b1a0e142427f88d710ea0654430852503ba246c35a88c2832b0c44009830f19ea0c5407d80550302038c2c585091a0e13fc46b8f831f262c2c3d8864f123a21d41b6837b0ace19f45ab8049032a246c35a81671186247c0c482870c02070a0cac31100260c3c67a80fb00aa0604071858b1a0e13fc18a850916ae235c7c9804910262c2c3d8864f123a21d41b6837b0ace19f42df83610f7e1dbc00980fb0c9e247433e83131fe606242ff889d051618b20c0c16b00aa150c72a859282d7004c02a80fb16ae05d40b540c38bf2264a060c1271595015646c8055030101ce1a48c8880ab090c03988d9002603ec5ab837b06f20c3c00a8017062217b42fc85fb083e101c34e86a913263e4c24c81a50c3201540f88231033a01ac16580c280e7030400980fb0472090c03981950bf2264c0ed866f03ce1b020edc3150622030411c8243002603ec0ca85f9132608d428488d903e20dec18981db03fe08c20edc311018208e41218073002603ec0ca85f9132617ec18788d91f2609143608b5703d60dec1bc861903b6099c17d4245802603ec0ca85f906f60c541898bde84872364009830f06222c141a38b08847317cc561407391b208e44c980730bae059211cc313002603ec18a863911b22d5c1bd8379002e183c30481a5093207c4118806b01fe2d22118c47f111507c6009830f06220bfa060c8d900260c4418781f1160a08c418a80150182091411c8f931886248406b85d300aa264c6ef82431232368428a890e848b0c44009830f03e22c141188315082205942ee8da10486264a11cc31100260c3c0f880c1160a08c407d8cf51242174c2008993008a33e4259890483e32d5c18a830f062207c420c8f93009208e411a850909e108e61188013061e07c41888f9301ae2aa420c8239132507c618783111f260d1c0f84243802603ec1bd836d0c6a159211ac013046a03ea0f8c243002a01541188b5701020c3c0098b09048a03ec5ab837b062a0c4c12682610bba1b0c1f181e704a207c417d8e851b4109361878013161209141bd836d0abe21ec6824245802603ec18783130bb20f8c31b89928487004c07d830f0626104426783e3047317740b242358cd60692118c013061e0c4458388d9068e2c2a0f4c1e90f5508464878b3f123107fe6db81bc8307060c476883508aa)) (q (ReplayFast.packedGroup 6 0x8f675e8092847714dc7b540f58972083a037c1b701ea01bc0b74239973a395471d8d16826736640678537026507f62d685430b6e2a940fe42358c56116c3994233888a05ba118caf500c9053e07581bf0382053a0bfc38502fd08460498d0c841f083c4a1808483bb07745a8420f8c56258c0f4420d96ba2c545c841ff87160e1468641fd819e36620fccbe115f6323a0fbcea1213d03061c480c0837306e401682e3002107d61c481f188760e8c0b741ef8c5612e415587651ce637cc1e441ed80523f5a0f5cf6f0aa107a63158e4e83cf2dd45a88e1703bb3dbc5c241db89c2070e1c585370ac506e616f8f3a8363016466641af885e36120d2c4ed0e6a0602009c01315ed068e009843e833f004c4eb419580261dda0c9c01308cd02fe00980be831f004c16841858026067a059c013016503de00980f68307004c5564181802639920bfc0131df505f60098e1482f3004c30641758026156a0b8c0131afd05be009837e8033004c00c416b84c607340dc4169956631b20b3c3cd144905966d18f4482b33dfc82241579f2e3e6431b89c908f1053e0db852d0a9d05261a08712826f0f3422e41338b563aa207dc9450c4e12dc57740f5946a06ea006cfe31caa0032077c4ff0f3a245c3c3400d81de363407a8543012603bc830800d188630946268b6301f61f2c62340fb861203ec1af8b2f1ede312461a842f219218143ce40fb8a5e016421a87610dea01841b58e9f1ca103d60778d9901ea315c63a85930a1e1562077c00d00f62d7c5b78b6501de2db47d18b6301f62da4725800d00f62d9407d8b6914222d840df8f450eca37cc790811789c2390a07dc3090f4e14bc3b287631be63e6c399835f1ede2d82077c00d00f62a3c01e80cf802636b47bb824b00de01a40cf80190c2e0f0c7f940c38a6e0832056c38519be3c7a006c0ad1e4e003205ccd61081e3c7a006c0ad001a009c2d682331646313205ac38f06923a8c7008eb2815b00340568e3b1caa30c2056c01b132a00360068c43016a315c056801d1fca2c8c83040b59d7202b2058c42b00be10a2056c013001a310c1a7801d155e00f4056838b01622b4c05a87651cd20e4462a8a3302d2314c3648c5a816b10b42988e0302020e2c7398745063a13842b1819b0b16186c2358c5b18a612dc23040b1815a0034621834f003a418475980af89c2092a056c00d0126310a006c0a718ae395462c852f070a3f8c61381a906a6251c3b287630ece37cc6fa801b007e00340568c531f220d7c1fb80d318a902b68648f9b186e2c541af40ab8a5a3dea053c4f3049502260d08dcc80eb112c2a2405f8bba0d9202ac07d0eb1012e0498c8e809310cc64b834f16ed00160558005014d01160098791055e19da00bc33f128100560a489fe80270db41bc837b002603ec024804b0bda005c2de80150f620224353869b1326186403a818a802b005c2de80450a860bcc00a4045802e16f402585ed0092004c07d830f0542264c022890f05e618d420a89230b9223a2022c017009601242e6841511d1005e025801301f6005c02286ab0d4e231a022c0170096004c07d837b06da011402a869f05a607b202ac0171196011402585ed0092004c07d837906da0c5418783130622105420d85f9081611dc45d88bf0d8222f41d984531b6e17ac1e98cf7161e2c3445387711326180c367823509fa142446140458096012400980fb06f20db4187837308361ad434d88bf119610542058477117615ec24e84531a15005e0248017047a08fc044804b009210844004017802e012c0ab804916ae0dec022804d00a90116025801301f61a4c353849905ae084402585cf02ae17b400980fb05e618d405c813300bd005e02585ed002603ec1bd837906da005c10185d51326011434d861900eb01d414c806480eb093c0254045802e080c02585ed0baa264c2ff82d70092004c07d83150626106c20586c1008a08d46db80490096105420d840b00ea17ac18a83110a120de41b6847700260c3c0568d0f19fa2c5c68a83e707d202bc2558d06815f23fc456850309fa1d3a056c0490096105420d840b00ea17ac18a83110a120de41b684770842004c187891909fe13ec2808b0319f233dc05688ad101e238c15880af217902b6009830f062212ac67a4075862a0c44284837906da11dc009830f11f6238447888f508a633dc27f8d0e802b01245ab8bd3002a084202ac1e90379005e0f78048802b012c2f6801301f60c5400a8017062212641e58509044619ac061404b8092015405a80ad002603ec05886bd0622012c1b6837b00ea157c20785f11ff619ac20e843102e102c6058804a80ab012c05a80ad002603ec36181f90d7d012e05a80ad00aa012400980fb0cfa2d5c18783111236247446185bf048203bc47f835d0bee00dc02587c510261b2c0ac8f65019e212413e88f481df015448d80ad1186090405a891d0b7e01d42a1801301f619f407786a1123e17dc30087bf0ede18b4143887481df015448d80ad1186090405a891d0b7e01d42a1801301f619f41bd836d0abe0fbc35e85f70f7e1dbc07784310bfe1854129862c81df0154024841d1026227404f840f11cd02d6056807500aa02e405a88c301de080c102889d04de22c2077c055016a03bc47f8075002603ec3208379061e0dcc3278bd50be638ac48f88f5090a) (ReplayFast.packedGroup 6 0x19e481389b6857f00741a781db1d650af653f814714990aee6e88a7e85030a0415d86910d122a2a15dc28114b21a1452a428b85163eb419e427992be25e413c8958857319e433982190b46377213bc44f04ed04ce4ab8132856f0e5c32840cf92ae033a159c39b127107f651e81fc80bf17cc02f40d594260352133c39f04cd07fe1c481fe856313ac26f415982b214aa157ced70b090aa633e870c854f087c11781b285430034628429d8bde184c2dd83bf0776109a14dc33f1dbe3e4a0b4c16905360a745ac8c5e852f0a5c2b2429194f60a4453e4297852e3dda0b4c1691a8a319214ec4b5095a317214dc4bd156612c463342998e6212cc859429394fe29f43418a4c852319fc53f428d817a0062145c5f320b10a2628f8a50850f0b8452642838506274c5224283850e0a0c13c8a3a850f28ac13a8a2c850b0d4c1a68b84850329fc53d8687149905a65b8816884ff0cfc5928f8284fb0d4c172427b85be12cc718427789724192139c43916a509c65af8439169909be64d8dd917c509ae0648c6684d30d4c80c426780660ce4202833c84c70d345ba424b84962782130c1151ee5097e25c8f22849727cc34189f4848b0d3c11ccf7f1f6508ce1f2848e84230cfc679420d863e1e0409b418781ae061a0fec38b142e030e1c580c2816b0e1c05a415f85ce12ec0af41e785ce12ec52641c984120a420dbc3e5022a032416f83c102b605846a4812b090e077c6a041af80aa3184064801b070a202c59b8b15182e3c047498439078e04ac6a0832703be004c1f883b6834b02440dc85051851053e2648f9f084a17ec78940ff874a069207ac4350c3d03c629a823281b33df47d840d181b203443ec40df895606ba010c347004102de087802a8117047c701402180423e440a740218116020c0458347016e008406f878b0421037e4c2808b868e02dc01080df01163ae45dd85ad1a19037e1a380b70b6e008404580df1b3207f458880ce81bf022c1a380b700420842045c347016e022c0108329070a2c547ab800d1caa3a9c12240b79fc64294045802101be32344cb80b71731037e06f80b70115037e0458385162a0ca406f80210a8600341258e550b26362c4cb8b8b177a06fc77740df9eae022a065c14d001900860108347036e02de03d802900ba2664078801880433f8c0108329019602dc0068347029a16dc11c8d9912a22a6406740b78196008405b834906823af45ce40cb80420e3c19480cb001a0d1c0db80df12a2428c0f340cb868e02de7ab81b6804326147f18020812f025c07f402180420e141c78329068e06dc0e48b15001a12e476787630eda1c7c383811112a20ca40068347070a39540328d8b1d4e00ac2c98b7f178e3a6416f84ff065a294c0b08a6314f237a435b86a50196103c05c867d13622a1c38e8a6c8043261419480b70f4e1d94739800d1be603d43b1871f0ed61e341a381b712a2037c1c28e5500ca083469b8f0f0042070400c80f1036902de1c28347016e06da127c42f09562bbc7f541c9823212920a7c08b07123c94045814f039238e4194800d071224cc16e8b4c8393093c49981c8849f093c61d808a849f07246ec814f01160e2416e83f716f9093629c89c88393022c1c483291c6e00320a7c08b049e09340e4838f075a1d946f98329001a24cc0a78e1d14222d3c72181bf09c23c8472a8b5c829f0724194824d001a093c1c783ad0ed638243b286ed1be6022c21c8a111c8613840a783f70aa1096e4a68a1884a706a47ef424f86520934006893301160724194824d001a0e3c8518a11075a1dac70483290f96150c0ea835d170a093c0df85931439093e36a80ea8393265c12681d50116094c12781c91c3a2d6a129c08b049e3874194824d001a022c12781d5039237641fb8bc0839328441c48e031d8e13cc0e4846f08ea1eec2f685ef0aee158429886bf0b2d093e12681d501160e24127809305ba2e72127ca11007a04ca126ce39011502d629b8e850185022e05a8985011509262b386490b2d02d619480b5001a022c0db82491e4e092e4998b7a84930ca405a800d01160e140db81d50492150c3d3876b0f1a019472a81291b16164c4998bbd09fe3c3c77781c103b206d414a8a5284930ca405a800d011606dc14d8e55048b2eec72c8d52816b08fc045c1b7016a0ca45fe808b001a24cc5cc82450f4e1d943b586ed0f1a10e468583a31c4607047878e811a1d09160db80b50652022c006893317321e2c686408b871e02d40db8bfd011609141d687630612391c7408d0b0afa343a122c0871b323432045c1b7016a2e6412482450a86022a122c0b5036e09145cc4249816a06dc686902d016a06dc122c997191906de7f181b68117022c03083711fee3aa4121c5a30b6213dc75b41b7816a0ca40db824317c208fc0068951130a2d320dbc0b506521e9c4cb876b0f1a1b1c1248243036e08fc00684b9130a0ca472a8b5b0b26362c5ae84ff1e1e3bbc53c81d71e7e02e20dbc7a70ed61e346008b51048a0dc40db81c11e1e3a046014249932e02d41c582430536091616e8b5084871e9c3b2838f06121bb43cd81b0848312e4006423f80fa363211ec38500fa015470540b59fc616b43eb80b482b30a7480040b5816a05640498d99007a2a940674159865202d4506800c816b42940ac823d205a007c3eb80b51775)))) (q (q (ReplayFast.packedGroup 6 0x36ec2b8405180a2012c1148051130a05940108faf193505960b28b7d06a6015465a8cad0aa218ac1c2802119360d546b08a6909ea0694533879e82cb008464d8faf16fa30b40108c9b06a60a641aa8fc701922b72028c26b057e09ac134805104520084049807d1eae0af467c8b9b0fea3d745ff8d0b06a60594707426b847e0142134c2290042014414e80871fee15440df895280a308a401080511a5a09a45e08353057e2f04637835501920b1a134c26900420334696405180a20b6c135822901262e6c1758d0b142215441298e090ed6251c72a8d1485d70d4c174c1a905c7405c3aa42db81263122135c051045209a6010809300f62ba467c4051845200f41c2805104d231cc55c800d16d60d540d483531ac23f1c4b589ed0bba0f5c1da8fbf076e0e7c4a084ed08020a1a134c22900a200f413484b905b60d547d78fc712822ee4135840306a6267216dc021174e34941a98a110aa2010466c825284d30e141348355073e00cc8358d611f8e250456f84ed09ea0ff42018eb514b60a1c1a98bc484d300845d381a904d1014602880cd001901461ad8e791c3a03340108d2500f600a425c8051082625c216ac3fd0806268a163cfc7133a100c4a042bf8126344a05dc0bb03690af6091809300fa3d5c49f8bff021226442a8429d8e0634b214bc3bd1d1a2bf41f141eb83d62ffa143c17907fa1aec308829d02dd08a614b82871a82284471c8ca50aa206fc652855118be0b7c1c082dd143208a45d842ad8352079480a871083033e740c042878cd20a1c14bc0931a050a1e14b8287070a06943058e12852f34e46528d41050e154431581bf14450a1e1c28055162a317c1c282dd1762396468e82758066006405e83551281069632e830509ea0c9a0a8c9dd1f86263a061c66300cd026e04d8a38816b104420d8fc680cf19f417540638cfa0b44031815100ce340c62f8ca505ce030c62f816909aa34e41768a4d022226fc08e82a3182a1584270820c80cf019c04580b500cf069425e815100c60b4433e8ed709aa0bb47b78067097a0e2c33e82ed12020e4c13a82e7149a14dc14b427597d2323c656810b04e9019e1c58d1505ba019a0d2c15100c60b4476b8c7107260a1c061c1a50116030a143c15105a2018c616867d02d2135448082ad0aa20c0414342ad85a2018c633867d02d231241c582651c060d7c0808275886a0c1a0a8c151070e3c920fdc01d069e3aca0a8c2d10cfa05a426a82f2826f041c09b8f171da1019e6a790371785018e168867d00c6019c0a88eb9034a0c04045867d037202441c3867d1dae252483d84b5195230640edc4e70871069632982ad05f617b433e821f045617bc1818052832703245d1415180ce12d4168867d09aa05447f182ec82a3018c03382d10cfa13540a88ed70326069433184b5058e29fa0d2c4b51dae34f4217811103b608320c9c4b50cfa322c68382e70cc60af20a8c2d10cfa135403384b500c63b5c0c986631a0e0e2c7958150832719f415e8a7f05ae374481389cb131607ea0a8c1d5038e3b5c69e8b3b176a10bc08889cd041a0cfc1a284e11a422d141f9894080cf018c168867d1dae318c33180671d72270418081a505d22962033c67d09aa05a476b8c630cc60af453f86790cf637448138a4314fa09d44db809080c70b4433e8ed7007a018c0ea838b00ce0b9c0a8866305aa13540c98e8505f6141c10f822b060629620c9c30105b50546031806700420b9c0ea84b105a200f433e8ed7057e0b8c17782fb06023fa43b687070326335484f8151181d064e1cf838b0a6e064c2b242efa0d62caa171c2ef05d90afe031806705ce0e2c0ea84b105a219f476b84d51202240c1768a4d15e20afc7f487651ce63dbc1b189d9025e41e460f42bf872212c4687842f1996044419d4151823e043c4dc406789620b44006806702a109f628386730c2605ba0a8c2d100c607541c884b1007a19f476b8c4d157e054417d8301187e0b844b3807b057e2dba0a8ced709aa31ac1c883af12e21d9403d874504fa2dba033c2331fcd018e168867d1dae05441c380631fc60b8c033866314220bfa033c2e3070e0e44258803d0cfa3b5c57382fb00cd0bfe18081b905b7252452c42d5896219f416a406382a20b4401e867d1dae018c3318fe3184a2b3c16d82fb060206e452c867b142a275483b812f17c10bee74281271e321682033c01103720b745c080c9021e019a178c0c912790bbe1c3893a80c70e1c6268c931e562e7c57d8c03023e018a0a8c4b105a219f476b84d505b63f8c17182ed04da0bbc3318a7f057a19e433d81470ce637440a842ef85de32c2176c30103722932171ced705da30c216dc4b10cfa0b6c1788c9285b712c417942d594fe0af433c867b028e19cc6e882e302a30b6c16a8a430bfe272c0a889d885e701fc4b842f18cc60e2c4a48a7e82a304bc0a88def0042268c395840d083214fc53883ed14d50bbe1c582dd206e2e02119c39f0066198c1c884b104650bb6331839109620034019839f075e08ce3b182330f121d740e084f90f92125419e42eb94fe051c6e882b913950ba633d8f7684670e7c01984b10732198c3b587630f121e343ae84f91c5e0cf41b38232837b19ec283902703790b960108b7685a70084644413f8f1213e41334071810219e4813813f00e10b4603e81fc858f) (q (ReplayFast.packedGroup 6 0x5e0018a1101a602fc04a8093020a01440018aa902ca005c6278c050756023625981f71fd1005e00b84b31fd21db438381d90eca1bb401080ab020204fc0198019011a3c2c8058bee81570e247f4876d0e0e1d8c3ae84b3004202ec1c884cf02ae24044df80ab073e00cc266842d1b0a0334664909f180507665c2909f16a1005e1af843700b230d40df800d0066395400c8c4d10f202f400b8aaa82af133c0ab41659f22000a09fccbf05be0bc207cc441071203e2082c051012a000c04980bf01a628446228b9701220b7c7c881b717f503e61cf84cd01f1034e71c8002819b240c31940bf8f96000a05dd06b160d02ae0068cbf020a2fe2001c09500a2000c0498d0d1a32341405580bb189603345ce40bb9a0a02e626984ab00fa25c2055cd05004233ec1ac8d0d09560e4421783af0ec61d7403d901c8007025402880bb04e6000c0558c471fd21d8c3b286ed004233dc4e180331caa0064687808d0a5e02e40df8cc31ede2ff409790511e16212c080823100d61fd205ccfe90ec63954687852f0ed6382443c86fb01a613845fe818d1ede069c7ef8cc2815701f47fb8953037e330a001c2730176025402880b9050e39541c88feb0eca37cc0f7828f0066006404687671bea1dac3c686ed0ec610bc25582851ede0a7429780090156000c1538f9b120604fc13384f902ca15c424681d91096231405f8362854f1e945a8429d989a434c60142859fd61d9c6fa8763085e0a145c28cc903520a720f7c1bf03de4324626428f80420e440068cfd1c2e14bc65f8f6f17f204bc708428780f60a1a05cc05101760a3c0288095017212ac03e87c31b5225c214ec52f0012000c01f40b99f260d7405c428f810e0a1e3fa87f301b201744a981010a92093a139c0bb00a209ae1c890a28453196c4bc40bb812a01440498d010452311472a8d0704d60c243fa887919ea06fc019809100323dbc5fd812f109601ac05d426b8a5e0e6413981bf04d509ce29783991c3609ae0488f6f20fe2fea114c07d1fee02440df8f5717f601642178e551a0e21e41cc84ee81630a3c6f240ab90f221dc31940958452387402880b1012a02ac11480211a4e39ec0068e79035f0f1c0d742298156025402880b10452390c2768a110056389c4058021164e34d45d4873507ba00342598e4d0eda03e4383826a845302ac04a8051045202c2135d09f181908a61148269847e0032114c0211a4e2ea4066c2691fd502ae0668faf00a202c404a822901560d547e38d610bba0e144a0819305aa31dc0648bc8817301f44b540ab895612cc6344095930a02c402880950172390c2708e39001a3fa4010876b1c1209ac5088b87037e03ac0558fdc84d73fa43b58e09004228447c8825315f62fc205cc0510162025405c42698ece37d413540b9870a08fc00684b31fd200843b287630ece37cc6fa8e5504d202e42708273050e06fc6678cd5085e14bc00480030f4a2e1a001c003000e0362143c0210df61554694862b19a909ce7f487671bea1d943768021162a09ac1394269896624044818fe90ece37d43b28e73004209ac1348ba484d706a41a9901284d309ac06c42479ac23c7c1e3833f075108d618d89430469025611482471c4e2844019839f212e41ac1c28e551b1a3e4400c8eb700de02f42768489067a142c04a857f12dd091e0588385045209a40288391075e091c3b1426b894a287c080829c848f0e14134839f212e41ac1c881ad06aa13546b08fc70672250427684011d6a13e41f282d514f617fc0bc824714fa16fc2fb87bd1bda09ac63680c9177d09ae3ae842f19ce059424782c1066109a60d68168845302c4028807d1cba3fbc71c838512e212ac0d68355207e2efa0d7c1111d8104c608a8ec0816304c40288d49047e26140588d1f18c22ecc0d78d3b14220f6c26780911d360b7c60b81b7819203f20d7cc6117660d2c01383951cb23bdc6a386d30da21b5c36f86ed0e3e387c0d78f6d036e0242058c38510162cdc1aa8d611f8e13d4058420b825635ca098c23f0261075e1c281ad86aa35847e384f5032741ac84b80b082a30cfc1974131930a04c41aa8fc707be35841c2815118ca2adc40680b1873e00cc4a0833915be0ff420184d9050e02c20a8c3551f8e35841c283df1f5e0d54835839f0066425c4a0833915be100c26c8eb5050e2edc0b480c905a904c64c2813105422d9c00d87091caa318a098cd8d130a0e140988b251c860f6c19f84e11c4e13b45088091037e0b7c1568bb715462a8426780f90e6a414c23b86f30c3606b2098c98500a209a419f8131078e0c8420b8415081e054421784af14ee240c48089a30326287c1ca85470a963be20a8cd1b175e0e540d480c9008626944d486d10a26082a098c2291caa0e1419f8131072a3c7c7fd8150826312bc0c98ba30352044402181310da604bc7398c07139e2c540484151895e10bc19f815103ae06a44f8841d0192261a0ebc309176a14bc27f891713fa28840eb8cc082a30c2478f81a7076a3efc0c484a5020209ac013842f01923bdc0a888150da639cc3ab829d8a9225da135cbb509fe29b44d3809f146d08a672a822884d326140288e551f8e0f5c1e38d6109c20e142768229094a26d40808eb10f0637fc18d809112ca2bfc1538ac08453346c5d78e591a7906962bf833c82cb0e643ae875f0922) (ReplayFast.packedGroup 6 0x5a051ce551fc6028c71c80211f5e00341a98f9107ee09ba06ac3010372266a068c0651e5e062a051cfe3001e008464c80a31962008464c83530a863d142c980d1195a08cc02440d1804240f464c40cd81fe390a051cfa5195d02560108b9480e700845d44057870a0e741aa81391ac20cd409f4039870e0e7c21d80f102de14cc26283f513923f2c0f94013845a42b2007cfe3001e2dd401c82e5038e2a4c00982e500ae2d345be80731fd61d94376827080af2df476b8b7f1eae2d7c1c880cd00ad00e67f1800f16ea2e040108b77007209d2039c07d020900e60108b77038e3d5c5af811900722dfc7f387651ce637cc1078094807300840b08b76801f3f8c01c800f05a6008476b8c9d047a003403980a317c501ce76b8c9d00e6420c64d402394160edc1ff8324801f00e47f182d31fc600e40108ad515a2327c1c9802317c6016406a8c9d0a5e003c0068241027a041c09d400f804214bc0078c9b074610d456b844f038e01f402a814109961de47d3801101f600b40e680d11fa5003e02c84ab1fd603643b2800f1ce61bb407a801100aa434c00640d58042008c5f1843507263af40068241020e13cc123402380422b4456a8f57001a090406a8c9d1fce1d947398df3041e008a06ac0211eae003406a8c9b074603ca06ac2650022044c1c984f301a900e672a803880eb0e7c0a184470f9216042534039873e00e47f18c93072601d47e883f5184a432c25c894709f21d943b58e730dda1e340638be1086a041c230861b1d3e13e464983f507261f240e08d890afe04342ba8c910cc21ee425084c90b2d031e1cf8143088e1f2425381c11fd901d66478075184a12ac64989470eda1c1c1058c93018e1f0a09ac2330269059607d802c818f04445678acd1592008c127862b019e324203acc8f085e12ac649839f006601f43e18075192214bc2b98663002f164c00b4075952203da01ccfe3038e41ac019839f00720d544a083f907e60e146b08fc7076e13d456f83fd00ea031c00c41058722041201cc275207a08fc227829902c2164c024867d09aa0d5419c89411ac23f1c52d8cd705aa00e44f84161873e03ce70180f30309055e1c185371a661e3c2748248829300845d541198232097a09fc3b709ea01d208cc4b9027e2a3c1aa8e6d088a046209ec3af0eca39cc6f9820f0279045608a811116c104fe1cd84a904ee38ac15983551cda19b408c413d81ea0d7a09dce11025a03e209cc3551c7d004e1aa8fc71ac20e1473680131ce104666b08e711f8d028e06484b9011e042c00d84350eaa1d943b68e730dbe1bb438386eb08c2028c6b18161059a1c5c39b410589561f0c0958e9302761bc41f287690422250207cc52f086a0e4c7f386330eca1d8c186830b1ce6361c2308db30c5218742cf4025888e0612011c111019212e44a383530eca1d9c3b686df1bea1c1c25f8ef7008635cc0b083cf0016009401181ab056a1c5409c40df871614dc06bc1c30ace192406940519cf6014206ac4ab085e091a027d0ab009d021e0108cf680a33b4c0438ff700a2034c06b84d31332017408c82431f41034e58d859880a30b440284081896e12c46a640519cf60142038cff70cfa0aa4114405181a600844c480510e0619f458380811c8e035467c80711579034e0438ff71b56034c69d80510cfa02443138dab0cb6037a069c0871fee034a06fc08712f1034e04380511b5619f4048865b14bd02e66448c9917c61d0c53982f7002102de146833680a3391c024808703f90126024800300a200b465380b701a6000c02481c4816f329c05c8c2f0042327465780b7194e118c64840b9994e02e40e280d380423ebc64e40b9994e32bc05c80d30042075c64e40d396fe329c2558391048a324205cce7b194e32bc64880b90e06327205cc4ab085e0d0405c814917d502e60438119030e0984008404980a2000c0248017017200b4069802d00423ebc26783db164a003474d833f04dd034e6148faf1c3a133c1ed8b25192e2de474d833f004e2f9405fc4391ae23bda05cc0170092000c0168051017e02e2066ce73139e025205fc02103ae3264006898516ee01cc57d8be280e70d4c039862b012902e60018ca3009230a400b8385005a01444c281ad16f212bc64b80b917ca02ee09784390e0a35ca05ccb79004e02e4369834b1ded02e6739908e816f0d54055c1af1f8d02567b78010802f0144001802d0092025400b80ab016e02e464686db16ea02ec57d8be081772b3c07c40b980a2000c1358016815702ac00b40958092000c0288095002e024c61280930db62dd41c8842f05561d8c3b38df50172324c004895481730e4415587630eba00cc06f40b784d6309204ac003012a02ae04982d2812b000c00b4049847e0122039ccf30eca39cc255842f08c204042524049812a0144001802d038e012405b80ab159e3234091807d1eba072c03940ab815602e41c890c0817338e45bd40b780a2000c01680b9015501ce03e87c305f204f2024c0ab00e602ac16980ab009203a2039c0211c723262024c04900e62dd204ac051000600b426980ab0e06021c6d58021012a3262055c23f002d02562558970802f024c64540038006284402880950006024c00b8d191a0a00ac0558c4b096602dc0ed8c00816f341462584b3023e133c05b89be8157048c22781ff00c9))) (q (q (ReplayFast.packedGroup 6 0x1d2c19e833f00c62e7a017c0090022001c5cc802f006200d403e87ce806b00bc03e8003002200240038b9f0a5e2e6c217839f0066003c0ea85430ae6198c00b4031806600240088007173200e4017c0090022003c0038b63000600c45cd83911fd6385c3b28763005e39cc376875d03ba041c37584931b3a039a018c39f001200440038b63152a000c0178b9f1f0e0fd419f90cb006a0ec403a87650eda2d447398707020e197c37583c71742077c0958f0d029d00be0048011001e001c5b18a9700060e4c7f38e170eca1d8c376807303b900b671a8d628013002472a8007004200bc5d2802d1c720032016c031000e00840178ba5175600440078003096612f45d38bad08762c940608e43067e2e1c270802c8063001c0108bab000600bc5d28011001e28445c381bf022e1bea017c021000e012c25584b704822e9c5d68a9f153600e40a0807d074600bc018898100ed012e01080071756419c54e8003075e012c3b28763170e1bb402a8f6f16ca2d4c039c10700e50026004803319ba0e141aa813912820fe402b8099003101ce1c9852f00b2080407c812d1ad1018e0e084f90f59001e72a8006808306fc031402d837e0bd2003c0070006150c008800f03aa164c010802d1f260d7467e81a9128e40fc3b3807d1bea404c150402d800e00440078021005a38e41508a11008206a413f80728083000c008800f0a86001c020802119aa06a413f8cd91fbd00b6003802d047e00440078021054206a41a98072805b001c008800f004234a40d4826906a60b8a003c0070006150c008800f03aa164c004802d14220e34024808106a63d14023876b189215447048252810300440078003189a332468a81a906a606fc13d4073a02e3d12004c011001e000c0ea85430011001e00185430022003c0ea8593001200b40398353000e3d148068c46800f0d4c1c980110006150c00781d5126e251c3b2876b0ec61d9c6f9878d0d8e37d486481a9000e0204024804703d502061cf81d507ea432c27c8527018e13845f7818d16421c8c1da8d6480e700446878073189900b67e8802d009101ce008835305d2003a004c39f0066164c1c2903d06aa0c8c192804912820ce456f83df07fa064c6c48ec5016e09f43e4821b1eae2c548028280800f0e4c001852f0022003c21a81b10012001c3d2407182420192031ce1702260b62025c0030022003c1d787651ce637cc11a4047872608cc69540038006011c03980210006011c00880a71729011e0108003008e395c008800f06a606a44a387671bea010c00880470042000c67d804b1b19011e76b8011001e008400185b703aa011c67e8b2b09e63b1c6c582b100e1011e001829b1c0604040088f450eca1d9c36f8df500c63b1c1e384bf1d7a011a031c02100c501c675a80ad1dce165c31a819a80c72c1c067404b80fa011e064800c807301f41f040038006004401c8b9d1f5e00e40018bbb00222e7411f8b6d207a0d540558bc0805b01f47458070800700b47d7802d1b1a01f472a8011001e075401c85930096000c33e808109aa011c1768f6f04e9012e81e802d802200e472a8d1706a63d14008800f007206a41a98e551a2e1d9c0168df51fa2406c021402d81c607546898233000500460168a09002100b676b802d009605240318a110145018e051808b0096008401680a316a600440108b871c7200340c1808d174d012e031802d1dae02bc00f8a9116de3f8c06f8f6f009613845ae8bc31c0a0e44259833f158e32ea057c0631dae00b45c8839f030a04cc2208447177a26cc0988bc280c7028c508839f00c6028e01680a3154a033a051c34d19e100b60168039014638e4010800d1dae060c697808b15f6303a051c039014600841a78ed7005a032c69440a3807200841a78ed715223d5c0518d2919aa1d0c60740a3872607ec270838b0475018e7bb8dad02e20b2c76e4039a0d6033a016c393015e07ea008cfe3001e024c008802d0072022c5a640398022003c18b8263002200845bb800f00c6024c76b8b5f005a2a4c0e38dd900722df2031ce39005b003c049801116f600b45be8011001e0c5c13180e9001d00b6008802116ee00b419f8f86805b00445bd80111dae2e041c98daf001d005e2c9804880233f8c00780930022005c76b8fe3001e0c5c016859700c500460078fe31dae005c051801103f613841a7801d144a0f1c3238ffd1af5005e0c180119fc6003c0498fe301720044615800f01923b5c658801d069e356467684e1002e1d9a05cc0111fc6003c05c8299069e3b5c0518238817300447f1800f069e032c1c580b90286321c06cc3a300660fd40d287c881730d3c05c814d06bd02e605c83a3071603c429b804b1d5102e621a8241026e0032025c93507463b5c01983f5067a3b1406f40119fc6003c0498fe30022008464c807d152202e2008c0111fc6003c00e834f062e0364025816681b300447f1800f069e3b5c0518dae81730e7c07b87c280233f8c00780931fc6003c18b834f1dae008403e8f5715223f445f180b90022327c3bc843502c9012e1c8804a81470e4c1c88cb6802f06346fa904c801f005c7f1800f16f62dd40108faf16ed005e72a8fe3001e028c6468acf038e38e461280211912005c6488039011607e200bc021191238e46128c930a860e3400b8c8e819f033c6cc4017826a) (ReplayFast.packedGroup 6 0xa401c8fe3012203b406f80c9018203e416f80fd00ea02b472a80cf1f22044c063403980c202dc01480c1029a03b406f80c9087204bc08181b7006a35bc17380c70dfa02e4093864b0902057201ac4af017500a602d8fe301f2017401a803902f63f8c02d8029006b0e8c223816101f206fc0c280da80533f8c07c805d016e00d4014803901b60e8c1c580f101da14dc49a816b009e05640dd404f81560e8c02780de80b702dc07680df019201ac05b80690122043c07680df01920e8c07c805d006a0b7c4bf892d0286111c4c6805b02de0c0406c86e3019639640554069815a01a402e8fe301f200e406780da80d701fc02e892c80d302dc07680df0192047402e8f9112fe0444063405d80ba01867f180f880bb03b406f80c5074606a402e83f51f0e432c19f841d0086336c36980350dda00a41fa8cdb00ea049c0638d6304ba059202ec0df0036032c3848e550155013e72c8ec52196032a01cc0b7007200a401a807505ce02e409380c70a8603b406f80c903aa3954055852f0992164c4cf89a3131e063c229815509c2153473a8e928073150c05b80ed01be00a401a80c903aa395401c859313360a5414f81b50316072c7ea403981660f1406e8257031500d601480b71caa00d408983f7018d00d60c18128805300a472a80b71c06044c73580c6805302dc03a8029017201941b7805d07461324118806900d6006405e849e805300a470180da8053040c84380c701da037c37587850e0e03241e040258f0e032a011cf870145003e3eb807b015a00a40be806106d6394401a8e228003000406f8e83026e033a000c001014e0462000cfe300463634007800101c6001c217807d1ede00240488115095e18ac0f482df032606fc3c180b10131008e6c6800f0a860004071804f00fe001c03e8009025e041c72a801680033f8c6c68e55074601f40008119004a055a000c07d00120e1472a903d0276003c04284a90976003401c8001034a28a466d866d004500e604c852f0a8600e41e3845308a23c7c2708ffb0b2603bc2a640859caa0264297854300fa00241c2903d00720e5c18483a3026e04ec0078085078e3c7c7fd859309fe245c53c84c902ea00340d68a0b034a013a042c0071caa02640078111070a0e8c09b813b010a0244054800d09920004223811d1452336c0b789bd0cda0ffc0d540019caa40f401c8001009d02a62a183850cfa188c09f859509c23c7c6b083df081e052453e40018612052c0e880e3001e10d409b813b00b2071404c839702ae04643c3852f01c21b743bd81ad06d22ac43a887a90cbe0034378861b09523a4c6b1812b02a6097478080a90002070c0a8897483870e5c25086610385055e79383a3026e04ec252815702510746731800e814b006c05241c981be03040f08074838b04440818054818715ac24184b50185070e27f856e8383268c4d68485134106e672c8030814b0324052413f827e1f420d8c52f056d06ae19281ab1f8d06be222861102dd06b621a8f290dd506ae26d8eb4834b0f5c6ca419b8a5e271a0c9d0c91c3207a2042c0851c3243220c7c9a50322152c15289aa8227024408980db015606fc864862b05be063c3d181a71c6607240c5418fa1920b7c83e418d9d6a36545054187837e07920bdced701b505e6084809082bf057c74d853b049905c6180865b13750146028800682bf11040b74107820e1bac3be815e82cf2844048415187ca05420b2c1bb0afe06d20b0cf6f0121053e02880de829b3dbc03a40238be6008a0a4c1790ca905160c68ec90321050627f8528827f386423240038006305209ec00302f504ee0018aa08273000c6a3413780062a8a09ac003166d024600180908267000c59841318006318a096c003167104860018b3a823f000c599411980062eca08bc0031a3d04360018d40820b000c6a440ff8006318207dc003194d03e60018c8a81ef000c65440f58006328a079c00315b503ae0018d3a81d3000c69c40e78006317a071c0031761037e0018b9681b7000c68240cb800633d2063c0031a0103060018d028173000c68440b780063112057c003161102b60018b0a8157000c68340a38006350a04cc003176902560018d3c811b000c6a5408780063292041c003185102060018c6480ef000c62e407580062fea039c003182d018e0018c1880ab000c609404f80062d52025c003180d011e0018be48083000c690403d8006347201cc003174500c60018d1a805f000c64b402180062c7a008c0031a45003e0018bae801b000c5db400980062d9a003cb790007000c3c5800313120024003800300421b6c67d4007800e26240014007801e000c00386db000607540288009001a008467c8fe90eca1bb40178011006201ec65f805d087204745fc402f80060754028800d1fd21db4383876b1c1212cc0108009142232fc075909f03822fe408f8230800f000c00386db005d00d60e58e7d031d00c625c8040801f001c0498003000e014401e800f00122bcc0108cf7160e090401483a3171201ec711814503da013c06d841d12e207442c9402f80120b4a008c009010d003e1c482dd000500264c28002800f020c001c011000e002404a8e5500220024003802f17362e7c001800f03aa150c0238016805f0e340088009000e2e6401784ab17360fd41cd84b916c6000c0198f870d8a)) (q (ReplayFast.packedGroup 6 0xf6c23d87470f5e110400f801d009a02041c680151f5e143a043c081005a19f458c406f80de00d4040802d0cfa0074034812701220b8404380bd015a01fa05ec29314b21a0452b40ad8236024400e8081005a19f403480a5015a058c3e185110b4a16c44a68f6104f1021e093846b02de0e7c091802d003a020433e8069009a01fc1408dbd009d01be2f8838d010200b41be84dd0a8200e4037863f024a1ec400fc12d0266007c406406f8be20df426e854100720ddc040802d0cfa00740ca865700de173c0348425050205cc03f4039803a11dc1ed8039139101be2a08377071a0204016867d003a065432b85cf00d20a0403f80a5058a01bc0b9821d06650206043801d1d06003c1c0802d0cfa14f40f88080810f1e4c016867d0103025c05e402d805a021c04083db003a030a043c01d1d060e240078793003a021c00b402d805e052c00e800f07b600b426780c39d360fdc05fce55002d00b60a58099003a00bc0078a11012200b4082800b819206fc023800a817b02cc3a04015845a08bc10d822703960052059cdb91bc9015e741805681330074741805707020f6c04c8322805306a40144081899e1344040403b833a00da005c01b05be079438787110dbe37d4021803b067e002c7e383c7042902c6112821704461ec41098037130d01ae0d08259006d0136741800e806f00dc0354001809a000204cc35b000101ee03d8000803f120c00f4093840e0632045c3a3033d00868358020810f0e940c04085808e3042041c3a3094d019e1d28d9a8013111c0044061874606ba02bc0b3001d01461d1817480930e8c7164047835200d2019c033073e0cf201ac02d005f0074741402d805a020c0178f57008d00be01a8093005a020c3c9808500a2016421b80490116042c00e8099201e005c1dc84ad0cc60e8401780670ef63fbc4178552809300b471c8082806b0184016823d010500b60308087000e00d481e802f004e0124045834b1dee1b4c3768057005a011a02bc17f006b01240458007038e021401a80470162015c01740b1810a001c0138049011600d402384af085e3b5c04c834b1dee1b4c73981e902c1021e00e806101260124003814b201e3964017903d010a005c33e84d5018501261ed80bd010a001c7e3833f1f5e00bc0138049083a3a6c05f804680933ebc017801d017a021c049900f01320214003819b0091021e00e80bd000e032404380490cfa052c50880b0810f0e9405e80851f5e00bc1ca80071f8e0cfc78f8381010e071c04b84cf02be011c21c86ef0ea63db41f28e2709da109439a86a71e1102f63a68093017a3ebc01740bd9cb2001a05dce8301b5017e0d4805e805300a412540219fc6008201fcfe3007d005e7f1801681733f8c0b840519fc6014205bcfe31ba502ce7f1814e81633f8c06a40499fc60122056cfe317e502a67f18af0814f3f8c15740a59fc6379a051cfe31bd102667f180fa812f3f8c06940939fc603da045cfe301e9021e7f180f2810b3f8c04340839fc6020a023cfe3008d01fe7f1830080f33f8c181406f9fc60bf2017cfe3005d01ae7f181b280d33f8c2c8405f8282355202acfe30436089c1814003800603a421b805480bb103c7a5405b9396016c347868b14a9016e52b86911511013e78f84151ac100ae3138623005500260a180968003000471c8007001100e60e38a09015d00a6014868f0d12281a012c0250155007600e8537000a09b41c5806f1b310076053808b1eae3f8c007878b0002007476b80cf20d60082002c38b000a3c9c048878b1422099476b800104ea13cc78f80d70a6a14cc00d802112ae3ad2010c02101e61c240904005800a2594048400582ce0012009ca05140219fc50140058a6e02443c580011522004c7b7838b000a0e7c4a08f871d4a05ba002c38b1dae0014007801d1e4a00fc01c81b8807f020c38482a0800b0254002813080273dbc3c5835d20d600cc1c58aa702de2a4476b80130886432c1fa85af007e3a346c48ec509b201e410d85bb092e2b942e88424807f0e2c2b185670c923c940694013806611344b485a70b720a2c7b3850b002601e2014c9e70d022792011c2df13a200fa00fc67d096a198c15d400d8c4612ec0f389bf054629f2003c14b000e01ec3c589891b1a003a003c00102ce03b4000800d1876001a006c14b001a003c076813703aa033c049400d81da04ec09b800d00020e0471380cc801b03b400083811e4a03b40008ed501da001c16f80011c4e0e0409b813b023206fc00f83270b261384276873500461c3c6f985550c36189423b800d098e005a011c007037e00047138381030e069c032825b0315007e07683db000100668358020800b003c00280191dae113c4c4800115c6139200cc041074e113c00c4005801e113c01480050db60002002c3cd003e044406484e5004610bc2578eb1041a1dfc2708df50dc20294002800b04123a5c01d4029889e003c76b89890051008e19f80228073003c7f1844f01261e2c014c7a1000100663eb8000801f02dc0148e55015600e4027800f01be006472c80ca803300cc14b8018809f018472a8039016e031c05680cf022500e605b8a1101220e2479280f905be00a41e380af1cd63e4416e810108de11a403a81c901be032400d9043074607d437084cd0a821c040a2815b00be04ac6fe4029816e) (ReplayFast.packedGroup 6 0x6001c0008793006a007402680050122002c72a8003000e007400d80010f26013409c903d001900160008793003a01346c6800f1caa40f40018007003600240028058801f08144ad8cdc8013000c0108006800b000c003801b001e00043c9801d009a0e140288009008e0014021833f12e9001600280350da61b643768e091ac639fc0f1400f80021e4c00e804d1caa40f47b78003000e018c042804a8013000c06480068003007400080be800b0004002801d017d00160008003000e052c00e804d000a40f40088e551cb20232002c003000e006c0a5801d009a40f472a802101920e140288047001225d419f80430da61b646f986c7000a04e4006c085022d0016001814b000e0074026838500a225d419f80471caa403c26482d7000a1b0c2fa8237009d0016001814b003a013401a82df0122129430d82a5000a06442968dfa8013000c003814b01610016001814b003a013401a82df01222d2c252400380060074000879303a6005a001c003005e003c6c6807b1ede006c72a813104ea00fa001c035000639540008483003a005a001c0030122039c72a8131003a005403b80ff009a432481e879d1b1e0a82001c01d00ae01ec6c64001802a000433e8003003a196a001c0150006000433e80090bb60012004c191002a000c000867d0bae00164b28654800709b40024001807a19f4000806f00aa01fc0048251015206640724001803a00240018013000219f404b800d003217b412c84150836102c2d485fd00d600ec01c80330b4e168c38d8a0b0cea0dc47a340138012000c33e800d1ed2007a006c67d012e004c00680090006065c03d80191caa259433a40138cfa025c009401f80fa35840264013803e009400980090cfa016c7b48d60803f007c208805d07fa009401180130012295c52a8a4b004e045c1958a5301120a22013c0150c4600c41958a5301123582012c0151d0602ec3da80c6803f000c00f80131f8d008e0098a46803f01f402640138012004c001800114ae007c311840f083a29244cd809d019226e40bb80fe803f00547418003018e0d5403e8e5500b201da009c67d00b6105421087b31336292404f8a30801b003400a803501220b84001867d00fa007409e8129017200ac31280ea801b00540068013000619f403e84d4801b1e4c0a1800d088e01241d1801d00a2007a009c03d001a004c514806102861e6422383a3007a007400fc4cd01260132009c015007a002433e80131b7200740488169009a0a0c1c281891d9500661138219006d004e33e80408013000c03e800300f6011c004867d0026025c4f14013802a007401a867d05ce01dc07f8623012e280a004c015004e19f403f8009006a007402684a5070a0a546f28069002613540b481470521004e004867d074606a400982c9003d003600e838500990026001867d001200340b68024801b000c03e8015003a000c004806d006a19f4026800d09aa01ec1c2802300510036026867d001a40f40278dbd0059003600481430019002633e8019001236e46f2867d00120ae400c4009803a00643c983a30bda19f4026903d009e0e142e88dbd005a0b3c00f800d00120884223808a805b073c29e80a6803300643c9801d009a19f4016903d001a013c6de8066801b00543c9804d207a00d433e8069008a071417380590056014c00680728057005433e8129005602e202cc015000e06e404a4053870a014a006c0b50019014e00380350192006c04783c10dfe1b7c0684045802a013403b813101fe0d7c150852f0c46016421a87870f3a1534270804e805b111c51484070105006633e8019012e1d0200cc019007a00b2020c097007100f603e8002805b005433e84d5003a01a401c402780f6000a00cc0030cfa009c03e8018804f073416181b4804b095405b4023816609f200fc04500c219d200cc25500f1000e00e80151d06363402680bb018e1e4c7ab86230182000c03a84ad00b2042c230877b1ade3a4c6b1812b04ba1f0c6f28024802b0e24032801508e6006400e8081005a19f403484d1009a049c05a80a300a500661c68081005a19f40de4015871a0204016867d037a005400c801f164a01c200fc339003a02040168e83071a02641ed80c1017602ac0cd80ca80330074040802d0cfa01a4741838d0032030402680ab00e2198c1ff8415082e29fc53a81c105022a2c243868b13b62a340b18dcf0136271200cc33f003a0204016867d00d2005401a838d01320d5400c81270122008c00f810d007a06c427f8abb00bd008e00e8081006a026402081390036011c01381bf004638e4098401f805a00d4093809105c20074040867d00d2198c52c80a512f5006600c801d010200b433e80690e8e007c21e80a080e30074040802d0cfa01a4741838d018201340558f310cc601c40918075012204244e24019803a0e34040802d013204d400c811f03360482037c21f045601e201cc0bd05261a3c3448a8c802b00b433e801d0be200542d985b5087a0f5401c8479024e2b6200ac5f1071a0204016801d00de021c7418015003e028406080ab0cc627147ab807102f201d2050c3db0f5e068c505401f805a00740408e83071a080c0968133015e198c1ed8a6f147202844e24015871a0204016801d009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27707 : (runProg 6 (evenMask 217) (s27707,get4 s27707 0) p27707).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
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
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1092 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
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
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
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
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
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
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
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
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1960 := (m.upC 38 0 [39, 36, 46] (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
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
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2672 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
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
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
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
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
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
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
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
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 50] [32] 0 1 (by decide))
  have Z4033 := (m.poolC true [7, 55] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4093 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4105 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 50] [32] 0 1 (by decide))
  have Z4353 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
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
  have Z4496 := (m.poolC true [28, 50] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4539 := (m.poolC true [31, 55] [32] 0 0 (by decide))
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
  have Z4632 := (m.poolC true [42, 50] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [50, 55] [4] 0 0 (by decide))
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
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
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
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [58] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [58] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 46] [58] 0 1 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6449 := (m.poolC false [23, 29] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6451 := (m.poolC false [23, 29] [58] 0 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6453 := (m.poolC false [23, 33] [24] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6455 := (m.poolC false [23, 33] [58] 0 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 34] [24] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 54] [58] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6496 := (m.poolC false [29, 33] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [24] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 45] [24] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6612 := (m.poolC false [39, 46] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6708 := (m.poolC false [53, 63] [58] 0 1 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 29, 46] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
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
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 33, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 29, 46] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 29, 46] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 34, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 45, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 46, 63] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [29, 33, 46] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [29, 34, 45] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [29, 34, 46] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [29, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [29, 34, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [29, 45, 46] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [29, 45, 63] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [29, 46, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [29, 46, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [29, 46, 63] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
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
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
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
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h6 h8 h10 h38 h52 h56 h70 h71 h74 h82 h85 h104 h108 h116
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u71 := posOk (f:=f) (i:=71) ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mpr h71)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u82 (R u70 (R u65 Z67 65) 70) 82)
  have u7 := (R u71 Z300 71)
  have u81 := (R u85 (R u82 (R u65 Z862 65) 82) 85)
  have u18 := (R u82 Z883 82)
  have u21 := (R u85 Z1042 85)
  have u86 := (R u85 (R u82 (R u70 Z1127 70) 82) 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s27707 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4060,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R Z5412 u56 56),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u108 Z2252 108),Z7359,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z3106 57)⟩,⟨⟨(R u71 Z384 71),Z4372,(R u71 Z384 71),(R u71 Z384 71)⟩,⟨Z1512,Z5854,Z1512,Z1512⟩,⟨Z2381,Z7638,Z2381,Z2381⟩,Z3267⟩,⟨⟨Z671,(R Z4657 u56 56),Z671,Z671⟩,⟨Z1656,Z6532,Z1656,Z1656⟩,⟨(R u52 Z2601 52),(R Z7742 u104 104),(R u52 Z2601 52),(R u52 Z2601 52)⟩,Z3471⟩,⟨⟨Z825,Z4911,Z825,Z825⟩,⟨(R u101 Z1936 101),Z6827,(R u101 Z1936 101),(R u101 Z1936 101)⟩,Z2850,Z3746⟩⟩,⟨⟨⟨Z88,Z4136,Z88,Z88⟩,⟨(R u91 Z1383 91),(R (R Z5499 u56 56) u86 86),(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2269 108),Z7390,(R u108 Z2269 108),(R u108 Z2269 108)⟩,Z3169⟩,⟨⟨(R u10 Z478 10),Z4460,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨Z1539,(R Z5998 u104 104),Z1539,Z1539⟩,⟨Z2431,Z7659,Z2431,Z2431⟩,Z3298⟩,⟨⟨(R u70 Z711 70),(R Z4712 u56 56),(R u70 Z711 70),(R u70 Z711 70)⟩,⟨Z1752,Z6578,Z1752,Z1752⟩,⟨(R u52 Z2662 52),(R Z7774 u104 104),(R u52 Z2662 52),(R u52 Z2662 52)⟩,Z3574⟩,⟨⟨(R u91 Z971 91),(R Z5032 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u101 Z1998 101),Z6847,(R u101 Z1998 101),(R u101 Z1998 101)⟩,(R u121 Z2930 121),Z3813⟩⟩,⟨⟨⟨(R Z166 u8 8),Z4216,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u27 Z1401 27),Z5677,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2311 101),Z7443,(R u101 Z2311 101),(R u101 Z2311 101)⟩,Z3195⟩,⟨⟨(R u91 Z557 91),Z4532,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1572 27),Z6449,(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2458 u44 44),(R Z7689 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,Z3314⟩,⟨⟨(R u71 Z759 71),(R Z4765 u8 8),(R u71 Z759 71),(R u71 Z759 71)⟩,⟨Z1819,Z6664,Z1819,Z1819⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7809 u104 104),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩,Z3620⟩,⟨⟨Z1148,(R Z5183 u56 56),Z1148,Z1148⟩,⟨(R u121 Z2106 121),Z6875,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u57 Z2948 57),Z3860⟩⟩,⟨⟨⟨(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),Z4296,(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z296 u66 66) u69 69) 70) u86 86)⟩,⟨Z1470,Z5776,Z1470,Z1470⟩,⟨(R Z2353 u38 38),(R Z7465 u104 104),(R Z2353 u38 38),(R Z2353 u38 38)⟩,Z3211⟩,⟨⟨Z621,Z4592,Z621,Z621⟩,⟨Z1621,Z6482,Z1621,Z1621⟩,⟨Z2541,(R Z7711 u104 104),Z2541,Z2541⟩,Z3415⟩,⟨⟨(R Z803 u8 8),(R Z4846 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u37 Z1879 37),Z6782,(R u37 Z1879 37),(R u37 Z1879 37)⟩,(R Z2801 u86 86),Z3670⟩,⟨⟨(R (R Z1225 u8 8) u56 56),Z5366,(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨Z2160,Z7333,Z2160,Z2160⟩,(R u121 Z2982 121),(R Z3976 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z4088,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1307,(R Z5431 u86 86),Z1307,Z1307⟩,⟨(R u108 Z2256 108),Z7364,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u121 Z3132 121)⟩,⟨⟨(R u70 Z391 70),Z4396,(R u70 Z391 70),(R u70 Z391 70)⟩,⟨Z1516,(R Z5869 u56 56),Z1516,Z1516⟩,⟨Z2390,Z7643,Z2390,Z2390⟩,Z3274⟩,⟨⟨(R u10 Z677 10),Z4668,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u37 (R u1 Z1672 1) 37),(R Z6538 u104 104),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R Z2641 u116 116),(R Z7747 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩,Z3539⟩,⟨⟨(R u82 Z924 82),(R Z4953 u86 86),(R u82 Z924 82),(R u82 Z924 82)⟩,⟨(R u101 (R u70 Z1940 70) 101),(R Z6831 u104 104),(R u101 (R u70 Z1940 70) 101),(R u101 (R u70 Z1940 70) 101)⟩,Z2858,Z3752⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4156,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u91 Z1388 91),Z5587,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u108 Z2274 108),(R Z7426 u104 104),(R u108 Z2274 108),(R u108 Z2274 108)⟩,Z3175⟩,⟨⟨(R u10 Z484 10),Z4476,(R u10 Z484 10),(R u10 Z484 10)⟩,⟨Z1549,Z6302,Z1549,Z1549⟩,⟨Z2435,(R Z7665 u104 104),Z2435,Z2435⟩,Z3302⟩,⟨⟨(R Z720 u74 74),Z4728,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨Z1765,Z6594,Z1765,Z1765⟩,⟨(R (R u52 Z2672 52) u56 56),Z7785,(R (R u52 Z2672 52) u56 56),(R (R u52 Z2672 52) u56 56)⟩,Z3591⟩,⟨⟨(R u52 Z1008 52),(R Z5051 u56 56),(R u52 Z1008 52),(R u52 Z1008 52)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6853,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,(R u121 Z2934 121),Z3820⟩⟩,⟨⟨⟨Z184,Z4236,Z184,Z184⟩,⟨(R u91 Z1421 91),(R Z5721 u56 56),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u101 Z2320 101),Z7448,(R u101 Z2320 101),(R u101 Z2320 101)⟩,Z3199⟩,⟨⟨(R u10 Z576 10),Z4544,(R u10 Z576 10),(R u10 Z576 10)⟩,⟨(R u91 Z1586 91),Z6453,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2467 108),Z7695,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3331⟩,⟨⟨Z773,(R Z4772 u8 8),Z773,Z773⟩,⟨Z1825,Z6708,Z1825,Z1825⟩,⟨Z2762,(R Z7816 u104 104),Z2762,Z2762⟩,Z3637⟩,⟨⟨(R u71 Z1184 71),Z5192,(R u71 Z1184 71),(R u71 Z1184 71)⟩,⟨(R u10 Z2124 10),Z6882,(R u10 Z2124 10),(R u10 Z2124 10)⟩,(R u57 Z2952 57),Z3866⟩⟩,⟨⟨⟨(R u71 Z332 71),Z4312,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u85 Z1493 85),(R Z5784 u56 56),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨Z2362,Z7476,Z2362,Z2362⟩,Z3236⟩,⟨⟨Z643,(R Z4608 u56 56),Z643,Z643⟩,⟨Z1628,Z6490,Z1628,Z1628⟩,⟨Z2573,Z7724,Z2573,Z2573⟩,Z3437⟩,⟨⟨Z809,(R Z4861 u8 8),Z809,Z809⟩,⟨(R (R u37 Z1888 37) u38 38),Z6787,(R (R u37 Z1888 37) u38 38),(R (R u37 Z1888 37) u38 38)⟩,(R Z2805 u86 86),Z3692⟩,⟨⟨Z1233,Z5376,Z1233,Z1233⟩,⟨Z2188,Z7338,Z2188,Z2188⟩,(R u57 (R u27 Z3014 27) 57),(R Z4004 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z4100,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1356 u74 74),(R Z5443 u86 86),(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u108 Z2261 108),Z7369,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z3142 121)⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z4424,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1526,Z5982,Z1526,Z1526⟩,⟨Z2404,Z7649,Z2404,Z2404⟩,Z3283⟩,⟨⟨(R u10 Z684 10),Z4684,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6548,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨Z2646,Z7758,Z2646,Z2646⟩,Z3547⟩,⟨⟨(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),Z4979,(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z934 u66 66) u81 81) 82) u86 86)⟩,⟨(R u37 Z1960 37),Z6837,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2907 u116 116),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4176 u56 56),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u91 Z1392 91),(R Z5604 u56 56),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u37 Z2281 37),Z7432,(R u37 Z2281 37),(R u37 Z2281 37)⟩,Z3182⟩,⟨⟨(R u27 Z531 27),Z4496,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u27 Z1554 27),(R Z6317 u104 104),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2443,Z7676,Z2443,Z2443⟩,Z3306⟩,⟨⟨Z734,(R Z4739 u8 8),Z734,Z734⟩,⟨Z1788,(R Z6610 u104 104),Z1788,Z1788⟩,⟨(R u101 Z2729 101),Z7790,(R u101 Z2729 101),(R u101 Z2729 101)⟩,Z3596⟩,⟨⟨(R u82 Z1029 82),(R Z5084 u56 56),(R u82 Z1029 82),(R u82 Z1029 82)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),(R Z6858 u104 104),(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2939 121),Z3830⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4248,(R Z189 u66 66),(R Z189 u66 66)⟩,⟨(R u91 Z1425 91),(R Z5739 u56 56),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2330,(R Z7453 u104 104),Z2330,Z2330⟩,Z3203⟩,⟨⟨(R u108 Z598 108),Z4560,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u91 Z1596 91),Z6457,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R u108 Z2474 108),Z7700,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3351⟩,⟨⟨Z783,(R (R Z4802 u8 8) u86 86),Z783,Z783⟩,⟨(R u52 Z1834 52),Z6769,(R u52 Z1834 52),(R u52 Z1834 52)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7836,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩,Z3644⟩,⟨⟨(R u71 Z1193 71),(R (R Z5218 u56 56) u86 86),(R u71 Z1193 71),(R u71 Z1193 71)⟩,⟨(R u10 Z2137 10),Z7298,(R u10 Z2137 10),(R u10 Z2137 10)⟩,(R u121 Z2974 121),Z3875⟩⟩,⟨⟨⟨(R u71 (R Z347 u69 69) 71),(R Z4332 u86 86),(R u71 (R Z347 u69 69) 71),(R u71 (R Z347 u69 69) 71)⟩,⟨Z1502,(R Z5819 u56 56),Z1502,Z1502⟩,⟨Z2369,Z7481,Z2369,Z2369⟩,Z3245⟩,⟨⟨Z650,Z4624,Z650,Z650⟩,⟨Z1632,Z6500,Z1632,Z1632⟩,⟨(R u82 Z2585 82),Z7731,(R u82 Z2585 82),(R u82 Z2585 82)⟩,Z3446⟩,⟨⟨Z813,(R (R Z4885 u8 8) u56 56),Z813,Z813⟩,⟨(R u101 Z1892 101),Z6792,(R u101 Z1892 101),(R u101 Z1892 101)⟩,(R Z2829 u56 56),Z3707⟩,⟨⟨Z1244,(R Z5399 u56 56),Z1244,Z1244⟩,⟨(R u108 Z2197 108),Z7344,(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 (R u91 Z3040 91) 121),(R Z4032 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),Z4112,(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81),(R (R (R (R u65 Z34 65) u66 66) u69 69) u81 81)⟩,⟨(R u91 Z1379 91),(R (R Z5460 u56 56) u86 86),(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R Z7375 u104 104),(R u108 Z2265 108),(R u108 Z2265 108)⟩,Z3155⟩,⟨⟨(R Z455 u74 74),Z4444,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨Z1532,Z5992,Z1532,Z1532⟩,⟨Z2418,Z7654,Z2418,Z2418⟩,Z3294⟩,⟨⟨(R u70 Z699 70),(R Z4696 u56 56),(R u70 Z699 70),(R u70 Z699 70)⟩,⟨Z1726,Z6564,Z1726,Z1726⟩,⟨(R u52 Z2655 52),Z7767,(R u52 Z2655 52),(R u52 Z2655 52)⟩,Z3566⟩,⟨⟨(R u27 Z951 27),Z5000,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u37 Z1972 37),Z6842,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R (R Z2911 u104 104) u116 116),Z3764⟩⟩,⟨⟨⟨Z161,Z4200,Z161,Z161⟩,⟨(R u27 Z1397 27),(R Z5649 u56 56),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u37 Z2296 37),(R Z7436 u104 104),(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3188⟩,⟨⟨(R u91 Z548 91),Z4516,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1564 27),Z6332,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2450,Z7681,Z2450,Z2450⟩,Z3310⟩,⟨⟨(R u71 Z752 71),(R Z4759 u8 8),(R u71 Z752 71),(R u71 Z752 71)⟩,⟨Z1814,(R Z6622 u104 104),Z1814,Z1814⟩,⟨(R u101 Z2738 101),(R Z7803 u104 104),(R u101 Z2738 101),(R u101 Z2738 101)⟩,Z3614⟩,⟨⟨(R (R u85 (R Z1092 u69 69) 85) u86 86),(R Z5144 u56 56),(R (R u85 (R Z1092 u69 69) 85) u86 86),(R (R u85 (R Z1092 u69 69) 85) u86 86)⟩,⟨(R u121 Z2093 121),Z6869,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u121 Z2944 121),Z3841⟩⟩,⟨⟨⟨(R u37 (R u1 Z212 1) 37),Z4276,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u91 Z1429 91),(R Z5749 u56 56),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2348,Z7459,Z2348,Z2348⟩,Z3207⟩,⟨⟨(R u108 Z610 108),(R Z4576 u56 56),(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1608,(R Z6462 u104 104),Z1608,Z1608⟩,⟨(R u121 Z2516 121),(R Z7706 u104 104),(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3357⟩,⟨⟨Z796,(R (R Z4834 u8 8) u56 56),Z796,Z796⟩,⟨(R u108 Z1853 108),Z6774,(R u108 Z1853 108),(R u108 Z1853 108)⟩,Z2781,Z3663⟩,⟨⟨Z1203,(R Z5294 u56 56),Z1203,Z1203⟩,⟨Z2148,Z7304,Z2148,Z2148⟩,(R u121 Z2978 121),Z3881⟩⟩,⟨⟨⟨(R u71 (R Z352 u69 69) 71),(R (R Z4355 u56 56) u86 86),(R u71 (R Z352 u69 69) 71),(R u71 (R Z352 u69 69) 71)⟩,⟨Z1507,(R Z5843 u56 56),Z1507,Z1507⟩,⟨Z2377,Z7633,Z2377,Z2377⟩,Z3262⟩,⟨⟨(R Z666 u69 69),Z4640,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨Z1651,(R Z6504 u104 104),Z1651,Z1651⟩,⟨Z2594,Z7736,Z2594,Z2594⟩,Z3465⟩,⟨⟨Z819,(R (R Z4899 u8 8) u56 56),Z819,Z819⟩,⟨(R u101 Z1898 101),(R Z6821 u104 104),(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2839,Z3722⟩,⟨⟨(R Z1248 u86 86),(R Z5404 u56 56),(R Z1248 u86 86),(R Z1248 u86 86)⟩,⟨(R u108 Z2205 108),Z7353,(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u108 Z3090 108),(R Z4040 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z4072,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),(R Z5413 u56 56),(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2253 108),Z7360,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u71 Z385 71),Z4376,(R u71 Z385 71),(R u71 Z385 71)⟩,⟨Z1513,(R Z5857 u56 56),Z1513,Z1513⟩,⟨Z2382,Z7640,Z2382,Z2382⟩,Z3268⟩,⟨⟨(R u10 Z672 10),(R Z4659 u56 56),(R u10 Z672 10),(R u10 Z672 10)⟩,⟨Z1657,Z6533,Z1657,Z1657⟩,⟨(R u52 Z2604 52),(R Z7743 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩,Z3472⟩,⟨⟨Z827,Z4914,Z827,Z827⟩,⟨(R u101 Z1937 101),Z6828,(R u101 Z1937 101),(R u101 Z1937 101)⟩,Z2853,Z3747⟩⟩,⟨⟨⟨(R u1 Z90 1),Z4140,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u91 Z1384 91),(R (R Z5504 u56 56) u86 86),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2270 108),Z7423,(R u108 Z2270 108),(R u108 Z2270 108)⟩,Z3172⟩,⟨⟨(R u10 Z480 10),Z4464,(R u10 Z480 10),(R u10 Z480 10)⟩,⟨Z1542,(R Z6000 u104 104),Z1542,Z1542⟩,⟨Z2432,(R Z7661 u104 104),Z2432,Z2432⟩,Z3299⟩,⟨⟨(R u70 Z712 70),(R Z4716 u56 56),(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R Z1760 u66 66),Z6580,(R Z1760 u66 66),(R Z1760 u66 66)⟩,⟨(R u52 Z2663 52),(R Z7775 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩,Z3575⟩,⟨⟨(R u91 Z979 91),(R Z5038 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R u101 (R u71 Z1999 71) 101),(R Z6848 u104 104),(R u101 (R u71 Z1999 71) 101),(R u101 (R u71 Z1999 71) 101)⟩,(R u121 Z2931 121),Z3814⟩⟩,⟨⟨⟨(R Z167 u8 8),Z4220,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u27 Z1402 27),(R Z5689 u56 56),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u101 Z2313 101),Z7444,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3196⟩,⟨⟨Z560,Z4536,Z560,Z560⟩,⟨(R u91 Z1580 91),Z6450,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R Z2460 u44 44),Z7691,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3316⟩,⟨⟨(R u71 Z765 71),(R Z4766 u8 8),(R u71 Z765 71),(R u71 Z765 71)⟩,⟨(R u52 Z1821 52),Z6672,(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨Z2753,(R Z7810 u104 104),Z2753,Z2753⟩,Z3632⟩,⟨⟨(R Z1173 u7 7),(R Z5187 u56 56),(R Z1173 u7 7),(R Z1173 u7 7)⟩,⟨(R u121 Z2109 121),Z6876,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R u57 Z2949 57),Z3861⟩⟩,⟨⟨⟨(R (R u70 (R Z297 u69 69) 70) u86 86),(R Z4300 u56 56),(R (R u70 (R Z297 u69 69) 70) u86 86),(R (R u70 (R Z297 u69 69) 70) u86 86)⟩,⟨(R u85 Z1475 85),(R Z5779 u56 56),(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R Z2354 u38 38),(R Z7466 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,Z3219⟩,⟨⟨Z639,Z4596,Z639,Z639⟩,⟨Z1622,Z6484,Z1622,Z1622⟩,⟨Z2547,Z7718,Z2547,Z2547⟩,Z3417⟩,⟨⟨Z806,(R Z4847 u8 8),Z806,Z806⟩,⟨(R u37 Z1880 37),Z6783,(R u37 Z1880 37),(R u37 Z1880 37)⟩,(R Z2802 u86 86),Z3689⟩,⟨⟨(R (R Z1226 u8 8) u56 56),(R Z5369 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R Z2168 u74 74),Z7334,(R Z2168 u74 74),(R Z2168 u74 74)⟩,Z2998,(R Z3980 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z4093,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z1329 u18 18),(R Z5432 u86 86),(R Z1329 u18 18),(R Z1329 u18 18)⟩,⟨(R u108 Z2257 108),Z7365,(R u108 Z2257 108),(R u108 Z2257 108)⟩,(R u121 Z3136 121)⟩,⟨⟨(R u70 Z393 70),(R Z4408 u56 56),(R u70 Z393 70),(R u70 Z393 70)⟩,⟨Z1518,(R Z5870 u56 56),Z1518,Z1518⟩,⟨Z2392,(R Z7644 u104 104),Z2392,Z2392⟩,Z3276⟩,⟨⟨(R u10 Z678 10),Z4672,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u37 (R u1 Z1677 1) 37),(R Z6540 u104 104),(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R Z2642 u116 116),Z7754,(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3540⟩,⟨⟨(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R Z4954 u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z930 u66 66) u81 81) 82) u86 86)⟩,⟨(R u101 (R u70 Z1941 70) 101),Z6833,(R u101 (R u70 Z1941 70) 101),(R u101 (R u70 Z1941 70) 101)⟩,Z2887,Z3754⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4164,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u91 Z1389 91),Z5591,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u108 Z2275 108),Z7428,(R u108 Z2275 108),(R u108 Z2275 108)⟩,Z3178⟩,⟨⟨(R u10 Z485 10),Z4480,(R u10 Z485 10),(R u10 Z485 10)⟩,⟨(R Z1550 u86 86),Z6313,(R Z1550 u86 86),(R Z1550 u86 86)⟩,⟨Z2437,(R Z7666 u104 104),Z2437,Z2437⟩,Z3303⟩,⟨⟨Z724,Z4732,Z724,Z724⟩,⟨Z1773,Z6596,Z1773,Z1773⟩,⟨(R (R u52 Z2673 52) u56 56),Z7786,(R (R u52 Z2673 52) u56 56),(R (R u52 Z2673 52) u56 56)⟩,Z3593⟩,⟨⟨(R u52 Z1009 52),(R Z5052 u56 56),(R u52 Z1009 52),(R u52 Z1009 52)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6854,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,(R u121 Z2935 121),Z3822⟩⟩,⟨⟨⟨Z185,(R Z4239 u56 56),Z185,Z185⟩,⟨(R u91 Z1422 91),(R Z5728 u56 56),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u101 Z2322 101),Z7450,(R u101 Z2322 101),(R u101 Z2322 101)⟩,Z3200⟩,⟨⟨(R u10 Z577 10),Z4548,(R u10 Z577 10),(R u10 Z577 10)⟩,⟨(R u91 Z1590 91),Z6454,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R u108 Z2468 108),Z7696,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3337⟩,⟨⟨Z777,(R Z4781 u8 8),Z777,Z777⟩,⟨(R u52 Z1828 52),Z6764,(R u52 Z1828 52),(R u52 Z1828 52)⟩,⟨Z2771,(R Z7817 u104 104),Z2771,Z2771⟩,Z3639⟩,⟨⟨(R u85 (R u71 Z1186 71) 85),Z5199,(R u85 (R u71 Z1186 71) 85),(R u85 (R u71 Z1186 71) 85)⟩,⟨(R u10 Z2126 10),Z7295,(R u10 Z2126 10),(R u10 Z2126 10)⟩,(R u57 Z2953 57),Z3868⟩⟩,⟨⟨⟨(R u71 Z334 71),(R Z4320 u86 86),(R u71 Z334 71),(R u71 Z334 71)⟩,⟨Z1496,(R Z5798 u56 56),Z1496,Z1496⟩,⟨Z2365,Z7477,Z2365,Z2365⟩,Z3239⟩,⟨⟨Z644,Z4612,Z644,Z644⟩,⟨Z1629,Z6494,Z1629,Z1629⟩,⟨(R u82 Z2574 82),Z7725,(R u82 Z2574 82),(R u82 Z2574 82)⟩,Z3441⟩,⟨⟨Z810,(R (R Z4864 u8 8) u56 56),Z810,Z810⟩,⟨(R u101 Z1889 101),Z6788,(R u101 Z1889 101),(R u101 Z1889 101)⟩,Z2806,Z3694⟩,⟨⟨Z1235,Z5377,Z1235,Z1235⟩,⟨(R Z2193 u44 44),Z7340,(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u57 (R u27 Z3015 27) 57),(R Z4008 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4104,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u27 Z1363 27),(R Z5447 u86 86),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u108 Z2262 108),(R Z7371 u104 104),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R u1 Z417 1),Z4428,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1527,Z5984,Z1527,Z1527⟩,⟨Z2406,Z7650,Z2406,Z2406⟩,Z3291⟩,⟨⟨Z687,Z4688,Z687,Z687⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6552,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R u52 Z2649 52),Z7760,(R u52 Z2649 52),(R u52 Z2649 52)⟩,Z3550⟩,⟨⟨Z936,Z4981,Z936,Z936⟩,⟨(R u37 Z1961 37),Z6838,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R (R Z2908 u104 104) u116 116),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4180,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u91 Z1393 91),Z5615,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2284 37),Z7433,(R u37 Z2284 37),(R u37 Z2284 37)⟩,Z3184⟩,⟨⟨(R u91 Z541 91),(R Z4500 u56 56),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1558 27),(R Z6318 u104 104),(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2444,Z7677,Z2444,Z2444⟩,Z3307⟩,⟨⟨Z737,(R Z4744 u8 8),Z737,Z737⟩,⟨Z1799,(R Z6612 u104 104),Z1799,Z1799⟩,⟨(R u101 Z2732 101),Z7794,(R u101 Z2732 101),(R u101 Z2732 101)⟩,Z3602⟩,⟨⟨(R Z1040 u116 116),(R Z5095 u86 86),(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u57 Z2067 57),(R Z6860 u104 104),(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u121 Z2940 121),Z3833⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4256 u86 86),(R Z190 u66 66),(R Z190 u66 66)⟩,⟨(R u91 Z1426 91),(R Z5743 u56 56),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2341,Z7455,Z2341,Z2341⟩,Z3204⟩,⟨⟨(R u108 Z600 108),Z4564,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u91 Z1597 91),Z6458,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u108 Z2480 108),Z7702,(R u108 Z2480 108),(R u108 Z2480 108)⟩,Z3352⟩,⟨⟨Z784,(R (R (R Z4809 u8 8) u56 56) u86 86),Z784,Z784⟩,⟨(R u52 Z1837 52),Z6770,(R u52 Z1837 52),(R u52 Z1837 52)⟩,⟨(R Z2778 u38 38),Z7840,(R Z2778 u38 38),(R Z2778 u38 38)⟩,Z3645⟩,⟨⟨(R u71 Z1194 71),(R Z5221 u86 86),(R u71 Z1194 71),(R u71 Z1194 71)⟩,⟨(R Z2138 u44 44),(R Z7299 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,(R u121 Z2975 121),Z3876⟩⟩,⟨⟨⟨(R u71 (R Z348 u69 69) 71),(R Z4344 u86 86),(R u71 (R Z348 u69 69) 71),(R u71 (R Z348 u69 69) 71)⟩,⟨Z1503,Z5829,Z1503,Z1503⟩,⟨Z2371,Z7482,Z2371,Z2371⟩,Z3258⟩,⟨⟨Z654,Z4628,Z654,Z654⟩,⟨Z1642,(R Z6501 u104 104),Z1642,Z1642⟩,⟨(R u82 Z2586 82),Z7732,(R u82 Z2586 82),(R u82 Z2586 82)⟩,Z3447⟩,⟨⟨Z815,(R Z4887 u8 8),Z815,Z815⟩,⟨(R u101 Z1894 101),Z6818,(R u101 Z1894 101),(R u101 Z1894 101)⟩,(R Z2830 u56 56),Z3713⟩,⟨⟨Z1245,Z5401,Z1245,Z1245⟩,⟨(R u108 Z2198 108),(R Z7345 u104 104),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 (R u91 Z3041 91) 121),(R (R Z4033 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z37 1) 10),Z4116,(R u10 (R u1 Z37 1) 10),(R u10 (R u1 Z37 1) 10)⟩,⟨(R u91 Z1380 91),(R Z5462 u86 86),(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2266 108),(R Z7376 u104 104),(R u108 Z2266 108),(R u108 Z2266 108)⟩,Z3158⟩,⟨⟨(R u10 Z471 10),Z4448,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1533,Z5994,Z1533,Z1533⟩,⟨Z2427,Z7655,Z2427,Z2427⟩,Z3295⟩,⟨⟨Z701,Z4700,Z701,Z701⟩,⟨(R Z1734 u38 38),Z6568,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u52 Z2656 52),(R Z7770 u104 104),(R u52 Z2656 52),(R u52 Z2656 52)⟩,Z3569⟩,⟨⟨(R u27 Z954 27),(R Z5008 u56 56),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u101 Z1995 101),Z6843,(R u101 Z1995 101),(R u101 Z1995 101)⟩,(R u57 Z2915 57),Z3799⟩⟩,⟨⟨⟨(R Z162 u8 8),Z4204,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u27 Z1398 27),Z5656,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2304 101),Z7439,(R u101 Z2304 101),(R u101 Z2304 101)⟩,Z3192⟩,⟨⟨(R u91 Z550 91),Z4520,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1565 27),Z6338,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2451,Z7685,Z2451,Z2451⟩,Z3311⟩,⟨⟨Z754,(R Z4761 u8 8),Z754,Z754⟩,⟨Z1815,(R Z6624 u104 104),Z1815,Z1815⟩,⟨(R u101 Z2740 101),(R Z7805 u104 104),(R u101 Z2740 101),(R u101 Z2740 101)⟩,Z3615⟩,⟨⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),Z5146,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u86 86)⟩,⟨(R u121 Z2096 121),Z6871,(R u121 Z2096 121),(R u121 Z2096 121)⟩,(R u121 Z2945 121),Z3854⟩⟩,⟨⟨⟨(R u70 Z288 70),Z4280,(R u70 Z288 70),(R u70 Z288 70)⟩,⟨(R u91 Z1430 91),(R Z5770 u56 56),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2350 u38 38),Z7460,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3208⟩,⟨⟨(R u108 Z611 108),Z4580,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1616,(R Z6464 u104 104),Z1616,Z1616⟩,⟨(R u121 Z2519 121),(R Z7707 u104 104),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3359⟩,⟨⟨(R Z798 u8 8),(R Z4838 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u108 Z1859 108),Z6776,(R u108 Z1859 108),(R u108 Z1859 108)⟩,Z2784,Z3665⟩,⟨⟨Z1206,(R Z5309 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2154 108),Z7305,(R u108 Z2154 108),(R u108 Z2154 108)⟩,(R u121 Z2979 121),Z3882⟩⟩,⟨⟨⟨(R u71 (R u70 Z380 70) 71),(R (R Z4356 u56 56) u86 86),(R u71 (R u70 Z380 70) 71),(R u71 (R u70 Z380 70) 71)⟩,⟨Z1509,(R Z5847 u56 56),Z1509,Z1509⟩,⟨Z2378,Z7634,Z2378,Z2378⟩,Z3263⟩,⟨⟨(R Z668 u69 69),Z4644,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1653,Z6522,Z1653,Z1653⟩,⟨(R u52 Z2595 52),Z7738,(R u52 Z2595 52),(R u52 Z2595 52)⟩,Z3467⟩,⟨⟨Z820,(R (R Z4900 u8 8) u56 56),Z820,Z820⟩,⟨(R u101 Z1899 101),Z6823,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2841,Z3742⟩,⟨⟨(R Z1249 u86 86),Z5405,(R Z1249 u86 86),(R Z1249 u86 86)⟩,⟨Z2222,(R Z7354 u104 104),Z2222,Z2222⟩,(R u108 Z3097 108),(R Z4044 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4080,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z5414 u56 56),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2254 108),Z7361,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z3118 57)⟩,⟨⟨(R u71 Z387 71),Z4380,(R u71 Z387 71),(R u71 Z387 71)⟩,⟨Z1514,(R Z5863 u56 56),Z1514,Z1514⟩,⟨Z2388,Z7641,Z2388,Z2388⟩,Z3270⟩,⟨⟨Z674,(R Z4660 u56 56),Z674,Z674⟩,⟨Z1658,Z6534,Z1658,Z1658⟩,⟨Z2606,(R Z7745 u104 104),Z2606,Z2606⟩,Z3473⟩,⟨⟨Z828,Z4945,Z828,Z828⟩,⟨(R u101 (R u70 Z1938 70) 101),Z6829,(R u101 (R u70 Z1938 70) 101),(R u101 (R u70 Z1938 70) 101)⟩,Z2855,Z3749⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4148,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z1385 91),(R Z5508 u86 86),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2272 108),Z7424,(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3173⟩,⟨⟨(R u10 Z481 10),Z4468,(R u10 Z481 10),(R u10 Z481 10)⟩,⟨Z1545,Z6008,Z1545,Z1545⟩,⟨Z2433,(R Z7662 u104 104),Z2433,Z2433⟩,Z3300⟩,⟨⟨Z713,(R Z4720 u56 56),Z713,Z713⟩,⟨(R Z1761 u66 66),Z6590,(R Z1761 u66 66),(R Z1761 u66 66)⟩,⟨(R u52 Z2667 52),Z7782,(R u52 Z2667 52),(R u52 Z2667 52)⟩,Z3578⟩,⟨⟨(R u91 Z980 91),(R Z5043 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 (R u71 Z2000 71) 101),Z6850,(R u101 (R u71 Z2000 71) 101),(R u101 (R u71 Z2000 71) 101)⟩,(R u121 Z2932 121),Z3816⟩⟩,⟨⟨⟨Z172,Z4228,Z172,Z172⟩,⟨(R u27 Z1403 27),Z5691,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u101 Z2316 101),(R Z7445 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3197⟩,⟨⟨Z565,(R Z4539 u56 56),Z565,Z565⟩,⟨(R u91 Z1584 91),Z6451,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2462 108),Z7692,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3321⟩,⟨⟨(R u71 Z768 71),(R Z4767 u8 8),(R u71 Z768 71),(R u71 Z768 71)⟩,⟨Z1822,Z6680,Z1822,Z1822⟩,⟨Z2758,(R Z7811 u104 104),Z2758,Z2758⟩,Z3633⟩,⟨⟨(R (R Z1174 u7 7) u21 21),(R Z5189 u56 56),(R (R Z1174 u7 7) u21 21),(R (R Z1174 u7 7) u21 21)⟩,⟨Z2112,Z6877,Z2112,Z2112⟩,(R u57 Z2950 57),Z3863⟩⟩,⟨⟨⟨(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),Z4304,(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z298 u66 66) u69 69) 70) u86 86)⟩,⟨(R u85 Z1481 85),Z5780,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R Z2355 u38 38),(R Z7467 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,Z3233⟩,⟨⟨Z640,Z4600,Z640,Z640⟩,⟨Z1623,Z6486,Z1623,Z1623⟩,⟨(R u52 Z2553 52),Z7720,(R u52 Z2553 52),(R u52 Z2553 52)⟩,Z3420⟩,⟨⟨Z807,(R Z4848 u8 8),Z807,Z807⟩,⟨(R u37 Z1881 37),Z6784,(R u37 Z1881 37),(R u37 Z1881 37)⟩,(R Z2803 u86 86),Z3690⟩,⟨⟨(R (R Z1227 u8 8) u56 56),Z5371,(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨Z2170,(R Z7335 u104 104),Z2170,Z2170⟩,(R u57 (R u27 Z3003 27) 57),(R Z3984 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4095,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u82 Z1344 82),(R Z5436 u86 86),(R u82 Z1344 82),(R u82 Z1344 82)⟩,⟨(R u108 Z2259 108),Z7367,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u121 Z3137 121)⟩,⟨⟨Z406,Z4412,Z406,Z406⟩,⟨Z1520,(R Z5871 u56 56),Z1520,Z1520⟩,⟨Z2401,Z7646,Z2401,Z2401⟩,Z3277⟩,⟨⟨Z681,Z4676,Z681,Z681⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6545,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R Z2644 u116 116),Z7756,(R Z2644 u116 116),(R Z2644 u116 116)⟩,Z3545⟩,⟨⟨(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R Z4955 u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86),(R (R u82 (R (R Z932 u66 66) u81 81) 82) u86 86)⟩,⟨Z1958,Z6834,Z1958,Z1958⟩,Z2889,Z3756⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4168,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u91 Z1390 91),Z5601,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2276,Z7429,Z2276,Z2276⟩,Z3180⟩,⟨⟨(R u27 Z518 27),Z4488,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R Z1551 u86 86),Z6315,(R Z1551 u86 86),(R Z1551 u86 86)⟩,⟨Z2438,Z7673,Z2438,Z2438⟩,Z3304⟩,⟨⟨Z727,(R (R Z4736 u8 8) u86 86),Z727,Z727⟩,⟨Z1786,Z6600,Z1786,Z1786⟩,⟨Z2700,Z7788,Z2700,Z2700⟩,Z3594⟩,⟨⟨(R u82 Z1018 82),(R Z5053 u56 56),(R u82 Z1018 82),(R u82 Z1018 82)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z6855,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2937 121),Z3823⟩⟩,⟨⟨⟨Z186,(R Z4240 u56 56),Z186,Z186⟩,⟨(R u91 Z1423 91),(R Z5734 u56 56),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2325,Z7451,Z2325,Z2325⟩,Z3201⟩,⟨⟨(R u10 Z579 10),Z4552,(R u10 Z579 10),(R u10 Z579 10)⟩,⟨(R u91 Z1591 91),Z6455,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2471,(R Z7697 u104 104),Z2471,Z2471⟩,Z3339⟩,⟨⟨Z778,(R Z4787 u8 8),Z778,Z778⟩,⟨(R u52 Z1830 52),Z6767,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7834,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩,Z3641⟩,⟨⟨(R u85 (R u71 Z1188 71) 85),(R Z5211 u86 86),(R u85 (R u71 Z1188 71) 85),(R u85 (R u71 Z1188 71) 85)⟩,⟨(R u10 Z2135 10),Z7296,(R u10 Z2135 10),(R u10 Z2135 10)⟩,(R u57 Z2954 57),Z3873⟩⟩,⟨⟨⟨(R u71 Z335 71),(R Z4324 u86 86),(R u71 Z335 71),(R u71 Z335 71)⟩,⟨Z1500,(R Z5807 u56 56),Z1500,Z1500⟩,⟨Z2367,Z7478,Z2367,Z2367⟩,Z3240⟩,⟨⟨Z645,Z4616,Z645,Z645⟩,⟨Z1630,Z6496,Z1630,Z1630⟩,⟨(R u82 Z2577 82),Z7726,(R u82 Z2577 82),(R u82 Z2577 82)⟩,Z3443⟩,⟨⟨Z811,(R Z4869 u8 8),Z811,Z811⟩,⟨(R u101 Z1890 101),Z6790,(R u101 Z1890 101),(R u101 Z1890 101)⟩,Z2824,Z3696⟩,⟨⟨Z1236,(R Z5378 u56 56),Z1236,Z1236⟩,⟨(R Z2194 u44 44),Z7342,(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 (R u91 Z3029 91) 121),(R Z4012 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4105 u56 56),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z1377 27),(R Z5452 u86 86),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2263 108),(R Z7372 u104 104),(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R u65 Z447 65),Z4432,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1529,Z5990,Z1529,Z1529⟩,⟨Z2407,Z7651,Z2407,Z2407⟩,Z3292⟩,⟨⟨(R u10 Z690 10),Z4692,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6558,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u52 Z2650 52),Z7761,(R u52 Z2650 52),(R u52 Z2650 52)⟩,Z3563⟩,⟨⟨(R u27 Z941 27),Z4989,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1969 37),Z6839,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R Z2909 u104 104),Z3762⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4184,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u27 Z1395 27),Z5636,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2285 37),Z7434,(R u37 Z2285 37),(R u37 Z2285 37)⟩,Z3186⟩,⟨⟨(R u91 Z544 91),Z4504,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1559 27),(R Z6319 u104 104),(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2445,Z7679,Z2445,Z2445⟩,Z3308⟩,⟨⟨Z747,(R Z4751 u8 8),Z747,Z747⟩,⟨Z1812,(R Z6618 u104 104),Z1812,Z1812⟩,⟨(R u101 Z2734 101),Z7795,(R u101 Z2734 101),(R u101 Z2734 101)⟩,Z3603⟩,⟨⟨(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),Z5116,(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1089 u69 69) u81 81) 85) u86 86)⟩,⟨(R u57 Z2070 57),(R Z6861 u104 104),(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u121 Z2942 121),Z3835⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4264,(R Z191 u66 66),(R Z191 u66 66)⟩,⟨(R u91 Z1427 91),(R Z5747 u56 56),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2342,Z7456,Z2342,Z2342⟩,Z3205⟩,⟨⟨Z608,Z4568,Z608,Z608⟩,⟨(R u91 Z1598 91),Z6459,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2485 u104 104),Z7703,(R Z2485 u104 104),(R Z2485 u104 104)⟩,Z3353⟩,⟨⟨Z787,(R Z4827 u8 8),Z787,Z787⟩,⟨(R u108 Z1846 108),(R Z6771 u104 104),(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R (R Z2779 u38 38) u56 56),Z7846,(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩,Z3649⟩,⟨⟨Z1201,(R Z5264 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2144 108),Z7301,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R u121 Z2976 121),Z3879⟩⟩,⟨⟨⟨(R u71 (R Z349 u69 69) 71),(R Z4352 u86 86),(R u71 (R Z349 u69 69) 71),(R u71 (R Z349 u69 69) 71)⟩,⟨Z1504,(R Z5834 u56 56),Z1504,Z1504⟩,⟨Z2374,Z7486,Z2374,Z2374⟩,Z3259⟩,⟨⟨Z656,Z4632,Z656,Z656⟩,⟨Z1646,(R Z6502 u104 104),Z1646,Z1646⟩,⟨(R u82 Z2587 82),(R Z7733 u104 104),(R u82 Z2587 82),(R u82 Z2587 82)⟩,Z3449⟩,⟨⟨Z817,(R Z4892 u8 8),Z817,Z817⟩,⟨(R u101 Z1895 101),Z6819,(R u101 Z1895 101),(R u101 Z1895 101)⟩,(R Z2831 u56 56),Z3716⟩,⟨⟨Z1246,Z5402,Z1246,Z1246⟩,⟨(R u108 Z2201 108),Z7350,(R u108 Z2201 108),(R u108 Z2201 108)⟩,Z3052,(R (R Z4035 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4120,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u91 Z1381 91),(R (R Z5469 u56 56) u86 86),(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2267 108),Z7385,(R u108 Z2267 108),(R u108 Z2267 108)⟩,Z3166⟩,⟨⟨(R u10 Z472 10),Z4452,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1536,Z5995,Z1536,Z1536⟩,⟨Z2429,Z7657,Z2429,Z2429⟩,Z3296⟩,⟨⟨(R u70 Z705 70),Z4704,(R u70 Z705 70),(R u70 Z705 70)⟩,⟨(R Z1735 u38 38),(R Z6570 u104 104),(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u52 Z2657 52),(R Z7771 u104 104),(R u52 Z2657 52),(R u52 Z2657 52)⟩,Z3570⟩,⟨⟨(R u91 Z967 91),(R Z5017 u56 56),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u101 Z1996 101),Z6845,(R u101 Z1996 101),(R u101 Z1996 101)⟩,(R u57 Z2917 57),Z3810⟩⟩,⟨⟨⟨(R Z163 u8 8),Z4208,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u27 Z1399 27),Z5661,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2307 101),Z7441,(R u101 Z2307 101),(R u101 Z2307 101)⟩,Z3193⟩,⟨⟨(R u91 Z554 91),Z4524,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1566 27),Z6340,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2455,Z7687,Z2455,Z2455⟩,Z3312⟩,⟨⟨(R u71 Z755 71),(R Z4762 u8 8),(R u71 Z755 71),(R u71 Z755 71)⟩,⟨Z1817,(R Z6626 u104 104),Z1817,Z1817⟩,⟨(R u101 (R u85 Z2742 85) 101),(R Z7806 u104 104),(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩,Z3616⟩,⟨⟨(R u85 (R (R Z1094 u69 69) u81 81) 85),Z5158,(R u85 (R (R Z1094 u69 69) u81 81) 85),(R u85 (R (R Z1094 u69 69) u81 81) 85)⟩,⟨(R u121 Z2100 121),Z6872,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2946,Z3858⟩⟩,⟨⟨⟨(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),Z4288,(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86),(R (R u70 (R (R Z294 u66 66) u69 69) 70) u86 86)⟩,⟨Z1447,Z5774,Z1447,Z1447⟩,⟨(R Z2351 u38 38),(R Z7462 u104 104),(R Z2351 u38 38),(R Z2351 u38 38)⟩,Z3209⟩,⟨⟨(R Z612 u74 74),Z4584,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨Z1617,Z6470,Z1617,Z1617⟩,⟨(R u121 Z2525 121),(R Z7709 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3412⟩,⟨⟨(R Z799 u8 8),(R Z4842 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R (R Z1867 u104 104) u116 116),Z6777,(R (R Z1867 u104 104) u116 116),(R (R Z1867 u104 104) u116 116)⟩,Z2790,Z3666⟩,⟨⟨Z1212,(R (R Z5323 u56 56) u86 86),Z1212,Z1212⟩,⟨(R u108 Z2155 108),Z7306,(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R u121 Z2980 121),Z3883⟩⟩,⟨⟨⟨(R u71 (R u70 Z381 70) 71),(R Z4360 u86 86),(R u71 (R u70 Z381 70) 71),(R u71 (R u70 Z381 70) 71)⟩,⟨Z1510,(R Z5848 u56 56),Z1510,Z1510⟩,⟨Z2379,(R Z7635 u104 104),Z2379,Z2379⟩,Z3264⟩,⟨⟨(R Z669 u69 69),Z4652,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1654,Z6524,Z1654,Z1654⟩,⟨(R u52 Z2597 52),Z7739,(R u52 Z2597 52),(R u52 Z2597 52)⟩,Z3469⟩,⟨⟨Z822,(R Z4901 u8 8),Z822,Z822⟩,⟨(R u101 Z1901 101),Z6824,(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z2843,Z3743⟩,⟨⟨(R u57 (R u27 Z1258 27) 57),(R Z5408 u56 56),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2250 108),Z7356,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R Z3100 u116 116),(R Z4048 u8 8)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z4084,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5417,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u108 Z2255 108),(R Z7362 u104 104),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z3123 57)⟩,⟨⟨(R u70 Z390 70),Z4384,(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1515,(R Z5865 u56 56),Z1515,Z1515⟩,⟨Z2389,Z7642,Z2389,Z2389⟩,Z3271⟩,⟨⟨Z675,Z4664,Z675,Z675⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6536,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨Z2639,(R Z7746 u104 104),Z2639,Z2639⟩,Z3475⟩,⟨⟨Z829,(R Z4948 u56 56),Z829,Z829⟩,⟨(R u101 Z1939 101),Z6830,(R u101 Z1939 101),(R u101 Z1939 101)⟩,Z2856,Z3750⟩⟩,⟨⟨⟨(R u1 Z92 1),Z4152,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z1387 91),Z5529,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2273 108),Z7425,(R u108 Z2273 108),(R u108 Z2273 108)⟩,Z3174⟩,⟨⟨(R u10 Z482 10),Z4472,(R u10 Z482 10),(R u10 Z482 10)⟩,⟨(R Z1548 u86 86),Z6246,(R Z1548 u86 86),(R Z1548 u86 86)⟩,⟨Z2434,(R Z7664 u104 104),Z2434,Z2434⟩,Z3301⟩,⟨⟨(R u70 Z717 70),Z4724,(R u70 Z717 70),(R u70 Z717 70)⟩,⟨(R Z1763 u66 66),Z6592,(R Z1763 u66 66),(R Z1763 u66 66)⟩,⟨(R (R u52 Z2670 52) u56 56),Z7784,(R (R u52 Z2670 52) u56 56),(R (R u52 Z2670 52) u56 56)⟩,Z3589⟩,⟨⟨Z989,(R Z5047 u56 56),Z989,Z989⟩,⟨Z2016,Z6851,Z2016,Z2016⟩,(R u121 Z2933 121),Z3818⟩⟩,⟨⟨⟨Z173,Z4232,Z173,Z173⟩,⟨(R u27 Z1404 27),(R Z5713 u56 56),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u101 Z2317 101),Z7447,(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3198⟩,⟨⟨(R u10 Z567 10),(R Z4540 u56 56),(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u91 Z1585 91),Z6452,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2464,Z7694,Z2464,Z2464⟩,Z3326⟩,⟨⟨(R u71 Z770 71),(R Z4768 u8 8),(R u71 Z770 71),(R u71 Z770 71)⟩,⟨(R u52 Z1824 52),Z6704,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2760,(R Z7815 u104 104),Z2760,Z2760⟩,Z3635⟩,⟨⟨(R u85 (R u71 Z1177 71) 85),Z5191,(R u85 (R u71 Z1177 71) 85),(R u85 (R u71 Z1177 71) 85)⟩,⟨Z2117,Z6881,Z2117,Z2117⟩,(R u57 Z2951 57),Z3864⟩⟩,⟨⟨⟨(R u71 Z331 71),Z4308,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u85 Z1482 85),(R Z5783 u56 56),(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨Z2358,Z7474,Z2358,Z2358⟩,Z3234⟩,⟨⟨Z642,Z4604,Z642,Z642⟩,⟨Z1626,Z6488,Z1626,Z1626⟩,⟨Z2558,Z7722,Z2558,Z2558⟩,Z3434⟩,⟨⟨Z808,(R (R Z4855 u8 8) u56 56),Z808,Z808⟩,⟨(R u37 Z1885 37),(R Z6785 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,(R Z2804 u86 86),Z3691⟩,⟨⟨Z1232,Z5372,Z1232,Z1232⟩,⟨Z2181,Z7337,Z2181,Z2181⟩,(R u57 (R u27 Z3012 27) 57),(R Z3996 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z4096,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 Z1351 82),(R Z5441 u86 86),(R u82 Z1351 82),(R u82 Z1351 82)⟩,⟨(R u108 Z2260 108),Z7368,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z3138 121)⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z4416,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1524,Z5972,Z1524,Z1524⟩,⟨Z2403,Z7647,Z2403,Z2403⟩,Z3280⟩,⟨⟨(R u10 Z683 10),(R Z4680 u56 56),(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6546,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R Z2645 u116 116),Z7757,(R Z2645 u116 116),(R Z2645 u116 116)⟩,Z3546⟩,⟨⟨(R u82 (R (R Z933 u66 66) u81 81) 82),(R (R Z4962 u56 56) u86 86),(R u82 (R (R Z933 u66 66) u81 81) 82),(R u82 (R (R Z933 u66 66) u81 81) 82)⟩,⟨(R u37 Z1959 37),Z6836,(R u37 Z1959 37),(R u37 Z1959 37)⟩,Z2900,Z3757⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4175 u56 56),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u91 Z1391 91),Z5602,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u37 Z2278 37),Z7431,(R u37 Z2278 37),(R u37 Z2278 37)⟩,Z3181⟩,⟨⟨(R u27 Z522 27),Z4492,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1552 u86 86),Z6316,(R Z1552 u86 86),(R Z1552 u86 86)⟩,⟨Z2439,Z7675,Z2439,Z2439⟩,Z3305⟩,⟨⟨Z728,(R Z4738 u8 8),Z728,Z728⟩,⟨Z1787,(R Z6608 u104 104),Z1787,Z1787⟩,⟨(R u37 Z2703 37),Z7789,(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3595⟩,⟨⟨(R u82 Z1027 82),Z5081,(R u82 Z1027 82),(R u82 Z1027 82)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R Z6857 u104 104),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2938 121),Z3824⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4244,(R Z188 u66 66),(R Z188 u66 66)⟩,⟨(R u91 Z1424 91),Z5736,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2329,Z7452,Z2329,Z2329⟩,Z3202⟩,⟨⟨(R Z590 u44 44),Z4556,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u91 Z1592 91),Z6456,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u108 Z2473 108),Z7699,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3341⟩,⟨⟨Z780,(R Z4797 u8 8),Z780,Z780⟩,⟨Z1831,Z6768,Z1831,Z1831⟩,⟨(R (R Z2776 u38 38) u56 56),Z7835,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩,Z3642⟩,⟨⟨(R u85 (R u71 Z1190 71) 85),(R Z5215 u86 86),(R u85 (R u71 Z1190 71) 85),(R u85 (R u71 Z1190 71) 85)⟩,⟨(R u10 Z2136 10),Z7297,(R u10 Z2136 10),(R u10 Z2136 10)⟩,(R u121 Z2973 121),Z3874⟩⟩,⟨⟨⟨(R u71 Z336 71),(R Z4328 u86 86),(R u71 Z336 71),(R u71 Z336 71)⟩,⟨Z1501,(R Z5813 u56 56),Z1501,Z1501⟩,⟨Z2368,Z7480,Z2368,Z2368⟩,Z3241⟩,⟨⟨Z647,Z4620,Z647,Z647⟩,⟨Z1631,Z6498,Z1631,Z1631⟩,⟨Z2584,Z7730,Z2584,Z2584⟩,Z3445⟩,⟨⟨Z812,(R Z4874 u8 8),Z812,Z812⟩,⟨(R u101 Z1891 101),Z6791,(R u101 Z1891 101),(R u101 Z1891 101)⟩,(R Z2827 u56 56),Z3706⟩,⟨⟨Z1237,Z5379,Z1237,Z1237⟩,⟨(R Z2195 u44 44),Z7343,(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 (R u91 Z3038 91) 121),(R Z4024 u8 8)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4108 u56 56),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z1378 91),(R Z5457 u86 86),(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2264 108),(R Z7374 u104 104),(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z3150 121)⟩,⟨⟨(R u65 Z450 65),Z4436,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1530,Z5991,Z1530,Z1530⟩,⟨Z2412,(R Z7652 u104 104),Z2412,Z2412⟩,Z3293⟩,⟨⟨(R Z695 u6 6),(R Z4693 u56 56),(R Z695 u6 6),(R Z695 u6 6)⟩,⟨Z1712,Z6561,Z1712,Z1712⟩,⟨(R u52 Z2651 52),Z7766,(R u52 Z2651 52),(R u52 Z2651 52)⟩,Z3564⟩,⟨⟨(R u27 Z945 27),Z4991,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1970 37),(R Z6840 u104 104),(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R (R Z2910 u104 104) u116 116),Z3763⟩⟩,⟨⟨⟨Z141,Z4188,Z141,Z141⟩,⟨(R u27 Z1396 27),(R Z5643 u56 56),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2291 37),Z7435,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3187⟩,⟨⟨(R u91 Z546 91),Z4508,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1560 27),(R Z6320 u104 104),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2449,Z7680,Z2449,Z2449⟩,Z3309⟩,⟨⟨(R Z749 u7 7),(R Z4752 u8 8),(R Z749 u7 7),(R Z749 u7 7)⟩,⟨Z1813,(R Z6620 u104 104),Z1813,Z1813⟩,⟨(R u101 (R u85 Z2736 85) 101),Z7796,(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩,Z3613⟩,⟨⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),Z5141,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u86 86)⟩,⟨Z2086,(R Z6862 u104 104),Z2086,Z2086⟩,(R u121 Z2943 121),Z3840⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4272,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u91 Z1428 91),(R Z5748 u56 56),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2345,Z7458,Z2345,Z2345⟩,Z3206⟩,⟨⟨(R u108 Z609 108),Z4572,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨Z1606,Z6460,Z1606,Z1606⟩,⟨(R u57 Z2490 57),Z7704,(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3355⟩,⟨⟨Z793,(R Z4831 u8 8),Z793,Z793⟩,⟨Z1848,Z6773,Z1848,Z1848⟩,Z2780,Z3661⟩,⟨⟨Z1202,Z5282,Z1202,Z1202⟩,⟨(R u108 Z2145 108),Z7302,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u121 Z2977 121),Z3880⟩⟩,⟨⟨⟨(R u71 (R Z350 u69 69) 71),(R (R Z4353 u56 56) u86 86),(R u71 (R Z350 u69 69) 71),(R u71 (R Z350 u69 69) 71)⟩,⟨Z1505,(R Z5839 u56 56),Z1505,Z1505⟩,⟨Z2376,Z7487,Z2376,Z2376⟩,Z3260⟩,⟨⟨Z660,(R Z4636 u56 56),Z660,Z660⟩,⟨Z1648,(R Z6503 u104 104),Z1648,Z1648⟩,⟨(R Z2588 u116 116),Z7735,(R Z2588 u116 116),(R Z2588 u116 116)⟩,Z3456⟩,⟨⟨Z818,(R (R Z4894 u8 8) u56 56),Z818,Z818⟩,⟨(R u101 Z1896 101),Z6820,(R u101 Z1896 101),(R u101 Z1896 101)⟩,Z2837,Z3719⟩,⟨⟨Z1247,Z5403,Z1247,Z1247⟩,⟨(R u108 Z2203 108),Z7352,(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R Z3075 u44 44),(R (R Z4036 u8 8) u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u10 (R u1 Z44 1) 10),Z4128,(R u10 (R u1 Z44 1) 10),(R u10 (R u1 Z44 1) 10)⟩,⟨(R u91 Z1382 91),(R (R Z5490 u56 56) u86 86),(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2268 108),Z7386,(R u108 Z2268 108),(R u108 Z2268 108)⟩,Z3167⟩,⟨⟨(R u10 Z475 10),(R Z4456 u56 56),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1538,Z5996,Z1538,Z1538⟩,⟨Z2430,Z7658,Z2430,Z2430⟩,Z3297⟩,⟨⟨(R u70 Z706 70),Z4708,(R u70 Z706 70),(R u70 Z706 70)⟩,⟨(R Z1737 u38 38),(R Z6572 u104 104),(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u52 Z2661 52),(R Z7773 u104 104),(R u52 Z2661 52),(R u52 Z2661 52)⟩,Z3572⟩,⟨⟨(R u91 Z970 91),(R Z5025 u56 56),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u101 (R u71 Z1997 71) 101),Z6846,(R u101 (R u71 Z1997 71) 101),(R u101 (R u71 Z1997 71) 101)⟩,(R u57 Z2929 57),Z3811⟩⟩,⟨⟨⟨(R Z164 u8 8),Z4212,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u27 Z1400 27),Z5674,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2310 101),Z7442,(R u101 Z2310 101),(R u101 Z2310 101)⟩,Z3194⟩,⟨⟨(R u91 Z555 91),Z4528,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1571 27),Z6344,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R Z2456 u44 44),Z7688,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3313⟩,⟨⟨(R u71 Z758 71),(R (R Z4764 u8 8) u56 56),(R u71 Z758 71),(R u71 Z758 71)⟩,⟨Z1818,(R Z6628 u104 104),Z1818,Z1818⟩,⟨(R u101 (R u85 Z2745 85) 101),(R Z7807 u104 104),(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩,Z3619⟩,⟨⟨Z1110,(R Z5174 u56 56),Z1110,Z1110⟩,⟨(R u121 Z2102 121),Z6873,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R u57 Z2947 57),Z3859⟩⟩,⟨⟨⟨(R u70 (R (R Z295 u66 66) u69 69) 70),Z4292,(R u70 (R (R Z295 u66 66) u69 69) 70),(R u70 (R (R Z295 u66 66) u69 69) 70)⟩,⟨(R Z1469 u21 21),(R Z5775 u56 56),(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨Z2352,(R Z7463 u104 104),Z2352,Z2352⟩,Z3210⟩,⟨⟨Z618,Z4588,Z618,Z618⟩,⟨Z1620,Z6474,Z1620,Z1620⟩,⟨(R Z2537 u81 81),(R Z7710 u104 104),(R Z2537 u81 81),(R Z2537 u81 81)⟩,Z3413⟩,⟨⟨(R Z801 u8 8),(R (R Z4845 u8 8) u56 56),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u37 Z1878 37),Z6781,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2800,Z3668⟩,⟨⟨(R (R Z1224 u8 8) u56 56),Z5354,(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2157 108),Z7332,(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u121 Z2981 121),Z3886⟩⟩,⟨⟨⟨(R u71 (R u70 Z382 70) 71),(R Z4364 u86 86),(R u71 (R u70 Z382 70) 71),(R u71 (R u70 Z382 70) 71)⟩,⟨Z1511,(R Z5849 u56 56),Z1511,Z1511⟩,⟨Z2380,Z7637,Z2380,Z2380⟩,Z3265⟩,⟨⟨(R Z670 u69 69),Z4656,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨Z1655,Z6530,Z1655,Z1655⟩,⟨(R u52 Z2600 52),Z7740,(R u52 Z2600 52),(R u52 Z2600 52)⟩,Z3470⟩,⟨⟨Z823,(R Z4906 u86 86),Z823,Z823⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6826,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,Z2845,Z3745⟩,⟨⟨(R u57 (R u27 Z1267 27) 57),Z5409,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2251 108),Z7357,(R u108 Z2251 108),(R u108 Z2251 108)⟩,Z3105,Z4052⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27707 ok27707)
