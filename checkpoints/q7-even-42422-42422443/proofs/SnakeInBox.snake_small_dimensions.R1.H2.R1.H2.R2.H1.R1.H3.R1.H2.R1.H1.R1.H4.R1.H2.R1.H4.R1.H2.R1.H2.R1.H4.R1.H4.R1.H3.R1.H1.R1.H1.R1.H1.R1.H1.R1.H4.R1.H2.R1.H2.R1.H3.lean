import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1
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
private def s20185 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 136354877866086) (lf 57349) (lf 57349)) (node (lf 1008911880453079196) (lf 882782500026875916) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 6107603027) (lf 3326223)) (node (node (lf 756688309476966532) (lf 9371972933313251541088) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 1433769) (lf 9530507278) (lf 1433769) (lf 1433769)) (lf 1135030266232520860) (lf 3514795)) (node (node (lf 10671562903) (lf 87968917028896) (lf 10671562903) (lf 10671562903)) (node (lf 1126003273486450842) (lf 103364830920736) (lf 1126003273486450842) (lf 1126003273486450842)) (lf 13282196222757368004680) (lf 1135014318682636312)) (node (node (lf 121506840682651) (lf 6936669400828223897608) (lf 121506840682651) (lf 121506840682651)) (node (lf 11806492703664705601568) (lf 14764851292) (lf 11806492703664705601568) (lf 11806492703664705601568)) (lf 16712122552) (lf 1008916280780783688))) (node (node (node (lf 1335431) (lf 9150485866255372320796) (lf 1335431) (lf 1335431)) (node (lf 1026919682631073924) (lf 990868890815528972) (lf 1026919682631073924) (lf 1026919682631073924)) (lf 1098999269653364932) (lf 3195179)) (node (node (lf 94567463469188) (lf 1112467182681440268) (lf 94567463469188) (lf 94567463469188)) (node (lf 11363716797751741530132) (lf 103364025614356) (lf 11363716797751741530132) (lf 11363716797751741530132)) (lf 1008928926708973726) (lf 3482023)) (node (node (lf 101715631349909) (lf 135802974437446) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738221912093) (lf 87968313049120) (lf 35738221912093) (lf 35738221912093)) (lf 13503516619794991923246) (lf 837756401438113822)) (node (node (lf 8117414155484147122316) (lf 9127690248) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 11953868501719538221060) (lf 122053173510238) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 68726792364093) (lf 1144037459110920259))) (node (node (node (lf 9463472261) (lf 9297969755648862617644) (lf 9463472261) (lf 9463472261)) (node (lf 1384615) (lf 84671925010446) (lf 1384615) (lf 1384615)) (lf 8255152219) (lf 3522881)) (node (node (lf 1812111379) (lf 98415686811660) (lf 1812111379) (lf 1812111379)) (node (lf 1466519) (lf 9933013012) (lf 1466519) (lf 1466519)) (lf 6913040483) (lf 10201686040)) (node (node (lf 120407194837147) (lf 135804585050206) (lf 120407194837147) (lf 120407194837147)) (node (lf 139101174472885) (lf 999902478349353020) (lf 139101174472885) (lf 139101174472885)) (lf 1859763) (lf 1116999921515298860)) (node (node (lf 122606352326799) (lf 81373255860236) (lf 122606352326799) (lf 122606352326799)) (lf 1035937878814244998) (lf 70927023841377) (lf 102265050841116))) (node (node (node (lf 10134560903) (lf 9297969756748374245422) (lf 10134560903) (lf 10134560903)) (node (lf 7315234829) (lf 7305793436785970806798) (lf 7315234829) (lf 7315234829)) (lf 68725987057749) (lf 3260747)) (node (node (lf 99516339658901) (lf 882803943187972116) (lf 99516339658901) (lf 99516339658901)) (node (lf 12416622745) (lf 107762474844186) (lf 12416622745) (lf 12416622745)) (lf 61029942616135) (lf 14362435670)) (node (node (lf 51129237069837) (lf 8190984947447971807240) (lf 51129237069837) (lf 51129237069837)) (node (lf 4228243487) (lf 990899678751719492) (lf 4228243487) (lf 4228243487)) (lf 16443416757) (lf 1116999922454822970)) (node (node (lf 35736342749213) (lf 87970325725196) (lf 35736342749213) (lf 35736342749213)) (lf 876635) (lf 3383707) (lf 139649520484396)))) (node (node (node (node (lf 548871) (lf 6420178589958019465240) (lf 548871) (lf 548871)) (node (lf 319523) (lf 8117459182130410602508) (lf 319523) (lf 319523)) (lf 14698602707) (lf 3408153)) (node (node (lf 900812294652502150) (lf 806221308240166920) (lf 900812294652502150) (lf 900812294652502150)) (node (lf 1581225) (lf 78073916407822) (lf 1581225) (lf 1581225)) (lf 53332690001951) (lf 3309929)) (node (node (lf 14429642899) (lf 103366106349628) (lf 14429642899) (lf 14429642899)) (node (lf 35738222026797) (lf 107762877497376) (lf 35738222026797) (lf 35738222026797)) (lf 893035) (lf 878307490923020316)) (node (node (lf 121508719730843) (lf 87970057289736) (lf 121508719730843) (lf 121508719730843)) (node (lf 106115557171361) (lf 14899069022) (lf 106115557171361) (lf 106115557171361)) (lf 16980599003) (lf 1008922877850550356))) (node (node (node (lf 1597579) (lf 9371720700947792756776) (lf 1597579) (lf 1597579)) (node (lf 11745435815) (lf 999876090472939532) (lf 11745435815) (lf 11745435815)) (lf 9003002017000365523092) (lf 3375413)) (node (node (lf 43433863536647) (lf 806232303625043980) (lf 43433863536647) (lf 43433863536647)) (node (lf 12685058197) (lf 7305793440084505690132) (lf 12685058197) (lf 12685058197)) (lf 1843297) (lf 3252619)) (node (node (lf 720660063086346376) (lf 852019) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 68723570810925) (lf 882808889648119868) (lf 68723570810925) (lf 68723570810925)) (lf 2056437) (lf 1116979578335592478)) (node (node (lf 52229017165851) (lf 990866692060708872) (lf 52229017165851) (lf 52229017165851)) (lf 1026937276696404162) (lf 139105000128732) (lf 1117019164512288870))) (node (node (node (lf 10000375941) (lf 9298023798844391161900) (lf 10000375941) (lf 10000375941)) (node (lf 12416524425) (lf 693632416530776078) (lf 12416524425) (lf 12416524425)) (lf 14967087323) (lf 3260741)) (node (node (lf 10403111059) (lf 98415686975500) (lf 10403111059) (lf 10403111059)) (node (lf 2023575) (lf 999880488116797460) (lf 2023575) (lf 2023575)) (lf 15772475619) (lf 11275427880)) (node (node (lf 8043618172539944263818) (lf 16576790632) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 139100905971869) (lf 8117459212916736180292) (lf 139100905971869) (lf 139100905971869)) (lf 8121131061) (lf 878307492130979886)) (node (node (lf 105014032031887) (lf 5903651734897633214476) (lf 105014032031887) (lf 105014032031887)) (lf 40136939708425) (lf 70927023611969) (lf 109961766567966))) (node (node (node (lf 11208351879) (lf 8486367060699206123566) (lf 11208351879) (lf 11208351879)) (node (lf 12684992653) (lf 882783599538503694) (lf 12684992653) (lf 12684992653)) (lf 12839492374438441861204) (lf 3490133)) (node (node (lf 117110136348821) (lf 81371847262228) (lf 117110136348821) (lf 117110136348821)) (node (lf 12416524441) (lf 891797397205205018) (lf 12416524441) (lf 12416524441)) (lf 1108012517094375590) (lf 15302418532)) (node (node (lf 33537319477261) (lf 7305550239107557474312) (lf 33537319477261) (lf 33537319477261)) (node (lf 17114341567) (lf 13288439878) (lf 17114341567) (lf 17114341567)) (lf 974935) (lf 1008911878976176192)) (node (node (lf 35736342732825) (lf 7231970430594467725324) (lf 35736342732825) (lf 35736342732825)) (lf 1925339) (lf 3326217) (lf 139650862661696)))) (node (node (node (node (lf 9518817198302440767492) (lf 6641602571436743295004) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 12148121769) (lf 891789700623810572) (lf 12148121769) (lf 12148121769)) (lf 51132995510293) (lf 3277083)) (node (node (lf 1269899) (lf 882803942382665736) (lf 1269899) (lf 1269899)) (node (lf 417811) (lf 84672327663636) (lf 417811) (lf 417811)) (lf 105784551419033653416149022) (lf 3309933)) (node (node (lf 1253401) (lf 135802303397948) (lf 1253401) (lf 1253401)) (node (lf 33539064504349) (lf 120957017227296) (lf 33539064504349) (lf 33539064504349)) (lf 68726792478821) (lf 1008892087766876188)) (node (node (lf 103914654638221) (lf 107761266884616) (lf 103914654638221) (lf 103914654638221)) (node (lf 581699) (lf 1048680) (lf 581699) (lf 581699)) (lf 17114816699) (lf 1144030866671910996))) (node (node (node (lf 7158066364012550996100) (lf 8486529186987256873000) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 15503581351) (lf 76974404780044) (lf 15503581351) (lf 15503581351)) (lf 122609976631495) (lf 3359031)) (node (node (lf 1216014783430770703) (lf 891811141905858572) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 93696104730989123072213014) (lf 108861583835156) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (lf 70925010313249) (lf 3473785)) (node (node (lf 828750302635262088) (lf 884787) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 95509714830349899516968988) (lf 120958896275516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (lf 2056439) (lf 1144021518340046878)) (node (node (lf 52228882915343) (lf 74775381475336) (lf 52228882915343) (lf 52228882915343)) (lf 1026937276495052932) (lf 139104597278908) (lf 1135043458626453624))) (node (node (node (lf 13221666949) (lf 8486529189186280128556) (lf 13221666949) (lf 13221666949)) (node (lf 3959808035) (lf 87970459942926) (lf 3959808035) (lf 3959808035)) (lf 14967070931) (lf 3211591)) (node (node (lf 46732801155093) (lf 882803942785318926) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825639449) (lf 87971265249306) (lf 3825639449) (lf 3825639449)) (lf 59930162520133) (lf 12080734260)) (node (node (lf 18143888236565) (lf 16576938088) (lf 18143888236565) (lf 18143888236565)) (node (lf 9298023808194401697948) (lf 122058944790596) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 16980582645) (lf 878307492533633076)) (node (node (lf 7010483411371519295630) (lf 84671790792716) (lf 7010483411371519295630) (lf 7010483411371519295630)) (lf 13490512069) (lf 70926620958785) (lf 109962437656616))) (node (node (node (lf 1122313) (lf 9371981913024715604014) (lf 1122313) (lf 1122313)) (node (lf 7449468943) (lf 8191246159524894654478) (lf 7449468943) (lf 7449468943)) (lf 12839492374438441811996) (lf 3277149)) (node (node (lf 7822230218758660702340) (lf 1112496870435356698) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1531963) (lf 10335649818) (lf 1531963) (lf 1531963)) (lf 57731273498665) (lf 16913031292)) (node (node (lf 51129237020685) (lf 639585921259388936) (lf 51129237020685) (lf 51129237020685)) (node (lf 12819226783) (lf 990900776921169990) (lf 12819226783) (lf 12819226783)) (lf 2023639) (lf 1116998270033264704)) (node (node (lf 106113677910173) (lf 8191201122429109239820) (lf 106113677910173) (lf 106113677910173)) (lf 7449731143) (lf 3260685) (lf 139651399532616)))) (node (node (node (node (lf 1335429) (lf 6862999529118679597084) (lf 1335429) (lf 1335429)) (node (lf 1026919682631073954) (lf 9396125708) (lf 1026919682631073954) (lf 1026919682631073954)) (lf 117112149942421) (lf 3277089)) (node (node (lf 147337511141389) (lf 135798813720584) (lf 147337511141389) (lf 147337511141389)) (node (lf 1466515) (lf 87970862596116) (lf 1466515) (lf 1466515)) (lf 123710025162911) (lf 3244399)) (node (node (lf 88520954929301) (lf 135802840219716) (lf 88520954929301) (lf 88520954929301)) (node (lf 68723570860061) (lf 10738319392) (lf 68723570860061) (lf 68723570860061)) (lf 1639378441399517228) (lf 1135014318951071772)) (node (node (lf 121508719730837) (lf 891787500392595464) (lf 121508719730837) (lf 121508719730837)) (node (lf 1859779) (lf 999920070938050652) (lf 1859779) (lf 1859779)) (lf 70926889607277) (lf 1117015865977405536))) (node (node (node (lf 4630585349) (lf 9150368781461153497132) (lf 4630585349) (lf 4630585349)) (node (lf 57727112241161) (lf 666610817155891214) (lf 57727112241161) (lf 57727112241161)) (lf 1108007568553853078) (lf 3350935)) (node (node (lf 95667109314694) (lf 999897532962947084) (lf 95667109314694) (lf 95667109314694)) (node (lf 1515671) (lf 120956211920916) (lf 1515671) (lf 1515671)) (lf 123710025212065) (lf 3416479)) (node (node (lf 10404368998033204142098) (lf 901171) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 139100906021045) (lf 12617367612) (lf 139100906021045) (lf 139100906021045)) (lf 2056419) (lf 864785695783780396)) (node (node (lf 122606352326811) (lf 5682263784414951669772) (lf 122606352326811) (lf 122606352326811)) (lf 98531217785703672605851654) (lf 140204511772862) (lf 85772107743256))) (node (node (node (lf 4764803079) (lf 9372080991117006307372) (lf 4764803079) (lf 4764803079)) (node (lf 1342130966965354530) (lf 720654014295048206) (lf 1342130966965354530) (lf 1342130966965354530)) (lf 16846119067) (lf 3457353)) (node (node (lf 83418980840616371454885892) (lf 135799216341006) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 8120705081) (lf 103364428267546) (lf 8120705081) (lf 8120705081)) (lf 15369789637) (lf 13422911560)) (node (node (lf 15944730714125) (lf 5460866824533992112136) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 13154385988) (lf 4362592303) (lf 4362592303)) (lf 16980549861) (lf 1135014320561684532)) (node (node (lf 8191210140627843072142) (lf 693631315811188748) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 110514207752328) (lf 3318163) (lf 109962706092076))) (node (node (node (lf 9740205152083657170950) (lf 9298023803242437673012) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 104465350049934) (lf 122055320911886) (lf 104465350049934) (lf 104465350049934)) (lf 139103322218653) (lf 3211615)) (node (node (lf 2080579607) (lf 135800021647386) (lf 2080579607) (lf 2080579607)) (node (lf 138001394393243) (lf 999883786651680794) (lf 138001394393243) (lf 138001394393243)) (lf 66527500738633) (lf 878307490654584856)) (node (node (lf 85837127663781805736280076) (lf 81372987424776) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 70922862567457) (lf 108860241936454) (lf 70922862567457) (lf 70922862567457)) (lf 16712122612) (lf 1144019867797536832)) (node (node (lf 123705863938201) (lf 107761535320076) (lf 123705863938201) (lf 123705863938201)) (lf 7449731087) (lf 3211535) (lf 126458870415456))))) (node (node (node (node (node (lf 286725) (lf 138553901154406) (lf 286725) (lf 286725)) (node (lf 1008911880453079192) (lf 882782500161093644) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 14430150867) (lf 3227925)) (node (node (lf 900803497552822404) (lf 9371981940512506298464) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 1581231) (lf 78072708399118) (lf 1581231) (lf 1581231)) (lf 1135028616763703452) (lf 3539297)) (node (node (lf 10268893319) (lf 98417028988960) (lf 10268893319) (lf 10268893319)) (node (lf 1126004372998078618) (lf 846764697855688736) (lf 1126004372998078618) (lf 1126004372998078618)) (lf 13282128667113555558440) (lf 711654512359882780)) (node (node (lf 103914386186389) (lf 84671522357256) (lf 103914386186389) (lf 103914386186389)) (node (lf 11806492703664705568800) (lf 14764998748) (lf 11806492703664705568800) (lf 11806492703664705568800)) (lf 8389615675) (lf 1117002671837872200))) (node (node (node (lf 1597575) (lf 9150620974244193681436) (lf 1597575) (lf 1597575)) (node (lf 3154452519) (lf 990868891218182156) (lf 3154452519) (lf 3154452519)) (lf 990909030104334484) (lf 3244331)) (node (node (lf 94568470126730) (lf 806225706555179020) (lf 94568470126730) (lf 94568470126730)) (node (lf 12685090997) (lf 846758100785922068) (lf 12685090997) (lf 12685090997)) (lf 1144037465621479582) (lf 3391859)) (node (node (lf 101715094446217) (lf 108863664521286) (lf 101715094446217) (lf 101715094446217)) (node (lf 68723839311917) (lf 107764756545596) (lf 68723839311917) (lf 68723839311917)) (lf 13503584176538449985582) (lf 864777999202385950)) (node (node (lf 8117414157133615890572) (lf 9127706632) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 11953940559313576148996) (lf 122054381469790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 114852675792889672658419772) (lf 1144037463741677664))) (node (node (node (lf 10000343173) (lf 7084387488397454164012) (lf 10000343173) (lf 10000343173)) (node (lf 11342766217) (lf 693632414920163342) (lf 11342766217) (lf 11342766217)) (lf 6241869851) (lf 3178821)) (node (node (lf 10134659219) (lf 135799082156044) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 9933160468) (lf 1564823) (lf 1564823)) (lf 15504023779) (lf 10470121500)) (node (node (lf 120409073901723) (lf 135804585082974) (lf 120409073901723) (lf 120409073901723)) (node (lf 139101174472877) (lf 103361475838012) (lf 139101174472877) (lf 139101174472877)) (lf 1728691) (lf 1135001673426501676)) (node (node (lf 122608365609119) (lf 8117234002149041668108) (lf 122608365609119) (lf 122608365609119)) (lf 1035945575395639430) (lf 70927023841345) (lf 105563585773596))) (node (node (node (lf 11208302727) (lf 7084387489496965791790) (lf 11208302727) (lf 11208302727)) (node (lf 59927477723149) (lf 107761669537806) (lf 59927477723149) (lf 59927477723149)) (lf 53332555767837) (lf 3293515)) (node (node (lf 117108525703317) (lf 1112496870032703508) (lf 117108525703317) (lf 117108525703317)) (node (lf 16711622837) (lf 8117450182627737239578) (lf 16711622837) (lf 16711622837)) (lf 108203214782563847118798886) (lf 15033524320)) (node (node (lf 51131384569883) (lf 630578721601978376) (lf 51131384569883) (lf 51131384569883)) (node (lf 12953575611) (lf 120959567364166) (lf 12953575611) (lf 12953575611)) (lf 991351) (lf 1144021520219095098)) (node (node (lf 35736342749209) (lf 8117288045344570212364) (lf 35736342749209) (lf 35736342749209)) (lf 1486246157188972610) (lf 3178761) (lf 138550948364346)))) (node (node (node (node (lf 286739) (lf 7379454319987958022172) (lf 286739) (lf 286739)) (node (lf 1368227) (lf 8191246158425383026700) (lf 1368227) (lf 1368227)) (lf 14430134419) (lf 3490073)) (node (node (lf 900812294652502148) (lf 1112466082901360648) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 105564794618024) (lf 5903651739295679725588) (lf 105564794618024) (lf 105564794618024)) (lf 69825364451415) (lf 3178861)) (node (node (lf 10671546503) (lf 135802303348796) (lf 10671546503) (lf 10671546503)) (node (lf 35738222026781) (lf 8117450185926272122912) (lf 35738222026781) (lf 35738222026781)) (lf 8255299691) (lf 900827138327379996)) (node (node (lf 88521223348365) (lf 720650714417987592) (lf 88521223348365) (lf 88521223348365)) (node (lf 12953559201) (lf 14899216478) (lf 12953559201) (lf 12953559201)) (lf 16980598971) (lf 1117009268907638868))) (node (node (node (lf 1335443) (lf 6641611585233067819048) (lf 1335443) (lf 1335443)) (node (lf 15503532199) (lf 999876091680899084) (lf 15503532199) (lf 15503532199)) (lf 1098999269653250196) (lf 3391797)) (node (node (lf 1215997190170861574) (lf 846775145632071692) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 16443220149) (lf 107762072190996) (lf 16443220149) (lf 16443220149)) (lf 70925010329693) (lf 3408249)) (node (node (lf 828750302635278484) (lf 1466472) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 68723570810909) (lf 108864268189756) (lf 68723570810909) (lf 68723570810909)) (lf 2007267) (lf 1116999920575774750)) (node (node (lf 18144022421519) (lf 999873891047030792) (lf 18144022421519) (lf 18144022421519)) (lf 954873085387358340) (lf 139105000128700) (lf 1135033563021803622))) (node (node (node (lf 1155205) (lf 9371810775139363586092) (lf 1155205) (lf 1155205)) (node (lf 12416524425) (lf 6936696425724523053070) (lf 12416524425) (lf 12416524425)) (lf 14832853203) (lf 3293509)) (node (node (lf 1220629) (lf 135799082319884) (lf 1220629) (lf 1220629)) (node (lf 9076653869361316282518) (lf 81371243282452) (lf 9076653869361316282518) (lf 9076653869361316282518)) (lf 15504007331) (lf 11543863340)) (node (node (lf 8043618171440365453450) (lf 8590786611) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 139100905906333) (lf 891820485607211076) (lf 139100905906333) (lf 139100905906333)) (lf 8389566517) (lf 1116999921649516590)) (node (node (lf 122606218076303) (lf 6936669403027247153164) (lf 122606218076303) (lf 122606218076303)) (lf 57729259986953) (lf 70926889590881) (lf 126454441230366))) (node (node (node (lf 13355835527) (lf 9298023799943902789678) (lf 13355835527) (lf 13355835527)) (node (lf 12684992653) (lf 882783599672721422) (lf 12684992653) (lf 12684992653)) (lf 12839366271999406669852) (lf 3408215)) (node (node (lf 6641530511650192507012) (lf 98416223682580) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16711622825) (lf 120956614574106) (lf 16711622825) (lf 16711622825)) (lf 135255433986214) (lf 16644137080)) (node (node (lf 51129505521677) (lf 78074452492296) (lf 51129505521677) (lf 51129505521677)) (node (lf 12819325103) (lf 13288456262) (lf 12819325103) (lf 12819325103)) (lf 2040055) (lf 1008913531800387648)) (node (node (lf 53330676293657) (lf 7305757406889440149516) (lf 53330676293657) (lf 53330676293657)) (lf 1794187) (lf 3178765) (lf 126457259802696)))) (node (node (node (node (lf 1106053) (lf 6862963500321660567580) (lf 1106053) (lf 1106053)) (node (lf 15369347241) (lf 120955675049996) (lf 15369347241) (lf 15369347241)) (lf 12544308438262509879316) (lf 3293467)) (node (node (lf 1155085) (lf 891811141637423112) (lf 1155085) (lf 1155085)) (node (lf 1482931) (lf 8117261028144852451348) (lf 1482931) (lf 1482931)) (lf 105785658228184424664121374) (lf 3342701)) (node (node (lf 18143619768329) (lf 891820490371940420) (lf 18143619768329) (lf 18143619768329)) (node (lf 68723570860085) (lf 122056528871456) (lf 68723570860085) (lf 68723570860085)) (lf 68726792429613) (lf 1026927927893983260)) (node (node (lf 121506840682637) (lf 108860778528776) (lf 121506840682637) (lf 121506840682637)) (node (lf 1614019) (lf 901228) (lf 1614019) (lf 1614019)) (lf 16846250171) (lf 1117010368419266646))) (node (node (node (lf 1089541) (lf 9150611973642008690728) (lf 1089541) (lf 1089541)) (node (lf 15503515783) (lf 7305577264003856629774) (lf 15503515783) (lf 15503515783)) (lf 1108007568553951430) (lf 3506491)) (node (node (lf 9961593105864873598982) (lf 1112497969007476748) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1515699) (lf 8117459186528457113620) (lf 1515699) (lf 1515699)) (lf 1585337444088922144) (lf 3187075)) (node (node (lf 32437673631771) (lf 1466476) (lf 32437673631771) (lf 32437673631771)) (node (lf 106115557187765) (lf 122058407919676) (lf 106115557187765) (lf 106115557187765)) (lf 2023651) (lf 878307491728326696)) (node (node (lf 88521357615255) (lf 74775381524488) (lf 88521357615255) (lf 88521357615255)) (lf 56630687899719) (lf 2089087) (lf 1144050654123114616))) (node (node (node (lf 1613957) (lf 9150611975841031946284) (lf 1613957) (lf 1613957)) (node (lf 1342104577880981538) (lf 8191075022739054264334) (lf 1342104577880981538) (lf 1342104577880981538)) (lf 16846151899) (lf 3227975)) (node (node (lf 46732801187861) (lf 891811142040076302) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120639541) (lf 8117288053041151606810) (lf 8120639541) (lf 8120639541)) (lf 59930430971973) (lf 12483387450)) (node (node (lf 18143888236557) (lf 12013387884) (lf 18143888236557) (lf 18143888236557)) (node (lf 9298023808194401632412) (lf 13154189380) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 16712114405) (lf 900827139937992756)) (node (node (lf 8191075032088930599054) (lf 8117261023746805940236) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 110514274869385) (lf 14167680482238421467232) (lf 126455112319016))) (node (node (node (lf 9740061028098481635332) (lf 9298276001523035996206) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 61026049777679) (lf 891790798793261070) (lf 61026049777679) (lf 61026049777679)) (lf 139103053766813) (lf 3293533)) (node (node (lf 7822230220957683957892) (lf 1112497969947000858) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094124059) (lf 10335666202) (lf 4094124059) (lf 4094124059)) (lf 66527500755017) (lf 17046790270)) (node (node (lf 51131384569877) (lf 5903624711100845686792) (lf 51131384569877) (lf 51131384569877)) (node (lf 17114325167) (lf 990900777055387718) (lf 17114325167) (lf 17114325167)) (lf 113643749955258445950943288) (lf 1116999922857476160)) (node (node (lf 123705863954589) (lf 846753702739410956) (lf 123705863954589) (lf 123705863954589)) (lf 5302181903) (lf 3293453) (lf 126458199326806)))) (node (node (node (node (lf 1597573) (lf 7084360458003596869660) (lf 1597573) (lf 1597573)) (node (lf 1026915284316078212) (lf 9396142092) (lf 1026915284316078212) (lf 1026915284316078212)) (lf 134705007206597) (lf 3375401)) (node (node (lf 1206988891270258692) (lf 135798813736968) (lf 1206988891270258692) (lf 1206988891270258692)) (node (lf 1482805) (lf 8117288049742616723476) (lf 1482805) (lf 1482805)) (lf 140202833862815) (lf 3260783)) (node (node (lf 84122774184073) (lf 16577511494) (lf 84122774184073) (lf 84122774184073)) (node (lf 35738221977645) (lf 10738466848) (lf 35738221977645) (lf 35738221977645)) (lf 13429788191944845590572) (lf 774706006654812190)) (node (node (lf 6936696433977169445004) (lf 120955406614536) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1613893) (lf 120953661882460) (lf 1613893) (lf 1613893)) (lf 70926889492573) (lf 1135030260728823904))) (node (node (node (lf 1409392645) (lf 9371729710346070769708) (lf 1409392645) (lf 1409392645)) (node (lf 1333122668064743462) (lf 666610818766503950) (lf 1333122668064743462) (lf 1333122668064743462)) (lf 1794139) (lf 3375425)) (node (node (lf 95668115988618) (lf 1112511163147206668) (lf 95668115988618) (lf 95668115988618)) (node (lf 2023609) (lf 122055723565076) (lf 2023609) (lf 2023609)) (lf 15101321377) (lf 3383707)) (node (node (lf 10404369013426501156891) (lf 1466478) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 139100906021037) (lf 12617515068) (lf 139100906021037) (lf 139100906021037)) (lf 2056403) (lf 878307491996762156)) (node (node (lf 88521357582479) (lf 5903624713299868942348) (lf 88521357582479) (lf 88521357582479)) (lf 118210990497927) (lf 1148555360443547838) (lf 139648178307096))) (node (node (node (lf 1543626759) (lf 6862999539014284247086) (lf 1543626759) (lf 1543626759)) (node (lf 1417261) (lf 7305757407988951777294) (lf 1417261) (lf 1417261)) (lf 9224371956933029675162) (lf 3162443)) (node (node (lf 83418980840616371656237060) (lf 98415821029390) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825541145) (lf 846761399320805402) (lf 3825541145) (lf 3825541145)) (lf 16443547845) (lf 13423370312)) (node (node (lf 33537051025429) (lf 6936606350433440595976) (lf 33537051025429) (lf 33537051025429)) (node (lf 4362592287) (lf 8191345268403510935620) (lf 4362592287) (lf 4362592287)) (lf 16980549845) (lf 1144021519816441908)) (node (node (lf 8191210140077751713934) (lf 693631317019148300) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 876623) (lf 3326211) (lf 126455380754476))) (node (node (node (lf 9740205152083657170948) (lf 9298023806540972556346) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 11745468585) (lf 9530310670) (lf 11745468585) (lf 11745468585)) (lf 139103053717661) (lf 3277151)) (node (node (lf 5838675991) (lf 135800021680154) (lf 5838675991) (lf 5838675991)) (node (lf 855787295844221082) (lf 84669778165786) (lf 855787295844221082) (lf 855787295844221082)) (lf 66527500738601) (lf 900827138058944536)) (node (node (lf 88521223397525) (lf 8117233999950018412552) (lf 88521223397525) (lf 88521223397525)) (node (lf 11806208975238779568160) (lf 122060555403356) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 136905708437688) (lf 1144021520621748288)) (node (node (lf 123708011454617) (lf 8117450174931155845132) (lf 123708011454617) (lf 123708011454617)) (lf 1843401) (lf 3244303) (lf 136354475212896))))) (node (node (node (node (node (lf 155655) (lf 139653412798566) (lf 155655) (lf 155655)) (node (lf 1008911880453062808) (lf 882782501369053196) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 14698586323) (lf 3277077)) (node (node (lf 900812293645844612) (lf 9372081019704308629600) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 1417385) (lf 78073916358670) (lf 1417385) (lf 1417385)) (lf 1135030266232471708) (lf 3457381)) (node (node (lf 14429659287) (lf 135800424333344) (lf 14429659287) (lf 14429659287)) (node (lf 1548349) (lf 846764698124124192) (lf 1548349) (lf 1548349)) (lf 1925227) (lf 783712106397941788)) (node (node (lf 121506572230805) (lf 693629116653715464) (lf 121506572230805) (lf 121506572230805)) (node (lf 12953575585) (lf 14899019870) (lf 12953575585) (lf 12953575585)) (lf 17114833147) (lf 1135017070347386952))) (node (node (node (lf 1204363) (lf 9371981903129110954012) (lf 1204363) (lf 1204363)) (node (lf 6912548903) (lf 990868892426141708) (lf 6912548903) (lf 6912548903)) (lf 1098999269653364884) (lf 3309867)) (node (node (lf 1171471) (lf 806229005090111500) (lf 1171471) (lf 1171471)) (node (lf 103916265447573) (lf 846758101054357524) (lf 103916265447573) (lf 103916265447573)) (lf 1144037465621446814) (lf 3473779)) (node (node (lf 101715631349897) (lf 108863664685126) (lf 101715631349897) (lf 101715631349897)) (node (lf 68723839311901) (lf 8117450201319434911804) (lf 68723839311901) (lf 68723839311901)) (lf 111830139851395718072385586) (lf 878307491057238046)) (node (node (lf 1302559) (lf 9127854088) (lf 1302559) (lf 1302559)) (node (lf 11953940565910645915652) (lf 8590835816) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 139105067049149) (lf 1135032463510175844))) (node (node (node (lf 1122437) (lf 9297996777246626889772) (lf 1122437) (lf 1122437)) (node (lf 1515689) (lf 693632415188598798) (lf 1515689) (lf 1515689)) (lf 8255168603) (lf 3195205)) (node (node (lf 10403094675) (lf 98415686828044) (lf 10403094675) (lf 10403094675)) (node (lf 1368215) (lf 990873288862040084) (lf 1368215) (lf 1368215)) (lf 15772459235) (lf 13087506460)) (node (node (lf 6862900449933387776138) (lf 12013371496) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 103915996946589) (lf 103361475870780) (lf 103915996946589) (lf 103915996946589)) (lf 9224480056518695862450) (lf 1144008872681259052)) (node (node (lf 87421577519247) (lf 666609717644263436) (lf 87421577519247) (lf 87421577519247)) (lf 1646665) (lf 70927023808609) (lf 136349911810076))) (node (node (node (lf 13355786375) (lf 9150422825756193669166) (lf 13355786375) (lf 13355786375)) (node (lf 1548461) (lf 8191237152325639897102) (lf 1548461) (lf 1548461)) (lf 68725987057693) (lf 3342667)) (node (node (lf 117108257235077) (lf 891811142442729492) (lf 117108257235077) (lf 117108257235077)) (node (lf 12953526425) (lf 108861986488346) (lf 12953526425) (lf 12953526425)) (lf 135255434215622) (lf 15033983072)) (node (node (lf 18143888187405) (lf 630578723212591112) (lf 18143888187405) (lf 18143888187405)) (node (lf 12953575599) (lf 122059079008326) (lf 12953575599) (lf 12953575599)) (lf 1040503) (lf 900827140743299136)) (node (node (lf 53328528793625) (lf 720652913172807692) (lf 53328528793625) (lf 53328528793625)) (lf 1794243) (lf 3211529) (lf 123158187999296)))) (node (node (node (node (lf 548883) (lf 8486258964412544385052) (lf 548883) (lf 548883)) (node (lf 1859747) (lf 891789699013197836) (lf 1859747) (lf 1859747)) (lf 1744981) (lf 3162395)) (node (node (lf 1155211) (lf 806222407751811080) (lf 1155211) (lf 1155211)) (node (lf 434227) (lf 7231817312605183361044) (lf 434227) (lf 434227)) (lf 69825364451359) (lf 3195245)) (node (node (lf 14429708439) (lf 135802303381564) (lf 14429708439) (lf 14429708439)) (node (lf 68723839311931) (lf 108862389141536) (lf 68723839311931) (lf 68723839311931)) (lf 909419) (lf 954848892238331932)) (node (node (lf 103914654638229) (lf 103363220307976) (lf 103914654638229) (lf 103914654638229)) (node (lf 12953526433) (lf 884840) (lf 12953526433) (lf 12953526433)) (lf 17114816747) (lf 1135023663659057236))) (node (node (node (lf 1597587) (lf 9150368779262130241576) (lf 1597587) (lf 1597587)) (node (lf 11745419427) (lf 76973196771340) (lf 11745419427) (lf 11745419427)) (lf 1761367) (lf 3473717)) (node (node (lf 1216014782356905990) (lf 882803942651101196) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 134702859460757) (lf 8117450179329202356244) (lf 134702859460757) (lf 134702859460757)) (lf 53332690051105) (lf 3424633)) (node (node (lf 828746454143238280) (lf 974952) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 68723570745373) (lf 891816087292264508) (lf 68723570745373) (lf 68723570745373)) (lf 2007251) (lf 1134993976845107230)) (node (node (lf 34636831121423) (lf 999873891449683976) (lf 34636831121423) (lf 34636831121423)) (lf 1026930679425286276) (lf 139104999932092) (lf 1144040762276560998))) (node (node (node (lf 13221601413) (lf 8412616112101741101100) (lf 13221601413) (lf 13221601413)) (node (lf 3959808045) (lf 7231844330904412749838) (lf 3959808045) (lf 3959808045)) (lf 16846135515) (lf 3342661)) (node (node (lf 29139004497941) (lf 846775145766289422) (lf 29139004497941) (lf 29139004497941)) (node (lf 4362543157) (lf 81372451242004) (lf 4362543157) (lf 4362543157)) (lf 15772442787) (lf 13087637548)) (node (node (lf 8043618172539877081226) (lf 12013535336) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 7084401006900703232156) (lf 891820485741428804) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 7852564533) (lf 1135014320159031342)) (node (node (lf 122606218043535) (lf 7231817308207136849932) (lf 122606218043535) (lf 122606218043535)) (lf 57729259970569) (lf 70926889590849) (lf 136350046027806))) (node (node (node (lf 13355901063) (lf 9150620984139798331438) (lf 13355901063) (lf 13355901063)) (node (lf 1433647) (lf 882783600880680974) (lf 1433647) (lf 1433647)) (lf 12839492374438441861148) (lf 3473751)) (node (node (lf 7822122132367603810436) (lf 135799619026964) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16711622809) (lf 122056126218266) (lf 16711622809) (lf 16711622809)) (lf 66527500755045) (lf 16644595832)) (node (node (lf 51131384602653) (lf 639585920856735752) (lf 51131384602653) (lf 51131384602653)) (node (lf 12819325087) (lf 13288603718) (lf 12819325087) (lf 12819325087)) (lf 2089207) (lf 1026927930309902400)) (node (node (lf 10625756950164884652056) (lf 103363488743436) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 128657491771530) (lf 3195149) (lf 136352864600136)))) (node (node (node (node (lf 1138821) (lf 7084324429206577840156) (lf 1138821) (lf 1138821)) (node (lf 15369412777) (lf 122055186694156) (lf 15369412777) (lf 15369412777)) (lf 121510330785989) (lf 3326235)) (node (node (lf 147336437276676) (lf 891787500996575240) (lf 147336437276676) (lf 147336437276676)) (node (lf 1532083) (lf 693635713455046676) (lf 1532083) (lf 1532083)) (lf 105785658228184424395685918) (lf 3162479)) (node (node (lf 18143619751945) (lf 13154803780) (lf 18143619751945) (lf 18143619751945)) (node (lf 33539064438813) (lf 10738270240) (lf 33539064438813) (lf 33539064438813)) (lf 1639378441399517284) (lf 1116999920441557020)) (node (node (lf 121508719763613) (lf 8191246156226359771144) (lf 121508719763613) (lf 121508719763613)) (node (lf 1630403) (lf 1048684) (lf 1630403) (lf 1630403)) (lf 16846119099) (lf 1026943873429831776))) (node (node (node (lf 872488965) (lf 9150620980841263448104) (lf 872488965) (lf 872488965)) (node (lf 8486285992611741450374) (lf 81373390077966) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 1108007568553951382) (lf 3178813)) (node (node (lf 96217938911367) (lf 12013633548) (lf 96217938911367) (lf 96217938911367)) (node (lf 1564857) (lf 891794097059708948) (lf 1564857) (lf 1564857)) (lf 1585337444088905760) (lf 3219847)) (node (node (lf 32437673615379) (lf 974956) (lf 32437673615379) (lf 32437673615379)) (node (lf 103916399665325) (lf 12617318460) (lf 103916399665325) (lf 103916399665325)) (lf 2023635) (lf 1116999921246863400)) (node (node (lf 88521357615247) (lf 6936615359831718608908) (lf 88521357615247) (lf 88521357615247)) (lf 98531217821735768226848834) (lf 70927023726687) (lf 1144050657881211000))) (node (node (node (lf 1105927) (lf 9298276000423524368428) (lf 1105927) (lf 1105927)) (node (lf 1342130966160048162) (lf 720654012684435470) (lf 1342130966160048162) (lf 1342130966160048162)) (lf 14967070875) (lf 3293511)) (node (node (lf 83417800140907063963435012) (lf 9529876494) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4362543145) (lf 720660609754202138) (lf 4362543145) (lf 4362543145)) (lf 64328745918533) (lf 12886040640)) (node (node (lf 33537319477275) (lf 16576790636) (lf 33537319477275) (lf 33537319477275)) (node (lf 9298023808193998979228) (lf 13154222148) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 16712114389) (lf 954870335466537012)) (node (node (lf 8191210140627843104918) (lf 8191048000041778364428) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 13490512009) (lf 3162371) (lf 136350717116456))) (node (node (node (lf 9740205143286557491204) (lf 7084387492795500675124) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 11745419407) (lf 891790800135438350) (lf 11745419407) (lf 11745419407)) (lf 139103322218709) (lf 3342685)) (node (node (lf 7822230220957885309060) (lf 12013748250) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 94905178124558541550665754) (lf 10335813658) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 66527500754985) (lf 17047249022)) (node (node (lf 51131384569869) (lf 6936642379230459625480) (lf 51131384569869) (lf 51131384569869)) (node (lf 17114325151) (lf 999907976310145094) (lf 17114325151) (lf 17114325151)) (lf 13872528070710259515448) (lf 1135012668542779456)) (node (node (lf 106113677910169) (lf 846753703142064140) (lf 106113677910169) (lf 106113677910169)) (lf 7449862223) (lf 3326221) (lf 138552827412566)))) (node (node (node (node (lf 1138823) (lf 7084387479601361141788) (lf 1138823) (lf 1138823)) (node (lf 1026919682362589316) (lf 9396289548) (lf 1026919682362589316) (lf 1026919682362589316)) (lf 121510330671253) (lf 3457321)) (node (node (lf 774704907278172292) (lf 98415418540040) (lf 774704907278172292) (lf 774704907278172292)) (node (lf 11363716799950966136882) (lf 720657311487754260) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 122610245099679) (lf 3285391)) (node (node (lf 88520954929289) (lf 990900781685899334) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977629) (lf 990879885931806752) (lf 35738221977629) (lf 35738221977629)) (lf 1639378441399468076) (lf 783713205909569566)) (node (node (lf 8117288054694580748428) (lf 122054918258696) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 55531042054213) (lf 120954869842012) (lf 55531042054213) (lf 55531042054213)) (lf 70926889492541) (lf 1135030264486920288))) (node (node (node (lf 4630618117) (lf 6862999537914772619308) (lf 4630618117) (lf 4630618117)) (node (lf 10920940896786378440712) (lf 6936669404126758780942) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6376104027) (lf 3408193)) (node (node (lf 783713206178758790) (lf 98415686778892) (lf 783713206178758790) (lf 783713206178758790)) (node (lf 1564851) (lf 9932963860) (lf 1564851) (lf 1564851)) (lf 15101304993) (lf 3178881)) (node (node (lf 10404369013426366930962) (lf 974958) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 106115557138605) (lf 990895279094595644) (lf 106115557138605) (lf 106115557138605)) (lf 2056371) (lf 1008900883859898412)) (node (node (lf 122606352326807) (lf 7231790286609372577804) (lf 122606352326807) (lf 122606352326807)) (lf 1035945575462789314) (lf 140204243140798) (lf 92369446043676))) (node (node (node (lf 4764852231) (lf 7084360467899201519662) (lf 4764852231) (lf 4764852231)) (node (lf 4094009357) (lf 103363622961166) (lf 4094009357) (lf 4094009357)) (lf 1810525) (lf 3195211)) (node (node (lf 117108257235091) (lf 98415821193230) (lf 117108257235091) (lf 117108257235091)) (node (lf 8120639529) (lf 846761399589240858) (lf 8120639529) (lf 8120639529)) (lf 134155788370116) (lf 14228217940)) (node (node (lf 51129237069845) (lf 7305541231908302716936) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523358271) (lf 990899677409542212) (lf 8523358271) (lf 8523358271)) (lf 16980549813) (lf 878307492936286266)) (node (node (lf 1318945) (lf 7231844329804901122060) (lf 1318945) (lf 1318945)) (lf 745539) (lf 3514795) (lf 136350985551916))) (node (node (node (lf 110511187370117) (lf 8265042170506912530496) (lf 110511187370117) (lf 110511187370117)) (node (lf 12953444525) (lf 9530343438) (lf 12953444525) (lf 12953444525)) (lf 1135030266232520916) (lf 3318163)) (node (node (lf 5838725143) (lf 990890335050367008) (lf 5838725143) (lf 5838725143)) (node (lf 1126004373065261234) (lf 84670986125338) (lf 1126004373065261234) (lf 1126004373065261234)) (lf 57731139051561) (lf 954870333587488792)) (node (node (lf 88521223397517) (lf 666607518621007880) (lf 88521223397517) (lf 88521223397517)) (node (lf 11806492703664705601592) (lf 14764802140) (lf 11806492703664705601592) (lf 11806492703664705601592)) (lf 136905708437688) (lf 954873085252239432)) (node (node (lf 864779649745649816) (lf 8191237151226128269324) (lf 864779649745649816) (lf 864779649745649816)) (lf 1835208) (lf 3260687) (lf 138553498501216))))) (node (node (node (node (node (lf 286727) (lf 139654620758136) (lf 286727) (lf 286727)) (node (lf 1335331) (lf 108861046964236) (lf 1335331) (lf 1335331)) (lf 14295916691) (lf 3375385)) (node (node (lf 7379454317793297612932) (lf 9150621013826612281444) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 1581229) (lf 78073916391438) (lf 1581229) (lf 1581229)) (lf 1826911) (lf 3457383)) (node (node (lf 10671546515) (lf 891816092325429308) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026805) (lf 7305793446681575456800) (lf 35738222026805) (lf 35738222026805)) (lf 7449976939) (lf 837755301926486044)) (node (node (lf 103914386186381) (lf 693629117995892744) (lf 103914386186381) (lf 103914386186381)) (node (lf 12953559225) (lf 14899052638) (lf 12953559225) (lf 12953559225)) (lf 16980599019) (lf 1144024269602144328))) (node (node (node (lf 1335435) (lf 9371981904228622581790) (lf 1335435) (lf 1335435)) (node (lf 6912598055) (lf 999876090070286348) (lf 6912598055) (lf 6912598055)) (lf 1098995421161226388) (lf 3326251)) (node (node (lf 25840603750407) (lf 1112473779751305228) (lf 25840603750407) (lf 25840603750407)) (node (lf 12416622741) (lf 846758101188575252) (lf 12416622741) (lf 12416622741)) (lf 1144036915530088606) (lf 3506547)) (node (node (lf 6789122479188201341064) (lf 16577708126) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 33538661785629) (lf 882808888305942588) (lf 33538661785629) (lf 33538661785629)) (lf 2023669) (lf 954870333990141982)) (node (node (lf 18144022454287) (lf 990866691792273416) (lf 18144022454287) (lf 18144022454287)) (lf 125908377215173) (lf 139104664395965) (lf 1144039662764933220))) (node (node (node (lf 13221568645) (lf 9150449846254446313516) (lf 13221568645) (lf 13221568645)) (node (lf 1384585) (lf 693632415322816526) (lf 1384585) (lf 1384585)) (lf 6376087579) (lf 3227973)) (node (node (lf 14161191059) (lf 135799082172428) (lf 14161191059) (lf 14161191059)) (node (lf 2023591) (lf 990873289130475540) (lf 2023591) (lf 2023591)) (lf 15369789603) (lf 10604339230)) (node (node (lf 8043492070650799079562) (lf 12013387880) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 139100905971885) (lf 108864805060676) (lf 139100905971885) (lf 139100905971885)) (lf 8389599349) (lf 1144021519279570988)) (node (node (lf 122606218076311) (lf 666609718046916620) (lf 122606218076311) (lf 122606218076311)) (lf 57729259987013) (lf 70927023808577) (lf 138548935098396))) (node (node (node (lf 10134610055) (lf 9297996778346138517550) (lf 10134610055) (lf 10134610055)) (node (lf 1417357) (lf 882783599270068238) (lf 1417357) (lf 1417357)) (lf 68725718556701) (lf 3391829)) (node (node (lf 117110136316053) (lf 81370840195092) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711688377) (lf 891797395594592282) (lf 16711688377) (lf 16711688377)) (lf 135255434215590) (lf 15301959780)) (node (node (lf 51129505521685) (lf 5682236760618164142088) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575583) (lf 13288407110) (lf 12953575583) (lf 12953575583)) (lf 974951) (lf 954870336271843392)) (node (node (lf 53330676293663) (lf 720652913575460876) (lf 53330676293663) (lf 53330676293663)) (lf 1925315) (lf 3227913) (lf 136352327729216)))) (node (node (node (node (lf 548899) (lf 9150341751067296202780) (lf 548899) (lf 548899)) (node (lf 15369314467) (lf 891789699415851020) (lf 15369314467) (lf 15369314467)) (lf 64327672045637) (lf 3195163)) (node (node (lf 1171595) (lf 846775145363636232) (lf 1171595) (lf 1171595)) (node (lf 483379) (lf 7305604288900155785236) (lf 483379) (lf 483379)) (lf 105785658228184424664186958) (lf 3244397)) (node (node (lf 14429642887) (lf 103366106398780) (lf 14429642887) (lf 14429642887)) (node (lf 33539064504365) (lf 891800694129475616) (lf 33539064504365) (lf 33539064504365)) (lf 16779141346) (lf 954870333855924252)) (node (node (lf 121506840682645) (lf 846751503716155400) (lf 121506840682645) (lf 121506840682645)) (node (lf 565315) (lf 901224) (lf 565315) (lf 565315)) (lf 17114816731) (lf 1135023667417153620))) (node (node (node (lf 1597603) (lf 9297942731852075089960) (lf 1597603) (lf 1597603)) (node (lf 15503515811) (lf 76974404730892) (lf 15503515811) (lf 15503515811)) (lf 12618104422856248672278) (lf 3506485)) (node (node (lf 1216014783430647814) (lf 1112496869495832588) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 9002857885867424759956) (lf 882786898073387028) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 70925010329633) (lf 3449251)) (node (node (lf 828750302635278472) (lf 2023528) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 95509714830349899919622172) (lf 891816087560699964) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (lf 2007219) (lf 1144001176099864606)) (node (node (lf 52229017165839) (lf 74774173515784) (lf 52229017165839) (lf 52229017165839)) (lf 8412670170696942895236) (lf 1139548161054572732) (lf 1135043454868357240))) (node (node (node (lf 1220741) (lf 9371846803936382615596) (lf 1220741) (lf 1220741)) (node (lf 3959791651) (lf 7305631307199385174030) (lf 3959791651) (lf 3959791651)) (lf 14832853147) (lf 3162439)) (node (node (lf 46731190542357) (lf 1112492471583473678) (lf 46731190542357) (lf 46731190542357)) (node (lf 3825639465) (lf 81371243315220) (lf 3825639465) (lf 3825639465)) (lf 1876069) (lf 11678081070)) (node (node (lf 1286173) (lf 8590909544) (lf 1286173) (lf 1286173)) (node (lf 9298023808194401697964) (lf 120959433146436) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 7852433461) (lf 878304193998700596)) (node (node (lf 122608365592719) (lf 7305604284502109274124) (lf 122608365592719) (lf 122608365592719)) (lf 1477237857281687560) (lf 70926889394241) (lf 94569274638376))) (node (node (node (lf 13356032135) (lf 9298194936729743179822) (lf 13356032135) (lf 13356032135)) (node (lf 3154436111) (lf 108861181181966) (lf 3154436111) (lf 3154436111)) (lf 12839492372788973043740) (lf 3178845)) (node (node (lf 7822230220957885309074) (lf 806232304564568090) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 9150449853405299277976) (lf 10335617050) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 57731273498697) (lf 16912572540)) (node (node (lf 33537050976269) (lf 639585921125171208) (lf 33537050976269) (lf 33537050976269)) (node (lf 17114325179) (lf 990900776652734534) (lf 17114325179) (lf 17114325179)) (lf 2023655) (lf 1035935129564659776)) (node (node (lf 88521357631641) (lf 8117414146134136815628) (lf 88521357631641) (lf 88521357631641)) (lf 6375989319) (lf 3244301) (lf 138551887888456)))) (node (node (node (node (lf 1204357) (lf 7084333436405832597532) (lf 1204357) (lf 1204357)) (node (lf 810742502202294404) (lf 9396092940) (lf 810742502202294404) (lf 810742502202294404)) (lf 121510330785941) (lf 3490077)) (node (node (lf 147337511018500) (lf 98415418376200) (lf 147337511018500) (lf 147337511018500)) (node (lf 1466531) (lf 7231844334202947633172) (lf 1466531) (lf 1466531)) (lf 140202833862871) (lf 3211631)) (node (node (lf 10330428900450345598996) (lf 16577495108) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 68723570860077) (lf 10738303008) (lf 68723570860077) (lf 68723570860077)) (lf 1639370194860933164) (lf 1134992877333479452)) (node (node (lf 121506572181645) (lf 891787500258377736) (lf 121506572181645) (lf 121506572181645)) (node (lf 1728707) (lf 1048686) (lf 1728707) (lf 1728707)) (lf 2072701) (lf 1117015862219309152))) (node (node (node (lf 1409359877) (lf 7084333445201925619756) (lf 1409359877) (lf 1409359877)) (node (lf 1384489) (lf 8191020979543525720078) (lf 1384489) (lf 1384489)) (lf 1108003719927611542) (lf 3309885)) (node (node (lf 86871016292486) (lf 16577036300) (lf 86871016292486) (lf 86871016292486)) (node (lf 1515687) (lf 891794098670321684) (lf 1515687) (lf 1515687)) (lf 15101321437) (lf 3391869)) (node (node (lf 10404224882845128286226) (lf 2023532) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916399665309) (lf 12617351228) (lf 103916399665309) (lf 103916399665309)) (lf 2023603) (lf 1135014319756378152)) (node (node (lf 105014166282395) (lf 78074720927756) (lf 105014166282395) (lf 105014166282395)) (lf 98530627489893313900199942) (lf 140204511772894) (lf 1144052856904466556))) (node (node (node (lf 1006706695) (lf 9372062976718496792620) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965370924) (lf 720654012952870926) (lf 1342130966965370924) (lf 1342130966965370924)) (lf 14698569883) (lf 3342663)) (node (node (lf 83418980732527781374738436) (lf 9530433550) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543129) (lf 7231970438291049119770) (lf 4362543129) (lf 4362543129)) (lf 13134604255219359170628) (lf 13087801408)) (node (node (lf 51129505521691) (lf 12013535340) (lf 51129505521691) (lf 51129505521691)) (node (lf 4362592315) (lf 13154238532) (lf 4362592315) (lf 4362592315)) (lf 16712114357) (lf 1116999922052169780)) (node (node (lf 8191210140627843104910) (lf 693631315408535564) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 13490495625) (lf 3252619) (lf 102266124582956))) (node (node (node (lf 9740205152082650513412) (lf 9297996781644673400884) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 12819226767) (lf 120955809267726) (lf 12819226767) (lf 12819226767)) (lf 123709890928797) (lf 3162463)) (node (node (lf 1237015) (lf 16577151002) (lf 1237015) (lf 1237015)) (node (lf 105016045559963) (lf 990876587396923418) (lf 105016045559963) (lf 105016045559963)) (lf 57731273269289) (lf 878300893584719896)) (node (node (lf 85837127663781805736280084) (lf 7305577260705321746440) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1581121) (lf 108859033976902) (lf 1581121) (lf 1581121)) (lf 13872496543863466164280) (lf 1135014321366990912)) (node (node (lf 123705863954585) (lf 7305793435686459179020) (lf 123705863954585) (lf 123705863954585)) (lf 6375989263) (lf 3162383) (lf 139652339056726)))) (node (node (node (node (lf 1204359) (lf 8486403079600620503068) (lf 1204359) (lf 1204359)) (node (lf 1026919682631024772) (lf 8191345237617185357836) (lf 1026919682631024772) (lf 1026919682631024772)) (lf 134704470204565) (lf 3162411)) (node (node (lf 85771370446980) (lf 806222408020246540) (lf 85771370446980) (lf 85771370446980)) (node (lf 93091568025198314593337364) (lf 7231970434992514236436) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 1144037465621479638) (lf 3309935)) (node (node (lf 88520954912905) (lf 108863664488518) (lf 88520954912905) (lf 88520954912905)) (node (lf 68723839311925) (lf 990879886200242208) (lf 68723839311925) (lf 68723839311925)) (lf 13503584176538450182222) (lf 878300893987373086)) (node (node (lf 8117414157133615939724) (lf 9127657480) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 11953940565910847266882) (lf 120953661915228) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 70926889361469) (lf 1144037459983581280))) (node (node (node (lf 4630683653) (lf 7084360466799689891884) (lf 4630683653) (lf 4630683653)) (node (lf 10920940896786378440712) (lf 7231817309306648477710) (lf 10920940896786378440712) (lf 10920940896786378440712)) (lf 6241869907) (lf 3440961)) (node (node (lf 1204243) (lf 135799082123276) (lf 1204243) (lf 1204243)) (node (lf 1466535) (lf 9932996628) (lf 1466535) (lf 1466535)) (lf 123709958095008) (lf 1138755)) (node (node (lf 102815008792731) (lf 2023534) (lf 102815008792731) (lf 102815008792731)) (node (lf 106115557138589) (lf 990895279363031100) (lf 106115557138589) (lf 106115557138589)) (lf 1859795) (lf 1116987274916986924)) (node (node (lf 105014166282383) (lf 7305577262904345001996) (lf 105014166282383) (lf 105014166282383)) (lf 963880284776317062) (lf 70927023841401) (lf 94568469331996))) (node (node (node (lf 9597689991) (lf 9150395804158429397038) (lf 9597689991) (lf 9597689991)) (node (lf 7315365933) (lf 846754802251038734) (lf 7315365933) (lf 7315365933)) (lf 51133398294557) (lf 3244363)) (node (node (lf 99516339626131) (lf 806232304161914900) (lf 99516339626131) (lf 99516339626131)) (node (lf 12953526453) (lf 846761399723458586) (lf 12953526453) (lf 12953526453)) (lf 1892455) (lf 14228676692)) (node (node (lf 33537051025421) (lf 76974940848136) (lf 33537051025421) (lf 33537051025421)) (node (lf 4228341791) (lf 990899677543759940) (lf 4228341791) (lf 4228341791)) (lf 16443547861) (lf 954870335869190202)) (node (node (lf 18144022470681) (lf 7305631306099873546252) (lf 18144022470681) (lf 18144022470681)) (lf 876611) (lf 3547567) (lf 138550008840236))) (node (node (node (lf 110512261243017) (lf 9150593976835685220424) (lf 110512261243017) (lf 110512261243017)) (node (lf 1433773) (lf 9530359822) (lf 1433773) (lf 1433773)) (lf 1008927827197329564) (lf 3342687)) (node (node (lf 10268893331) (lf 87967909961760) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 7231970441589584003104) (lf 9224227824150620029082) (lf 9224227824150620029082)) (lf 66527500509225) (lf 1116999920173121560)) (node (node (lf 103914654638235) (lf 666607519023661064) (lf 103914654638235) (lf 103914654638235)) (node (lf 96718788228421268288241696) (lf 14764834908) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (lf 136905708437688) (lf 963880284506996808)) (node (node (lf 1008894837821505688) (lf 882782499758440460) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 5839167571) (lf 3293455) (lf 139653010145376))))))
set_option maxRecDepth 524288 in
private def p20185 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe346494c958bca17e403a80ad022206940ff4c9380c2018c1654c91992203b2625c08d18950ac661e807505b60ac2280c4e10a01324600f8080991f0e8c646cbf30a2d187e04681930c3d17a631c85e897eb02345fa408b8bda0252044c0890026022a110c0591879086611080190431322e0e282ca9913112c2a24c87805603c21d5c393075532162f285ed8d6a17b2594c39300a60eb2592cb250b362ca2626c09118990bfe14a82fe99071dac3bd85c50ee519c6338869d0c913206224847e98ff168428c4c6380be010c04047e9811a318a3f3c59f16fd1f963f487e50b8a1f9a63ec4b108d931d60098c7498f704f4005825898f30924091808098ef008410d4c758042085a639c03d09a62f42613c101184d01ee01183ec80f301ec00080788d1304043444c719766026a21bc49f0ae2043421b46038d52180a62cc03b007e27da306c60d0d66190a623c08f188e128405b840318b10bf614a82fc8e3b112438e4c138ae2304a05dc08f017531be25e83fc98db02340c98c6298d700b41f64c698b160bf231ac3990a89187e020809e865f0cbc30f86b30c69319e255846c98cb047c0414c638096027a630c39307ae30aa62fc05f017131761e283fc8beb18e42fa4c5b82be026230cc69d0c313166033843698af15c421b4c558ab616aa629c16d08d9314604880c50b61313e047805f016d31360628455028d312e0c9809e989300d404b4c478ae215b42534c458ae215b424f4c4389a628b2620c2bf0a82139a61fc195040930f601a80769877054c61480c1182d184634e8610987330b404b4c3784ca0a2a61ac5a104c605d428c8c3397660262618c6910ce530be14c8297006130b65d98518982300f46084c2b80a210741d54c298076059404a4c27810a020c174812a984b06ec0df82ca984700ec5e2809a8d2319f43484c2185d204ba60fc3e909411ebe0848434854315b41b782a08b7715b42dd4797818a00c23b8c29301c20b8415742fb81220a5417d426f84de0e0a3a1c7710e861ebc3cb4c1d85720ad40ed47698ed21baa396c7230e5a1734394471d89721202332c66507c50bee1b682fa8e371c6c38e45e78d52179a5f8c6eb0b961b8a390c56b17e116062b585808e371c6c12687208d1b1ad43464bcd8ad62f325f5c2ed17990bd612686ce805300a40138015003a04145f5428f851e04cc17a4c1b851e0bd23b8c7430ee1306622381b1027115f62be842a8c8b1ad43224c17827230565db85ea9823304404a4c13880610da608c3a1181f17d431c864c981b194c35485fa98171b1c0f186c08f3f0584546477981220ce45fc46bb8daa1bac2e386f28d6308ac27446098c120a7a2bdc56b0af51ab62ac85a88c3715642d5442b8d5a10aa158c23b05621aec30d46ad8d621ab2357c36f0d5d0a7e146829e8ccf15b42c285b686831ae433342dd85260d0416f855d055d08fe16e8563047d1da637785cd0da91876350861c8d5f024414a859106051ab63bc85d10f3d18fe31f86af0d591ac62e285c70ed10d8e048829506c508fe11f85770c3a1a843584b1d85260b7c157479b8b0a16aa3bac2cf0d551d0e3a1879b0b9a1da23a1c5cb0ba21dd20ebc73d0b961d0a0e9c1d30586075a4e4c15d139119062ac84dd0a7216a22efc5df0c811a1e57b8a2102a62c721b1c36305f519b633686a10d0d30262b5855705c615ea304c609022d18c61f5819508fd182616786088c57130c27442cf8d7218aa150c5910b7508e6167828d04722f2415045e18bc218c41584607822e0ac435d8606980f08c42754a8b82d62a2a54dc53d0595182e0b08153153517762ee860a975b0a545d64c05852a15b42c88544975b16445d647af8b9e1eba601c2610a121462600c5850b712ffe0c7820497fb2ff406b4235841608d25fec6490c0b1a743024bfb8806109a2d8c44f028d16b62d885290b592fe614a858b06012fb62b88105080610d25f2c56b0aa62fb231dc29505f50bae2b582ea8aff156c2d7438386b20e0c15886bb0c75132e2b58be4845f15bc11784cb09cd04c6294853b084904a609882b902510bae17585550afd2fde0c7841d08fd2fd60c9804d013d062e2af84dc8093062c0468049013d1a2617281f5025d17662ec868897e71a3c323c6a90c8d065e0248197013d2fc6173858087830e541e047b38ad60bac2c0442b8f661e5c2e487708847108c296842a97df14a429d842097db0bac2bf4beb820203fc25083eb00612fa6073842697cf0bb42c04be585da15fa05cc08f01712f8e2a98578979f0f2c5e740a1811a02825f0c6b30c3d2f7e1c784d300720e8a5eec4d30a2d2f6e08a8ac284cf099c0504bd982ea168404c846d17af17c45eac69d0ce118962ec862497a7047c0754bd18746175e2eb8646976b2ed412a46218d6a18825dacbb50c412f3e02c8076979b15442be46a3885e149433586b90d45175e2eb85ef012d193e359864e9797008400c808497930ac431486bb8d7618c25e3c3c916d92f162f985d90d22145a5e1c24701092f0630f86b30bd52efe02e80ae977b00f404b4baf86ea16145d74bbb8bd617de35985f6977304741654bb78d661832307c60f176b1ad42fc4bb38d2219f42f94bb187fe10ba5d7c56d093616ea5d6c36f06050bfe1b7859105fd2eae11584e69753041421a4ba780da0f0a271c4c109c5) (ReplayFast.packedGroup 6 0x14a42968497086a0b0c2dd437f8aba1dc208bc0d1022d0b662e682d90ac618fc1bf4d858b0a16ea633c43d18cd357e0d884471abe02b26c1c44907d9359e1c88d668a07140c2ec86549b032eec6a54d7f8b2e11f26bec47f090a10ec2cb85db0d161462133c04b04cd307e60f849f06ea16e2104c209044e0952207c059087a103a6bdc61d0c5935166a28c169a0b0604227847e806f00dc6824419883e10626bcc0351aef05ac04a4d759992178a234c3e317aa11a26b9c17b0372305a6b6c1811ad935c60e080b69adf14fc2874d6d837208026b5cbbb19c135a60d380ac9acf19a428386a29acb0164335c0350cd5358e221865c81630fdc0d780b0991f0e3c2698c8e9ac319141d04d5f8c021992626c1cb1899030e06182ca995b32b432d4d5d822203c26adcc9d1ab3073405b4d4f9a9e04e26abc5170d22196a6aac5090bb51a8e329865e881f110421f803907920edc03a80fb07420e8c1db83b9081e13043514d538a1209526a8c14b0c72051a6a7c00b04a935362cd84b108e115ce16985729a9709c45df4d498cc619ba6a3c40d074116462c8836f0b7135161b6814a99cf00fc6734d438262143a6a0c059006e0f2c3348ccd1a0934fe5ea83e29a7b1a346954d3b99ae344430086749a73148469bc69f0bfd309e61380829a6b069c35c4d33881a34c632383a09a5f017c64e82430246318a696c10d087134ae28385169a5317b46144d27888e34961fa85da9a3f017c68f8d20993b02dc64e80b89a470b841574d2180be31a268fc0b70172048c08d8c9d86e2327268ec04500be2f0a205c40b18ad335e2568cd69a370614062814a9a33112423e4ced8bca17b45e84ca7856a0752645c1a9088e04e2335c16519da3412334c3f1194d14960e48c8a885f19a4292434187fe10bc20983410cd517f622181a70bfa04e268bc12319253456010821c9a230fdc6884d1382521ee2688c1af0159343e02e83f3034e054c686c0ad1776025231cc36d0c71342e13086949a13015c03a4d0799ea0252682c11500e9340e1dc8c0d0159340625584688083010404f4cff981e32c267ec6050be133ee0d886a099f303ac2b080ec99ef070462743b587e213841da4cf5981e0e8a679c0c102b23062678c5f50cc919e632e867899df139c07ac53f086903be07a801701dd115e22b8544998306d46604ced990a0252675c17108223042674c24301011a9e2f985eb0c4a17dc3534ce788220e82672c5eb0135338e26184e699c30fe413886b699bf2f0412a4cdd984a02dc05d806704ee0b2a66dc0b700ce0b2a66cc4030869093e127813c99af10f42354bb9824a2ee266ac64d19a717d404a4cd18742333e32786428117022c3284ccd8c9e178a662ccc51995330e01f8cc2999703040ae8138999317dc05645fd8c2217f40564bb5976a02ca663c51108dd33163068cb09987145c5f98cb0998305ec60b4cbf8bd6026265ec27705f932ee21e86649973110c09d44198832151265bc1710076026a65ac05107611ad60bd86b49967136426d8544996310441d24caf823a090a64fc04f193d32b634f852099532edc2218ca9027132ae21e85da995300342ed4ca789c20ee2652c3b9192f1484639c69f0ca931a602282470101305e062814697d30e1464b4bd1806a02525d8c051083a0ec235cc0570159046608c812105951ade02b80ae8d6b0314076444b8896113426c85448d6716441b782fc849706c460c80050159090e121824b05951aa603580b68d4f02bc0038254856300d415846a5807a2f42350c03b182d1a561c78c728c17056430546818ac22fa2133c08d04cd138e2b384e287430e3c1d043a5871e0e921cfc38f073d0e8e1c783a2885f15a421745758ad22ec22b1c5630ae915ce2b185728aef158c2bb43b587220ed21dcc39107710a76146829c876f0e441db4639852a31a2008c6390021189e31c86268c2b18e430a46018c72180232ec6b50cb919a634086688c2f1a0430b46858d421a1232cc6a10cb119f635c86b68c6f19f431b46538d52194a2edc6b30bb5175635985d48cef1acc34a46638d6619da292c6a70a491986352852487c719841f1465f8cbe0f8a32ec65d07c5196e33183e28bb7196c1f140118bb600422eac5d50021328e048808f03a532861c783cd09a600e4647417d82fa027a5dfc3f3177d310602383ac97d715ac5f546b18ade1ac23d7c40b0f5d30062b68c00980f15bc603462b8ade18aa2d8c0910b612f9e2b58be697c715ac5f14149812205220a2c0910289052e048814a829b02440a64bdf879a2f7a1e1c39507850ef61ca83bc817b023c05e4ba7872a2e9a2dbc56d0b6d0c0e14a830286030a5418045b98ada16e20a3c091028d028e04680a2813b023404e45798ad615e22dec56d0b790abe14982ae89d315bc27444e58ade13925d5c56f1755139e2b784e689d715bc27543bf872a0efa1d4c39307510ec61c983b0875f0e4c1d743ad87260eb205bc08f016d027e046809e975315c45d444338ae210ca21ac571086910e62b8843888370e4c20d4c2b8a6e310234ec3931855065e04681968d37103423f467b8d361a7433d4c1782b2030460b809a993f0b2c09082a701d5106e029841b09b60ec2644c44d191108d613a8234993b09d4165469f8cfa1a7a64dc50904c2308a64cc5b50a45324608f8c90992f)) (q (ReplayFast.packedGroup 6 0x11fc047815306fe1c4453b84b115010e06048808d13a207ec568802901c20e0456c81690d851186575816b0d850e06154802883f700a407080e70122023403f81fb13a22bac361817505eb0aa456c41fb8052039c070807f011a0bd4509830102c627b40fd86c7040204cc19986d283f700a404682f501ce038403f8a130602058c4f682ad011e26dc17084bb03f628742bd8a1503621c8c39687290ef20d1c2e3871b0b761cba180c02901c21b0a17ac02901ce038403f802901c21b0c0af816101ab0aa4598407f87d612f423f402980fe02441808a9101aa0bd4014846115d605c4361407f81220c0454880d505ea00a41708015020207dc09683fd0d860f5c03f81711c0e2baa180c2f50052023c180838114690c0606a82f500520b8400a8301025a12cc0fb86c307fa12241eb8e108967035417a802908c21b0c244c15902c22ae2230c3eb097a120416e82008603040406a82f500520c040ac815f02c22a8455c838b1c161b1a180c2f50d85035617a802905c204ac080830101aa0dfc54c838182b21b0a06ac29b022200a417a8301011e28d401d80c102b2035430285f11c1229f21bfc153034e1c0a180c09115222b440b286c285eb0bd40d0c091011a068217ac2e1011e0bd4180812b05860b1413c4301866e0cfc1a48305004e005400e802503ba07e40f786d30d8e0d7c37786d50776173c18084b50966118424384890dba2fb437043018d06177c1c042f5868a0cdc36982f50d95085610a8a51035229e210ac1b1034e2c4a014c2e10122023404789c1136e274418080290256278416182c5020205440d38703066e0d1413c871a80530c04046809113a2270417083eb002a00741bf814f02ba284c25e863109021de416e8347179a287421585bb1c1e00a4096821507fa384603f8e069c1f023404889d1011e26dc50a8d8503620dd438d437f8d860c040468027002a007401281f906920cfc1dd86ef0daa173c50e4301811a02444e889c105c20abc4f6852905e6056c18087070343066c0fc837f034138362bd87689c1706940d88abb09720802704c261013508560138215188201fc10d437f81c20fac1708195055e0dfc2b0847c842b08541d380848f1b05744e8470d8e1a118c232878c8e1b1c3423087169c0f0fac01382e108fe12042b08427055e14fc1a38845043538162848c2c87771b943718030821f043c1dd8c128453007c05b410b86e2020c042810b184e048c11482ca9c0715542654c0d981a19a2700cbe70f66022260cc1b11832183c6db4dff8f662f9c0404dfd82d602622d3c0450546092410b45458b4e15126dcc4491b7137ee0d280aa9b7312dc251426b87ee36e2025c04b04d602726fcc44f03a937de25d83fc8a47148c0574df580ca02120d5c05d0cd1016e02d81ab015937ce02b8111034a35d66ba8074964f096c1454a01940209745934c77802631da291c5ff0d3e148a6f8c3f10771325e1f88c97077137be27f87d29bdb19a432b860107f202ba666c3d500ca0f0261fc4c309c92f3e08884a90405184e02c83cb179e333433443df871630fa1eec3dd001a0f7c6f682f30c26189412c4ded85e6058c09e41b3819206cc0a34deb8552085a6eac50d1ba937a62d08507185906b60d686b898d7024422c82f918d50ede1f983b68cb7142412f82f307c6196c3088625027a002c6c74de78886055c09c4dad82d2026a271c03d07410ede32785f700ba0edc056842d1b59082610484e2877301641dc4de5896e0ff234dc14f0d35378e5ef84d31bc3192c34885149bbf043421a4ddd87a20eaa6edc16b19a711b466986749bb307043544c15982a02526d3cda70131045e16881169baf092c2f54dd58b6a147a6e9c0570cd537460b781651609373e0af824a990f0bcc5784413809e321c10f43ff87fe104a6e6c2fd0295372e1ca83ec9b93054c6c44dc780d60efa635cc6b029534560098d149b8b013c0788dc3805608726e0c3f3076d36e60d886b88147064c05148458b4e1372421c475102b156c2d44813893603961ba85bc81bb039406e8030864f014c1d8432186420c9c18a88749023204c41f8811060e205241fc81306160c4441f483d818200ec6dc813c9027204c41e831d108521066e0884910820c1c4224dc19b82210c189883e9b830c3418f883c9b7f2d545b483c9134103fe08180ff006136f60c7841d00a203ca125cbb70bee0fdc1254d07807a341a3f6c4f50fd936ee10e852b055d36e630885f1013502ae02b80aa8707088c1c14db780ba0fcc05945738a9215ca2ebc03d0bae0e826dac05700ed36ce03683c09b63013c07546a5871e1a92061c04f01de03b414980c29993015c66485ea9b5f072c6274dad834a12826d5c161088604e26d4c1711b1a369e5eb846a9b4b01741dc410b821604040414da3807a35da238cbd508e136862da8492985b30b404d4d9f830216c21dbc05d076d367622a81b90941332e2218cca9b3719c42374d9987aa0ff26cbc121071a08126cac67108d534be0e28d2e9b2706d405b4d91836a313a6c7c50904b1363601d81710129362e02c83b69b1300f404a4cc7998e0e922c4c23109cd052622a8148845b00c4617822d0595161e2c3858907d9361e0098021043d1dc60df80ba875f064c23f42eb97ca0bac1d745778a9215da31fc06b017116ee1b98c008ac7) (q (ReplayFast.packedGroup 6 0x12b421e8da88a47010c63244b5823e31a2259c045178512266078cb688c3015c64a43eb80ae34421c1c3970c690e062aa857886ff0e4421e83ef0bb50df622c80bb197a0b621b5c3cb1acd0d8e26783a8867f11546b9433d87ee02b219bc05f189e011c1eb83fd03ee020a19ac43d1a490cce1e586688603030460c42dd83f61dd42b942d9818a05120d0c54d053d038607081a084a72f046a942518a960a7a0fdc549053907e61738bcc83a7091c10d41bd8aa215e209ac583183503461b985bc814f0d44014c36b060500960468a1b01222bcc0538153163205645608025029e00540148161170236f45ab80f3081a2e4c58c82610bae02a61e28c6e814f07ec0468a1b1726024457981f9026a000404d85eb0a12023c53f85f30c4a001c6a980a7015232a45c081d30bde191c02e8b6b04a6268c06884a907d6005400e86c30d8e06540cc834b184e11f41e283d3081a0e845ab413584a6268c0fc808d143604d40018cbf011e29fc0148027002a2f84123821704ca074a09ac253134607e406884a901222bcc49f808f14fe023450d893b013617ac2fb824b17120b7409a8b19034e02b41f982d8826b005400e86c3026a1b1c0f781bd038633a209ac6bf07d6069425186af0da604d412885d485bb023c53f8bbf05b336645b5425381222bcc0478a7f011a286c0fc8035013617ac1258b8901a212a41f58253076e2dac36c83d116ae2e3c34a8b9284a703442548c5c83f71b2c0fcc08d03da286a09eccc917a10346068808f14fe023450d8b190dc6024457981a70d8e328c25b8b81027a07b61308b92827b023450d809115e6110c0688b191bfa369c2f8840d0c3204f2068c0d10dc61b0c0f986c681a3009c00a801d004a0eec0478a7f01222bcc0d88b89011a286c0148015004a12e45c084430da21b0c0fc86c103da103406880f1158107b66d38da904ba2b040c68b38827b0244579808f14fe023450d8029002a00940d38c3b03da357456040d597c22edc12b825307c2002c09e4029811a024406a89d107d60b644e0802903f6053c0ae83010902284a0fdc1fb0d860cfc04680d5005207ec15182ab1c1a2872014c1fb06921b0c0fd834905b20b7406a808d138202444e8802902a227841028301811a035416c89c1012227440a8815d13c212f450942fb87f2148a0fdc08d011e03544db809103f6274216cc08d01aa02444e8808f136e0aa40fdc1fb13d90b5e0d78aec855f00d402b8ced00ed09be2b08bfa83a7024413781d31aa609c459c82f315e509be6c782590a1a2e4a108c2e3055d074e0488c87166d03560e98029011e0b5c46a88d701aa297412e82f30d961b4c10882d90d91035606a86c300521b0418283450d96098413742d781aa1b0c0e98029002a007416b86cb068a084404081fb131a00d404d85eb0bee338459c42d98d820b6c04886af06c61de417d863b06d61bcc36a86ef18161b1c36785c301f20e0a0fdc02901220bcc36986af06c61de431d836b0de61b5437786cf0aca07ec138893885af097413080290d8203543618b3704df0a8c1a4833f066e0aac37786d50da6160c16b83571c1a0df431e867d0b46151c2bd86ea83a702440e9826115e107ee36082d701220c3436986af05f618ec1b586f318161b1c36785c301f209ba0e9c0d50d9602642f585f7012200a40478a41002a007410880811306338457940d58052024400a8025029e07ec18080d515d605c40ba8a9115b233e40e982a50d960d1c19e857b05b103560fd81610912057c06a430182a605ac57541fb812207ec180833506fe0cf4199815303a61b2a199c09106020ccc25a81fa86ff0244180833303f600a436086d503d212d219ac33315b2054c580433382be05a45684301829e00a418084bd04090b6636a86ef0d961bac2a3833505b20d5c369430186020ccc369824d05061b3a199c2870d950c06199836283f707ec2b0802901220bd4180838b16390c0604882f5029e023c10281fd08ea12e460e857b060205643b48af486031da456141fb829e00a41f58091002a009407684830aba0b740fd82f585ea054c0ac8a9885eb2a440b28ad083f7053c1f5848308fe009400a80ed0122023c0fe84b9175e30742bd81fb02b21aec57a41fb8d762b0a0e9c25d05e900a601480e101ce0244046808f03f60e044e8830103a62b441bf8460860302441c081fb005203840738027002a0074012807f03ee0c042ef8aea870307ec01480e101ce02340138015003a00941c083010966278403f81f71426177e36e8463077512ce180838103f600a407080e702be0584259807f01a912ce048808f03a60dfc588438183f60244047810103ba074401480e106e2039c0e9837f0702054c3614381811a023c4db8a1302ae1c141388a1a86ff0fac25b847e83f700a4070808d011e0e042ef81fb136e069c3818155055227b20fdc5df03f60e04259802901c2023c0a9837f0e06085425b8a7715021a0c38b859f0c611a0e01480e1011e1de438382f30c630aa452e45df83f60e04014808d13c2177c0af84b48bbf07ec1c084b3005203840478703042a12dc5888b1b0bbe1c5c2cf84b48bbf00a407085de896700a407080e707d6023423f84b313c22c440b087110e1a177e3bc870705e612d61548b0089670fac23f808d011e12cc4db8a13034e055c38144b387d6) (ReplayFast.packedGroup 6 0xf425e81db0402165c1b882790416074c2678c870745144601e82610716099453d851104e625f424489a7097a076c4d7859707f2351a30cc09b0bd617dc132838b1b5a0abc3ec8111046e0a2c1fd8cc28a3725f424489a68a2331242f585ef0bee179c05541db871612f410083531aba0db425e8d9f04021c740ed427384c2383434a86a50a3600f42888b3b174a25444a6894b129e09cc4d884b517d209c430c8d608a2300f41c7898f0b2e14442ce859b16862cf41fc818f097a37ec68d843b081a34c432f498f807a263c0a78e04931f2e3c027803d1932263c34782471a6632424c7c03d0a0e0fe464c8693185a17d4624898f1c1f12f46a34e0d84c200f453d8e0b89a63372703c5971bf5188e0ba87c68a3700f41c58265031a0aa4580834d0b2e0bc402785090a36133c10f802b040e03cc12c840d1a62188a634cbe918d137ee25e8480987b141c28a40ab80ae342461e8111046e07f4055828a9aeb015c6ba4d61936235845ce498f931e05d44d34d61897a1b52657c2a9195d0066015801901e532562068d61192935f614982950699351e01e838f0a0e1464616868f029e191c6a38d7c995f32bc2d14deb88920eda6f4c5071b893756604821c9b8b16740b78c2c9b5b31246428d089b530e2c13286b704da0a2a139c27318911b6613286d89b4f16740af8c2c8c33122401e8175013617bc32383a1081a2af406a861915dd36966178bb8816706940594da19ad63122139c3f900ae17ac2f785f70bce02b4057827300e9367e1028101040136562838ca09b27099458e4d8b87f235ce13886a78d4e025a655c3f71955357e0d2820097ff319410e46d5823e2ffa158c1750da902ae0d2826d015509ce07c836104e60ac206ac2f302be03546724cc784c2025a661c26d1bf6080a65bc03d02e210446618cb707c217c45ea85ef0c8e331a63ec59b18f91de601e847d090210340a787789abb113c0c4848097af0aa45eb410b80be317c0858c4e981706146054d19896e34626acc00700aa356267ac09b099e33d26acccb101712a4e0ac8d2719c9049602f8081008a33dc1ca883d15260492692c2f301a92f762838bdc9a37063c2424cff82e2322e2cd8c2c88270fbc2094c1582a63054645450b8732083401844458a1611142ed4c8b82a6322a67dc59718050b7e16f82ca8da3110c3684ce99a4e190a0becce902f933b60038d52993f063c64f4ceb98621472674c0131b25337628486ae99b7110c208815d08d5335e15382ee8ae315c42b684a48d37111c32e8696845b06d46cf4125811e0e5431f86a9037e309411682310d360f0a040c045024a0202664c8bb11723092662c4471acd146e1d18bf30a3532fe2838334997b06942b94cb184da354a207c38f0c9e103c2ed4caf805636c2651c50707e2176a609c50707e21972336c07500ee044411b8dc48aeb142412f8c12841315d4336820888e311c432447238352111c249415582aa0bcc3914c998a0e1462646c0f30056087a628c12318a10d161a2821c990f192c63cc6910a390b7618f82dc98cb081c6a946218c42354a62ec293052e0872262c4c507d9316e14982970a5e150426e821c9833142420945258306052a0e6c1cd0a4a3062628c2a71b61311e32786689883066423f4c1b8a0e1aba0b1c44302c6196a60cc6e103a90736022805f039a3062292c04500be31e42924c1998f20b2a609c59d0a31303e221815708d5302e227848297af03140c18db095a7113c68d4a93811e017c0228c2e9517017c03583d88c17182c545816502e22b4a545c60b15162a4a381c293052e087a0d1c1a30e06067a5e1cbd701352f060338d58963b0aa40c68b0187160d52550c04f154208646c3821f048209143ba82970de52a8614982a719ba0b1446bc0691939235613b80ba907f01ac35481bb193920f62b7857100d60f0a3d7c4111b2a339a3bcc09b181e0e823bac277037e02f2306cce70c1a332a244c48919cd1da60b58cd68e5f0fc46c54413888e176a03cc2a908260864088823700f11cb610c8d87050202e21dcc43d0a1a3492110c5ef0bce17ac32783ef044213c41dc472980b219f2382c2450e091c8e22381a902751c6e14c82950295041e08381011b6109260e580b6845306040da82290b61020612480808e2f03140c1804f055203ca22bc45908ad1c460e080ba8e1b138464b4707803600bc10b470585460862381c0c502991bce6128cda8dd715c408682ca827f0d3c09f83548dc70fd464c46e18236318a36ec10102551b6615482188dab098c6f446d387ee357a2fec1570bf91b4601f8cc48d9f1aa462346cb87ea3752190c321107d1b262238cfa87bb056441e42dd85a60b72007c00f07b91b1e01a8dac8d87098c62d46c1871e33aa35fc03f196107ee16981fa8d770fcc6d2457785a615da357cc8d074504160828c128d3715c43d7468387f21ada33ec3c70cd118d603283d50965124621e84908c6312ac6d040838086020a30cc043023e1ad20e9c04503a506de0db83850401130e1ea8c6e8523130c5d540d985220a3401d817101b1177e22485d5897211fa2d1c04f1bd5160e01e8cff1b19138e271869b1b1115ce0c28c508acb0f5c620454d889e0624241414582fe0bdc0db814480c301840418caf0109018603180611772090c0444547837211540bf8146895b)))) (q (q (ReplayFast.packedGroup 6 0x133c26a821b0432082c10686350f9e13a43ed8c09044a08fc3ee45a384ca00f41cd85670db2053c67a44c5807a362a200c045048e111436c85a31a3e131c200444585260a5c10b442f87aa37d2061cd0b0185041e083812e881f023c2248d1903160e6426244018a4e13721a0c3a30742133c206834087ff103468c40c38186267a104c3f300ba1aec6e08d4b00b634441044341809e09941548199191908be0b5816512f5030e68580c2840f2f342bd85550905044e2b98ad30c72302a061c03d04c21a942eb809709aa13442f985eb0bde18942f3864707fe030c1038d5900ea1fec335811311d2239c55a850906822b2a103c03d012e17cc31280210c7e09b458a8d53000e1002061c3ff007a098404b85ef0bce17cc31b86250bae103435284cf00f2081c6ac866d01860a6c5a181690cb62e92061c03d012e175c35284d509a217ac2f785e70c8e032c061820700ea044c2838b67125a24a41a040c3807a025c2f785e70bae103435284cf0be6189431f826d19da18fc13b8275072a013c047806b185e1aa441e80750cda044415380c3193a1bac06f8ba7045e00c2103c03d012e17bc2f385d7081a1a942678079009e032c32385eb176e17cc31284d109aa008448088ff1606081c5878509164200f402c80750c9e0d0407d872e840f023c1ca806b0d5218fc0d2826d0d5e354c56a82070f2d0ffe1ff87fb14f6015c200c66b15790ffe13087fb007a025c2f785e70bae103435284cf00f217cc31b86910802015c336829b166a0ffc5c844019506297c3478a8487ff05a432d43418c9e0e3c1f88ca30e5e0d04207840107fe111421742df85260b7a015c03d0db20aa42d184cf00560e8c6d8864d022217a4684407984ca01e247cc6950ff7008458a4567809e0aa436c85a3005608340c580f28683193c6f885670c9e141c1f8872f081e0d02382c4cf08bd1b2613285a28d5f057c1798d8f001604da32dc59d06f20cc2139c5b30fca171c2e487fa816b0f1468e402180420f141398d1d016911ee23d85ae816b008405a894a8ae305fc0fe4021816a2e5c13080b504e600f413e8021017202ec034865b048a15c232dc273016a02ec0da87110c7e0e3c28d8b7917462bf459d83f10d9115c64a68951184900861308273007a09f428380b5071e09fc14086af12a2133c0108aa118ee2e8c56680b7152606d457e427d8a0e323a13dc3b902ea33920dfc3f5198902d613980b5078a347413980b5037e18fc32f41bf878a197c13a8dd90d5201ac6e383c1037633ba05ac273007a06fc62f8261016a09ea0dfc03d04c206fc13dce0b04e600f41c78947129209ec5d0827d017218fc05d806916ee06d461283ef15f60914223851b0cb62d0a13ec27f04e625244a3827504ee1bcc284803d0d5e133c5508705159637145a1427b8e2209ec2678cdc837f0984139803d0a0e306c26980b5017218fc38880bb003e01a403381b5037e15c4132827d0b3a0ac46d38ae715ee0fc4707427d807a306c2698507071e242c4c78909193e09f22b8c27304c202d438880bb037e16f405c8069002618fc01e8c1b09a6133c1cd8c770e06091437989410b6a0f6442740b5807a306c26984cf04e60e3c4d3827b04fe09b42b880b7036a02d447c859d1542253a2b8c28118ed02d61368507036a06ec05a88f9154215c44c748f98a0e24844a088f90dc6111c60986968ae31c141c58aa1193a253c14982950b2e0d3a13dc27704ea35c40e084bb002615c4010824504f61c0c37949a784da00f460d84d3099e09cc1c7827f134d09f601e8c1b09a62d0459e83f504f9269e35481b5107a37642838aa1129e165c4d3859d131d269e41e838b0e0a20fc1498295069d263e5a08adb15262a8a4a7c507193230b434586770dc62b240ac8af88d370fd434d86e28d93111c32dc15f0cb51a3e2ce8c9888bf0994382427d8b3600f41c78507193230b4345868f0bb6191c22f83a0804335c40e084bb0e222f04009802100d231dc13b8c5d043a0b2c13e82e10405146e1c58c3684e709cc28d894b172e09841e2803d0d920ac459d8265048e12cc0448c77023e133c65b8ac292972e441e689a48d93146c3648b828fb32f1c4d2451b84e6098436487d90b36252c1e2803d0a36091c31a8089023e253c26983c7196e2ac24a7cb8f157a141c67f451b8b3600f44d1851b0a0e33fc616816112f20cfc4c1494b879a2e3c6248bb319311f663ec899b0c6a2df41e38b628fb30f345be46c9815209ca32fc65f0d920f1c4c946c9933e197e1e683c916cd18661fc83f71711146e4d1899d04f30fd413c45118b36326219ac3e317aa11ba13cc59b0a0e0e3c255843d066a11a4345839d187909ce130869504f20984139803d0a222e4430c803d0cbe146c5a1465f891200f428383f91b8a2cf425e8d470b2e1de4224844f16821b2456d4619807a2b2c55183f90b3a0ac47078ac48a3714246e24511950a28e45418de914bd09e6130869504ca0e2c1308273007a29ec13c814f032a026c2f985ef0c4a191c1d184cf0c32146c12381d30516081c658427994f609941c5826104e600f428882470c6a0a2c13682790cbe12245b78b9b07e601742838c1b099e074c63b820709662ed41fd8d5e8cbf00f45658acd158a142460d859b0a32133c34581d317c2319213cc38b04ca1444123828b04c2) (ReplayFast.packedGroup 6 0xfd4223850d05ca134c6938cad0c8613841d18c59137d0b9646088c31771062e1338c5f04da06cc31a8a190a0e062c4e289bf09a60fc4270852104831a5c34c86450ca60e8c0008668831706cc1cd8247189e34840808c5f0dba286417282e1008a069413b826d011e00fc1208daf142e134c13e83a304b6192c10c82170d22131c26e818b187a14a42ac8d190606284c1a7860d0b42272a120c03f0a0e0e6c0ea8a1709a609f41d1825b0c96086438382170d221a7c26384dd187a14a42ac850f027e0fb4120844f0b421674512440f8366286a200ca07078e285a17ec8a7114a0b2a120c24113e10966022844484831b8c59d420d80be22f445f8c9c8367083412d81b318be09d405a809705021a52106c1b300be12d462781b30376364467b8c5f04ee09d405a8097007a0e3c02f827f05020204341860511da250c24488fa836702d404b839b0366010c123820d04b61004222865b1a3d083612381b30086083405a8097007a168c03c809b0bde191c1d184cf18ba24dc68f41b3841a0e6c62780b5012e024c0d9825b1a42091c080812b05ca0b8410c86410f9e0d5409f819c836706cc106c39b18be09dc13a8c4f016a025c120825b041a010c1238401088a196c0e6420d8482096c1cd8c5f04ee313c68e8d21008a091c080812b05c2086410b83fb041a062c26e8559081e37e423e424198be09dc13a8c4f016a090469082470202048c2d1825905fa2b4c0ea8449096e31143bc8d1f0b4f14bc2d542418736313c62f8277016a3484123810102560b84120826508be169c106818b108a103c2a681d48483025c01e8241013617bc32383a3099e09fc10c4695926e1a0e02f87751a4201142228bb8836702d404b81b28cb70974486460592a625541654571836a15c203ec07d1b49159e2da87fe8a8b240c48282ca89c71a7c28f44898a1a2a4a1a0c5a50a8909662988a9a827714ac2874137831a0aa41a6400b826e04ec00583e104b100ae32d802b012e0d845c942fb80ae00da0e9c18b0a7e109a0d9cabf09122dfa055c1b909760802015c02b04b6025c055865b03661f6c3e780970d4a1b045bf803d012a17ac2fb8d07099e025c022824703a6111410c820d05562c5c04b89370c6a32245b4805d03b634445c342419ba22a740b48aa483b703e425b85eb0c86138a0d9c65b015600ac04b803d036602542f585f7157e1b043e78097048e146c1368bbf16d2130c5bf41b38cb602ac01585d7012e00f40a786a50d8205bc0ac81b3167e2b7426184bd089e2cbc5a2847f00ba103466886688367175c055865b029e00ac35286c104b6025c123851b04da06cc31a8b71173e01746f641b3848e146c136838b0c6a12f40ed8b6907be2e4c5f58b9500ba143413982fa815700ac04b865b01561e5c4d040ab812e26840d9825b0ff600f404a85eb055e08dc2fb809704821b045bf803d012a17ac2fb85ef0bce0e2c0ca80aa8483146c1368683159d06ce34a809703661cbc02b814f012e00f4357816f02b22b7425e844f168a11fc1fc8c948367025c0d986a50d822dfa0d9c14f04b60e2c04b803d0482056457881b3099e0e8c321864d0bee17a405541b3889e06cc1c5845f097a04b41024241897a081410088e9159d041e1228241059500ae04b802b048e041c68384cf0db21fea083c39b04b6053c30287ce8057205432d825b00561fea03cc07902d205d458f4079960a05ac59f402b812e00f41c781070056341c04a8c11099e17bc20685e700f22682015c2a9009e025c01e814f068200ac2f2864507460e84267840d19190d064c5816b1351041e1548097007a0e6c0cc83410ace193411b82450bea17a46da80951316054c4c28573020e2f5a40ac65b04b61fec0278097073606341c58b1d055218142b3834d046e09042c58899102a26845bf80c5055e05845784815902a03ca44cc18d07160aa41a68d7d012e00f41a0864d0bd200ac44c84bd04020f7c1b6811891f30804474c3f91be51816123856681af339c3248bd50c0a104430680c119b606945e780d691cf01941ea83be8ff7025c3e747db8d4a025c0b28b168f9f097459b479780ae025c352866b162d1cbe39786c102de2cfa397caa502ea2b1a357c09704ba2a92352c097157d148e03283d50a450b6e6e583d881f312dc6f540ad85b6015c35b80ad044603e22eac449031e1752303c18d07160812262c11f18d10d8628684c481f303e41b086068d2b025c4d0468f896e320232dc09714f9175e04b8b8c847f069c6f34209867203ca015c03d005608dc6da40c38a6a108204bc03d018608fc130809718be313c13b865b0412134c13e83a30c9a17d404d816502a605a45538adf121e244469742098cb6025c0618c5f04da313c1308021007a08242eb8169013617cc2f786250c8e0e8c2678045048e3484080812b05c22ffa2ebc23f1669082632d80970186317c13b8275189e098411f8021007a010c1048169013617bc32383a3099e091c62e892f0399082648589091a3d025e1308695018618d43fd8261047e00f404b8169013617cc2f585ef0c4a17dc327864707460e8453d8b670a12082204bc03d14be2cb428480970d4a175c2f985eb0c4a17dc32782088cdb010c0428d170111196e13088f88c7330242bd8553043913a61b681d8847f09840618071008a091c13286950d4a)) (q (ReplayFast.packedGroup 6 0x14c62e46e780c60212305c7ef10060ecc3fa436b8b7e1f8219bc33713f5059e37389dd06d626f20a8c60b02ce274c4e1815113c505764e689fb02ba26f2389c5350849059e0b389c91375059e0b3815713711b9e3738aad02ca2c2a373c16b02e22a5a06dc03b01b51a1e0228c7701090b1e16388d6866f0cdc58544fd8d0e2bbc0ab816113c90d7e4e0878d1425036e0b88d8d19fa036a147c35f051d00c638986e7006113e627e84f8865b113c23e40d584ba0352064c3f90a0e032218bc7bf0f820c5c3e34315865a1f8c18a87de865b0cb418c87d68f131e245928b368f13167c2ce8b5c8e2328643bc8a0689fb13f427984ff101913f640584f5103d13e6410880f09ee208a277c25f13d1119623284ef09fa13e441a446588ca13cc27b883288cb20c427f888684eb119c232878880d301a413a80bc8bc716241e143b7876e178a253c3e906e6129a367c59b18cd16ee30083ea874f2eec68842218442341a0e0c4b7089207043888db90d9e16ec68c41db8892076a0e9c3a703a5233e2c685b687730e3c1dc48cd87a2264a461c03d18e22f7221cc3cd012d035e0ae80d685af1aa405b80670871085610a8ad105ae29023bcc2710ef11f9e1ca839307b11aee221810a8a7314fc29c845a8ceb12c42578b7a82030404313c49b03a901ee03d80b88c1f189c33a40ad8d1a147203ac0ad00e90f4e25d81c1178202ec1e987e718ad022e01a808b0d7513a62248bb1083a0e4c3578d190ab2161c2d544918ae62b4c0c2806d09d1092e0a9824b0bd63722135ccf30c1e09aa0d9cccb0366124243bc55b17f521d634181611bad1f9e29d845106e6128a1e9c4a1094a114c1b9423b844608ea194c329166e166c59843298b3a1f9a18dc329062e21d2184c30906460c6c43b4087808e0f4c032808684fb0f1c13e44138722104a41fc83d107d18160628d44881705a430241098212102a45cc3f11acd1a8e28686a30469073611a84e1039a1952452c58d07d9226640980d10175214e1e3802a818703146a280c290a306d435446b5889e014420e857317ee07dc35a484d8722328a40ec8cf119a32ca40dc53f0a56109240ccbe3070232d240ac3d118dd204620e80511bb916c61eb83fc819309846b9406d80da03241df810d0b611fee1de8db319b11f6e2cd80b481af00fc06b47298e5200aa3e7cc0901d51e5e1db85ea8ef306ac639876989c2141c1f885208e5f29bc1e38a7a868b0d1410d472996d20f1c5c6437386e616e238dc9f904c22d52383c53f17511b8601e8cd507491b76428884d09e6214a03bc077015a342236ccd290bf11b2e33d851e81eb371c03583c10d5202e408680f50b111b1e227818508fd08c611884888a9b12a41fe44598ed205ac69d8675000217d46bb42f988b20be2104c2090a99068e131816f184505260d181488d8301941e0829101091abe25b8c408bab0f5c6fb43ad883a1752037c01300de338c1d6457987ae379216ec6270cc9090e35483fd0932371a104c199018a0824569423d8b9a0b72105c29d1af608f208dc5790b0214ac15b84e68187108c0628c510122030c3578bef008a324c36080e702360b2c121820b043a00c42af83828d83108c0628bef19f22f5c21084051b99030e29380c28d5f150c29784208643204419086af10320c2440d46af86360c3c40e46a58956284a34cc04f0552087a081c101020602da34ac2730ffd188631085f886c309841b0437181720dc405b468382c2025219ec057067919fe2aa857a8c4f18543138c7a8cc301ac1e0465b80862f4a32cc89f034e1962302c2950c0a05d40af88df11fa2b4c4774659834a0a5414c889f114a06bc0a684551171194e12e836084b3091c12c4605829e05c40ac88fd0c0a23ba306c1890c0b113c38d427b84ba09ea292c5eb1b450be606282f90a49168e0a98447182a0fd404a800d19e1138e1308c2c898f10d429d8d6e896b133c28a44898992139a207c6590cc10dae0b389fa84fb09f45ee8001188e1a2a19bc15315c50cce271865485fb17ac327823485cb19442f68e0884ab106c02983b1099e136428a8c891afd08d602c8332839b1a7c365412587923592091c6c7190a00da08ec44302ae31f2085c05907e20daa05ac5a1167502065ef8ccf0e5101f62cd8c3c80bf01f449f8081011e017c085408185ca01f668e83d705fa048c05a8d21023a049402f84b501021dd412380451a3a023c1c9807d046a09d41058c3f09ca146c6dd40b5824602d448a8d21023a017c0408c9c8247017c091808f0215048e09180b504ce27e2091c05f011e042c0918093048e011469080b518be313c31a826d04ea09dc0808913160e07341658aa905c231640b28b4b1c12098464d85f3099e18945ff412380be023c091810b84aa042a091cd1d078a091c05a833718be313c136827504ee245458481cd155600ec0b28b551c1209840914337816a2d4a17ec0b5122d042e19b810a85cb02d45ab42558726011c617420d8d16145a0d9c6150cfd062e654866e824714342f985eb0c4a193c091410b808e0f5c085412384aa001c33440b5816a091c02181b30736099c62d88b7016a017c63186e10246327205ac267016a103c02f818b041a1fa469081ef016d083602f818b0eea33dc0d9839b071e3484040811d024a317c6278d9104da09d466482fd041a) (q (ReplayFast.packedGroup 6 0x1766270808a8b4f366c35f45a592fa0f2455a457d8bae299a1d3c3a71851152e1f88ca486cf1d342e6874a86cb0d9c1b280ba85a30b44066854b0656182208bc0fb022d15ee33c849282ef11242404135826a05dc30b86328a3b22942dc417982ee07040bc435f86be070428e453781a6033c37b450385ea27e2280c0470755112e281850088372ec45fb841b0895031e5d880c7196511362268587090514be1528c9c882b2f8c1c083b0838305640b88aeb0a5e05940ac8ad1038205bc0a7807b1306008447b8ad915c20f5c20a452f82b22bc2119c4eb180e08cc05c41c182ca0564568816f029e148429b88f514822bc40e08aed0a5e2bcc57a8ae515de155e28385458b6a0fd42a1c4e1066608d229bc14f02de056401d816515a2148429b8ae10a830084578453791ee23d456c8415078a12f41c583df11f22bca20ac41b00a62ca41d584d9082a322429b453d879200aa29bc3411bf514be25e806b107e205431f8775071a09fc10282e10a5e2b5c0108b368a5f0d3458085a5060514860ac817115d5147655c81611521076615c82b503b10a7e069829e8a07140c42485bf108d140e2e385c310a9140642c884b0b9a215a104c051083a082224ec3d50d8111ee6a88bf888e7156c21041738c922f54325869102e6168423783e10a29119621e859b1a0111462c38c54845b12746ef40bd845a06d400f80bc888b312c051801304fe02e2205c59b19d61b3a1b0c40b16462ce4222836114b9111659b840b1646099c4f6805f131a10e459a440b888a263459c805f08162972222c26713da00d422285eb198e2cda222cb390bee193c6708a5d166a08d459580f587a203d21b0c26713da0d8459b4417846a195c3008ce086c710341b1440b8c6a2cd459584e107f209c42868d391a950b5667085ff0d3e143413883f905aa14820c2c185089e15cc30281d886fb133c0b28c9a867b33040da817b06f90c7e27087f8818f031c02781990552105c079430788a20fb2160c37103a903fe07f812a81b7044406d42bd8a12097c63f429d878e025a07ac24301e90a665e482978a960c7c14e42118aae084214ac4750841096628683f10cc9082e28383f90cc9074608f8127848e0222056cbbb067901ee13382b30a5e15ec15e853d0b7202b412d82bf05820a54149807b12ae230412c8297112e0a2412e8b3704160d3c1a685450b5211e40cc812703a223aa03dc53d0a5e0c1c2d48307015a096c12c829705020a2414c860d015a096c105829505260d3423c8473033214f42a0850f00f5074608a82730f7501ee16082b3024e099c15e853d0b7202b4297853704c2231446488891152228c2be811500f6227c0e8865904e22022183c267015a096c14a8293052e0a241a78261060d0a5e2a0852f052e0a4c10b821900a61372105c38b04150c1e12f88aa85ab00e41e68ce10bf217ec32285e708f60e8a056c0ad12650a6629e85a6841b00d461c420b8a7a14bc14a8293069e0d340ca85a8815b099c49580ad041609fc31f893b0a0e017c1498299041a22c44498925006a10e44898265120e16746e282b1185a239448e8dbd0815083649d84e107e2082c13f80ad0172004c31f82850a0e017c04785410a7a316c381850f099e01ec21d82d508ca08d41e586510caa1a3434f85d90a3a147c2df85008417099c0568c2b1276141c02f808f0a8214f4297820b099e13741c980530f8e111411b82890a1e0fb421d8465060e083448f44658a0e224c106c39119460832183c307116208d427083cb0a050c1e2838295052600d428b810b0d2617d4704814f064235f448342d5929a2274492822587220fc4351420b815a0a4c39640ad815a09640568c2b199a0acc297857b057a14f42dc893b04fe0a1c10588db12ae251449184e104e221a443885c710d9082e105893b050a02b46158ccd0a5e14f402282650f82316c2d583d701120eac08282d5044a14f42a1827110390b5613888dc844b1674138860b11a5082e49d8507050a0a1c13f80ad1856333429e80710a5e0a4c02282650f82316c2d584cf07ae0eac28b868b17c219dc1058769124a241c2ce825705aa0892105c52f0a7a16ac159857b1212082c11242d5860e2182056c267127614f429782bd05660a5414985b90af6119402989330e06133c05682d5111a22743c6827f050e099444785ab0b3a09c44358861060e219a3c6c78d127502b6159852f0af60af429e85b9185624ec44f88bd119202b43c6c44505020a2413888371076171c41c40ad92760fe446482bd0a7a16e4297827f050a09942d588ab04e21674056887309ea20ba16ac4650e06133c49d82d5126511961338465128a2d5444b88c10dbb0f3401544659256099c49d850708ca32844568da111a11196297854109ba0acc2bd8c2b04ce224444484d300560f1423282850db91c0e029878d050a1c0a3ebc68b0cee1da23e3c3d10cc111ee2788db4815b141c290887110da1a5c2df80ac86271da469e869685ab312411ecbb31a55089629e852f052a0a4c42e886306260c44435847b102d082e14a82930fae0b54105886110ce21cc43783070a921f1a105c2d5052a0a4c11e886d10ca217c112830d0a96082a11ec2950526173411e8b3b061a216a3ebc82b105a08f441747c7844a082a3e0c04518b9196e14982990cb51efe2e386ec8f1b) (ReplayFast.packedGroup 6 0xc2c03d815916460e641c98397068221142b789190f4e13b43d6415982b20b4c23c4159805a06240a783e5013a052c1c9836f06560572067c60909ea086c0ef8189029e02743b0830b00f60564067836707260e5c23982aa819f06240a783990726006c1cb802d019e11d41a0875701e61e2c06988e282b306240a78393003600b42d680cf08ea1d5c079878b01a62a7a04ec189029e086c3048393003600b404e81df03f613d42c58339108603cc23c878b0eae034c18e821f02b22a7a0fdc609043602740ef8189029e006c01687730ef616fc3bb858b0672210c3a880f30a920c442d686ad060a07ea0efc4d71905027610d860907320e5c60282a103be027438487730e5a1dda04ec189029e0f941c9801b005a0ce42ad80f308fe16b419d809d02ba151c0b341df8312053c0a38bac82f31d740a783e507260e5c099828f15ae2b8c31983510906185c0bc81df0d021be2156c399072e0bfc1568c04828f0f94016814b0936051a27ac7490b9a171c3db44e58ac2120a1b7c14f0f050d1e10d86090526157437b877b0b8a1dac0168189029e0f9419c814b0726057425e850286570ce40c4814f043618241c9801b06de16b41a3832b013a1c6c2e3873a86df1b5c149855d0dee00b40a783e502960e4c00d85c709ae1d8c23a830b01da0cac56b84e506de1cc2195c2930aba1bdc1c9801b068e027438d8746853f06240a7821b0c12006c016829f01e6156c16984750656135c214c56d0b0a01ec1c1432b87261dac2e28915122e1b043bd42d38312053c00d802d01e6156c1c9839708410a7e0c4821b07260e5c23c875105a6152418885ad060a15dc35582cf053e10a43b343118c12086c0c4807b029e0e4c27a877b0b8a1dac23a876701a6056454f831106561d7227ac5850ada053c1f2839907260e5c01683410706156c3b3847f01a62ebc54f814706220bfc3ae44798c120e4c1cb85c70f3e06240a78393003611e42d684f50476187404f81668c3b06240a783e5005a13040a58547054113d60c4814f0726006c1268393155e16b40c4814f07ca006c016814b05ee0cec04e8167137a151c1308d850e8d13061c9814f0036093223cc189029e18241f2839308fe11e42608a9f06f20c741858a970eb61d3c25c82a08983053c1f28393005a08ec5d7814705fe1304272874f01a61d7a272c30b0e99130638f80d30e4d11e61cc839702b208ec2b6807b068108ee3c880d30eb505661cc8393072e238c3c640cf8c12062410d8773047611d43c5814f07ca0e641c98397005a0a4c19c814b0ec20c2c23c81590dfe033c4718341153d05662ae8293029e0e641c983971a460d0402588f111c605644574479829e006c016847901d90ce62ae858b067216aa23cc23b029e0f941c9802d02961d84185836715ae04cc395836f83ee2bfc3f4815313d10d9e1c9801b068e027434242ab829e006c01680f30555087e2d68189029e00bc00d802d0b521ab42ae80f305560cec10f42ab8726053c1f2801b005a052c126c09f02b908ee0a783e50726006c01684d70f3215b42c2807b0706156c2ae847f01e61e2c3ab84630427034c556418988f21b341a582ab0d8a086c304839907261ccc26e85290ab21c2426087570f621d24166829709ca0dcc316867906ce187411d869304261d0412687610d660dbc0c48302847708ec1fd84f489830e4c3048733073213742ac84c08e6711e4017801b043e0a1410e4479869611e4366c02f00361ecc6ea855387320e4c2a984dc88f30aac36286090dda1734378860908f20d242ae879b09ad1a1638d874089af135c3d185c70f31135e2e885c90f6913061a5847b8b9a1bc20fdc76d073200bc00d83950ea208740fd86b10c5a1dbc34284ed0982135a155c2ab0697086c36b42ab8d8a0e4c304834b0f12099415544338e6618221a2c397072a10ca155c3930c121e24017801b08f60aac1a2447b805e006c23d8be51812087a23dc6090b9a0e4c3a08b550b36098413389fa86971b1437885ad06960e4c23d871b0d9911ee2d6834b08f51c662aa84208e2b18241f2839300360e5c01687190906173438a8e03181215543b2479f8ab6109a3c6c8e106811e0e00d809e8eeb161430d421b8eea00bc00d828705120aac10d449b89360a823bac39300360a1c05084ef0d9913961cc839509c913be500826109dd0aae1cc8393005e006c26e82ab042d0576290815c8ecb03ac21344298ab610a23a6c13315ad1d2e3a587b70b921e723a5c5cf0b861e8a384c7090f6217443ce42958ab60a523a4c7b50b861ec239bc37518011cd630487770ee616fc2e5877b10261daa399c5cd0dd91cb62e5876a8e1317342e787988e071bfc2e686f8892f0e641ca876f0d621cca219c49708651bde2b686c18b0a0e0a14bc2cd052d13d627a84f70f051a8e1b387488d271a4c39b46798cf21eaa349c7330b9a1cd233cc7a90b9a1dba32cc7650f0617343c2446d978611b2304cb9507262d643068609072a1f6404b465587e60174324c1af1a1918261ca8b6d0c1a182432483c71721002e179800a8c93017c015460d84ce287223dc01b01410cae1f2802d0e120cac23d87768ac31584213460b8036008c6ff460987262d6218cc7090eba0c643bb45ff84e236da074c47d01d212022fdc05d0cf91486290879f155911c620884710d7d))))) (q (q (q (ReplayFast.packedGroup 6 0x161a0fdc01b1b0507e600d83ec83d3058456841358ca2191409a41e184e214342a541df8d1a12d20b1c41108d503f6007816281f705ec16c40f7845618aa043c8e7199a1594099829117da021a04ec443187501be01d81c1013500c61e883bf00de0ef2017c3cb1ac900b60b5864880472c5c08a8abe8037006c01780fd005e00b4011809c805f07a400d402d87f6006a011c0f703f218243df80310ab2077a00dc031003615440f08608803700bc016801b00460eec07d86d70dda174430441e183c21b920fcc0fb0dad078607d86d7006217240efc4290de903ee018807b01f6156c37b86f503be078437241e980620e4c1cb829483c300c41c98397052a03ee36f8031022e1bd40188399072603ec2ac84dc81f710340ef86e501f6027207ec0fd0139077e30480310b8a07e437641a198ae0434251418987d2307a0bcc65b0989059e1cb830682bb0e4412c415987ae23320a5c3230635051e22486ae819b00ec0664135807a0e8a099c3d70a0104ae204822c822f0da46004101807633fa066c2631bd1027e1c88c1280631bc4304809f006200bc00d8023005a1bb42e583ba80630fec01882890db6033404e40fd8aa603ee1fd80f78dd21b6c1ce86de813f027c01840d383622b42018c0310dad033e24c81d4819b006c0118395010a197a04fc2e7005e006c0bc4031813a18241bb80310b66170c0a584f507f6027c2a987850f1e0e743d2403180621bc204fc39300360e5c0168e030aaa19fc06682e30ec900c621986090b9e00c43d9809f0aa61e5204fc4cf005e006c6ea4031813e10cc04e8393005e006c1cb8023005a0fec06787150e16154c018839d0e321c3a067c43307f61b6c066809d0dbe0e742a986e8819b0e4c1cb84770e31027e30485cd003600b40a78325013e032c067870909ea051c06680eb0dfe33e407682ad03d21d841ab80d310261caa069c393072e04cc09a845d084103360a78609019e1c2427a814701960c942e680cd0e560784069835b01ce1d5c166820704a1034e0f080cb064a053c00d802d01e61e2c15684670ec20d5c0998134819f053c00d802d019e380c60480f2819f053c00d802d0f9d03361ba81f70201027e0a786090b9a0ddc04e83e5072a033407e8709013e120c3c5846715662b141e383fb0cb1027e30485cd013e034c067875681a7053c304870909ea051c1bb83250b9a0e641c98397072a0a3416682510c5203ec38181050f26109c2b4852906e61a8c1ac80d30d261ac4174867901ee089c2f040fb8c12173438484f507260e5c0f484270ac61e4c07d82d081fb03f40668c09029e059c04f809d072a04ac08b8159138a01042d24159878e0f344df804112ed03f60668c09029e059c04f809d072a03f45598ac5078e045c095c60b0fcd045e19286090b9e1e043a9877d0f0e2f9c1668251068a1bec317877f03d2177408b40fd829e02741ca827508ce05843c883fb028e1df454783c7152903360668c090865033e0a783e507260e5c27240cd864a053c30485cd06ee0f941cc8393072e0e5406784810906059c27a8757028e0a3416680cd0e0604143c984270ad214a41b986a306b2034c34986b105d219e4113829901ef03dc07e812b03ee1caa069c3590ad20b341468223052e18a416785e10c7a03dc07e837b0e5607741ba8626819f1824017801b01a6027c0ef80ce81a717341c9875701a6108c3c540cf8a6e1d5406686fc813f0e4c211409d8c120e4c0c4814f013a0564067815d013e059c5aa81a10f6e166c55684230475068604e8609013e0d2c2a98189019e170c1ae87590f4a0b3418e81fb0e0207a406681a1040f0b3c31e837a83f70274017801b03bf0bb40bcc7b30c71052e3a5877b0eee17043b5409f82f202742a8815d0ad606240a783e507320e4c00d8397005a081c04f82b307060d042c5814b02b7077c0e089e902b627320efca9f151a057c4de4179813a15440ae8189029e0f9c1c9801b0b5a16a4635824c82bb033c04e8189029e006c016815c82b3033c04e8189029e006c016815902bb03cc70180ea82b3086c0ae81590ea21ddc04e8189029e18241cc8393072e059c3c48351180a15543b384670425057604e8189029e0f942a885850dee16a4159820682b302740c4814f07ca0e4c00d802d019e0564701848301e605740c4814f0036033c016809d02b2380c07983e509060e4c3ac878f01a62ab4231879d028e13020acc1590312053c04e80cf003600b40758167072605760ae8b5482cf0f941c9839709061554213415d83120c94067814f04360e4c592861d06aa09a40b341598312053c067801b005a03ac10d83930e021d640f480cd063a2a7c54b83510542151c38e84c0819f302404ec6ed013a033c0ae815908f20a4c2ae86f682bb027423d8608813b00b40c4814f07ca02740a5821b0c120e4c0ae877706322d542cc859b02f21cd4392415d84361dcc067807b0dee15642ae876d053e13ec276849682b3033c0c4814f0726006c016832b01e6156c48a86f6819f00b40c4814f07ca02740a5821b0c120e4c06787730ef616fc3bb815903f6077c169815c83bf086c06781fb0ea21dcc304877b0b7e1ddc0ef8189029e006c016847501e60c420fdc6090436033c0ac87730ef616fc3bb832b068d05661b78188819f18240c4809d072613d406785c70ec6) (ReplayFast.packedGroup 6 0x2a621abc9870b3a2602069c38b031a034a045c2af011617cc2788c788017069400543559862300a1a8c50904c230e21a6c50904c2166c61c406380c60812187c18d061d0d2e2cd851485270fdc4cc829316e50ce65ba845916e50c9e206813281e32f9c1c080f086471a3c43b8082859312dc22484371b71014e1038052828f10740a3423d9036350a0b4c169006104c640d813082d30f4421882c88193024c0b58336813308f404c400382d2098c2ce8c2c80030fe413880c904c2000c000832284a709c406482610006094c6fe43158aca0f5c02380f7026602a43e887ed007102a605480890fa6380c27987d4859332cc59442bb84a22f5c16482bb025d0b3633684570c09069e0ab81a70316303a0dccd630bf235a20c8c1b904b1012e0c8804a8033162c2d4855b0ab20062162c05d11710ade1c4831480a7014c166400b82be002a01bcbe7006d00761e8801c84230adc108427d878a37920ecc2070b5107461c08be3064d06e602983d100623774594843109b610920bbc3d703a104260dc84551b3a042425140d38c0e0804031c111034a00d46ba4045834a15cc069403798120e04077401b8036284a00ec3c10ff6004c6ee401b803626dc0ec801d12be286401b8a1507d617e43228259142e2f7c4fc403792be015c1fc8a1702ee27e403180450bca17e401b82c70d72270465e89d084b30f4459480530062377426c8403086a0b142738db2808b134c3468645008a30f20ecc01d03b2257c50b8a19140e02046a089f90d3a27020ecc3c50e22285a07fcd370ed101161cf859707fd00764db86351432281c50b801d13f210043bc401d8c6a281c50b84e1048e01140ee83d7165231842bc84b301122f2c61f8a15003a06bc07f82b503b228742de85b5104d05de1e88de4821316440844083896e05da032c04311ce333403283d5085e020c6f287071755084e25b868f042605da0ffc95f13f20f2450341ab83fe12820c1c4bd1bf61cdc08b820081530f1411b84ff09ee022470188008037099c00d40398aca0f5c61f87ea8037284c00d826713c1006e636801b0071018e4fc83cd12bd006e05489b700c6063c1fc895f142e006c40889f9143205e626982588037285c031895f031e12f46cb8a071432160404089f9031e12f420e83ad17620c1c03f801b0566186c1c5827303c22842031c4bd098606ac0bc88b28073018c50b80a9136e0fe40c1881512be27e450c803909a6065412c4183869a281a031ca17048e130c0c183c50966380403184eb140e13846f788008307130c13e8a0713f2130c0c1427d898615941eb8c3f0fd613845034259871e141c5ef864b0c861a442ed8c3d0876381a0ccc5d5010d00e650c803909a60e8c3258691187a06644f641ff8e6e127a0d5c18f069505e60c784bd032e1b540ff81ab117e05e20ffc8a102f106ae25e818f023e07fc0d281ab0cae18042ff4241897a16c20c1c401030609f4120876904da09643bc83388483134c120434d94321de44db434b82f21b520c1cb171432187c5bf41638822058a061c18301850d1e25c8d6c8333167450e40c78332031a1a2cdfd0d4e000c66f40e380a2038c1d54341888e260a098c131084a143c20281f885ef11540fc40fb85ee03ea19dc2770ee10ce612f89b4843f142410f4225887a0892195c9c1067e2742192c1950bbd0c8e31080ae863b070464d431b8aea27b218cc27117350c5e20e86c6843f055c221825f043d003e0b08443001d0bce3458c0284570e44221850707c6184404f86970ca2138445c83b50a3e001421685b304550b761c5817e845f1174117817112e5003e286825d05e6003c16e409d834e0272185c59306150c561a682e104090c461318bd88033006434c430f84ca32ba10fc21f05e6183a07ec25f01f90bde17b8118861716540fc4163818200fc221815702c61afc36881e517f9030e15480c2829311540a443099aaa17ac7044307883a346a182cde10d7d0bfe2d682f90b510a3e269828e82ff06e40bf820085d318046db42e79b9e17ac36142d987ee0a4e01a829285af149c38942d39a5a0b5a168c231078503de31580f70dcd04b6176812c859f00d46ed42cd8b5e15fc26d83b08017097400542c787f234d2160c447035215ea15fc3b90a490ace46785b70b1e07e2156c6cb091d0aae0b48bd0815b02b4624429f8b3e0a7a150c3f10a85084615f82c5058d074e6ec83d281bf157c0e94017802e037c108429f82ea334a14cc87f10fa171c3f8429782be05bc547426f8fba0dac3ef40e988fa03a41374039807200fc01e8958852b2fc437742738fca09cc34a85d1100d052e18a831681e7115c6e540c5818a21040a58879061e21ea062c37706122102061c0c5009e030c079429380ae00b2148c2c1016d058e35f867102c50a3e20885a6851b12ac21e87ae851330741014275888e09d2069c1af01a509d617983dc84a30244062807b00a6099415482510a1613646c3426982c2260a12cc2470a35094617c84190e2d044e20e82090225031e20e801b018d0936048844f03f1005e00b8dc2845b08b453b423b9346017c53f422d80be266a115cdab034a1292113c5eb1b19078627081e08447355432141098212053210fc5a118a5078602e81e08037006c226421b80361472109c01b08a103fe00d80fe81bb006c06e42078036)) (q (ReplayFast.packedGroup 6 0x6bc03180450ae61502031c03906b1014e012805300720b5455e4053804a014c1b0806307f204f40a780a50a7a00ac1e2800103ca2da4036818480c70fe425e8021028a034a029c653004b268c0128b57071e2e2402b805315e61b4c2848b9280a7268c0128b5700a62e2401c8ac10ae606940f680ac80a72e241fb803500ae0604016c0fb163100964d18025127624fc5c48039158200d45c9802d15e60b9c43a8b39018e2e02016c039158200b401dc113170100b601c8ac100ae2e241fb8035005a2c640bd845d1726009449f82511672014c2d08622807300ec0b2803907ee06bc09e80a88073024404e803900c6022c02b803b0cd60f141e680d8811700e401d808b169e2d5c1298b54811702ac01d85ef0bce0494045406380c62d5a055cc29007500e60558259007102ae01c83d11bca02aa031c063007502ae01c80cb032102a6048809d8162268a048c6350071018604880f28077018401d808580022c5a01dc061163100e6030803b1632018401d8b150072105c042403980c200ec4c480390aca00ec0308b0d16122c6458a83c703c100e601d8061099e021402e8b1900722c2458a867d078e04d201ccb1907ae04cc02380f7162a138401c82470151021601d8061161900ee03080cb015600ec057809d00aa01740ac8b65132606bc2b2804701ee02146138b6705d61f243e584f30f9902761d3809d0076036e0008b86807700ec13e80da82df2e346a08b6881b7374c055803b0af20274058c001134100ee055803b015e2df44cd83d71c02091c18a40af813a0fe402b80b10db202ba058c271013900ee04e803b0346027201dc03b0161027601d816f013a036c1f9805d03032e040168b8881b702740b780db015502760b780ab16d6032c04e802505ee06044d1823d026506060db8d6482df05bc0c08449096e2dac4d1836f036f0f2c5c7418182de05940c08b7513320fdc0d7813c830301741d38b8882df02ac0b2803b0af22e2432a8b6a815702ac5ab80ab02de06dc01d8180836f00ec687805d15c2113c1d38b51096e0da46f2418181622d3a0b7c0ab168d018e138806281b72dd419c8327052502765c0809d15e502c66c08d76815702ac61485eb0c9e02c402e83a701b619f41e381db171104961e682fa816302ac61485eb0bee02945b5812501622d92092c27d0055036e2eb83c501b337945c240ab815602944298c290bd617dc5df8319014a00ac1e280ab10a630a42f585f7024a10442c184cf01b6352c4d740ab96d6029401583c502de10442c184cf01b630a42f7860301b2191c2f585f70bea059401d8ce1071e265c44a820b0156134426a843f0882103a06dc4b3048e3454044829b01b505be5b8800116e502c613880b081570e8437084d3079d018e1fc86d90d6d018603080ab00c605bc0b88d8d0be22f540c08b970d9e37dc5c44181800201820b7c001170101860558b7f00c236342f585f719c22e4a0a2c3cd171904065c380f980422d42055cc6f00c7018c045cb8d00022e3a031c3fb01f20f14030803b00c602ac08083d106c2022c0a285d916c5051615885d916d1022e5c08b9316d616846c6826301150406080803b16ae2d545a782b106c102ae0318101078a0184055814507f22d3c6c682af0bd608dc2fb8da8828b04045ab40ab80c60f141e880ab17022e4c1ae8b96815706dc0304063878a01840a78171038205bc1b0838b00c602ac1fc83f7173103e603080f9029e07040b78361078a0e2c03183470c3103e60a2810116ae0f14030803b07a22dac1f980950bd617b407c8461171206041358af2828b0f14030814507a206de2ec81a380022da20a2c101026300045aa4101878a0294015406180c207f44d18b5707ae092a030c1fd00c226845aa83d7026101860a281fd00c2264417981590ef2267a030c06107aa0f5c0d140618a0e01845ac826102022d3c26181a3968e1de45a9414583fa0f14194824b026201845ac80cd06c20514267824704ca1a1a0a2c131049601845ac80cd06c20e2c283826104e2326c080851703822d3c34583470cee1b8c5a840618a0e01ec06585650266011c267855f0482109416b840700c205140d18360828b051418e413184962d540cc8b690baa2e1c0658271026207041808af0826324dc03d804700c204c425e8181036d04c604881330aca157c098424b972601ec49f8b570aca011c2678061049612f464d814f036e070216cc26105b1092e0cc8b6b0baa2e2401d8b8102e210f41254329878a0bce63782f286231a3467d42f39336268c4d0850706b626920fec1fd004226820fec021014a2e34429863516d103ee0108b9280d306d4034833d02f60e2c07d81fc825701ac6ec863f0d5214e409585e2816b0ca405a8b8280e710f403942d98a12355a125c39107e60c220c3c187008108e60a9813c83cf2c5c4d08b8705b22dfa0f2cb17170e092c57841ad87ee16ec1b940739aaa166c179405b9af217c45ea85ef0bce17ac2fb85f30c6e05ac01a805704c6168461a83db07c204f40d6805b062211bc0f381e5066201cc2a78238866f31f41f0834a83d30fcc02e8d028193024c19b80c903d10dd60b581e885ff156417f4373871e32ea1b3ccab06cd0dbe1db82fa80c7018c100436b84ce28521b4c3c50f2e30a21b3c68b06950d76284835b84c204021accabf0042) (q (ReplayFast.packedGroup 6 0xb6a0dbc2611866300a0d9c7ff07f61fc20d8c14f06ea31341174007887a213400341af806a042c15880d8835b070418441a784ca0d820d1c8cb117622cc45f8557111505ee4f9895b166e27d44f5808113d105a61e6809c811b023404780fa82c705a40b1817a83430e040de8d188323023c0fd4001800208ea0c4c0010af90616000872e83030004520417b800229220bbc00112dd05d6000897082e70004539416f800229a20b6c00114ad05a60008a3a82cf000451b415d800228f20a4c001147d05160008a46827f00044b3413d8002290a09ac00111b104c60008a32824f00044b44125800229ba08fc00114b103fe0008a5081fb000452640fb800226da079c001148903ae0008a3481cf000454440db800229fa06cc00114b5034e0008a5e8197000452540c78002298a061c00114d902ce0008a6a8163000453840af8002294a056c00114c902ae0008a608153000452740a5800229d204ec00114f50246000896c8117000454240858002295203ec001150d01e6000896a805316540144077803e004c0754075800229e2036c00114f901760008a8080af0004116401b800229da002c05703f1000613380050002029400d8a1a80af062402b849e80b714ec22980570342127a02bc4530b1a07e2029c53f0a1e059a021cabf172605bc4d0400584ce0012016c4ab036500260048bf317bd00762ed865d0d7a1a5c02140078cde1a2c03e836308c90016000801d13c2001450a81af087a286c50c850700da281c12c863513f206b44af4005800200744f08a1b07f222dc50c88b508ba001c4fc8a1704e2014c4af86b7000a00b42fc89d1140e1a340c88169057a0be44f640538002286c1388a19000e27e450b8565099e18d450e8a070fae01f2003c001003a278402989c100ae1034003816d02ae27b438b89d0800f000450e800100a6270402b840d071e00744f08a1b07f22864283803913a21c5c0034039888634fc08e40078002286c1388a190b3600744f083f90a0e11744f6831b06f2097c07e868b007227442fb8be105e2354c0a480070165015e000801d13c2286c50c8a1d0b36015c6a686730d22002450b40578002014c4e08a1b1432141c00e89e107f2287425881a713a20e3c2cd846908760e6c45b88b508ba053c0b68c170c0a27b40e3826505522f5c061810704321a2417f813e80a7000450b80011436286428384d3060a166c50e401d8002286c1fc8a190a0e00744fc838f00ae12ec50b84d300a6176c221832b13a2104435f817305ba27b2029c001143200744fc8a1709a6014c50d40578002285450b80011436286428383f9003a27e41c7843d0cba1944655864317be134c2fd895f0d7e281c29189c0803b000450d8a190a0e00744af85d5010e159450a8a07099e0dfc029c68b00fa287200ec0011432286c0298a15087a00741fe83d1142e00c60858a06803b000450a8a1b07f2141c2548a1d0b6a285c2ab8a070062007421684df0559014e6fb84bb00ae000450d8a19078a0f4450b8a071172110c08489d0808f141c37140438a3e13b42e9400d98621442004c4d318790016002800907f20034002c4430a0e0fe40dc820b000a185411f400d801a17f201cc32f04ad00b613880ff1a95000602180a5008e26840008b55004b05140154001808e010c4d080570002009425b8039157e00b434e83ad10220c5c1e28b1716d22bc45c68c0d058d0006016800100b6010c01281dd005a0fe401c805d006a011c4988abf126a0cfc57886830bda014c1e28df680bb00b40218025007225e44d0833f0042260c4c884431bee0f140ac82c5133d016e021802d016200b402d800180022dfa02dc02d010a00b46b58d78808f0004016c02d16d600e45608047006a02945c78b930dba2e5c5ab881100770d345c0402d808e0294016853d16ad00b60168047006a2e4c6878af3171e010c49e80391582011c01681dd05760d8402d803a808f010c4d1402d8086268c49c8043004a00e401a802d158224f458c8b57067e12ec1d68af317021a0c2f683fd078a0f4402983f316d5010e021804716322e4c130850900ba2d5c5de85f30d22145c2698b8e80bb010c01c8ac10aca31842678b81178a37f2023c04300722b040528523171e2dac1c88b9310a614245ab856518c217542678b8117120d9c5cb404387f2011c02182710a1a017403a856502660f5c63084cf093a30fc12380891796038c70180e7042e096c132836100f213e403b817516c501e658a834516f901de27c831300f101d603a813080bb1434138804700ea047c291807716a62d1c02e84e10a960f14093407782ee011a022cd490089011e01c80751556011c2b2849d07ae04cc1238089157a380c18a40758c6a0004052872880db09c4174815c80c709e404b4053806a015c01c85e50bf201da022c43d0c61009602280b10049011601280db004a0114029803500ae0fe401c806d02621a7440883c5000224c449a8b8d16d208d430984e100c501b601280450262009412c800116fe2e341128b6880c707a432b81af0bd2180403a405380722aac01c8abb157e141c12c8abd15620f2c08584e1054212340f44045814a00ac1e6804500422e32022c025008a00040f34045873600941fc8039014a011455d81010a7a00ac5898b65078a124457682150471011602981a50362) (ReplayFast.packedGroup 6 0x3ac06380db00da104413380fb02e200f201fc0750056006c02b803f0032021c01380a902620064099840d0959015e01f80570032066409240578056006a01fc3910056006c06d80eb00da099c07d8cbf044d00ae015809f04b200fc07f80570002036c04e81251a8203aa02bc03f01fe03ac015826701f605942b284cf193601b201fc02b048200ac5fa80fb102a12f404f80db007e05cc02b8079014a06541c5820101ca09ca02bc02b17ea03ec40a84bd00f206541c583df1b3e04b201fc4bd013e00fc1c0858117ce1c846828288807f00ac5fa80fb013e017425e803f04e60e2c143805704de0984036405783ba000406d8bf501f600d42cb809d00da141c2ab8c3904c6020a01fc667052a0aca015c0c70056099c07d805700d900ae07580c70056000401f826701f6059404a85ef0c8e01b45ef809c8057009c063802b0c6a061204fc0630af2031c00a80ff004e03ac13e81651a0e024604e84d300d9018e013806300da12dc2248c45013a005406d8001012201ec07f809f024a20441e880eb06fa2ca204fc507046a0f2c6b2865101d61a3420e8254812302740008439018d018e00d801980c601b4000826701f6036c0488439013e02b400c80af02d602c200cc439015a00d41588b3308ba00640b38171016300d412c80b105ca08d204fc015013e03fa055c261036d027e000809104ce03ec0368439018e036c000809104ce03ec01a8d770bd6193c11a85f117aa17cc348816b00da04941e8805d1652133c19b4091811601b413380fb04c2036c036859b0a0e0004133820d01f5020e59980150195018e06d806d04ce03ec0008063087a121c12c809d02160492031c063018d00660c6838b04ca0aa409b80191b2501e606c8131019a0292031c3f50a0e0dcc2fa8d7900af008407f4055879a00d46bb816b044100f621e83f50a0e0e3c01e8373197e0cd42fa86430136144c1d2404986da050c0ea40338a5204ea014c3d1048500064d08049010600cc4d58079005200044d7805701ea26c40318990806701e4014800104c2015c04180f5132200840198989135a05ac461403380f200a400080f51322134c1c78057087a00cc1fa82d8806700a402b80331366166c1aa86ce806701e403d816b04d205c44c4889b00d225fa000c001010626744c9899f0052015c21e809f0d2e0fd428384e10a3e16d44d2402984ce257c03c805500021424141827f01060344136826101220ff41e28097132203d401480ab134a112c2cb8c030d1619dc0238769132900a660481bd0702105440c848508fa0cb40098033029e10ec01480b7185a0d3c06281a506ae1a844ba409180f201540008283050209fc04183fb01220984068826d015626944ce85b51052215c27f884e815709844d889ab008e112c188869681232f8c1c0811b0752198404840558002020c4ce89a5133e015403c863f1325015602a8989095e16d404180790c7e023c1598233009202e4009829d09c200944c883fb0d3a0eac4bc847702ca209202ac0790106099c05e863f017231bc02a83c50002141c055896112ca258c4ae83f50b6a138419986688157020c6378021132226744cf834102b1028e2da83f5011e01ac354863f034a09b40dc867b008d020e04180788123016c4c840838092005404182611322078404b83c51bca015c0d881b71366230c4d8408d86160c0a041c0f5011e01344d0805704ce257c4d2801503620432006c261001a047203fc3f10071016e32f8096809b12dc02d404b811e07e2024c26712bd00962da81ce801700f404d80d50be617ac1368625176e002c05d4015897600540e9802507fa0f1402485d507a202440bb817504ce049c08480fb07e208ac09f4049804a074c0258049004d012e0e980270976366408483fd078a00540e9802b031201b405980ab02920fc4115404982ee00844c8402583a60094013c26701f5009601384bb002a074c01a802507fa0f44084804901b6110c0368035035e0ac4069404981e60514158815c804b074c012402783a6012c07d8049004b0094013404983a601b425d83fd07a2074c02580fb006a00541c5817f0302110c0b080490b36036c28384e28093022c073810b014900960108024804f074c063401583a6006c0e984490972005404680fb075e064c240855b0146312c0248213009a0d0c10081c304362fec24f401583ca037400a8261022d005625c8de50342079401080dd0892074c142828703ae020c0d5801500fe060c082842b102a030a00ac027002a06540f780e11b721dd410e4083804e00540418d19032a063c07080df0439075e14384b9034203740e9820303ae1d0c02e41d78e6e10ac02e4117897206840e9873f0e7a01742e885c503ae1ce408b874481bb12e46fb80dd021f0f4402d40dd897237dc224800503f207a4287852b099a079c2d58195064a043c19180dd0c0d07a6294820703cf020c68c818f17f5078601e80351321016e224800500b6014c0f041e583a601b20f0cc5705920b0c2dc41db832a0ada0acc3c5134622e40ac41b78a12322a086c59b036d033e5ed8b1a814f01ac3548dc706e2043406740778712063408c82a50ae20814077807717de02e442180a6839f1384441401d8b6a141c1fa845d087a12ac2cd87a1110a00743208880838f073c46a41b98926125421d842d05a2)))) (q (q (ReplayFast.packedGroup 6 0x71c5e0807b0006017c0008031114e273c4ec83cb046a13842838651192e041c346826d008a2c9c64c40319436110c018800080f3001c001805f0002276c5188a2f144a1aec5084075800e099c001805f000201e4284807d010201d404189db1462111c0854083800e0fbc1c882670006017c000855713b2279c01c8a228103001c03d8211000601ac354863f06e20a4403686eb00e22e9a03ec0070006017c00089d5171628a450f84430b36042c0048a0b01ea27f203cca2713ca28b451789d7144213f428383f50352062c3674075939e277c5048a0f0352055c28383f5195219bc3678a1080e7143c0254071800e16242648539009501b615c8ca680d3001c141863e80c7001c02f800100c601a421c8a2301022822034c069169101264ff89fd00922812034cb5b0aae2d7a019c03314090116143804480c7001c02f800116c22e7421c8a2480c3001c05b80bb002609fc050404993ee155c5014045800e084414182df18ea02e2019ca11010228c200ec3f5071e32b200dc00716ca03d45a8809706d5000e003805f000201ec001801d03ba06d44288033017609b400d8b95172e2db401fc50707961c3200dc00703ba00cc428817d0036017c000806300d200945bd8b87142a0d7455d4025804a2e4c0e68b68804b00941c883ef0aae2e040398a1a804b2d8c503835d1561007600380190006006c022801d00d61aa431f828304fe018421a83c30b1208c4295804b03b20504024835302960d8200ec0070036000c02f8001003a2e2c5c88b95172e2e0c5b6843d02150076003821109d6006c00184bf003a2c4c5c48b8516ca19d418f401d8036000c25f803f0b7a007458a8b8f0cea159a00ec007042213ac00d8003097e00fc2de801d162e2e4c5b4867500490076003801b05a608442758003097e00fc2de805f000201b45b58b6300ae0072036c007008a084403d803f00be000400d80630596000c25f85bd0aae2e04255859b0ffa16b40de838704e5018e49789371236249c2ab893e80c3001c41e807b0a5a14ec29f850f00c1014e003806b098e0f0a001c00704220934244850504ce08a401f801b0b7a017c0008053000600bc0328063142a2e1421c8b5080cb001c02f8001171e286c21c8b5680c7001c02f8065162a285c5a984af00c6016a032c00700be00042ab806d087227840328a0680db001c02f8b09168e0196257806381461982017cb8d170e2c5c5c98b550b6a12bc1e681b28007001c00d8267049a1414108848900a6017c00080f500062e345c38b930a8a2da2001c007003603d4169822904ce093428282110912014c01f85bd00be0004001805716262d945c283cb09c235043f58abb07f60c5a001c00700be00045c78a1b16d62c6401a802f00062b04104836080bb155c5034057800e16d407a8057162a2d9c25787f7100a0ecc0d94057800e16d407a8557161a12bc40281b309e607444034053800e017c0008b8b17222e545cb8a1d08722d6407a82d316da1384150810b09161fca028ca1b012e2d5a022c00700ce071405b404187ea0114633403f800e09dc0e480ba807b00d42364033971a2df403d8b15171e001c00d805f000205f44288a17125e2d9c5c2803500d20e441f8843d00ae2af2015c007006a0f145b3839100b20fc40078b15002a2e1413d8b7d04522bbc223815f06122e32007c25d006a0aac09185eb157a2edc0078b8504f605545be811315dd003e00c801b15de13a40078b7c8053006c00a80710252099c014802b02a21ee40198022805312dc0144033802a01c40948267003600f401f8de5006500fe00a80710252099c00d803d07f600a4019c02b02a21ee408a80cf16220d744f040298032001c03d82671782071c108801b002a11240c8804d034231140028033005218fc165832317f60a0c140819b1a320d24177403d807a099c4e0403d957a2afc003805f000200d400a801b05ea10e404a8aab0bd603d43278ab1046a2b02015c01500360672013c00700be344a00fcd7916fd006e0038027039602ec00380190396115400f814d00ce01ac025830b0036315c25340278492001a00dc0190a76014a005c00704ba002a00cc08f000f001c015801b0032065c07d401980560064003801b18c201b4031802701fe00ac6308001006a2044092839100ea0fbc089818102a6111c18440278056027463080011022049402c869d078a005435a8075030206fc06d4019800e006c03680c7003203ec013802b012e01940c24027800e01b4063801901f600040b480968033006c0cb802a800f009c036809d0032036c31a8125053a031c1eb803d002a01d4003805c807b03fc0b58565005601441eb849d01ee04cc20f854d00f6091c26c807901121b2407184cb09f204d406982cd043e04f2015c02b003600f4031808301d600f4042803f008201f42cd806c807f00fc0b7404180821afc32685f500da00f400a80870b361f6c0b181871b1203ea043c16d0b36047a042c041002a021c042816d01fa0a3c26983e10609021e0438091018d01f6045807d09a6030a043c041010e12c4045807d01860c141f0828e810f010423880c6810703ac03680410aca133c099840d007a005402e80ff0b36353433986910a12145203cc20f179501060a78171008203ea02bc171061100fe2cd80c2807b00ac00d8075007e) (ReplayFast.packedGroup 6 0x2d3c5ac8007000a017c00080351c12000c2f88bd516120474570400d800e0014001805f000210e45c88b15171e2bbc0068b7c8013001c00580050006017c0048097078a0ff4053805a8013000c5708007000a017c000803516122d640a980950bd6198c0138b5100122d5a013c0070032017c22481c71bca12dc0d0821b07b201a4139401f800e017c0008005006a168a005c00b003e2d54011c0f5000d007e00380190046002c002805f00022d545b48b87002a2e3458b8b93046a010c32884e90bda007a011c00700be00045b48b8d172607345ca4013831e365a005c007000a000c02f800115e2008c5c683cd00262c5c0a98d07099e117c0058b368027001c00c8023056a004c5bf800315e200141cd805f000200d425e8c6f151602e4136827f011a03540ed83608047001c0098b7f172a0e6c02f800100460f646378de507fa22640174023800e2e5449b807b0736017c000806b107e18fc6ad80d1005d004e003800500f6017c0008211004624dc0188013059632740e3806b170e2da402a8b8c8027001c0028093000600b422e80230026067c02f800106ea2e341e687051a0d008e0168b168027001c0138111005a008c001800506ea01ec02f80011af217ac2f88af1126e2edc5ea8443006200cc3e181e303d604e465c82cf181e02fc186840d01da0d8407780130a5d00ce003800315e2110c49b805f00020014108803506ca0b2c5ca838709620a7c59b4031800e00145e08b87057e2e4a013c00700060014016837500be00043dc8103025e308417687bd0f8a2e341e684fb1a0d008e0038003000a0dd422e809300be0004011819d004d00b6003807b006200b41c68385042224dc379403180062bc2016c02d002a2e1c003821100a2077422e807b07360e3c02f8001000a00d41ac893717261bcc03b827b06c100b600380150736001402f80d702020f146df8dc70d522e4c5ca842d034a0fd4016401d800e017c0008005006a098470485f30bd618945db8d4e8023001c060800500060704223805f000201641c88035082619942f586150022093c037400987ea16d42578722800b099c50c800700be00040028015001203d4133860d003a099c50b401d942a017450d4009800e001400484450fd201840f981bb00960ff2004c007000a0054001805f000214240048a051462276c5158a2f071e33a45ef400980820014284826d002a000c00489ff13ae0e3c0294009800e0104136800500be00040188009003a166c2ce8033008e1a5c3228bdf13d206544fd403393ea0654511401d800e00240a78031000a01ec00e883f00821424136805f0002012401f8057032a06345018a23138e0f341464009800e00c4002807b003a20fc020850904da017c00080330012015c6f18a0280af011c34b81df08bd0126650851914061a2c33b80468013001c0188033000a01ec00e883f00a2010413f8283002a16f4001805f000218ec004832105c60b8410284bd007e16b4225403f84be00264f4800913e900ce0038005003a01ec41f804104fe017c00085970b36167401989ef13d227d41fa817880670a8c5804031800e0064002807b003a20fc028804104fe0054001805f000200fc03e859d097a2ccc04681da803b001c02080050a1209b400a805f0002012400e838f0066014c5ef864b0c861a7c0188a0b0ed228a2029ca2d0d36289a020c007000a014403d801500be02e431f801300ce015c02082850142014c0834057800e02ec31f800500a201ec00a821100be0e340f886f30fd2014a020c28b04b6099c00380650c7e001402f800100da08140a7804107be05ec019800700be0004002801500920e3c2ce803f00ae141c64c80310d150106003805f0002001431f8015009202ec0d2807900c6166c01f840b0082310a036c00700be00040028015009212f403c80630b3600fc02b8d95142d018e002801500c62882032c007017618fc05c8005002a01442de807b0422017c00081f703de07d43f480530de60bb454581ff18de1fc403c82990d4a170401f40538346231a028c33b000d012e00380150006017c54583d9017204ac03880530095011629885330a6a116c0394033806628ba01fc9fd14520024513401d800e000c02f8001139e276401f89d6800b001c133800300be00040028045003a18340288049071e015c28383f50b6a00c43218bdf13ca275c25782c080af001c1c7800300be00044ec8a2d141e111c5ef83ef0445014600c80070c1a00741198045000a0acc133805f05a6286c02b8000803b001c022800500f6099c108800300d603d4354863f06e20a44036826d0dd62e9c26f8489009610ec0288a31140a141c00e4051800e0844002800300d61aa403d806d06e21bac022826700a212bc4f04051800e371c07a805f01460192022c267000a2852018c0070006017c0008031008a273c2ab89d8808b104c6938a0e8063289c4eb84131419001600c8031096e3794087826713f2001c00c8031096e11240028de5078a071c133800300be00041ec80690c7e09fc0468051142e3654004825f0b2e0d84074834e8063099c50e800704ce00c407a8a1300ea011450b4075800e099c01880f500c90116003859b04ce017c000800913f100c61338a1304ce01e4001803113ca28b44eb8a0d0a0e0e4403f4031800e099c03c859b00ea)) (q (ReplayFast.packedGroup 5 0x8400c80030382017c00080351c1200342f58017169900360058009001e00140108019001a0fd42838011168d00360038507000a000c0e084470c7e00343544013801e002c0028009004200540098b508033005407c8004802f000c1c883ef18322b82009c0070026002400580050042003c02f8001006a024c0018019097a31bc1ef83d902b618fc277826d002d0066009800b000a0024010800f000614845a78b59000e10f4002805f000212ac2cd82610079005e04d85eb00062b8469283608027003c00580050012008400b82a70025005e003805100f6084448b86f28027013c1c68245061e0bbc5f18037002e03c2007c0070012014403d82110026206400786f302320ae41c6810719ad003e0038009001e005400180448027001c00780090046005400580050126000c02f800106be004c00c801f00362df42ab8b82803f001c0058009002a008c0078019000a024c02f800116ce00945b6401b800e10f4283805f00020dfc085866f0d9e2e4200cc0070006017c0008b6515da2e1435d8b7a8027001c007800900460054002809300be00045c78b89004a2e5a007c0070012008c028807b002a0844005805f0002001401a8003097a003c5b58af3127e2e241c884470de60fbc00981ad1581003e00c80070016141c00484bd0046014403d821100060234007801f1236006a00fc007002a001402f8001006a000c131801f185a165c2ce830715d22e2c13a8ab6803f01ec002800302be0a5c479841a801f00640038003001201440468c6f097a008c03d8211000a017c000800f125e00ac00dc6f306c2069c0ed400f800e002425e80150016017c000810b08762fdc003805f000208d432885ed0216000c00784470aae2bd2007c00700be0004002803500062aec0e08e088013001c00c800b0006017c00080090046003c568801b162a2c340858443088e2c440268b1280372c64007c0090046003c5b5800700320014005805f0002008c01a801b02a602542f5850908262e24026803b172d006e0018af2801f002400380190016141c02f8001000a008c03d80350006009c007891b15ca054c00f826100360d4404c8bc1038e013401480b504ca0aa426781070431003e003805f0002001401a8003001e2bbc17e8cc6801f001c02f8001000a35941f880590722141c01a8153003e02542f5864f109a08d4221800f157a2e145be814706c1009e00380190016141c011800300be00041e2802707220fc41e58b9115de00e400f8b7d009a2e12013c0070a0e001402f8001006a000c5728b6d02a6007c0558b651bca2d8a006c26d034a0072004c0050016000c004800d0192) (q (ReplayFast.packedGroup 1 0x4c03d821100a2001401089170de604845558007001600240078019088e001400181c1000218fc354826d034a142400e4001800e002c004800f000a) (ReplayFast.packedGroup 0 0x1600240078001000600140108ae08003001c0058009001e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20185 : (runProg 6 (evenMask 217) (s20185,get4 s20185 0) p20185).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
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
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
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
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1047 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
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
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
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
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1606 := (m.sepC 31 (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1969 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1972 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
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
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2438 := (m.upC 47 0 [46, 45, 63] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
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
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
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
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3895 := (m.poolC true [7] [4, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [4] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [4] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [4] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [4] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [4] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [4] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 28] [4] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 31] [4] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 35] [4] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4014 := (m.poolC true [7, 41] [4] 1 0 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4018 := (m.poolC true [7, 42] [4] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 47] [4] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 49] [4] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [4] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [4] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4046 := (m.poolC true [7, 62] [4] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [4] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 41] [4] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 47] [4] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [4] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [4] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [4] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 28] [4] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 31] [4] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [4] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [4] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [4] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 31] [4] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 47] [4] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [4] 1 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [4] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [4] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [31, 47] [4] 1 0 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [31, 59] [4] 1 0 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [31, 61] [4] 1 0 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [31, 62] [4] 1 0 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [41, 61] [4] 1 0 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 59] [4] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 61] [4] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [4] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [4] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [4] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 50] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 42, 50] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 42, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 50, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 50, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 50, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 50, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 31, 50] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 50, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 50, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5995 := (m.poolC false [3, 34] [58] 0 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 43] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 46] [58] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 43] [24] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 43] [58] 0 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 15] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [58] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6224 := (m.poolC false [9, 53] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 33] [58] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 34] [58] 0 1 (by decide))
  have Z6266 := (m.poolC false [12, 43] [24] 1 0 (by decide))
  have Z6268 := (m.poolC false [12, 43] [58] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6518 := (m.poolC false [29, 51] [24] 1 0 (by decide))
  have Z6520 := (m.poolC false [29, 51] [58] 0 1 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6526 := (m.poolC false [29, 54] [24] 1 0 (by decide))
  have Z6528 := (m.poolC false [29, 54] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6544 := (m.poolC false [33, 43] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 43] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6636 := (m.poolC false [43, 46] [58] 0 1 (by decide))
  have Z6637 := (m.poolC false [43, 51] [24] 0 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6639 := (m.poolC false [43, 51] [58] 0 0 (by decide))
  have Z6640 := (m.poolC false [43, 51] [58] 0 1 (by decide))
  have Z6641 := (m.poolC false [43, 53] [24] 0 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6643 := (m.poolC false [43, 53] [58] 0 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6648 := (m.poolC false [43, 54] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6694 := (m.poolC false [51, 54] [24] 1 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6698 := (m.poolC false [51, 63] [24] 1 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6700 := (m.poolC false [51, 63] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 29, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 43, 45] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 29, 43] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 12, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 29, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 29, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 43, 45] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 43, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 29, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 29, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 43, 63] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 51, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 29, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [29, 33, 43] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [29, 34, 43] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [29, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [29, 43, 45] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [29, 43, 46] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [29, 43, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [29, 43, 53] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [29, 43, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [29, 43, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [29, 45, 51] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [29, 46, 51] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 43, 45] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [43, 45, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [43, 45, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [43, 45, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [43, 45, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [43, 45, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [43, 46, 53] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [43, 46, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [43, 51, 53] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [43, 51, 63] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [43, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [43, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [43, 54, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [45, 51, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h38 h44 h72 h82 h85 h88 h102 h103 h104 h108 h120
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u1 := Z1
  have u65 := Z2
  have u18 := (R u82 Z883 82)
  have u24 := (R u88 Z1201 88)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u40 := (R u104 Z2011 104)
  have u56 := (R u120 Z2859 120)
  have u119 := (R u120 (R u104 (R u88 Z2895 88) 104) 120)
  have u118 := (R u120 (R u104 (R u88 Z2901 88) 104) 120)
  have u116 := (R u120 (R u104 (R u88 Z2904 88) 104) 120)
  have u128 := (R u120 (R u104 (R u88 Z2905 88) 104) 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s20185 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4895 u8 8) u72 72),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z827 u72 72),(R Z6998 u118 118),(R Z827 u72 72),(R Z827 u72 72)⟩,(R u57 Z2070 57),Z3390⟩,⟨⟨(R Z188 u72 72),Z5842,(R Z188 u72 72),(R Z188 u72 72)⟩,⟨(R u120 (R u88 Z1234 88) 120),(R (R (R Z7157 u44 44) u108 108) u128 128),(R u120 (R u88 Z1234 88) 120),(R u120 (R u88 Z1234 88) 120)⟩,(R Z2379 u102 102),Z3763⟩,⟨⟨(R u91 Z544 91),(R Z6335 u116 116),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R Z1498 u85 85),(R (R Z7437 u44 44) u108 108),(R Z1498 u85 85),(R Z1498 u85 85)⟩,(R Z2668 u56 56),Z4116⟩,⟨⟨Z701,Z6768,Z701,Z701⟩,⟨(R Z1630 u24 24),(R (R (R Z7821 u44 44) u108 108) u119 119),(R Z1630 u24 24),(R Z1630 u24 24)⟩,(R (R (R Z3103 u108 108) u116 116) u128 128),Z4564⟩⟩,⟨⟨⟨(R u65 Z26 65),Z5154,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u82 Z935 82),(R Z7023 u116 116),(R u82 Z935 82),(R u82 Z935 82)⟩,(R Z2164 u108 108),Z3519⟩,⟨⟨(R (R Z296 u72 72) u102 102),Z6032,(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,⟨(R Z1331 u18 18),(R (R Z7241 u44 44) u108 108),(R Z1331 u18 18),(R Z1331 u18 18)⟩,(R Z2430 u103 103),Z3830⟩,⟨⟨Z603,(R Z6588 u116 116),Z603,Z603⟩,⟨Z1514,(R (R Z7484 u116 116) u119 119),Z1514,Z1514⟩,(R Z2829 u56 56),Z4206⟩,⟨⟨Z722,(R (R (R Z6866 u44 44) u108 108) u118 118),Z722,Z722⟩,⟨(R Z1734 u38 38),(R (R Z7844 u116 116) u119 119),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z3178,Z4671⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5441,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u88 (R u82 Z1016 82) 88),(R (R Z7061 u44 44) u108 108),(R u88 (R u82 Z1016 82) 88),(R u88 (R u82 Z1016 82) 88)⟩,(R u37 Z2284 37),Z3619⟩,⟨⟨(R u1 Z411 1),(R Z6090 u118 118),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1385 91),(R (R (R Z7276 u44 44) u108 108) u119 119),(R u91 Z1385 91),(R u91 Z1385 91)⟩,(R u57 Z2490 57),(R (R Z3974 u8 8) u72 72)⟩,⟨⟨Z648,(R Z6676 u116 116),Z648,Z648⟩,⟨Z1539,(R Z7723 u116 116),Z1539,Z1539⟩,(R u121 Z2943 121),Z4360⟩,⟨⟨Z759,(R (R Z6910 u44 44) u108 108),Z759,Z759⟩,(R Z1814 u103 103),Z3267,(R (R Z4756 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5519,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u21 Z1105 21),Z7128,(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2341,Z3666⟩,⟨⟨Z497,Z6194,Z497,Z497⟩,⟨(R u91 Z1423 91),(R (R Z7355 u44 44) u108 108),(R u91 Z1423 91),(R u91 Z1423 91)⟩,Z2600,(R (R Z4018 u8 8) u72 72)⟩,⟨⟨Z680,Z6726,Z680,Z680⟩,⟨(R u27 Z1570 27),(R Z7758 u128 128),(R u27 Z1570 27),(R u27 Z1570 27)⟩,(R u121 Z2982 121),Z4504⟩,⟨⟨Z780,(R (R Z6939 u44 44) u108 108),Z780,Z780⟩,(R u37 Z1885 37),Z3341,(R (R Z4812 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z4923,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u21 (R u1 Z842 1) 21),Z7003,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,(R u121 Z2102 121),Z3433⟩,⟨⟨(R Z192 u72 72),Z5954,(R Z192 u72 72),(R Z192 u72 72)⟩,⟨(R u120 (R u88 Z1245 88) 120),(R (R Z7172 u119 119) u128 128),(R u120 (R u88 Z1245 88) 120),(R u120 (R u88 Z1245 88) 120)⟩,Z2389,Z3799⟩,⟨⟨(R u91 Z554 91),(R Z6518 u116 116),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1502,(R (R Z7446 u44 44) u108 108),Z1502,Z1502⟩,(R u37 (R u21 Z2710 21) 37),Z4148⟩,⟨⟨Z707,(R (R Z6786 u44 44) u108 108),Z707,Z707⟩,⟨Z1644,(R (R (R Z7825 u44 44) u108 108) u119 119),Z1644,Z1644⟩,(R u121 Z3137 121),Z4596⟩⟩,⟨⟨⟨(R u65 Z30 65),Z5326,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u91 Z967 91),(R Z7029 u119 119),(R u91 Z967 91),(R u91 Z967 91)⟩,Z2168,Z3563⟩,⟨⟨Z319,Z6042,Z319,Z319⟩,⟨(R u82 Z1350 82),Z7248,(R u82 Z1350 82),(R u82 Z1350 82)⟩,Z2435,Z3854⟩,⟨⟨(R Z613 u108 108),(R (R (R Z6637 u44 44) u108 108) u116 116),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨Z1518,(R Z7696 u128 128),Z1518,Z1518⟩,(R u121 Z2931 121),Z4242⟩,⟨⟨Z728,(R Z6871 u118 118),Z728,Z728⟩,(R Z1759 u102 102),(R (R Z3205 u118 118) u128 128),Z4700⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5462,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u82 Z1029 82),(R Z7067 u128 128),(R u82 Z1029 82),(R u82 Z1029 82)⟩,(R u101 Z2304 101),Z3637⟩,⟨⟨(R u65 Z443 65),(R Z6098 u128 128),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u91 Z1392 91),(R Z7283 u116 116),(R u91 Z1392 91),(R u91 Z1392 91)⟩,(R u121 Z2525 121),(R (R Z3986 u8 8) u72 72)⟩,⟨⟨Z668,(R (R Z6696 u116 116) u119 119),Z668,Z668⟩,⟨Z1545,Z7735,Z1545,Z1545⟩,(R u57 Z2950 57),Z4380⟩,⟨⟨Z764,Z6917,Z764,Z764⟩,Z1822,Z3274,(R (R Z4774 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z5537,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u88 Z1135 88),(R Z7134 u118 118),(R u88 Z1135 88),(R u88 Z1135 88)⟩,(R Z2350 u38 38),Z3713⟩,⟨⟨Z504,(R Z6219 u116 116),Z504,Z504⟩,⟨(R u91 Z1428 91),(R Z7369 u128 128),(R u91 Z1428 91),(R u91 Z1428 91)⟩,(R Z2644 u116 116),(R (R Z4028 u8 8) u72 72)⟩,⟨⟨Z685,Z6739,Z685,Z685⟩,⟨(R u91 Z1586 91),(R (R (R Z7779 u44 44) u108 108) u118 118),(R u91 Z1586 91),(R u91 Z1586 91)⟩,(R u57 (R u27 Z3015 27) 57),Z4526⟩,⟨⟨Z789,Z6982,Z789,Z789⟩,(R u101 Z1901 101),Z3359,(R (R Z4858 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z5089,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u82 Z920 82),(R Z7008 u128 128),(R u82 Z920 82),(R u82 Z920 82)⟩,Z2135,Z3446⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z5990,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R u57 (R u27 Z1270 27) 57),(R (R Z7181 u44 44) u108 108),(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,Z2404,Z3816⟩,⟨⟨Z565,(R Z6528 u119 119),Z565,Z565⟩,⟨Z1506,(R (R Z7468 u44 44) u108 108),Z1506,Z1506⟩,Z2758,Z4162⟩,⟨⟨Z711,(R (R Z6841 u44 44) u108 108),Z711,Z711⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R (R (R Z7829 u44 44) u108 108) u116 116) u128 128),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,(R u121 Z3144 121),Z4620⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5403,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u91 Z980 91),(R (R Z7036 u119 119) u128 128),(R u91 Z980 91),(R u91 Z980 91)⟩,Z2207,Z3572⟩,⟨⟨(R (R Z324 u5 5) u8 8),Z6066,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u27 Z1377 27),(R (R Z7258 u44 44) u108 108),(R u27 Z1377 27),(R u27 Z1377 27)⟩,Z2451,Z3862⟩,⟨⟨(R Z617 u108 108),(R (R (R Z6641 u44 44) u108 108) u118 118),(R Z617 u108 108),(R Z617 u108 108)⟩,⟨Z1526,(R (R Z7712 u44 44) u108 108),Z1526,Z1526⟩,(R u121 Z2935 121),Z4252⟩,⟨⟨Z739,(R (R Z6880 u116 116) u128 128),Z739,Z739⟩,(R Z1763 u102 102),(R (R Z3210 u118 118) u128 128),Z4724⟩⟩,⟨⟨⟨(R u65 Z70 65),Z5494,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1053 21),(R (R Z7075 u44 44) u108 108),(R u21 Z1053 21),(R u21 Z1053 21)⟩,(R u101 Z2313 101),Z3644⟩,⟨⟨Z475,Z6130,Z475,Z475⟩,⟨(R u27 Z1397 27),(R (R Z7300 u44 44) u108 108),(R u27 Z1397 27),(R u27 Z1397 27)⟩,Z2547,(R (R Z3998 u8 8) u72 72)⟩,⟨⟨Z672,(R (R Z6700 u116 116) u128 128),Z672,Z672⟩,⟨Z1549,(R (R Z7749 u44 44) u108 108),Z1549,Z1549⟩,(R u121 Z2973 121),Z4428⟩,⟨⟨Z771,(R (R Z6925 u44 44) u108 108),Z771,Z771⟩,(R u104 Z1845 104),Z3283,(R (R Z4789 u8 8) u72 72)⟩⟩,⟨⟨⟨Z141,Z5580,Z141,Z141⟩,⟨(R u21 Z1164 21),Z7140,(R u21 Z1164 21),(R u21 Z1164 21)⟩,(R Z2355 u38 38),Z3746⟩,⟨⟨Z509,Z6256,Z509,Z509⟩,⟨Z1447,(R (R (R Z7380 u44 44) u108 108) u118 118),Z1447,Z1447⟩,Z2651,(R (R Z4044 u8 8) u72 72)⟩,⟨⟨Z689,(R Z6746 u119 119),Z689,Z689⟩,⟨(R u91 Z1596 91),(R Z7784 u118 118),(R u91 Z1596 91),(R u91 Z1596 91)⟩,(R u121 (R u91 Z3041 91) 121),Z4542⟩,⟨⟨Z806,Z6987,Z806,Z806⟩,(R u37 Z1970 37),Z3376,(R (R Z4867 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5115,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u82 Z931 82),(R (R (R Z7019 u44 44) u108 108) u118 118),(R u82 Z931 82),(R u82 Z931 82)⟩,Z2152,Z3472⟩,⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R Z6020 u118 118),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z7195 u44 44) u108 108),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,Z2415,Z3821⟩,⟨⟨Z592,(R Z6556 u116 116),Z592,Z592⟩,⟨Z1510,(R (R (R Z7472 u44 44) u108 108) u119 119),Z1510,Z1510⟩,(R (R Z2777 u38 38) u56 56),Z4184⟩,⟨⟨Z716,(R Z6854 u119 119),Z716,Z716⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z7835 u119 119),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z3160,Z4664⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5428,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z999,(R Z7049 u116 116),Z999,Z999⟩,(R Z2221 u108 108),Z3613⟩,⟨⟨(R (R Z349 u72 72) u103 103),Z6082,(R (R Z349 u72 72) u103 103),(R (R Z349 u72 72) u103 103)⟩,⟨(R u91 Z1381 91),(R (R Z7272 u44 44) u108 108),(R u91 Z1381 91),(R u91 Z1381 91)⟩,Z2465,Z3875⟩,⟨⟨(R Z640 u5 5),(R (R (R Z6645 u44 44) u108 108) u119 119),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1533,(R (R (R Z7716 u44 44) u108 108) u119 119),Z1533,Z1533⟩,(R u121 Z2939 121),Z4326⟩,⟨⟨Z754,Z6901,Z754,Z754⟩,Z1788,(R (R Z3259 u119 119) u128 128),(R (R Z4733 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z92 1),Z5508,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R Z7081 u128 128),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,(R u101 Z2322 101),Z3656⟩,⟨⟨Z484,(R Z6156 u116 116),Z484,Z484⟩,⟨(R u27 Z1401 27),(R (R Z7346 u44 44) u108 108),(R u27 Z1401 27),(R u27 Z1401 27)⟩,(R u82 Z2577 82),(R (R Z4010 u8 8) u72 72)⟩,⟨⟨Z676,Z6714,Z676,Z676⟩,⟨(R u27 Z1558 27),(R (R (R Z7753 u44 44) u108 108) u128 128),(R u27 Z1558 27),(R u27 Z1558 27)⟩,(R u121 Z2977 121),Z4464⟩,⟨⟨Z775,(R Z6930 u119 119),Z775,Z775⟩,(R (R Z1868 u108 108) u116 116),Z3326,(R (R Z4803 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z166 u8 8),Z5606,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R (R Z1200 u85 85) u119 119),(R (R Z7153 u44 44) u108 108),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,Z2371,Z3752⟩,⟨⟨(R u27 Z518 27),(R Z6280 u116 116),(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1483,(R Z7388 u116 116),Z1483,Z1483⟩,Z2661,Z4080⟩,⟨⟨Z695,(R (R Z6757 u44 44) u108 108),Z695,Z695⟩,⟨Z1622,(R (R Z7793 u116 116) u128 128),Z1622,Z1622⟩,(R (R (R Z3099 u108 108) u116 116) u128 128),Z4550⟩,⟨⟨Z816,(R (R Z6994 u44 44) u108 108),Z816,Z816⟩,(R u37 Z1974 37),Z3384,(R (R Z4884 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4896 u8 8) u72 72),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z828 u72 72),(R Z6999 u119 119),(R Z828 u72 72),(R Z828 u72 72)⟩,(R u121 Z2093 121),Z3415⟩,⟨⟨(R Z189 u72 72),Z5846,(R Z189 u72 72),(R Z189 u72 72)⟩,⟨(R u120 (R u88 Z1236 88) 120),(R (R Z7168 u116 116) u119 119),(R u120 (R u88 Z1236 88) 120),(R u120 (R u88 Z1236 88) 120)⟩,(R Z2380 u102 102),Z3764⟩,⟨⟨(R u91 Z546 91),(R Z6338 u118 118),(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R Z1499 u85 85),(R Z7440 u116 116),(R Z1499 u85 85),(R Z1499 u85 85)⟩,(R Z2670 u56 56),Z4122⟩,⟨⟨Z703,(R (R Z6772 u44 44) u108 108),Z703,Z703⟩,⟨(R Z1631 u24 24),(R (R (R Z7822 u44 44) u108 108) u128 128),(R Z1631 u24 24),(R Z1631 u24 24)⟩,(R u57 Z3112 57),Z4580⟩⟩,⟨⟨⟨(R u65 Z27 65),Z5184,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u27 Z941 27),(R Z7025 u119 119),(R u27 Z941 27),(R u27 Z941 27)⟩,(R Z2165 u108 108),Z3521⟩,⟨⟨(R (R Z297 u72 72) u102 102),Z6034,(R (R Z297 u72 72) u102 102),(R (R Z297 u72 72) u102 102)⟩,⟨(R u82 Z1344 82),(R Z7244 u116 116),(R u82 Z1344 82),(R u82 Z1344 82)⟩,(R Z2432 u103 103),Z3835⟩,⟨⟨Z605,(R Z6590 u118 118),Z605,Z605⟩,⟨Z1515,(R (R Z7690 u44 44) u108 108),Z1515,Z1515⟩,(R Z2830 u56 56),Z4210⟩,⟨⟨Z723,(R (R (R Z6867 u44 44) u108 108) u119 119),Z723,Z723⟩,⟨(R Z1735 u38 38),(R (R Z7845 u116 116) u128 128),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z3180,Z4672⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5443,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u88 Z1021 88),(R Z7064 u116 116),(R u88 Z1021 88),(R u88 Z1021 88)⟩,(R u37 Z2285 37),Z3632⟩,⟨⟨(R u65 Z434 65),(R Z6092 u118 118),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R (R (R Z7277 u44 44) u108 108) u128 128),(R u91 Z1388 91),(R u91 Z1388 91)⟩,(R u121 Z2516 121),(R (R Z3978 u8 8) u72 72)⟩,⟨⟨Z660,(R Z6680 u118 118),Z660,Z660⟩,⟨Z1541,(R (R Z7728 u116 116) u119 119),Z1541,Z1541⟩,(R u121 Z2944 121),Z4362⟩,⟨⟨Z760,Z6911,Z760,Z760⟩,(R Z1817 u103 103),Z3268,(R (R Z4757 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5521,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1115,(R (R Z7130 u44 44) u108 108),Z1115,Z1115⟩,Z2342,Z3668⟩,⟨⟨Z498,Z6196,Z498,Z498⟩,⟨(R u91 Z1424 91),Z7356,(R u91 Z1424 91),(R u91 Z1424 91)⟩,Z2616,(R (R Z4022 u8 8) u72 72)⟩,⟨⟨Z681,(R Z6727 u116 116),Z681,Z681⟩,⟨(R u91 Z1580 91),(R (R Z7776 u44 44) u108 108),(R u91 Z1580 91),(R u91 Z1580 91)⟩,(R u57 (R u27 Z3003 27) 57),Z4512⟩,⟨⟨Z783,Z6940,Z783,Z783⟩,(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3351,(R (R Z4847 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z5078,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u82 (R u65 Z859 65) 82),Z7004,(R u82 (R u65 Z859 65) 82),(R u82 (R u65 Z859 65) 82)⟩,(R u121 Z2106 121),Z3437⟩,⟨⟨(R Z193 u72 72),Z5956,(R Z193 u72 72),(R Z193 u72 72)⟩,⟨(R u88 (R Z1248 u72 72) 88),Z7173,(R u88 (R Z1248 u72 72) 88),(R u88 (R Z1248 u72 72) 88)⟩,Z2394,Z3810⟩,⟨⟨(R u91 Z555 91),(R Z6520 u116 116),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1503,Z7447,Z1503,Z1503⟩,(R u37 Z2714 37),Z4152⟩,⟨⟨Z708,(R Z6790 u118 118),Z708,Z708⟩,⟨(R u88 Z1646 88),(R (R (R Z7826 u44 44) u108 108) u128 128),(R u88 Z1646 88),(R u88 Z1646 88)⟩,(R u121 Z3138 121),Z4612⟩⟩,⟨⟨⟨(R u65 Z31 65),Z5327,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z971 91),(R Z7030 u128 128),(R u91 Z971 91),(R u91 Z971 91)⟩,(R Z2169 u108 108),Z3564⟩,⟨⟨(R (R Z321 u5 5) u8 8),Z6058,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u82 Z1351 82),(R (R Z7250 u44 44) u108 108),(R u82 Z1351 82),(R u82 Z1351 82)⟩,Z2438,Z3859⟩,⟨⟨(R Z614 u108 108),(R (R (R Z6638 u44 44) u108 108) u116 116),(R Z614 u108 108),(R Z614 u108 108)⟩,⟨Z1519,(R (R Z7698 u44 44) u108 108),Z1519,Z1519⟩,(R u121 Z2932 121),Z4244⟩,⟨⟨Z729,(R Z6874 u116 116),Z729,Z729⟩,(R Z1760 u102 102),(R (R Z3206 u118 118) u128 128),Z4704⟩⟩,⟨⟨⟨(R u82 (R u65 Z67 65) 82),Z5463,(R u82 (R u65 Z67 65) 82),(R u82 (R u65 Z67 65) 82)⟩,⟨(R u88 Z1032 88),Z7071,(R u88 Z1032 88),(R u88 Z1032 88)⟩,(R u101 Z2307 101),Z3639⟩,⟨⟨Z459,(R Z6100 u128 128),Z459,Z459⟩,⟨(R u91 Z1393 91),(R (R Z7288 u116 116) u119 119),(R u91 Z1393 91),(R u91 Z1393 91)⟩,(R u121 Z2529 121),(R (R Z3990 u8 8) u72 72)⟩,⟨⟨Z669,(R (R Z6697 u116 116) u128 128),Z669,Z669⟩,⟨Z1546,(R Z7738 u118 118),Z1546,Z1546⟩,(R u57 Z2953 57),Z4412⟩,⟨⟨Z765,Z6921,Z765,Z765⟩,Z1828,Z3276,(R (R Z4779 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z5540,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u82 Z1138 82),(R Z7135 u119 119),(R u82 Z1138 82),(R u82 Z1138 82)⟩,(R Z2351 u38 38),Z3718⟩,⟨⟨Z506,(R Z6222 u118 118),Z506,Z506⟩,⟨(R u91 Z1429 91),(R (R Z7377 u44 44) u108 108),(R u91 Z1429 91),(R u91 Z1429 91)⟩,(R (R Z2645 u116 116) u119 119),(R (R Z4038 u8 8) u72 72)⟩,⟨⟨Z686,(R (R Z6741 u44 44) u108 108),Z686,Z686⟩,⟨(R u91 Z1590 91),(R (R (R Z7780 u44 44) u108 108) u119 119),(R u91 Z1590 91),(R u91 Z1590 91)⟩,(R u121 (R u91 Z3029 91) 121),Z4528⟩,⟨⟨Z796,Z6983,Z796,Z796⟩,(R u101 Z1902 101),Z3372,(R (R Z4863 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5090,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u82 Z922 82),(R (R Z7016 u44 44) u108 108),(R u82 Z922 82),(R u82 Z922 82)⟩,(R Z2140 u44 44),Z3447⟩,⟨⟨Z247,Z5994,Z247,Z247⟩,⟨(R u121 (R u91 Z1284 91) 121),Z7182,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,Z2406,Z3817⟩,⟨⟨Z570,Z6534,Z570,Z570⟩,⟨Z1507,(R (R Z7469 u44 44) u108 108),Z1507,Z1507⟩,Z2771,Z4168⟩,⟨⟨Z712,(R (R Z6849 u44 44) u108 108),Z712,Z712⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R (R (R Z7830 u44 44) u108 108) u118 118) u119 119),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,(R u121 Z3149 121),Z4640⟩⟩,⟨⟨⟨Z35,Z5405,Z35,Z35⟩,⟨(R u91 Z982 91),Z7044,(R u91 Z982 91),(R u91 Z982 91)⟩,(R Z2217 u108 108),Z3595⟩,⟨⟨(R Z326 u5 5),Z6068,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u91 Z1378 91),Z7259,(R u91 Z1378 91),(R u91 Z1378 91)⟩,(R (R Z2460 u40 40) u44 44),Z3866⟩,⟨⟨Z621,(R (R (R Z6642 u44 44) u108 108) u118 118),Z621,Z621⟩,⟨Z1527,(R (R Z7713 u44 44) u108 108),Z1527,Z1527⟩,(R u121 Z2936 121),Z4272⟩,⟨⟨Z751,(R (R Z6883 u119 119) u128 128),Z751,Z751⟩,Z1773,Z3211,Z4726⟩⟩,⟨⟨⟨(R u82 (R u65 Z71 65) 82),Z5496,(R u82 (R u65 Z71 65) 82),(R u82 (R u65 Z71 65) 82)⟩,⟨(R u21 (R Z1063 u5 5) 21),Z7077,(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,(R u101 Z2316 101),Z3645⟩,⟨⟨Z478,Z6134,Z478,Z478⟩,⟨(R u27 Z1398 27),Z7301,(R u27 Z1398 27),(R u27 Z1398 27)⟩,Z2553,(R (R Z4002 u8 8) u72 72)⟩,⟨⟨Z673,(R (R Z6702 u118 118) u119 119),Z673,Z673⟩,⟨Z1550,(R (R (R Z7750 u44 44) u108 108) u116 116),Z1550,Z1550⟩,(R u121 Z2974 121),Z4432⟩,⟨⟨Z772,Z6926,Z772,Z772⟩,Z1848,(R Z3285 u56 56),(R (R Z4794 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z162 u8 8),Z5584,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨Z1167,(R Z7142 u118 118),Z1167,Z1167⟩,Z2365,Z3747⟩,⟨⟨Z510,Z6260,Z510,Z510⟩,⟨(R u21 Z1455 21),(R (R (R Z7381 u44 44) u108 108) u119 119),(R u21 Z1455 21),(R u21 Z1455 21)⟩,Z2655,(R (R Z4046 u8 8) u72 72)⟩,⟨⟨Z690,Z6749,Z690,Z690⟩,⟨(R u91 Z1597 91),(R Z7785 u119 119),(R u91 Z1597 91),(R u91 Z1597 91)⟩,Z3074,Z4544⟩,⟨⟨Z807,(R Z6988 u116 116),Z807,Z807⟩,(R u37 Z1971 37),Z3378,(R (R Z4878 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5116,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u82 Z932 82),(R (R (R Z7020 u44 44) u108 108) u119 119),(R u82 Z932 82),(R u82 Z932 82)⟩,Z2160,Z3508⟩,⟨⟨(R (R Z272 u5 5) u38 38),(R Z6024 u119 119),(R (R Z272 u5 5) u38 38),(R (R Z272 u5 5) u38 38)⟩,⟨Z1307,Z7196,Z1307,Z1307⟩,Z2418,Z3822⟩,⟨⟨Z593,(R (R Z6576 u44 44) u108 108),Z593,Z593⟩,⟨Z1511,(R (R (R Z7473 u44 44) u108 108) u128 128),Z1511,Z1511⟩,(R Z2778 u38 38),Z4194⟩,⟨⟨Z718,(R (R Z6863 u44 44) u108 108),Z718,Z718⟩,⟨Z1712,(R (R Z7838 u116 116) u119 119),Z1712,Z1712⟩,Z3172,Z4666⟩⟩,⟨⟨⟨(R u1 Z40 1),Z5430,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R Z1011 u18 18) u24 24),(R Z7052 u128 128),(R (R Z1011 u18 18) u24 24),(R (R Z1011 u18 18) u24 24)⟩,Z2276,Z3614⟩,⟨⟨(R (R Z350 u72 72) u103 103),Z6084,(R (R Z350 u72 72) u103 103),(R (R Z350 u72 72) u103 103)⟩,⟨(R u91 Z1382 91),(R (R Z7273 u44 44) u108 108),(R u91 Z1382 91),(R u91 Z1382 91)⟩,(R u104 Z2470 104),Z3881⟩,⟨⟨(R Z642 u5 5),(R (R (R Z6646 u44 44) u108 108) u119 119),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1535,(R (R (R Z7717 u44 44) u108 108) u128 128),Z1535,Z1535⟩,(R u121 Z2940 121),Z4328⟩,⟨⟨Z755,Z6902,Z755,Z755⟩,Z1800,(R Z3260 u128 128),(R (R Z4750 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z99 1),Z5509,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1095,Z7119,Z1095,Z1095⟩,Z2325,Z3661⟩,⟨⟨Z485,(R Z6158 u118 118),Z485,Z485⟩,⟨(R u27 Z1402 27),(R Z7349 u116 116),(R u27 Z1402 27),(R u27 Z1402 27)⟩,(R u82 Z2587 82),(R (R Z4012 u8 8) u72 72)⟩,⟨⟨Z677,Z6720,Z677,Z677⟩,⟨(R u27 Z1559 27),Z7754,(R u27 Z1559 27),(R u27 Z1559 27)⟩,(R u121 Z2978 121),Z4468⟩,⟨⟨Z776,(R Z6931 u128 128),Z776,Z776⟩,(R u37 Z1880 37),Z3327,(R (R Z4808 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z167 u8 8),Z5661,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u88 Z1228 88),(R (R (R Z7154 u44 44) u108 108) u116 116),(R u88 Z1228 88),(R u88 Z1228 88)⟩,Z2374,Z3754⟩,⟨⟨(R u27 Z522 27),(R Z6284 u118 118),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R Z1494 u85 85),(R (R Z7393 u116 116) u119 119),(R Z1494 u85 85),(R Z1494 u85 85)⟩,Z2662,Z4084⟩,⟨⟨Z698,Z6758,Z698,Z698⟩,⟨(R Z1627 u24 24),(R (R Z7818 u44 44) u108 108),(R Z1627 u24 24),(R Z1627 u24 24)⟩,(R (R Z3100 u116 116) u128 128),Z4552⟩,⟨⟨Z822,Z6995,Z822,Z822⟩,(R u120 (R u104 Z2054 104) 120),Z3385,(R (R Z4886 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4897 u8 8) u72 72),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R Z829 u72 72),(R Z7000 u128 128),(R Z829 u72 72),(R Z829 u72 72)⟩,(R u121 Z2096 121),Z3417⟩,⟨⟨(R Z190 u72 72),Z5852,(R Z190 u72 72),(R Z190 u72 72)⟩,⟨(R u120 (R u88 Z1240 88) 120),(R (R Z7169 u116 116) u128 128),(R u120 (R u88 Z1240 88) 120),(R u120 (R u88 Z1240 88) 120)⟩,(R Z2381 u102 102),Z3780⟩,⟨⟨(R u91 Z548 91),(R Z6340 u118 118),(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1500,(R Z7441 u118 118),Z1500,Z1500⟩,Z2700,Z4134⟩,⟨⟨Z704,(R Z6776 u118 118),Z704,Z704⟩,⟨(R u88 Z1640 88),(R (R (R Z7823 u44 44) u108 108) u116 116),(R u88 Z1640 88),(R u88 Z1640 88)⟩,(R u121 Z3132 121),Z4584⟩⟩,⟨⟨⟨(R u65 Z28 65),Z5186,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u27 Z945 27),(R Z7026 u128 128),(R u27 Z945 27),(R u27 Z945 27)⟩,(R Z2166 u108 108),Z3524⟩,⟨⟨Z300,Z6038,Z300,Z300⟩,⟨Z1345,(R Z7245 u118 118),Z1345,Z1345⟩,(R Z2433 u103 103),Z3839⟩,⟨⟨Z608,(R Z6598 u128 128),Z608,Z608⟩,⟨Z1516,Z7691,Z1516,Z1516⟩,(R u57 Z2929 57),Z4212⟩,⟨⟨Z724,(R (R (R Z6868 u44 44) u108 108) u128 128),Z724,Z724⟩,⟨(R Z1737 u38 38),(R (R (R Z7851 u116 116) u119 119) u128 128),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z3194,Z4688⟩⟩,⟨⟨⟨(R u82 (R u65 Z64 65) 82),Z5452,(R u82 (R u65 Z64 65) 82),(R u82 (R u65 Z64 65) 82)⟩,⟨(R u88 (R u82 Z1026 82) 88),(R Z7065 u118 118),(R u88 (R u82 Z1026 82) 88),(R u88 (R u82 Z1026 82) 88)⟩,(R u37 Z2290 37),Z3633⟩,⟨⟨(R u65 Z437 65),(R Z6094 u119 119),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u91 Z1390 91),(R Z7279 u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,(R u121 Z2519 121),(R (R Z3980 u8 8) u72 72)⟩,⟨⟨Z665,(R (R Z6690 u116 116) u118 118),Z665,Z665⟩,⟨Z1543,(R (R Z7730 u118 118) u119 119),Z1543,Z1543⟩,(R u121 Z2945 121),Z4366⟩,⟨⟨Z761,(R Z6913 u116 116),Z761,Z761⟩,Z1818,Z3270,(R (R Z4765 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z5529,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u88 (R u82 Z1132 82) 88),Z7132,(R u88 (R u82 Z1132 82) 88),(R u88 (R u82 Z1132 82) 88)⟩,Z2345,Z3670⟩,⟨⟨Z500,Z6198,Z500,Z500⟩,⟨(R u91 Z1426 91),(R (R Z7363 u44 44) u108 108),(R u91 Z1426 91),(R u91 Z1426 91)⟩,(R (R Z2641 u116 116) u119 119),(R (R Z4024 u8 8) u72 72)⟩,⟨⟨Z682,(R Z6730 u128 128),Z682,Z682⟩,⟨(R u91 Z1584 91),(R (R Z7777 u44 44) u108 108),(R u91 Z1584 91),(R u91 Z1584 91)⟩,(R u57 (R u27 Z3012 27) 57),Z4516⟩,⟨⟨Z784,(R Z6942 u116 116),Z784,Z784⟩,(R u101 Z1898 101),Z3352,(R (R Z4852 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z5083,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z7005 u116 116),(R u82 (R u65 Z866 65) 82),(R u82 (R u65 Z866 65) 82)⟩,Z2117,Z3441⟩,⟨⟨(R u101 (R u65 Z227 65) 101),Z5958,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z7178,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,Z2398,Z3811⟩,⟨⟨(R u91 Z557 91),(R Z6524 u118 118),(R u91 Z557 91),(R u91 Z557 91)⟩,⟨Z1504,(R (R Z7454 u44 44) u108 108),Z1504,Z1504⟩,(R u37 (R u21 Z2716 21) 37),Z4154⟩,⟨⟨Z709,(R (R Z6832 u44 44) u108 108),Z709,Z709⟩,⟨(R u88 Z1649 88),(R (R (R (R Z7827 u44 44) u108 108) u116 116) u118 118),(R u88 Z1649 88),(R u88 Z1649 88)⟩,(R u121 Z3142 121),Z4614⟩⟩,⟨⟨⟨(R u65 Z32 65),Z5337,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z973 91),(R (R Z7032 u116 116) u119 119),(R u91 Z973 91),(R u91 Z973 91)⟩,Z2170,Z3568⟩,⟨⟨(R (R Z322 u5 5) u8 8),Z6062,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1352,Z7251,Z1352,Z1352⟩,Z2439,Z3860⟩,⟨⟨(R Z615 u108 108),(R (R (R Z6639 u44 44) u108 108) u116 116),(R Z615 u108 108),(R Z615 u108 108)⟩,⟨Z1520,(R Z7701 u116 116),Z1520,Z1520⟩,(R u121 Z2933 121),Z4246⟩,⟨⟨Z732,(R Z6876 u119 119),Z732,Z732⟩,(R Z1761 u102 102),(R (R Z3208 u118 118) u128 128),Z4708⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5467,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1044 21),Z7072,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u101 Z2310 101),Z3641⟩,⟨⟨Z471,Z6126,Z471,Z471⟩,⟨(R u27 Z1395 27),(R (R Z7289 u116 116) u128 128),(R u27 Z1395 27),(R u27 Z1395 27)⟩,(R u121 Z2532 121),(R (R Z3992 u8 8) u72 72)⟩,⟨⟨Z670,(R (R Z6698 u116 116) u128 128),Z670,Z670⟩,⟨Z1547,(R Z7739 u119 119),Z1547,Z1547⟩,(R u57 Z2955 57),Z4416⟩,⟨⟨Z768,Z6922,Z768,Z768⟩,Z1834,Z3277,(R (R Z4781 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z5578,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨Z1148,(R Z7136 u128 128),Z1148,Z1148⟩,(R Z2353 u38 38),Z3721⟩,⟨⟨Z507,(R Z6224 u118 118),Z507,Z507⟩,⟨(R u91 Z1430 91),(R (R Z7378 u44 44) u108 108),(R u91 Z1430 91),(R u91 Z1430 91)⟩,Z2649,(R (R Z4040 u8 8) u72 72)⟩,⟨⟨Z687,(R Z6744 u116 116),Z687,Z687⟩,⟨(R u91 Z1591 91),(R (R (R Z7781 u44 44) u108 108) u128 128),(R u91 Z1591 91),(R u91 Z1591 91)⟩,(R u121 (R u91 Z3038 91) 121),Z4532⟩,⟨⟨(R Z799 u8 8),(R (R Z6985 u44 44) u108 108),(R Z799 u8 8),(R Z799 u8 8)⟩,(R (R (R u101 Z1904 101) u102 102) u103 103),Z3373,(R (R Z4865 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5091,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u82 Z924 82),(R (R Z7017 u44 44) u108 108),(R u82 Z924 82),(R u82 Z924 82)⟩,Z2148,Z3449⟩,⟨⟨(R (R (R Z269 u5 5) u8 8) u38 38),Z5995,(R (R (R Z269 u5 5) u8 8) u38 38),(R (R (R Z269 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1293 91) 121),(R Z7184 u116 116),(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,Z2407,Z3818⟩,⟨⟨Z576,(R (R Z6542 u44 44) u108 108),Z576,Z576⟩,⟨Z1508,(R (R (R Z7470 u44 44) u108 108) u116 116),Z1508,Z1508⟩,(R (R Z2774 u38 38) u56 56),Z4180⟩,⟨⟨Z713,Z6851,Z713,Z713⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R (R (R Z7831 u44 44) u108 108) u118 118) u128 128),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,(R u121 Z3150 121),Z4652⟩⟩,⟨⟨⟨(R u1 Z36 1),Z5409,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z985,(R (R Z7046 u44 44) u108 108),Z985,Z985⟩,(R Z2219 u108 108),Z3598⟩,⟨⟨Z343,(R (R Z6074 u44 44) u108 108),Z343,Z343⟩,⟨(R u91 Z1379 91),(R Z7261 u116 116),(R u91 Z1379 91),(R u91 Z1379 91)⟩,(R (R Z2461 u40 40) u44 44),Z3868⟩,⟨⟨Z630,(R (R (R Z6643 u44 44) u108 108) u118 118),Z630,Z630⟩,⟨Z1531,(R (R (R Z7714 u44 44) u108 108) u116 116),Z1531,Z1531⟩,(R u121 Z2937 121),Z4304⟩,⟨⟨Z752,Z6890,Z752,Z752⟩,Z1786,Z3219,Z4728⟩⟩,⟨⟨⟨Z88,Z5506,Z88,Z88⟩,⟨(R u21 (R Z1065 u5 5) 21),(R Z7078 u116 116),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,(R u101 Z2317 101),Z3649⟩,⟨⟨Z480,(R (R Z6141 u44 44) u108 108),Z480,Z480⟩,⟨(R u27 Z1399 27),(R Z7303 u116 116),(R u27 Z1399 27),(R u27 Z1399 27)⟩,Z2558,(R (R Z4006 u8 8) u72 72)⟩,⟨⟨Z674,(R (R Z6704 u118 118) u119 119),Z674,Z674⟩,⟨Z1552,(R (R (R Z7751 u44 44) u108 108) u118 118),Z1552,Z1552⟩,(R u121 Z2975 121),Z4436⟩,⟨⟨Z773,Z6927,Z773,Z773⟩,(R u104 Z1851 104),Z3317,(R (R Z4796 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z163 u8 8),Z5587,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u88 Z1180 88),(R Z7144 u128 128),(R u88 Z1180 88),(R u88 Z1180 88)⟩,Z2367,Z3749⟩,⟨⟨Z511,(R (R Z6266 u44 44) u108 108),Z511,Z511⟩,⟨Z1470,(R (R (R Z7382 u44 44) u108 108) u128 128),Z1470,Z1470⟩,Z2656,(R (R Z4048 u8 8) u72 72)⟩,⟨⟨Z691,Z6753,Z691,Z691⟩,⟨(R u91 Z1598 91),(R Z7789 u119 119),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R Z3075 u44 44),Z4546⟩,⟨⟨Z809,(R Z6990 u119 119),Z809,Z809⟩,(R u37 Z1972 37),Z3380,(R (R Z4881 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5127,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u82 Z933 82),(R (R (R Z7021 u44 44) u108 108) u128 128),(R u82 Z933 82),(R u82 Z933 82)⟩,Z2161,Z3512⟩,⟨⟨(R Z294 u72 72),(R Z6026 u128 128),(R Z294 u72 72),(R Z294 u72 72)⟩,⟨(R Z1329 u18 18),(R Z7199 u118 118),(R Z1329 u18 18),(R Z1329 u18 18)⟩,Z2421,Z3823⟩,⟨⟨Z596,Z6578,Z596,Z596⟩,⟨Z1512,(R Z7475 u116 116),Z1512,Z1512⟩,(R (R Z2779 u38 38) u56 56),Z4198⟩,⟨⟨Z719,(R (R Z6864 u44 44) u108 108),Z719,Z719⟩,⟨Z1726,(R (R Z7839 u116 116) u128 128),Z1726,Z1726⟩,Z3173,Z4668⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5431,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1013 u18 18),Z7057,(R Z1013 u18 18),(R Z1013 u18 18)⟩,(R u37 Z2278 37),Z3615⟩,⟨⟨(R Z352 u103 103),(R Z6086 u116 116),(R Z352 u103 103),(R Z352 u103 103)⟩,⟨(R u91 Z1383 91),(R (R (R Z7274 u44 44) u108 108) u116 116),(R u91 Z1383 91),(R u91 Z1383 91)⟩,(R u104 Z2476 104),Z3887⟩,⟨⟨(R Z643 u5 5),(R (R (R Z6647 u44 44) u108 108) u119 119),(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1537,(R Z7719 u116 116),Z1537,Z1537⟩,(R u121 Z2941 121),Z4342⟩,⟨⟨Z757,Z6907,Z757,Z757⟩,(R Z1812 u103 103),(R (R Z3262 u119 119) u128 128),(R (R Z4752 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z5510,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1103 21),(R (R Z7121 u44 44) u108 108),(R u21 Z1103 21),(R u21 Z1103 21)⟩,Z2329,Z3663⟩,⟨⟨Z489,(R Z6166 u128 128),Z489,Z489⟩,⟨(R u27 Z1403 27),(R Z7350 u118 118),(R u27 Z1403 27),(R u27 Z1403 27)⟩,(R (R Z2588 u116 116) u118 118),(R (R Z4014 u8 8) u72 72)⟩,⟨⟨Z678,Z6722,Z678,Z678⟩,⟨(R u27 Z1560 27),(R Z7756 u118 118),(R u27 Z1560 27),(R u27 Z1560 27)⟩,(R u121 Z2979 121),Z4472⟩,⟨⟨Z777,Z6936,Z777,Z777⟩,(R u37 Z1882 37),Z3337,(R (R Z4810 u8 8) u72 72)⟩⟩,⟨⟨⟨Z182,Z5710,Z182,Z182⟩,⟨(R u88 Z1229 88),(R (R (R Z7155 u44 44) u108 108) u118 118),(R u88 Z1229 88),(R u88 Z1229 88)⟩,(R Z2376 u102 102),Z3756⟩,⟨⟨(R u27 Z531 27),Z6326,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R Z1495 u85 85),(R (R Z7394 u116 116) u128 128),(R Z1495 u85 85),(R Z1495 u85 85)⟩,Z2663,Z4088⟩,⟨⟨Z699,(R Z6760 u116 116),Z699,Z699⟩,⟨(R Z1628 u24 24),(R (R (R Z7819 u44 44) u108 108) u116 116),(R Z1628 u24 24),(R Z1628 u24 24)⟩,(R (R Z3101 u108 108) u128 128),Z4556⟩,⟨⟨(R Z824 u72 72),Z6996,(R Z824 u72 72),(R Z824 u72 72)⟩,(R u104 (R (R (R Z2059 u72 72) u102 102) u103 103) 104),Z3386,(R (R Z4887 u8 8) u72 72)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4902 u8 8) u72 72),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z830,(R (R Z7002 u44 44) u108 108),Z830,Z830⟩,(R u121 Z2100 121),Z3432⟩,⟨⟨Z191,Z5854,Z191,Z191⟩,⟨(R u120 (R u88 Z1242 88) 120),(R (R Z7171 u118 118) u128 128),(R u120 (R u88 Z1242 88) 120),(R u120 (R u88 Z1242 88) 120)⟩,Z2382,Z3789⟩,⟨⟨(R u91 Z550 91),Z6498,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨Z1501,Z7444,Z1501,Z1501⟩,(R u37 Z2703 37),Z4142⟩,⟨⟨Z705,(R Z6778 u128 128),Z705,Z705⟩,⟨(R u88 Z1643 88),(R (R (R Z7824 u44 44) u108 108) u118 118),(R u88 Z1643 88),(R u88 Z1643 88)⟩,(R u121 Z3136 121),Z4588⟩⟩,⟨⟨⟨(R u65 Z29 65),Z5306,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u27 Z954 27),(R Z7027 u116 116),(R u27 Z954 27),(R u27 Z954 27)⟩,(R Z2167 u108 108),Z3525⟩,⟨⟨Z317,Z6040,Z317,Z317⟩,⟨(R u82 Z1347 82),(R Z7246 u119 119),(R u82 Z1347 82),(R u82 Z1347 82)⟩,(R Z2434 u103 103),Z3840⟩,⟨⟨Z612,(R (R Z6636 u44 44) u108 108),Z612,Z612⟩,⟨Z1517,(R Z7694 u118 118),Z1517,Z1517⟩,(R u121 Z2930 121),Z4220⟩,⟨⟨Z726,(R Z6870 u116 116),Z726,Z726⟩,Z1752,Z3203,Z4692⟩⟩,⟨⟨⟨(R u65 Z65 65),Z5461,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u88 (R u82 Z1027 82) 88),(R Z7066 u119 119),(R u88 (R u82 Z1027 82) 88),(R u88 (R u82 Z1027 82) 88)⟩,(R u37 Z2291 37),Z3635⟩,⟨⟨(R u65 Z441 65),(R Z6096 u119 119),(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1391 91),(R Z7280 u118 118),(R u91 Z1391 91),(R u91 Z1391 91)⟩,(R u121 Z2523 121),(R (R Z3982 u8 8) u72 72)⟩,⟨⟨Z666,(R (R Z6694 u116 116) u119 119),Z666,Z666⟩,⟨Z1544,(R (R Z7734 u44 44) u108 108),Z1544,Z1544⟩,(R u57 Z2947 57),Z4368⟩,⟨⟨Z763,(R Z6915 u119 119),Z763,Z763⟩,Z1821,Z3271,(R (R Z4766 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z5530,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u88 (R u82 Z1133 82) 88),(R Z7133 u116 116),(R u88 (R u82 Z1133 82) 88),(R u88 (R u82 Z1133 82) 88)⟩,Z2348,Z3708⟩,⟨⟨Z501,(R Z6217 u116 116),Z501,Z501⟩,⟨(R u91 Z1427 91),(R Z7366 u116 116),(R u91 Z1427 91),(R u91 Z1427 91)⟩,(R (R Z2642 u116 116) u119 119),(R (R Z4026 u8 8) u72 72)⟩,⟨⟨Z684,Z6732,Z684,Z684⟩,⟨(R u91 Z1585 91),(R (R (R Z7778 u44 44) u108 108) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,(R u57 (R u27 Z3014 27) 57),Z4520⟩,⟨⟨Z787,(R Z6944 u119 119),Z787,Z787⟩,(R u101 Z1899 101),Z3353,(R (R Z4856 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z5085,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u82 Z913 82),(R Z7007 u119 119),(R u82 Z913 82),(R u82 Z913 82)⟩,Z2134,Z3443⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z5986,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z7179,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,Z2403,Z3813⟩,⟨⟨(R u91 Z558 91),(R Z6526 u119 119),(R u91 Z558 91),(R u91 Z558 91)⟩,⟨Z1505,(R Z7457 u116 116),Z1505,Z1505⟩,(R (R (R Z2748 u85 85) u118 118) u119 119),Z4156⟩,⟨⟨Z710,(R Z6835 u116 116),Z710,Z710⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R (R (R Z7828 u44 44) u108 108) u116 116) u119 119),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,(R u121 Z3143 121),Z4616⟩⟩,⟨⟨⟨(R u65 Z33 65),Z5338,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u91 Z977 91),(R (R Z7033 u116 116) u128 128),(R u91 Z977 91),(R u91 Z977 91)⟩,(R Z2193 u44 44),Z3569⟩,⟨⟨(R (R Z323 u5 5) u8 8),Z6064,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨Z1356,(R Z7254 u118 118),Z1356,Z1356⟩,Z2445,Z3861⟩,⟨⟨(R Z616 u108 108),(R (R (R Z6640 u44 44) u108 108) u116 116),(R Z616 u108 108),(R Z616 u108 108)⟩,⟨Z1524,(R Z7702 u118 118),Z1524,Z1524⟩,(R u121 Z2934 121),Z4250⟩,⟨⟨Z733,(R (R Z6879 u116 116) u119 119),Z733,Z733⟩,Z1762,(R Z3209 u118 118),Z4722⟩⟩,⟨⟨⟨(R u82 (R u65 Z69 65) 82),Z5472,(R u82 (R u65 Z69 65) 82),(R u82 (R u65 Z69 65) 82)⟩,⟨(R u21 Z1047 21),Z7073,(R u21 Z1047 21),(R u21 Z1047 21)⟩,(R u101 Z2311 101),Z3642⟩,⟨⟨Z472,Z6128,Z472,Z472⟩,⟨(R u27 Z1396 27),(R (R Z7290 u118 118) u119 119),(R u27 Z1396 27),(R u27 Z1396 27)⟩,Z2541,(R (R Z3994 u8 8) u72 72)⟩,⟨⟨Z671,(R (R Z6699 u116 116) u128 128),Z671,Z671⟩,⟨Z1548,(R (R Z7748 u44 44) u108 108),Z1548,Z1548⟩,(R u57 Z2956 57),Z4424⟩,⟨⟨Z770,Z6923,Z770,Z770⟩,(R (R Z1843 u40 40) u44 44),Z3280,(R (R Z4784 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z5579,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u21 Z1160 21),(R (R Z7138 u44 44) u108 108),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R Z2354 u38 38),Z3742⟩,⟨⟨Z508,Z6234,Z508,Z508⟩,⟨Z1446,(R (R (R Z7379 u44 44) u108 108) u116 116),Z1446,Z1446⟩,Z2650,(R (R Z4042 u8 8) u72 72)⟩,⟨⟨Z688,(R Z6745 u118 118),Z688,Z688⟩,⟨(R u91 Z1592 91),(R Z7783 u116 116),(R u91 Z1592 91),(R u91 Z1592 91)⟩,(R u121 (R u91 Z3040 91) 121),Z4536⟩,⟨⟨Z804,Z6986,Z804,Z804⟩,(R u37 Z1969 37),Z3375,(R (R Z4866 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5104,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u82 Z930 82),(R (R (R Z7018 u44 44) u108 108) u116 116),(R u82 Z930 82),(R u82 Z930 82)⟩,Z2150,Z3456⟩,⟨⟨(R (R (R Z270 u5 5) u8 8) u38 38),(R Z6018 u118 118),(R (R (R Z270 u5 5) u8 8) u38 38),(R (R (R Z270 u5 5) u8 8) u38 38)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z7192,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,Z2414,Z3820⟩,⟨⟨(R Z588 u44 44),(R (R Z6544 u44 44) u108 108),(R Z588 u44 44),(R Z588 u44 44)⟩,⟨Z1509,(R (R (R Z7471 u44 44) u108 108) u118 118),Z1509,Z1509⟩,(R (R Z2776 u38 38) u56 56),Z4182⟩,⟨⟨Z715,(R Z6853 u118 118),Z715,Z715⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R (R (R Z7832 u44 44) u108 108) u119 119) u128 128),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z3158,Z4662⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5420,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z989,Z7048,Z989,Z989⟩,(R Z2220 u108 108),Z3603⟩,⟨⟨(R (R Z348 u72 72) u103 103),(R (R Z6076 u44 44) u108 108),(R (R Z348 u72 72) u103 103),(R (R Z348 u72 72) u103 103)⟩,⟨(R u91 Z1380 91),(R Z7264 u128 128),(R u91 Z1380 91),(R u91 Z1380 91)⟩,(R u104 Z2463 104),Z3874⟩,⟨⟨(R Z639 u5 5),(R (R (R Z6644 u44 44) u108 108) u118 118),(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1532,(R (R (R Z7715 u44 44) u108 108) u118 118),Z1532,Z1532⟩,(R u121 Z2938 121),Z4308⟩,⟨⟨Z753,(R (R Z6894 u44 44) u108 108),Z753,Z753⟩,Z1787,(R (R Z3258 u119 119) u128 128),Z4732⟩⟩,⟨⟨⟨(R u1 Z89 1),Z5507,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R Z7079 u118 118),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,(R u101 Z2320 101),Z3651⟩,⟨⟨Z481,(R (R Z6143 u44 44) u108 108),Z481,Z481⟩,⟨(R u27 Z1400 27),Z7343,(R u27 Z1400 27),(R u27 Z1400 27)⟩,(R Z2565 u18 18),(R (R Z4008 u8 8) u72 72)⟩,⟨⟨Z675,(R (R Z6706 u118 118) u128 128),Z675,Z675⟩,⟨(R u27 Z1554 27),(R (R (R Z7752 u44 44) u108 108) u119 119),(R u27 Z1554 27),(R u27 Z1554 27)⟩,(R u121 Z2976 121),Z4460⟩,⟨⟨Z774,(R Z6928 u116 116),Z774,Z774⟩,(R u104 Z1857 104),Z3322,(R (R Z4801 u8 8) u72 72)⟩⟩,⟨⟨⟨(R Z164 u8 8),Z5596,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u88 Z1182 88),(R (R Z7152 u44 44) u108 108),(R u88 Z1182 88),(R u88 Z1182 88)⟩,Z2368,Z3750⟩,⟨⟨Z512,(R (R Z6268 u44 44) u108 108),Z512,Z512⟩,⟨Z1476,(R Z7384 u116 116),Z1476,Z1476⟩,Z2657,Z4072⟩,⟨⟨Z694,Z6755,Z694,Z694⟩,⟨Z1606,(R (R Z7792 u116 116) u119 119),Z1606,Z1606⟩,(R Z3076 u44 44),Z4548⟩,⟨⟨Z810,Z6992,Z810,Z810⟩,(R u37 Z1973 37),Z3382,(R (R Z4882 u8 8) u72 72)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5152,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u82 Z934 82),Z7022,(R u82 Z934 82),(R u82 Z934 82)⟩,Z2163,Z3517⟩,⟨⟨(R (R Z295 u72 72) u102 102),Z6030,(R (R Z295 u72 72) u102 102),(R (R Z295 u72 72) u102 102)⟩,⟨Z1330,Z7238,Z1330,Z1330⟩,(R Z2429 u103 103),Z3824⟩,⟨⟨Z602,(R Z6586 u116 116),Z602,Z602⟩,⟨Z1513,(R Z7476 u118 118),Z1513,Z1513⟩,(R Z2827 u56 56),Z4204⟩,⟨⟨Z721,(R (R (R Z6865 u44 44) u108 108) u116 116),Z721,Z721⟩,⟨(R Z1733 u38 38),(R (R Z7840 u118 118) u119 119),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z3174,Z4670⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5432,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1014 u24 24),Z7058,(R Z1014 u24 24),(R Z1014 u24 24)⟩,(R u37 Z2281 37),Z3616⟩,⟨⟨Z406,(R Z6088 u116 116),Z406,Z406⟩,⟨(R u91 Z1384 91),(R (R (R Z7275 u44 44) u108 108) u118 118),(R u91 Z1384 91),(R u91 Z1384 91)⟩,(R (R Z2484 u108 108) u128 128),(R (R Z3895 u8 8) u72 72)⟩,⟨⟨Z647,(R (R (R Z6648 u44 44) u108 108) u119 119),Z647,Z647⟩,⟨Z1538,(R Z7720 u118 118),Z1538,Z1538⟩,(R u121 Z2942 121),Z4358⟩,⟨⟨Z758,Z6908,Z758,Z758⟩,(R Z1813 u103 103),Z3265,(R (R Z4753 u8 8) u72 72)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5518,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1104 21),(R Z7124 u116 116),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2336,Z3665⟩,⟨⟨Z491,Z6174,Z491,Z491⟩,⟨(R u91 Z1421 91),(R Z7351 u119 119),(R u91 Z1421 91),(R u91 Z1421 91)⟩,Z2594,(R (R Z4016 u8 8) u72 72)⟩,⟨⟨Z679,(R (R Z6724 u44 44) u108 108),Z679,Z679⟩,⟨(R u27 Z1565 27),(R Z7757 u119 119),(R u27 Z1565 27),(R u27 Z1565 27)⟩,(R u121 Z2980 121),Z4480⟩,⟨⟨Z778,Z6937,Z778,Z778⟩,(R u37 Z1883 37),Z3339,(R (R Z4811 u8 8) u72 72)⟩⟩,⟨⟨⟨Z187,Z5771,Z187,Z187⟩,⟨(R u120 (R u88 Z1231 88) 120),(R (R (R Z7156 u44 44) u108 108) u119 119),(R u120 (R u88 Z1231 88) 120),(R u120 (R u88 Z1231 88) 120)⟩,(R Z2377 u102 102),Z3757⟩,⟨⟨(R u91 Z541 91),(R Z6333 u116 116),(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1496,Z7434,Z1496,Z1496⟩,Z2667,Z4112⟩,⟨⟨Z700,(R Z6762 u119 119),Z700,Z700⟩,⟨Z1629,(R (R (R Z7820 u44 44) u108 108) u118 118),Z1629,Z1629⟩,(R (R Z3102 u108 108) u116 116),Z4560⟩,⟨⟨(R Z825 u72 72),(R Z6997 u116 116),(R Z825 u72 72),(R Z825 u72 72)⟩,(R u57 Z2067 57),Z3388,(R (R Z4888 u8 8) u72 72)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20185 ok20185)
