import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1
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
private def s12678 : Store4 := (node (node (node (node (node (lf 57349) (lf 33539064504365) (lf 3277077) (lf 1071941381092376602)) (node (lf 95668115988614) (lf 876635) (lf 3178861) (lf 1153030364848816198)) (node (lf 855771350710796430) (lf 8657838161) (lf 8412724190796216795166) (lf 855771350710796430)) (node (lf 103915728511141) (lf 2023603) (lf 135802974240838) (lf 103915728511141))) (node (node (lf 4630585349) (lf 12819325087) (lf 3260709) (lf 846773491532791856)) (node (lf 10671546515) (lf 14295916691) (lf 711652313672171544) (lf 10671546515)) (node (lf 1017911383462019235) (lf 1892455) (lf 806229004821676040) (lf 1017911383462019235)) (node (lf 97318524493969) (lf 2089207) (lf 693629114774667272) (lf 97318524493969))) (node (node (lf 13355835527) (lf 1153027620231151792) (lf 3178821) (lf 891816085681651772)) (node (lf 10404369013426501156891) (lf 16711868569) (lf 900818891184865332) (lf 10404369013426501156891)) (node (lf 15503515811) (lf 909419) (lf 806234503587856410) (lf 15503515811)) (node (lf 1098979476296319140) (lf 140754468896956) (lf 1152996279988125704) (lf 1098979476296319140))) (node (node (lf 11611119761) (lf 44535120453701) (lf 3244369) (lf 140746078945348)) (node (lf 6241624093) (lf 12839492372788973043740) (lf 6346391615862070296604) (lf 6241624093)) (node (lf 828759099802173604) (lf 909393) (lf 98418102599728) (lf 828759099802173604)) (node (lf 8120639541) (lf 3547567) (lf 78072573984782) (lf 8120639541)))) (node (node (node (lf 548871) (lf 35738221977629) (lf 3195163) (lf 90166128050212)) (node (lf 11879456905) (lf 7449747535) (lf 3285391) (lf 140746079043664)) (node (lf 6509813785) (lf 6913024035) (lf 9298185928430976794668) (lf 6509813785)) (node (lf 1433647) (lf 1859763) (lf 12013240400) (lf 1433647))) (node (node (lf 1122437) (lf 17114325151) (lf 3195179) (lf 891809488611885104)) (node (lf 14429642887) (lf 7852433477) (lf 900803498022076440) (lf 14429642887)) (node (lf 88255274414894044026257412) (lf 1108016365720846502) (lf 98415418048520) (lf 88255274414894044026257412)) (node (lf 864788446778294416) (lf 17249018041) (lf 792708308456046600) (lf 864788446778294416))) (node (node (lf 9740061028098481635332) (lf 11953868501719538221060) (lf 3293509) (lf 103361341423676)) (node (lf 86871888846994) (lf 16711950537) (lf 1135012668878323776) (lf 86871888846994)) (node (lf 26940786647049) (lf 8389501029) (lf 98416626204698) (lf 26940786647049)) (node (lf 1564857) (lf 140203773386943) (lf 738668409583337486) (lf 1564857))) (node (node (lf 1417349) (lf 44535120453641) (lf 3408215) (lf 1071978764487606340)) (node (lf 1302559) (lf 105784551419033653416149022) (lf 7822194192156302082076) (lf 1302559)) (node (lf 1342130966160048162) (lf 892977) (lf 103366106153020) (lf 1342130966160048162)) (node (lf 12953526441) (lf 3260681) (lf 738675006653104154) (lf 12953526441)))) (node (node (node (lf 9518817198302440767492) (lf 68723570745373) (lf 3326235) (lf 90166128148516)) (node (lf 5704687641) (lf 5302181903) (lf 3252619) (lf 130849266565200)) (node (lf 1297089471254331416) (lf 7315693637) (lf 8412616123096857378880) (lf 1297089471254331416)) (node (lf 97318524477583) (lf 7852433461) (lf 122057803939932) (lf 97318524477583))) (node (node (lf 1006706695) (lf 8657575993) (lf 3326251) (lf 96764271657008)) (node (lf 466969) (lf 12618104422856248672326) (lf 1026904287588679704) (lf 466969)) (node (lf 8412490009117514285188) (lf 991335) (lf 135798813491208) (lf 8412490009117514285188)) (node (lf 1466531) (lf 2072701) (lf 74772159954952) (lf 1466531))) (node (node (lf 9740205152083657170948) (lf 98530627489893313900199942) (lf 3162443) (lf 1153024867290677308)) (node (lf 237595) (lf 1117015867118911640) (lf 1135032460087623780) (lf 237595)) (node (lf 97318121824421) (lf 16040902830) (lf 98417297195044) (lf 97318121824421)) (node (lf 1466535) (lf 1157564759124410592) (lf 846754800640425998) (lf 1466535))) (node (node (lf 1216014782356905990) (lf 4899512329) (lf 3244381) (lf 999907975236288582)) (node (lf 4228112399) (lf 139652943757470) (lf 6862999529118679597084) (lf 4228112399)) (node (lf 4094042157) (lf 663601) (lf 12013142084) (lf 4094042157)) (node (lf 16711622825) (lf 3211535) (lf 1071941381092048922) (lf 16711622825)))) (node (node (node (lf 1335431) (lf 4362592315) (lf 3277089) (lf 1153011673150914596)) (node (lf 10182981059645553180690) (lf 6510223439) (lf 3219847) (lf 1153043558988234844)) (node (lf 1335331) (lf 16376439010) (lf 8412724220483030745172) (lf 1335331)) (node (lf 131403519221903) (lf 16443416757) (lf 135804585082974) (lf 131403519221903))) (node (node (lf 10134560903) (lf 106115557171377) (lf 3277117) (lf 999895881548021808)) (node (lf 1269787) (lf 9076798001593970114710) (lf 774704907478728732) (lf 1269787)) (node (lf 11342766243) (lf 827465) (lf 1071955126732570632) (lf 11342766243)) (node (lf 93091568025198314593337380) (lf 68726792364093) (lf 74772965359624) (lf 93091568025198314593337380))) (node (node (lf 7379454313395251101828) (lf 126457260597382) (lf 3293515) (lf 6174670916)) (node (lf 6241361947) (lf 6107586587) (lf 6862963498122637312024) (lf 6241361947)) (node (lf 97318121808009) (lf 909421) (lf 98418102403120) (lf 97318121808009)) (node (lf 1368215) (lf 1157563659344150720) (lf 891790796914212878) (lf 1368215))) (node (node (lf 96217938927759) (lf 745551) (lf 3162463) (lf 108858899660870)) (node (lf 105014032031887) (lf 6510338129) (lf 9298059818845317169180) (lf 105014032031887)) (node (lf 7315365933) (lf 2056437) (lf 122057803939908) (lf 7315365933)) (node (lf 1126004372998078618) (lf 3326223) (lf 84669643751450) (lf 1126004372998078618))))) (node (node (node (node (lf 155653) (lf 68723570860085) (lf 3293461) (lf 792723699739787300)) (node (lf 9731956873) (lf 1486246157188972610) (lf 3244397) (lf 122052099670096)) (node (lf 999886538786652302) (lf 17248821471) (lf 8412526040109193527340) (lf 999886538786652302)) (node (lf 11879686309) (lf 2056419) (lf 108863664390214) (lf 11879686309))) (node (node (lf 303109) (lf 17114325179) (lf 3309861) (lf 846773493143404592)) (node (lf 14429642899) (lf 14430134419) (lf 783709907710230552) (lf 14429642899)) (node (lf 1351717) (lf 7449927751) (lf 806234502379896840) (lf 1351717)) (node (lf 797232803100295312) (lf 2023655) (lf 738665110243147784) (lf 797232803100295312))) (node (node (lf 13355901063) (lf 1153027620096901296) (lf 3195205) (lf 891816087560699964)) (node (lf 10404369013426366930962) (lf 15101239497) (lf 1135006071808557108) (lf 10404369013426366930962)) (node (lf 11745419399) (lf 8389501035) (lf 98416626008090) (lf 11745419399)) (node (lf 1098981675319574692) (lf 2089087) (lf 74774039199752) (lf 1098981675319574692))) (node (node (lf 1286289) (lf 4899528773) (lf 3260753) (lf 7248511044)) (node (lf 6241624093) (lf 12839492374438441811996) (lf 6641602571436743295004) (lf 6241624093)) (node (lf 828755251310133384) (lf 909361) (lf 103366106054716) (lf 828755251310133384)) (node (lf 12953526453) (lf 3178761) (lf 1071934784022380558) (lf 12953526453)))) (node (node (node (lf 286739) (lf 68723839311925) (lf 3244315) (lf 90167201792036)) (node (lf 1204243) (lf 5436465167) (lf 3309935) (lf 122053039210576)) (node (lf 4362313753) (lf 15504023779) (lf 9297996781644673400884) (lf 4362313753)) (node (lf 3288719375) (lf 1728691) (lf 12013371472) (lf 3288719375))) (node (node (lf 11074084997) (lf 1581121) (lf 3244331) (lf 891809490490933296)) (node (lf 1253401) (lf 12544308438262509879364) (lf 954846693550620696) (lf 1253401)) (node (lf 88255274414894044227608580) (lf 1108012517094375590) (lf 891811141637423112) (lf 88255274414894044227608580)) (node (lf 434227) (lf 8523833403) (lf 846751502105542664) (lf 434227))) (node (node (lf 9740205143286557491204) (lf 11953940559313576148996) (lf 3342661) (lf 1071960072789819452)) (node (lf 102265051635858) (lf 15101141145) (lf 1026930675867746376) (lf 102265051635858)) (node (lf 3288670245) (lf 13429788191944845590572) (lf 98416626335770) (lf 3288670245)) (node (lf 1515687) (lf 9445881521099734106302) (lf 6936768483318561112078) (lf 1515687))) (node (node (lf 1417373) (lf 4899528713) (lf 3539287) (lf 130849266565188)) (node (lf 2080595983) (lf 139653010940118) (lf 8264916049926136627228) (lf 2080595983)) (node (lf 1342130966965370924) (lf 8657936433) (lf 103362079621180) (lf 1342130966965370924)) (node (lf 12953526425) (lf 3293449) (lf 792718204060696602) (lf 12953526425)))) (node (node (node (lf 1106053) (lf 95509714830349899919622172) (lf 3178785) (lf 999889283538616356)) (node (lf 5704687645) (lf 7449862223) (lf 3408249) (lf 140746079174736)) (node (lf 10625756967207314882584) (lf 7315693605) (lf 8486529204579442917448) (lf 10625756967207314882584)) (node (lf 131403519221927) (lf 16980549813) (lf 12013371484) (lf 131403519221927))) (node (node (lf 4764803079) (lf 8657575985) (lf 3522869) (lf 1071953475720052784)) (node (lf 10268893321) (lf 12618104422856248672278) (lf 1116976280136253464) (lf 10268893321)) (node (lf 8412526037914533249156) (lf 843849) (lf 98415418245128) (lf 8412526037914533249156)) (node (lf 1466515) (lf 70926889492573) (lf 74774039003144) (lf 1466515))) (node (node (lf 110512261111941) (lf 98531217785703672605851654) (lf 3195211) (lf 108857020432452)) (node (lf 4093878299) (lf 6376104027) (lf 6346382606463792283672) (lf 4093878299)) (node (lf 92919941079177) (lf 17047609518) (lf 98417297293348) (lf 92919941079177)) (node (lf 1466519) (lf 1157564759124410560) (lf 846754802519474190) (lf 1466519))) (node (node (lf 1216014783430647814) (lf 5436416009) (lf 3277149) (lf 108858899562566)) (node (lf 6375596047) (lf 1843297) (lf 9297969746852769595420) (lf 6375596047)) (node (lf 7315267629) (lf 8657707057) (lf 7986610244) (lf 7315267629)) (node (lf 4094124059) (lf 3244303) (lf 891797393983979546) (lf 4094124059)))) (node (node (node (lf 89070240841860) (lf 12953575611) (lf 3326241) (lf 90167201988644)) (node (lf 10182981059645553131524) (lf 1513262256791076936) (lf 3416479) (lf 130849266565212)) (node (lf 303139) (lf 15369781412) (lf 9298185950421209350228) (lf 303139)) (node (lf 131403384938639) (lf 991351) (lf 130853897093228) (lf 131403384938639))) (node (node (lf 13355786375) (lf 141300197728433) (lf 3350935) (lf 1153018270220910640)) (node (lf 50031738740763) (lf 14430150809) (lf 810733704497758236) (lf 50031738740763)) (node (lf 11745435815) (lf 991305) (lf 806241099852414990) (lf 11745435815)) (node (lf 103916265447589) (lf 140754468946164) (lf 999873890375827464) (lf 103916265447589))) (node (node (lf 7379454317793297612932) (lf 1035945575462789254) (lf 3342667) (lf 122052099571780)) (node (lf 51131384569883) (lf 8255135771) (lf 7084324427007554584600) (lf 51131384569883)) (node (lf 101716168319113) (lf 7449976913) (lf 891811144321777712) (lf 101716168319113)) (node (lf 2023591) (lf 3162371) (lf 8191246159524894654478) (lf 2023591))) (node (node (lf 86871083442310) (lf 876623) (lf 3211615) (lf 999907976175927366)) (node (lf 122606218076303) (lf 8657838175) (lf 8412490003615593103390) (lf 122606218076303)) (node (lf 33538393350181) (lf 2007267) (lf 12013371460) (lf 33538393350181)) (node (lf 1548349) (lf 3178773) (lf 1071941381092147226) (lf 1548349))))) (node (node (node (node (lf 155655) (lf 33539064438813) (lf 3326229) (lf 792723701618835492)) (node (lf 11879456911) (lf 5436465223) (lf 3309933) (lf 7248511056)) (node (lf 999903581552459926) (lf 17181712606) (lf 9298023798844391161900) (lf 999903581552459926)) (node (lf 12685025453) (lf 2056371) (lf 108863664521286) (lf 12685025453))) (node (node (lf 565253) (lf 12819226783) (lf 3326245) (lf 96762392510512)) (node (lf 10671546503) (lf 1744981) (lf 810731505474502680) (lf 10671546503)) (node (lf 88253503491431971867082756) (lf 131407143526599) (lf 806241099449761800) (lf 88253503491431971867082756)) (node (lf 864788446912544912) (lf 2023639) (lf 738665111048454152) (lf 864788446912544912))) (node (node (lf 13356032135) (lf 565315) (lf 3227973) (lf 103360267681852)) (node (lf 87421711769747) (lf 15101239449) (lf 864793392700719162) (lf 87421711769747)) (node (lf 15503581351) (lf 59930565189677) (lf 891811142845382682) (lf 15503581351)) (node (lf 93696104730989123072213014) (lf 141304358887647) (lf 693632413309550606) (lf 93696104730989123072213014))) (node (node (lf 11611119749) (lf 40136939708425) (lf 3342673) (lf 130849266434116)) (node (lf 12684861595) (lf 1826911) (lf 6862963500321660567580) (lf 12684861595)) (node (lf 3959808035) (lf 1056877) (lf 891816092325429308) (lf 3959808035)) (node (lf 12416622761) (lf 3211529) (lf 1152999578523009038) (lf 12416622761)))) (node (node (node (lf 548883) (lf 33538661785629) (lf 3277083) (lf 1071946878650187812)) (node (lf 221203) (lf 6375989319) (lf 3391859) (lf 1071978764487606352)) (node (lf 6510092317) (lf 15504007331) (lf 8265006135112823734324) (lf 6510092317)) (node (lf 3154436111) (lf 8121131061) (lf 16576774224) (lf 3154436111))) (node (node (lf 1351813) (lf 4362575921) (lf 3260715) (lf 96763197915184)) (node (lf 204823) (lf 16376307922) (lf 963853892805378072) (lf 204823)) (node (lf 6641602578041397330052) (lf 1108016365720617126) (lf 1112497968739041288) (lf 6641602578041397330052)) (node (lf 1482931) (lf 17114833147) (lf 846751503984590856) (lf 1482931))) (node (node (lf 9740205152082650513412) (lf 11953940565910645915652) (lf 3162439) (lf 1153024867290447932)) (node (lf 102265185853586) (lf 1117015867253227672) (lf 1026943870007279712) (lf 102265185853586)) (node (lf 2751766537) (lf 110621361574202983892762670) (lf 1071955127940530202) (lf 2751766537)) (node (lf 1515671) (lf 9408965512754617893054) (lf 792711605111881742) (lf 1515671))) (node (node (lf 94568470151300) (lf 5436416069) (lf 3178845) (lf 140746079174724)) (node (lf 6375596059) (lf 123160269340830) (lf 8412490002516081475612) (lf 6375596059)) (node (lf 1342130966965354530) (lf 7315529777) (lf 108863664209988) (lf 1342130966965354530)) (node (lf 16711688377) (lf 3326217) (lf 846761397710192666) (lf 16711688377)))) (node (node (node (lf 1335429) (lf 9298023808194401697964) (lf 3211553) (lf 90167201890340)) (node (lf 10182836931263069306884) (lf 6375989263) (lf 3539321) (lf 1153052355081388112)) (node (lf 1297089473536049180) (lf 6778560549) (lf 9150611991234194735176) (lf 1297089473536049180)) (node (lf 105015240155279) (lf 16443547861) (lf 16576774236) (lf 105015240155279))) (node (node (lf 4764852231) (lf 96718788228421268288241712) (lf 3522871) (lf 1153018270220681264)) (node (lf 12416393353) (lf 14967038151) (lf 1143997877900525592) (lf 12416393353)) (node (lf 8412526040113556504708) (lf 843817) (lf 999897532694511624) (lf 8412526040113556504708)) (node (lf 1482805) (lf 70926889492541) (lf 891787498379329544) (lf 1482805))) (node (node (lf 6198790635083801870468) (lf 126458200129735) (lf 3244363) (lf 108858899480644)) (node (lf 6241361947) (lf 6241869851) (lf 8412471985918548705304) (lf 6241361947)) (node (lf 97318121824393) (lf 139654017630382) (lf 98417297424420) (lf 97318121824393)) (node (lf 1564839) (lf 1157564759124213952) (lf 78070694838286) (lf 1564839))) (node (node (lf 1216014783430770703) (lf 13490512009) (lf 3293533) (lf 1071965570347958342)) (node (lf 52228882915343) (lf 53332690051153) (lf 9297996768450533867548) (lf 52228882915343)) (node (lf 4094009381) (lf 111830139851395718072385586) (lf 16576544836) (lf 4094009381)) (node (lf 855787295844221082) (lf 3260687) (lf 84668570009626) (lf 855787295844221082)))) (node (node (node (lf 73733) (lf 12953575599) (lf 3178789) (lf 999889284478255140)) (node (lf 10182981059645553180676) (lf 5839167571) (lf 83572547936280) (lf 1071978764487721054)) (node (lf 11208532131) (lf 134155788370084) (lf 9298185957018279116896) (lf 11208532131)) (node (lf 1450033) (lf 974935) (lf 135805658841196) (lf 1450033))) (node (node (lf 10134610055) (lf 141300197695665) (lf 3522881) (lf 103359462277180)) (node (lf 10404224882845128286226) (lf 15101255881) (lf 1026906486611935260) (lf 10404224882845128286226)) (node (lf 11342766215) (lf 7449976939) (lf 98415820800014) (lf 11342766215)) (node (lf 846777897163571364) (lf 140754468946108) (lf 74774039101448) (lf 846777897163571364))) (node (node (lf 7379454317793767399558) (lf 126458200121478) (lf 3178833) (lf 7248412740)) (node (lf 499741) (lf 12839366271999406669852) (lf 8412490000317058220056) (lf 499741)) (node (lf 101716705222793) (lf 7449976881) (lf 98418102501424) (lf 101716705222793)) (node (lf 9076653869361316282518) (lf 3195139) (lf 78071500242958) (lf 9076653869361316282518))) (node (node (lf 95667176464518) (lf 745539) (lf 3318163) (lf 8781650087062056714310)) (node (lf 122606218043535) (lf 6510321745) (lf 6862999530218191224862) (lf 122606218043535)) (node (lf 59926672416805) (lf 2007219) (lf 135805658841156) (lf 59926672416805)) (node (lf 35738222026805) (lf 3195157) (lf 1153006175592775706) (lf 35738222026805))))) (node (node (node (node (lf 286727) (lf 68723570860077) (lf 3162395) (lf 90165322743844)) (node (lf 97316511015049) (lf 6376005711) (lf 3342701) (lf 130849266434128)) (node (lf 999903581552459918) (lf 1859683) (lf 9298113870836938735660) (lf 999903581552459918)) (node (lf 12684992677) (lf 1859795) (lf 1071965574978715718) (lf 12684992677))) (node (node (lf 4630814725) (lf 17114325167) (lf 3162411) (lf 96764271558704)) (node (lf 14429708439) (lf 6241820741) (lf 837753103238774808) (lf 14429708439)) (node (lf 88255274378863047984037892) (lf 131407143297191) (lf 846775145363636232) (lf 88255274378863047984037892)) (node (lf 864788446912512144) (lf 13872528070710259515448) (lf 792708306576998408) (lf 864788446912512144))) (node (node (lf 1122313) (lf 581699) (lf 3260741) (lf 999902477678149692)) (node (lf 102815008792731) (lf 14295834777) (lf 1026926277821235264) (lf 102815008792731)) (node (lf 1384489) (lf 68726792478765) (lf 98416626106394) (lf 1384489)) (node (lf 1515699) (lf 141304358887615) (lf 738668408778031118) (lf 1515699))) (node (node (lf 1286277) (lf 5436416071) (lf 3391829) (lf 122053039210564)) (node (lf 12617752730) (lf 53332690001951) (lf 7379472334386467536924) (lf 12617752730)) (node (lf 1342104577880981538) (lf 893009) (lf 103359462211635) (lf 1342104577880981538)) (node (lf 12416622745) (lf 3227913) (lf 78072574083086) (lf 12416622745)))) (node (node (node (lf 548899) (lf 68723570810925) (lf 3293467) (lf 891802891542118436)) (node (lf 945853788618670227) (lf 7449731143) (lf 3539315) (lf 1153043558988234832)) (node (lf 1297071879068287000) (lf 1876069) (lf 8412616116499787612212) (lf 1297071879068287000)) (node (lf 7449468943) (lf 7852564565) (lf 135805658841168) (lf 7449468943))) (node (node (lf 1105927) (lf 8657575997) (lf 3309867) (lf 999895880608383024)) (node (lf 204809) (lf 1761367) (lf 1008889889079164952) (lf 204809)) (node (lf 8412526040113757855906) (lf 843877) (lf 98415418146824) (lf 8412526040113757855906)) (node (lf 1532083) (lf 17114816699) (lf 891787497708224520) (lf 1532083))) (node (node (lf 9740205152083657170950) (lf 1630279) (lf 3227975) (lf 103361341521980)) (node (lf 1286173) (lf 1117015867253129368) (lf 1035953268285292644) (lf 1286173)) (node (lf 3288670217) (lf 17047609574) (lf 1112519960179884058) (lf 3288670217)) (node (lf 1564851) (lf 2105473) (lf 792711606990929934) (lf 1564851))) (node (node (lf 1171471) (lf 44535120437257) (lf 3195229) (lf 108857825820742)) (node (lf 2080563215) (lf 139653010940062) (lf 9297933718055750565916) (lf 2080563215)) (node (lf 3288703013) (lf 1056849) (lf 5369266227) (lf 3288703013)) (node (lf 12416524441) (lf 3162383) (lf 84667764604954) (lf 12416524441)))) (node (node (node (lf 1204359) (lf 9298010295745849426076) (lf 3244321) (lf 1071946878650286116)) (node (lf 10182981046451145162756) (lf 7449731087) (lf 3187075) (lf 122053039210588)) (node (lf 1297089473536032792) (lf 59930162274341) (lf 9150620998433449492552) (lf 1297089473536032792)) (node (lf 131404458762415) (lf 16443547829) (lf 130853897093212) (lf 131404458762415))) (node (node (lf 9597689991) (lf 141300197744817) (lf 3178813) (lf 96764271755312)) (node (lf 101165338640520) (lf 14430036119) (lf 711654512695427100) (lf 101165338640520)) (node (lf 8412526040113757855876) (lf 991333) (lf 98415418376200) (lf 8412526040113757855876)) (node (lf 4094074917) (lf 70926889361469) (lf 8191246156226359771144) (lf 4094074917))) (node (node (lf 7379382255801213173892) (lf 117661167575174) (lf 3260747) (lf 1071965570347876420)) (node (lf 4093878299) (lf 6376087579) (lf 6641602569237720039448) (lf 4093878299)) (node (lf 101716705222821) (lf 139654017630382) (lf 135800692768804) (lf 101716705222821)) (node (lf 1564823) (lf 1157564758855778496) (lf 78072573886478) (lf 1564823))) (node (node (lf 9961593105864873598982) (lf 13490503816) (lf 3342685) (lf 1153030364848586822)) (node (lf 87421577519247) (lf 6510338141) (lf 9298023790048298139676) (lf 87421577519247)) (node (lf 7315234853) (lf 2023669) (lf 12013240388) (lf 7315234853)) (node (lf 1126004373065261234) (lf 3293455) (lf 999883785980477466) (lf 1126004373065261234)))) (node (node (node (lf 2483101701) (lf 12953575583) (lf 3227941) (lf 1071946878650515492)) (node (lf 10671562903) (lf 14430150867) (lf 702645114417414168) (lf 10671562903)) (node (lf 15235063971) (lf 16376438948) (lf 9150621013826612281444) (lf 15235063971)) (node (lf 3288719401) (lf 2040055) (lf 639585919246123016) (lf 3288719401))) (node (node (lf 11208351879) (lf 869299194305118384) (lf 3547567) (lf 103361341325372)) (node (lf 10404368998033204142098) (lf 15101255833) (lf 837761899331797032) (lf 10404368998033204142098)) (node (lf 15503532199) (lf 893035) (lf 98415821029390) (lf 15503532199)) (node (lf 1098981675520925874) (lf 139105000128700) (lf 1071931485487497224) (lf 1098981675520925874))) (node (node (lf 7379454317793767399556) (lf 1646665) (lf 3211601) (lf 130849266335812)) (node (lf 761885) (lf 12839492374438441861148) (lf 9297933715856727310360) (lf 761885)) (node (lf 6789194545579406164104) (lf 1056879) (lf 135801497845808) (lf 6789194545579406164104)) (node (lf 4362543157) (lf 3318163) (lf 999877188910710798) (lf 4362543157))) (node (node (lf 95668115996815) (lf 876611) (lf 3342687) (lf 1071965570348187718)) (node (lf 122608365592719) (lf 8657838173) (lf 8265096195010743402526) (lf 122608365592719)) (node (lf 59927477723173) (lf 2056439) (lf 108863664291910) (lf 59927477723173)) (node (lf 68723839311931) (lf 3227925) (lf 84669643849754) (lf 68723839311931))))))
set_option maxRecDepth 524288 in
private def p12678 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x12a0b0c1e902c11b660dc818906420d42229c3410236114a368c3cd08f503d614a80f48d9f0a44191818f08cf06e4233836c81eb03d403846b787be100a359c2a7012d1a8e131869f862a092a340c2a7049119fe1ec83d7075a0cb2185c30b063d10fe147843e8cfb1034141467b85a60b72321c44d0881125e24b84c88a0b00b40c1806c89ef0a84047448b804a122a175c3c505d5132604684c581b202fa052c0a1014a006a25fc3ef00e1126e20683f500e112661f88070868f0e541564345854e00941a3834505c211cc22744978df2113a248c3b30c99123e08d8168891b0e5415683870639122e188844e891300ec00d447d82e611f212ac2b504a911f60c5847d07e201ca23ec429067e062c1e6800f02d111e619f83cc88b309ec125445588aa05a222bc46d05b9115620a845a88a7063c0b4445185a6116a227c2a7049910fe19181b8887700ac0ac805488730cfc1c04435806201c2218c19900fd10960208080875f062c03a4223875e088c0fb415582aa05740ee43a7808201ea1cec18b06d90e6e01b86b684930914124424d848a0932125c24504950ac61ce82b085670e741594253873a1a7a128c39b074d06e61238252835706ac0dc4219848e09420fec21903f904562128114885b00ec3684425850a19f220ac43b0861104621d8424881310ec2084405887610121fcc43b07f10f3624c83cc802312640084407893612321f6c491089d0e0624b838086e7125c1b943dd892e11e21bac48f06e90a0e22b828287b7115414143cd88a60a0a1e5c45905050e06228828280230f74008437387b600421b6c2910d4504fe1d1813e86d709c435941f9835e07e2196c3a107990cae1d083ca811f06cc047432987460caa18fc3a306510ae61d1832c824306c40904299874a0ae2144c3810d9d09ee22183e4847f06440ee41ed88fa122a02fc43b07d9017602e801300bd04de1dc82de80c3018409b83690c9104de142836d0c8504be09b8015025d066e01f819b00f9030607b81dc80c3018406081ed01820da433941ed851a05c61b4868a822b1ba4146828f0d190306142828706da19ea030c0c1045a06741208061022a0de4264411581820dcc142868106d5030603082890182033c06486fc81830a240b88279053203a407d81ed05e608b40608409082903061168279047e07cc0608407092e104c08a423f8bea0ee42fc4213816a01520f6c061051219fc0b8829901fe03ec0ce81ed0762084c0f983690bf1084e116831f033a09ec2628213047e07a421c84bf0912067c216816a882b17d437d83d485331bc433f4289833a0a141b68299082a0a220e2c16b07be103a03cc1c5087e10d2030c19d00f20dcc142822d02e20dac34080e104820de4282806109ed1a061db83b90d250dae342836b0d1101e618180788813045423782de85df126420440798cfe0f14177807906a50bbe33f83c505dd19fe33f86808d8b045c237c6c508dd1a0614483c50db21bdc375866f01c21b6c07480fb0d011bde144819d06da0a6420ac679045a0c0c07083c504f207b41d882df08de126420a811501d20bba340c5f3045a1bfa1b9c6f70ce60dcc34046f786d60db433b467f850a0a3c1b4869085131bdc33982890cfd1bde1ae836d0ce9032607d80c888e711cc24484468193032400bc01700f5109e37b84268e03101c04b849707f5123624683748dff07cc1eac27907a91b5636a84f68dfb034c07085f48df707cc2fa4437803204c21eac21301821a8421b41ed878a0f541e881ed047e03fc17743fd812e0f94028c49907f9013e0288001009d0ffe24883fe8df3101c37bc497088107de0d781f68deb101c24b84128de700dc041807c8de30f1436d46ef806e00a404180588ddb045c232841b8876106a375c673077219ba374c67d0cea0a4c338467d85120a1c33e46e7811a0252372c37b07060efa371c3c506a51b861098427092e10da240c6b509011b7e13c86c08833122420c46dd893211ba36dc30305dd1b660b881730c851b5e01b808300f51b56282806109911b4e1d283a105d51b4613a86b88d9f07441c483288d330c0434c440d89121032366c2b505d51b2e0d981b100351b262328477053609e416e448588fa12120dfc1ad03ce06fa0fac1af03e9116e22d82828443110c22f41f5844207d21f3c49107cd1b1e16b80f5017d1b0604680be888712642214467889e12441f94433856a0bb2113c22706a10f861f0843283af126c23341c387461b02083c1ad0385040e08181d7020d1b1624c8414887b0f8421e46c3835a06fa360c30b065507060d681c08803025c1e0c447077b122420041bd835a06f21bcc3c106f20ef218fc1af03e90c6e1d18141061a0ca2121c31b06f60c7a120c2430392090235fc1c903aa058a35ec39506311aee11e823703b91ae615a82568907120c222c491088904fe09f832c8d6f01ec03e805900ae029c11281ef04690136135804c8d6b125c21346b3848a0c44010824a8d63122423946af848a0c5c125442f848a0c5c013824a87bf0f7c21746ad804e091412581290d571124211c47d084510a624c8428809b00cc026444d892e1132354c18903451a9e0ac80588d4b02bc08846a3806a01ca1f7c49707dd1a8624b8406883f124420f469f853a0aca11ac3a3027e0772021c04304b907f60ef81fd0469) (ReplayFast.packedGroup 6 0x10121e5c0d307951c2e06f870a8377061c0dd470b854e19ea204c2d305ee102209dc70b0275109607484248277097c136813b0e8b098c13885b4827700dc041802902751c2e12f804104ae0964136870b04e21d143a3c3690b4d1d1613685bc8e87065403f821f03491d060d681b102691c4601b871081fb00f407e403f807e08fa39fc19500fd1c661d183a500820972154c05300b90a2634086f9099108d618a811b087105761d1825c80a7021c2b58195074e078401b815d0552014c12c82570512029c11a42a982ba021c2b5819503220e9c0f080370d960aa439a825d07460c6c38c422184421ad239ec2d707011c2616983410e111cee0ab81ba8e731c1c05a83ec8e6f0b5416985f687db00dc04383ec819706cc0d780ca8d330be434c41bb837604ba39ac3a5014e07720f4c1a3034a07a40b14719806e055402987188e23021c03e4439804e10e2095c0230255126e06a849a8e1700a43884497804a125a320c2850c8111661378458857f09d415f434581aa1c2a007c28106890036007800c8d47009c351444f804a113a355c2910d551bfe1a0816c8443088412546db87be18f2174c2d305d1089e113834e818700ac06146af84da1ad21b9c37307c61b6a353c6af090d06e61428269037102c606f80b08ca300ac353405b8e1a016a326c6510c99118e35a8463080910ae130842e883f107c21542f5850e0bd414d46b5850e1ad2364c0310dd1101606886fe812f0214394405f85fa09bc01082a7015e037c364805f080a025a375c0d10dd519461b386508e67091c169828d0701077e0ef845c85e30a5417844398872092a35ac2f9053510fe1458486871b09ac21f41e1806e021c3944167871a0782061c1590261002e35a86a102d6059c140800b01851b6614886d887b711141ed46a581be1a92398c041074e095c07482af05d11cbe0f381bc8e5b0664042856a8e5719543358491833215aa025c49100951ca60cc807c886f11841f3840f806212fa13fc01300d909f60098436809b007c02640db80760962006c27d001a09fc06d81f3081e0f7c0b640db83e6036c06146df83ca06f210cc29104311b6601a83ef089a1b6403943cb867e05e40f98283079610341ef80c3001618f2262c2d5098904de07082f705a604da09dc6f306ea04ea178c2d307ba0fbc17b86e901e600bc1784219889a0fbc01a821900e20abc36f41b9806606e2393c37b05591ae602086b884a308e40ab81a883c30784128446580620a2c232804a8e4b010412b472384de0a6a390c2910431116601084590b5f09bc010804a89db13b42d785b088c71034231412b829606dc095471f8146006a38ec3690e370dc432e47198142006a03bc035052201da2d7c27104d6194a276c26d04ce09cc2d7434989da0d2427746fb87460e841a746df81d20bb2368c64104c21abe22f84430d011aae01a81b88c97034436f413b80ae016409d870c8c931ac4171464783de058a10cc0350431132616a84c885c311cc1704645849211cc16e464184c2121a31ec33f02d917b601982188ba3051418f45ab84c20a6a2b5c04100f90afe01d8257057e015a2b4c03d0d7512fe00e86da88cb119414d4491897e0f8a243c2fd05351046208848688cb017c232401189220042213c027084e1aba2b3c0890a09049e08d81268923037c322435183120d4220ac0850a09102636882e8815b0cfc22d8409082a02b221cc6ab024d0fb611f80fd81fa01ea056c0ad017d0f86013831704990e6e01a829100e10b66221836a802315a431e85ab0052004412f82d901060aa4131864086eb1b5c11286f2861303fc36b42f185d20b6e157825685b318f432282a70c92174400885ab048a0b6432382950cf60b4c21c846c85b3098c21686408567062c0b4c33f02d10aa601d82590736095a008c5ab0022190431e8645016210b432340ad801605a2008c5ab0c7a004405685d10456191c32280b1854e1a04239867a815b0a4401a863d0c8a192415386810882111c1f7844d0d62086415780ad0c961bec05841ab87660bfc17140b18cf6191c17682f105e60f1424882e2815b191431e868108820fbc028c18f06d9004600885d10b5617b4046863d0c8a1a0416a84410d421b5c07480be802317b431e85670ad603ac1488035011a0094008807107e20fcc1fa805105de110c1f6841901621bfc05f81b904320b6416d830904920aa4203837508d20f8415980ad012a046c0d54717856a0c7c12e45ab8c8a18f42d580af04e20a9c01286810897111c22583bd00be025e38b809684f70094019826504f51c5e002804a8dff023437f47158062009413dc6db04f61a060128680845703ec36b41138456044a37bc0f305ee1bda389c40508b510c604284308e23020c1cd46df803a00c436d83e507c60bbc1f786de893303ac21a4011848e00d4075801109311c3e0a0830d02411c3605a80b303b9084e0aa82128e170b5437f82f70d42115a384c293070108fe03d823f00f91c1e01b808708751c1607e80ff03b908fe112823e8e0700ac01b80870d4d19ee17b867a8393072408246ff81da0b5c05f40c181f2030224dc2d501d6126c05f46fb81d201c237bc6e9022210641fa41df87de1ba2058c0b1021e077c04a46e9852a1ba236fc0eb0dbe01c2375c08d012d1ba60798070809b053402646db815e)) (q (ReplayFast.packedGroup 6 0x2ee0428053035e02ec00b81678a6a15e402f859081770e240e881cf03a602ec074810502ce010438b416782ce0684094858300be15b20d0c16703a2073c0e381d30a9a161c13481670b0e00cc25f83e505de13240eb40bb810a014c0e881cf038e074c0d783a702ce07f42a68587048e0a1413480330b360cfc05b81a1015e12fc25383e501760f320fec085074e04a41ad858483af165c094858283430e9c0b38053038e074c05b80af094100360bc800c82cf014c29c81290a55024e143815700a6071c0e9809302ce0bd422f80b70342021416980b10af602bc24e84788343014c058852882cf097c16982f9050e014c04281a102ce1cc423d86dd0e1614a20b3c05302cd0686042825f05f20a1c134826f0ada0b4c39883a708fe03a420d86a482cf099c295409382ae014c0d0808505c614cc17c828705ca071c0e981af035a02bc05b84af094a129c18283cf05860b2415e84ab096612b40498391053a059c249849503ae10f415581fd0dda1c8a171c533038e074c05b80af0951068602982730a65055e0ab81a10ea214920abc1a102ae1492154c1b10366122211ec28504d200cc243821388c20f9c25f41a1834215820f0c0e90199068602f855882af14ec14580290ac21b2c01d855b0da215620a8c0e501950206020871902a2055c04040ad81c202b2040c7050101064608882e907ba104a0b4c68905ee1a3a0adc23d07b104a61b080530252093c3a2826b0b6104a60ad83590b7a1a1434086430251051e1ef8168826703ec176412980660e32040c081034201ea083c17503e604a205ac67d099102b61dc82e2810f0e4c083405383c2014c0a3857d015a05640158133015a1c1c01b8087016a02cc11f415b86b21972056c147015a014c04381e10cae15ac014837503220aa2056c1e100a6051c306865f03c2014c08d866b02ee091c01b8087050a056c33487550e2201ec2f8818901d2034405682d50cc9056e142833f048e1994169845503121bca006c2d5001a0f2a0a3c05306b20d8432e4095804603740db80948253046c37f4127836e04a204fc177024d014e04f814700a6056c0f0861703c2051c029815b06ce187a029c25f0e061bbc02981c584da098c307415b828e056c04f83590c29056e1ad81c4813f00a401b87030e0e1b2c18480870de6064438386d7013e0dd401b80290d96060c0ac8567020a0314072811f016a056c1bb86c3063204ba0e2c029028e00dc04381c50e061c1c36586d70de60dd40c8821306131ce416586d28427027c0ad8595016216620e2c029006e021c2ab8555038a187407e830904250716058861a828f00a401b808703c20c8c0a3825f00b2014c1368496828f009c04381c5062e10bc22484230a62046c12d8177024e1ab40c48147036e00440c281a28427084c1f6453186ce07161918037010e0784348869f088e1ac434d82fd0e16071434e87550c01133e13682630ce50c8e1ac8029010e07843888191032a0aa415c83610246090c3398323062a133a154c0370e3214c4154475780561d5a149c29305ad0aa6043827505511676397805c8b37166c2ce81dc8ec70e94166469985fa1a623b0c2ff0d051d7e1de86e782b209f4097843b036a1b9a3aec15702a207722d5c2850b551d6e1db82e28ea7064c3a94759847606a23abc1ad036204b23aac0fb00f51d4e0cb81dc8e9b0bfc2af444b835a112a175c30305d51d1e04f80b68e77060439d454f862e120a2a6c54d0a9e077239ec29507011be622383bd01390e5e0db84e2837f0e5c0df46e781560272025c03100951b161d083548d670e7c1d083d6801707cc005411f823e006a24bc2630ce9112e0f181dc88730c5421c442785aa125a0e2c2d5054e1d3209dc13b038a109c2254649829a049a2c6c0d3015e06dc373444b88961634212862c8c070c44241c24b09060d2a2f5c2f7026e038436242d985b20f92225c369089516a619e828f0701112e2c68685084b00840578681054e037c22540618312109403043c18d020f0426a458d8e8e16f2213c1c5084d0dae220836a884f0d9c213455f8d020a9c06f852d8c92111a213c3710b52017c31b428980820ad412e41c5851207142af83690b190a2609d81c5051218c421383590c65109e3798189084e096c3014427884e18bc058862c884f0dd4041819b0052157401b86b30e1a01520afc15f0891096e213825a82b7056c296428986d2071409d85eb04561b5c2fc80e905121a122f5c68b01621a120e2c3670bd502f60e280bc8d831be420245eb82761b5c2f583710c7202c431b45eb81d208ac1b885eb051218da359c083061203f40ad469f804e1a7a298c6cb0e1914b602a870d026706b40d8837d07120c64099415b82b6054c0ee448f867e1cf212dc33f02ee123a09dc13b04b61c64296853104ca1602296c26f04c214b212dc13b07460e9412f803704b609b4131858082bf05f419f815e89ab035401080af011a1aca00bc0fb002e03320cfc0d10d81057e1ef8423024e067c247413b8276074c0e381d106fa0e24136858b0aba1d4429782650afe0104365802d0aa20c740af80b702920c5c05784d48ea300dc01486ca8e9f0cfc093841188220d2a237c11708de0b8a3a6c0d505b91d2e399845785a60bdc06f82a708ad1c06057840501a202343804749890a0d2a16bc2d70cfa) (q (ReplayFast.packedGroup 6 0x4c4096422f8276198a103c3730b6506c60d88207045e0bd210fc089030a039410f437d812219aa1bac0910c150dce2eb80530c4d0cee0cc833a85c7038417141b1845a06c20c0c1810eb10d6e0ba8452866b1b7c2ce40cd8d3e10e4220833501990d5e20f863c824f0cfc0ba8126869f0f241ab42dd854e0b7205ec1f3011a02f2093c411024d0cee1d186c4865f05d409341b9865e06e20a2c3c5028901f60c18199010a01f2111c22307ad02761cc81e5038102661b3863880070274001809884c30cec130826f0b6d0cee19d8670868b1bf40084343873e1d8a19dc2650b7504061238100817702ec0b3419185ee0642049c0df01250ce600f858c825705ec095433786ca0dbc32e4333802207cc2f743318e1a10ea194c2ff06021962193c27703ed070e0bb874e828b05140e1834e864b0a9c296844e86470b8422741d583aa0f1c18f431d852a0b4c23e4319803a0a9c1388644828b0d3c0a2835285c70bfc3ad42038406138a13cc275064a036a0fac4e103ea139212cc2d30e79086e19f873c837f056410d801500ba06fc09642198eba069a05fc0bf07e1074e1308441088a086423082f30b5504160518104808b01141938258839f00ec13a8650838f1cec382407d80fa00f40d187430eb9031e06381f4815302a438f41ad861e1b9a080c341051e116a05dc279005e0404008838906fa06b418e8551062e05dc1918185017614bc0e381d3016e02bc26e4101805e06b42a8817f017614bc1388100835b0c8c1c4837d005a060c18c874082a305e4080c11b062e0cfc21782e30d5a112410186da8177059c13c832300a60e241be81cf03a600bc29e80bb063a154418b817702a204042a381ad01d600440c284fa82a300bc1c2837d071605442c483bf00220ee4156832885bf00bc16f857e835f0c0c36641ad8a7a073c0e981af035a151c08080eb03e606dc27e4329854e146a191c02f0ab90c36012844f054e1be208ec02b02390c26016806c85fb0aa4276421d843a198a0b7c63102de185210fc02900d9087618986088437056402c41db86ce18da0a9c13b0c4d04760a9811c80b300ac13e8058807f076c01f41f7843607da0a1c21f020904c610e81430895047608e813085f30e7c1d083d084370cbc19c83370a2d07de0fb83330676147a0fbc5150662144a09ec21b03ed04e609e813885eb188c008862105ea04ec2e542f58c420a2c13686a6800300040ef42e787f21b2211ac14d04e208d2109c29104250a6e1458441088a0fbc226846107361c84173829a827304e400d42ef848a1c2209ac39902690bb600f804885d3007c324416d867e046c1a5848102d90b8e013854e85931afc0d342ab877213e2108c26d0161083e1388424841b03a426442078c760d9c31a4205872a0ab41c386bc84030814100820f041a13d2102c20509e208442854205840e081427941df83be1ad2154c26d0e890a8e00e870084a306041284279805e162a10ac011042a18fa11dc0fb0de1085611d82150b5908ee13680cb047509a6357845d07de0a2c07983ae8477174c14586a70c9d085602f864e842700d41e28353069e0624190846683fb0a541f7838100121ba20f0c2470b5106ce394819b0ad106c6119864c802b006400a80588343037c37b4141811a0d12064c0e5019103160a0830d0651028605080c509ed028e03e822500f5023e15180a3011d059e017857082cb0eec10a41578082096205fc2ef017d033622686aa8197014c09d409385fa009435382a704f21912048c2850da101c613484be805f0dc40ab8093005e0d9c29f406584760efa017c1fd012201940148071005e1b2a038c02905520fbc14581af036601c407480cb019a1512065c28b07de01c407480bb0196152c155845f0886150421585428177060c05d40cb835e06cc066406581220fbc0fe828b00ca14cc0b3843480cb07f40658091051606c40d981a101ca078401780310a6e149c00d802d00ca14a40b2852283c30fbc0d781b303c201c20d0c1fd0a4209cc2908031042610fa065c0cb0a92148402f8542812307f41f1841308ba11b404881a1019615242908273087d06860d08533006209cc25f41a183420d9c2a541a181ca0b2417e82e303421a9429442e385fa017c15380ad0a4d0b262bd805f0a6d024622e81fd070a0df4044802905520aac06580cf01ca0efc16480910b0a19042bd409185fa11b4209828b035a0b8c0d0856302220ee4056809109850b8e17e86d1054e02b42b242c986ce164a093c11b0046049a155c029055215242a286410a8507f60e781d301720404075828b03fa034404682c905fa0b5424d84c500121034350828308da0aaa164c0eb05160b241f78499073614cc2c182df80520aa2164c0d101d602e41f18441059214cc0448029055212dc2c180e7030a02ec2bb842b0aa50b2601880af0b5e15da155c34305bd07f62c9828b011a07f424d8537006a00a4154858483fb192c137857a83af11e41f8416781d2059a0d0c1af036603a407580cd0a85059e0d781b3019a15220b2c38906fa06b409181b702fe0c5c18e8502817705643ab409382ae024c02981d3038e02dc04280bb0e5200bc0cc856b035e059c00b81650a5614a414282610d4e14ca0b2c1af003a02bc24e84a7094606842a1856d011a09a40b28372834302bc13782770951) (ReplayFast.packedGroup 6 0xaca119c233076611ba174c179076a120a0fbc31302ee0ba20a8c151040103360bb811b0199072e19b82d6828f03ac0fb40ad815a05e40a384748387087c008414d8626007c0a681c280eb067403a403f839600fa0ffc4df09b607fc26c41f781e60a02000c00103ed0dd60008736868b00041a2433380020cca0b7c00102dd0dce00086908023000400843718002163a1b7c0010b790db6000861486cf0004339436180021a2a1aac0010d250d4e0008630869f00043124347800218ca1a1c0010c590ce60008684866b0004344433180021a0a191c0010b750c7600085b0860300042b742f5800215ca177c0010cb90b86000865285bb000432c42db8002196a16bc0010cc10b4600085d4859f00042ba42cd8002197a15ec0010d190ae600085be855b0004343429f80021a5214dc0010c5d0a6600085ee851b00042e2428b800217e2143c0010bf50a1600085e8850300042fb427d800217d2139c0010bf909be00085a084db00042f94269800219d2133c0010ce1097600085b484af0004307423d800219ba11ac0010c5108c60008580845f000433b4229800216e2112c0010b81088e00085a684430004303421d8002184a103c0010c31080e00085a48403000430841df8002185a0edc0010bc5075600085de832f00042e4419180021772097c0010bb103d6000859e812700042f0405f80021792023c0010b9900d601a86ce80030dc40238001032100be0d180f503510006000805f008e0d9c04481cf04da024c1014001808e09b41b3812f0c0a017c02380cb0b9e00bc315842d0c720c54000419184da011c1b380930c6d04be097804700be087c136802f008e0d9c02f80930cf217fc21684630d2d04be0c8812f008d0646023826d00be02241b382150c36080c0db8275066a1302023c37100be0d9c0238207005e195401d862701120a2c014842d04ea199c02b80f301560e1406f82db0321064e35d81d507ad05560c2875881c705fc15380e3040103d60cb8039832600e2015c089030600aa06ac2a701a9016e15b815500b5013e00e83fd009d017e1b8805e816703ec1d34071867e0b5a02fc05f00e204bc059405f81ea02cc02f81da81eb03d4059802f06ce077c396805f0cf1077e1b380b304de024c1b0869a814b01041d380d7020a097418d80a4823b01041d38105014e047405241b981ce105207ac1df01660d54137803103720a2c017802104de0d9c33c80af08ca012c17980f483730d9c0dc41df80be02ca0dcc1df0d2d03d607484328013002407a40b381660e12083c3390d6e041a059c0b30371086e189812684231c9406bc041056e0ad408240b386c202cc10883670bae09cc21b80d68423021401783670e55042615a82ea81af0d9c139843f0bad0356046802505aa035406b844f084e042420042018772054e18b83e102a61124140874882a70b841f0412b862604aa013c02702a5062e1fc80768133062c03a80990c6e18c4108862683af1bd4352418b80ea062c1b3862c8317026403a81d706ce189409d85cd0c4a091410082af031604c601d8130840303cc14a833f0811075e1b3807501321894314824502761734079828d05a6075c1cd418b84020914169821b069d057e13585ec82a70c5c0af83e0827b04f4111407586d21c6c1b4809900ea054c134868480eb0dc409d83690132178414a80f3031601d41f886dd0e1502a616880a9059d031607180c481530a7c0544203805e19e20fbc1b70c21076611685ea82e30a54169831d000e002419f81730316115204cc17101320dc40b84135868e04d4156417182e218ba0e8c2ef08ad01e6235823100f106fe15c81f6807f074401f402b805606fa0b6c17702d900fe0ec803e8187030c33882950bb102a6054829882d305a418082fb0ec1016e01d815d04ea011402d41698d3205a2100c5a704e218920aec3a502b9079e114822506a5074e10084ef040613920d0c0af006206820abc04102ae0af412e417582ea08d2082c10500f504c613a8256825f09b4049411d8e1e0972000c0010441035e227847305b90316153832281870a1c14585da807305640158039066102fe13b84e681670d9c2d9409186060d0c16683a90e09013605f839a8067023406b809a805f093c026809104ce0d9c01780330262060c044805302b216542f38663006a077c01283610d2e074c125830f0186047413e812f018a10ec0f380b305ea1c320a9c22f0bcd00ce1b380910b8600cc33141318262024602682850122054c0c1808902b2099c1b3848708ba0fbc049819d06e600d4354807282a7099c049838081230d9c1338093047a16ca026c267053601340a9809100a60d52048c1530122013414d824f06aa021413b824309960c5410e435586ce179a048c04d06ce186a026c29b050a054c0ce8091090e117c230844307ce1a8c0268367040d02460a9829b050a121c22f844306aa014c048415385360d9c1b8815286ab1a042e34091847a02442d1429b86ce0d5414d866286ab0d841be8285090e117422686ab06420fbc1b6818908be110c01a81df06ea1a8c3338355078a0dbc336415382a6173a1c2c3670cc50e061b881b986ce189a038c3670b8500ce0198071015e0f8c22c844d03710d3e220868085eb1a6c34b8753069d0a6e30d86a30536074c34b413186e2076a01cc0190072)))) (q (q (ReplayFast.packedGroup 6 0x242b380cf03220224168818300e60394015828d0d02009406a8447061e1d7a039c0090322024c00883b90ace033c04482d103061a0401282a70892111c24283bd067e05e40d6834a80730a1c094826c806b00241b780f5063a04ec11482a7010a00d422784470d62037c06a870b035609bc1918225016600c403b4035863a0c441b7403183321b8a013c02700a60214017803106460504137403180620a041e0825f04220982018c37505ee0c62017c31d05b60a8c14c402b80120a9c168402781be034413e400f832200260078009055a0d6419c8009804e0024015836103a20bba015c3590011009e01a8009801e0dcc0078027057a0024143833f005600c410f82b9005e0b32018c33f001e009c15e82d3002204dc0fe846c8057003c013809f0579009e007802b03be00241438031011e037c0bb807301ca0b34153802709d206141a3402b801e00ac1a38369007100ae01c800f00120a1c19f80c301ca00441dc8179016a0ae4015825f059a009430140b5801e02d2061c567057202d610782cc813f05c41a34039801e0dca004c00f06e6003c04680d900720af4363840d07ea0a5416a833f00120a0a01cc00f05aa00e400780eb05aa067c20583ff057213541664039885a00e4134408f854a00c400781df02ee037c03980e5059a009c0a9834707620614246834880e7003c0ef80110772086a028c6e102d500d61ac803180620d9c028828b006a0dbc13d82ee80a3003c0478372806b00d40188367001e0dcc02883f1085201cc1b6802b06c60d4a015c21f005501ce091835b08a6070c0b7403584be00c41b3800f006a0dca018c00f06e6063c14b842d06de00c403983f307ce027c12f840e813f10b41b7800f06e60a5c0c7803100e60fdc0f6834104aa0c841a6835f078606bc1aa408f85aa03ac0c7818b020101e61b9812906cd01de02982b902520972038c2bd0252099a017c29505ce00ba025c27d04020c5c025406f853200441dc833307aa0032026c1b100e1012e0f9816c805f0914228400f805e0bbc037802f001e012c14882e1056a0d9417582d680970b7402582e1056a0bac0e5404b8062037c05782f506020074172826b081e012c1f283e307d203a407880ef0dba0fbc22684190de201cc0af82d7031a0132037c00f005e0b6c0d082dc809b0bfc0d5811700f2094a017c02f001e09c438a8338808b0bc4124402f801e09c4017403b85fe08ca017c2d9081d003e007831d001e00bc1b74039811a0344075804c805f003c01d825d04520114191802f044a1bc4074839b07e2110c1548680805f08a417f83b30552157a007c03b001e0df417782cf02ce0b8412382dd01120a4419f806f0532087c00883b90072060c0ac802e8073049c110400f8076003c01c833906a60d9c1ce83f10886133c3404039807600e2038c01106f2090419b86d480db0c5c06a403980720da4036834280df0b5407580b480db0c44131844f0db21102022c33f0e9500e61b48234801f00ec01c800f06720db42678681062a11242118045065e0042007c243001e01b4008806f01c6095c0e283650426081a036c311011200a410f818500da033c03b807101aa09b2038c44f088211341318721055e0bac0384077840208f413180cc801f0c44007801100de038c1dc821d05a60312037c23d04c60542007c311011200a4037821f030a040c0a3806d09f6033c03b844f084e003c22082810e6609b203bc201047a0cc413e82630d821a7a01cc03b011214140c180cf00720ce41b38025054e133c1248441088e11341de86b10e421b9c157830f01620d841758355008a0b8c0084045843e03541454039804a022428280cf030600ec0228311007208f4153844f088e0ef41b286e7028a08ba01cc0890a0a033c18881590072087c0c0807182fa113c22386b1054e03540d582728073067405d8089030600940ac802b04be0c441258441089a1aac19081a30352089c37d803880b70cd419f82e8808b0094122803b00de0114061823d04ce0a9c169833f06220f6c1264045811214140ac8045052201bc0738103028e06041828169048a0c44280820509fe0a9c198807104f90116012821f002200ac12f8311049611041f7844d0d560c84022833107720cfc0bc8482808b03cc1a880768077052c01d836f063a080c18b8229089e111c35882a701be1c2c0d583230212089201dc24f05be090c01d82ef04420c4c0118045013e0d3a022c275008a09e4090808e807709d4216803b06c20a6c19c403b848600ec13a842d004a0c4412c8343013e080201dc131056e09d406d804504f210b401d815d049e0b7c0e7836106da00a4044831500b60afc02b82bb0582064c1aa82fb0a320a9c19c41cf862209d402282790242093c16f808f82620adc13a80db008a09e4216803b02ba00a4044805b00360afc02b808f0582087c0c9801102d20de419b851c8297052c0e7822306d20dba178c4730355096612c836105370bc422b4259867e0914188844f088209641b4829a86fb1c741a741cf885a02620a5c14b039e0dbc18e833f06fa0c8c15a836505d608921bec24504b2110424541cf8112073a0a5c14b011208a20a5c1cf0451027e0a5809e824f0acc093414d8772053219bc3b507720cd2159c311062608820a8c15105b905f61b28334813f05f408d809f083e) (ReplayFast.packedGroup 6 0x560178004802704a4117400982ea0db2003c0050036000c04282b3000e09c42654007897a131c086810b099a0b2c2584001800a02140ce80bb002600340008009002a1aec0038005010a060c3a18034800f0014001805300360bcc181801f001a067405d86bb002e090c0ee83a9000e055c2b585d107060cb41e983b104e20d642af82ac800f09dc0df4001800a0034009830305e602140ce80bb00a612440cd81990862001c0d981e90182069c0c281e5002209dc17e82430006006c00f82b30a1e1444000820b04120c9200fc36106720b4c015400d800a0034094833b06e1006603c8004802f00140298195046e0b22009c005004e02140ce80bb00a600a4004801500261aec0ca81a7034a060c35f4015800a021401f4009800a02140044013800a02140ce80bb00a61aec0ee83a9003e0f5c1d68017002a1ca42488199000e004c00c81a70c8e02a200bc005002e032409e4029800a067405d805304ee01040598491007e00240518014804f0ddc1bf86b300ca0be200ac1dd0d760ea433f400f876e0ecc10a4009800a00f407b807a800b003c0048029002a001401340298052022201ac75d0351005600a806c806703fc39f402f801a04a41b8402b81be0c62014c35900bd009e13d8072804b0e1c393401f8752056a00ec339066e012a00dc02b0069003638c8230800b000c00680cb0009003600a803500be000c153802501be09c4058804500ee042402e4005841e00d2001c0030442003400f8047063a009c1a7818705ba0b3403582a500120bbc19e800500c6006c1708247051e00a4057801d01be00ec16b8303005e0a6406281330576134a017c2d50e261baa014c06b054a000c110800d059a0b7400f8047004e0d3c00280630051006e03582a50006088400682cd05ba007c0238027069e00140318187005a002400d802985ba0b6c17b8027069e000c110800d003e011c18e818700d602bc06f809f09a60b14275401b80820a2418d801b054204d2002c2ef063a061c18480cf01ca007414c82d5029e0012013c0030442003400f82dd059a01ac15282cf02ce00240118085025202dc01382e1007e02041448705061606ea00fc00d05ba000c110802d059a01ac152800900221c741a78415010a04a405b82e1007e0bbc05080410ad6006c08f87170312046416d82f701590036177800d00b20022006c2dd01be0034001822100d60a9416781670012007c1be8431010a066c0178205038d007e00680030442002400f802381ca105200fc00d063a0bbc001822100d600241a78173030e039405784d3058e0aec047400d863a000c11082cf02ce0024008807d069e08b400f82dd01c2003416e82ef001202bc11d81d905b5003600882ef077205e419f800905320ccc037800d00c2014200fc01105de05e400882ef05ba0384026400783321ca403f81b3007a03e410c4005863a0a64004802f015e0234375804f07f6097c0f086b905c1000e1be800500060a62002c00900a60c7400f806b054a02bc37583fb0d42002404280b7041a0b72001c0030012014c18e8085017e033416d400380d60a940048011000a0d3c029831d05ba03840db80af00060fec1ff80850d4211c405b80e909920a6405f867b05b50016008806b054a001c0558009054a001418e8037036e0374011822d033a048c041802900ae0154161809d0092100c019809b0532022c115813905ba0b6c0b082f70a190126211812b05dd001e0088005063a06dc06e800307fe105c004822d021e03a436b4005836e0374011817b029202bc0028003024a0ef400383e9009101ae035807501310016057842108460ef41f58095000a0bb203ac0750022030c03a801100560c74043818305de08840a682dc810f02d405b80e9001201d400880dd00560c74057806b05b60b3c0b380b9053203e407b82dd05ee0344063808704421d74177813708ee106c08981a8810f004409181b70126135c04381bd03c607fa049c0930e8d03460088009082a134c110872f072d02e605a80b701d201d400880dd017207cc07381f480eb00ac18e806b05b601d41a780b5019b0b7406f8009030a033414c80e5082a12e4110817705dd01d60358074811f1c9404740cd85ee101407681d680d701ac1be40c5869e027e0b982ee80d700ac18e80af001202d401f80bf016e0a6407480d100d60b7426486a10826044419482d700620b34094800905c2010425580ff05ca0bd41808167056a1c5c1448091095a0c2c183838306560a7415884b103f212d4234838f094e0eac203406b80d6027a061c17905dd02de0048431074e02da05fc00901f602cc21880b785c204a4166406b816e1c741a78185016a060c00882210e5e03740db806b097502de015831d015e1c741a78185016a004406e806b093d02d60428008813f00ac004871d069e021407e80b7012707bc0f581a8811f0bf405f400980120b42044c00903b501de00481d480e70024097406d801203d202fc00901250176004805e80b3014c1b4834e808f005406582cd00a60d3c1ae82ee8057005402980cb06f900560048015008e0da40494015801200540cb8093005600440c8800901c60b42015c009002a065c049821f05a20644036828c802b0024044802902b2159c0c182d10322033c015825f00b2005402e830f025a02ac0da830c8057)) (q (ReplayFast.packedGroup 4 0x2e002808500021cb40058013805a0292005c005074e010408280a70e4a097c2b58189043a096c0014009800a0034042819d0176000407e8033007e0774004800b002209440c28239035207940f781f10486004c02083a701ae1c5c1bd8383004a07e4048816480270014029813f064d002e002800103f606e40028009010a000400a800b03be0a1419f81790252034c12b83a70ad603a40c480bc8017002c007817f0036046c0f98012801f00140008038801700140bf80850002006c2b5818906b20a1c069800b001d0056000801b06e60a2c083836c80270d5c0fb4009800a1cb402982fd04ee000c042803f001a067405d819900fa004c00880310002006c00e834501ce0de41558008802700140428053030a07a2007c41d03ed001e0e681c8800300140078183010a001c0088001000600541bc8012802b003c0c180070022002400d400f800e000400d8003002a0d5419c8271001e1d3200ac01b00060084003800106f2004419b827106220054102805b054e05e42834015866e05e42844013866e090c15984d0800f00140038085012e03940c2827e800f0014000819d0176006c00a80130082005c07d80f7010a0394011823f02d2000c00f82430472001a00bc005002602141d3401380260d941af8372802700140008013053d) (q (ReplayFast.packedGroup 3 0x67405d804101461cd408280430e5a014c0b1831f06f60e0c0e081f900d2019c0078011068a1b940e9400f800a02140aa83bb042d0036002872d010a0004009400b800a002c004800d033a02ec00d801500fa000c08a8019001e00741b54015800a00240068085033a02ec0008015003210c404b819b000e00f40f381dc802b002c0048015022a000c00b800f0036091400e8441085e0994134833f05250076122848e802f00140ef812904ad00560028009001a02140ce80bb0002014c0cc8431002a025a005c00500120034042819d017600040298361001601c40cc8431012e01f400ac19b000e00f40ee81430591) (ReplayFast.packedGroup 0 0x6001409d8005010a002c0008009001a04741d38007007e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok12678 : (runProg 5 (evenMask 217) (s12678,get4 s12678 0) p12678).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H1_R1_H4_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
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
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1053 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1383 := (m.upC 26 1 [24, 30] (by decide))
  have Z1384 := (m.upC 26 1 [24, 18] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1596 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1893 := (m.upC 36 1 [37, 4] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 49] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 49] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 49, 61] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [24] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 33] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6494 := (m.poolC false [29, 33] [24] 1 0 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6680 := (m.poolC false [46, 53] [58] 0 1 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 34, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 46, 53] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [29, 34, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [29, 39, 46] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [29, 45, 53] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 45, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 46, 53] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  intro h8 h10 h16 h21 h38 h52 h56 h70 h74 h80 h85 h102 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u1 := Z1
  have u65 := Z2
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u102 (R u101 Z1889 101) 102)
  have u97 := (R u102 (R u101 Z1890 101) 102)
  have u109 := (R u102 (R u101 Z1891 101) 102)
  have u117 := (R u102 (R u101 Z1892 101) 102)
  have u69 := (R u102 (R u101 Z1893 101) 102)
  have u98 := (R u102 (R u101 (R u70 Z1938 70) 101) 102)
  have u110 := (R u102 (R u101 (R u70 Z1940 70) 101) 102)
  have u118 := (R u102 (R u101 (R u70 Z1941 70) 101) 102)
  have u44 := (R u108 Z2223 108)
  have u116 := (R u52 Z2647 52)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s12678 := ⟨⟨⟨⟨⟨(R u1 Z3 1),Z1505,Z3417,(R Z7395 u118 118)⟩,⟨(R (R Z352 u69 69) u103 103),(R u37 Z1885 37),Z3810,(R Z7795 u118 118)⟩,⟨(R Z771 u80 80),(R u16 Z2455 16),Z5292,(R Z771 u80 80)⟩,⟨Z1132,(R u121 Z2938 121),(R Z6572 u104 104),Z1132⟩⟩,⟨⟨(R u1 Z39 1),(R u91 Z1591 91),Z3493,(R Z7633 u98 98)⟩,⟨(R u91 Z550 91),(R u121 Z2100 121),(R Z4734 u8 8),(R u91 Z550 91)⟩,⟨(R Z878 u85 85),Z2594,Z5966,(R Z878 u85 85)⟩,⟨Z1233,(R u121 (R u91 Z3038 91) 121),(R Z6771 u104 104),Z1233⟩⟩,⟨⟨(R u65 Z127 65),(R Z1656 u80 80),Z3632,(R Z7697 u104 104)⟩,⟨(R Z642 u5 5),(R u108 Z2259 108),(R Z4828 u8 8),(R Z642 u5 5)⟩,⟨(R u91 Z977 91),(R u37 (R u21 Z2716 21) 37),Z6238,(R u91 Z977 91)⟩,⟨(R Z1357 u74 74),(R (R Z3210 u110 110) u118 118),(R Z6862 u104 104),(R Z1357 u74 74)⟩⟩,⟨⟨(R u70 Z287 70),Z1819,Z3691,(R (R Z7747 u98 98) u104 104)⟩,⟨(R u16 Z687 16),(R Z2354 u38 38),Z5058,(R u16 Z687 16)⟩,⟨(R Z1037 u116 116),(R u56 (R u52 Z2865 52) 56),(R Z6470 u110 110),(R Z1037 u116 116)⟩,⟨(R u27 Z1398 27),Z3339,(R (R Z7149 u104 104) u118 118),(R u27 Z1398 27)⟩⟩⟩,⟨⟨⟨(R u1 Z11 1),Z1512,Z3443,(R (R Z7525 u98 98) u110 110)⟩,⟨(R u70 Z391 70),(R u37 Z1961 37),Z3823,(R (R Z7807 u104 104) u110 110)⟩,⟨(R u16 Z784 16),(R u57 Z2503 57),Z5497,(R u16 Z784 16)⟩,⟨Z1148,(R u121 Z2943 121),(R (R Z6606 u104 104) u110 110),Z1148⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u91 Z1598 91),Z3519,(R Z7652 u104 104)⟩,⟨(R u91 Z558 91),(R u10 Z2137 10),(R Z4741 u8 8),(R u91 Z558 91)⟩,⟨Z908,(R Z2642 u116 116),(R Z5990 u98 98),Z908⟩,⟨(R Z1253 u120 120),(R u108 Z3097 108),(R Z6826 u118 118),(R Z1253 u120 120)⟩⟩,⟨⟨(R Z162 u8 8),(R Z1734 u38 38),Z3639,(R (R Z7709 u104 104) u118 118)⟩,⟨(R (R Z666 u69 69) u109 109),(R u108 Z2266 108),(R Z4857 u8 8),(R (R Z666 u69 69) u109 109)⟩,⟨Z1001,(R u56 Z2764 56),(R Z6270 u110 110),Z1001⟩,⟨(R u91 Z1379 91),Z3257,(R Z7087 u104 104),(R u91 Z1379 91)⟩⟩,⟨⟨(R u102 (R u70 Z292 70) 102),Z1825,Z3718,(R Z7761 u98 98)⟩,⟨Z724,Z2404,Z5093,Z724⟩,⟨(R u21 (R Z1065 u5 5) 21),(R u56 (R u52 Z2872 52) 56),(R Z6502 u104 104),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u91 Z1425 91),Z3355,(R Z7312 u104 104),(R u91 Z1425 91)⟩⟩⟩,⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1520,Z3449,(R (R Z7540 u104 104) u110 110)⟩,⟨(R u10 Z475 10),(R u37 Z1971 37),Z3854,(R (R Z7815 u104 104) u118 118)⟩,⟨(R u16 (R Z799 u8 8) 16),(R u52 Z2553 52),Z5711,(R u16 (R Z799 u8 8) 16)⟩,⟨Z1180,(R u57 Z2956 57),(R Z6654 u110 110),Z1180⟩⟩,⟨⟨(R u1 Z89 1),(R u16 Z1625 16),Z3525,(R (R Z7664 u104 104) u118 118)⟩,⟨(R u16 (R u10 Z577 10) 16),(R Z2191 u44 44),(R Z4745 u8 8),(R u16 (R u10 Z577 10) 16)⟩,⟨Z932,(R u56 (R u52 Z2652 52) 56),(R Z6000 u104 104),Z932⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3158,(R (R Z6840 u98 98) u104 104),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨(R Z167 u8 8),Z1787,Z3661,(R Z7731 u118 118)⟩,⟨(R u16 (R u10 Z672 10) 16),(R u108 Z2275 108),(R Z4892 u8 8),(R u16 (R u10 Z672 10) 16)⟩,⟨Z1016,(R (R (R Z2855 u103 103) u117 117) u120 120),(R Z6370 u104 104),Z1016⟩,⟨(R u91 Z1384 91),(R Z3311 u120 120),(R Z7120 u104 104),(R u91 Z1384 91)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R u52 Z1834 52),Z3745,(R Z7771 u104 104)⟩,⟨(R u16 Z732 16),(R (R Z2434 u103 103) u109 109),Z5115,(R u16 Z732 16)⟩,⟨(R u21 Z1097 21),(R u56 (R u52 Z2878 52) 56),(R (R Z6538 u98 98) u104 104),(R u21 Z1097 21)⟩,⟨(R u91 Z1429 91),Z3384,(R Z7360 u98 98),(R u91 Z1429 91)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1554 27),Z3472,(R Z7545 u104 104)⟩,⟨(R u10 Z482 10),(R u56 Z2019 56),Z3868,(R Z7836 u110 110)⟩,⟨Z830,(R (R (R Z2588 u98 98) u116 116) u118 118),Z5796,Z830⟩,⟨Z1184,(R u121 Z2982 121),(R Z6680 u118 118),Z1184⟩⟩,⟨⟨(R u65 Z116 65),Z1643,Z3602,(R Z7679 u118 118)⟩,⟨Z618,Z2222,(R Z4753 u8 8),Z618⟩,⟨(R u91 Z964 91),(R u56 (R u52 Z2659 52) 56),Z6022,(R u91 Z964 91)⟩,⟨Z1329,Z3178,(R (R Z6857 u104 104) u110 110),Z1329⟩⟩,⟨⟨Z190,(R (R Z1814 u97 97) u103 103),Z3668,(R (R (R Z7742 u98 98) u104 104) u110 110)⟩,⟨(R u10 Z678 10),(R u37 Z2294 37),Z4954,(R u10 Z678 10)⟩,⟨Z1027,(R u56 (R u52 Z2860 52) 56),(R Z6454 u98 98),Z1027⟩,⟨(R u91 Z1390 91),(R Z3316 u120 120),(R Z7137 u104 104),(R u91 Z1390 91)⟩⟩,⟨⟨Z334,(R u37 Z1879 37),Z3750,(R (R Z7784 u110 110) u118 118)⟩,⟨Z764,(R u16 Z2444 16),Z5155,Z764⟩,⟨(R u21 Z1104 21),(R u121 Z2931 121),(R Z6550 u98 98),(R u21 Z1104 21)⟩,⟨(R Z1499 u85 85),Z3390,(R (R Z7374 u104 104) u118 118),(R Z1499 u85 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),Z1507,Z3418,(R Z7504 u104 104)⟩,⟨(R u70 Z380 70),(R (R u37 (R Z1888 u5 5) 37) u38 38),Z3813,(R (R Z7803 u104 104) u110 110)⟩,⟨(R Z772 u80 80),(R u108 Z2467 108),Z5437,(R Z772 u80 80)⟩,⟨(R u70 Z1133 70),(R u121 Z2939 121),(R Z6578 u110 110),(R u70 Z1133 70)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R u91 Z1592 91),Z3495,(R Z7637 u110 110)⟩,⟨(R u91 Z554 91),(R u121 Z2106 121),(R Z4737 u8 8),(R u91 Z554 91)⟩,⟨Z883,(R u52 Z2600 52),Z5974,Z883⟩,⟨(R Z1250 u120 120),(R u121 (R u91 Z3040 91) 121),(R Z6796 u98 98),(R Z1250 u120 120)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1658 u80 80),Z3633,(R Z7702 u118 118)⟩,⟨(R Z643 u5 5),(R u108 Z2260 108),(R Z4836 u8 8),(R Z643 u5 5)⟩,⟨(R u91 Z979 91),(R u56 Z2755 56),(R Z6254 u98 98),(R u91 Z979 91)⟩,⟨(R Z1358 u74 74),Z3211,(R (R Z6871 u110 110) u118 118),(R Z1358 u74 74)⟩⟩,⟨⟨(R u102 (R u70 Z288 70) 102),(R u52 Z1821 52),Z3692,(R (R (R Z7756 u98 98) u110 110) u118 118)⟩,⟨(R u10 Z690 10),(R Z2355 u38 38),Z5089,(R u10 Z690 10)⟩,⟨(R Z1039 u116 116),(R u56 (R u52 Z2866 52) 56),(R Z6494 u98 98),(R Z1039 u116 116)⟩,⟨(R u91 Z1421 91),Z3351,(R Z7150 u104 104),(R u91 Z1421 91)⟩⟩⟩,⟨⟨⟨(R u1 Z15 1),Z1513,Z3445,(R (R Z7528 u98 98) u118 118)⟩,⟨Z406,(R u37 Z1962 37),Z3824,(R (R Z7809 u104 104) u118 118)⟩,⟨(R u16 Z789 16),(R u121 Z2516 121),Z5596,(R u16 Z789 16)⟩,⟨(R u21 Z1151 21),(R u121 Z2944 121),(R (R Z6618 u104 104) u118 118),(R u21 Z1151 21)⟩⟩,⟨⟨(R u65 Z64 65),Z1606,Z3521,(R Z7657 u118 118)⟩,⟨Z565,(R Z2138 u44 44),(R Z4742 u8 8),Z565⟩,⟨Z909,(R Z2644 u116 116),Z5994,Z909⟩,⟨(R u57 (R u27 Z1258 27) 57),(R u57 Z3118 57),(R Z6831 u104 104),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨(R Z163 u8 8),(R Z1735 u38 38),Z3641,(R Z7710 u104 104)⟩,⟨(R (R Z669 u69 69) u109 109),(R u108 Z2267 108),(R Z4862 u8 8),(R (R Z669 u69 69) u109 109)⟩,⟨(R u52 Z1002 52),(R Z2778 u38 38),(R Z6282 u118 118),(R u52 Z1002 52)⟩,⟨(R u91 Z1380 91),Z3259,Z7107,(R u91 Z1380 91)⟩⟩,⟨⟨(R u102 (R u70 Z293 70) 102),(R u52 Z1828 52),Z3724,(R (R Z7766 u98 98) u118 118)⟩,⟨(R u16 Z726 16),(R (R Z2429 u103 103) u109 109),Z5095,(R u16 Z726 16)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R u56 Z2874 56),(R Z6503 u104 104),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u91 Z1426 91),Z3357,(R Z7340 u118 118),(R u91 Z1426 91)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),Z1524,Z3469,(R Z7541 u104 104)⟩,⟨(R u10 Z478 10),(R u37 Z1972 37),Z3859,(R (R Z7816 u104 104) u118 118)⟩,⟨(R u16 Z800 16),(R u52 Z2554 52),Z5774,(R u16 Z800 16)⟩,⟨Z1181,(R u121 Z2979 121),(R (R Z6662 u110 110) u118 118),Z1181⟩⟩,⟨⟨(R u1 Z92 1),(R u16 Z1626 16),Z3570,(R Z7665 u104 104)⟩,⟨(R u108 Z600 108),(R Z2193 u44 44),(R Z4748 u8 8),(R u108 Z600 108)⟩,⟨Z933,(R u56 (R u52 Z2653 52) 56),(R Z6006 u110 110),Z933⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3172,(R (R Z6845 u98 98) u118 118),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨Z183,Z1788,Z3663,(R (R Z7733 u98 98) u104 104)⟩,⟨(R u16 Z674 16),(R u37 Z2278 37),Z4906,(R u16 Z674 16)⟩,⟨Z1018,(R (R (R Z2856 u103 103) u117 117) u120 120),(R Z6378 u110 110),Z1018⟩,⟨(R u91 Z1385 91),(R Z3312 u120 120),(R Z7125 u118 118),(R u91 Z1385 91)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R u52 Z1837 52),Z3746,(R (R Z7773 u104 104) u118 118)⟩,⟨(R u16 Z733 16),Z2435,Z5125,(R u16 Z733 16)⟩,⟨(R u21 Z1099 21),(R u56 Z2879 56),(R (R Z6539 u98 98) u104 104),(R u21 Z1099 21)⟩,⟨(R u21 Z1455 21),Z3385,(R Z7362 u104 104),(R u21 Z1455 21)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u97 97),(R u91 Z1580 91),Z3475,(R (R Z7554 u110 110) u118 118)⟩,⟨(R u10 Z484 10),(R (R Z2033 u8 8) u38 38),Z3875,(R (R Z7840 u110 110) u118 118)⟩,⟨(R u21 (R u1 Z836 1) 21),(R (R (R Z2590 u98 98) u116 116) u118 118),Z5805,(R u21 (R u1 Z836 1) 21)⟩,⟨Z1193,(R u57 (R u27 Z3003 27) 57),(R Z6702 u118 118),Z1193⟩⟩,⟨⟨(R u65 Z118 65),Z1647,Z3613,(R Z7686 u118 118)⟩,⟨Z634,(R u108 Z2253 108),(R Z4755 u8 8),Z634⟩,⟨(R u91 Z967 91),(R u56 (R u52 Z2664 52) 56),Z6122,(R u91 Z967 91)⟩,⟨Z1344,(R (R Z3205 u110 110) u118 118),(R Z6858 u104 104),Z1344⟩⟩,⟨⟨Z191,(R Z1815 u97 97),Z3670,(R (R Z7743 u98 98) u104 104)⟩,⟨Z681,(R u37 Z2296 37),Z4955,Z681⟩,⟨Z1029,(R u56 Z2862 56),Z6458,Z1029⟩,⟨(R u91 Z1391 91),Z3317,Z7140,(R u91 Z1391 91)⟩⟩,⟨⟨(R (R Z348 u69 69) u103 103),(R u37 Z1880 37),Z3752,(R Z7788 u118 118)⟩,⟨Z765,(R u16 Z2445 16),Z5216,Z765⟩,⟨Z1106,(R u121 Z2932 121),(R (R Z6558 u98 98) u118 118),Z1106⟩,⟨Z1500,Z3412,(R Z7375 u104 104),Z1500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z1508,Z3420,(R Z7509 u118 118)⟩,⟨(R u70 Z382 70),(R u37 Z1959 37),Z3816,(R (R (R Z7805 u104 104) u110 110) u118 118)⟩,⟨(R Z773 u80 80),(R (R (R Z2485 u80 80) u104 104) u110 110),Z5462,(R Z773 u80 80)⟩,⟨(R u70 Z1135 70),(R u121 Z2941 121),(R Z6590 u118 118),(R u70 Z1135 70)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R u91 Z1596 91),Z3496,(R (R Z7644 u98 98) u104 104)⟩,⟨(R u91 Z555 91),Z2117,(R Z4738 u8 8),(R u91 Z555 91)⟩,⟨Z904,Z2632,Z5982,Z904⟩,⟨(R Z1251 u120 120),(R u121 (R u91 Z3041 91) 121),(R Z6798 u104 104),(R Z1251 u120 120)⟩⟩,⟨⟨(R u65 Z130 65),(R u37 (R u1 Z1666 1) 37),Z3635,(R (R Z7706 u104 104) u110 110)⟩,⟨Z645,(R u108 Z2262 108),(R Z4838 u8 8),Z645⟩,⟨(R u91 Z980 91),Z2760,Z6258,(R u91 Z980 91)⟩,⟨(R u27 Z1377 27),Z3245,(R Z7060 u104 104),(R u27 Z1377 27)⟩⟩,⟨⟨(R u70 Z290 70),Z1822,Z3696,(R (R Z7757 u98 98) u110 110)⟩,⟨(R u70 Z705 70),Z2382,Z5090,(R u70 Z705 70)⟩,⟨(R u21 Z1053 21),(R u56 (R u52 Z2870 52) 56),Z6498,(R u21 Z1053 21)⟩,⟨(R u91 Z1422 91),Z3352,(R Z7151 u104 104),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u1 Z16 1),Z1517,Z3446,(R Z7529 u98 98)⟩,⟨(R u10 (R u1 Z411 1) 10),(R u37 Z1969 37),Z3835,(R Z7810 u104 104)⟩,⟨(R u16 Z793 16),(R u121 Z2529 121),Z5601,(R u16 Z793 16)⟩,⟨(R u21 Z1160 21),(R u57 Z2950 57),(R (R Z6620 u104 104) u118 118),(R u21 Z1160 21)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u16 Z1620 16),Z3522,(R (R Z7661 u104 104) u110 110)⟩,⟨(R u16 (R u10 Z566 10) 16),(R (R (R Z2168 u74 74) u98 98) u110 110),(R Z4743 u8 8),(R u16 (R u10 Z566 10) 16)⟩,⟨Z930,(R Z2645 u116 116),Z5996,Z930⟩,⟨(R u121 (R u91 Z1284 91) 121),(R u121 Z3132 121),(R Z6836 u118 118),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨(R Z164 u8 8),(R Z1737 u38 38),Z3642,(R Z7711 u104 104)⟩,⟨(R (R Z670 u69 69) u109 109),(R u108 Z2272 108),(R Z4883 u8 8),(R (R Z670 u69 69) u109 109)⟩,⟨(R u52 Z1005 52),Z2832,Z6286,(R u52 Z1005 52)⟩,⟨(R u91 Z1381 91),Z3263,(R Z7110 u104 104),(R u91 Z1381 91)⟩⟩,⟨⟨(R u70 (R Z294 u69 69) 70),(R u52 Z1830 52),Z3742,(R (R Z7767 u98 98) u118 118)⟩,⟨(R u16 Z728 16),(R (R Z2430 u103 103) u109 109),Z5096,(R u16 Z728 16)⟩,⟨(R u21 (R Z1067 u5 5) 21),(R u56 Z2875 56),(R Z6534 u98 98),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u91 Z1427 91),Z3359,(R Z7345 u104 104),(R u91 Z1427 91)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z1548,Z3470,(R (R Z7543 u104 104) u118 118)⟩,⟨(R u10 Z480 10),(R u37 Z1973 37),Z3864,(R Z7817 u104 104)⟩,⟨(R u16 (R Z801 u8 8) 16),(R u52 Z2557 52),Z5776,(R u16 (R Z801 u8 8) 16)⟩,⟨Z1182,(R u121 Z2980 121),(R (R Z6664 u110 110) u118 118),Z1182⟩⟩,⟨⟨(R u1 Z101 1),Z1628,Z3579,(R Z7666 u104 104)⟩,⟨(R u108 Z611 108),(R u108 Z2201 108),(R Z4750 u8 8),(R u108 Z611 108)⟩,⟨Z934,(R u56 (R u52 Z2654 52) 56),Z6010,Z934⟩,⟨Z1307,Z3173,(R Z6848 u104 104),Z1307⟩⟩,⟨⟨Z188,(R (R Z1812 u97 97) u103 103),Z3665,(R (R Z7738 u98 98) u118 118)⟩,⟨(R u16 Z675 16),(R u37 Z2285 37),Z4946,(R u16 Z675 16)⟩,⟨Z1021,(R (R Z2857 u103 103) u120 120),(R Z6390 u118 118),Z1021⟩,⟨(R u91 Z1387 91),(R Z3314 u120 120),(R (R Z7129 u98 98) u104 104),(R u91 Z1387 91)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R u108 Z1853 108),Z3747,(R Z7774 u104 104)⟩,⟨Z739,Z2437,Z5136,Z739⟩,⟨(R u21 Z1100 21),(R u57 Z2929 57),(R (R Z6540 u98 98) u104 104),(R u21 Z1100 21)⟩,⟨(R Z1494 u85 85),Z3386,(R (R Z7371 u104 104) u110 110),(R Z1494 u85 85)⟩⟩⟩,⟨⟨⟨(R u10 (R u1 Z37 1) 10),(R u91 Z1584 91),Z3488,(R Z7558 u118 118)⟩,⟨(R u10 Z485 10),(R u57 Z2067 57),(R Z3975 u8 8),(R Z7846 u118 118)⟩,⟨(R u65 Z859 65),(R (R Z2592 u98 98) u118 118),Z5841,(R u65 Z859 65)⟩,⟨Z1201,(R u57 (R u27 Z3015 27) 57),(R Z6704 u118 118),Z1201⟩⟩,⟨⟨(R u65 Z125 65),Z1650,Z3619,(R (R Z7689 u98 98) u104 104)⟩,⟨(R Z639 u5 5),(R u108 Z2254 108),(R Z4762 u8 8),(R Z639 u5 5)⟩,⟨(R u91 Z970 91),(R u37 Z2703 37),(R Z6138 u104 104),(R u91 Z970 91)⟩,⟨(R Z1354 u74 74),(R (R Z3208 u110 110) u118 118),(R (R Z6860 u104 104) u118 118),(R Z1354 u74 74)⟩⟩,⟨⟨Z192,(R (R Z1817 u97 97) u103 103),Z3689,(R (R (R Z7745 u98 98) u104 104) u118 118)⟩,⟨(R u16 (R u10 Z683 10) 16),(R Z2351 u38 38),Z4960,(R u16 (R u10 Z683 10) 16)⟩,⟨Z1032,(R u56 Z2863 56),(R Z6462 u104 104),Z1032⟩,⟨(R u91 Z1393 91),Z3319,(R (R Z7146 u104 104) u110 110),(R u91 Z1393 91)⟩⟩,⟨⟨(R (R Z349 u69 69) u103 103),(R u37 Z1882 37),Z3756,Z7789⟩,⟨Z768,(R u16 Z2450 16),Z5235,Z768⟩,⟨Z1108,(R u121 Z2934 121),(R Z6564 u98 98),Z1108⟩,⟨Z1501,Z3413,(R Z7376 u104 104),Z1501⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z1509,Z3441,(R (R Z7523 u98 98) u104 104)⟩,⟨Z385,(R u37 Z1960 37),Z3817,(R (R Z7806 u104 104) u110 110)⟩,⟨(R Z774 u80 80),Z2488,Z5479,(R Z774 u80 80)⟩,⟨(R u70 Z1138 70),(R u121 Z2942 121),Z6594,(R u70 Z1138 70)⟩⟩,⟨⟨(R u1 Z45 1),(R u91 Z1597 91),Z3517,(R (R Z7649 u98 98) u118 118)⟩,⟨(R u91 Z557 91),(R u10 Z2135 10),(R Z4739 u8 8),(R u91 Z557 91)⟩,⟨Z906,Z2639,Z5986,Z906⟩,⟨(R Z1252 u120 120),(R Z3075 u44 44),(R Z6821 u104 104),(R Z1252 u120 120)⟩⟩,⟨⟨Z141,(R u37 (R u1 Z1672 1) 37),Z3637,(R Z7707 u104 104)⟩,⟨Z647,(R u108 Z2264 108),(R Z4853 u8 8),Z647⟩,⟨Z989,Z2762,(R Z6262 u104 104),Z989⟩,⟨(R u91 Z1378 91),Z3246,(R Z7085 u98 98),(R u91 Z1378 91)⟩⟩,⟨⟨(R u102 (R u70 Z291 70) 102),(R u52 Z1824 52),Z3708,(R (R Z7760 u98 98) u118 118)⟩,⟨(R (R (R Z720 u74 74) u80 80) u110 110),Z2389,Z5092,(R (R (R Z720 u74 74) u80 80) u110 110)⟩,⟨(R u21 (R Z1063 u5 5) 21),(R u56 (R u52 Z2871 52) 56),(R Z6501 u104 104),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u91 Z1423 91),Z3353,(R (R Z7160 u110 110) u118 118),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u1 Z17 1),Z1518,Z3447,(R Z7531 u104 104)⟩,⟨(R Z455 u74 74),(R u37 Z1970 37),Z3841,(R Z7811 u104 104)⟩,⟨(R u16 (R Z798 u8 8) 16),Z2541,Z5611,(R u16 (R Z798 u8 8) 16)⟩,⟨(R u21 Z1164 21),(R u57 Z2954 57),(R Z6624 u104 104),(R u21 Z1164 21)⟩⟩,⟨⟨Z88,(R u16 Z1622 16),Z3524,(R Z7662 u104 104)⟩,⟨(R u16 (R u10 Z576 10) 16),Z2170,(R Z4744 u8 8),(R u16 (R u10 Z576 10) 16)⟩,⟨Z931,(R u56 (R u52 Z2648 52) 56),(R Z5998 u104 104),Z931⟩,⟨(R u121 (R u91 Z1293 91) 121),(R u121 Z3144 121),(R Z6839 u98 98),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨(R Z166 u8 8),Z1765,Z3645,(R (R Z7720 u110 110) u118 118)⟩,⟨Z671,(R u108 Z2274 108),(R Z4889 u8 8),Z671⟩,⟨(R u52 Z1008 52),(R (R (R Z2853 u103 103) u117 117) u120 120),Z6288,(R u52 Z1008 52)⟩,⟨(R u91 Z1383 91),Z3264,(R Z7115 u118 118),(R u91 Z1383 91)⟩⟩,⟨⟨Z300,Z1831,Z3743,(R (R Z7770 u104 104) u110 110)⟩,⟨(R u16 Z729 16),(R (R Z2432 u103 103) u109 109),Z5100,(R u16 Z729 16)⟩,⟨(R u21 Z1096 21),(R u56 (R u52 Z2876 52) 56),(R (R Z6537 u98 98) u104 104),(R u21 Z1096 21)⟩,⟨(R u91 Z1428 91),Z3382,(R (R Z7354 u98 98) u104 104),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z1551,Z3471,(R Z7544 u104 104)⟩,⟨(R u10 Z481 10),(R u37 Z1974 37),Z3866,(R (R Z7834 u110 110) u118 118)⟩,⟨(R u16 (R Z803 u8 8) 16),Z2560,Z5780,(R u16 (R Z803 u8 8) 16)⟩,⟨Z1183,(R u121 Z2981 121),(R Z6666 u110 110),Z1183⟩⟩,⟨⟨(R u65 Z115 65),Z1641,Z3598,(R (R Z7675 u110 110) u118 118)⟩,⟨(R (R Z612 u74 74) u80 80),(R u108 Z2205 108),(R Z4751 u8 8),(R (R Z612 u74 74) u80 80)⟩,⟨Z935,(R u56 (R u52 Z2658 52) 56),(R Z6018 u118 118),Z935⟩,⟨(R u10 Z1324 10),Z3174,Z6851,(R u10 Z1324 10)⟩⟩,⟨⟨Z189,(R (R Z1813 u97 97) u103 103),Z3666,(R Z7739 u98 98)⟩,⟨(R u10 Z677 10),(R u37 Z2291 37),Z4953,(R u10 Z677 10)⟩,⟨Z1026,(R (R Z2858 u103 103) u117 117),(R Z6392 u118 118),Z1026⟩,⟨(R u91 Z1388 91),(R Z3315 u120 120),(R (R Z7134 u98 98) u118 118),(R u91 Z1388 91)⟩⟩,⟨⟨(R Z326 u5 5),(R (R (R Z1867 u98 98) u104 104) u116 116),Z3749,(R Z7775 u104 104)⟩,⟨Z761,(R u16 Z2439 16),Z5146,Z761⟩,⟨(R u21 Z1102 21),(R u121 Z2930 121),(R (R Z6546 u98 98) u110 110),(R u21 Z1102 21)⟩,⟨(R Z1495 u85 85),Z3388,(R Z7372 u104 104),(R Z1495 u85 85)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u91 Z1585 91),Z3491,(R Z7564 u118 118)⟩,⟨(R u91 Z544 91),(R u121 Z2093 121),(R Z4733 u8 8),(R u91 Z544 91)⟩,⟨(R u65 Z866 65),(R (R (R Z2593 u98 98) u116 116) u118 118),Z5854,(R u65 Z866 65)⟩,⟨(R u56 Z1208 56),(R u121 (R u91 Z3029 91) 121),(R Z6740 u104 104),(R u56 Z1208 56)⟩⟩,⟨⟨(R u65 Z126 65),(R Z1653 u80 80),Z3620,(R (R Z7694 u98 98) u118 118)⟩,⟨(R Z640 u5 5),(R u108 Z2256 108),(R Z4787 u8 8),(R Z640 u5 5)⟩,⟨(R u91 Z971 91),(R u37 (R u21 Z2710 21) 37),(R Z6158 u118 118),(R u91 Z971 91)⟩,⟨(R Z1356 u74 74),(R (R Z3209 u110 110) u118 118),(R Z6861 u104 104),(R Z1356 u74 74)⟩⟩,⟨⟨Z193,Z1818,Z3690,(R (R Z7746 u98 98) u104 104)⟩,⟨(R u16 (R u10 Z684 10) 16),(R Z2353 u38 38),Z4964,(R u16 (R u10 Z684 10) 16)⟩,⟨Z1036,(R u56 (R u52 Z2864 52) 56),(R Z6464 u104 104),Z1036⟩,⟨(R u27 Z1395 27),Z3326,(R Z7147 u104 104),(R u27 Z1395 27)⟩⟩,⟨⟨(R (R Z350 u69 69) u103 103),(R u37 Z1883 37),Z3757,(R Z7794 u118 118)⟩,⟨Z770,(R u16 Z2451 16),Z5278,Z770⟩,⟨Z1113,(R u121 Z2935 121),(R Z6570 u104 104),Z1113⟩,⟨Z1504,Z3415,(R (R Z7385 u110 110) u118 118),Z1504⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p12678 ok12678)
