import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1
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
private def s42614 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 141304224522429) (lf 155655) (lf 155655)) (node (lf 8412490009117514285188) (lf 1008916280780783688) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 70922862469153) (lf 806241099852414990) (lf 70922862469153) (lf 70922862469153)) (node (lf 9371954918370892693662) (lf 8191201130125690634266) (lf 9371954918370892693662) (lf 9371954918370892693662))) (node (node (lf 221203) (lf 3318163) (lf 221203) (lf 221203)) (node (lf 61026184060943) (lf 1134999474738790440) (lf 61026184060943) (lf 61026184060943)) (node (lf 7896134315035445444742) (lf 1112496871911751728) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407143526599) (lf 8707755003485306273824) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 2214830107) (lf 3375425) (lf 2214830107) (lf 2214830107)) (node (lf 1098979476296319140) (lf 7895918118056491204636) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8043744303020015894674) (lf 129754385449040) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 7449960495) (lf 7305757426680649449520) (lf 7449960495) (lf 7449960495))) (node (node (lf 18144022470681) (lf 3441021) (lf 18144022470681) (lf 18144022470681)) (node (lf 68723570860061) (lf 9150548923247225389096) (lf 68723570860061) (lf 68723570860061)) (node (lf 6107586587) (lf 846754800640425998) (lf 6107586587) (lf 6107586587)) (node (lf 16980582645) (lf 8117459212916736180292) (lf 16980582645) (lf 16980582645)))) (node (node (node (lf 1597603) (lf 141304358985951) (lf 1597603) (lf 1597603)) (node (lf 1384489) (lf 1135032463510175844) (lf 1384489) (lf 1384489)) (node (lf 141300197728417) (lf 1112477079225761818) (lf 141300197728417) (lf 141300197728417)) (node (lf 123710025212065) (lf 999883785980477466) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 1243039678521868306) (lf 3244303) (lf 1243039678521868306) (lf 1243039678521868306)) (node (lf 12819226767) (lf 1026919680751468596) (lf 12819226767) (lf 12819226767)) (node (lf 13490503876) (lf 1153057306105086000) (lf 13490503876) (lf 13490503876)) (node (lf 991333) (lf 9445795903220870905888) (lf 991333) (lf 991333))) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 1368215) (lf 7379472334386467536924) (lf 1368215) (lf 1368215)) (node (lf 1761367) (lf 1112519964743286878) (lf 1761367) (lf 1761367)) (node (lf 909421) (lf 8191246178216592326704) (lf 909421) (lf 909421))) (node (node (lf 123705863954577) (lf 138551552508028) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115557187757) (lf 9371810775139363586092) (lf 106115557187757) (lf 106115557187757)) (node (lf 68725718556701) (lf 8707754993589701623822) (lf 68725718556701) (lf 68725718556701)) (node (lf 2089207) (lf 9445732872617296904260) (lf 2089207) (lf 2089207)))) (node (node (node (lf 2751668231) (lf 8658083961) (lf 2751668231) (lf 2751668231)) (node (lf 12550774947) (lf 1134990678645768216) (lf 12550774947) (lf 12550774947)) (node (lf 1630403) (lf 1112479278651703328) (lf 1630403) (lf 1630403)) (node (lf 15504007331) (lf 8117306070738196004896) (lf 15504007331) (lf 15504007331))) (node (node (lf 7895918115861830975622) (lf 3244321) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 11215908654132681343016) (lf 1117002668415320136) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 14832738501) (lf 1153057306910392380) (lf 14832738501) (lf 14832738501)) (node (lf 13355992209000642732130) (lf 8707709969688055742500) (lf 13355992209000642732130) (lf 13355992209000642732130))) (node (node (lf 52229017165839) (lf 3277149) (lf 52229017165839) (lf 52229017165839)) (node (lf 16711622837) (lf 9371846795140289593372) (lf 16711622837) (lf 16711622837)) (node (lf 14430150857) (lf 8707556835206096961550) (lf 14430150857) (lf 14430150857)) (node (lf 1056849) (lf 8781713125362212110384) (lf 1056849) (lf 1056849))) (node (node (lf 8265006124671624741008) (lf 900827138461597726) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 139100905906333) (lf 9298276004821570879540) (lf 139100905906333) (lf 139100905906333)) (node (lf 8265136760400524181660) (lf 9445795893325266255886) (lf 8265136760400524181660) (lf 8265136760400524181660)) (node (lf 16980599019) (lf 8781713137456840015942) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 87420906365063) (lf 141304358969537) (lf 87420906365063) (lf 87420906365063)) (node (lf 59927477723173) (lf 1144000076923781148) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412634141899923931268) (lf 1112485875990003748) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 134706081079493) (lf 846764696245076000) (lf 134706081079493) (lf 134706081079493))) (node (node (lf 87421711769747) (lf 3309873) (lf 87421711769747) (lf 87421711769747)) (node (lf 1466419) (lf 6198808653873847435288) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 108863664291910) (lf 16040714439) (lf 16040714439)) (node (lf 8389500973) (lf 990882084149657636) (lf 8389500973) (lf 8389500973))) (node (node (lf 105014166282383) (lf 3391859) (lf 105014166282383) (lf 105014166282383)) (node (lf 12685107355) (lf 8264925063722461151272) (lf 12685107355) (lf 12685107355)) (node (lf 15101141145) (lf 738668409583337486) (lf 15101141145) (lf 15101141145)) (node (lf 2056419) (lf 990895278289190972) (lf 2056419) (lf 2056419))) (node (node (lf 10773348923201055662114) (lf 900827139937992756) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 12953575611) (lf 8412724213885960978504) (lf 12953575611) (lf 12953575611)) (node (lf 105785658228184424664186910) (lf 738675006653104154) (lf 105785658228184424664186910) (lf 105785658228184424664186910)) (node (lf 114852675792889672658419804) (lf 8781713149551467921500) (lf 114852675792889672658419804) (lf 114852675792889672658419804))))) (node (node (node (node (lf 548883) (lf 139104127525053) (lf 548883) (lf 548883)) (node (lf 2751782947) (lf 1135017070347386952) (lf 2751782947) (lf 2751782947)) (node (lf 96718788228421268019740704) (lf 882803942785318926) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 70925010329693) (lf 882790194729222170) (lf 70925010329693) (lf 70925010329693))) (node (node (lf 10403111059) (lf 3211529) (lf 10403111059) (lf 10403111059)) (node (lf 91277957943850287122137102) (lf 837764098355052588) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 1646665) (lf 98418102501424) (lf 1646665) (lf 1646665)) (node (lf 1108016365720846534) (lf 999887084515360800) (lf 1108016365720846534) (lf 1108016365720846534))) (node (node (lf 4093878299) (lf 3522881) (lf 4093878299) (lf 4093878299)) (node (lf 93696104730989123072213014) (lf 6420223628153316507676) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 6241820741) (lf 130853897093200) (lf 6241820741) (lf 6241820741)) (node (lf 69826438291503) (lf 8707709976285125509168) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 35736342732825) (lf 3408255) (lf 35736342732825) (lf 35736342732825)) (node (lf 35738221912093) (lf 9150620980841263448104) (lf 35738221912093) (lf 35738221912093)) (node (lf 16846135515) (lf 8781496933888400261134) (lf 16846135515) (lf 16846135515)) (node (lf 16980549861) (lf 9445624786226239815748) (lf 16980549861) (lf 16980549861)))) (node (node (node (lf 1105927) (lf 140204578824415) (lf 1105927) (lf 1105927)) (node (lf 3288670245) (lf 1144040762276560998) (lf 3288670245) (lf 3288670245)) (node (lf 141300197630113) (lf 891811142845382682) (lf 141300197630113) (lf 141300197630113)) (node (lf 17248821469) (lf 8191345245313766752282) (lf 17248821469) (lf 17248821469))) (node (node (lf 2080579607) (lf 3227925) (lf 2080579607) (lf 2080579607)) (node (lf 131404458745999) (lf 1008908580776837178) (lf 131404458745999) (lf 131404458745999)) (node (lf 1486246157188972610) (lf 103366106153020) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 8120999977) (lf 7305703376888051138596) (lf 8120999977) (lf 8120999977))) (node (node (lf 121508719730843) (lf 3178833) (lf 121508719730843) (lf 121508719730843)) (node (lf 4362543157) (lf 7379508363183486566428) (lf 4362543157) (lf 4362543157)) (node (lf 12618104419007622332438) (lf 1112519965682810988) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 1056879) (lf 990888681219424304) (lf 1056879) (lf 1056879))) (node (node (lf 123705863938201) (lf 900827138058944536) (lf 123705863938201) (lf 123705863938201)) (node (lf 103916399599773) (lf 9371954890327439704108) (lf 103916399599773) (lf 103916399599773)) (node (lf 12839492374438441811996) (lf 999877188910710798) (lf 12839492374438441811996) (lf 12839492374438441811996)) (node (lf 13872528070710259515448) (lf 990900775847329862) (lf 13872528070710259515448) (lf 13872528070710259515448)))) (node (node (node (lf 145140367032326) (lf 8658067577) (lf 145140367032326) (lf 145140367032326)) (node (lf 128654538801314) (lf 774704907478728732) (lf 128654538801314) (lf 128654538801314)) (node (lf 55531042054213) (lf 1112497970349654048) (lf 55531042054213) (lf 55531042054213)) (node (lf 6778806309) (lf 9445471644047699640352) (lf 6778806309) (lf 6778806309))) (node (node (lf 466969) (lf 3457315) (lf 466969) (lf 466969)) (node (lf 97318524493969) (lf 1135023663994601556) (lf 97318524493969) (lf 97318524493969)) (node (lf 1695823) (lf 107764152664132) (lf 1695823) (lf 1695823)) (node (lf 1941739) (lf 882795692287361060) (lf 1941739) (lf 1941739))) (node (node (lf 52228882915343) (lf 3318163) (lf 52228882915343) (lf 52228882915343)) (node (lf 12416524441) (lf 9371909845535072895004) (lf 12416524441) (lf 12416524441)) (node (lf 16711950551) (lf 7231844330904412749838) (lf 16711950551) (lf 16711950551)) (node (lf 1007733) (lf 882808886426894396) (lf 1007733) (lf 1007733))) (node (node (lf 10699552943005363372067) (lf 900827139132686376) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 9298023808194401632412) (lf 8412616123096857378880) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 9298167940976408625308) (lf 6936696432321592819738) (lf 9298167940976408625308) (lf 9298167940976408625308)) (node (lf 17114816731) (lf 1062970465587003472) (lf 17114816731) (lf 17114816731)))) (node (node (node (lf 783713206245908614) (lf 141304224555201) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 11879686309) (lf 1008893187614048286) (lf 11879686309) (lf 11879686309)) (node (lf 98531217821735768226848834) (lf 891811143516471332) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1099008066820260036) (lf 8781496943784004911136) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 120409073885339) (lf 3359031) (lf 120409073885339) (lf 120409073885339)) (node (lf 417811) (lf 7379400274593406222360) (lf 417811) (lf 417811)) (node (lf 16040714383) (lf 1112511167039520838) (lf 16040714383) (lf 16040714383)) (node (lf 139104127590573) (lf 1153011673150914596) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 122606218076311) (lf 3195253) (lf 122606218076311) (lf 122606218076311)) (node (lf 16845856923) (lf 9297969753449839362088) (lf 16845856923) (lf 16845856923)) (node (lf 1008923978503880856) (lf 9445471634152094990350) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 1859763) (lf 1153024867290447932) (lf 1859763) (lf 1859763))) (node (node (lf 125905424130211) (lf 1135014320561684532) (lf 125905424130211) (lf 125905424130211)) (node (lf 12819325103) (lf 9371954905720602493000) (lf 12819325103) (lf 12819325103)) (node (lf 140202833862875) (lf 7231916395095520575514) (lf 140202833862875) (lf 140202833862875)) (node (lf 114852675792886373586534460) (lf 9445795937305731367006) (lf 114852675792886373586534460) (lf 114852675792886373586534460))))) (node (node (node (node (lf 1204357) (lf 9445872513899808129212) (lf 1204357) (lf 1204357)) (node (lf 6912598055) (lf 1144030866671910996) (lf 6912598055) (lf 6912598055)) (node (lf 106115691323553) (lf 78073312182286) (lf 106115691323553) (lf 106115691323553)) (node (lf 70925010329633) (lf 9445615755937240875034) (lf 70925010329633) (lf 70925010329633))) (node (node (lf 5704458259) (lf 3178765) (lf 5704458259) (lf 5704458259)) (node (lf 16040468655) (lf 1026915282704957484) (lf 16040468655) (lf 16040468655)) (node (lf 5436416071) (lf 999897535378866224) (lf 5436416071) (lf 5436416071)) (node (lf 9076870067985174806694) (lf 8191345248612301635616) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 270365) (lf 3227973) (lf 270365) (lf 270365)) (node (lf 1515671) (lf 7822176177757792567324) (lf 1515671) (lf 1515671)) (node (lf 14832804051) (lf 1062970465587003443) (lf 14832804051) (lf 14832804051)) (node (lf 140203773452463) (lf 882802289357127728) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10625612834976808796184) (lf 107212853870620) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 68723570810925) (lf 7084360466799689891884) (lf 68723570810925) (lf 68723570810925)) (node (lf 14967070875) (lf 8117450176030667472910) (lf 14967070875) (lf 14967070875)) (node (lf 16443547829) (lf 1071964470836330564) (lf 16443547829) (lf 16443547829)))) (node (node (node (lf 581639) (lf 9445881521099734106302) (lf 581639) (lf 581639)) (node (lf 97318121824421) (lf 711652313672171544) (lf 97318121824421) (lf 97318121824421)) (node (lf 9445602264933595480224) (lf 135800021450778) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 1153045214564941984) (lf 8707863086577828479002) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 10671562903) (lf 3195163) (lf 10671562903) (lf 10671562903)) (node (lf 3288719405) (lf 954868683783176256) (lf 3288719405) (lf 3288719405)) (node (lf 1925325) (lf 999902477677985843) (lf 1925325) (lf 1925325)) (node (lf 598057) (lf 8707655926492527198244) (lf 598057) (lf 598057))) (node (node (lf 990895282853224602) (lf 3342673) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 4362543145) (lf 7084387479601361141788) (lf 4362543145) (lf 4362543145)) (node (lf 14430134423) (lf 1153057310265835630) (lf 14430134423) (lf 14430134423)) (node (lf 8657952817) (lf 1153018270220681264) (lf 8657952817) (lf 8657952817))) (node (node (lf 106113677861009) (lf 1144021517937393688) (lf 106113677861009) (lf 106113677861009)) (node (lf 106115557138589) (lf 9297996781644673400884) (lf 106115557138589) (lf 106115557138589)) (node (lf 121510733455517) (lf 8191345238716696985614) (lf 121510733455517) (lf 121510733455517)) (node (lf 1153058410315284664) (lf 1153030364848586822) (lf 1153058410315284664) (lf 1153058410315284664)))) (node (node (node (lf 2195500) (lf 8658067521) (lf 2195500) (lf 2195500)) (node (lf 1417261) (lf 864776900026302492) (lf 1417261) (lf 1417261)) (node (lf 1459221260487139394) (lf 135800424103968) (lf 1459221260487139394) (lf 1459221260487139394)) (node (lf 7315693605) (lf 792721500716531744) (lf 7315693605) (lf 7315693605))) (node (node (lf 101165808427158) (lf 3375405) (lf 101165808427158) (lf 101165808427158)) (node (lf 106114751766673) (lf 1026943870007279712) (lf 106114751766673) (lf 106114751766673)) (node (lf 5436465167) (lf 1112510067393658948) (lf 5436465167) (lf 5436465167)) (node (lf 1925347) (lf 8781532974780047196196) (lf 1925347) (lf 1925347))) (node (node (lf 86441664369572614550798358) (lf 3514795) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1531963) (lf 9371981903129110954012) (lf 1531963) (lf 1531963)) (node (lf 16711868569) (lf 8191075022739054264334) (lf 16711868569) (lf 16711868569)) (node (lf 2023669) (lf 8781532987974186729532) (lf 2023669) (lf 2023669))) (node (node (lf 1368227) (lf 1135014319756378152) (lf 1368227) (lf 1368227)) (node (lf 4362592315) (lf 8412724209487914467392) (lf 4362592315) (lf 4362592315)) (node (lf 53332690034719) (lf 8117288053041151606810) (lf 53332690034719) (lf 53332690034719)) (node (lf 2072701) (lf 1071978764487606352) (lf 2072701) (lf 2072701)))) (node (node (node (lf 927837191354310790) (lf 9482770506747171569856) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 15906218149) (lf 810740301567524904) (lf 15906218149) (lf 15906218149)) (node (lf 98531217821735768159698950) (lf 1112510065246175268) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 9003074083391570215076) (lf 8117450185926272122912) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 120409073868947) (lf 3506487) (lf 120409073868947) (lf 120409073868947)) (node (lf 1466515) (lf 9371648634557661675544) (lf 1466515) (lf 1466515)) (node (lf 1728595) (lf 1112519963132674118) (lf 1728595) (lf 1728595)) (node (lf 1135037413930598572) (lf 9445723847825856102436) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 122608365592719) (lf 3424633) (lf 122608365592719) (lf 122608365592719)) (node (lf 35738222026797) (lf 9298023796645367906344) (lf 35738222026797) (lf 35738222026797)) (node (lf 1117015867118911640) (lf 792711605111881742) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 8389599349) (lf 9445723861019995635772) (lf 8389599349) (lf 8389599349))) (node (node (lf 125905692598437) (lf 900827140743299136) (lf 125905692598437) (lf 125905692598437)) (node (lf 17114325167) (lf 9371981927318366765128) (lf 17114325167) (lf 17114325167)) (node (lf 123710025097375) (lf 8191147086930162090010) (lf 123710025097375) (lf 123710025097375)) (lf 139105067180253)))) (node (node (node (node (lf 1335431) (lf 70927023726687) (lf 1335431) (lf 1335431)) (node (lf 15503515811) (lf 1135030264486920288) (lf 15503515811) (lf 15503515811)) (node (lf 106115557171361) (lf 1071934784022142990) (lf 106115557171361) (lf 106115557171361)) (node (lf 70925010214945) (lf 8707755000186771390490) (lf 70925010214945) (lf 70925010214945))) (node (node (lf 5704491033) (lf 3293453) (lf 5704491033) (lf 5704491033)) (node (lf 131404458762415) (lf 837768496401563700) (lf 131404458762415) (lf 131404458762415)) (node (lf 5436416069) (lf 1071955129416925232) (lf 5436416069) (lf 5436416069)) (node (lf 991335) (lf 8707863089876363362336) (lf 991335) (lf 991335))) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (node (lf 1466519) (lf 9150341751067296202780) (lf 1466519) (lf 1466519)) (node (lf 16443482325) (lf 1071977664975962163) (lf 16443482325) (lf 16443482325)) (node (lf 1076488969238724782) (lf 8781532981377116962864) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 88521357631633) (lf 109964250185800) (lf 88521357631633) (lf 88521357631633)) (node (lf 95509714830349899919622172) (lf 7084387488397454164012) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 1810525) (lf 9445615749340171108366) (lf 1810525) (lf 1810525)) (node (lf 1040503) (lf 8781641078763290329156) (lf 1040503) (lf 1040503)))) (node (node (node (lf 13355835527) (lf 2105473) (lf 13355835527) (lf 13355835527)) (node (lf 101166882300070) (lf 963853892805378072) (lf 101166882300070) (lf 101166882300070)) (node (lf 581699) (lf 1071955127940530202) (lf 581699) (lf 581699)) (node (lf 15504023779) (lf 6936714450018637217824) (lf 15504023779) (lf 15504023779))) (node (node (lf 14429642899) (lf 3440927) (lf 14429642899) (lf 14429642899)) (node (lf 35737416605737) (lf 1144019868133081152) (lf 35737416605737) (lf 35737416605737)) (node (lf 1794243) (lf 1062952878165819452) (lf 1794243) (lf 1794243)) (node (lf 7315742819) (lf 7305757420083579682852) (lf 7315742819) (lf 7315742819))) (node (node (lf 18144022454287) (lf 3408215) (lf 18144022454287) (lf 18144022454287)) (node (lf 8120639513) (lf 8265042150715703230492) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631495) (lf 7305604285601620901902) (lf 122609976631495) (lf 122609976631495)) (node (lf 892977) (lf 9445723854422925869104) (lf 892977) (lf 892977))) (node (node (lf 7084274890716363292816) (lf 954870333855924252) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 139101174472861) (lf 8486403092794760036404) (lf 139101174472861) (lf 139101174472861)) (node (lf 139103322218653) (lf 8707863079980758712334) (lf 139103322218653) (lf 139103322218653)) (node (lf 8389615675) (lf 9445723866517553774662) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1215997190170861574) (lf 141304359002361) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4094042157) (lf 1008892088102420508) (lf 4094042157) (lf 4094042157)) (node (lf 125908377247941) (lf 1112518861070893088) (lf 125908377247941) (lf 125908377247941)) (node (lf 59930162274341) (lf 8781442900588476366880) (lf 59930162274341) (lf 59930162274341))) (node (node (lf 10404224882845128286226) (lf 3457327) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 797232803100295312) (lf 1117018061578109028) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 7449862223) (lf 1071964470836232243) (lf 7449862223) (lf 7449862223)) (node (lf 8389501035) (lf 8191246171619522560036) (lf 8389501035) (lf 8389501035))) (node (node (lf 105014166282395) (lf 3309933) (lf 105014166282395) (lf 105014166282395)) (node (lf 94905178124558541550665754) (lf 7895981175048344272936) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711852233) (lf 6493992582353198022670) (lf 16711852233) (lf 16711852233)) (node (lf 2056439) (lf 8191246184813662093372) (lf 2056439) (lf 2056439))) (node (node (lf 55528088969251) (lf 1026927928967725100) (lf 55528088969251) (lf 55528088969251)) (node (lf 4228341807) (lf 9298276011418640646208) (lf 4228341807) (lf 4228341807)) (node (lf 52232909938719) (lf 9445453626350655242266) (lf 52232909938719) (lf 52232909938719)) (node (lf 70926889492541) (lf 1153052355081388112) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 11812348046) (lf 3162371) (lf 11812348046) (lf 11812348046)) (node (lf 130304812916909) (lf 1008898685172187176) (lf 130304812916909) (lf 130304812916909)) (node (lf 127008023060679) (lf 1071946878650048548) (lf 127008023060679) (lf 127008023060679)) (node (lf 7449927751) (lf 9445615759235775758368) (lf 7449927751) (lf 7449927751))) (node (node (lf 981886983818403986) (lf 3522875) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 103916265447589) (lf 8412526029114077249560) (lf 103916265447589) (lf 103916265447589)) (node (lf 14698586323) (lf 135804450734160) (lf 14698586323) (lf 14698586323)) (node (lf 1135037413527748780) (lf 8781713118765142343716) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 8191210140627843104910) (lf 3219847) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 33539064504349) (lf 8486403086197690269736) (lf 33539064504349) (lf 33539064504349)) (node (lf 8255152219) (lf 8781442890692871716878) (lf 8255152219) (lf 8255152219)) (node (lf 8389566517) (lf 8781713131959281877052) (lf 8389566517) (lf 8389566517))) (node (node (lf 125905692565637) (lf 1116999922857476160) (lf 125905692565637) (lf 125905692565637)) (node (lf 35738221944865) (lf 98418102820912) (lf 35738221944865) (lf 35738221944865)) (node (lf 9371954918371161194702) (lf 7231970438291049119770) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 141304224719069))))) (node (node (node (node (node (lf 286727) (lf 139104664527069) (lf 286727) (lf 286727)) (node (lf 8412526037914533249156) (lf 1026930679290298440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 96718788228421268288241712) (lf 1112485874513608718) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 9371950412022486253726) (lf 8707709964190497603610) (lf 9371950412022486253726) (lf 9371950412022486253726))) (node (node (lf 679955) (lf 3547567) (lf 679955) (lf 679955)) (node (lf 61026049777679) (lf 1144006673993547816) (lf 61026049777679) (lf 61026049777679)) (node (lf 8486430125394151096454) (lf 891811144321777712) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407143526567) (lf 8781541979780278698016) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 33537319477275) (lf 3408193) (lf 33537319477275) (lf 33537319477275)) (node (lf 1098981675319574692) (lf 8264852999531353325596) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1744981) (lf 129750358917200) (lf 1744981) (lf 1744981)) (node (lf 8523735143) (lf 846773492338098224) (lf 8523735143) (lf 8523735143))) (node (node (lf 53328528793629) (lf 3539325) (lf 53328528793629) (lf 53328528793629)) (node (lf 35738221977645) (lf 9150593959243499175976) (lf 35738221977645) (lf 35738221977645)) (node (lf 8255135771) (lf 8117414147233648443406) (lf 8255135771) (lf 8255135771)) (node (lf 16712114405) (lf 8191246189211708604484) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 873787397950718084) (lf 141304358887647) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2751782949) (lf 1144039662764933220) (lf 2751782949) (lf 2751782949)) (node (lf 106115288670369) (lf 792718200235491354) (lf 106115288670369) (lf 106115288670369)) (node (lf 17248821471) (lf 1062934181703188506) (lf 17248821471) (lf 17248821471))) (node (node (lf 1243039680132513810) (lf 3260687) (lf 1243039680132513810) (lf 1243039680132513810)) (node (lf 16040583343) (lf 1116991673299042356) (lf 16040583343) (lf 16040583343)) (node (lf 745551) (lf 891816092325429308) (lf 745551) (lf 745551)) (node (lf 827465) (lf 9445804910420125663264) (lf 827465) (lf 827465))) (node (node (lf 6241624093) (lf 3195211) (lf 6241624093) (lf 6241624093)) (node (lf 2023591) (lf 9297933718055750565916) (lf 2023591) (lf 2023591)) (node (lf 52232641470535) (lf 1071986461069115443) (lf 52232641470535) (lf 52232641470535)) (node (lf 8657952877) (lf 8707755012281399296048) (lf 8657952877) (lf 8657952877))) (node (node (lf 123708011454623) (lf 878287699444989976) (lf 123708011454623) (lf 123708011454623)) (node (lf 106115557187741) (lf 8265042159511796252716) (lf 106115557187741) (lf 106115557187741)) (node (lf 12839366271999406669852) (lf 8781541969884674048014) (lf 12839366271999406669852) (lf 12839366271999406669852)) (node (lf 2023655) (lf 8781713136357328388164) (lf 2023655) (lf 2023655)))) (node (node (node (lf 4899282969) (lf 70927023808577) (lf 4899282969) (lf 4899282969)) (node (lf 15772115117) (lf 1143997877900525592) (lf 15772115117) (lf 15772115117)) (node (lf 1728707) (lf 806241101060374560) (lf 1728707) (lf 1728707)) (node (lf 8634112179769926238370) (lf 8191093047033168429088) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1253401) (lf 3277089) (lf 1253401) (lf 1253401)) (node (lf 106114751783085) (lf 1135017066924834888) (lf 106114751783085) (lf 106114751783085)) (node (lf 15906480325) (lf 891820490371940420) (lf 15906480325) (lf 15906480325)) (node (lf 16040960235) (lf 8781496945983028166692) (lf 16040960235) (lf 16040960235))) (node (node (lf 17044242358287) (lf 3342685) (lf 17044242358287) (lf 17044242358287)) (node (lf 12953526441) (lf 9150539909450900865052) (lf 12953526441) (lf 12953526441)) (node (lf 16711868629) (lf 6051252710184853962766) (lf 16711868629) (lf 16711868629)) (node (lf 1056817) (lf 9445795912016963928112) (lf 1056817) (lf 1056817))) (node (node (lf 8265006124671490523280) (lf 1144021518340046878) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 7084401006900703232156) (lf 9298023806540972556346) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 9298167940976811344028) (lf 9445804900524521013262) (lf 9298167940976811344028) (lf 9298167940976811344028)) (node (lf 16980599003) (lf 9445795924111591833670) (lf 16980599003) (lf 16980599003)))) (node (node (node (lf 96216999387271) (lf 141304358772929) (lf 96216999387271) (lf 96216999387271)) (node (lf 7315234853) (lf 756691608480841758) (lf 7315234853) (lf 7315234853)) (node (lf 8412670170696942895236) (lf 846775147242684452) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 134706081079461) (lf 8117414157129253093408) (lf 134706081079461) (lf 134706081079461))) (node (node (lf 102815008792731) (lf 3391797) (lf 102815008792731) (lf 102815008792731)) (node (lf 434227) (lf 6346382606463792283672) (lf 434227) (lf 434227)) (node (lf 13893165199) (lf 135802974240838) (lf 13893165199) (lf 13893165199)) (node (lf 13429788191944845590572) (lf 999889283538616356) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 122606352326799) (lf 3424627) (lf 122606352326799) (lf 122606352326799)) (node (lf 16845873339) (lf 6862999535715749363752) (lf 16845873339) (lf 16845873339)) (node (lf 16711950489) (lf 8117306060842591354894) (lf 16711950489) (lf 16711950489)) (node (lf 2056403) (lf 999902477678149692) (lf 2056403) (lf 2056403))) (node (node (lf 10773348927599102173218) (lf 954870335466537012) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 12953575599) (lf 8486511190180933402696) (lf 12953575599) (lf 12953575599)) (node (lf 105785658228184424664121374) (lf 8707601877799440515098) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 114852675792889672658419772) (lf 9445795936206219739228) (lf 114852675792889672658419772) (lf 114852675792889672658419772))))) (node (node (node (node (lf 548899) (lf 9445872513900345131228) (lf 548899) (lf 548899)) (node (lf 3154452519) (lf 1144024269602144328) (lf 3154452519) (lf 3154452519)) (node (lf 96718788228420168508112928) (lf 1112497969141694478) (lf 96718788228420168508112928) (lf 96718788228420168508112928)) (node (lf 53332690051105) (lf 8117450182627737239578) (lf 53332690051105) (lf 53332690051105))) (node (node (lf 14161207443) (lf 3227913) (lf 14161207443) (lf 14161207443)) (node (lf 11879702695) (lf 864785696119324716) (lf 11879702695) (lf 11879702695)) (node (lf 44535120453701) (lf 96765009854512) (lf 44535120453701) (lf 44535120453701)) (node (lf 1108016365720846502) (lf 1062937480238071840) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 6241361947) (lf 3547567) (lf 6241361947) (lf 6241361947)) (node (lf 1515699) (lf 6641584557038233780252) (lf 1515699) (lf 1515699)) (node (lf 7852499029) (lf 130849870561360) (lf 7852499029) (lf 7852499029)) (node (lf 140203773485287) (lf 8781496952580097933360) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 53328528777241) (lf 3441023) (lf 53328528777241) (lf 53328528777241)) (node (lf 68723839311917) (lf 9372062974519473537064) (lf 68723839311917) (lf 68723839311917)) (node (lf 14832853147) (lf 9445579720543152078862) (lf 14832853147) (lf 14832853147)) (node (lf 16980549845) (lf 990899676335702084) (lf 16980549845) (lf 16980549845)))) (node (node (node (lf 122887) (lf 140204578824383) (lf 122887) (lf 122887)) (node (lf 335909) (lf 1135043458626453624) (lf 335909) (lf 335909)) (node (lf 7121298999747529801888) (lf 84667764465690) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 15101304993) (lf 8707854079378573721626) (lf 15101304993) (lf 15101304993))) (node (node (lf 5838675991) (lf 3277077) (lf 5838675991) (lf 5838675991)) (node (lf 8781505959783715618958) (lf 1035930178541109306) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 1695949) (lf 103362079621180) (lf 1695949) (lf 1695949)) (node (lf 6778593321) (lf 792723699739787300) (lf 6778593321) (lf 6778593321))) (node (node (lf 121508719763613) (lf 3211601) (lf 121508719763613) (lf 121508719763613)) (node (lf 3825639465) (lf 8412526031313100505116) (lf 3825639465) (lf 3825639465)) (node (lf 12618104422856248573974) (lf 1153051255569743923) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 909393) (lf 999895880608383024) (lf 909393) (lf 909393))) (node (node (lf 106113677893777) (lf 954870333587488792) (lf 106113677893777) (lf 106113677893777)) (node (lf 139100906021037) (lf 9372062976718496792620) (lf 139100906021037) (lf 139100906021037)) (node (lf 139103322218715) (lf 1062927584633421838) (lf 139103322218715) (lf 139103322218715)) (node (lf 17249018101) (lf 999907975236288582) (lf 17249018101) (lf 17249018101)))) (node (node (node (lf 1188989886728962054) (lf 70926889590881) (lf 1188989886728962054) (lf 1188989886728962054)) (node (lf 128655344124076) (lf 783712106733486108) (lf 128655344124076) (lf 128655344124076)) (node (lf 11953940565910847266882) (lf 87966299349024) (lf 11953940565910847266882) (lf 11953940565910847266882)) (node (lf 59930162520133) (lf 6936768493214165762080) (lf 59930162520133) (lf 59930162520133))) (node (node (lf 3825475609) (lf 3195173) (lf 3825475609) (lf 3825475609)) (node (lf 106114751783057) (lf 1008923973939626070) (lf 106114751783057) (lf 106114751783057)) (node (lf 5436465223) (lf 107760126132292) (lf 5436465223) (lf 5436465223)) (node (lf 16040943843) (lf 8117450188125295378468) (lf 16040943843) (lf 16040943843))) (node (node (lf 52231030431771) (lf 3342687) (lf 52231030431771) (lf 52231030431771)) (node (lf 16711622825) (lf 9371954881531346681884) (lf 16711622825) (lf 16711622825)) (node (lf 15101255833) (lf 7305631307199385174030) (lf 15101255833) (lf 15101255833)) (node (lf 958547) (lf 8117450201319434911804) (lf 958547) (lf 958547))) (node (node (lf 11208532131) (lf 1026927928699289640) (lf 11208532131) (lf 11208532131)) (node (lf 9298010295745849426076) (lf 8486403099391829803072) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 1826911) (lf 7231844337501482516506) (lf 1826911) (lf 1826911)) (node (lf 17114816699) (lf 1071977664975962192) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 927828394321764486) (lf 141303956119745) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12685025453) (lf 1144001176435408926) (lf 12685025453) (lf 12685025453)) (node (lf 98530627489893313900199942) (lf 98417297195044) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1099008066820260004) (lf 9445579730438756728864) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 102815008776339) (lf 3408183) (lf 102815008776339) (lf 102815008776339)) (node (lf 1482931) (lf 7822122132363240767512) (lf 1482931) (lf 1482931)) (node (lf 1071978770998018190) (lf 1062958375723958342) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 130307497500845) (lf 8191345250811324891172) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 105014032031887) (lf 3252619) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224227824150620029082) (lf 9297996775047603634216) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1117015867253227672) (lf 6936768483318561112078) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 1728691) (lf 8191345264005464424508) (lf 1728691) (lf 1728691))) (node (node (lf 125906229436579) (lf 1144021519816441908) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 8486529204579442917448) (lf 12819325087) (lf 12819325087)) (node (lf 123710025195679) (lf 7305703371390492999706) (lf 123710025195679) (lf 123710025195679)) (node (lf 141304224768237) (lf 9445804944504986124382) (lf 141304224768237) (lf 141304224768237))))) (node (node (node (node (lf 1335429) (lf 9335178535360133824700) (lf 1335429) (lf 1335429)) (node (lf 11745435815) (lf 1144031966183538774) (lf 11745435815) (lf 11745435815)) (node (lf 141300197744817) (lf 135799216144398) (lf 141300197744817) (lf 141300197744817)) (node (lf 70925010313297) (lf 891797393983979546) (lf 70925010313297) (lf 70925010313297))) (node (node (lf 3557007379) (lf 3195149) (lf 3557007379) (lf 3557007379)) (node (lf 97318524477583) (lf 1116987275252531244) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436416071) (lf 1062947930162167856) (lf 5436416071) (lf 5436416071)) (node (lf 843877) (lf 8707854082677108604960) (lf 843877) (lf 843877))) (node (node (lf 4093911069) (lf 3260741) (lf 4093911069) (lf 4093911069)) (node (lf 2023609) (lf 8264898035527627112476) (lf 2023609) (lf 2023609)) (node (lf 14295916741) (lf 1062970470351863900) (lf 14295916741) (lf 14295916741)) (node (lf 140203773255855) (lf 8117450194722365145136) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 10625756950164884652056) (lf 94567664214060) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 68723570810909) (lf 8486313016404165951532) (lf 68723570810909) (lf 68723570810909)) (node (lf 14698569883) (lf 8191237152325639897102) (lf 14698569883) (lf 14698569883)) (node (lf 16443416757) (lf 1153029265336959044) (lf 16443416757) (lf 16443416757)))) (node (node (node (lf 4764852231) (lf 9445881521099733975230) (lf 4764852231) (lf 4764852231)) (node (lf 101716705222821) (lf 756688309945958424) (lf 101716705222821) (lf 101716705222821)) (node (lf 9445602264933327044768) (lf 1062947928685772826) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 7181475939) (lf 9445732849527552720922) (lf 7181475939) (lf 7181475939))) (node (node (lf 10268893319) (lf 3244315) (lf 10268893319) (lf 10268893319)) (node (lf 35737416622121) (lf 1008911879311720512) (lf 35737416622121) (lf 35737416622121)) (node (lf 1695939) (lf 999902483382517820) (lf 1695939) (lf 1695939)) (node (lf 13282196221107966115880) (lf 8781442902787499622436) (lf 13282196221107966115880) (lf 13282196221107966115880))) (node (node (lf 120958896808090) (lf 3342675) (lf 120958896808090) (lf 120958896808090)) (node (lf 4362543129) (lf 7379562406379015110684) (lf 4362543129) (lf 4362543129)) (node (lf 14967038151) (lf 5903651735997144842254) (lf 14967038151) (lf 14967038151)) (node (lf 7449747505) (lf 8191345257408394657840) (lf 7449747505) (lf 7449747505))) (node (node (lf 123705863905425) (lf 878300893853155356) (lf 123705863905425) (lf 123705863905425)) (node (lf 139101174472885) (lf 9298023803242437673012) (lf 139101174472885) (lf 139101174472885)) (node (lf 139103053766813) (lf 8707854072781503954958) (lf 139103053766813) (lf 139103053766813)) (node (lf 2056315) (lf 8191345269503022563398) (lf 2056315) (lf 2056315)))) (node (node (node (lf 17985536028) (lf 8658034785) (lf 17985536028) (lf 17985536028)) (node (lf 33538393350181) (lf 900805697045331996) (lf 33538393350181) (lf 33538393350181)) (node (lf 125907840344261) (lf 990890335050367008) (lf 125907840344261) (lf 125907840344261)) (node (lf 7852564517) (lf 8117360113933724549152) (lf 7852564517) (lf 7852564517))) (node (node (lf 1269787) (lf 3440941) (lf 1269787) (lf 1269787)) (node (lf 106114751733905) (lf 1117015862554853472) (lf 106114751733905) (lf 106114751733905)) (node (lf 6375989319) (lf 999906881429028932) (lf 6375989319) (lf 6375989319)) (node (lf 2056427) (lf 9445615761434799013924) (lf 2056427) (lf 2056427))) (node (node (lf 86441664369572614550765582) (lf 3309929) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 34638710399003) (lf 7379454321087469649950) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101239497) (lf 8707583856803861233678) (lf 15101239497) (lf 15101239497)) (node (lf 2056437) (lf 9445615774628938547260) (lf 2056437) (lf 2056437))) (node (node (lf 1859747) (lf 864785690951942188) (lf 1859747) (lf 1859747)) (node (lf 4362592303) (lf 9150593972437638709312) (lf 4362592303) (lf 4362592303)) (node (lf 69825498701911) (lf 8191075029336124031002) (lf 69825498701911) (lf 69825498701911)) (node (lf 68727732019293) (lf 1153043558988234832) (lf 68727732019293) (lf 68727732019293)))) (node (node (node (lf 97317584773263) (lf 1157564759124213952) (lf 97317584773263) (lf 97317584773263)) (node (lf 15906349229) (lf 837761899331797032) (lf 15906349229) (lf 15906349229)) (node (lf 118211393167559) (lf 999897534573559844) (lf 118211393167559) (lf 118211393167559)) (node (lf 1099008066820014244) (lf 8191237162221244547104) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 837756402579759250) (lf 3522871) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 1482805) (lf 6641584554839210524696) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 1153030368271532102) (lf 5839167571) (lf 5839167571)) (node (lf 1067481769849749676) (lf 8707863092075386617892) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 7010483411371519295630) (lf 3449251) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 35738222026781) (lf 7822320299542938452008) (lf 35738222026781) (lf 35738222026781)) (node (lf 1794139) (lf 8117360104038119899150) (lf 1794139) (lf 1794139)) (node (lf 8121131093) (lf 8707863105269526151228) (lf 8121131093) (lf 8121131093))) (node (node (lf 125906229469349) (lf 954870336271843392) (lf 125906229469349) (lf 125906229469349)) (node (lf 17114325151) (lf 9298276029010826690656) (lf 17114325151) (lf 17114325151)) (node (lf 140202833862815) (lf 8707655920994969059354) (lf 140202833862815) (lf 140202833862815)) (lf 139105067180221)))) (node (node (node (node (lf 1597575) (lf 115457138711704186634747966) (lf 1597575) (lf 1597575)) (node (lf 11745419399) (lf 1144037463741677664) (lf 11745419399) (lf 11745419399)) (node (lf 141300197728441) (lf 1112519959374577678) (lf 141300197728441) (lf 141300197728441)) (node (lf 12987084341976450596896) (lf 8781541976481743814682) (lf 12987084341976450596896) (lf 12987084341976450596896))) (node (node (lf 5704687641) (lf 3326221) (lf 5704687641) (lf 5704687641)) (node (lf 131403519221903) (lf 864790094165835828) (lf 131403519221903) (lf 131403519221903)) (node (lf 598085) (lf 1153018270220443696) (lf 598085) (lf 598085)) (node (lf 843849) (lf 8781650066171335786528) (lf 843849) (lf 843849))) (node (node (lf 51131384602653) (lf 3211591) (lf 51131384602653) (lf 51131384602653)) (node (lf 1564839) (lf 6641602571436743295004) (lf 1564839) (lf 1564839)) (node (lf 16443416773) (lf 1112519964609069148) (lf 16443416773) (lf 16443416773)) (node (lf 1144045712696787118) (lf 9445615768031868780592) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 106113677910173) (lf 116561319952468) (lf 106113677910173) (lf 106113677910173)) (node (lf 95509714816837451367415836) (lf 9297996777246626889772) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 68725987057749) (lf 891790796914212878) (lf 68725987057749) (lf 68725987057749)) (node (lf 974951) (lf 9445723865418042146884) (lf 974951) (lf 974951)))) (node (node (node (lf 13355901063) (lf 70927023841401) (lf 13355901063) (lf 13355901063)) (node (lf 101166882300068) (lf 1008889889079164952) (lf 101166882300068) (lf 101166882300068)) (node (lf 680003) (lf 1112519960179884058) (lf 680003) (lf 680003)) (node (lf 15772459235) (lf 7231862355198526914592) (lf 15772459235) (lf 15772459235))) (node (node (lf 10671546503) (lf 3490079) (lf 10671546503) (lf 10671546503)) (node (lf 3288703017) (lf 1008916277358231624) (lf 3288703017) (lf 3288703017)) (node (lf 1925315) (lf 1112518862949941308) (lf 1925315) (lf 1925315)) (node (lf 8255283307) (lf 846766895268331556) (lf 8255283307) (lf 8255283307))) (node (node (lf 52229017165851) (lf 3424599) (lf 52229017165851) (lf 52229017165851)) (node (lf 12953526453) (lf 8412616103305648078876) (lf 12953526453) (lf 12953526453)) (node (lf 118211661586583) (lf 693632413309550606) (lf 118211661586583) (lf 118211661586583)) (node (lf 8657936465) (lf 8707863098672456384560) (lf 8657936465) (lf 8657936465))) (node (node (lf 8264866511433774596240) (lf 1008913529384468508) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 103915996946589) (lf 8412724202890844700724) (lf 103915996946589) (lf 103915996946589)) (node (lf 139103053717661) (lf 8781650056275731136526) (lf 139103053717661) (lf 139103053717661)) (node (lf 8523833403) (lf 8707863110767084290118) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1216014782356905990) (lf 141304359002337) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 59927477755949) (lf 1026906486611935260) (lf 59927477755949) (lf 59927477755949)) (node (lf 125908377182341) (lf 1071944679626792992) (lf 125908377182341) (lf 125908377182341)) (node (lf 130307497681093) (lf 9445525687243228184608) (lf 130307497681093) (lf 130307497681093))) (node (node (lf 10404368998033204142098) (lf 3506479) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 864788446912544912) (lf 1135043455203901560) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 6375989263) (lf 1112519962998456388) (lf 6375989263) (lf 6375989263)) (node (lf 68726792478821) (lf 8707755005684329529380) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 122606352326811) (lf 3285391) (lf 122606352326811) (lf 122606352326811)) (node (lf 11585104751532957909018) (lf 8264916056523206393896) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 14295834777) (lf 6936714440123032567822) (lf 14295834777) (lf 14295834777)) (node (lf 2023651) (lf 8707755018878469062716) (lf 2023651) (lf 2023651))) (node (node (lf 55528894275619) (lf 900827139535339566) (lf 55528894275619) (lf 55528894275619)) (node (lf 4228341791) (lf 9372062987713613070400) (lf 4228341791) (lf 4228341791)) (node (lf 69825364451359) (lf 6493992588950267789338) (lf 69825364451359) (lf 69825364451359)) (node (lf 70926889361469) (lf 8707863122861712195676) (lf 70926889361469) (lf 70926889361469)))) (node (node (node (lf 96767761850510) (lf 3195139) (lf 96767761850510) (lf 96767761850510)) (node (lf 130304812884133) (lf 1026913083681701928) (lf 130304812884133) (lf 130304812884133)) (node (lf 127007083520135) (lf 846775148047990832) (lf 127007083520135) (lf 127007083520135)) (node (lf 6912794663) (lf 891800692518862880) (lf 6912794663) (lf 6912794663))) (node (node (lf 981886983952621714) (lf 3277117) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 846777897163571364) (lf 9150395792063801491480) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 14698602707) (lf 122057803939920) (lf 14698602707) (lf 14698602707)) (node (lf 1957999) (lf 9445795905419894161444) (lf 1957999) (lf 1957999))) (node (node (lf 8191210140627843072142) (lf 3375485) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 68723570860085) (lf 9150485872852442087464) (lf 68723570860085) (lf 68723570860085)) (node (lf 6241869851) (lf 9445525677347623534606) (lf 6241869851) (lf 6241869851)) (node (lf 7852564565) (lf 9445795918614033694780) (lf 7852564565) (lf 7852564565))) (node (node (lf 125906229436549) (lf 1135014321366990912) (lf 125906229436549) (lf 125906229436549)) (node (lf 70922862567473) (lf 806232303759261710) (lf 70922862567473) (lf 70922862567473)) (node (lf 8265145767599913156766) (lf 7305757414586021543962) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 141304224719037))))) (node (node (node (node (node (lf 548871) (lf 139104664527037) (lf 548871) (lf 548871)) (node (lf 8412526040113556504708) (lf 1035937878545055816) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 96718788228421268288241696) (lf 846775145766289422) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 1843297) (lf 8781496940485470027802) (lf 1843297) (lf 1843297))) (node (node (lf 1812127763) (lf 3383707) (lf 1812127763) (lf 1812127763)) (node (lf 61027123585039) (lf 783720902826508332) (lf 61027123585039) (lf 61027123585039)) (node (lf 8486466154191170060422) (lf 1112497971423395888) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 127008828350631) (lf 9445624766435030515744) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 51129505521691) (lf 3440961) (lf 51129505521691) (lf 51129505521691)) (node (lf 516153) (lf 9371657643955939688476) (lf 516153) (lf 516153)) (node (lf 6241820755) (lf 135805524607056) (lf 6241820755) (lf 6241820755)) (node (lf 7449927727) (lf 8117414165925346115632) (lf 7449927727) (lf 7449927727))) (node (node (lf 53328528793625) (lf 3359103) (lf 53328528793625) (lf 53328528793625)) (node (lf 35738221977629) (lf 9371954888128416448552) (lf 35738221977629) (lf 35738221977629)) (node (lf 14967087323) (lf 8191201123528620867598) (lf 14967087323) (lf 14967087323)) (node (lf 16712114389) (lf 8707755023276515573828) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221798021) (lf 141304358887615) (lf 13221798021) (lf 13221798021)) (node (lf 335911) (lf 1117019164512288870) (lf 335911) (lf 335911)) (node (lf 141300197695665) (lf 806241100657721370) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321377) (lf 1071941381092147226) (lf 15101321377) (lf 15101321377))) (node (node (lf 1243039680132513816) (lf 3326223) (lf 1243039680132513816) (lf 1243039680132513816)) (node (lf 16040452239) (lf 1135006071808557108) (lf 16040452239) (lf 16040452239)) (node (lf 876623) (lf 1112497972228702268) (lf 876623) (lf 876623)) (node (lf 827433) (lf 6936768495413189017636) (lf 827433) (lf 827433))) (node (node (lf 103914654638235) (lf 3244363) (lf 103914654638235) (lf 103914654638235)) (node (lf 2023575) (lf 6862999529118679597084) (lf 2023575) (lf 2023575)) (node (lf 12618104422856248672326) (lf 1071986465699643500) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 7449976913) (lf 8781541988576371720240) (lf 7449976913) (lf 7449976913))) (node (node (lf 88521223381137) (lf 878300893584719896) (lf 88521223381137) (lf 88521223381137)) (node (lf 139101174472891) (lf 8486403088396713525292) (lf 139101174472891) (lf 139101174472891)) (node (lf 12839492374438441861148) (lf 9445624756539425865742) (lf 12839492374438441861148) (lf 12839492374438441861148)) (node (lf 2023639) (lf 9445795923012080205892) (lf 2023639) (lf 2023639)))) (node (node (node (lf 145138219417606) (lf 8658083937) (lf 145138219417606) (lf 145138219417606)) (node (lf 15772115119) (lf 711654512695427100) (lf 15772115119) (lf 15772115119)) (node (lf 1859779) (lf 882803943993278496) (lf 1859779) (lf 1859779)) (node (lf 1876069) (lf 8707601881097975398432) (lf 1876069) (lf 1876069))) (node (node (lf 204823) (lf 3326241) (lf 204823) (lf 204823)) (node (lf 97318524526737) (lf 1144024266179592264) (lf 97318524526737) (lf 97318524526737)) (node (lf 15906611405) (lf 1112497972765573188) (lf 15906611405) (lf 15906611405)) (node (lf 15906726115) (lf 9445579732637779984420) (lf 15906726115) (lf 15906726115))) (node (node (lf 52228882915351) (lf 3162463) (lf 52228882915351) (lf 52228882915351)) (node (lf 12953526425) (lf 9371900838335818137628) (lf 12953526425) (lf 12953526425)) (node (lf 14430150809) (lf 6493974567954688507918) (lf 14430150809) (lf 14430150809)) (node (lf 663601) (lf 9445804919216218685488) (lf 663601) (lf 663601))) (node (node (lf 1335331) (lf 864783491928686632) (lf 1335331) (lf 1335331)) (node (lf 9298023808194401697964) (lf 7896107289032050409536) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 9298167940976811278492) (lf 6051252716781923729434) (lf 9298167940976811278492) (lf 9298167940976811278492)) (node (lf 16980598971) (lf 9445804931310846591046) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 96217938927759) (lf 141304224751841) (lf 96217938927759) (lf 96217938927759)) (node (lf 7315365933) (lf 774706006990356510) (lf 7315365933) (lf 7315365933)) (node (lf 8412670172895966150788) (lf 1112492473059868708) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 130307497435301) (lf 8191201133424225517600) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 120407194837147) (lf 3424565) (lf 120407194837147) (lf 120407194837147)) (node (lf 483379) (lf 6641530511643681980440) (lf 483379) (lf 483379)) (node (lf 16040845519) (lf 1112510067527876678) (lf 16040845519) (lf 16040845519)) (node (lf 139104127639781) (lf 1062939679261327396) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 122608365609119) (lf 3473779) (lf 122608365609119) (lf 122608365609119)) (node (lf 138001394393243) (lf 7379508369780556333096) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711753881) (lf 8707601871202370748430) (lf 16711753881) (lf 16711753881)) (node (lf 2056371) (lf 1062952873400860732) (lf 2056371) (lf 2056371))) (node (node (lf 10773348927599370608674) (lf 1008913530995081268) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 12953575583) (lf 9150593976835685220424) (lf 12953575583) (lf 12953575583)) (node (lf 105785658223678075989245982) (lf 9445471640749164757018) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 114852675792889672658288700) (lf 9445804943405474496604) (lf 114852675792889672658288700) (lf 114852675792889672658288700))))) (node (node (node (node (lf 1161964990027153414) (lf 9445872513900345131196) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 3154436131) (lf 1008922877850550356) (lf 3154436131) (lf 3154436131)) (node (lf 106115691421873) (lf 78070694699022) (lf 106115691421873) (lf 106115691421873)) (node (lf 70925010329681) (lf 8707745992987516633114) (lf 70925010329681) (lf 70925010329681))) (node (node (lf 14161240211) (lf 3260681) (lf 14161240211) (lf 14161240211)) (node (lf 12819243183) (lf 900814493138354220) (lf 12819243183) (lf 12819243183)) (node (lf 4899528773) (lf 135801497845808) (lf 4899528773) (lf 4899528773)) (node (lf 1108012517094375590) (lf 1071944679627030560) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (node (lf 1564857) (lf 7084306414808068325404) (lf 1564857) (lf 1564857)) (node (lf 7852433477) (lf 135805658841168) (lf 7852433477) (lf 7852433477)) (node (lf 131407411994799) (lf 9445579739234849751088) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 53330676293661) (lf 83572547936280) (lf 53330676293661) (lf 53330676293661)) (node (lf 68723839311901) (lf 6641611587432091074604) (lf 68723839311901) (lf 68723839311901)) (node (lf 14967070931) (lf 7305793436785970806798) (lf 14967070931) (lf 14967070931)) (node (lf 16980549813) (lf 999906875724660804) (lf 16980549813) (lf 16980549813)))) (node (node (node (lf 188423) (lf 140203773386943) (lf 188423) (lf 188423)) (node (lf 401449) (lf 1144050657881211000) (lf 401449) (lf 401449)) (node (lf 9445602264933595545776) (lf 98416626106394) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 141302345474209) (lf 8781641055673546145818) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 5838725143) (lf 3326229) (lf 5838725143) (lf 5838725143)) (node (lf 1450033) (lf 1135009370343440442) (lf 1450033) (lf 1450033)) (node (lf 1679555) (lf 135802303152188) (lf 1679555) (lf 1679555)) (node (lf 991305) (lf 8117360116132747804708) (lf 991305) (lf 991305))) (node (node (lf 103364831715482) (lf 3244369) (lf 103364831715482) (lf 103364831715482)) (node (lf 3825639449) (lf 9150395794262824747036) (lf 3825639449) (lf 3825639449)) (node (lf 14967038163) (lf 1153051255569834092) (lf 14967038163) (lf 14967038163)) (node (lf 909361) (lf 1062946276331094064) (lf 909361) (lf 909361))) (node (node (lf 123705863938193) (lf 1008913529116033048) (lf 123705863938193) (lf 123705863938193)) (node (lf 139100906021021) (lf 8412616113201252728878) (lf 139100906021021) (lf 139100906021021)) (node (lf 123709890977949) (lf 1071934784022380558) (lf 123709890977949) (lf 123709890977949)) (node (lf 16712114361) (lf 1062958370958999622) (lf 16712114361) (lf 16712114361)))) (node (node (node (lf 145140367032344) (lf 70926889590849) (lf 145140367032344) (lf 145140367032344)) (node (lf 128655344107682) (lf 810733704497758236) (lf 128655344107682) (lf 128655344107682)) (node (lf 1459212463588810818) (lf 98417028759584) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 59930162520101) (lf 7231916398394055458848) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 10805780631) (lf 3227941) (lf 10805780631) (lf 10805780631)) (node (lf 106114751766697) (lf 1117010364996714582) (lf 106114751766697) (lf 106114751766697)) (node (lf 6376005711) (lf 135802840023108) (lf 6376005711) (lf 6376005711)) (node (lf 16846282987) (lf 8191237164420267802660) (lf 16846282987) (lf 16846282987))) (node (node (lf 52228882882575) (lf 3375457) (lf 52228882882575) (lf 52228882882575)) (node (lf 16711622809) (lf 9150611967044938924060) (lf 16711622809) (lf 16711622809)) (node (lf 16711868617) (lf 720654011073822734) (lf 16711868617) (lf 16711868617)) (node (lf 1007699) (lf 8191237177614407335996) (lf 1007699) (lf 1007699))) (node (node (lf 1351843) (lf 1035935127954047016) (lf 1351843) (lf 1351843)) (node (lf 9298023808193998979228) (lf 9150485886046581620800) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 53332690034775) (lf 7305631313796454940698) (lf 53332690034775) (lf 53332690034775)) (node (lf 16846119099) (lf 1153042459476590672) (lf 16846119099) (lf 16846119099)))) (node (node (node (lf 927837190414786694) (lf 1157564759124410592) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 15906250925) (lf 774711504548495400) (lf 15906250925) (lf 15906250925)) (node (lf 98531217785703672605851654) (lf 90167940087844) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1062975421309026468) (lf 7305793446681575456800) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 120407194820755) (lf 3424567) (lf 120407194820755) (lf 120407194820755)) (node (lf 1532083) (lf 8412417942723020161048) (lf 1532083) (lf 1532083)) (node (lf 6510223433) (lf 1112518863621029958) (lf 6510223433) (lf 6510223433)) (node (lf 139104127393965) (lf 8707854084876131860516) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 122606218076303) (lf 3375481) (lf 122606218076303) (lf 122606218076303)) (node (lf 1548349) (lf 7379562412976084877352) (lf 1548349) (lf 1548349)) (node (lf 1117010369560772760) (lf 7231916388498450808846) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 9224480056518695862450) (lf 8707854098070271393852) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 99517413531813) (lf 900827140340645946) (lf 99517413531813) (lf 99517413531813)) (node (lf 17114325179) (lf 9150611991234194735176) (lf 17114325179) (lf 17114325179)) (node (lf 140202833862871) (lf 792718202181648410) (lf 140202833862871) (lf 140202833862871)) (node (lf 141304224768221) (lf 9445804952201567518828) (lf 141304224768221) (lf 141304224768221))))) (node (node (node (node (lf 1597573) (lf 9445872510601273245884) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 1026943873429831776) (lf 15503532199) (lf 15503532199)) (node (lf 141300197744801) (lf 1062947927880466446) (lf 141300197744801) (lf 141300197744801)) (node (lf 53332555735073) (lf 8117459189826991996954) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 5704491027) (lf 3244301) (lf 5704491027) (lf 5704491027)) (node (lf 131403519221927) (lf 1135001673762045996) (lf 131403519221927) (lf 131403519221927)) (node (lf 598087) (lf 1112518862144634928) (lf 598087) (lf 598087)) (node (lf 8121016421) (lf 8781641058972081029152) (lf 8121016421) (lf 8121016421))) (node (node (lf 6241394717) (lf 3293509) (lf 6241394717) (lf 6241394717)) (node (lf 1564851) (lf 8412471988117571960860) (lf 1564851) (lf 1564851)) (node (lf 121510330785989) (lf 1062970466325332060) (lf 121510330785989) (lf 121510330785989)) (node (lf 1144045712696983758) (lf 8191237171017337569328) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 10625756967207516225564) (lf 105562780491840) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 68723570745373) (lf 9297969755648862617644) (lf 68723570745373) (lf 68723570745373)) (node (lf 16846119067) (lf 8707745986390446866446) (lf 16846119067) (lf 16846119067)) (node (lf 9298276040562678857908) (lf 8191345268403510935620) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 10134610055) (lf 9445881518900173848766) (lf 10134610055) (lf 10134610055)) (node (lf 96768366002340) (lf 864774701003046936) (lf 96768366002340) (lf 96768366002340)) (node (lf 9445602263833815416992) (lf 1112518860668239898) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 6778806307) (lf 8781713113267584204826) (lf 6778806307) (lf 6778806307))) (node (node (lf 14429659287) (lf 3277083) (lf 14429659287) (lf 14429659287)) (node (lf 3288719401) (lf 1116998270368809024) (lf 3288719401) (lf 3288719401)) (node (lf 1794255) (lf 999902479355985980) (lf 1794255) (lf 1794255)) (node (lf 1925227) (lf 9445525689442251440164) (lf 1925227) (lf 1925227))) (node (node (lf 120958896832669) (lf 3424597) (lf 120958896832669) (lf 120958896832669)) (node (lf 8120705081) (lf 8265006121918684200988) (lf 8120705081) (lf 8120705081)) (node (lf 14967038103) (lf 6051225688587089690638) (lf 14967038103) (lf 14967038103)) (node (lf 1056877) (lf 8707854091473201627184) (lf 1056877) (lf 1056877))) (node (node (lf 123708011454617) (lf 878307490923020316) (lf 123708011454617) (lf 123708011454617)) (node (lf 106115557073053) (lf 8265042163909842763828) (lf 106115557073053) (lf 106115557073053)) (node (lf 139103322218709) (lf 8781641049076476379150) (lf 139103322218709) (lf 139103322218709)) (node (lf 8523849851) (lf 8707854103567829532742) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 17985536028) (lf 8658034753) (lf 17985536028) (lf 17985536028)) (node (lf 3288703013) (lf 954848892573876252) (lf 3288703013) (lf 3288703013)) (node (lf 125908377215173) (lf 999897534305124384) (lf 125908377215173) (lf 125908377215173)) (node (lf 6778560549) (lf 8191147090228696973344) (lf 6778560549) (lf 6778560549))) (node (node (lf 32437673631771) (lf 3359023) (lf 32437673631771) (lf 32437673631771)) (node (lf 7084346957107568115856) (lf 1135030261064368224) (lf 7084346957107568115856) (lf 7084346957107568115856)) (node (lf 7449731143) (lf 1112511166905303108) (lf 7449731143) (lf 7449731143)) (node (lf 1941613) (lf 891802891542118436) (lf 1941613) (lf 1941613))) (node (node (lf 88521357615255) (lf 3441003) (lf 88521357615255) (lf 88521357615255)) (node (lf 67624059232283) (lf 7084324435803647606824) (lf 67624059232283) (lf 67624059232283)) (node (lf 16711950549) (lf 8781370833098833657870) (lf 16711950549) (lf 16711950549)) (node (lf 2007267) (lf 891816085681651772) (lf 2007267) (lf 2007267))) (node (node (lf 1351717) (lf 878307491996762156) (lf 1351717) (lf 1351717)) (node (lf 4362592287) (lf 9298167925027583557696) (lf 4362592287) (lf 4362592287)) (node (lf 53332690001951) (lf 8707583863400931000346) (lf 53332690001951) (lf 53332690001951)) (node (lf 68727731888189) (lf 1071986461069115472) (lf 68727731888189) (lf 68727731888189)))) (node (node (node (lf 96767761850510) (lf 1157564758855778496) (lf 96767761850510) (lf 96767761850510)) (node (lf 103915728511141) (lf 864783497096069160) (lf 103915728511141) (lf 103915728511141)) (node (lf 127007486189767) (lf 1062947929356861476) (lf 127007486189767) (lf 127007486189767)) (node (lf 1892455) (lf 8707745996286051516448) (lf 1892455) (lf 1892455))) (node (node (lf 981871590655615122) (lf 3359035) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4094074917) (lf 7379454317788934766616) (lf 4094074917) (lf 4094074917)) (node (lf 102157552558725185994768402) (lf 1153057307581481030) (lf 102157552558725185994768402) (lf 102157552558725185994768402)) (node (lf 1135037413930401964) (lf 8781650068370359042084) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 8191075032088930599054) (lf 3539321) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 68723839311931) (lf 8265042157312772997160) (lf 68723839311931) (lf 68723839311931)) (node (lf 6376104027) (lf 8191147080333092323342) (lf 6376104027) (lf 6376104027)) (node (lf 8121131061) (lf 8781650081564498575420) (lf 8121131061) (lf 8121131061))) (node (node (lf 125905424130181) (lf 1008913531800387648) (lf 125905424130181) (lf 125905424130181)) (node (lf 1581121) (lf 9372063005305799114848) (lf 1581121) (lf 1581121)) (node (lf 140202699612319) (lf 8781442897289941483546) (lf 140202699612319) (lf 140202699612319)) (lf 139105067049149)))) (node (node (node (node (lf 1335443) (lf 115457138711704186634616894) (lf 1335443) (lf 1335443)) (node (lf 15503581351) (lf 1035953271707844708) (lf 15503581351) (lf 15503581351)) (node (lf 106115557105825) (lf 1153057303823384590) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321437) (lf 9445624763136495632410) (lf 15101321437) (lf 15101321437))) (node (node (lf 5704687645) (lf 3162383) (lf 5704687645) (lf 5704687645)) (node (lf 11745419407) (lf 900818891184865332) (lf 11745419407) (lf 11745419407)) (node (lf 663625) (lf 1153019922709741616) (lf 663625) (lf 663625)) (node (lf 843817) (lf 9445732852826087604256) (lf 843817) (lf 843817))) (node (node (lf 499741) (lf 3227975) (lf 499741) (lf 499741)) (node (lf 1564823) (lf 6862963500321660567580) (lf 1564823) (lf 1564823)) (node (lf 134705007206597) (lf 1153057309057876060) (lf 134705007206597) (lf 134705007206597)) (node (lf 1144045712428351662) (lf 891809488611885104) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 88521357598865) (lf 125357412974692) (lf 88521357598865) (lf 88521357598865)) (node (lf 95509714830349899516968988) (lf 9150449846254446313516) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 53332555767837) (lf 8117459183229922230286) (lf 53332555767837) (lf 53332555767837)) (node (lf 974935) (lf 8707863109667572662340) (lf 974935) (lf 974935)))) (node (node (node (lf 13356032135) (lf 8658083965) (lf 13356032135) (lf 13356032135)) (node (lf 11745468579) (lf 1026904287588679704) (lf 11745468579) (lf 11745468579)) (node (lf 811075) (lf 1153057304628690970) (lf 811075) (lf 811075)) (node (lf 15369789603) (lf 7305649331493499338784) (lf 15369789603) (lf 15369789603))) (node (node (lf 14429708439) (lf 3178785) (lf 14429708439) (lf 14429708439)) (node (lf 4362477613) (lf 1026930675867746376) (lf 4362477613) (lf 4362477613)) (node (lf 1925339) (lf 1071960072789655603) (lf 1925339) (lf 1925339)) (node (lf 7449960547) (lf 8117414159328276348964) (lf 7449960547) (lf 7449960547))) (node (node (lf 18144022421519) (lf 3490135) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622761) (lf 8486403079600620503068) (lf 12416622761) (lf 12416622761)) (node (lf 9076798001593970114710) (lf 8117261024846317568014) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 8657936433) (lf 8781650074967428808752) (lf 8657936433) (lf 8657936433))) (node (node (lf 8265006124671624773784) (lf 1026927927893983260) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 139100905971885) (lf 9150593965840568942644) (lf 139100905971885) (lf 139100905971885)) (node (lf 139103053652125) (lf 9445732842930482954254) (lf 139103053652125) (lf 139103053652125)) (node (lf 8255266875) (lf 8781650087062056714310) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 1216014783430647814) (lf 141304359002305) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 7315267629) (lf 1116978479159509020) (lf 7315267629) (lf 7315267629)) (node (lf 8412670172896167502018) (lf 1112519960582537248) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 130307497681061) (lf 7231970441589584003104) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 10404369013426501156891) (lf 3522863) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 864788446912512144) (lf 1144050654458658936) (lf 864788446912512144) (lf 864788446912512144)) (node (lf 7449731087) (lf 1153029268759904324) (lf 7449731087) (lf 7449731087)) (node (lf 8389501029) (lf 8781541981979301953572) (lf 8389501029) (lf 8389501029))) (node (node (lf 88521357582479) (lf 3482023) (lf 88521357582479) (lf 88521357582479)) (node (lf 12819341499) (lf 9297933724652820332584) (lf 12819341499) (lf 12819341499)) (node (lf 16711852185) (lf 7231862345302922264590) (lf 16711852185) (lf 16711852185)) (node (lf 2023635) (lf 8781541995173441486908) (lf 2023635) (lf 2023635))) (node (node (lf 55528894308389) (lf 878307492533633076) (lf 55528894308389) (lf 55528894308389)) (node (lf 8523341883) (lf 9372081002112122585152) (lf 8523341883) (lf 8523341883)) (node (lf 69825364418591) (lf 7231862351899992031258) (lf 69825364418591) (lf 69825364418591)) (node (lf 68727329366109) (lf 8781650099156684619868) (lf 68727329366109) (lf 68727329366109)))) (node (node (node (lf 11812470929) (lf 3227907) (lf 11812470929) (lf 11812470929)) (node (lf 1062952877965025444) (lf 1035920282936459304) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 127008023109831) (lf 1112492473865175088) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808365639) (lf 8117459193125526880288) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1286173) (lf 3309885) (lf 1286173) (lf 1286173)) (node (lf 9002857885867424759972) (lf 8265042148516679974936) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430134419) (lf 135804584968272) (lf 14430134419) (lf 14430134419)) (node (lf 7449960551) (lf 9445804912619148918820) (lf 7449960551) (lf 7449960551))) (node (node (lf 8191210140077751713934) (lf 3391869) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 9298059825442386935848) (lf 33539064438813) (lf 33539064438813)) (node (lf 8255168603) (lf 7231970431693979353102) (lf 8255168603) (lf 8255168603)) (node (lf 7852433461) (lf 9445804925813288452156) (lf 7852433461) (lf 7852433461))) (node (node (lf 6641602578041397330052) (lf 954873085252239432) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 70922862567457) (lf 1112477078420455438) (lf 70922862567457) (lf 70922862567457)) (node (lf 9371954918371161194654) (lf 846761397710192666) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 141304224653533))))) (node (node (node (node (node (lf 286739) (lf 139104664395965) (lf 286739) (lf 286739)) (node (lf 8412526040113757855876) (lf 1117002671837872200) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 96718788228421268288176160) (lf 1112492471583473678) (lf 96718788228421268288176160) (lf 96718788228421268288176160)) (node (lf 53332690051153) (lf 9445579727140221845530) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 5570256915) (lf 3178761) (lf 5570256915) (lf 5570256915)) (node (lf 11142328850567662002214) (lf 810742500590780460) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 8486466157489704943750) (lf 96762392371248) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407143297191) (lf 990879885126402080) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 237595) (lf 3473729) (lf 237595) (lf 237595)) (node (lf 466967) (lf 6346436651858344083484) (lf 466967) (lf 466967)) (node (lf 5704933445) (lf 130849266335795) (lf 5704933445) (lf 5704933445)) (node (lf 8523735087) (lf 8191201142220318539824) (lf 8523735087) (lf 8523735087))) (node (node (lf 53330676293663) (lf 3383707) (lf 53330676293663) (lf 53330676293663)) (node (lf 68723839311925) (lf 9150611973642008690728) (lf 68723839311925) (lf 68723839311925)) (node (lf 14832853203) (lf 8707709957593427836942) (lf 14832853203) (lf 14832853203)) (node (lf 16712114357) (lf 8781541999571487998020) (lf 16712114357) (lf 16712114357)))) (node (node (node (lf 13154680965) (lf 141304358756543) (lf 13154680965) (lf 13154680965)) (node (lf 3288670245) (lf 1135033563021803622) (lf 3288670245) (lf 3288670245)) (node (lf 141300197695649) (lf 792718204798894106) (lf 141300197695649) (lf 141300197695649)) (node (lf 141302345490593) (lf 1153006175592775706) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 1237015) (lf 3195157) (lf 1237015) (lf 1237015)) (node (lf 131403384938639) (lf 864793392700719162) (lf 131403384938639) (lf 131403384938639)) (node (lf 876635) (lf 103359462211635) (lf 876635) (lf 876635)) (node (lf 8121000009) (lf 7231916400593078714404) (lf 8121000009) (lf 8121000009))) (node (node (lf 121506840682651) (lf 3342667) (lf 121506840682651) (lf 121506840682651)) (node (lf 9076653869361316282518) (lf 7084360458003596869660) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 12618104422856248672278) (lf 1071986461673111660) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7449976881) (lf 9445624775231123537968) (lf 7449976881) (lf 7449976881))) (node (node (lf 106113677893785) (lf 878307490654584856) (lf 106113677893785) (lf 106113677893785)) (node (lf 139100906021045) (lf 9150593961442522431532) (lf 139100906021045) (lf 139100906021045)) (node (lf 12839492372788973043740) (lf 990869989521752078) (lf 12839492372788973043740) (lf 12839492372788973043740)) (node (lf 2039929) (lf 9445804930211334963268) (lf 2039929) (lf 2039929)))) (node (node (node (lf 145140366901254) (lf 8658083905) (lf 145140366901254) (lf 145140366901254)) (node (lf 102266259734690) (lf 756690508969213980) (lf 102266259734690) (lf 102266259734690)) (node (lf 1613893) (lf 891811143248035872) (lf 1613893) (lf 1613893)) (node (lf 6778806341) (lf 8781388857392947822624) (lf 6778806341) (lf 6778806341))) (node (node (lf 270361) (lf 3359011) (lf 270361) (lf 270361)) (node (lf 106114751783081) (lf 1008922874427998292) (lf 106114751783081) (lf 106114751783081)) (node (lf 129757137707204) (lf 107757508788275) (lf 129757137707204) (lf 129757137707204)) (node (lf 16846266603) (lf 7305793448880598712356) (lf 16846266603) (lf 16846266603))) (node (node (lf 34636696870927) (lf 3211615) (lf 34636696870927) (lf 34636696870927)) (node (lf 16711688377) (lf 8265105201110486532124) (lf 16711688377) (lf 16711688377)) (node (lf 15101255881) (lf 6936696425724523053070) (lf 15101255881) (lf 15101255881)) (node (lf 8657707057) (lf 7305793462074738245692) (lf 8657707057) (lf 8657707057))) (node (node (lf 2617548835) (lf 878307491728326696) (lf 2617548835) (lf 2617548835)) (node (lf 9298023808194401697948) (lf 8265042170506912530496) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 9298154428528259072156) (lf 6493974574551758274586) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 17114816747) (lf 999920069864292432) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 113811198713999) (lf 141304224751809) (lf 113811198713999) (lf 113811198713999)) (node (lf 11068532865974057410596) (lf 963857191340261406) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 1630279) (lf 882803944261713956) (lf 1630279) (lf 1630279)) (node (lf 134705543946405) (lf 8707709967489032486944) (lf 134705543946405) (lf 134705543946405))) (node (node (lf 102814874558611) (lf 3522869) (lf 102814874558611) (lf 102814874558611)) (node (lf 417827) (lf 7084252369413516525592) (lf 417827) (lf 417827)) (node (lf 14966972559) (lf 999907980940656710) (lf 14966972559) (lf 14966972559)) (node (lf 139104127590605) (lf 1071946878650286116) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 87421577519247) (lf 3539315) (lf 87421577519247) (lf 87421577519247)) (node (lf 12819325083) (lf 8264952085320225423400) (lf 12819325083) (lf 12819325083)) (node (lf 1117015867253227720) (lf 8781388847497343172622) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 1859795) (lf 1071960072789819452) (lf 1859795) (lf 1859795))) (node (node (lf 10773348927599370633253) (lf 1026927929504596020) (lf 10773348927599370633253) (lf 10773348927599370633253)) (node (lf 17114341567) (lf 9298167929425630068808) (lf 17114341567) (lf 17114341567)) (node (lf 123710025195735) (lf 6936768489915630878746) (lf 123710025195735) (lf 123710025195735)) (node (lf 114852675792889672121417788) (lf 8781713150650979549278) (lf 114852675792889672121417788) (lf 114852675792889672121417788))))) (node (node (node (node (lf 1106053) (lf 9445872513900345000124) (lf 1106053) (lf 1106053)) (node (lf 6912532515) (lf 1135023667417153620) (lf 6912532515) (lf 6912532515)) (node (lf 106115691421857) (lf 98415820800014) (lf 106115691421857) (lf 106115691421857)) (node (lf 53332689952801) (lf 8781532969282489057306) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 945853788618670227) (lf 3326217) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 11879702671) (lf 1008900884195442732) (lf 11879702671) (lf 11879702671)) (node (lf 4899528773) (lf 990890336124108848) (lf 4899528773) (lf 4899528773)) (node (lf 1108016365720617126) (lf 1153009474127659040) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 1515687) (lf 7379454319987958022172) (lf 1515687) (lf 1515687)) (node (lf 12544308438262509879364) (lf 140754065293392) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 140203773452495) (lf 7305793455477668479024) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 53330676293657) (lf 85771571191836) (lf 53330676293657) (lf 53330676293657)) (node (lf 33538661785629) (lf 6862999537914772619308) (lf 33538661785629) (lf 33538661785629)) (node (lf 16846151899) (lf 882783597659455502) (lf 16846151899) (lf 16846151899)) (node (lf 16443547861) (lf 1062957271447371844) (lf 16443547861) (lf 16443547861)))) (node (node (node (lf 319495) (lf 9445881521099734106334) (lf 319495) (lf 319495)) (node (lf 466985) (lf 702645114417414168) (lf 466985) (lf 466985)) (node (lf 9445602264933595545760) (lf 84670381948954) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 17248821409) (lf 9445723842328297963546) (lf 17248821409) (lf 17248821409))) (node (node (lf 10268893331) (lf 3162395) (lf 10268893331) (lf 10268893331)) (node (lf 26941189365801) (lf 900825488254632000) (lf 26941189365801) (lf 26941189365801)) (node (lf 1794253) (lf 1112510066856788028) (lf 1794253) (lf 1794253)) (node (lf 991273) (lf 8191147092427720228900) (lf 991273) (lf 991273))) (node (node (lf 120957017759898) (lf 3260753) (lf 120957017759898) (lf 120957017759898)) (node (lf 8120639541) (lf 9371756723147742019612) (lf 8120639541) (lf 8120639541)) (node (lf 14430134471) (lf 1153052355081388083) (lf 14430134471) (lf 14430134471)) (node (lf 8657952849) (lf 1071953475720052784) (lf 8657952849) (lf 8657952849))) (node (node (lf 123708011454621) (lf 1135014318682636312) (lf 123708011454621) (lf 123708011454621)) (node (lf 106115557138605) (lf 7084387492795500675124) (lf 106115557138605) (lf 106115557138605)) (node (lf 139103053766869) (lf 1152999578523009038) (lf 139103053766869) (lf 139103053766869)) (node (lf 17249018041) (lf 1071965570347958342) (lf 17249018041) (lf 17249018041)))) (node (node (node (lf 2195484) (lf 8658067553) (lf 2195484) (lf 2195484)) (node (lf 128655344124066) (lf 837755302262030364) (lf 128655344124066) (lf 128655344124066)) (node (lf 1459221259681833026) (lf 87968916832288) (lf 1459221259681833026) (lf 1459221259681833026)) (node (lf 7315693637) (lf 7305703374689027883040) (lf 7315693637) (lf 7315693637))) (node (node (lf 12416458905) (lf 3309861) (lf 12416458905) (lf 12416458905)) (node (lf 97318390276241) (lf 1144031962760986710) (lf 97318390276241) (lf 97318390276241)) (node (lf 7449747535) (lf 990899682174271556) (lf 7449747535) (lf 7449747535)) (node (lf 1958123) (lf 8707745998485074772004) (lf 1958123) (lf 1958123))) (node (node (lf 52231030431759) (lf 3440993) (lf 52231030431759) (lf 52231030431759)) (node (lf 9150449853405299277976) (lf 9150620974244193681436) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 14430052505) (lf 8117288046444081840142) (lf 14430052505) (lf 14430052505)) (node (lf 111830139851395718072385586) (lf 8707746011679214305340) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 15235063971) (lf 1116999921246863400) (lf 15235063971) (lf 15235063971)) (node (lf 1564735) (lf 9371846814931498893376) (lf 1564735) (lf 1564735)) (node (lf 69825498701915) (lf 720660608143589402) (lf 69825498701915) (lf 69825498701915)) (node (lf 9372081034554964132026) (lf 1062971565098647632) (lf 9372081034554964132026) (lf 9372081034554964132026)))) (node (node (node (lf 927837191354318991) (lf 1157564759124410560) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 12684992677) (lf 783718703803252776) (lf 12684992677) (lf 12684992677)) (node (lf 98531217821732469624815622) (lf 135800692539428) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1099004218327990436) (lf 882793493264105504) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 120409073901723) (lf 3473719) (lf 120409073901723) (lf 120409073901723)) (node (lf 1466531) (lf 9150287705672744402968) (lf 1466531) (lf 1466531)) (node (lf 1513262256791076936) (lf 1071965570347876403) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 1135037413930598604) (lf 8781641061171104284708) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 122606218043535) (lf 3408249) (lf 122606218043535) (lf 122606218043535)) (node (lf 35738222026805) (lf 8265006128515753967656) (lf 35738222026805) (lf 35738222026805)) (node (lf 1117015867253129368) (lf 7305703364793423233038) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 2007157) (lf 8781641074365243818044) (lf 2007157) (lf 2007157))) (node (node (lf 95119098552453) (lf 1144021520219095098) (lf 95119098552453) (lf 95119098552453)) (node (lf 12819226783) (lf 9150620998433449492552) (lf 12819226783) (lf 12819226783)) (node (lf 140202833862863) (lf 8117360110635189665818) (lf 140202833862863) (lf 140202833862863)) (lf 141304224768189)))) (node (node (node (node (lf 1204359) (lf 2089087) (lf 1204359) (lf 1204359)) (node (lf 11745419427) (lf 1117015865977405536) (lf 11745419427) (lf 11745419427)) (node (lf 106115557171377) (lf 1112518859862933518) (lf 106115557171377) (lf 106115557171377)) (node (lf 70925010313249) (lf 8191246166121964421146) (lf 70925010313249) (lf 70925010313249))) (node (node (lf 3557007385) (lf 3260685) (lf 3557007385) (lf 3557007385)) (node (lf 105015240155279) (lf 1144008873016803372) (lf 105015240155279) (lf 105015240155279)) (node (lf 5436416069) (lf 1071953475719815216) (lf 5436416069) (lf 5436416069)) (node (lf 6913040425) (lf 9445723845626832846880) (lf 6913040425) (lf 6913040425))) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (node (lf 1466535) (lf 8486258964412544385052) (lf 1466535) (lf 1466535)) (node (lf 14832804037) (lf 1112518865097424988) (lf 14832804037) (lf 14832804037)) (node (lf 1144045712696983726) (lf 8707746005082144538672) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 10625756967207516209176) (lf 107215269789760) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 95507501207548606221221916) (lf 9371756731943835041836) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 9224371956933029675162) (lf 8781532962685419290638) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 991351) (lf 8707854102468317904964) (lf 991351) (lf 991351)))) (node (node (node (lf 11208351879) (lf 9408965512754617893054) (lf 11208351879) (lf 11208351879)) (node (lf 101166412513444) (lf 900803498022076440) (lf 101166412513444) (lf 101166412513444)) (node (lf 565315) (lf 1071941381091909658) (lf 565315) (lf 565315)) (node (lf 6913024035) (lf 9445795899922336022554) (lf 6913024035) (lf 6913024035))) (node (node (lf 10671546515) (lf 3359007) (lf 10671546515) (lf 10671546515)) (node (lf 4362477615) (lf 1135012668878323776) (lf 4362477615) (lf 4362477615)) (node (lf 1925327) (lf 1112511166368432188) (lf 1925327) (lf 1925327)) (node (lf 7449976939) (lf 7231970443788607258660) (lf 7449976939) (lf 7449976939))) (node (node (lf 1302559) (lf 3359063) (lf 1302559) (lf 1302559)) (node (lf 3825541145) (lf 9150449837458353291292) (lf 3825541145) (lf 3825541145)) (node (lf 14430036119) (lf 7231817309306648477710) (lf 14430036119) (lf 14430036119)) (node (lf 893009) (lf 8781641067768174051376) (lf 893009) (lf 893009))) (node (node (lf 123708011454609) (lf 900827138327379996) (lf 123708011454609) (lf 123708011454609)) (node (lf 139101174472877) (lf 8412616116499787612212) (lf 139101174472877) (lf 139101174472877)) (node (lf 139103322218701) (lf 9445723835731228196878) (lf 139103322218701) (lf 139103322218701)) (node (lf 8389615723) (lf 8781641079862801956934) (lf 8389615723) (lf 8389615723)))) (node (node (node (lf 1171471) (lf 8657838145) (lf 1171471) (lf 1171471)) (node (lf 59926672416805) (lf 963856091828633628) (lf 59926672416805) (lf 59926672416805)) (node (lf 125907571875973) (lf 1062947929088426016) (lf 125907571875973) (lf 125907571875973)) (node (lf 64328745918501) (lf 8707655924293503942688) (lf 64328745918501) (lf 64328745918501))) (node (node (lf 50029859676187) (lf 3440943) (lf 50029859676187) (lf 50029859676187)) (node (lf 864788446912544936) (lf 1144037460319125600) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 5302181903) (lf 1062957276212330564) (lf 5302181903) (lf 5302181903)) (node (lf 7315742821) (lf 8117459195324550135844) (lf 7315742821) (lf 7315742821))) (node (node (lf 88521357615247) (lf 3457387) (lf 88521357615247) (lf 88521357615247)) (node (lf 11585104751533025091634) (lf 7379472340983537303592) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 15101239449) (lf 9445453619753585475598) (lf 15101239449) (lf 15101239449)) (node (lf 2007219) (lf 8117459208518689669180) (lf 2007219) (lf 2007219))) (node (node (lf 29139809902627) (lf 900827139401121836) (lf 29139809902627) (lf 29139809902627)) (node (lf 8523358271) (lf 9371954901322555981888) (lf 8523358271) (lf 8523358271)) (node (lf 69825498701855) (lf 8781370839695903424538) (lf 69825498701855) (lf 69825498701855)) (node (lf 70926889492573) (lf 1153051255569743952) (lf 70926889492573) (lf 70926889492573)))) (node (node (node (lf 10738606222) (lf 1157563659344150720) (lf 10738606222) (lf 10738606222)) (node (lf 130304007577765) (lf 900812294115098664) (lf 130304007577765) (lf 130304007577765)) (node (lf 113812943986823) (lf 1112518861339328548) (lf 113812943986823) (lf 113812943986823)) (node (lf 6913024071) (lf 8781532972581023940640) (lf 6913024071) (lf 6913024071))) (node (node (lf 981886983952629915) (lf 3391803) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 93091568025198314593337380) (lf 7379508360984463310872) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 14430150867) (lf 120958292295760) (lf 14430150867) (lf 14430150867)) (node (lf 9298226494919463764140) (lf 9445732855025110859812) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 8191210140627843104918) (lf 3187075) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 33539064504365) (lf 8412616109902717845544) (lf 33539064504365) (lf 33539064504365)) (node (lf 6241869907) (lf 8707655914397899292686) (lf 6241869907) (lf 6241869907)) (node (lf 8389566549) (lf 9445732868219250393148) (lf 8389566549) (lf 8389566549))) (node (node (lf 125906229502117) (lf 1035935129564659776) (lf 125906229502117) (lf 125906229502117)) (node (lf 35738356260913) (lf 9372081032898448162936) (lf 35738356260913) (lf 35738356260913)) (node (lf 140202699579551) (lf 9445525683944693301274) (lf 140202699579551) (lf 140202699579551)) (lf 141304224719085)))) (node (node (node (node (lf 1597587) (lf 141304358985967) (lf 1597587) (lf 1597587)) (node (lf 15503515783) (lf 1117018065000661092) (lf 15503515783) (lf 15503515783)) (node (lf 141300197728433) (lf 806232304564568090) (lf 141300197728433) (lf 141300197728433)) (node (lf 141302345490653) (lf 990876586591518746) (lf 141302345490653) (lf 141302345490653))) (node (node (lf 1243022086335823890) (lf 3211535) (lf 1243022086335823890) (lf 1243022086335823890)) (node (lf 16040452263) (lf 1008905282241953844) (lf 16040452263) (lf 16040452263)) (node (lf 13490512069) (lf 1153018270221000752) (lf 13490512069) (lf 13490512069)) (node (lf 8121016361) (lf 8781713116566119088160) (lf 8121016361) (lf 8121016361))) (node (node (lf 761885) (lf 3342663) (lf 761885) (lf 761885)) (node (lf 2023615) (lf 7084324429206577840156) (lf 2023615) (lf 2023615)) (node (lf 1098999269653364932) (lf 1062971569863491678) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 9372022478413690945710) (lf 8117459201921619902512) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 106113677910161) (lf 136352529252472) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557187765) (lf 9298023798844391161900) (lf 106115557187765) (lf 106115557187765)) (node (lf 68725987057693) (lf 8191246159524894654478) (lf 68725987057693) (lf 68725987057693)) (node (lf 2040055) (lf 8781650085962545086532) (lf 2040055) (lf 2040055)))) (node (node (node (lf 891803995751956615) (lf 70927023841345) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 12550791341) (lf 1116976280136253464) (lf 12550791341) (lf 12550791341)) (node (lf 1614019) (lf 806234503990509600) (lf 1614019) (lf 1614019)) (node (lf 15772475619) (lf 738678305187987488) (lf 15772475619) (lf 15772475619))) (node (node (lf 14429642887) (lf 3211553) (lf 14429642887) (lf 14429642887)) (node (lf 4362477609) (lf 1035937875122503752) (lf 4362477609) (lf 4362477609)) (node (lf 1053962173398220994) (lf 1153024870713393212) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 8255299691) (lf 8191201135623248773156) (lf 8255299691) (lf 8255299691))) (node (node (lf 34636831121423) (lf 3539287) (lf 34636831121423) (lf 34636831121423)) (node (lf 12416622745) (lf 9150485866255372320796) (lf 12416622745) (lf 12416622745)) (node (lf 15101255893) (lf 8191048001141289992206) (lf 15101255893) (lf 15101255893)) (node (lf 7315529777) (lf 9445732861622180626480) (lf 7315529777) (lf 7315529777))) (node (node (lf 8265006124671624773776) (lf 1134992876326379548) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 139100905971869) (lf 9298167918430513791028) (lf 139100905971869) (lf 139100905971869)) (node (lf 9298167940976811344076) (lf 8781713106670514438158) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 17114833147) (lf 9445732873716808532038) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1216014783430770703) (lf 141304358969569) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 4094009381) (lf 1134992877669023772) (lf 4094009381) (lf 4094009381)) (node (lf 7822338331541218279556) (lf 806241101328810020) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 125909316706469) (lf 7305757417884556427296) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 10404369013426366930962) (lf 3211569) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 864788446778294416) (lf 1144052853481914492) (lf 864788446778294416) (lf 864788446778294416)) (node (lf 14966972615) (lf 1153057307447263300) (lf 14966972615) (lf 14966972615)) (node (lf 7315693613) (lf 9445624768634053771300) (lf 7315693613) (lf 7315693613))) (node (node (lf 122606352326807) (lf 3359091) (lf 122606352326807) (lf 122606352326807)) (node (lf 105016045559963) (lf 7895990182247599030312) (lf 105016045559963) (lf 105016045559963)) (node (lf 16711950537) (lf 7305649321597894688782) (lf 16711950537) (lf 16711950537)) (node (lf 2023603) (lf 9445624781828193304636) (lf 2023603) (lf 2023603))) (node (node (lf 10773132750418941878306) (lf 900818886352986164) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 4228243487) (lf 8486457146985404858440) (lf 4228243487) (lf 4228243487)) (node (lf 105784551419033653416149022) (lf 7305649328194964455450) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 68726792364093) (lf 9445732885811436437596) (lf 68726792364093) (lf 68726792364093)))) (node (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 1433647) (lf 1116985076229275688) (lf 1433647) (lf 1433647)) (node (lf 8486466157489772093634) (lf 882803945067020336) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 61029808136231) (lf 8191246169420499304480) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 2214830107) (lf 3350935) (lf 2214830107) (lf 2214830107)) (node (lf 1098981675520925874) (lf 8412616101106624823320) (lf 1098981675520925874) (lf 1098981675520925874)) (node (lf 14698569875) (lf 129749620490291) (lf 14698569875) (lf 14698569875)) (node (lf 8523735147) (lf 7231970450385677025328) (lf 8523735147) (lf 8523735147))) (node (node (lf 1318945) (lf 3416479) (lf 1318945) (lf 1318945)) (node (lf 68723570860077) (lf 9371846801737359360040) (lf 68723570860077) (lf 68723570860077)) (node (lf 6376087579) (lf 7305757407988951777294) (lf 6376087579) (lf 6376087579)) (node (lf 112434676557187076642734132) (lf 891820483728162884) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 8412526040113757855906) (lf 963880284506996808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 70922862534689) (lf 806234502782550030) (lf 70922862534689) (lf 70922862534689)) (node (lf 9371954918371161129118) (lf 8117414153830718210074) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 141304224653501))))))
set_option maxRecDepth 524288 in
private def p42614 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbb47ff49419282256c48951ab81ea46a600b806aa34f1f2441951a585420c9a8d1c82505521c6a8bbc34522ee03428d0c22d14e9467e8c38a8a86d70bb41f5836aa33b0a947fe519b8fbe2ada8ccc7610d9a1a3438f51978c2e16928cac2ed06d5464e15286cf049146460e6824ca31f461c15291838d9e092a8bfc00f2305096e12d917ea31b13dc3b6518b845a01128c4c22d2089461e13e82a521cf1b3c873496192c21d3a8c2c0190401460e00c81fca2a30a943679150a3030a9488948bb92a222ea8bfc25104a6443c772517d92b622328bdc64f10fd45c62609170914f22244bc88a6911725ac445804ca2f3030c0e05177863a10aa8b8c43f22e216fa8bac3f3106545ce44b911d032d45c628e851522b145be05188a992d622a28b6c8af12ee243249dc973127545ae0e68202a2d3111436884bea2cf1b4c8b2c6d10ed9458e4578977117945861a68326a2bf0a9488d515d9046445285dc5852175456e31485c4918b23fc4625159897e455e36686cb0ed945560b190e2a2a70fe40ca5151849e0064038514f86a2093a8a6d14b1f5e13647d5514b899e13347de514985e6451e06391458102027a8a1c01f097d45061a8824ca27f164407b513d83a6093a871c62721c544ee3aa8761102544e6411871aa26f12fc89ac4450ed944ce0e68246a26307340fe512f868a10aa896c6090b4944ae86f81c0a253128c85151278032442a892c5030b4d448e2c880faa243256c47d489b91fe226a88fc5170b8144764ad88c2a1d31b3c12790e90495446e367871aa2330a9403751178d9e12fa88ac6230bfd444e03e806ea2231614411861f0bfd443e152910d8d9e4172885c6cf049d44262c880f4a20f1e943d08602a20b12bc25587a50f4217e2881c4b1053a0744124510182e20fc403850ff8c9e195477c50fd862e1da434550fb809e2244449897712f222bc44480db0002012287cc12b038543de03990f5853601b2879c5190f5a15aa878c16321ad43be1b080f6a1db19440f250eb82024324040909c916b256c45a50e9839a09f2873c1cd049d439629985f8a1c7208c2ff47ef8fde1fec3b650e18f5e15ba86fc415084e0c9a86ec2f105de008a86dc22703bd43664ac8ffca1af0a9403850d58f561db2869c2a500d943463d7856a91c3252447050cf82ae03d2866c1630bf5432e498894309de128c2d15033898a40ca864c111009d25660ae8161064d18064a4895888c7009423145fd8c0212d42fe50c7896e12f42fd506f8f420fb483748338f4220ca1d5c3ab0f8a2032862c34b0471430e175833f05fd430602390bf913a25dc44350bd86220c340be50bb8c421712493c927095142e6487892aa16f014485ac4ef2167226c47f8930a1630144857c895009242b64b5888a86b30b9406a8358a1570b941ac50a986220c340b950a7920226164c3898491c7238c20147b18f3e0d2c3d850a58afe052406d50a38102036a850d09700a1427e44f890f92f2243a84ec0db2137403c4485099809e113484bc89b11fe245a84ac91d12d62282849c94512ee24a2484c9091216260a472c97311c923d64c388f4a1230cf411c508f842a1a32846c31d01a1422e3cf87b0a1131d1c39e87311fa941b63cf906ca10f14cc2fd50858a221db2841c79f069641b2825c3f10e31239e3c6830091730544184904b1171220e44188e6905f1e843df882ea1030bac1d9833b0f1a0bfa838c7a320e125c64b98970a0ff1e24407430385d60c0a83ec2eb06760bfa0bcc3f302e505d60ba831d02f141ee0c9889312f222fa83cc78d101d41de4418908a0eb1e7c3c19071061e1ec24afc79f0f0e0d043d84885910a257c3a75073861e0c3441887610d1541c631c868c91c7240c4bf88e2a0df1f2c419506d8f021ec2835c765064d41a63df876ca0cf1e4418050658f420fc441988350eca0a54193506385da1e843e5876c85fb0bac17e430185d60c021abc2e506ad24de4c38936a0c31efc418505f8d9241760e682489157256c45548158b1603d217dc2eb05f5204640a87531021416e3b0866a91d31e2c409467387a6102418488e9120119b63d182190c821a2a21ac66d0eaa19ca218c435061a10c282cc30d063608da82bc78f0cd141561a48238a0a71094209832692a714cc24048819102254a488c96b122141461a18239209f0c6c216452b8f3a14aa826c2890612235c825c97311d9120e2208482a0930d0c1a481c091b3257446c423b842a1a3a11ac235061e08ea823c21d0c721a2a822c4952041410e1488718a08310dc327844e90ff014444a887f1222113a81fc5a5207b225c81dc95b128140e632890378456078281ac22b009140ce36484bea0631b0c25f502f922a233e4a488cea05b16343b6502b85020172814c591097d402e8058050a04f1f7c3715025844e408e24790218062012280fc2290caa078280ec28f00d9406e1a28432a03325fc4b0491992ee2462474c98711d1405e0638192a02b00cc02e500387e61efc8015013912240464bb889ca01f25dc457500d916225e444f500b83c2402644a88cd92d62332803c59b0eee1f92802c4f30a4d400e3d085f310b620ca800c7a3042a0c9a7ffc3ed0f960daa7fec4e900e13fee0f481f500453fe63d087111fef08743484ff5842a1a2a7f9c53d016a15c27f8c03b090d3fbe194836f0805) (q (ReplayFast.packedGroup 6 0x36040398977200941ce271803900d54016147806f00d212dc2738019049e3d8c1a8857f01bd227607e8f65130e01544488919201e40440938dfd0102227401590a51eaa017402d8f63087209fc09b862110f207148028f670e0a11c429090c7235e17f2802c0fd1eca261c02a8891202200ac02d8137024e37f48078081214a3fce7b1890b1fdf1cd47b4498784a2098c12e8ebb1e06073488c897f8e423d9a4bec02b1122404402e4979887223b24b3c4df12cd25de09b8163213a15fc7b1497389d245424b5c1c9124125a6264807300de01ac14d80391ece13547aa49678b0a421a4b2c7592331258e3d28ff292c310dc8bd495d84d247ba32cc4370cb1256e27491a292af139487149538f4241ca40ec4df12a5113621b844c88a310dc228444b886e112a227c437089d0d6e172835a8a4b1e7429245278f3a149a3d4c79d20091e5e3cb87a88a531e7429447998f32207240dc799103511c621c847088d310e4234446f887211ba236c43908d90bde17182f688d710e4235495587a23fba49ac93512b52546274915e9293139c8d549358996452a485c4e5222123e648588f891bb242c46e492392e6248a464c973119123fe4b98934915b23fc45648a591fe22923bfc9790efd23be4bc88ee801b25e400648cb92f2232a49ec95112791b064ae86c0839325740e4494592fe2582499c97f12f923de4bf88f690f7261c43d48d5930e235245bc987116d23f64a488fc90fb25ac43e491d92d62472476c97711d921e64bb8878924b25dc4a2477f92d21dfa3a7c9670e9d248e4b1874e924325943a746c192ae1b02478c9550d8113d649984f48953249425448ef924612a2476c92109510c26478830891d723bc18448c991da0c22463c8eb0611072646481c890f7231c0e4400d90f6003243ec87d001921e643c800ca02b135c80a508f8f46423a830c7a120c1118e21f8462a08f1e8c823423b8f4608ea820c49b2081121e220848688ff110423f4ff188823fc241bc7a1106d20c63d088308a03110c280445f887e117a41ac7a11069023e178808e85ff0bac17f468d8f461a327fbc7a31fed1a463d186908d131e8c3444ff58f463fd2345c7a30d151a3e3d1868e890b1104242448188821202321c4450c85117621f845c88cb10fc2324461887e118229ec7a50a79445621f91e0a1fb13a488a475f8ebe43f282fc27120bd47be039828f02ae01bc25b905ca3db140c2e051eb80e647a601c84e3203942760838081213a01528f3c26920b947964878888a3c7162c8ef51e1804a130428e866708c9477e31588aea3bb138425f4ba18b122e8288fc49b1e9122be260911e913b049c6fe8081009e00ac4488977113a22bc02d90a5026e3d8c2c2862123b7137c84351d9895612d42e051cd84c6473475d51d780e6055c40a81bf002e0224208842300d247561498326a3a709a40ff51cd84a247328e8c4c1087e145c23251cf84d2473614781cd048e417425b86d306d601ba866c4e70b0a188486641d783ae027a8e5c4e923930a6c38c50f589d243d232cc2630cb221fa8e3c7c504994706444889f008e016c0618137037546fe208829905b9467e18488ed12e6235c1435181839a4462447c8ff111d45f60938814a2b31e24406514d887e130428b802508bd446636782910491096e3ef85a4840f096c1038f6509923d5426a8f670e7a3da4269917d1ec54066184874f203223aa103c4cb0e7e3d6a0ffc207002607fa88ac037054e01b27ffc7891025059e0b383269743161c3b64b23803e02348ac48939ffe457a12dc25b11262c8c2698b9d8e723f3a591c8930e723eb24add14d09a613547e848938996133439f8fba84b7132412d816312b64724265889300de13541528ba092b71324449825b02c601bc8e682a512b5096e8c091c91126096c26484cb09aa457c5d0425b899613545d0825b173a0fe41568431099220a488c816d06d6467a4add1c1237d23ee08b810d1b9d23ce184890b11e5224e1568893222a460440891c9099613548e3811d1742472c12d91cf1646461c1a8839911f6256c029c89700a52c8e59181ab173d473e26583fb0e723f5a8c0c4c9239a46048be91c0a30313248c051cd8992132c8c0d17d237d445644982ad099244548e484cb09aa2e745d083f904b6471c08d9180a3971f6c3ef8fd6a38f3f2439e8fcca30310c48c0816d02622c7c8c391c3a35a457a88ac4c9222a45f6411915e916325e445848c3a2fa230a88ad1c3222944f6368913ca38b0c9c01b829d00e1445626491bf1046471488a84c900ca446a8e2c4c9097a4556152871a9127224c8e484cb0e721d0c7eb48938992161444991552389422639e8e26974342247ec4893a396132c8e38b9d022e224a5cece8b0e7a3a3a449c2ad238e10c48e291cb0996096c26487391d163f5c1fc80531132224c4a4897911fa22fc8e68845109e214c1cc8351230e2e7c5d08b9d10521e0440651cd855a454c09b9180a38f471426491c6a397471426491c9238f1b3c8e351c9a3923eb43a38fc2a3931cf439f8fb0a38f208c88880650e3547168df91c38996470626a87391fa946fe8df8fad099e3f028dfc7270e7e3eba8d5c59102da46aa8dec22d009946ee44491b992f2224a8dbc89312f222248c451b5888612fa8d9c43f004a11828d8cf4b0fae3d4a8d7c24f235b) (ReplayFast.packedGroup 6 0x139c2ff526ba4d20012933d0050536499a934c28f20bd49969128d8104a200149328ebb04aa3c0c3648073051e092400c806924cf066c16d5265800a0944931c0250cca1b240e6923b040a080419e82fea45b144c28d876ca44b03f49128f49245a495475d80050d86094407e804f00562244808905f039a09fc126923d202a016426484db1eaa04dc7b186250a66495e2fd85fd01d246b2916d225245a3aec92b8f48a4c315d42d1525f8f8a19bc37b525d9136013a919c44101fa00140938dfd01024294919525b9122013a924c655091a492292cc9191219495e07e9255809e494e44a8911249d494629b80c0a49f195424d844ea45b48b47b35249889e19e4486891908d9489612880fd000a10fc26192250d86492475d82551e060a4488c824b00261bd43e2923b24960b5c1109059232a03a425f84e1009e3d54926c895215a4112925c7c5082210a48ca8127101d492636184c304a2491e33286f2a45f1374917522d89ba001407e9242a44b3d9c1288005244a48b4364924581fa3d9c9228ebb09ba130c6548cad009e48f4015822b112a09fc856824b0492012400c801303a619b424484852476117c27b876d06d204ca922c4dd248748f4920c27f20bd48fe1f49194a47b25f4027523b8986198437b878b08c948de32d876ca45b3d547b384dd000a19e407e9237245a3aea91cc78b101d48de01984c3004a1994230848908da48d648d9231a372013a912c4dd000a10fc07e81271bfa1b249128f55246248ce7b1858509be40ca918c0810292429445a88a32345489626e8251244a3aec917c679245b00cc115849524570124914c46d244f246444352258986009433286f70b761192911c8230bf14886040921f8216036a90ec7cd06d5486e1939219816e02ec0115217919e407e001901ea42b404402d5213916a228c02d52118c561712907c51708bd47de0158889113e017413f905d229e3aea8f9c78f0a3d46ae27a86db0b4d45e62d3894109e9453e113849b0091421e07a8dfca0ef0714885502989ca40a27f7c1e701461914281846493a714cc23f49c5838a45024cac249049607141a8887d1166037a4c3c3f522f125e60e2914e92ef47942274969923211aa46ec48f089922762bd85751bfa25247b148938a06117a36bc429037d10ee015902a800b3d9444e8f61000a132421d86d71ece224c6c081631ec6134c7aa803921ee46aa449c6d71ece460425284db1ec6056c6fe810f1126015236bc4d909ba3d8c0b18d808877001444e8f611eca1b5c7b3918123e23d9400286d71ece22747b088dd0876360246ec6d71ece129426d8f6311271ce47818895215a2264300918123ee1b8c015843c8daf1c9c26e8f0312d23602002cf65113a3d844bb918123e2224c7b28977000a10ee80291aa800b3d9444e8f61130e47c46c08f65113a3d8444c8891112a225c4679011215a40ec002811f0db21b5c35a84a70876169a3eec2910e3510ee4c3802b22be09fc39c8f0323ce3aec11581e701360112002c895215a2264300889112ee3d9444e8f61130e25e47f78f55210e23b4002843b0fa71b8c21ec6a30d4a012221dcf65112222747b0897712f236047f78f55210e23b4808898722be468c1ef91ab1956329c21d843d0fa61f743a7907711ba1f5c7b486fb02fe0ab42148407132a274c16789c504160a1a843c5730aea3d8c31290869fdf3d9444e8f6112ee224421c88ed23e63fba906c6250bf525e627284e112f1482e20288f791ee240a904c52108e1481e27384e312f33d8c7aa857512f147de3eb91f70c4e3da2902c27f23cd480e2bd80dca40310a416e518184ba460478151ff894e16928fec65f0cce1db28fdc59112ad13d6284845081071414291808309e947e63c186390cd547de3e887d71ed210a48fac82310e547ce2b9857512ae3d8a8f0d00f0af6478406d51f1823e01528f7d00f0af6037c8f0c00911d946662bd918f8102037a7f9c67908d925fe08f804e913b3d948d58ff3113a13244bf8d8102c63d8c26c84d31ece3d5401c90f692ff3fcc09b889d09463d9426e84db1ece3d8c8c0897e9fe722742648f651fe63c0c39e87271ed23d9c4858f6309b6134c6c08f550072435a7f9c89d1eca25a46c084dd09b63fcc7b3497f82b642746fe489d9eca46ac44e8f65233225de4bf8f64913b2274449cf651952224480887211ece47846c084e902ae25dc449918e92ef224480887211ece47846c081571bfa46044bb51e1826e468a8e6c57f2139468e015805a913b3d9444e91a2a35f097402851a3a34646ae39c8f02a3471c847b3919980a24606128826323023aea44ec62b113945ee2708480913b3d9439c8f651e0625fc44e8d81200b01cc14d84e900dd22767b2889d22f637f440a858b01ee007c4bf8895122200ac8cc86cf097e130480251999e06225485684ab09c217042e28f550f161f144068429037a030c24a8046a2f725fc44890110056016c0a48ff283b7076c43c515f805601728a5c4e30072434a484c9090fc94446271803900e107260e488eaa1c70524852800100b540168208f48913b3d9444e8739024e37f407e8f0321c640146c050e39bfa01cc4b491cd12ed401626484d709b63d547b1804f0c421614448900f225204dc843489d9eca1ce478180fd1eca261c02a8891201e049c6fe8081113a))) (q (ReplayFast.packedGroup 6 0x12047b184fb09b61db402d85952595421e220802b119a00147b384dd25c6016c00e80190cda04dc40e84831ec612d40a49086a5d3001497d923d9e92126c91e46979ec2125434b8ebb04564aac810469789ae00ac00292fb1e924ba424a889f1142243c856891d0d2e113a97dc4c323654be62ae81c2a5ef16142c58f6325eb37f4952c4db25494bce6c09243246e4bd49798ebaa5eb490c91b8005098a36048d9923d1e9148de00284c5119a32a4656849b246d4bce00284c5005623346548cad25ae48de7a4862b23be145c2e485890b0e11744019236a5e3007410052eda5da3d9c977c6c323b94bb626e92eba48201728d9c66523654ba69209014a12b11b484a9014a5cf09c410052e58b12162c8ca52e389ba457c96dc27f25a71b241368248a487490c24492d31e9210dc96d9091a47a36044668ca9195a18ac96e8f03045a424475d82550caa4b8696b92df8006402a848ccad1952233491e8d810c564b7421b800525864b7c2819099089a245c083889b1bfa01440ab88150022424296fcf03000a13144668ca9195a17042e484bd0b12161c401876d039e190c340925ea5bb00e4271807320e601b414989590846033c0e1523d886e48f496dd2a71ec14b661288050a47b00ac96b8ebb119a0014262862b247a3c0c116926f2482012428188870b8240442c2805d09b63d8a96bc22b249e4b568f28048a47b18ac00284c5005623346548cad25864acc7b384dd2482457c91e889f1142243c856844d0132011a961c4c50cc6197496152d3893e490a848c25120be073414e820521220802968c15700e14b3e261865b0cc211545d085c70dca12fa966c25500a14b2e0a48dfca59332a46568661174240ca958c5930ed9490e9218d8125621282963c2a520bd4b1626286ef236b200c3f88ba1236a1db2961cba10b8a17043f89084a5634ac475d8005098610fc7aa848904564aec7b386c309d212fc91492bd1e064b0612a92bfa55e462295ec4e90d8601cc802829b21fa058c0ab87190e361a343e487670b2d48a600286c3087e130c27484bf1eaa00c44668ca9195a145c31585850b923d8c40184d31742196c8e8800f002643dc3218f030cea48a48c452bb806248ae26a867924554ae6466889d000a1ad4136828f049609241a8801900d204dc0ab8dfd021e037295bc1372147041c85152b1800a199426180251eaa12248e88f61023e4ac47b392b324e23c0a95ad1bb009d4ace36182770de54ac6018800509aa19e4236891f111e46249348f02a487490c250502584aa4094957d1bb00a14ab640a8dfca54f047c2849098a4874a9c7b092431eaa00c4244822b00924aae44492a9a37225fa953d2431eaa135c0188489119a08ac8ef80490b0a162c4438f631bfa4044952c14900b54a8e12886c90de5490e0028f551d764a7c9218f60a54309c437952439d76135c002811f24854a7e012866523a14a764a385dea53710fc912c46108be489425f52998a12028294bd01504fe417c94b8eba91e3248c4785297891a4a3a931c27124c54a563fb876ca5271314948c7fd0ddd4a3e32a844ea50f14242265265913e495e8dc8054a44b163c32d922c919b0014466826d1e06495c7aa922509c600e49329288a50718bc43b5273a49e3d22912c0050d92489407e88cd04da3c0c02a889104e23aec92b8f551b02404421d8f6709c22254856822700560114061804900f2226447082350e861ab47b48a7f24e618bc02c82c1026e0fd40e0527384fe1c6c15b886114e9495e91280fd245f46dc02a51f78fa21bba8a7c0250cca1192466c8cd1e924a0c9178f5509c2453c6c082a500724a228a7c005244a03f402a8895122248bc7aa92731e06138436490ad112240448dc802b23ee136c7b1914f0c4a14cc75d905f039a09fc1268059026e495a939d119039a4a1a917d22501fa015444a8911215a224448c848f089e4a3c6c0922f24e63c0a947c03109ae1a5e810869708d94a0e4668f491ece4a0c3968f02a51b21dc43a928b8f7e20da944c06d033201c2941cf67000a489407e8055112a2444448901125063d548f58d8109ba457c13f905f250f493c75d528587da1f2c41b5283a44a03f402a889112324a060189267891e493626a8ff2a48b18e4345522f80e6499a466d225000a10fc26186c924c623349178f03248a36042718039097e4994125807101d24872922cf031d76089c02b8079246708d4536522f919a00149318ebb0d92130c91280fd00aa226446791eb1b0248bc88c81c524fa1bca917d22501fa233402a8891201e001436492332489233600292631d76489407e8f55119a3c0c113924d00a923367aa800524c63aec36488cd038a092488c828f1ece48bc6c048cd800a130c466527f80d600d4193527d8c8a40da466c22b244a0014466927703c1233691280fd119a225402a527b8d861bca93cc1d3049910ee26e843aa4ef1914379526f845a126c02491e5089948969379224a4cb0a9492fc72d1ecd489693292251b0209440028ebb04aa3c0c364828f00e6092c124801903a601a4036815706d612ac3a9925ea4df49947a492251b02094407e8005009e1b2482f81cd11222254150824d201e24449378f6124eb142424d844ca4e703f4938d1b7009d49be1a880fd024e37f48ca91ad010203643e680df026e15fc7b1862124db) (q (ReplayFast.packedGroup 6 0x16fa0ebc1d710f1329e34b8e610222329a993c111264d4d0e1478248819712240659343269b3d249a5c437254d4d2629b8326a55b00d401b8326a40f13a49569206a6871a5c7308119009e22548568489093e3d540189320a67b130c99e416782d6059a065c4890d2e39840658f55093e3d24088932580fe36047b086971cc24ccc0278f651122225480790ad1322000499285730b0a162c7b18dfd0276036a992cf6109c611048194caba5fa12fa653d2b50062264634b93211cc1032e34b8e610222013c34b8e61091200c4992407f8d2e3984015807f1ec2046402788912022483c7b18897223a225485680cb13224d0c7aa84412695264634b8e6107b300ac244932081971a5c730802b00fe3d8408c804f112240449078f63112a42b4807805700ee329c6558dfd026215ec09c933f01ba264406d91a300b23d541a8808509ba09fc1ec85331ece295c295893f019612249a440cb808e0124065820b11e54d2e26f8533103a005c34b8e610056483c7b1859100fe3d8408c813501ea031c09b81932346181430b84dd0bf23da44118f66a693449c40e53478032080a9a1c6971cc201fc7b080330232013c44a90ad25ef125499052ed91e624fa0edc8d9050d01fe34b807f0222398203fc1db00fe013c44890111eaa00ac97652ef88824bba976c4c508821a5c73092f7241e3d8c26f861d0a6617ec976813700b5228e9078193223a228a0edcf652686076a9a2c03d064d4d0e34b8e612653432444a89112081483e26d920ea52f04e4894d12900b53fce04080a083b73fcc7a4802b03b5483e0a0805a83b71a5c73090c9112a42b434b8e61229a3aec063822b008901fe34b8e61241e4ca47a492972192135c01993430d2e398499f8dfd0b16131421c8891112a4044454901500b6490409b81411d76044440a8f6300fe18742e0850303b611429a1c6971cc2245c44d90c8a52f03f40278891112a40444889296a65b14b42805329a41e3fcc97d8ebb087e12549968887266d483e34b8e611eca3fcc994920f1e9204449a0c48d26654cfe01984d7267304e4080933180b6404c027520f8066135c34b8e6109824324448901100b604dc09c8dfd102a00449075329892a4ca2956c6b71ecd3fce956802b1fe548a636190289fe7127c7a48ff31eca1a5c730922921914bb626484dd097e1b0c7b352298912224444a90111222113c9148441098a4bdc97652ada6723d547f98f6509121a5c73093310066135c34b8e6120224cb402d801f026e04e4956533d8cca4aca99dc01d04914ce67aa803309ae3fcc7b284890d2e398407e804f1122404448c805b25ee11ac09b81410a423d8c996861d096617ea99bc22b20894cb6262932c9fe71a5c7308ff31eaa0444244849f26663d2299ac02b008d4cce3279181a606013a7f9c03309ae12249998f490c9e25842279181121a3d9c48c8ff2a667122434b8e61087e1304996933191224322997c6cf0e314cb601984d70d2e3984808891900b611b409c81410cf237f47b18f6726571b3c814532981fa00cc34b8e61264f013c992c895264742b4990c0c7008d4c7e84b84f4a63b22ac44b48b3915222ca98dc1d30c85076e0ed80a2a633052484e5317a602405298ac07f01e94c4e1458248a623136c0a4805ea61f1f141b5530d89d2434a985c62d0b8943de27490f6a613135433c8468a60f095432a930580a24c0e84b844ea603227c97fd1b900a14bf636392dd8d8a1db295ec4c50de54aee083804ea5731e4418152ab84da446293ec081020e4292935c1d30cdd497e0fe82010cc60bfa921c7fd0de948de236827f212319d438c4f0381362cb2656c78d0ded32a644d8926913b1b1c362922c8d4f2e843b686c7097d1a5e34b924321223d8444e86a71e92233621b849b254d1a9e00292371eaa00e4271848109063c0c11688cd09864bec75d823504aa014444c88cf24d614bc92f86c30d0223bc654845d0a86047c58a86a7163132a63618ca9195a198493e876d038a1f34951c2a5049d49ae466811f161d48de7818b3ba556462244ed1eb00e63d844668005195232b47aa8031092a22747b386c309d2401414d90fd257a23bc0ab89590e323d246fe842320e2043c16d8b3b04ee48a632a8eba91df10fc26184be913b10e44668073113a135433c846d123622c495c88eea123490c91b92a31eaa48a48488f48a4531a5c9518f5509c6110492192291e0608b491b88cd000a4bec11a8b0f020e49aa951d2430d2e48a47819237000a13148c488892372243c95d8f49089e014432292a2a577490c34b92291e0608b491b88cd000a10fc97d823525762c3c7b3810709d249ae819858b1bf948a64668ca9195a48a431592dca45348dc0028f55006248a47a4926b1d76493c486891924923d9c36184e9200a0a6c0b187191ec619d4269846ca493135492452f5a0e21c62914cf55246e001497d8ebb04564aec9148f66a5e714bc28052e98b2a0da407c523d89b6457a34bd2431b024bcc7b0869700f248f4781822d119a001497d8235023e291a34bcd810056490c9748ebb0d2e3d24965c49b25ad1a5e9798f610d2e421e954889e8d2f360497992430d2e3d54002908709c21b0c261802b25964b8e13686f2a597110426184bf195232b432d86612596003c22f929b245a3d8c2ca92f4a59711046548cad103a) (ReplayFast.packedGroup 6 0x122c27753f5887e130425f487f886e126443f53f38d9e479a9f8c3e123294fbe01c84e300d94fb63da881aa7d71e343e29195061a0fa482f82fca7d30f5420253e7877e430a9f2c0e306d51b6e36d88eca7c71b0c37a53e18f7e20ca991c00f090544b62ba912ca3a31614761c4e5097d35fe5d087f10b7d328e2729116901b098c02840938942122403f80931e0220346518f56994b4e8c991892c99473b0c4bf87371eb6328c652822b1d7132963648895215a01240158d7f051e09240e881d30d1a4b3c27487189947328c6528025272942be00190ae901b01fc4068ec384da1cdc7ad480d8942328c652848900fe203475c822b1d86012444491b9009e014407e82631eb64744967c72b1eb94746364843f259d3b0e115851719463294001802b1afe0a3c7618f5b0d92092400981d324762e849ed87411ebd3b0e1318c658ca2402a406c07f004a07348e891190cca3d743928f5a81271224049880c895310e4254480d80fe4e449c6872b04a23c2c40688cb823e3c12406c6cf00fe1cdc78487410dea1ff47864093891201fc40693e11d86132c0189337110e246423686931112232c115843927224e341288c6522320714006809303c54f860e68269223231963958c6527194f5e14786cf09d243dc80284bf0032055c9f04ec39d7a047c9c64c65823e3dba406c4a1091201fc39b880d27c6122463285170062132c99b872b0e82221c8568919125a11b427786750c0a22bc2e484b5097a410c9eb8f7898cb10fc7608c6318ca09b4364872b1d864b3e148927b2232092c37a92cf03a21ff4272907120de1c5a9f1c0fd271a01fa406c07f004a0734134911527be4744332880d01fa4e329f0d21d2215473e4ae91ce901b145c2e388af0c52203436991c6a7bf09a40e684bd0b16162482e824d051a46529eec3f3106d4f6e3149396a7b3431c2fc83f310614f5e3fe8f7ca7ab01cc0b181c0a7a7049c8eb53d18b0a4e3a9e7c4bd0de54f36093858b0b814f2e13f9014a79312f42e053c7806a414a9e2c61f24454f0e288851925f94f069df90b327454efe08c804ea77b4e8427753bb8b1603e29dcc0cf019a0c9a911c4e524454ede90a8886a76b043c2bd85a2a5bb1be437987c125b94ece01493aea76321f444a53af89ce058c03553ad826e242a9d5c42905bd4ea690a8928a74f229449853a58272016a9d1c61509dd12a692686b709514e864478930a73f208c27285850bf14e7609b9004a737208c2fe538d89964e329ccc031264d4e5e3fe85bea72b199413b8465113a1bca9c9c8991122233c48c846d0d3a1a4c0f0539189964bfc01893899112246c9c4538f89ce17ea9c6c031009e4e2e4488895123242b49c4c46d270f1a748105385a16601429c1c163200949b60b1926ca70301cc802829b12b2108c11982d4a6ff40449b8537d8b2205ea9bdc6c30e354a8e36792a2a05f40bc0f0537984420b629bbc16f00d54dd631c876ca537163c94d53738b1e1634973497591e625d29b8c03309ae016a254c91d09514dbe29b8480a0571374815536d8a124a1c4a088f8a6d71f5c30b85a8a6d314cc3458486a6cf244c48b88ab111e4d8e9b180a0a6a300c42479350a6cb17142e0878b0f821db29b1c001008d1c2e2c285330c3a121c38585f8a6c31704281844ca6bf02049aa43ed8f960fb441853598936011a9a8d32123ca4a1a9a6c69d08d9230e4618192a6071a2c23f48a38282182c45152f78b2a164c973c65b0cc21db2964c031092a4c8494ec8871232493294dc6d3097d49ce458929ca4c3145c24f845ea40f18742df51d58c8a402a8d2d1b9219144de2c284c50c3a17042e285190a221fc497e91369ecf1b2494d4f638f1219aa7b0c58520652646035899100d93d569818054854f0a9c15483269d7707349734e618c3a17026fec29d234936060b78171064d26461f791d491f3182c930469789c640ca065c5390a0101fe34b8e6111f2046402788951222264493989910d2e398447c8119009e225c88e8891201e032c03f8d81087e3aec7aa8039103a3d8c6fe8f67018e3d827b3c07f1b0200e4271869720e601c4147807c9ec31a5c730813702da064c3058f629e930a3c1274dfd9ec237f275dc6971cc204640278b39912a42b499b49919d7626447a4849b16723aea653c27700f92ce647c934d13231a5c73088f90232013c44a90ad00fe36047b388f90d2e398408c804f1122032c97d8f65194e10fc44b903b223a01fc6c08991092a3d5440e84831ec6182c2ba85a30a06118c59c8137202d2ce6839807100fa0a6c82349918d2e398408c804f11224bec7b28ca7087e22548568599132200c47aa881d09023d8c30580c7026a2ba42a58b38a23f07ac0114f67805200e497b8f549ec315ec34b8e6102764882653c07f1b02132490348f98d2e398408888f90196329c7aa8f61223e110403f8d81007220747b184e30906130428b914d08ba3aec322863926be37f42c584bf009e2264300935925923d949a886cf1ecd4d661319358a6bf1a5c7309325827615fc87548f98d2e398408893248e9f23e43a7532581964c9434b8e6126bb031c0278895215a4d6e115804ca6b31b247b25357861a05da992c6971cc204447b08ebb229a3d2465393251ea94d5609d93538afe036a653c495194d4d4635b86e30e461f447b4934f8c52)))) (q (q (ReplayFast.packedGroup 6 0x3cb41329264a87b16142c584b50b120184095815d0b6607e43c1943126225134874827f01fa013c4489011287a134402e80010e6e50faa1ec783286250f46bb544da35a4fc44385431885221da988c1f90eae1d4425a84af0b161624030812b02ba16cc2d880fd0b0e16142b9898325ce4f8c32287830cc60944136943128ae516c84e9311029251346b65311a6223c52a2dd3111bd1515e6b88f2b263237b2a18c12b01fa162c2c294310e8a01fc02a88991122233c80794491dc649f46f0544da30212242b854438c9e090624b844e83f312d425e858b00c204ac0ae85b10482105414893d7238607e4126827104a216cc2d8812b01fa4f5c4c1827f0b161614a26945b28ae3caca218deca8af516c2c385890b1616142b9946728ae4b9c64893191849519e3229310a8b719142c385890b1616146008d7125ce4c44a2b544d93065134a2cc64528631d1403f94311ac151364c186450b1651343a2807f1bc250c617a80551132233ca18544d930609fc93286450b0a015444c88cf0e8a01fc771944985ea50c611481e6a623125c8c05265a4ca4c429ebc7a50f3e15aa4b1d44d0102383228ed041047b479482241f9848210541488061025612d42c5815d00f212d425e858b0b120184095815d0482470c1268415052209f428e81f9047a070414f85b10b0e16144b191fd095e4984a284963897212d433487690c72437ca2489630076121c9a0c0b90045258e25089630add147612084150522018409584bd2386093413e82510b66147413f84b50b16057407e93d704060094a18931b0d02162c2c2857300aa22448089341202a519ca2ac4d122bd4d062c5858528b235dca2b93411add50c613f812b01fa2e842c2805511224044a189453a8b648f46078497181150c62c585852882514c39c8c7ea7af0a4414f84bd27ae2e841858238a7af0a4414f931b218a339a8e1c2ef03a62e8228ed07d05fe0d0443b4415a8ee50ea120c58b0b12018409585b3235a4fc4439415d854a4a2400c91c3221501862c4858b096a1054152947700c24f5ca1887fd13064874a2a943a80c31054a3a85870b1612e4210880104de070c0de85c300c20574a3f87930a3a0f1c04780270482008aa3fc8010b8609bc152947728760904a3d547d8d02121aa3dc5870b1612e428b808f004e008aa3cc739116b1d147c74053916a014aa3bc4bd096a1e8c3d0871ea8eb0a942c3858b097a12d4124824b00320bbc0e9806d1ffa067c90e8801079a170c3c98ba120c61e7c43854738f260c02752c26504c63a92a38d4711e12097c758547184b20954760423d8b16161425c845b02fa0c9405d80b7287608f4011546f97421fe428c85c2a8db10844008301078d51563fc878f0b8550ce0158058a7db0fbc1f5910a93131ed49f687e5126626227f8c519174110562c2858b28aa10542e188010ff24874a19845b02fa0c94a1d82910ad6219c03c81c288b70c7c1f7943a882b51542c585850a3210540be831f07de0faca1d4415a8aa146420a8517038612e418c8325017602dc5d081d30046009c03c826922310ace159820b0ce5105628c85af28aa16242c58585097a12e4210841508524fc4a19817d06320c9405d80b71742074c12680231fe2009422d898304f93fc625a85850b1610540be832506322e847f88321033e10a4213823928d93fc63408ff0a8db12842b794490c7250dca35c49d093612547bf543794ee1a9455e4be197c21a945ba4b87970e50daa2bcde90102515aa25cde90102512a4c1c4bd095e1bba441c88313052fbe47a897a97131abc34e8bee8d371a6c35686b1171151a6850844ca8cf384c7d593191b35519625e84b528c71e8c3d08714a8c300ac024545f821a0152a2ec03b0905516e24e8cfaa8a7193c39c9452a8b31ce4a20544da89a3832a2ac1bd08525152a29d4531be60204a1f5453a8a602049829457820e512aa2ac0790375514e4b08de8a87f37cc79d8f09287e35daa28c4b9289f0c6401f90dca89b3d3c7ce943f1b29512e78a90a51ad9512625e84b510c21c52a23c739288b1cdc6444c678c9e1944633544381024292a20c58b0b0a51046f987451c4551060409441288604248528d770e8a36aaa21cf090e8a0012a20cf3b0e8a3f3aa1fc109214950f639b87391ae14296988900d214950ee885913d05de2e82673c71110d930a680a8ce724fa30a2a1ccc15202a33aa5c3c6ad0d621a8c5c35437a86e1a943578beca86f2dec3508b76a86b14f423c8570a8671e942c58585017a05f490e831507de44f45d053d78b12162c25784b9096a0a949eb9431243a43a2a18c1bd27e24542a17c02b242b4854448542d824a5022a15c1370bf550a601c881ca84f043c2bd80daa84b047c4bf9423a07a168aa10c90f250d507e2a18480a83b22548dc89111256113427785030c0a170a2e4c03308d9170e2e184af0b91506e1a48236a83300cc23554178b22056c2fd5415a332028c1bd85a6a8271f7c2d352218af64882a08c6c90499503e4a085a6a81b122c9d1540b91320142a04c4b1095e0d84a03c0f9280b00741265403806211aaa00c10f009d46ae21b8509023e013c4488895112e23b4488903b23551be61b080f88de31bc425886f8a7ff087434542178046437410b8326a7fb1f043e184bea7f7003c00c8204a7f30aa40b0806ea7ef) (q (ReplayFast.packedGroup 6 0x1cc1168f429543201c40187f91ef604741a987890f022a8440187f90f161e341a988071ef61e2455182f501363bec588911503fe010c7d2825128d12a8e1a9878d0f121e045958b2d0d522c2a51ec80710061fe47bd8ea1147a044c1a987890f02031c550cae115da1aa45774a3d90061fe41a988070f1a1e243c087d10b7228f477d8f7b05ea2a8412f80fd1ef60e7447e8899009d2a867bd82f51d422a840c78b67177a1aa45dd4aa195e62bec3548af8947b16cc40187f906a6201c3c687890fa203f40ff825100aa225c88e889911fa3a847bd812d147a0e641a8916b002203ec09b80c7032128f60ff83f904d23d0a4bac7f90f16200c3c688071ef604743c4835311160154448900f288216f42d985b90f0225d475081271c6e020451f8a3d1f86319c5388aa30d522a82633c4390ff21e24401878d100e3dec1a9888b00aa225485682f51df644547d2848f2132026c0234a3d8102403c8088441147a370443f8fe909be44a409b81c10bfe0f9c88b9060947f00ac0188dc11f8628f6839813702c6036c2bf8fe892eb1e241a98781018e28fc51986a91479222e128825f03fe3bea1a9c781100e1fe43c4878b10061e3444594391ef61d4ca258fa5086e3dec08e82211a5634b40278895215a319ca18848900924264810802b005a00bc7e18dc120e6031ca2080c901364f94750812715462a6471b877306a625d2a25c2211731511e26b9418a88328bc526809b14a950e61108f7b17323e94a1c8889287f46e45cd543b89a213baa1cc22118ce4c469889431818e3a843158570a62312240249265805637040638ea100e63f5c3a28f42973313043ad8b9908ba3bec44c889509120bd446790ad0092097c673c00303bd222e110880710061fe47bd878b0f12030c6738fa509822e6422e88950912222a673cf7b023a339a871c1492345339e06192b518cf088424d804c973704740274b9989821d6c77d8b8f823a2e2612f805496f3130422e47738ee61e5a58fcb1f1aba193c6b24b1f8caa19446ca4b1d951e13b45464907a3fa1d6e012846486f30e241c7837d175d05760ae837316360dbc58f437382ba0dcc1bc8b908b632e245bd869916f1116e13b93e288af00ac9db8048882b020402980de82bb2c745c783851731018609583c8807f00fc5cf8b9506de2e6a01fc03f17320dec5c8403f86ea0e1c5c74005807e20043fc890702ba00142d88061097a12d420a885d28ca1c545d086830c721a0482a84a1170d1056030803f10021fe420a89070b6616bc0ae80050b62161c2c284b5037e01e4152947719ce01c45d0868101661d6a20ac58b0b0a487422d8415054a115a483c58b097a12d414893110829236646c89068eb714f4250856688af02c40be403f8b6200fc0fcc42110ed00fe871803f0b62057400280610b12162c257944d0eb64f8c13881f928ca1e3ca1d91c318ce009c22b475b8b62162c2c4944d286243a414f806110ee00fc0ae8005019a156c82a90df0eb6415c5c350e3819e01820aec51702ba00fa673c58b097a12d4a1d91ad0e3d115e25c80af816602bc011415d800a1fe43fe8c290b0e16242c584bd095e12d40ae846508ae51948fe415d8ff21ff42c4858b097a12d4009802502ba1e8c67393112875339e14882a304fa465412644578cd6074c31c815d8e2a1c648d6815c807f16c403085c3034e21da002c0050eae0bb420a829105de12f412685b1095e12d401f849f0a2e49848a68c29001e09f424187fd19cd00fe002875705da1054152829105de12f41268317063216c42c385850a7a00fca288025287209f4a3d81f908ae159a002c75705da0bbc25e824d0ed2438c0024cfb8932011a002c75705da1054148831700c24154002496389a20172002c1f905de12f4176824d04a21d5c20a82a5052209fc03080c30b1616144b1826f000a127424d8cc8800b50fc0028c0f19f630b40869264a87f50f4600873f182950f626890c18056430402e49638b0a162c2d882ed0eae105414881f9054a09fca1c807912c62b643578a7aa8731d5c18582ed025651b22d8c79f0f5601841a6858b097a12d4066855d0b622e846148c67227a4c468d6871a98cf0a7c1518326985304ac604c8010b8516c617582ed0b6204ac2108801078d16c63d587690f3e470c25e82ed049a01842b285510aba16c48718415054a0c5c148905504fe30242e187fd288e51024b1cc6718ea19544b14c0984a20bac2c58585096a03f42d9898304fa45ac02a800f11221204808900f2872514c61493331811438e33482710cdd16c68e184bd05da09341288415054a0a4413f8769095e162c2c284b5229a117422f866b001e1ff413984810b8603f402a88912022403c6149459180107e63fe898282bb0934148827c80c316c439c858b096a0184095815d262207e413f85b1055a51020fcc5b1055a4c440fc858b0b12018409585b321d21eaca2645b183f21eac2d8487fa01e404426d90e28b6350f498881f9096a12f42c5858900c204ac0ae85b30b6203f42c285730f2a50c4a2682f321d209fc43b83f5084e0bec0e69115049a512c1288437009e226444888fd202250fca2a8d6b1aea35dc1ce84cd0db621faa1fcd711e5649946f6543da62207e425a858b0b120184095815d0b6603f42c2878328625134874827f287a01fc6b88f2b1bda) (ReplayFast.packedGroup 6 0x44868908896a97340240ef54b78946016aa5ac27f05b952ce3ff86f4a96342b402254af90121bd2a56c21d055552ae41381650bfd52a63c187b0a94f18940e054a582320152a51c0512943094488746f98b161be2a4fc4870a82120aa4ec8070ed943be2c5812921dd526e0e4887ca93300e401154978a6e1a1c19350e389b6438aa4ac76d22ae11148e85493818e0fe40cb5491822a405aa47c21304715236271803920e6120409b85210bbd522e19f82faa9131b3c38f49d389be274aa43c53315e152161b38246a90712ec011548185364fbaa3fc28f00d150a62209428a8f71e1c86153b7a76e011aa3bc137018606f2a3ac02b264151b687e9380a8cf0d348365185801e4612a2dc0190cda120aa2cc4d524c9229e31c86888097012c453809ea8af091ca29c01d01f141361e9904ca8a303ec00e8246a45700c424a922aa1f3107487c544d8112055407a544b867a0bea8a9c11b22a550e6137905ca2bb13948ae5431a07a0152a15c27b0d924d12a11c6630cba1db29e7c4af279d50660a08456a7cb13a401c868109054f6e1b0824a841316541b28208a68f135c9a353bd84e2464291bc0332022246491b805ca72f045c02a5385893211329a3c919202200cca0c805b0a4250aa96bc49b00564b5a9a2c1cd26230d841265265806211b292ec65b0cc22e842df51ed81fa47b2918c809025947761a18238a2d70464938515180d6070401a803721bd450e9dc81c0a16b1d5428f509ba08e1172846c1192007169492e89429ecb164429c8f03811a1402696c16320e534ae220849f1039319e84d804e97a31ffc3784bbda84601525ddc585173313149ed4b45898a4e5a5a1c32f0f2d2cde00e808927da05ea596c03b26892cae1a48a3d15e70c8411c4a3d869203423adc87f112106760ce88030f161e244038a3d0e823e3c260875b16f23d94772849f04be04747d68b3900a928f621b8af30f1a200c3c48b2b165a0d4c0398dab023a2e6c84c91810056224444a90ad008e0124048822110f207648e98ee486a71e043c5880306a62bcc5958b2d1d16044c063819d07fa2d140cb87f9100e2d0c2b58a3d166d2d16a1f88be966f044c1fe861110a62cdc7e7812d00ee05b49e84b43818e044c1fe8b9b264e225c018911d032e18447d685331f9d2cb63a0819c9657067440188070e823d92588c02b264d2bce3c4878b100612245bc849b15e52bee30c86111f9d2bce24e8f8e95e3161426f85f895df043443f4aed805613449de804695d742b467d4ae789aa11aa572c6a117a12b862778251270924be49784ee8d531d0403f43538f161e341a9819d10061e243fc88070f0218ac3544a3fa16a013a445c44123b91aa62dc85b70d521d6c22e84650912003c03b807d0fa2222c0888ae5147e2bbc7818b42947f2b8451f4ae59eca3b9406382f515c92b86918892a9543031c0cb4a3f8c0a13bc42a8841099228fc550900300e20a6c14b906095432bc404d8b44947f2c9c59782cb200601c2445ce671c8a0bd408e804f04be2cb444c88fd10aa0e72354c8bd111618140638aeb15da2bbc51f8f4f0892187403f8f73099a13bc49690ad0d52013251fcaed07fa2b9c21882d30d522b8245ec111023a399a1a9c5b70b720674401878b0f121fe4403878103660d4c51f88bd1e9e0ff42b08f8f1542044c24e8b32917b158445e48c18202013a45ec781100e1e24401819d147e030c302861d0a9622f41fe807f1ee62e1c24c84cd044213bc9d0804c917b030c3a08f651f9e2bcc57d88bd11824044856920f008e36ac2478fad154700e45514afb8226065a579c029005600c46d58fad1547138c2404aa188620b4c5c34a3f8366222e3a08e8a86a7158422e4209a28603e20cec19d0b6e08241a9880710061fe47bd878d0f161e244458fd70186014444a90ad12222a840188fc315e63e944a9c49f08b91d4624c84ee833b200c3fc8fd70f121e2c3c688071ef60d4c10480c30f02067451f8ea10eae1d444458117154601546e08895112e42b488e8aa1005200c47e1907309c604dc058806d0326064430783f91fd23d0c2c2853313220a6c24389530bf128fe57d84c11f4a222c55180511b82224444a900f215a28fc67d4afb91162a8c0288dc11122225480790ad147e011c67d8489162128fe00080311f8641cc0ab8e37021a28fa57cc00f268d0676061819d1ef63a8408b888b00aa2254856891115f23f5c57d848909322c4622e8fa495f7013402380311f861a948c08b87093e3e9257cc4c11fae3e94579c499089e1a94026419d9ef6222c06181a5036206745798dc100e63f5c7a18051112a42b408e8af90b8212ac2608fa5093233ec0268029044e01c477d81ff047e454457d4af99ef6222c7eb8f4315f20d440ae918715f71ccc7f64af98b1638dc2b9841495e73f5c551c02b00a222548568aa199f6011c7d2848916f128f61a2908d085d25d6260846486ab04dc7fe420986a6201c40187f91ef61e343c587890f021dbc4ba8a3d154203f42dc85bd024e38dc4458aa30ae208247d2875b173208ac77d42098912015444a90ad113223f40408d2b1a5a1f4421b946923024c44932809b0a0e21f41cd81d9041218d41aa896a95472a8407e897510061fe451e87890f1a201c7bd83531116015444a90ad0b721e2c3c0857109120134023802b1b82))) (q (ReplayFast.packedGroup 6 0x1bd2a84c48d089d531e85c844ea7630c4c92f531f8e5601fa86dc4df212711047b0504b8b16049c2e24d2387c60aaa68cc80926d9341e36488090ded33be262880904e61bd266cc6c90de932f62ba85de992f0d84a0280f298f3424c2f14c5b8f2219a261bc25122312076220881c93bf0a449ed42e3a0961c52120cd070e8a325c63c8d19263e316c1208cd9093a134461b901121b60ba417382e30a2e00ac8af887904fe10e4677849f229a2de44ef94c70f220b5c20e8302986f224402780fd020e478c61b424198f2346412084d1092e4ec4448890d12522e6c027844d089e13bc65e80fd0a06181469153b1886e0ba41739508a63f4324088889511524ec2691c6df0b862024691516f8b0a18842e04c7998f2336417482e312fe14248b74d2fa63e25fa63cc2e905c634bc63c897f023e225445480a30a06453ca854d2f8482436c131825f1a4632f426186c90dea1ffc3a08d2e84830904a85c7371a45090636490db00a2224412082e905ce130c66c84372a1300ac43c4241912a244444c88cf0de61914a848c790cca090466c550985ce0b8c0f254af898a52ba8b7c11f22de22528f6c44d23da013a84cc4372131541e13f905ca7630ba417190ed818e027a86dd0db192e43b41348c78a1db436c64b93b104a20b9c17192d91132233c87653b184da348a86dc2510056502c12888cf11fa436c63c826f04e232f469195032762346421b843919b233bca82c02524c1436e17382e321b5540e17282e302461f7c1cd550185ce0b8c0ef53b185d20b9c9d891aea9ff162497354f7806233ea9bcc4cb09264992903c585240d4db62c581290b8d4a9e08a936ca3af056c8eb520984d60d741468246a3af164409280f4a3831b241ae824a9efb15d4a124f7b9286226c4bf4f718cea48242fd4f69a12e47c27a9c74500fd3b1626f84be95d73b147a9849b15d53d7e26d8f0d84fe457a575caeb1ed139ae8dd804c9c0f00ac8e04d8b8b5612fa575d4f71cd62bac01580311b163d7c3a291eb1e192bae5758e0726f2041c0278895215a10f265fc4cd0c0e13ba588c6c925792bae9bc8ec51ea653dc7358437254e3dc43158cbf1b162c445758cc18d4a4ad2588cb110dbe3dea575c05128d2225404c8aea997f162ca7b8e6b024e330465f815723ae03d478680170e6646747be53799d8a3d4ca7b8e6b086e113c8c0891701fa226c44780510092041c9538e071ee218ac9bc54fd8a6643329bccec51ea610dc9538f7129ee39ac6608cbf05763c348eb8d8b16224de2a7bcec51ea601fc24c94f729f704448c054f79d8a3d4c03f84990d4a53dca7cc0c7009953de8d28888a9cf1334a7354f58056483aa79c5750b4953c6442897b0fc953be24d94e0a26b110c89a54e184ba258296ac49b045a4b54820535f81fe4d7a57bc09d15ed4d8e22084e30b0a187429984bf218e17e42df870b02e24182456c6150932142406381152196223c45693629fe7031c07f8ff2a74752ec4434ec580fe3b149bcc7371ef54d8601c8d2aa53b09fc9bc524da31246ec8d751b3887215d426988ec9eef17cc41944a9892a12a27b3c64508b93b167bb94ef1ece3d7c01884c300924cdc1168ec5012646ca7bbcf671ebe53bc018888712323ddc9268f7c9eef53bc7b38f5f00fe132c443891924ca19d4856892d0d864a747b884ef0c0e3ddc27292370e32362c14d94e0a53b1b0c7b38f5f006253bc03f84cb110e24649328675253a39ac44491b90986330465f93611b1613a49fa85890b0e4b9c28b914f08ba3b149668092a6c340449d193611c0e4e962c5812723bd4e8e2c2862109ca4d1a94ed0ad125a221c49290110996130c9d18f71253a3df436194f11c0e53cc9d28d8aa9e74e8c7b8843f09d247449fa8f770ae6183c09d85e3102e1c52a78c43f0b1640a49fa8f7709d2483c6c554ef9ece12547af54e38aea169a7b3d4e31ee201fc7b384c909be3ddc30394ef29c63dc4954892a925f168c266903b125d3d9e03f94e31ee23d9c24f94f3001e25fc8dc892b29e153ce261843f198232fc22f8503113a12fc2b994249ecf130c6608cbf0c0e3ddc24f8d2b001e3d9aa78c07f1a563ddc26694ef893a13baa76c6c90491538e28b84c312a6130c6608cbf0cc2196c5d094e300fd453e261914ea9c71caca71526189824982a75c90d122e4044447805d056a012290ec0ef243953a604b804ca05f40bc22754e78c1e13baa72c5330ad1533626893a2a6c3015c7bb94cd2677136c02d4b1184a22c44735802b098a162c9b094e51efa1b0c9778f5f09ae405402d827f026e4cec8be5361824e162c44f890f23be18ac9b08f52a9cb1374015805d00b609fc09b917d0d924ceaa71d2ef1ef953863a28f0ca427484c91054df892a49324b2c96523291c7626f84e50d111c5e38e84b70e2d537633784c30cd5536e29a85fa88b3116433484c50a3d536641a906f07ce0f229f9c29127e5535e3dc87e4a9ab1de417b47758eea0bdaa69c1071c3d534609594c896871dd45a154cf87e220d2a66cd8b02923ddaa65c4d1285f50bc02753e9930a206a853d0a727d1487e80481e480a715ec029921ea99320042e247998f761e6295ac02b256a0122a63c33d0f2207cc18054c5892a4d1aa61c645230153063529180a96f52dc06d54bf86820bfaa5ec3410f0e0bf2a5dc4d7246d) (q (ReplayFast.packedGroup 6 0x55baaddc10d0202399aa50c22105e607fa86cd0d929423cb4adf95e704c60994755807f2ba637b408395baabcf4364a5095e11e5956fe86c94a11e5a4ca472855bb89364ccaa84c64f2a11564e3178872a9431ce4a505579824e55e2a09c5090aea504aa51c421024a06f2a50d0d92946579cac9849b260e3b94a5094690a06138c7b48fc90c5656ec7e782a500724444adf8137239a388aaf3d4a321b201f439c914b2b2525ae173896aabcb049c2c59554a94753bca5155e38afe1052048c091008d578624d8960abbf134caa054a3a1b23eb4a518fd52bb708b491554a39f5a409477291b7294557660b39110ab9f04046339434a7370974327848d26091afe311939a8afb1afc2be88ecab730874347543582024d52997c16d06d5436624b87452b9e1cdcaed8f2300721cac3a08f411e8618bcadc8f3b21b20944997844f122224b465f8f35286a1084614880100c21464288887310ee418c2a1947ca86b09448879470a65f09443958f410caa576286cd5db1e461cac7a087411e8656e431784e3192632540289469112a140c8568911089e1a9402680c321b214dc29795df286a4cbaaefc52f0a6e138c01c854d0f5e1eac24191570d0e256c19350d98c5e138c01c84870ad61a1c3d782a521b14cbe152932eabb7576c22795dd921a245c48c888f270f4e1c9bc55db806210f4349888712324de2aecd10f1d61573e3a2807d0e6e563c39b95cf22963c8aae7ce570222573a9cfc533273d56ee01c95baabaf04ac2e155d58da60922adcc62f2b7156ee0b185332b76572aae9c1572b915746488928eab9f132c72b804f230222448dc8919125613bca0694e70c0a186479a8f3b1e86161491185210d2611a2459c8b30145573626c9540ab97139c0b18070ab934d141b095c7824a12f407b423d845a08f286bc15721ad571609b9072997b148409b8cbca25718bc8954965a35a2592ae1c7a50f4217f2ae0c163054a4442adcc1632b7156fe0ab812723b201c2aded1ad21d143c627390f0ab77121c38885fcab73208c29985fcab6f055c8be55b5900221daad9c3e30859451608180c705ea4512ad8c3fb1d1d56be35b84d511d94d9e06392870a1204549b355ad87ce20d2869c4e90052434aad5c27f0e2d52563f687f9292956a62df854310d9569e3438486ab4b04248c755a385ea077aad0c1cf0c85567e296922286ab00a41aa559d8072566e2998486ab3300741024091812221e2acbc1cd04de0be4102548989d21e843d182a5291156563908f2eab271cb47ea55918c2a3ccaac7c72b1e81563640b886eab1702c4193556d816e55b2ac4c26f221d561e00e81fcab0b0aa4888555789c6555aac1c497091a338aac0c82312a14a6608280c701024a628d4c4e702da46a407d520386a2480a83bc35120ed30260948629181155ee0e6957aaaff0be40fe557d811203eaabdc36104de091a2efc13b0afe177aabcc58b01ed55de3148ff0aaeb0d841e455738252170aab8c36102ed55be09b9110aadb0fac0758176aad73fc42e0880717413fc62e28ff10b8555a630b956787fa0652ab2c1070222047c6e8511f83f6447a978c01125e1558e08b81231d0d4dde01a9376aac315ec08785a4aabf045caa9555d888212844cc555b883a0f32aacc4af097a1bd24c8c0371321555e3d187a50072121aaaac15701ed554e08f811d1cc5554673481231d29425e02a9097089945b6943916d24413f7626784cd1fb902ee039829b2a364fe436184e90e3602ec16d8765085220ca683c2791a0d3da67b49286a5c71b24971554f9d46183474d554d8c0e184c74e554b8f46121aaa4c279295d1a9e26286a691f3046447c5547898a1bbc25e85beaa1712aca85554589ce0a6c3619138a98f531ca735543899a55062bf88ecaa7f031c9908001013d54f61199516aa7715ec2ba8e20aa7315fca9bc13b01b954d6364828f049554ce2d285a90946112427755318d920a3c9ed552f85e20bb407c552d8c1e18647ef552b8c8a4b12a94c74715d5448636486ee872f01548908396aa4f049c0ab91a9102954960e6923eaa471e4486152b18b2a4ac291fc24d247e09229f5c20527d61bda64bc6c9192d548600e80f29a0f1314683551f895e12f437b551d89122072a8dc4e702c601baa8cc015004207f206ccc6701b1545e17c81feaa2b12ac25b86f685fb1e4417e55138ea61d84337527f92b249fa05dc29b09d21b0c8e590f50e360b6416d806f01760fcc1a19000aa231e9405e8326aa1f0f1407183ccaa1b1ffc9f0550385b20b6c1a18236a4d71b2412693bd24d542ee2628809025642eaa6cc10701b152ae3c4866ea8bf113c85cd0b9197d4a5e3e886f085670cc415940ff81fe4a5aa0cc82f29b1014e0878052966f136ca0c4379966e05d21b9c37906e55036265940ca63315fc98c4415820e1052925c41d24954da626f93688e17137c38540838872020a9c8c2652a05473e31394aa9d4b0994a2f469b84ba3a922d8c69b0b6100163168004a38301cc8e7487b892a4e423ccc2e710f51dd613991c0865f0cbc3ba45c989ae17221eec3dd0f314d161379344a8fb1384a3e4c298c5a30a29f5c3a727d54fe627493f8a65b163499651fb82b647ea8ccc10b233144062739100a77b1b249de531b8da24c6aa39c33f28e54f9e3c693e69833090460c550b896e) (ReplayFast.packedGroup 6 0x4df407c48d1812a035c4684b1f80a222548568911089e1a94a3048d1888e359458f822b25c11e6648691ec841b14442804095ad1a33046f1968d041a035c04a81111d15025606b8de32d1a08340ea8251055a134403b811d2ca20252106ccc1041a58a40ea80fd01ae0ab408e80952be210a4323c74115d5025621b8094841b035c106864726963f22323c0fd04a21074b0e80d7020e388c6828060841b10741b680fd03aa035c21b82ad2be20256227844d0c8e00ac04a8099287a4cd4444800d041a099c3cc88d0ad1b035cb448de2a9d308cc11883269bc7035ca748de325ae00ac9938e449bc7035c6f192d71d8204746604de39982107406b825101fa587496b8c772696041c77680611bc553a62238d65163e08ac94792cb2302245448b8003119e223ca7481e2a90b0a34a42568bad16045c0918e92ad17399c08c8f6c998333048c05689a7e636fc3958daaacbb1cac6df542da85a59743795687889e1914378568589964fdab41c08d01f1085e10b821b064d5a061b083c28083077c0008041013d59fe996876c9e1b4044786565f898a1bc4aac965f0b8917b62f68486a8af0d84a2b567d823a3db2af8c02b121a245c4889011111e24b4af8516581321132030c58b02560d8403080f90fea201c00e808d22ca0932b2ec6c92cb959ee087887ea38f471c91f567984da1bd2b3bc2790de2201496e56758232048c6a35673824650c4b3756718c261f6ca99566f8fb644b2a72c62529c959b613c8bd0acd712f42e35669899e36eab33c851178d599632292b2acc7091c36993f0acc3136c9db565f81fa530ab2ec3610dea2014935565b820238aab2cc64525c5595e749810f1ba959561468774a52f4a5ca99565389a206043a8818b8306062c9db5651921a245c808888f253957c699a84d12876016c06186052be1593e40484c50ded4a76a30929d22bd5936015946109a24a7402e564b89b6592678682d6ac8f1b24aa4564584fe088416b5643a022457ab1ecb85108e2dbaad5c6752b5558ce1f3871aa46f135c2729236ac0b0a54b02561b89ce05b403550438d9e410ab02c299064d54fe9a58ee0a9435334a29d0b3277d4a0611082de8df304a437c511ba02a1c142e4465986c24f6c12384bd28a50366148910a81af410448b889b0e6e196499989612192099403f9041121a246414484371c7e4fcc74686b7250239ec06b80d91a99035e808802b09ba23b48af805b04fe035cabd8dce975b031c5d64d21a94201325f6c62324452fae4118bc8830b01448dc892b11224044268961523460614a1d4bc98522446a5dbc111018e43248c088950c8a42b44548bad809a5284a9f4affa23200647fe48d9851e444206cc25104c6099471f807f051e0734123957b22220d446e78137020e020406c43d387a6446246ad3f31d051f2e20f82d6830313444958929125a46e480890ad009e468c0c09334881302c4068428989360a221e9c29b2216254413587cb06d50a2614493f32c0a0a24b19807305364fbc22384a121fa1b5421a864f089e245c44d805507a60b7411b8349067a2bfc04b8bb687a7107439b962885131cd469087212c0a01ccb1e93ef07a610a4144826905b50f4e7ec887b1f890a26223960500e658f49f784a10e421cd402b817f055a1b5421a864f2c362eb42148bc907a623645bb823b17d6084414488d5120210242038329066a0db45db94bd17d923661e9820b06620a2446c8408ac832464a01563f85da0bbc1274d2184a2098c390963d2c7e193c227890d2c0a10dc039951b2382479c16a81cd12ba12dc35a823104664824123806d05da00d493f8c391a1a550c690563f8e6e3b9ab1ec28f2c0954f613a953ca7ab01cca8d82970c4a058cae193af006e139c9dc927f08464f52b1dc28f23cd58e68f58fb6ac6f01ccb1ac28f2a350b5603982d5238158ce12890f70032446216ac41d051e0b5261dc15b23b530e661c8c3b064d58c613a82d6ac5f1a0498d562584d64462b02c49b2c09587e13f957aac130e9c126560592c25814132962aac0b5894b0293f304a21cdcb0487212c3d582620e9608ac0b5894b02873527e636bc3928dc2ac5b08c414582d4ac571cdc03f5625ac0a58944b05629823a01fab12c73704c65892b13c08110f1589639a8ee8a76f00ac9db56238f421c5ab04c62b2c11588631595d6ac3f4d2c7e5561d85d60bb41e1561b8cb23bf2b0cc11d00a9585e92c85c8ac2b01448dd9334abf71074afd56138c8a4c12b08c79f0f4221d2b07d3b90ae158360ad812506c244fab02c49b2c09582e270887710e61ebc4129497965a1204a4b8482ac07580c0e15605ac0a2584128862f08525826327844f122e223c48690110056011c9998049018603f411081bd2be60b5ab03cb2d1039581624d934b0e6e126c4b0826504a210a4999807f1b4e03f440083c906c257dab01c0b1037d429613f90a4ac030e1c54355ff92021022afed2b101f557ee13a82deabf3043c95a55f7820e34eaafac299104a1c5a902d20522bd57ce09b827f286557c609b81bcabdf46e448791eca96b0884a5a51758882222c38d91d10b1245d2842c5192109465e3eb9196a12f16fc2e2850301fa425aaf6c58b02521712af5d55719c957a68d689729cd7089c73592ccabcf0464a79c60b29e555ce4009572ab7f084c862556f854a))))) (q (q (q (ReplayFast.packedGroup 6 0x43240639327112a00a48568023009a00941158c68804f1f940c680271246177c9cc8cc28bbf12642498cc2804f127422082ef05e200e4011802712f62a5c2ef873719ad2a5e22082ef05e200e40118027131709a45db497b99a65b945db82771a3d248eb7286ff19d6122c9cc490b898a4bba37fc2ef2d35177e01c8769062e4da4aa2874119b9021e20f88230c4621ca042c57f0276183c26686ff2b9e04040048087010a013c44888972372403c4929541223a24aca9c85df0bc61ef40ca94e707a2211c40d84931213262c49d852891ff127451f47e5a34a24ac24e94e68efb127465f867da34a24aa325c29b09d21b0c38c4583a192225c88e949085c3013c44b911d202d0636621818d0c0a0b8464883dd0926320c063807d2192044444b911d032604dc0a0907318010f7686490b329cd0b8662182e1191e0f7464185818996124c0188ca487bb0f7401c8c0118860634302850f818e13b624e8aec87bb310c1708c8f115a34ac63f43c78b2246a2170c61d031b310c18a830b05d601f40c6842b078e185464781112192225445482e1149a04a48a38c2485c3310c18a830b031a10ac03e83c70866185464788010c1e32442c290c91122403c088883906da2fe43b4831705c20bb41ee8a4f155a04a43bc8c2529b2463c09b85810b06242c8ed94f11932320c348867d15550f76621807d031a0f1c30a8c8f0c1e32442c28315061610cc215880110720db41ee896d12f62d0c2de8adb0e6e13b46498ac30ab22e621eecc43062a0c2c0c6842b00fa0f1c2198615191e20043078c9110720db447a898507ba143c4c085bd19462b7a2dec77929ad143e088883911ca25c45a1850f076a29844308a5c8a1f20042de836d0a1e2a5c4308a928b7b2b7c4308ada8a1f1ee43bc835705de0bb418282f704c609343648c92878f0c541858433107210ac1b683f518860bb41758aa9153e0f1c56a87b90ef216f407e83b50a1e1b543f1898112f625c447a89850c964324097889701a6447485583db0329192e2de82eb153e0bb455488390252309404095cf07ba2b5c4308b4315a516f652c81190202323cb748c248a1f324c3708a8e878f20041dc8c8f023229620c6cc432dd6310c03e85bd0fca31ec17682eb0b3206345548a9f078e1ee43bc850f12122552287c757061620e4426908b15a50f1e56a88011012327439d8c92831b166463d8bf905c20bb417586190c1e061c0c7818d193a32444008585078e0f140948251184a015484e80811132224444a84a70b02160c300900f11525364050809f12aa140c3be890512062e6447f89231266324c287864b200e1b8a3f2cc7b05da0bac5538a9b1566186430a860f193a323c6488801156e1ee43bc87e512f626141ee8ab91947208c3958c988b7b310c03e82ed05d6045cb7696ef154e2a6c559899706f6186430a860f156e32746478c910ffa16f42d98c930e4a328c64c56ef9886045c1b6807d05da5bbc30a860f030e323c6488585025a46a4a658c00addf0bb41758aa906de2a7ab76c2ed05d6293c526836f14a15bae647861500fa310c185831901a2031c51d56e98b1654bab73d21d22214d560809354adcb126406b48c391860132b71c03909c6555c11882332dc54d5680795cd00124d52b71cd812d695b8616291108c7f18fc34556df826e2362b6ecfcd0c163f4ab6dc49b01ad2eb61348bacadb30a3cb6bc26b28ad598e14781cd23ce09a4b3182d6841b14bc10656d5a0a64a3211dc23b114e19b410056d3884a21da92cd25929bd0836046820cada305b403856c18e421cacb6092c924d23a2ab4bd69711295b3e9578046a71f16440b6938ea9ef24ac49691b9121e42b40279385013253dab66c08d26594e562619394ad971814b64c7fd2a8d5b1e31487fd098a551c9e186eeab6b107cada56c5898a5272b61c6452a8d5b06b54872b259238fab5fd3fd0ed95af626192e2ad77145c31487fd1732551ca7fc58729fd5ae63fe86f0ad6f224448c94df8062537ab5ac071059201aab4cc13b26be15fcb4c56b38d9223bab58c3512a695abe2738f60ab7756ec2e156ada40e4cb43fa56ab86a203eaa98c4932731465e247939889ab09e4a9841058af604148cb44a98062135425456a9845648aa6b2c7d91ac95a9e13593daa917098c59ccb3900a12c6e571948b16355a961b08134a8af162c0949456ad471e3418142d584d20b52b50d1e91f0d252e44d894aa4e715fc93990a2aa6b09b4a9a46ff8afe04ec08084d92b9e013c0048891124a550c37f85e2a48712dc25592428227044c17a809ead3f09941318eb683cb0bd40f2521f823a0bd490f8054ad3b125c2468faca6ef139c9bb569b851e4b4aa55c445095a12ec37a94ab0de55a6645889470bc55a5e4888450ad2b041c6ff565b8232596aa87c3cd2a1e04bab3ec11f2cf934a66928d29064d5a1e4879686a0cf419c1e256938c521ff44395453817a121aa06d45328195a46a0e8050ad1f1cac6eb54d981025362b46c72b1df15746ae88894ad131cacb3ac7411df9527640495ec8feb1fd4a4e552d8c2a54b2b28c6171f8d58761358248a0d71d6483555bb8b1604b26a7d6751a9e045c6c151ed913e228448790ad1bc710f422748d1ab76380c08b8dd4812b02544684d6587fa0e6258fd4e925e1234646880d72d11025604a8b1e9983) (q (ReplayFast.packedGroup 6 0x1c36386821d0c7d250e47c894311364efa99dc11120f64322985c7fd2615456e3fe915aa54714bc2cb529d8242504a912c3fd032d4806039829b240139862c285171cc147fe31c922ca3eb436403c51e5887e003c91251a989ca1c6289fc135227d3b162c884411d8918f631e923ea2fb227c48d911aa273056c8be51238c3e161491188230a5a5254ad451139a56003c930509da3725002848c16d0bfd405e2728bea9a53189c8fa4d258b1a163c25e84e510464f8c37987150fee4dd268fc99311d9344e3ff93e297eb20442188ab696630864320868c964f04e49b84b2580aa226444b8601207647fc371437386e6096412a8eb686e73bfc12f8ea682bb05741b98b31164a0dc45934b3187060ddc5984bd797ae344c5e9884717e9344e422885717b52f5e42a885310822f5a059c0b1016601aa675c6c50c85339e2ac941e99af47949474c9980564baa649c43f098247422f7c06d07de01aa2f4c5ef0bd212fa63fc665004a080263ac4c50ffa4f8a639c10d18d3096402a40b989fa02e40474c5f80564cea62bca75056e29ba629c3e707c21f3a177c2ef05da09a41234aa78e6e0632166c03909c6120a0c6c18d059a2a9c3a2888118fd30ce13f9454954f0b344408aa6982b164417682f121393006272913895bf01cc16d4aa785da0b349de84990e8a317c947891711362a9a555c8092bad2a9e61f805091270bbc178844129311bfe09396e886331b0c26291d0859b063466b802709321bfc04a82cd099e133469293831a3d0b360c68cd70dfe009c24c809500e60b3407e804f237224ac448900f0ea2224c18c813702c6347c2bf90a28633063466b86ff004e126404a8317062a0c2c18c900518d1224e01382f11866055cadb8adf0c0e344a37fcc9321b2224c60a889109a21bfcb2142cd831a335c24c802705da0bc404a82cd193230ca166c18d19ae126404a8027059a31d48e082ed05d6107413a83c2859b063466b8499012a009c17682eb18ae014444a8911089e0b3465c841d04d60f0a166c2eb021a2934b768a4903ba0b34523489380a2094455346ff84fe0a04629418d95561bfc0c68d128dff300437f9260831b3004555889318660634013810f009e224443f8d1f09a200ac808805b026e017413f82ef05da189429990c7049d224e6008c7315561bfc21f82ef05e2008c01480d3031a134401382ed01fa049c689804f1122404402d813701f62b7c24f84af1126323a639caab0dfe10fc17782f1004600a40c684d105da03ccb7481371a26318e843805a9803063402b86ff087e0c5ca274bff85da0bc46394aab955606324bdc317061625ec631827704712aae01584d105da4ef44408ca304fe017445090ad200e1d1462f418d97fe06343a28c00831b1bfc0c68aaa99bb132c848846c99070bb49de418d831a10fc17782f1004600a461f849d2161063621f82ef05e2008c01c822118c630fc43d818d1905318e17782eb0cca080a555c6ff087e0bbc1788023007200a46758c9309262aac63a8c05844e012444491b925992aae37f843f05de0bc4011803919d6318c18b830b05de0bac5554bff980a2ffa631c25110f5301637f8881087e0bbc1788023007233ac62b887a97ff220460a46ff8dfe2ffc6028c25182930165ff8025004e0bb417584d1184a31d4602915f113e46e49668051009e324c12880fd083a0f0a602c2ef05da09fc6298247050209ac6494bff8dfe00946028c7517fe318c268811d19ba013a602c6ff1a52014444c8895119e42b480b8c0505ea339a859c591213b056c07d404180060102673c22b19ce3df280bcd2900a22254856900780563df624e90349a53095412f8c7b110232e266ec8912022457c669c27f19471b24b1f4c9185da0bc40ab8c73824a03ca37fcc73187e1bfa633c10718ce428a37fc6ff192221ec3a28c829933055c0794c91801e138c24f848318aa1d7a647c6071ef931ce0078027062e0c5418583190e8a324c87b8c698e5634a262bc2ef05da094414782469467031c5194c5585de0bb49514c5385de0bb48858d24988f20dc4364c4589d2444a621d18100a203f4a0e4c3f84a22fe261cc02504f625ea612c27317f30bbc1769410955708e40fe4aa7862e0c5417782ed048e093436782aa953f124c99046b395362a9c1bd8ab6831b089c63440278e8a063401386b315562a7c39b8c14953f2a7c09c810129952ede2458094953f0c5c18a830b06322a7c61980d90e4a30e254fca9f01fa432444890110e6e2eda0c2c49d03092ede01594cb241e04dc56fc2ed05e230cc8918d1e81b30bbc17680d8955722040c64a9f862a0c6417682f101e64df4a974a97a6fe22424bdc2ef05d6199410246b3831a1acc440c2ef05da09b4a0846b38e6e315a2efc4d11122225480890ad2539009e0c680270bbe311424c82ef01ae22022efc6b30072311c24985df27191ace21f82ef05e2008c0128c3f0bbe013c44a90ad0d664cdc62346b3887e0bbc178802309c6127c6958483093a1aca440d69b18ad1ace62a84cd0cea127c2ef804f113222040128c3f06320c2c0688a3f0c0a181c629851716f215c432287a704561aca2efc0fd023e041c62996e9183d009e3f285df004d248eb6f94908bbf177c01c8d2b093a10fc17782f10bbe00e4011802518e604449ae45df893a10fc17782f12732) (ReplayFast.packedGroup 6 0x1ee43f18bef21551f9e3f387490fd14d8e175833d064d4a2e1f8928a88172164417440788160c142034baf87220dfc5d74bb186e20e2c1c18bb0a63f539c9d3920ea61700e49f795cb00f94bae262930a92f700944bd45bd86f616f28ffc17f2d81478e21f94aa95ff0a9457f4f6d84d258b27adc4392bbd325e1398c969e9f1854aa64f4d86da557a041c575010533ae32e8cea841b164c10649df8d9e277a626c027189934060c68d009d8300e49b14e67897a4d92385c70b00fd25a64b488909b0f1f1c25f4be7acce2f9a65cc49b01293296015926e91a3089c966900b112a000ca5847e5893a4f02385ccb91cce23443858f4f093e32946c394290fca177a701c4cd022223fa652c49d0056134465c8e6711a21c2c7a78e03194a3db2701d1130bbe031c9bf4cb99e9a3db465c85df1d82380c7ad9400a147055c03990729d833d347b68cb90bbe1c2c7a78ec1212b013c7add1b9125632ee24e8cbe99733d347b68f5b11a21c2c7a78cbb197225fc4489011093e1894695942913a600a46c384d100b604dc8ed8f79895e163c22f91ff08c13d6e468870b1e9e003c6954f4d91a21c2c7a78f4d2226177a7a6c70b1e9e13044688f79201e3d6c6c3862b0a2e4f34701857f214604dc83980731e993de6448870b1e9e13043158517279a42527adc70b1e9e1304807862b0a2e4f3493e8e029e1316440b6915c91a323447ad8f0789264e32468c8d11cce1c2c7a78ec1020e380a760c0fd23c659f2468c17f11791c2e7838e670e16465c7ad470b9e0e126478480950e563de414d9111026e1c2c25184cd0bbe05b470188d1009e224480780db00024b2c9f98ec08e17126478480950e563de414d80391e0e399c9e08f6d25d6013c8dc892b0ea2539c30c85df15d61c2c60052eb917a3c1e24c8f09012a32ec65c80731e0e3de414d90f721fa4fbc0148f5b259621ec760825127013c1e7848499012a01cc78396350bbd3c1e7848499012a01cc7838f6d197e53dc9754f078c563c1a975d1e91eb53c1e24c84cf1e0e13bc49591b91e12025465d8cb927a6425695d8e029e0f3c2424c809500e632ec65c860527a6380c2bf8c671e0e04dc8398f5a9eeb04dc07a4f7389a200ac9d487509ed717542ef4f598066208c272871b0e2a09fc33a90949e133d4c7844f0780fe124c2698cbb197253dc9fb8ebf1c063c1c04a8f4d8e8a3c22783d3d321b13afe24984d30afe4aec63388910baa5902732c9252919361621c95ae996f09b49f14cb58852564a659c891112a246448885c90d26113a658c227009118f622789410b49177e03f849d0bbe4bacb158f73098a177c0288251196a4c7c7ba86c30dea32c46c284e92c563dcc36184c500a2094465b8cb30f121fc489a84bf0b1618f45d04cb5ac563dcc262807f0bbe01441288cb51eea1cbcb5c8aea996b0144128962b24f63dca2efc07f2c563dcc44a91b9122224ac65a8ebf1eb2177c7b584c529f23d34226844f0a0619147838f7525663992783c4cf0e5e13bcb658aea8bbf3d6465a8ebf29f23d342ef8e65845a3c1a2efc07f112a24442278cb51d7e32c46c2962b1ee6177c039827721a63992a7cd62b1ee601fc116872b1e0e4cf47ba4f59996a3afc44a90ad2c563dcc8108f5929f23d3424f92faa9f358ac7b98cb51d7e09c403f8cb51d7e32c46c2962b29f23dca675c1cf0d0233aaa7cd4f91e0e1ccc9638f74a9f301fc44a8911089e191465a8ebf19623614b158f730bbe32dc65980731cca434c7b584c52d8e4acc575872f1ee9434e32291b91256225c81d861502324a5a65ac895215a32d4732822b29f132d66588d850bbe01ccb794cb1ac563dccb79826d00ae177c03b807f2de65bc465a8cb09c031ff4aac930a996b134407e81ab009e4ad4448822120225922658d6f32de201fc02b85df00ee13446588e012576041c44892b5202208848af827f05ae10a4354c6a915d532c6b7996f100ae177c03b817f00fe13446588cb501a65bd4a1d90d31ed6047c4bf8613256a22445758221202210a4b2450d380ae177c03b962b1ee6434c2c586a926162baab7ac02b125224b480890ad22be016c024804711730f7c19b820b018a22e2b79cf531e0d4bae4bf8f6aa1a701fc26284c31ed63d3466ec4992695177e03f96f700fe177c1288cdd1e9a5bcc7a98f070d864cf43a0829104922bac16d82d903a2109411b4cdd9ea63c1cb7996f100fe33746c284d100564b5c8f692eb1d7d337666e92691d7d337603f872b2596434c7ba45dfade63d4c03f849d00fe01447838cdd1b0a09b42ef4cdd99ba5bd2b7bc72b1ee9337603f80511122246436190f5053613a4014803919ba3d62b7ad31f1ee95bce03f87371ee553c627494f0a78f43d487e93c6ade3127403f56ef8e2a0b8c8d356ed891e4e8ab75c53f15455a5e2008aeaac8712dc37755cf891e52eaad9c51308bd56a6244934aa9e34c3436782a50032006c25f806f243a442aa6bc1cd238d46f624d91bca933122c22649df84d6277a8c8c26f232140fe08f903f23e152560918b88a8e337a478a81491ad91a6e34d9470a89f0f8c1f781c0a83f0fa41264bf790aa2fdaa0ec841108e20f45ec541387de0aaa5fbc85117ed504616383432b654edeb4b805491470454451537f82824eda9bec149244240349b8535d807a18fa8d2d1a5113d))) (q (ReplayFast.packedGroup 6 0x1e45bc8eff0dbe47d49be84991e02138ca7e85df0c562bdc6f38107147e42648c0860d0a061914b648aea96f3130403f8c7d18f601f403c93890b0a139c31090cd27ea396c05c8b790982444c0494e5b8c4216142738127227202348b48e6696f3145c72d8b78a71331f463d85df271a183457593a51bce15fc75f8c671e0204dc88896bb0e161c949c4538d893a177c2668a3f020e4e946f35389854a3c2a9bec4cf099613342688f0b1e02177c6b5844106324362980c72b1e154aee3fe8aeaa4fb124c51f526f8282598291bd013241d48d6980920e8d2f1b7c780817f00fe01f434b8f0502324f04a509181094613346b585df007241ccb0d81370d4a43ec6f3469780fe1b7c7808441246a013c46096531bce35ac2c58696a46b22548dc89111256510ca73872b0e16177c18c8f0a8dbf48d403f94f7246e01fc265848f006213bc30293892372243c02892bb2932113c6f385030dbe4f34262870aa46f01fc2658f05091e00c4a109388a46b465c72551e58d9209c49de81cd0de61bd4331865d238e1f1489a876d0b2612fa8b9d3bf023245ca855d06f0e2d42561489182a0b71abc5235059898a16143fe8bbb0b8a140c07e9098a063137c695849f23ca00f431f89d2a01b1424a124f7985ea079a7bac21305553d1601281cd23ce09a4aea84b10da22bc68fe89070eda1e4c102473389d240c2380c43709324e1448689171222223c4968049197e13bc2ef861315d61c0439987370e151cce41184e5270a243480886c30e3609fc02e926f1ad51c06277860512324044399805d00b60ad409b8f0b22361c0478088ed0ae6476a399cd6b0e6636220bcc61d0b0a14cc40e91db15e200ec0bc4f3f812a1314af74f398e563c62798c4b127913c9e364824a9e3715ec2544ec18ea6416a75ac7670ec2165a6fbd05905b935ee6bd8e450caa39d26bdc64f0ca238ea655c02b25a9328621f93731955327e9b993ce993b126c84c4b9f84564ad2594d2350b91249e36184e511dd1bf63678c9289db040427646978d2e4362276c87f11222302235d27d201a438a1c6cf31093a328464e846b1e361bf479c8f3109da18ac493851716f2130422f8011193e35ec72d8f3f274a37dc0838b29147e3afc79382cd1546138c31c852f071a2e845cf438d8cc20e3272dc517098216142739207265a1e245cf4c9f8dfa3ce4276846b1e364e946fb92bb112a42b4493914d200e3ad25c8c59123b51bf64938f3116522e4479384930dfa3cfc64dc60712d3047c51f46fd97223c9c0188f310926249c59486fd09da189464d8d7b271e148408f8969009d326e79886fd0b2213b43128b911e4e124c08f804f112246e49a3917d09ca3d125c8c6fd09da2e4479f8c3b8c4a164461d4b919e62249c5948f3111ff181c08f88fe9653132c26884cd1e4e35eca148f3e8dfb37dc0858f31124e1bf47938b291af650a484a8f3e9653249c01584d1242613b42358f1b193a328409b81491e7e189440e91db13a6003c7bc46fd9bee15ec79884390926132c37e8d7b26fa3cfca008891237223b48be86b5246e3d1237ecf31099610e42bd940118ce224409b900f123223b48cc93790dfa2e42493c4ed08d63c6c798849f1e4e3c1c08f81071e724e946fb44ed924e3cc472d80c7022201f42358f1b2192224444b91b9202244744958c9b1e7e13b430a8b291e7113b672d807d0222031c86488912022225c88e91b91256326c79f84ed093a294c55d861d0269326ea73860f29ea124c0c98d7b2b8a3c9a276ce5b022211ac78d84ed1e72130479890c91122225c807911d124e326c79f860f26be37dc2c581290a2e117c06380111eea064a64dcf311cb613b479c846b1e362ca688995311e4d249e2448e5b08d63c6c9cc849f1e4d13b672d807d018e3cc430a858126763c9c09b907309da35ea490d15719251ef69a384bd29751b0624a939888d711ac6bd802b21563ce476086c11bee0204083804f11224044807887f296e3cfc09b85850c42476c7938799891e4e02360cec108d635ec8558f39024e1b04281862b279a13148fa8f310932134470391b900a22e6c128940915d51b068558f391d82049c2358d7b0c563cc403c8499089a13444878e068c67011caf7888888d73cc48558f391652396c2358f3f099a436426284990c5610dc31984b509d2138caf78f451e4e246c495945928061d4437e85cd124e23b444d87988c673cc48558f391652396c2358f3f21b21b5424c8437193e326c64e8ca115ee37dc083857f2576460484c88910a0e14348079543231e18cc3de89210e561b0257bc4c50c56162cadb93cd003e023428c8caa88d743642628f31093218ac2c284e7219a2bdc2908f272bde00c4265891b08d52ca60bf8ec095ef11049778533097e1b1c9ec4ae995d2026457b4ae995d2026c59448e7867a07b447353819966013a9bfd5d117114d9624d9366a35715d426d91aa9d833b0479c90aba1564d2a760ce5b0222465c8558f2721324c9c281802b1af64d9479f8ec1098a43629b2c04f237224aca738f30a157125c79850578a32481a7a1c6c92a492e7e21f84c127ea16fc31d96be972b007407d4b9186a225cc7a2438d9e861cdc7984389803241bc8854385870a0e241ca838f17650e261c28b9f07262e421c2c389071a0e145ca4bef8f1e147c3b390568fd3) (q (ReplayFast.packedGroup 6 0x44b4721816d1a86017c2688e3e9ba3047c620857b2802400c44888970c12403c81d8e432332169c1a88503049a00740e9967e9167094412a8259162231fc36482ad20ba4ef4a159565025e22cc0ff8dd1074a374a6eace79119a3a5a6e9c2ad00fa0af45284dd1842647741e648b384a2095412c8b1118fe50ac6e58beb2aca0bcc9de83510e8a3a1c7379199010214244594c7f9c72398c1568c7f1cba337403f4dcf8f1a0bfa63fc6c920ba07340128c7f040a0cf4a474dcd8c3e41626e5c6c909864ef40e68665004a4faa2f7c5ef02ed37264bb946097d72fac6e74dc7861a0aaa6e2c03d0d0e120a5f5cbeb0e8a371a699d6ed28c130ce3229292984300aca3090bf2055307e24c91ec97d7373c5f587371ba92faeb248dcd1b9e2fac028872b1bae138444a90ad1122404444c88cf0882308460f86c318661a046e48dcb09864cf46e28f7d0456000c01581e11a66191414d87330dde4b14888871b0fa23744ab285f52932374a6e4cdcf093a2fac028872b1bae2254488961b098a23346e84beb9b9e5a3cb248dcd1b9e12742708dc91ba2559402791b912561d0465f8dd917d6374ab24cdcf0e563c1c43d8dd72aca37266e493f31b893726131825f1baa3724b20c6c32a9158b624680d6ac5700c49d18048ac374a3c22796651b89577e885961d235930ce8e48719186634caae8d3f31d3d57063f9876c963f022458f55af948e0afc5284d8b87c221a41d2842e8b6f16dc6c555a7868e422aac5c3e7234d486e1f7921aaabf0fbcac5554d8ef20e1c17b55438b1e17e2a5fc787297d4d063c38341060102fe05f9340aa4b2a9c66454fd885234a2a7cc6ef04ee19baa58caa71a1152ae0ab9004a93315d43039002a907404c62f51258fa2449206cc0d91911513e41190e58c464392957c10102722912440d2af2069036606c8aa71a1222043908d00a88b047c95a54438ab2154c43b541381f604ba9fbc28f05dd4f66a0e8bf717b93226a228c88a79f0634670497d92fa01429e4d3bd21b14ea65538c2c9913063464453a794fe29f434a8a7a955b2a941b78aac99431984650538f8c26185c7374e5595a62b5441d8ad6967f04047174b199caa2c643588b3e9cab1abc3568b0e998339546608e52a71b044473a50a1873e4642228d0a108a14e26221843f095a171428f537d8f9e44d299dca4f295d4c061f182cb086522b6456866ea4fb0f9c41951b187ce21842194f0b8f9240b2782c11f1f293c06b2d96569dff041c7154e4b89be12825a8c7371e69264686c8f168e030c8c4c8459d8b3a1c021edc4ad09761bda1acc3db06b11c16383870516a126de4db80229ad7297c530883b14b92c5658a86a116312d363528b4c9a5b29743508a5a9983182c3038e50959f296452285d714c11686738860f1f15167607e85a10b3929ae08e8d8294cf12ac25785fe8bbb17745678a6b0ba6299a65dcaeb0bbe183403f4acf8baa175c5674c7d85160744a41824e98f700f427095a6969f072c1004a89823a047cb4a4a69823e3d2a527c4b12cd50dfe5248a4f06fe297a1beca69155a0df454a4a69872a0e0454448fb91f601fa2eecad7159617745344b4b84d244ca5a4c79f0f4221b25a3cb4723621c2a5a3c7db0fb23e5a592c43f0cd12c5e34e8b74960b2c143578699162d2c1658c869d169d2c061f28b0102e50cfe19f80d0957b19143508abc96071ca43a08fd0960333040794ac78042093a55ec9cf0d4a287a2d0c5a10b3e2b1a52ac2650fbe2c92465c8cb14aa2d1c2ee8b4a94ab175c2ea8b4891972c0c58085d316090a4e01b829300d11c062ce8a590b3629522ceca5f1592167456a46df8e7e1c9c7c8469795821a8455e421b84260194a09409384363bfc04985df0d2e392c3808f0500fe13349d28de708d615fc0838d6b0dbe3c0475f927c8e03024c2ef811f0e023c04269807f0c0e49f2380c07f0126177c2ba86df1ad6136c47f46df8d2e392c4659073026e055c6338de68437086c782807f09324a1c04985df04363c1403f84992171086e04985df0d2e392c46586df1e02086c6b59073026e055c65d421b843658ac385421b8dbe3c0403f86971c96131410d8de70b16049c97792eb1e161cbc575421b812611ac2ef409380fe024c6b584d100561a5c725862504363bfc36f84991e021c047828967026e47b402d421b84363c048898f0509be1a5c72586250a66505c6f3810b093e01fc465849d0266294a10dc07f26021a5c72586250b0a22bc07e8f0681271a5c725862511961a5c7258d2d1e021b7c77f807f18fa31ec10d809309824c06782902f823e3c1a10dd3af2a36086c273937702c634b4817823924fe0a9ca2783f10d1e17f42a885b0a05f412481791698b6241c45c3502f868e0d340e04cbb9bce2bde2bf8c66915b537422f46978d2e3c04a98807e8d2f22b478288cb00fe1a5c77f91130bbe183c063933b026e05048398d6a8d2f01fc24c8696915b01fc57b88ad1dfd2bde2cc817f023204d44658f07093a3c0424f8a5291972bdc782807f00f2232c02791b9125640bc77f916926c232ec2ef516980fe232c7838f00a05f01fc465804f237224ac03c807d15ee3c1436f84991e0232fc2ef95c12601232e57b88ca9ccf1f5c8964e5b82da4442380cd6b09a200ac284870096f31954115902e95ef31f463d807f00fa) (ReplayFast.packedGroup 6 0x2596367910b2c3a25920bcd42902f1422682c905e9c5b084caaf4e0582c606f26f7c1d1046d37a66e894229a53145cb104ca58c5a53225fecad515a621345594adf906e21c2553c4211a51271e5fe8adf154e04440838beb023a03f4afb807f0c56329440495d70a06145c7048def138e126ca3449c7986230b41288de9138d37be31588092bae01cc6f782792ab651cc87c4ca58c5630c46168e23194a01cc20e828921f206fcb018e09019e477c4ac84b50e0132967118ded21b2382428b8e2c97fb2b7c5538111020e2fac08e80fd00fe2ff46f68e051c463294716cc292111381631588092bae32962818517194a38225fec62b186230b402b841d1bde381471184c5101209e485d8de72bae556c3aa830128e62ff2702c2891c12145c61487351c4d37be3158c31185a09d46f48e230512382426080250a2e379c32f89749bd3131440492c32a3e17126f3cff12ad614443fa4de584fe351e137910c9a8319440f34cef8d9233ba69ec7a50f4611fa61ed4ff2a3d30d68d7901320552b7e08f94d3154f2b7c5538a89186a047c083811117d603f461e8e0b093209e420e872b0e8238b471780bb2cda34f432295f1089d30f613c84c30e561d047168d131c5d30d6083811f154e1d146f74adf954e047c39b8efe954f04440838beb023a03f45538adf1bf2126461e870b0e8230d457584cd1b9a177a61ed6e50e7e379a61ac7370e561d043858e0515d631d43fe82512d212b7e31585170b861cdc3a092bb0e152a9e088810717d603f456f849d23be145c2c285870b1230a4b108aa71012145c61a87371c6238dc266860d216d30d62608c350e76098c61e89071bc930d61288809186a38dc3fa872f0e8e074c71a91191be5234612a88d095bf127456f8111020e2fac07e8d411a8e1d146f44d479012131431585c5097a24da6a1c92b04a25a1a6a0c111020e2fac3158adf020e04445f58d4301fa351c6a090a18e6e37ca6a0c10704ba38346a093eb270a0264158943c9a8f350c03c80512372592469b89611a81350e86c8de90e7e383256fc111020e2fac1358ade995b51dc02d4adfac8e127420e8adf195a035c3958e34995b38343928e0e95bf2b7c04a87371c192b7e14d8ade97fb42f40de4bfb86220c340bd49e786920d2c2b749d98dca1b9c25f49d590124cea4e3cded04aa37824dec7ff04e64f8a28ed373124d0f6e2c99422876f10fc6a49657076e19146568d4511664c121dbc3b71aa60f6c5fd851d1a8626f46a389c713aa10ac19d82f513cd26f61db89bd2cce35124dec3b71aa614746a18bfb07b612e400f825713b20ed41d089bd01f2041c5f5451d97fa09bc28e4bfd995a005401083db17fa271c2154cad876e599a5fec33b0686080a4e3c3db097600844e34bfb887e35241db864f1aa5271e1f083e3049d14761ed84bb004200548508204876f10fc6a484411a9612344e3864507b610fc6a484bb095a2ff45fd86f30dde0edcb32843104ee14724e3cd4d138e2ff45fd96650e82355a4e3c43f1a92113c48b889b097612b496c86f487b70f6c6a64909ac261bd21edc7451a8a0f6cb33826d23c5147632a8d4287b710fc6a484411a960f6c28e848d087e24246a4451d87b6271c6a9843f1a9211046a584450cd21e44a8c82210a39271e4e38d570e8235324e3c4ad17fa2fecb3293e31aaa1cac6a643db938e4e6cb3e84bb095a008400a83db04ee32b410243db97f62ff41ed966b1a8d59f69cd8bfb17fa0f6c6a3967d04ee59ae6a2966b07f6355ab3ec4ad08864b721edd61304f60f6ab35cbfd17f6599413883daa73710fc6a484411a96354cb33939b1a89599e21f8d492cae02524e3c9c71aa62754b30c07d132d275621f8d492cae035a4e3c9c713aa59844598d44acc3271c01091190882352c2229660938f271c1368d44938f599c4e35661acc23552b33cbfd17f659943a18d56938f09cc21f8d490882352c4e390251a8559963f587f72269271e6a3843f1a9212ec25689fb0dde19140f881f7138e2774358839323015986344867913ed596e42489f8acaf10fc6a48441091a352ab09c7f3100a44d2a0ac49925c1244e0e8829d29d922ae040857b0a124a1c4868913201e22ac81d9414a6b712749ad52778d924d146e54ba386360c3411c498584a249da31ec6f50de61f44322863c926f2024a5786ef12130944b09474d84ee0b5a3a5cba3176a0e0c5e347498e9a25b43cb87490e96242440d474d930a24dc40d874d0a51594e03995b702ae005c03454d18b0a5342b26c917111e2434808964cac931344703492f8c0e15d4497550784a2541ab0dc0f5151153aea7482dc9ecf140c7b3524384da490c819548f854a4c2a9f5c02b09a21264a755293a38e1bd28eec86110610d663dc8358a0b3084c6e382389cbb411c1664dd98492092c0e98363245922ce12e88b31baf1d147454dd18da60d8c8c848b384b209544598dd10cca37626e8cdd11bae37663a28e3e9baf1d14364864500fe4d145f581071ba7126c8c04dd18e8a39ba63fc66d208e53b2620c4fb284522ce12886f104a2095412c8b111166390463f8bf90d921f443f988050ffe392462093db1ba22faa620c8b304aa094412c8b1118fe39043ff8e4917f21fcc62088050fa21b2408f8dd117d60d84126801d03a657f409b827f009e224444b90112076)))) (q (q (ReplayFast.packedGroup 6 0x12fc19584f526963e3426f84e709ca047c7bf8d8f1f2219e459444f586561b9437387890cca057420581fb03ea1ba432285750a061f4431e860909ea1ffc03f81210d5b3dec2d344f59f2613d408f940e8c7b2dd45da8be90d5e2f942ae956b15fa2f1c3a58097108e01fc31e87ff1f250cae37387890cca0d340ae851f0ed61d8c27b840b03ea003c32e86e9065611f4a3596bf15464ffc4718a830d621ab45ad8b83170a1c1c5b04a838d621ab45ac8b8b2ad61d3403c8a8296b3174c5c08b5916be1c1eab5870705621d3479748e389363e32195c48528d50bde471869d174a2ee45f88bcb05760cac17b48e396ae2d945b6969516fe0ca417bc85707060f5c47182f68fe32f7c34e8b7282bb05742b3c6451a5d05761a681f5001e19943c48cc9199a047c2b3815d28d620747c68bab28461fac3f84bab801e00442978501096a12023f8c5750fa23e4c30490028acf159cab585711632069c09a45678ffe0ee4ad38b1882bb19946668cc9002a1b94373815d00fe1ffc3f994230fe215a4a33856682bb19946668cc9069a07ec00a80110cba1b9437386e90f120db43a58bab28461fac3e28f9302ba4e3c30481331f1a056cafe4bab86da333466487f11753140425a91e48fe3148427d852f097e3dfc26494030b574aa448d447d8f46005432e86e50dce1c7425f93fd0b1a508a239c58f28450d3633286e708e616ac0fa834d0b6211f4a3587a30dca1fc49618b192dd2271a3f8c0150b7616ccaaf856688fb1b9c23985ab03ea0d342d887a30fe2005432e86e50dd21e245fc8ba1097e421496185710ace02d423e868d061e03440d285af8b5e29da5d3d085265920565fc8ba08b734ffc82f447597562ea44208ba6869b16ac23a84730fe21ff40fa80150026004432e86650dca1b9c37487890f3e41b4185830f069a2e84a1190850ad212fc996852f0d1a51ac27585b7223201e22dbcabf0d3a29da2dac501284516be3578ac08b5716e400a86e50b6e202400980110dd216ac2f88815238d16ae40480130dca1ba48e38475002218ac37486e50b5616e482e80f907d203d42da85af02f602f428045af8b7216ac3f886e50dd25ba407c80f5284641741f4832502f511d623980150dca1b9c3748475097e16dc5fc85af0cba1e246208ba117c31e7c2b3447588e61fc40fa865d0dd213a427188a717f211d484288a58f3e16c223ac4e909c6229c332847328d6139c25a87f10ffa07d400886e70b621e7c8369423061e14042a485c117c203f4a6186a908ea3e247838f928d533e347838f8288eb1ca43068f9088e7005432e86650dca1b9c374878917f211cc76184bf1742555c250447380221ba437386e50cca00545fc8e4b101207d4009865d0d5211cc2c591c688e7229424487f10ffa202425f8f0b099201e4250807708ea11cc925967d210a301c64c889f1e7e337c935c72919b5301e5828c06a49717040d2856a914b18ac03b46a98dd21b9c372866517f21fc43fe880903ea004493584b520be3c2c35485b50c56151c280942306260c7c191842f05be0aaa354c6e70dca199493584b51e16197482f93ff0992004432287890dd22fe472584890fe21ff440481f500261aa4a1190852586140407e85210a5e22948c08f890e523e1a452c27f2806246c48f890f114a113c8af8d990e52365a354c313063e0c8c155824d05be10bc92586a9160b047458253dd90822b4a935c7890dd21b9c3728665002a2fe4007865d097e31045d0954b09412eae422885317553b0e27184a09c971fc432e87890f3e1564a118ba1150b153428042b594da0ad4542440b8dd22fe420581f5002a197433286e50dce1ba43c48e4b1d863c2c25a93dd20de49aa9eec7a10ffe4792785c88b09413b0e3df87a100225bb441793dd106e4a143ff87fd2bfa5a3c0998a891609392e3d08f0b1c9612fa205c6e917f21b9c76187bf0f4207d432e86e50f12102ca114ec38f7e197437286e70dd21e24b64882d10462fe476156c98dca1b9c0fa865d0f125b242d896ed90b241b41869060ad931e8400a875f0e3a3c2c25f440b8f7e5b24205882f106e5a3c2d856c9802a5afcb6487ff0ffa21642d8870f097e164c09996cb95122c62b64c7bf1d860c6c186868d20da16c2b5fc00f09c2120427d92ee9d874f8400a87a110623c2c761569596ae0af45b64c418f4a1f0c62056918a3a130c230474dac621d344094be197c241c45f1568f86362094345567f85323002b29c28f2ca50a8e15186cf049e09241ae827ca46f48dc8644e2d869238b2b3ec5bb247126064278980acd706c489756678f8a204ab2bc7830cd1375e6eb8e56ac930444aa950918b22139c848562187ca0f8c037484b8ee2212c3cb55d78e8a024a7a9cf5301250ec61d8907caad7219cad349818b361f9a2dec9810b79557e23e84be9fff1ba47ff555b8c5e257aa8fc1a7225d0ebe19d83af0855170e28b85c2a99306ac0cf88ca8217042c78f493d965a121a295c7852b4d0c263ce8309127a14aaa3bc6090c0e389a956d2ad00e151ce04e809913494fae00e910aa7371d4cad34981930225c45a1538586760ebc21653738f460874193533b8e2a087438d52478986491a5f1cb750d3a2f8a96cc4c308bd4436598868d088a008a87cc7fd098a09dcb6386f52ab2198c97e8511173142f69f992c721b1) (q (ReplayFast.packedGroup 6 0x423c50286931b912dfe21f844112ca238c02b8a690936128404a84bb09663ec496b8ee904ee1a7ca30922b110e573c7ec469f8042005411095190402257c3228a07089e1a7cb0b4b5f800e077a5acc48b27012596471805700f2259257ecb3d1f61238e534844111c62bf41c68b591dbe4b3412a8899112a126c46790ad28d2089c7358cb10006026c0ef4b5995fa0e344718b590e8a3ba25acca6915fa40941c64afd91c629a44b2844100e636946b480312595238e534896515fa36bc03990bd11c60e3257ec965167a01cc9f98afc967b1d141c64a69887e2cf4534838c967b10fc7c9896500e6366459e8b591da52d6ea5d917d1f4d2d66220843f1f12124c25d84b30e5608acb158fa6967b10fc7c9872b15d34fcc7d34965887e25947c98ae92ab92c6632a8efa95fb1cac6e14909897612b413c890895d310fc220849b09263e22541d4631a6129ae21f844128d65572534c7451f25259621f849b2ab9254e3a288e38e5a3f62455d4e11f851fc61168c208f870424455477fa15a46223b2d34724b51d363c486688e3b096490a805085e3001c001900f20220bc2354c4c3194118f639d872f1e8117c6260851712a5159e2c5890a89eb0a444b2447d8d920d841398b9504990f6e09283da8817007c07a83a901f50f6e0ab8c96869b0d84139940685e304e4a5b415d85e20234a1140758dce19940ae80751d8611f43ff86e909422fe4aab91e480eb17c423e87ff02ba12241a681f50cca1ba41ed9649026a01d403b8a4705be1abc4338a5c80eb59240278895215a01d431e85671ada51d472643db8be213d423e87ff02ba12241a681f5002a199437286e70dd2102c9d5863d0246159c02780d91ada3204448889500564044856804701860f6c25f84c919310f6e23e87eb28461ffc1a681fb07b613e409994408817102c03c463d94d235f4049822d2569102e23e87eb0ffe057420580110dce0ab421480d90c5e584443a94230ab215345d445f189ea56a40ae44f588fa1ffc0ae834d0cca1b9c27a8ccf19a217c476191e48be30d34332847d0ffe13d47a5811d0fd607d437487891b2200ac2f8807700f210a43a68f8b04fe013c80989628be33d2c2b38f1305be4eac43381350bcf416c52e4567845a096453644f582ba122432291810c8a0574244844f121a404437486e50cca0d345fc847d0ffe005437389c7023a32bc1ed84bf20ba1324761827f22be29aa23ec34d0cca1f4423e84f50ace3e4c31e8f9a8acf11f4332834d0fa21d047c68f8b0c12159a1edc7c307b513d60ae84890c8a0d34227891711362434808847d0dd2199425081f50dca1b9c27a85f112fe3f348c086a90bcd17c6244844f1a5e245c44d848917361d14395952d0e82245c44d804f01fa3f941c68dd515d602ec20e95f11b6d13d60ae84890c8a460408f815d091219148c0834d089e2444496890d20221ba43328bf9094207d437286e70be21aa439584ef0e8213347f284f51fbd1aa608e8111138e01fc7438ec5214610747e3964b1b4d17c61a685b91f9a179e3a18f288b731d143a0838c88fb057400786650dd22fe423e84a109be566a0aec34d03ea0054007865d0dca1b9c0ae85b90d5217c4185831720da16c438e9071097e179c24045f18be21fcc0fa815d0b721dfc008942308fa16c42aa932c8be307d41a6815d0b721aa43bf80150022197433286e70f12203c3b293fd0f8a11f426f85f12bfa51ac5448133167a1a7458746a98ffe189c43281352c922c622dcc5b90d520574302834d0cca1f4424d85668b731aa40ae8605069a19943e885b90acf3e2c2b38f8c8b7305740fd81f50dd219148c08bf901fa16e42d885550ac62ba43f845b98b72417a452d33b20e21c52354c6650fa2191435488a51a5e238a452c7890dd207d40ae849d114a1b540c6886910ca16c42dc82d70c5e01f22dcc65d27fe08742dc907091c71d0431ec63d1f41229653b87410e8a1abc56088652ad60b7c1c646a982ba18141a68665093a1aa47ca84cd147e04747a587ff0e0f1d047cd46a9893a1b540c6815d0c0a0d34322844f121a245c4888919111e24b49c38751099a3f742dc8fb28acf15d408f900285ef14242ba917882bb1b540ae818d0e0e16e427a82f7069a19942b3849d0d521e9e30384cd12d11aa678286a88eff1e8c45245b98dca1b9c44594650b711d2e24e938689eb102c372847d09e91c1e0ae82f7001e19943e886450e5634bc817811f1f0e526440e8f9e8c7b047ca4c42f782ba0d34332864505ee12743a0872b1f323f948c087ff023a3dba195c72b1f6d0bde36a815d031a0d3420581fb03ea197433281d50dca1ba43c4864505ee1e8c2dc868d043a417a17bc7d10b621c5438b87a72ad6132427084e904fe12745f182f706563e046c8943d1e0e457c04b80990efe227a195c44f121a245c8088919111e4e1c8af8d9c82bb0d3420586650dca19140ae832b0c7a1c5438b84c909c213a413f946b1b4e3e2c227909f22bd18f6195815d069a199432286750f4633dc7c5847d0936113c7e3890d123216e47d484d324c916e637286e72d7e222c3e19422865705741a6865d0cca0cac7e585b9069a003c67c8cf7090a1ca42978fcd0fd6508a195c6451f163f2c7d4946b065513d6272871486574964227415d869a005433286e50dce1e240ae851f09f2) (ReplayFast.packedGroup 6 0x8400f8441235a41bc1f6829122724b4c4d784a10d3d27a64278a1a935f26bc3ed87d9091e3ed24d7c49900fd265e0d6899691c7238c4248208873f0f8419d839f0859238e10483b713f227a4471483d841226bc41e49e9836e267a4e8c4bb09720c7c1f0937c907b210441e8a2a935f205c10489d11432155450789fb144227a42b1809b135d27ee17589fa944320f41044a0f907a283a50cc83d108a28624fdc79f097612e43c391350f9e0e7ca5f49d1876e27ec10443b7876e301c2208a21295241d44e8869d144d2886603823d04122884629855f141211242aa8a0e9447282c51184491421236e21f844128d522ee45d88da98b70fcc7bb4a158892285204ec9e5013a28324d5d47313c6025c4d549fb907a27ea580c78116021efa629c85110ae28620d9c1b3132d102e20582089883111421f8c5a9843111421f96569633008400a8b1904090ede1db82088f0b1e1428f4671888a10fc3c18670964b11145924c0790a208225fcc4b90f0a4e225f8c84f13750f8e1f1963297d3008488c4abd957a2f9639d87231f212af67c7872f1f4508f6104823d087e2f8a541cabd15052f8e39a87411f1d2f7e1cf824c877b0ef4b044bcb87e641825e3d3bd0f8a41e25dcc06d033e01c25dad41120bd2ea6187904e943b28943508a1c847b082411e843f0e861d047884ba5831a33223dfc7a10f7e44d25cac3292a992e2e1cf93bc970b10fc22084a090871e0c337423d855a03642568209047a09b48f18b85108612cc8f24b85887e49aa58cd4a903f908f611e84b30976518c2568445087e11044af8b0116320c3c1a587ad0d1a44d45c287150f7e53e25c2c4ad088a10fc22195190cde4b7258cc4bb095a41b484587830ddd2c061858757211528a650389f78d5e272211ec44110860ab406c84b30976518c11e8a2913ee2292514c4ad25c508f610484bb095a1bd420582d1047927de25d84ad088a12cc8da87bf20fd210e10484bb087e12cc58c884328c6336a421c43f088233143d0879f064a1e8c25c84b3003e19e45128a291076210c40c8a2713ee335420e83a50772441cb608b0096330ab406c8908942f4b6c80a49cba71e3e2c30c8e70934312ec25c834718a610ba471c8e3142e212450c48e3909e214c515469f9402213c504440b876e596c4fd43b790aa2144515423d933e21244d04209887e2e1434f838d09360edc10484bb095a102c3798645047a113a205c69f071a126c20583b70412272c11695db16323fb48878dc08d3f102c1db869f11c63f5ca988ea091c70ab406c849b04120edc25d84ad0de61914227890d1232537c10491e3095a12cc471890923c9102e20596db087e2e1634f8e790d820eda455c1412661102e36a8b85093653841c643b7887e11047c4849b076e3f0c45580d707190ede220843f1f12126c34f8e8519ea33cc10484bb095a111425983b72c2646d45758fb9022e4efc8c090d31f610ede2208209095a4f8c7e2872b1f6108261048b95232e2e2a104cb8b088208247dc8509172a11041048fb902322e941288051112e40ec1db88f91f7e102c70e857b177a18547d8440b82da102a104cba9076e1114221844119e633d43fa8b9504a20144448900f097612e425684b3176a171430e8fbf26be38741049084976b2e545d48503076e11041288051112a22a40948ff31c392ea61db8445088611046798cf50fea2e5412880511122403c256801f26da38749af96ad1f7d2e965c583b704a212e42568445088611045d28cf319ea36947d884d117523ee43fa8bb5216e181484b4bb588822e947d8849717152ea62208ba51b4a3ec45ca8251171601448dc892b092e53325d2cba504a22e2c028889512220edc13995091b812e965ca82511716014444a8911112240441db933f26e204dc20582732a1238da205c4b908152e5634f84411d0a09445c58051112a24445ca95091d412e5613983b697170edc1398b85887e3e9439b8f929707404448c911a939f1a6434e89ce97034e5c59ed1bb2041259635894c0876f2bac128869f087e11045c08027167a0edc5c1838d12ca3e246d28117171652848c080d70c8a2e125c5c441087e2d6e24b8f8892cb2e0459e8251076e2e0c1c68aeb087e25946cc811700aa22448dc8491087e12ec2598b5a92cb09441db848b0d3e009c25d84450966045ca068bb716b246046db8c1d2a550ede34f843f08823a1473c8965076e32cc0284b3d970209445c580511122246459e869f08823a1425d84b32d823a8c5ca937897172e0434f8aeb022e2e2c1c6843107f259825c5c25100aa224448c84bb087e12cc2208b8b1f1247fc9bc8fa7172b19d48e44b8b80aa2254488849b089e035c3228055237224ac44b903b097612b42208b8b0c2a5034a9991f71f852e2e34f8027232e2e1625d84450966110467a8fc3258a3ee25c1caeb0d3e0ab41fc843100f6265a5c0c43f1f2611047d8869f232e3a3a5bfcfcd254e3f4a58cc4411f8612ec2598d3318423fb24e5c43f086a0e3411a822d1396193c58c4a8393961abc50f4a69826e46724b2c69f087e1104742848b1cf1238e25d84b315051a7e53484bb0882238c4b2849b16fe134434f802b25ae47b49028ede8d3f2dfc21f844112ca238c02b8a690936128404a8b8110f6094434f91e2970310fc22088e314d2126c25084451392))) (q (ReplayFast.packedGroup 6 0x7c4398a0b07ae027415f82b7057a27244ed89d701f20ebc11f88e70e2a27b44f0821b0f760dc419489c11036061c853409d8b76280400d89f110ae082400f887310ea1e0450583d72c22111422180d92cca1fbc3b687b30f8a27b44aa89e1013a280c06a840706e203d206ac18f28f626a204ec7811649007e00d85bb140227c442b8209097612b42228443003e282443b809d01aa1b5437789a30f062724831833113da0dd42018903126626043f389fd0b320b0a06ac01b0b7628044f888570412007c43b8445087e595c50180d501eb1a944e440d581f21a4c502409d803e027400d85bb140227c442b820910ee584425684bb088a110c15682bf056e27244ed89a307e21bbc86c8f75103e435204ec01b0b7628044f88857041221dc50484ad0976036415f89c91346280c37786dd1a01007e00f801b13e216ec50088570412216448087be803f16ec500801b13e2215c1048859140e036415f83b6803716ec5008a6b0042005400d801f013a03d41ac83e710ba08240d882ed061603644f68433085a1d1c0cf81ab17fe30b44e080d5136d0ede4e189c886b3027450585bb14022114104886706b228a21d7c44508821bec3818ff714090d66422820910ce273207ac0f514d506c642e87bf04121e044298a06813b29ac04e80f585960eda04ec86501ea276c504809d10c2281c22084451ff21a6450240f59356282404e886510c2281c3b883e7107229ac0d8966b13521e5c4b688f501ea10ac1878343075e102a07aca6b0972008400a801b003e067c0d589c1136e03d41ac91ad13d90ebe222844308820c44187853d10461a420d8ca09013a21944308a070ee216ec25683e71072280425d836d084206c44d48797075e25bc37a89d712661b846eb82b11e5a18543f341b1941202744328861036126ae504809d10ca21842dd89ab036306c451443b7876e29aa4d5ca09013a21842b743af8042005400d801f075e0ed44f08097136d06c653582d3036201f2432c865135627224d9c9b914092196504809d0b7621b407c89a3136628121b8c36f06e2278447389d68b7716ec43289cd940e270e22284410d32423c50248658b760d2c4e18a0910ca41b24e1c5bb01f228143e889a313671a4c50145bb939227dc50385bb1412027442f89ab93721a7450245bb93ee281c53584bb004221941048b011416211c4f881b7068e4c046c5824e8313008400a801b003e155c4d481890b7626da480c44508821d5c3c489ab1365101e03f8901080d25561b7895500fe240638589010e4a4fa24ddc313063e10aa2ddc43f088616ec28f49b3888a110c4d98a830f4626e43c490689373111422089b10d1106d60da901a936b246493249b3939e27343578a248817102c4e789cc936312ec00a801b0966007c220933b221a1c524d5d08f135526be1e8920b06ad1fa61e887e8935b1e7c3d0886e935728743498699143d269e1888af28f2f0ce43cb49a587d24ef23dcc2131a450d5e3dc83d106ea0d5a4d1c4bb095a111421f89a30f0607c437a866888070f441ba84029347111421f884288171abc205456392f6158a178c10105e10d36364834c8c7b1d1c31e49a1825632924cfc2792965267630f94d093370e2c5d74999908e2fda4cbc25d01b10e0613d927686b30e041ac496784e2372a484c3472361238e30e896684370b2410d483d8f0255aa3c3c4e11b8902763e8809c8f0b13848ba46ffac22582a34fc4d71eb119c62578d248afb097c90f40618dfe01822b1c025272914ae2628e0088b313642be442f823655a21f2c78f08b10dee129944883671bfc9e940f9888a1104847409d841221240d98209107a03e41bd83e7013a0f94219830f0686102e2228441139e1a3451243e581f2267c1f281b3076f12ec01083b687cb03e40d983e50596267a1f2c0f90366082441e837b07ce02742198441088a3fe45128343139d0ede168824886f7212451640f981f215540d983470f3e027441e823d06f62684217831507ce44d43c1855f14450dee07c855f01f215540d9883d06f627ec50889eb0ac6026c4d8437b813a06cc07c834723621e7c11e82ad01b224242aa83b718420dea1dbc09d03660d1c07c801b09664c0403b80712736316a1bdc99d133211244cd40f9836614ac104837b0d3e02740d98347107a27a48d8879f07ce10bc15680d9121212e425685bf076e19c413a8b190f0612e42228443003e418c1d880f92aca2fc21dbc23d0412213c50a8a0c86f715942ac820906f6257c42789e486f708244278a0d013626b20d9c3b704120dec20583b7036627741db855513e6158c04d89a687c305245f541b392be102a04ec3b7013a08240d9837b909e27d20d9c3b7013a265c04e83b711c615540d989b513e602644d3409d91c602740d78555036a257c1bd89a5136602644f1437b935626e404d89a2813b238c41e84b9088612cc220809d063a0c541f383e507c227442078a1b13de270c2ff87870a7a27ac509837b1ed50b0e21f84430f09027616188e3068e10b425d8021135e09341d184bb00422f7c10488e317f202724d7c2c311c60d1c21683b5270a2fe4104809d909e02744dd42c3935e082441e89e90822238c1a380150036007c16191dd106a27e463e906a93f312e4259815f29b50b0e25d8be905862b1c4d7c209107a27a420e823d087e) (q (ReplayFast.packedGroup 6 0x5491449ab802a5aba2f4c0150bd126a600a911e8d4f005435349a3802a3d824c0c015222d25de00a932a92df005486e496d802a4ff24b1c01523a1255600a929a92670054814491f802a40ca482c0151ff512fe00a84be80470054011490386ba0a841254443802a1bdc9fe84429203005413989bd0d8613a439982a50eea460ca76836303a62cc43b6871f0b1a0b0a47acb310e31236e40488da91cf3d3c74b48db8996236c1289469216e310c28186052d85236eb43892b2d0a1814b2f48d584fe50e2455c15d01f5220e48d890f089d0c6600a831890d327148cc45c1aaee51bc3f690850b81219e39b8e74903721fc494469f8d861a7a3f3c72b1cb11e5ea8995148b7b19d48e545bb8d924a4a013c737004d12b600a84ad265646b225dc7a32c45009e3cb85bd097600c42658493004e16ec3f38c5910364cdc9658f0710f63a7c8568e7501fa094412f892d0982446438584ef03a618146f347e78b761e5c2de84bb0fce1b0caa48b3904a2097c63a86468fcf5aa43f3485f8c962cc4b4d47e78fce21ea40dc03109265b0403b8d5322fa46e40288b8f04a21c2c3978b831d42221c20f928100911f9e12f96471cd116ee2de84bb0b7621a47838e9f2d16277c78045bb8f2e16f425d84cb092616ec361881b00ee217c99b822b10f6221cb1584570f761d0412889190fce1394a8584ef28061c4c2ea82db10ba3a7242fc49310be3c1c2618d4f0e82267c6ab481b8b7616f425d864b10ce2cc461b45bb8f2e12ec441881b2d5216ec265849304563c1c22b80fd021e554409b8c9717d5220e25d87970b7616f43958f07021e554426a8bea90d33a4c24996c11aa64aa48be48678c9619d49bc92ff123521962ea940290bf352466b933690375aa46aa47b38e5657423cbc7b30b7a4fcc3cb47bb925224b448c90ad0e951e5e3dd85bd0f661e5c2b1872b18b91ece3cb85bd09761ecc3958e4710f6094478384c30d861d047248c75133e39040918e388fcf00c4808891912c656ac9bc47978b7a1e5c25d803109261f9c34e869312ee01223f3c03109264de448d891f121e223c6f147e3904622923f0cd8125591e5e3cb8e3a8f771cac3dd47bf897a45723ddc7371d3d1ece39b8e448f2f1cac9f98e768e8f161c28a8f028b7b16f43a3478f8b0a4f123bcc38d0c52102a3b8d0ad1ef916f62de84bb0e8a21ec395874104a239643a6cc7507191d1e3a287038e6e395a2dec4bb205e394c459887a8b775aa474a455da2da2faa25dc4bb0e0639f42ae8e3d045612742dd85bd0d86552472f825f171e42c444c8003119e568a381c0150aba38f4115849d0b7616f462480270e6e3a0466e8e6d09861c0c6a5829b09d21ccc36e937b04a2014485891b9005224ac0388cbf0bea39fa381c49d0aba38f439b8e8119ba39b426185bb0d8608ac2de92b50e82048c742899f1cbd1b7600a84c324f64f8c14d84e90c961ccc28e93fd20e24b9c190830f0636164c0c44689a74232fa12dc12304b519ee09b816d24422faa2aec55d0b7919a63f592948ba715c4202856e8b7b1d1472745bb8e563a0a2aec72b11a912ee39b8e80897319b4b4d44b380ee2922256c4e51791111609283612aa9110e10081ff039e1e4c3b644418e224a2a21fc6c9049d0ba617382e910f1085610a907088570054921440b8ffa1314b2f8251212e310c25e8c32880f052426d9212880b1e3c8c643b78af643aa1d8c7371e75040e1fe810316690e3e24784991e390d661c9838f15290bf600a83ed063241ba10fc33d03e60bf210cc0150432087c011433190b24182185c5b1208e2e1a161c015234e361c419423d938e01520c4c177255903e6248869d0b9102761b081252a42093a010c387004100565c28014803f0464455401b8f4a2f8200ac8db013a0cc400d823d14d6111421f80f9003e18bc1d889a30cd219bc653801481f30b0c00d823d06620c2cb3287bf01f2062200fca0106620c2c1619135003e27f400d823d097212b421f8a09269e166c1ac43b1803608f442f81898312280a198c01b047a1eac04e41898d2626ca00fc01b047a236c00f87ab0f1e281c3508a02813b281c35783b6803f0cc41619135087e110c00f88db003608f441c843f0f6602742aa862f0c52155c5038e711f1626a40c48a090ee21e5c4b789330e6e1f820c4c01b047a21a40c489f0813b006c21f809d06b33e2c00d843f06b20b963958f98813b236c5008407003608f441c8445088611043f68a0906b20ec42ae85430d1226a44ff809d140a1e74055840b1416218483189f113da0ccc0c782e507a20dd420289050cf62322205c01b087e174c3818f9e8763236c50484b92712006c11e8839088a110c503887710da0ec483189e10b7a27b2203c331003610fc2208cc3226a3dfc1ac83af8e563e1a1b8c7371f090d6600d823d103e26c2198c01b087e1104662830b09223332185c01b097610fc25987a30f42518c5028a0b0e06336a161c01b087e549200ac4bb095a1bd400a421b84261c62104cfb50cf23f820d8c1b11e6a1cb47f041b18e721c8479b40f9888a10fc3a640f586160364156842a81ab0634635401b970a006a04ec4b9096620842fc40218ef22e5444187e2802b310421f8021002a027200dc8db003502760fe8434803f166428f401b803627c42dd8a0114d612ec25988570412) (ReplayFast.packedGroup 6 0x26426a5c7ed269d34662628d1895a314445dd461f89ca16143c7861f10021e948b849278b22249a34acabb0942453c332855915a21a545694bd184f62f42699d2fb0aa6453a4acc07321fa4014214862f2c2248041198958994348b4414954293ef13144fb4c81a68e221c8c4477f8efe22821c0c38124c531de3129416989304941b280f697d3508448d4a138d8e284a50bc6c52b4123c63ea88f092031b2448049e380322762480c27327b522ee973845c8f77130c361827312011e2698d922c886b1314361829104da4b8ca7693e318ea1e2459881d313c50dce261893282a30a1c45d8150841340bc104843506e61cac3dd8a1709221b0c2618f07023a3af44cf8b778e823bc250bc74509223ab23ddceef09233c1c23386c11892271a1b9c4350e8a3c1c06c80fd10f60944104849106e61cdc3a08eed18ee3bec26086290b8222bc3aa91c322311246104872b0e6e3be221ad02f099612443958209142e1d043dd84ef0c0a2fa421a8f0701fa21ec12884670d8204740138b771902107477887ff079a4d0443b4c8196ee3af25f4ced11dde102c77e4435942e1d1410484351d59285e783820908ce0dcc39b8ecf1dda2edc3198779aa62009a2c0c6f327c6198432d829125a62cc44f144358e82082424884cb0e8a1de4753437384121cdc5f442098e5612442658737031a1d1443d8f07266e094412f80fd1112221c85691b9123224b43a0926509de19d41b984350412160426186c30c962ddc9f1927b0cc2196c50b899f13c70a4484a89e32155285e36184c30922132c54489330bbe181c4328d828b031cac1b9820909221cdc265874510f6094412f8f0701fa4cdc44491b9215a24b43a0843509de1814443891924ca19d43858581142e500465f904313be13947184a1793be3bfa2c0c8af096a410a104c4910e6e132c3a2887b04a2097c78380fd266e22248dc90ad125a1d0421a84ef0c0a221c48c926508ce08242618c811942285c013858113c23f9250bc741205e285c6678db4994340bc7b74c818b8620246a542098e163fb43de8209277e500465f80271c6a58347f34435899613bc3028093071a10d43de8c810986344a640c4671e6a3284a008cbf004e37ccb068f3a8f7b20042e144359e821b2426194b286e712442659337215a24b42778605110e2464a0185210456499434986750e8222248dc8f0701fa21ec12f825100624b2c3a28737031a1cac23384a106e6320421a864b16ee34cc3618605297621943de84ab1aae3e825bbc6c318ea55245754435886a2ddc88c89e71bdd32067d18f511f4e1b244cf954928123e64a008e0e86e7094411a83731e32320478b838d14ee16c436189bd00fa01e43d784ab22060a9448189592559285e39b8fe11fca130c3648a17133e097c7b74d8780e64f54325900521fa361c3994d2580e634926c3c68d02ae3ad26abc99f0bbd353e4ef870a98cf04dc2bd8c66942f00cc24884cb00a222449c99011038a285a6a5c741257534ce4bf8d909a4b401487b93f921fa13a40ab801909e91ef627287bc90cb404448c886526e1333e1368cce8c6701cc07e8031091653dc4e3968502ae549c2c58605037612ac061863299eb04ac6f34cf3842a1bc266bd60d138d33567b8871899a3088480893cb05ad333e03995352d360a3c00c82db00da01a420e950b02ae4c3a661c2f5023a0292659ccc319be06cc6594cc38e5e18347cf4cb39f423afc7084caf870e2a7246dc48b11b5329e40b937a994b57a44a84ca18b023cd2066c0cf019a471264cc7eb10dd26be1ba89ae98fb4e944e34c5da44e4c2262dc7f70ddd316600c827d13b1314e18c8ecc98934e940134c43824659ba620c6c3180130ce1a88c21838a10fa603c62f02692ffe13e8b1c942328440134bf9a45a117231bc6370391281e5038db297ef512c5264bf1905a1c6a5f6c7371b652fa63a28eb097c31d147994bdf8e5637d25d7c72b1e792e563958d78932326446bb4b858c1a0e325c1c6c9295e16ea59ad157097d2c963958f3696331cfc7894b018e8a3c4a579c2910d9e2652563c51d24f52a0e39b958e94d7185401342538242094c17a8b5f04a60bd47f74a2d861a0bea40dc81b197d28ae0e685ba94531cac7774a278e8a3ab2512d5dd250d288e2508a76944310a420e8aea943f4fcc6da4a1da7e63f8250dd3f31f31286639b8f16942b1cdc6bb47e389ca1f8a509c58f097d28463028e06941f139cb684a0d84fe3112505c6cf268928262c88bec940f43647cb4a0584424612501c5732d652806274898093ff13a44fac4c113e927f62588c0093f3162c4fc49fb8d9209ccb2749f982520d324fbc6c3252127d62c2898093e71b3c4b149f18ffa2d24b6349dd93ba0e341fe809293df161427384be93db4f0c2df49eb8c32183c7f549e99006415a4ebc26b06c251423ced3eb01f51e6e272895513ad079600381e489770a6c25d44698f361e7423449e5818e49ba4f1c4e512da275a4f0c6c9133d27761fc969693b7004c4ecc2a50491275e2729463205a12fa4e8c497251d273e13c86f0939b09241d4910a8f7f1efc60049c984da31d24e1c2790fe64f8a4e0c363049926e64b685968bd717ac2fa8874920348ec4804015802a27624dbc015243126ce00a921a842f005410b40bf802a02fa057c015015d1cce00a87329363)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4664619887c936b04944cf89dc91eb1c6459892aa8d3b119ca3589b5039e03e447a8a1b00fe048c594869d2569286e233946b04f2107408f897f256a334444848f581f223ac47a4a1193be38224eed06f01ed26d629588f0839f26d407c81cf00fe277499e8a1b01f228446b04a1b936a277429580d908ce09b4104418989d20a6c9bd86c328c6130c399864b0a3a1a0c0d8821520e2469c190830f24020622508c25f167127764da84c30a5603e46b887330ae6073c03f812312fe225444b90ad20764cdc7558665229e140c2d387d11305073e29589b501b2130c36180f908ce073c4cf827927c61bcc10489dd1b5d281e4ef8d3a93bb304c3e8811f12fe225c81d912d0a3a36a20e7c52b01f235c464689b501b225fc44a90ad266e3aac13d81ce936b03e44da807f024627740278895215a23ac99b8ec893bb14ac9f988f0936b14ac478827901f223ac6c780bb11eb1b0473748f181f23c44475c48d269514ae59d852b01f2236c770825511e223ac03f48f181f2216e26189bd10b5236e26186c30cca4a8234fc2490de607148ea452b8a561b0c07c869f1f1612349838ee120be09fc80a9317113e09648dc807f009e4d14a69469f88ce51ac29588db09ae1b5437d80f911ea01fc12c812300aa2244808891926e2511c2e484690cee4d2c66387431f261a7c7c685752366148c2ea8bbd20061ddc47848f58066135c36180f904e64d2c7648255259a2244808901504fe09240e29392910703e423384a100f2220a46dc52b20be09fc843901490b71d0c7e6477f8efe4052295c49501f214ac46d8467257e13a43618251054a23d4a76452b8d8603e442d852b248e01fc12888eb823a48ba42dc0f910b64b1c6d3485b81f24b1c42d48dba5823582441c235055e29da43dc7630ea6147a42dd34b1b1d1ef698387a38e863e4a3bcc95f22611d36689925e8e973ad425f473fa0de4ef236ec85b27c11a0e97b84be892701fc4ee95b11ca11246233885e888729ec3508a7e81e7005c07941cf8d8613a4477914f09f2009433284c30dee110c4b689a71746073c91642e384e62762157c22d04563aaa104c64b01761e8c36e41cf839e190c3419363040906c618d907105c503e639b81b1092203e20d8c1b1055e40bc39f849300a2122c79a82090e56287239fc20901f20abc02882510d92491a0d8c7450e7e063407c84670e9654c401381b109823c1c08e89c70e16162c4d0863d8e561d047f641b1831a40bc31e81b08e9740bc07c820908ce4bec8a7929f0aa654c4013872b1e0e21ec6da8f3701fa09440398b188e7f1d1481780f90412119c3a59531004e3c1c4e3873f274a3cd23a5d33d0a56024c08e8f068e7f4e940c6902f0c7b345c6d9452b8d8609ec92344cbab2e37f4a1c41db8c521ef20dcc26504ba024a07cc73701f206e415781db092601442458f1704121cac9f98fa289170aec1589021217e4052157c0310926132c9c541db891606e424984cb08ce013c02880fd04a2076c277818b004e14ac15780f904121cac3a08ae8855f03e4245872b0e8a1d043a68f1883b701440188493099610e4494892d2022246417490ad202a4dc42348049008e0abc10580a907be0cdc475872b03b506e6018849309964e2c0dc4633898a1b0c63a84e92dde1cca2e2c6c7210906e607c820908ce013c028863d0c6606e46ca88830e1506e6128849309961cfc27786050916131407e80f9092608242658467138e06e42c588870b8a24643fe94030a424fcca9880270e9618148668cb28e7f094449690ad0373124c01880470186012411080fd01f2122c1048467138e1cfc01381b90e9704746be41b9ab6e055c0398011003a06e4211925e8e7f00c454f463d809e281c319c04f01f2122c10484670c6654c44e38dd7004d18ce6ca938d2ba6271a07cc737092618cc02b863d012a1de407c8889204518f63198b5901fa015c24984cb08ce01e431e892b232e2844b42463da3721de431e8b9b0e1518f6249890f089a140c3198b590ef21d14245873f0c7a271c604838c8e7f140c3198b5901fa00c424594f701325a1467d8605110e476479895ce8c671d2c39f8f07041218cc23387790e162edc441c1172382009a3bcc4930ef11cfe319874b2372014439f84930e961de6487844f0c8a46e402882511622122a3a5c88912361d2a39fc70b04b22642319c73f1e0e122c46d8bb70c66119c3bc473f8916236c6c542d5883a0734147920905aa3db4b0e8233096e49fa245d02f09161cfc172820927e6122c8178b010e7f124c26580f9204637244438693136903e607c86a51105122e39f848b205e364450d8f0705ca40140ab89c69437122c8178d910e7e0824b608a1a89171cfc15680d90916035c5128f07143e2edc6e28d1780e6345c104872b10f63f84128946c9b8b119c6ea4a1f8e7e08245128dc50e56287a6e2d2690411346e0df8e2d03852c6639587411fca346c21493ab037e070c71682da8e7f3c1c39f8a078e8a0474049473f940e1cfc8178b188e7f281c36a848b21b21cfc6e24a079e0e281c10489c7023e50ac7cb4a079e0e289450382092856271a0c3c18714a125de04589a88d2313044bb421984321a426f7d4392359375e31596c49bab04440134dcb84f652ba512c48b144937169a58d72941b05fc8a983f9026e28341604d8b8e8a) (q (ReplayFast.packedGroup 6 0x25c9ad492789861a0c2ca8bf891ff127c5ba862f0b71230e03e863114f122b624f8a768eeb031c46146718026117a2f4c4c309c21b540c686c3133e1472085c10b0a3b130c3619463179209b484a92e30d0646b2162cd2b093e003cb48410b89861384361946304f2270c93d92e70cb619842898bab1159040e0858083058a287c081851d1f6655143a08fb88a3b172c28e8a2500a1147612f87751ead040e36184e905361c6caf586d5031a3e0426188ef0ce23ecc49393832a8a14742f4858d0bea38540138fb924f659dc03786191eae04c416881028ce3130c36a818d0ce2183c6c380268ce31334104c6d5031a1274570820882170b14041885f1446125c162885f09d2020c08586150c26009c3a28f21071a058c4b191fb1949042e3a286d5031a020c3618c851e1e3c8426188ef0a3a26c42b98deb021647dc8014497899a23fa0c4c61309d21b0c26188ef041206242b9825109231bbc3e8903e86e715d430384cd05361a2424e8029197e43d47fe849112510b163a280830d860b146ce8f1f25ae345a162c3731962020c16289d1092e195448b91811136048c08782e90e8237ec70b89631c390b161b98cb10106127411582c51ade57e46f542c58456127404186d5031a19c46058d8d1b3e34e42619401021e15ec44a90fb215a04dc9ad8741018e369416280268ce308ac24e92b50e82043c70e90171c2d0b1631286c30852267c8ae8c41026619c416281be9963020c65880830d8632dc6ce8d171e3d32de24e8cbf125646e4440c9c7009d0dce1b98cb70106220404184970caa460408c8741004e4b5c6cf91fb1b4932de0418cb19962220696b8d9c86e7020c3618cb711023c3c1b98f209103020c4938cf30986363424e8cfb00562202679c6c31362367c115849d256a1d040918d571f7d32de0418cb71ade33cc78f4cb7810632dc6c5401f8056007a6c5c6c31b3a345e7c084c3005608ac24e90b10e82097c7dc899f1ead33ee12f89df1e8d32de0418cb71b1a33ce0158688996f130c08f94990fa232da344cf7d093a1a22171c1c505c517be2f7806a99a3122465f4cb389c227264e48a7e976f2edc0f04cb1892e42e44e84ca78c32183c7df49bd898626f2619c645252d249e7d989271f012ef63a18fb0976f0714139931096bf2264467837a96b3001448f4b3b8aea403258cc10f0eb65002580cc7b064d2ba63a08d68954f286c75682591d792a7e2708d3d0f0e18bc86f86690dfd29fe136909520de2f2251bc7451d51289644a891113a1100617a811d0801288e24b8655260e460408f8f1e9437097c50d4a1f8e8a3c7a50ecc8f1e41286e12a809293c713342688d9e93bb27dc63a864504a23d524e0c8091a5126d64db832692c71ffc55348f584e62702446c27b2a2d1e4e3c98883854a254498691ad224d119e262858b0e6510065af80a28107100415680d908ce10d404141cf839e38fc9df8ee090cb5434378477589d20a6c9bd82792a6a1dd43e5906e8f6f1844ab347938d864c3413989e28eeb13a436182a512a209cc38c87752a1a33ca2e3c4c506061e4c40185c68a5708d4157852a8eef13a436182a50e3103d618a80f487c305041f0469d896a562c38d45e39bc24a94771448f8c8a27da1cbc2f5072d100607c8401091e39442f191971e21178e20080f9091e394403e8c8d19121b0c261808312c63cac26996bb253e0e3424a8eab046a0abc308933714ee2cdc53c88871ae2157c48c873324ca161c2c4867525ce4e9a247c0f90802123c78880830c56178c5cd804f00fe5b144e345e3892a00c444a90ad1222378a247c08301f2100494f8eab266e22248dc929f1d5618ac28b93a51556271c5c4807e8803123c03e840104aa07540418467044e08d42958031098a03e428b8495009222248dc80552c5220249b689c68a5751ac511448f8062100412a81d5010603e43158235091e145c555807f0a561224658888923725862295c0f900fe145c11381d5098a11743308303092a0bd45b2448f880209540ea8083098a119ca3591891106222439991b90b1608f2200c083091e14ac03e8083098a03e423386c30bc64a7c6358e3f18de5aec8c48111018e258c774888d1dc6100488e8611032d178e737946b094208b40638a77165628da247c48f01f2462495f888904a20964b43880900fd14ae041862b0106131407c91b71736013c03f949d138d1436737920f1f19124649284908a0f141c2868944869b04941a6449189d204dc0328ca70bc5020e07c8083092a14ac79486c30922369c26b869d1dc24b5c11593371f1658ac22b8889110e130c25a84e5026e46e480889191f8e40542e4846b166e09fc33a8e1f1d0e1c5c50d89b52c520152248c0f9010614ac2488f288d3b03e4041852b27e63ca234acde1080e3b8a174d401277e2faa0e7cb8f13b9020e0e7869d0a561a5499e897f11220ba4272808285d3404480a827f0d86119c47a408392fe22548568a1d266e25fc44d8083112246cc26b8033023e4cc40a68575202240541ef8895215a10e417480f918da12548228b2910ca08bc11286772006509446387770f6e251250ec0f9266e3b8a50dc25f13bb277c03f4695898600cc26b805701f210e4233811f12fe224444a9011202a27746f689b11e5601e424a8b29256a21941578d330d29277613f900f0102) (ReplayFast.packedGroup 6 0x4b143c287830dea0b443148876805b00b40a8818903c6289c0418ed704123b2c2f480831dae138453f42099dd6358c01584e10d861264085931f183e0944720945518be09fc09b937b0e321a1c5bb8499104a10a416b8221256a372407e864509221b7437841e3805a054463880831dae1b540c681e3058a3b2a0f1c02d02a206246b1802b183e515413f8c4116ed0626016815101063b5c0c48a27093a00e487b83dd1c810626016815101063b5c775948f02a200b4775954516ed05460418151005a28dc016808302a206246af8cdd1d8e127426881e319363b620f1c4c30d8624cc6ef940111224044a2a827f18821d0476f418982a200b404181e31d8e062426686070411062601680831d8e1b540c68ed92a8a062476f41e389d20a6c9bd88170932078c76c84cd0c0e15d41b993c1026e401401341e3aa8a4e0c76f80270c264efc08c88972372460481d892b2ce230cc13c8eb882a300b466e81e3092e1d140a886d5031a31841628ea683c73374270802d0daa063436181e30446172c2668607093a32fc85b892b125224b412891b9202242b4027940102460ccca2a946104fe088416c937b05ae01dc214841d2b1623bc75b43338d86518c6ae8d3509861a0c93d4223805a3374111901709c21b0ca3186d5031a0b143a08ed2844700b466e8ecd0bd21d0477b41e389c20a6c888937b026e205c24e81e30c0e15d41b941e392fe0a6c8888137007243dc44b911d0e82078caa2809709863b4a0f1ce4303071854a4841518e8a3aba085c02b09324c1435290b082071384085409789c20542016c02d0206138436181830b96133424e822b0e8a025c0f180570056518495a84572162221c85680fd026e0944808892d28aa50ec13f86050e321a1c1118f130b7226f45534223aa0601dc199849083c7060c04b874504561274016810303c635cc11a8f130daa063424f93e5154629dc29b852f00fa2a7c5c288fe83c7060c04b822b093a00b408181e31b22138436a818d0445078e2e584e10d8600e414d90f521ee44449bd813707e6205c0f184c311de0b0c2b9899f06e6183c731849f04be554c09a8b21059e2c3a1b9c4cd18f213ba0f1c4cd0b4239c485b808504be382c4ef8f4a830700b408184e10d86078c268802b093a08ac96b8f7d256a115c8588741110e42b407e813704a2097c808892d28aa50ec13f860503061c643438373188216e474b8aeb083a12421b9cbe11f2a3f7c2ef84c3133d078e016810303c61274115823517c20dcc6b98079260e29dc24f8d9086e7523c08141e383c608ac24e84e10d86518c36a818d06e6167c1628d908b3f1384361829b2a8a44449bd85f511de1c1a1b9c4e10d86518c36a818d1b623e5401c829b0c9643dc47791110d023a442b98137022243ec714849f124d078e115849d249e1954965891525c246040018029119e094412f81e305e61d0407e84e106e6167c80b8db68b3f0a6c87b954522223a5c0b68b3e86e71b0c6d885df1fbe2f24481841f2a1a0f320a8c29b0e6644442fa937a805b00b408186fb093a08ac1b98079046a1dd4268802b256a4f0434490b10b72054450d859f0ffe2a023bac49d0f4e08ac24e823514ee210c66e849f0ee9210e3a286d5031a35d46018d45277e2254488924f058a35b21b9c49d0f4e08ac24e802d0206138436186fb06e6134401592b508ae51849e090b10e8203f40918137110e054412890110c0a515413f87190d0e540c03b8a21092306f4a0d82d686e708ac016810319ba0dcc248877512fe138436194630daa063444a90ad1efa00a4162861309c21b540c68dbd093e45ec2418681111d12461b9822b0eea130c27086c328c61b540c6849128020144128927b0d06210a248c4c309c21b0ca31822b093a1b540c68895112e46e4856903b12563df427780030946124412893e324f61f44341956110870b1469f44918d86402c32284908eeb364c24e84e10c4a14cca0b8d37143e04dc35f87411b310dce27086c328c61b540c683730c2a1dd21b9c4e10d86518c36a818d06e61dd66a482c51aa10dce115849d0d864efc08c93c1112a128c85690031efa1d043e8800300520dcc26193e30dde09448ea43739b26366429986231046488c4c1947d108621b2199c42914fd088e24f810a82a313440a88255216d0546268802b15da50ec4958929125a46e480890ad2802016c02e946101520f7c1118150805f2124569402d8eea181c26681030df61d1424e822b0d120dcc277802d005e08d4495892d237242b4a00935b054a015c9f7911100fa06840cf815716c22dbc6118c2706664132447c52f0a6e2a7a3bac1030eea185430989d1054a08ac24e93ef22224c2c03e813702ae223c50fc10f0af643ea4e8c03909c21b540c686c30536192c87b937b22221a0404b89d12a8a17d44778e7893a3555c27086c31d3a39cc24f881f11de2a8c49392a28eeb040c3ba8235054a08ac9f79111261601f40d0819902ae2c4c087888f8e8a37c23bac22b093a1384361829b26f644441f98775098623bc2b985f5234e267c2ef812304be400c85887d10006475437747758536444401c90f7026e08ac24e80970eea55140b682e91122225480790ad00921d0400094271c211dd609b822b093a39cc08c8774812f08ac24e924f0caa4b2c48a89172302000c467888f03c6))) (q (ReplayFast.packedGroup 6 0x5182029c189098602ac11a802d055e014c01c86c304a2095450d8d131e520e3498682a527b6467403e930b1bda06840cc8f2b021e182458940538072062426180ab046a00b415780530b3e17dc2d1416189c205822fbc85b1e510586888937b02c20b0a2d1c02d1c3e3ca403f810d29e208de152919d00fa067c0cc82368b3f02ac270843d854a13ca029c43d031202ac11a802d055e014c26186c3054a09cc34f405380a600b403f81230a1b130c01c84e1085f53c4152919d085e01f2256c2c51e55014e0168ded00fe048c26187330ae600e4361948f233a04dc87d848900a510f6055818909861ccc11a802d055e10f4256810289e700e49f792d100f912b66488c4d00fa12b221ec4c30e6600e4270802d00fe048c21e90d700f910f621e9072895b41cc08c843d81ca291a0c4c0ab046a00b415781cf1e223e2c12a8189291e01e45368533087a38240878a4704e604ca21eca090f4506260e7802d1e2209540288895215a22448088cc9199a0abc7c6818900f2363c015946121c6143462f80450912382409b80c30f0e1d0c7c9912b007602249284189839e00b4788825500a2225c88e889911c208d415784e100720624704810f087a382408780391e22095427084ad054a09cc9448b06895b01f43c9443d805a3c4403f84ad1cde220c1528ca5085f4a240cf823796120adc58641898072073c0168f1104aa014444b911d1132238411a82af09c2062411b86c3005a073c1578f1104aa014444c88cf176e191437787ff0f4508de788825500fe12b486b8e6e83133c4412a80511132233c6648ccd0d8612bc0c4807f176e0d3432286a300fa1ef487e907308861ebc0b341899e2209540288895115242b444c88cf02460dec17a8041087905ce261859e8207127c2f440ab805a073c11584e10d86518c15680d90156094412f807f020605cc0c484c3158d06266c78f8b2232277c00c8e09021e547495a417382e6130c6898a7e82e7363c7c58f8d0056101c508410389c2192c14d80bb0d0e1a04888937b026e040c04b84f30bee130c5518f8b0912287a081c3f32a1a1bc49f194dd0ea620cc4ef87cb02ee0c4411b40ab805a073c27086c328c60ab406c80ab02060b1411582ad01b213846c78f8b005601444488895112e42b488e903b28c2011424480c30a6605cc7c981891c12043c2bd842f29ca140c2d3884f0b4510be7c58e6f13960bc409c842f2ac2402c03f87d10c8a273a0c4cc77018e39ba081c1cf005a02ac02881890c66122415680d902051926261864880a7130c0288897207654ec0878053000e402c32286498dde449422e46338986014444a90ad045640d40019659201517a626184e10d86518c34188ef0dde118422e800f0f16120c174c6812561062644a90ad1122404411582ad01b213846c78f8d0056518426d850d00ba122413f82e914fd02ae27086c328c60ab406c802d0072192c14d90f70d0244449bd813707e6205c0558489154614842fb80bd02ee17a4028894b031117a649388ee83133e2c73781891f1902ae01685e909c20a6c9bd911107e604dc3258681007243dc87a822b143e02ac7c584c3012d17a6270829b26f644441f981370c961a0401c90f721ea13cc055459f8d06316c95840ab8456014444c8891112a225c4678925215a447481d9501206a000c80586450ca6192405544f38536444404b816d09863822055c0ab04f22192055c8170d86518c15680d9010601fcab180ab098623bc161927b0dde1fdc1678859256204c458a40ab9f16332c7378f8d0c1623e4055857509e61782294c03921ed073e0e785670caa126c4e39180839f073c0168655249e245c44d92cd1a5e3ca2256c60b1419073e01681cf25ae493c24d8da7122e226c1369119038a2de412f9401140e01fa21ac7db085e0ff409b96ab073105ce40e803b13a61a0429986c30c46488cb3f8a090d7e163454f817285d31b0c27087190d024dec3c394630c5e2094214888f27721bfc42c856e839f00e487b8655249e126c48b91811136073c1748e870202387a0c4c5750c161782055c5750c1653cc2f081930fa202ac29486f1127209e44a287d500fd00b60418189095a00b421a8a36895b062401684ad0bd2138436194630e8a3a9c36a818d0b3e16e22f4c02d031212b42b386c30bd2127426289372bae1d146ed8d59021a042c4c291808bd3127436a818d0632555c27084c50d86088c322844f122e226c02882510dea18cc34091b4895b13842f482512c82131484a84ad139117a627086c328c61b540c6815100a2224480887070eea515413f87190d0217a23bac6d5031a1d042cf8d688e0f1c1c36a818d02a2159c6ae8ddd21c6314a383c6d5031a0544b20849d0ace138426286c3088e1c1c12893e324f6200c322866f089e460431c890d0e32404413f94551a6a04346ad47078daa06340a89641093a159c0858d351ab604344ee8ae88bd3138426286c325de4b143308ba08b4309cc536459f93ee198432d84919742242a199c0130c85062624e8333005a10d40c4448f901230f221ac6d5031a10d2199c02d03c612740c4c6c3066608ac0c4848f0b71088eaab84e10d86088a199c251295e286a111d62f2589082697385f083c70c646594189a5be42c20a8c4e10d86518c26280390c960a6c39990f50d0244442c386a7236a) (q (ReplayFast.packedGroup 6 0x14ac3bb84270f4604cc3178792884f2174213933b04711e8e295869d0c5e070a3bbc52b0e3200b43bb862f0f1604cc34e802d0f27167c0e047778a561c6434e802d0eee070c3c5d0810f0709c40ff47778c5e14ae34e817309c200b43619649026a063452d852b1746086c1a587758d4229720c4c7870311040ea9781028eb721cc43b882522c11cce0089598831b1b544bd818d174a233467b4719805a1c1e13886f08d67214c42b8bd88d3f138428695848d3b00b40b98695a58e01e2329c65317e621545ea46938ca62efc4298bc08ca72144427884917a5192642b884517b918ce24e849b1f25040e0c68ba5185a01fc0818cf68bef121c2a3848285870fcc16145e9958220ec56245e38f4a552a15cc63100fa230c55982b9151d16ce64c929510dd16b655a88411571168e286946306ce57f22d0c30f0396086c101444388861abc3528ad88b3f038c9de44ef89c21c4427784f7090d16063598aad06ea0e1c54c4205839a09c4102452b94b614763528a468437269c10d82388a1b0fcc1f7871a8437400410d44ef8f1641a2256c2710059119e7e68d2f1f25112e0cc819b05bd10f68c08f8b1cde250c7c6442f853601da1bbc81b125e14246fc4319965a12243c3934922f50bc62358dfe85d3208c313887485c70b8c3038e2f0afe43ea171ce33143e3f7a129cb150d5e2d32104c4e10e2a11e4301403f841200fc4cd8bb306ee2f0a11bd1811f421e9c7cd4223a83a4f644cc884917b5078e0f1860d0c0e46047cd41e383c646047ca41e38c2634bc7d041e19b0634bc6be41cf8532073a0cac1e1099a24bc277892b1262243c462844b032a39c20f0c1e103c60652104c3f5176200fa0f1c8bf118a243c865844b1f2907868c08e72839f4dec1f382d683135444596917a82e74fcc0164151aa5a239a081c49b0f85017601584db28c242fc02e40d5818e00ac451409780720b342a3848680a7059441685fc805b020c01680531daa138404b856701aa35840158881112240444d185e281ab00b402980831daa025c2b389c7012e00b404180531daa1b5406a810302e63b22081c097098a1ccc2b9802d0206020c0298ed5055e159c6f0849b2ade43ea081c053005a020c76a81e3012f00b40298ee1023e00b402981031ac2025c0a88ec9055e013c95a889120220622081c097005a020c0298ed51dc21384081810f087a3782081c02d00a6025c770804f112e40ec0a88ec909861ccc2b980831daa0abc2708c6f0daa035436181031bc2073c2448aa30c9214bc97387c922a9073e01c8a69143d025e0e78053005a3b840418ed509c231bc36a80d50d8609e40a88ec9098649ec4cf93e30d06025c6b0802b058a1a5204bc4e10536025c888937b07e64f820e7c02d00a63b8403f8123039e013c4488895202242b40f08ec9055e08246b0818928c1082601680531d56020c76a82af046a14320f0c053005a3b8403f8123039e013c44a90ad03c23584157849b28c1078601680531dc201fc09181cf1d56020c76a8039055e08d411b930c839f014c01680831daa138436a80d502a214747644189805a014c0158c6f01063b5436a80d5091217a416285e282a3014c016849b2a7d014e016808300a6338c67081511e3a06247d481cf00f214acb5d8bbc839f131436184670e6616243bb82a516622764885827306d632920c4c083005a014c0a88f1d04aa08d411580511132233c0c4807914da09cc03f82f506f629c43229341088506260418f1d04aa014444a8911249e3dfc6718ce10d8606243dd827313b5062627480831e3a095402888951222493c7bf84c311522264467822b00fe048c217800f04a50546016805301063384361885f1b364b5c7bf84c302a201fc13c899f0b010546041885f1b364b5c7bf84c304561b0c12f826d05221a7a055d2b125dd014e029802d0156590440482af046a05440c480791216168412a8c8d04a230fc61e418980a6054462a8173898a1ccc2c385892aae08220b0d1bb00a9054602980ab2c8208d401682af039e3c4412a85a300a6159c4e381cf005a014c05596411e22095415786c300aa226446781510c8a0b8c0f04151805a332411140ab80a6159c0e784e1005a01fc12f80ab02c20abc11a80790632242c2c4858702e606240868055148e226444885b30b5a233c0a8874305d227dc5a48b590c8a4b9c0f08c0f05e23132174cdaf10fe3f4a0a8cc8d02a106262b38c2d186208220b9ce091b1e3c447c6810d0eb631ca0b0c1e300a502ae02984c529e202ac03e84e116b20c6426282a502c10546644820881570ab406c815080a702ac11a802d055e0624029817305d201e4256859f1e5112b603c859f191232346b88ded0056101c25642e982e602ac11a802d055e014c03c807f0bee387c08682e88bef01fc09182e98266291a0b9c18909861b0c27080ab046a00b4157805300f223bc0b985a3187e095464682e88b4701e42d0459f84aa16820b9c1890d8613840558235005a0abc029807911de130c0b98cf719f20ba63418a7b0d86110c37786930f020ba453e41738156014c11a8079005a0abc03f81890246291c03c86c309c223bc0748a731436014444a90ad11322384016807f098626c4a31859f0b460b0453a827f02e61a722d1c36f06ea29c4b518a8082e758fc89e81728b3f32246b885e90912) (ReplayFast.packedGroup 6 0x1b720e7c4e1165a0c642fb82370e2202e43a091811e21023e32284e128c6023c34f83f100f202e405783950db902e662b82bb056902be24e878a811f2cb441980230ec602e41f2808f015e15aa0dac2eb09c2518c99d871b136606d40e7887310de157c2a4839109020fa400b94130791073e318895f17ae0e342338151057106d60da88732ab621ba0dac2eb12be065407e83c907d20c9ca2689c6811300b400a827b0de203040fd81eb03e60be4175864509c21b0ca3184c3039e0d24b188b2d0632581401180bf011224f43888cb512be088c0d1c9c7046d0306016801504f61bc432284e10d86130c0b9818d01820e145d1821b079a0f141a580fd032a41bc94181a2832b21bc3dd40c1805a05cc0c6801504f61bc4331864509c21b0ca3184c3095e33ac21380c100fa06d41fa83e306ca24241bf841b10c6207c596831928460f2c2978c7b127a140419387110a06156c9288137085e10f40ca837d056211e6660860f2b2110be03e84ad06fa0ac40888cc087971384a4b437f921201f43228631086641bc1e580fd085e2fec9f7837f0e220b342448237074746044e543658d8613840da83e302e6030403e802d002a09ec213818d0de2198c3229463098612bc99d847908360c9c2b2886b072214dc2a9850128461f3c1b283a32aca179a2b2c18d08360c9c596807d04f6109c378886d19ce0e4429b85650a02508c3e7836507465594a20447980fa18c4ad3802f0e320bfc25641b5818200b400a827b0d860f340d1d345025d0306016801504f6109c0b9818d0de2198c32286c3098616d420784190842422c39f84e128c62cb499d8715064e03040d181b524a103063c98327165a1e8c23c93b9018205540cf802f046e041c2568e3328ee38ba017c5b3005d1e8e27083908f27138424483908b6b00b400a827b084e1bc433184af19d60f143c985b5288618bc4398877150a418a2dac4c30f26122400a802d04f60f3407e83c50de2198c32284e10d86518c257906f26761c6c38a8479046e088c845818d04f60f141f493b9084e1bc41a785590b691e4e00a802d04f613843c9959320be44c438893228f271e1c00a802d04f60f3407e83c50de2198c32284e10d86518c26184af20de1c6c3d1879321161eee11185a28f4747cc27b917f22f51e4e13d83cd084e0634378879303520d3c2a485b59ba216d23c9c27b078a0fa40c686f1277215a42978de88f17126c788475b9566211c56b46dd9ba63c422d9c853108a2b72256cad30d5e29e2217c12f074657f21c8cb2d26de0c9a158c2bb056229ba1bfc07d15a61abc461402f805e2b521beca930d5e29b21a4d631085e0b7a17fc1511d1e2dfc7c9429f811a057440f85b283c7198c67586c30f35040e1be837e802b00b408186630cca19140b98ceb09c21b0ca318349095a0bfc1f1951f031a04d4099907d070a066c0d792b1084e57f400a905f06d244c414f9423001e1b7486f95a703c614e42fd41e3872204d40cd81af09c20f8ca8f80fd24fa078c244852f0add078e29785dd046e39540f18fc726963e3211bc23708cd1b7629d80c08d3b0e148984391835601f217fc1030722548c1a48133026a1a7417f815b294d0bfe016810307221a7433182ff061e0c44a9194bf09c21b0ca31818d069204cc09a80fd0cca19143ad80e3225641bc2d685a388ce127411b43918dba040c34e84e1005a33ac3619463031a198c1a481332562005409a84ad0cca191401f80e301ce1e2c2d1905f06d20a7ca1183910a7231da1c8d3b90a5e0704280862f0aaa154c83785ad07221c6624e846687232a741c88ac28dbb00b467581030cc61384361946302e606341a48133256200543768c0710e6207c38c815d0db91c66a2186fe8dbb00b427086c328c621cc40f92f3284517b654682bb14ed167e1a5821a872b078c3298236869313843619463005a040c0c68383005a12b40818663069241f40b9869d1ea60d662cf8359154a0e54543459f949a29241c88a5e884f0044ac3438b94920aec5234349805a063427086c328c6040c1c18103069200b40f994bf02e61a74256838b01261bb4ad788770c5e59221a4c1730d3a00b40c684ad09c21b0ca31810307060d247a9438597460d0c10d43838dce47921a4c3850f1629441c18a4c867b126c9824103884e1b0c2708173005a06345d1821b067a1c64081878320a21a743c981350266167c824827120be4fec2f683490b5b16b442a884715b90d260b9842717461c6436184e1005a063410d869d0f26040c099833d04e24ef41b4923906921e0c828838d0dba2ac451a809b15351b7615e8a910d422a4a2f6c4e10dba1c442f64793884e1b0c2708173005a06345d1821b067a0d2438c81030d3a1d6c3e29239288216e4b14478b9516580454a4783a18a31ec2a687868eef2bac1c5c11d14a2297c1c58a488eb74ef401646ed80fe54a4049452b9516213454a451d823a2baa213c719020600b41388bc703fd040e213817309c21b0c081905506922e8c18b821a820700b4081878b0e31040e016842709c21b0ca318ceb020604cc0c687070fee4f9c95881ff0dda222a081c02d084e040c3fb90c30f05040e36a81730d3a109c28e84e10d86518c4c186ef0986040c31788772c061d6c2a88c7a8a3b592409a8a5b16561472213c71909c21b0c34e8173005a)))) (q (q (ReplayFast.packedGroup 6 0x13840af80c10d86518c37888052b81030613d84e10a7231ec11c80c082bf02e4016801504f60be49fd8173061e223482a8313031a022c0328ceb09c21bc440287f30eda14e424085531eca1894ab2812f00fa510205cc0650172057c01640b9811605cc03284e10d8612bc05c83e302d21894219886321c905a636184e1005a00540b9818d070a10641a382b48173138401686e7095e198c045806503c614cc312944f005a00540b9818d09c21b0ca31806504ce24f463d832700fa08e413d908b03d60e3405c960704361c440b4820884cf14344168602843731ec11c82b083c7138403281e3104612bc87241e382e6078c00a86e7005a09ec17c83cd09c21b0ca31818d0cca191404580651bd201f40978f650aaa099c0f5c1eb10a2215456d41eb956a212455b41e381161894032408b805a005413d86c301161bcc016808b00ca057e0c681e3005905562c68472811705cc045807d005a005413d815517a2057c0c68065220a12bc67584e10d861bc440287f30eda14e463d85fb0a1a07ac10d832702d20ac20f5c065095e1384882802d002a05cc0c6815504f61bc44028ceb0fe61db429c85f918f62f440af888d05f241549fd856b09de417a0afc95f0f0607fa045c02d002a05545e88173031a019488284c3095e09ec67584e10de220143f980a70eda14e463d85fb00a6058c0af8079064e1064045838d03d61a84133c299071907ae55a82bd1525022e045885710a62ad2045c08b15a50556016801502e6063403284af09c21b0c331815503d60e1413392232b4e0ad603e93450563559409785e684cf14cc03241eb82aa1b9c0168015031a019488284af04f61384361853318f617ec286950f05f207ac0fd89b48353003c00c957e82ab00b400a818d00ca441425784e102aa20b441494230a7231ec2fd815f064e106400a802d00ca05cc0c68155105a441441494230a7231ec27084af0bf6057c19382f902c601e427889630dce191426185cb04f60db40ea80830daa417c388848708fe005c28085590352099c14cc74508cd099e5fe81cf909e1aca0d4c38d05621a4c13388d311ca24ec19785251599055688284af09c217e429c8de8815f13843c380ab9a7a0e42032c0ab015e00b400a827b00ca344c27086c3031a06a437b87f3076649f40aa81fe835300b400a80ab031a02bc13d84e10d860a6403a83b30d3905561a181ce815702bc016801504f601946898ceb09c21b0c156933d13864acc22d840d083a105c06c946324fa191433183b9107a0c6431880ab0e360b2cab2823714ba214c52c40af805a005413d80650d861bcc15a802d002a09ec0328d131a660aec32281a9005a198c00a8173056a09ec0328d13031a34cc15d8ceb09c21b0c14c87f300ea518c977876d0ae65bbc27f84fb09f24b1c32286310c0a01e405781550abe11ec2d689051352205c8378711078602e407e82ea82ab45ec557801910aa055417f8ac112be0f0a057c0790c6212248bd801902aa0bfc1e181f312be16b438880b9015d0bfe1d3906f03fa420c2d642eba3023c44a3883731e290ad6032802d002a09ec36182b50de505460a896dd1d1d0ad6016801504f6019415d82b51a26199431982e38c8a068a15dc02d002a1b0c9a242b5805a005413d80650d861bcc0b9802d002a09ec0328d1309c21b0c14c92ef2dde4b1c15a42b98c22182474342b5805a01d413d82b512be52a489842b580f216b49f08711174602e404784ac85330194016801504f64f8a0d4c633034505561df81a903fa420c2b640898c323d3c3068e9080cb00b400a827b09c21b0c04487f30dce1ffc03283b324fa07fc99d871b06860b1c11c4065805a005404487ff0e7e0192045c85515c9019627086c30112518c00a86e70fe62014257802d04f633ac99d808b031a1db4032852f0182269c5d1936327f612042a987330a01030625792f1230a14042a9848080cb022c016801504f6022440286e70ffe029c261806500fa16b41c6863305fe2acc15e8a8e814f257c3d881fe80cb0054044880509c21b0ca3187f3005a33ac045818d0eda1c6c37384af04f6029c0e781ff25e246141df852f090214042ad81c3037a019403c40a7802a022440284e10d86518c3f9802d19d6022c0c6876d26761ffc37384c3111a420c82a80c1038603f429789e70ad6122428185ad014d0306016808b0d29029e1c6874521323e4a045c6c30112138438d933b28c600543ff86e70fe6201426184af005a33ac04186fb055a54f414c829b01b241b45968319064e1db4053853b0116120428085530ab6494406080770b5a0bfc5598ad315ae2b2c19a83d70e9103060aa80c12c060b244e38252818304dc14d802d04f603f42258199044216b4060823705c61a8456942b18a562a4a0e7cba3134e08e480082130e3d03067138fd308d636ba047c08f0c12184c7954089805a00540608b8b011106d615882b4811f3ccc3068f28811300b400a827b0de203040fd81eb03e60be4175864509c21b0ca3184c3095e02240da81cf20de257c04783c901fa04bc15c83190a1a20ac45542b98c6208dc1d18652839f207c4129423165a008c04584fd1601023e3618015005a09ec25784c30de2191406082f903e607ac0fd8089036a0bac270946319d641bc4af83c901fa049404781ad039e0fc405c838d0e82) (q (ReplayFast.packedGroup 6 0x58c49ff8dd1284614bc24381a9127902fe0f482331fea53a40fa80bf12790d1e311959e855313a41548bf0852b14b414a43438b664f7456b4335aaae5762197c27114550bfe2628b8285df18a44f842eb82c619ea163c3750fd106363b5818c858b27acaa7429589ce0a520a8c01102a10afe4278648807700ec92842bd8b12352a15dd1eb1a490ade3d28404853f13148ad429989323722072c31701c9032e2c680ca812f138c04b42398da623d210ac4c513d107ee16387b883df197450b41c3804a2bc20d8d63f1bb1069e1629030831b1d745d3417d90722d1a0b9c1b729910396190870081730bbc7a2408393c63eac26d8d9a805b26dc0be4015805a236c0c6801505761b5404193cf0172039442e86c309d2229441e817309420bfa0c6c02d0106005436a93cf017205cc072883d03f61b540418015279e02e4072883d02e6085401640e5805a4b1c36a8083002a4f3c05c82bb02e6069c0d88239005a086c361818d0fd61ffc3fe807903de453c97d85031a6648b42ad88752b42208c387871105d623bc07281352c92294415b8a4a83632e8c4d388590696431480082130e2d069e01692c7034e06340b981b0834f0054016818d02e64b1c10d81a704ce0afa0c6c02d258e00540c6802d05761b5404193cf017205cc0e182158cca086c03c82bc8387085442c95bf0e2d0636361801505761f8c36a8083279e02e401686650c8a1fac3ff87fd031a508c14c832f03860e0c389905e838700b4332801509121b5404193cf01720aec3f587fd0d861f8c3228173031a508c32e87ff114a21d425a85470aa6140414f81c2865f1b9c03a86e90d8621642ac854d0f5e229425a8501003a1d3214cc083002a1b549e780b9057600b43ff80750dd20a6404180150daa4f3c05c82bb005a1ffc03a86e9297e44c218cc12320050c5610d84a100f22a3214cd169061e0a6217fc385170d0af62508169042a16ba14cc1cb24bd08e61898323047107ee10d81ef894201e434b41b180f2110a0d3c21b09420afa0c6ccc52b06069a0b4cac10d322afa05dcb33108e2d0205cc015005a1b0c05c84e503de00b4963802d0176116c36186ef005a005410d81b10106199433184a12b4e063205dc1b10172139400a802d03f605a400a84c3094200b40d880b909ca1b0c1f180bb0de209dc13d842d068e2e1a05dc6c309ca0f8ca31801509861284257802d0436198c45286eb2b4e20a4a11852d01760af414ac163241902ee27280bb0536192c8388321061e034495685f30add05a600a802d036202e4272816903f71b0c1c28277058e08c497a86f082d300b438380b909ca1b0ca31801509861284262802d043606c40418663114a569c414818d28460c54296841d0c4a05a4a0b96ca836302e42728015005a1b0c0d881ef9046229438341ed804e39ea0d8c02d258e00540168299036200b400a821b0172139404186c303f61bc413b81ef03da2e8c0c685a1218907ee0d8802d002a086c04194a927e606320d8c02d002a06c410d86f104ee0afa0d8c02d0cc6197405c86c303621bac3cd41b1805a06c43bc802d002a086c041818d05ae0a548b441b1a7c6131400a8645005a4bec10d808303f606c418c93f305fd0c667ab934b1e8d06c601692fb002a020c1e680fd27e606c403c85ec83872a240e140b9805a09c405c42ff894201e453b8ac3153a0e4c11681b0857f01e4a1b41c3836246043a28f7e8363460478740b982e6005415d86f127c6070ca8586c3005a491c25080b910c20e1418c40b9836200540b982bb0de2191463a86c3005a491c250821b017207cc0d8801502e60aec3788c750d8600b492384a104364f8c0e183190d861bc4322802d248e52fc05cc015005a020c96380b8836300540b982bb0de21b0c01692470942086c9f181c32a1606c4430838508420af603e85ae83631b0c0169247002a128410d81730de2191404181b100fa2abc54682bd1e3a3c3c79094c71c9d06c6041801502e60aec378864518ea1b0c01692470942086c0d88877057e07cc1e680fd035a4b1c17f8aaf151a0af478e43198b621c4482f41b182e61bc400a86c32a1606c42cf82bf857600b400a81730de21b0c92384a104364f8c0e1881f057e00b417c86f10d86542ca31942320be1c442db807900c625dc15342bf805a020c00a86f10c8a31d436192470942086c1e680fd258e01e417f8aaf14ee0afc78e4315894201dc2d742ff93c646047c08c9b1f050bae78e8a1d1e3d0aee0b9801501060ad657e874305690ae63d087c90eda13ec27c856c856b16e478e415189fa0542158cb5b1f61070e36184ab114903960e081c301ca04ca14cc8db0941099e2ac914e80432b0c54e8ac5155e1ed441f80208437122497d946a841317a456141e385f20f120d3ccc519c63394a2f8ce8831b01e45618ac110922bf205cc07915862abc65780b882d306bc0d3856e82bf569ca5482de82a302fc29e40c192be569c01f40b980fe3d5c2ef945f1e8d022e5528a4101362b2200ac02d011609c400a86c32579022e0168271005a198c00a8ceb01160c7c18a84908117022c0168663002a159c67580b9102a242c00a40b98eb246549de408b805a00543618dca8113054404482b92ca23a22032c2bd07190056016801504f61b0c05c86f3005a00540b9818d04f602e4045806519d6) (ReplayFast.packedGroup 6 0x3b9c115963c83d31ca400a87411a1a023c15680d903d2145c261925d2a8d07a63a080151f9603042ba81e903d709e407b807e83d3023c2618cd883c7131440482792a9255644f6408f802a023c58140bbadc241ca047c741011e02ec677807f07fa184408b804f112e447455040bb8176023c3a08729002a184459d8fca811f023c3a080150e523a320dad55719e1068e49f83ff11e5023e0478839002a333c032415f893242da047c01502be1d040478fd10e623caa047c08f0e62023c40c874102be20e406c8021036a33bc0498eab143635c400a805111222bbc6f681e302b220d404981a31d55078e2c5812701263aac00a95790b8e0fb408e82f5165d06d60af8741107203640108eab1ae23ca4053807f036a2c646f6408f8e82057c41c80151a123e447978dad0042136c7738255259a226444888cf011e33bc03f83fb15de38940f18137203e1c720f1d57906a204741cb408f802a4b3444882551f96023c03f81b52cf638920dac2730d9250b20d4d31d19850656a41805082bf1d0405d815f0e5206520d1c1270b160bd408e85c7165d065600a92d71b5905a680481e682bf005441c82ad01b200843a087291dcd02ee3a080150175057624e90b681ef1f6c18c408f811e3f2a053c25f2ce501962dc806480eb453c92387c1247100860538015004220bc03c81cd277a09c482f87c507d23dd4155832106460c3c07b906d0b5a0e340af8b1105fe01d40ae821682bf4ef43e2827102be41fc6e781fe82bf09c49de942b075a271c1c540f7874a2ea2075c1252d0502fe09280f6814f09dc0538b110042029c94f81691012131413b80150dca01d49de905f05160a349ef832f02be12fc093944d09d602fc21181e3064d02fe09393df289a0a3432280eb044202fca7441698042029c40484c504ee005441781cd0d92417c9ef8b11097e01d4275815f02d2108c0fd925e82d3131419793df0d9212fc13b8b1120be4ef400a85ad059203ae898830b024e11dc3159523135203ac0de415fa1061de2053c0a702071994b5e40a784ee008400a8103014e4ef43e2907920fe07fc11086330a3a057c95a8dae814f040c13b80210c6607349de86c920be50ac05383bd075a05a48e982c9138e34b20b4d42b05c5057e3958feb0f4e3f92081c277002a008441793bd20be1f14081841d03f641e483f81fe82074ef43e2905f020641e4407907f0f02474c16485ac8207417c36481cd04ee0ef405385ad059244c403a81fe814f073436483bd100a420c0538075226103067e586091fa102ee3948f90811f59cc7e84021804200be26286c904e21bd2010c169004200bc5d480151a46417a017c015004256b4017816904ee1bc43328663114e569c04782770de2199432280bb15d603047d88daf1f263f340918798818303e47dc8f891f7e0ac4a2f40bb84ee1bc4332821b09420822047c2d3094216c2032c7290e863cba010c271005e05a403286f10cca075400a86d528d6128404782df05b6087ca678020811f1bc433284a1011e005445385b10592417a047c6f10cc619943229559002a257ca54908b061a02ec047815e81770054378866321160c3418781f4811f20d4213946b094203040d481ad0342586c05d402f84e205a4047950b005e178c0078019176a4ec205fcc1d1a1e0a6466f402f8de21974a85808f02d200540179051082202fa017c01502d2023c0ca95ad03462ea403c8d23036a0e34049802f02060e7c1ac41a3811e108c2088b2d0de2197433286452a1600540b481952b5a068c16c93ff0bee120c24483430181068e165905e832b257cad387550cc61bc40d18277175241443458af90329023e00a808f0f3e1e8411181e39a1e1cac698408f84e2023a0f0c26725f5068e25596428183147411b408f8346005484486f102d2068c03c86ed0cc61974a85801503c207ac06083ed011d07863788169034601e433286450c66078c3bb408fa116023c1878dc683471bc4331865d0cca1914aac950b02d200540d181e904661ec410f80bf063a07cc1119065250a0fcc16d803f00fe177c65d96f10ca606b407b81e115120ddc17841f395d600fc1f492d283470054378865d05ae4ffca6786630cca1914a8581690346088c5758633160a078e07e82368347422c1a09131001e0656243854d090505a613d950b2ab206540b4891f06460c7c00a81a303e905a613d86f10cba05a4a57812b0b8a293a017c1ab035e00ba0b4c27b032a068c032c6f1002a229c331866528d6128403c83151586019455795a702d101964288064834709ec3788015114e198c3328645083a51ac2509655106a078c3d881f304460f3409281a283c716c420e95fb106a422c1a081e3079a0d840d681a303530afc5f3419584f655640ca81a9098a04ac90841a984f61bc4332950b1a7a1224191831f002a06a40fac2ab20bd06a63d0879f083a088c66f934b1a39065613d95592a16247c00a827b2a161bc40d48195081e07d482f4195835209ec37886630cba1994a858015032a0c3484589a517461914047941901fa01e40f585a2832b09ec37886630cba1994322950b002a20d40fa808f0f6207cc1e680fd0329023e03c81b5011d07d632e93ff0556374418794230a5e24f2047c38d0446023c845875b061e15242af930283531074b2a827b0de21974a858015017e))) (q (ReplayFast.packedGroup 6 0x9e679680f91e46127c3178079093a2aea11bcf2d1e6a181c2ba900d1e2d07ce09d935f22c652420f5c1411ee5056661481590572339c169803900f106fe61482bd02b1022e39b808b00760e340fa81bf1ca201f40f5880103e63c4426081112192031c448900f26be37b4094936d2bda155c51741f39ca243646b8802b246d07ae0df81f500760e34045807d1ca23ca42ba93bf0c16224444b9011223a53d46b881f303d63c720f9cd8504f23cba0dfc03b01160e340fa82a7037e07cc79441bf8aea0bc40df82371ae10bc62ba8079046f18bc21080d905e23c7424f82372b290bc624a84a91e5e5624755826305e10a9e78890d923ea35c40dfc02b037e0b4c79441bf8c5e136c21084071bda049415381be857b339c15cc4ab096a2682153c13718c5022e01d838d03ea0c7404541fb8c52127c8a68bfe83ef13043168517093e17c400d82bd229a09f458e8079059a18e48fc8315034a174a045c7370116024c78881b903ee39449cb88991122233c80894f51ae20a9c0fd8f1c854f06e40499397112a42b401882b883ef06e404980511132233c0fb8f1d03f60a9a178c051112a42b475582af0ca24b7c81a41fb898217c40fd86451d560abc7bc42a79ae201849d28dec83ef06e402888911232024c9d28ded00c2537c6b882f11e5d022e18c87371e2206e40498f2902460154448900f0aea07e43028c8d01b2022c0fb8f1d093e138c01c82cd154614dc3908f2f0f0e437c0ed92d122224adc6f641db854e1ebc0ed41f7912a42b4448891909a600c482284952699022e0498f2902461f7c0dc8055112e40eca71850311222464808857503f2323406c8d7109b601e491e8c5f04fe17541978f1d093e0d0401284630cce117c25584b10e423cbc3c3871b21d24174412966703ee4ee4045434184fa0abc919432f892a500a191c4991c0d0c760dc95e086331cdc0498f291ca215d40dc860b03f1016e2ba860703f100ee01d805b28f10c5631485c085e30a94ade8950832b555c662405f80be43ba030caef11223a9202fc3790df1016e3a281f50e72016c86c8dab1d16050426d84ed1c460184772805f00fe09640ca405f9b563a2cb0f91a500bd018612a9235242e502a02dc73905e207d47eb862d21b236ac21b80611c46016c772831504a20964385812b1002108443983c9250a351c083808121490c560a484db00a222448088aef2a82017c38586b511a9016e0a484db04aa4b34a058891119e404402d4061a1b236ac26d8d0523ea00ac18a8137032a1c74128870b0842018218ac1270b1651343168d051a0255e40df81bb0842437c061807f04b20474b0a8acf09125a743c3928480b7407c02d42f180761ce417888b485ff127498f42f18e7223343a28fc885c74a744a0928685bf21dc1f3886c857f181c3078e9280771d1401d4299954632f48884237ac220afa0fdc49f004a118422f866703f5076e43b844110e900ee0fa87390076076c16f82371dca089c03e8e8b046a1cb47ea86cf09c20a649fa8dab0b1605040ba8a6285a718b4095842102b24be461441db8e7207d47eb803b05a63f241718fad1dca09548c4922f111203f48dc93a503b6388c639807e85c73b9428b93a50be230a4711864500fe2d7c63942d385a60b7e7d692c11dc90b4e7728255044e0144448901105a636ac03c84db0056101c62f915f0876388c09b827f1faa1b3c04e827d24650b4e24f8aa30a6e14bc3178ee504aa014444c88cf044e340468282350e5a3f543c393e521be0b4c03f827d06f61a8c5ab403b8e7207d401d8e8b05be54147d69115098200946808d050a2e45344ba8489045a576c32f8b371faa2e845008daa85bf1ce40fa803b1d163f2411b916b1f5908de7e48e8b0c1601f49df8891112e404488e94f51b5607ae83980e7826e524201dc1f50e723f5c01d8fad0e5a4afc24a8fd504a2122c8878daa80771cb47ea803b03d63f2201dc72d1faa08b411b8dab00f200ac2038e2309b63404682811f12fe4ad49988891112a122409b9011215a18bc3c3915f008a09fc06190e7037644ac073803a83d713040f5423789c200e411b41fbaaae224c0fd42d38fde1bfa165c35123dd0afe37f8aa327ca14bc3f7425b85ea3b820fcc1232862096a0acc62d100207e205fc15906be02fa0fdc4e300722a8c1668ce70a7e151431c81fb0ba50ae60639321008a12248a682ae8413071410442b1aada008a14cc299261a2544152838885331b3c13c8c59261909e6367930d054a256c00c8035188a55c48854267818e2342121d22d0ae1054600e8150843f142c44241f583ea087c1d840f181e2008a11bd10f2b122544152919d230e207c968836a8447090c11f96e7097d087e3a281f484371cdc0fa42179cba17c2104c25d04523192089c1e5022507ee4b6853f10da1f1c15c84be83eb2e7479541f3900234a20f5c4e1000a26020f4c49f1545078640988e90cce1192060c6cf232101d641c801500ca1d040f48075011e005441c882f0e52202403f801501821844746929f274a3b9c712825f021a0154448887f199e36b2060c80900fe005494f81e11dce20f412f834305a211d203ac729002a20e40f4882f0e82023c7e580c10aea07ac00a8fcb0fa201d48468e8c80eb20e400a81e1107a107423a807f00ea097c77341e1802a20e45eb81e12106) (q (ReplayFast.packedGroup 6 0x3b72043c05b03ea1cdc04340f780325892043c29b0486021c4bf8895112e03dc856911d27e6060c9b080151de60cec7184183a22204dc00a816d03063a6207bc607099a22448dc89251256334414c4087804e29ac07c80150efa3eec1848e190af6021c38580f7202e3f0a043c01501f24efc44b903b0efa3eec1848e192ac21f4407c80150e82021c7e1433b893a08ac7be8355143d0c260b684e9053601c4014849d264d090e06c82bb04850bee147969b003201a2121c243061247ac07c807305f603e403984cd0c0e15d40fc8f5d04ea257470d810f2802526444886e10db2347a184c24323d603e47e0914f0a064f546478fbc848747ac24e80f900e63b7411583091c36500450f8895026e42b41218f7d27663ef2184c0f900e6055c12182fbac6a3ef2121c689005251fa0fac05b05f60cec0fa8c190e6e090c07c830925f6127c6788562861303e40bf8fc1093e12743a08fed08520c2412887a71fce34ac4e9803d023e491450292b48613349c3a0849d01f23f0401584d100a242dcb0a90b11122181c06480c5044a047c8088fe72662457c29983df05660c245e2424381b2090c24f834309860d1c0d3c4df1a7a069a1a3c49d068e1e9c77a4347893a08aca224343893a00ac77c87410d1208ac7f68fe7256a18bc26f8533282e271a121c0f9005613447e08edd093a08ac8588457256a097c09b80fd021e3d7464b8e1a83eb0bec9f9873701b2005407c802b03ea0d0c1a382431db61a247dd4347893a00ac26890b72162181c1158ef2848718bc24f84290dfe138469e878704a20a445e4904305ae207c42c86812836090a1a1c02b06861a243a08efa86871d047f441f5802a03e4268831d19da1d047e1842929fa47ec1748e190f0250040fa88911e1a300218ec4e5063a127c69e4341904a207c42c922d2c1d02fe624808d23fa09d42c880bf163e475a19dc05b05f6036407c873706760d0c6df80f9067612742618c1b034e0d021a1c49d002a305c18e87a71b710d063d38dba83f309940fc431d893e1e1c27086250a66274c029868127723284a7242fb80ee1cdc17d802b06820d0c74f8027093e4bec723831d12fd0d0e00a8027093e1274013802b09a2166408f89690f4e4cc452986051d3204dc5c8812e85f703e417d833b068636fc9df8895215a127c97d80c726b6359a1a1c61501f20cec9df91b91256005424f849d0e8232fc55d8dc10c4636e21a0c6150a1d0cee6d180151b410bee6a980151aa90b2e27180390a6e14cc2f7417d8d924502073c26d1e4d016e39580e702fa016c16582fb002a365c7a8802b06472e3c18ec77111290c5631291da85f70b2c39b870b062a46ec5c742cb9da2005417d405b81ce05f402d82cb063a4efc44a90ad063f031c9ad431d9cee005443342cb81f205fc03982cb290200541b8405b81f23b447638eb7002a0a6c29481231d9e444471d969f0fbe185402d90031d9a15ec0b68ddc81cf1cac073817d063a00546cb8ed109a2005424e822b08ae4ad409b80fd021e325c707431d8e6e3e8c6ca8ecf093a08ac4ef92b5021e383218ad0071b290bee39b8ece81cf05f439580f905f64efc08c8891201e039c00a8f8709aa2364a9a8e0f026e480a073c2fb277e225c88e80f905be0a6c39b80e71f090bee07c82fb002a0b2a17dc86701f201cc17d90f50a524e0c0148ec70d123e0a17dc0f905e301ccb5042cb9f0e47ac73b417d82fa0b2c0bf8077063a0c52165c72b023e013c4489011093a1d04165801504ee365c73b8fa728aa4ad4214964485974fcc16f417d85960364395817d27e60bc2073c61501ce4442178d3bf112e447430a80f912463e1a175c54b154505f6178829b002a047c07c8599009e22448dc900f124a24ac17584cd0c0e526465f817d09120a6401389591f110bae175802727063e0a175c29b0a5244441758e7285e303e473b807305e20bea18ed3bf237224ac00a8737093a53346ca4319a3de2242165c2cb02fe4fcc18c8077062b1cac18a8d9686330b2c30a80f927e61cac7c396df0b050b2e39580f927e609d473b8f87023e25fc8f588911b2e4044268945504fe479cabd91330d6a0b2c70743158c2a031c8b983f512fe22548568891202200aca2a94b500890bee07c8f871c1e319c83942f1a146055c8028f8685bf1cdc7d142ab984a09cc364890106c2093400e81d103a60aac691831f061a0fbc23e95fd095e201483386f685a713044ce42bd882a03061a880c08573133c6bc41eb899a07aa153c303297a0bec19d875315bd09e617a811d013d08dea0292e8843b03e40ac41fb8db622420fbc15b294507d625e834722ad07ae268966883b718bc20541598e563c92045c2df188d00ee54b8054803f07d401d808b1e5a0e340ac8e5701f23c8c00f807d010a37cc0ed86290a2e127c8a695730d3607ea0edcf2d0c1e26440f58f16803f00ec0458f2d02b2395c07c8f2303ea183c2668f350aea01f49df93c1003e22442448e651aed0566045803b071a07d40ed8f2d01b203e4791821d24c200940ac869b03ed087679680f91e4618b426689911e2e47d40ac821d08d637ca10ec093024e50fc19141db83ea00ec1c6808b046e3cb479a8607099a036407c8f23093e09e401c84e303b64b4414c8df3213a251a0edc49f154614dc166862f192a087486f81db1505) (ReplayFast.packedGroup 6 0x47e43358f630ede1e4437d829113025894885858b25ca04b48d693f1138e0f3c5288a4d14be29846b5838713110526062807701f205246ce80272192134407c80151f6a22448089455234653d439d827f026e3ecc3df8fb8829300545f6849f0f0e0524128829127e6540a0a4c0150e6e061474940c5818a06940a4801501f2078e39b8da08293069407c80150292078c9d28e190d9e324c2358fba83c713044f981e2829313449d284c101f2005402888912022468c39b8e19029227cc7dd41a58c560054270849f0be2069493040c5818a03e400a87371f69031600a8bed093e00f400a84d10e6e3f6c24e80c527e63bb4115825f08ae1c2c0a489df1c55031624e80151a2a344401584d102fe0144b0a90b7216222443a080c50c0a1abc8088fe328aa468c21486ff0566175c5e68859179d078e131825105224fcc1a68ed928ae11ac6ef41b58982162c50041a5801e00943c38d3d09063b0434091f91ec6174c2e193b9283606948df419580b603640da81e301f20b941d780f9032a138c395849d05e239dc39b8fa3098a0bfc7cf808529ce383c495858b041a46e425f92fd009e200c28c80fd149d0d26271803911b25a6c26a9655068719b4a2981768657138c46c9535243a247a17fc4c509c6161410a88e30532284c25f92fd02e22b4441842df8ffa0d620f1c1b500b6078c39580f91f32365c7c38e7705be0444a6542df826e05044718f9e85331874a4341e381b2016c0da82e50e56336c16f862b0532078c7a8429985be365c0158cdb06463b4487c87411f4d0a369209454836b016c06c828d05fe0cac07c82990e5606d4b5d8392853303e43958298863b04ac79841a980a2031c0d442ff851a016c06c82ff0e6e0c748f59261093e17c428b8217004a0b348fc9111248a0c3c20485710c5218f218ed55709c6247c18e826d091d085e24f821685ff1cdc9b083910986138c01c88d923d60c741a183488563009401c828f11b247ac0e682b116950a3602d82ff051a0cac07c85850e6e1cac7e0842b07271d047e242ff80b60a3417f434d84c6099475c42ff81f20bfc3958da285ff0cac015834d05fe03e439593a508d6386a1a6c0f90e563ef217fc2ff004d0cae07c832a851b016c06c8737069902de87786f9051a02da1b2c1270725006e28b9261093e17c43158bab00350d361b28397098233bc28b9261093e17c48a6800f0c7a2004314934f069a56d21cbc391072e1cac3a08fe4872f127c261966d133e107c3ff865b0d8e26b491692e717564b621b2c3650a2e498424f85f1002600945d583970e162e6c44a90ad2cba401cb464397803618a43239689072a2e3c448901125b651521cac72b0e82370a1b2c36507231cac7f04365893e4bec26192e304da1b2432d839507221bd41b2805111224044a2a827f25a63c9c00c80130cda1f1422f82b709090e563958db4872722548568891202200ac656933486cb097c514401b8cb6198428b84c3003635fc973434da3f212d424140b7816e05ea084c3610d92093400c8365069a12d42f1404b8102042417a804a857f0afc7ed43918e563dba1c5c0cf22550e26012890723fa15042304385802a057607c838480b7016c0ae80f9043a00541c2c7371e450ae6397838c82bb057402d82b906fb005450c42b980b63ce40aec05b02ba0ae49b080150e82007a1bcc4210fde0f2215cc2b906f20b2e24f8aa300fa0b2a1bcd36109c613cc54184c306fa127c166827306f10df627184f3057201f42cc8479093e0b3455181352c920d5429f8a5885731cdc15c958f26c20df21c1c273193e5aca1bfc4c30d8e227445d437d89c6166424f82cd1546516c29796b31d6a165c9ff87cd087d0ae615c958e83ef189c0fb43798e1a411c37942b989c600e4968849f059a2a8c97d904706aa150c11a8b8682bb016c0ae82b9002a285426887e5002a1c0a15cc15d05721f943f3415d82ba0de400a837d0b960dfc1bb8d7686ff00ac20390a086f305741bc80d9007a2eba1bccb950056101c5ef415d82ba0de41bec01501b200f41d84379802a285436785cb002a0ddc0158607099a12743448cbf216e3ac4494825120223d7c82e43778e76007a0aec15d15050ae626882b882bb130c3648ec5175e1b24261820102ba0aac0494201804a417c3328271039a4164100415d8aea181c266812320061f4437a825102b90d1e039815705f50c76271834711b100f618e803c86e7198432d8013175608e43b64365893e0d9211bc125083a09ac1b0816507861e3440586d3046d0d963648361069a093425a81d3124d0d7e09c83b686b31b24b3c405b8e56016a1a5d3ff0e1a0d2a1a4c3492caa05da1aac4c321350d2e75a88ee85a30b3c168834e810f130c330808686930c8405e84870d1618fc3a54347aa6a4874b594343aa6a03be07796b2867704d452f431f83a60922184d22d175607d2121c4b103eb127cad94165824a55d201ec49f09be34ac299862513a634f4007803d248a1a2c2308761095e476c2fc81651062581c9dc90e0834f130c24f81a68307049432c4087a5fa1a0a02dc05b03ea090c04381830e6e0c249df8895215a127c9b0877d1fce4bec063935b1de90c269b084971d35060e043805b03ea090c01380f914d6060c14cc7371f81060e07c93bf112a42b444d8119093a432c281914f063e))))) (q (q (q (ReplayFast.packedGroup 6 0xace0028ee88557001471f4299800a3b82146c0051dcd092e0028c6a846300146374223800a36b210ec0051a9908160028da883d700146b041e3800a369a0eec005181d076e0028c0c837f00146cd41b5800a36aa0d9c0051b5d06960028d708343137c2c284be804f131401340a5a97e1602003c2f5014a027c22480070af905be533816e833b09ac1ae909483170494b404165883a09ac0b2417184720d8c0d881d11a460f120b7c5ff0bfa16342c7838882bf02bc188912a80db27ec036415d8b2212fa065c0cb2d650566ab2812f145d03e6271822281e33d9c0f340cba77a073401280f112cd023ea1582aa80db1b240478271096a5454a6b81272b6e5134008806c811f4ef482f891f07d24b92036c271277a417c75d820512260fa49b140058e8a001202dd3ed09e9006e987836b0f2e4072002c01b0b72006c0028839003e016c036878f00360014299815c80db006c541800580360054065806d00b600142238159011e0e32065c01501f2016c00d80cb21b63c92065c05b0036001424c8dcd0571016e00d805b002a2c9466e800480db133c2668f3c80b7001400d84990e6e4d2c79a40278ffa5ae431486f52ab22d242df863b0b89006e00d805b000a126406580151356009c07c810b126a06646538751125646e4487844f0c8a013c08b8d07259d009e0858027088e01cc147926904da1b24b2982492a6a0bec00c81d300da12d4315815f10124c3a0afc4c50dee16fc28c866e82b31ff424c840b0c0a1d446a1815e821700540c540cb800a016c00d80cb0216126439b83dd000a12640ac898b1de5056624c822b0caa1caca0a91811fce097c08085df13be38c2085c10b004e5b9407c8fbb19da18ac0d9872b1c323f049ce8af682171cdc08591eb0f65042e39b8499088e47ac6bd81592301032e00d805b000a036407c80cb2dca33b439587411f823f0c14d89fd2245032e00d80d90196016caab828f04d207348f38b4b0342575425886d10c3a42146f383ad240d032e08580f9000a126406596e51db64c9c86480c70222000444a9181215a22a40b740cb800a042c00d805b01b2032a0b7c1a521d9032eaab817f09ce126414791e911b205c40b6816f0e6e044484c91810a06191439590ff2b3a1a04343861d053214cc3f0882907a60074065876d033a1eb4879833f0f2906960ee804c83430a3c0e688d9226657549974159917a5b644e3410b8036036439b93d50e563a7c80b87411d41008636484be8037016c002849901b2056404a801503d6008403b801b02161cac6aa94e70c1e24ac85b91b904a2013cb43811710123622085c0150e5636ea00dc0150932042c128964d089a113c32296b90e560b1400d8aec8043126404a801503d6076c1ca8499012a00540f581db25ae1cac01096748333131416f415980b6001424c809501f200540ac872b21b6368a0acc4990056307ca2a827f25ae02546e6801520be5a2204cc29911c62f2c903409384622d3a02dc00501b2016c66e80f90932005404a96e51f6a14a404c8093099a3f6a04cd6e5002a126404a80f91f6a0a6c88895eb09d205bcace86871b0214cc3a08fe30c46488c82987af0bd5016e02d8737000a12649a5839101321cac74a81590caa49a47774159893253ea04cc0f90e5658e2049ce93057e19f43a840858f5e5b5202dc0050e56337424c80951b6a00ac96b8c1f051a3bba00dc099147d0016042800506fa021479c8005810a024c02d801b070a130401c86cf054a4c34500919d00fa00143c2401b80b6021400d815901f23c9439281a482b3016ca82801b80b6024c042821d2aae138c26080d90be2085c24f84f327de444416682cb0342066431c801b1ec63fc2049c08500b6056400a8a15002a03e40da8f232a0a005406c802b1d620c8c3a085b90126187c00f41b5802a1bf41bb415980b6021407c807902b235bca8280f91ade356411a849d045622b20acc15900b6021407c81b5004a06fc93081a4837f1b541bb41b580b6021439b802b0e563d04759832319de024a0acc08502b2016a0d2d29f1e450656095916e82b303e4889815880b7021402d8195002a2d420cac08500b62c920c5d1eb0656436c1a4418180e60b548e04149a3865892062c2652c3102160ca801501f2062c02d80c506e2005429481490e6e39d47ce849d010a539c706892b237206040274149802a14cc39b8f970f1e05220c5c195018a03e400a805b0576062c01387371f6a27fc7dd8085036a38620c5c2bb002a4d840c58737036a3a4c15f8e031fb5062e24f8aa30a6e148414d9111026e13a401c848326c200540bb830d0e6e062c28b85f1229a03448fc85710c0a069408882e0834b3a645f584cd24e5062e7498e2b010a3f6a0c2c4c11401060608b8d4e818b03e40ca801500b603141b88185002a1cdc7cb8d951cea00ac24e8181263e1d04a1d8f9d1f4a18149cf418581f200541b880150e6e3e5c6ca862b005606147ce818b04a2005427082910d9e4fcc5e4911904963b3c00c906f064606fc385418b893a1344028874108d63e94706842906c9061600a901702932f8c7d240c581f2065400a805b01b203140a48185004e078c07c801509a200ac39b849d030250ec3a0931f03163f0c7dd93ad299506160a484c1018a01dc00a84e1093e17c4930914d1d82003c00984830d02) (q (ReplayFast.packedGroup 6 0x14a0a7c5830725017e02b85df079e11ac5f5814f08fe047c02f837c829f00542ef840d079e136c015805700ee013c99888972076053c1be85751cce0e14220813500fe09943ef81f914be175c530881f10b21dd41e544418bbe0f3c0278891202248f413f846b17d6082600a840d13be282c1b0839105560824885414f8bbe0f3c00a840d00ae013c4489011247a2264467802b09b64cc40a6814f08d62fac224844100ee014c37d805f00fe09940218489093e5b3c95a81ed0192082c2be919e808701fc28b84c1229a117415592b90c8a125c17a81e700862a722f1c1110a7300ac29c45df822200ac0639327009e225485685d38d6201121d5c4110982145c8a6845f057e0044131849700fe04a4604936d100e4eec1d584b28b430e442aec739081911a600a85b28797297c52d8fff149108de11b807e8373097413181b914163ab2173c0150785083e08b8d648107015c26b8082808f083c26b891908d24044173901526e2011ca3083df01520cdc31b43c9894215c20b4d0171021050611a82af14c5014e00a8141078616842ae81410ba654941d2862502fe139401581691122225444b90ad2076178c1dc811f0bbe0f242998c3b00a631ec1bb93b90af6169c28194e5091240d429e43c9a15a246480883c90796172c01583bf28d610e426b901526e20cbc822933705c6499410583df015a08bc04086772935178e80790110c4a16142f18c3b11c60ddc4e385e7826e44a22f1c3bf28d64d1a0b4c04f02d2271a2d0c14100560ebc06390c9112a42b402285a1045a101a2d0c3af00564324448900f202203fc2d045df8fa21f5ca7e83b08ba71ce420345c5892a32022dcc6ab008915760a083b30282157423585a186ee05a69f989df058a167cb4f807f101a08ac17a81688abb16b420341a38c2e4dac0cb81a30f5105060a0802b00ae1574272849b264e4d2c04a840d07ca102c3128585045a012495a8887138e4d1c61d84168abb050402b841109b6157424d846b25ae4d2c04a836b083e0f948fa840b0c56162c0938e07045a46e4af7805d00a212c4a83455d882216e4206414182821574144849b12c24ccc66b81b88abb00ac655849b264e1702171d371202a4cd445c9460828317140a082890b4246ac65583fe828317140a083cf26ca0f5a0a0c5c51956126c171814113ca15741be42e393ca0e441be82e30a51171665585c50b820a248fa839309b6171e315904109364ccc48780fd1c0d1716015849b264d1706b6d83908b73126c4f245b78e720b7a2dac7af0ae100ce01984d7202224649b89015026e09fc66a45b38e6a007a1f0c735070905060a083e082c309540b080448b5f015c10045ad8e7a007a2d1c7d90fbe0f722d0c3b319560e4a2cfc64f0ca20b122cbc4d7087223b435a94ba817f056c15680d9017d0ba6a7e842905d21e048fd807f1512204c24886cd0b1e22446008957202257ca2c1c2630b05164e13285288b074fcc15f45818102105483b88788afb22cc95f456da35e08b48dd94608acf1f7c3e9456586c21e722afc8b30721155e2c584be8aab26e425f454ba7e6107a2a4c96d03c114f69f982c48a7343ac25193308a5741ec02a452993be01fa292d41f2959050609c81408a3b0a04459897c816f02dcb6b450f8df201fa286c07f08fe2e22280c721078513feb54832a89fb03a4b59415d8d9225540ae84fa87131e941c441e1804a0782200c25f080113ee1388f4283034fdc0c040758b9601d20c6c763031913e60e8931281d7164c07542958b1a0a52072c30f01c913d62c98f02886b046c21a44f389861a0a277c4e70fc113b60dc80508633043c18c9400817f164405f91d689a35a9c25e89d6899f21d49458876899b0ffc39383e4895b1cb4205435b8e9e0d6a24ec72d07fd1266af7891a87c30f841e7449784be2e3c44c8895119e22a40f2ccc31ece079413c4007971e4c7400344938e421032248c26500a905060a0834c80431644010432186421a2ca2e425b844e0aaa002c00504b50abe00282ae891f0014249448b800a54ea241c00511f5120600295f688ff0014b14447d800a30ba23dc005185511e60028d0a88ef00146814475800a3f52239c0051861119e0028d0488c7001467c407f800a01fa22dc00519c1115e0028e8c889b0014608444b800a33fa224c0051895110e0028c6c88830014627443d800a343a217c0051a1910b60028cfc885700146284427800a304a211c0050c35107e0028ee4882f00147d64411800a3f3a207c0051fad10360028e8a881700147964407800a3c42202c0051e5d0ffe0028f2887f7001464543ef800a321a1f3c00519190f960028fc887c7001467b43dd800a3f321ebc0051f8d0f4e0028fd2879f001474443cb800a331a1e4c00519950f0e0028f8e877f00147bf43b9800a3e2a1d9c0051f190ec60028f92875f001473743a7800a363a1d2c00519990e8e0028f90873f00147e84397800a3f2a1cac0051fb10e4e0028f2a872300147284385800a3a3a1bec0051d0d0dde0028e0886e3001469d436b800a388a1b2c0051c490d760028de0869b00147104349800a387a19fc0051c4d0cae0028e12864700146f642ff800a3eba178c0051f550b960028ed485c300147d442df800a3c7216ac00519c50b2e0028fb0858b001476442bf800a3b8a15cc0051d55) (ReplayFast.packedGroup 6 0x4fc019817f275211f423d8349007a25fc1958891112a404485680f680c300cc03080c1029e04fc019801508d60f5c15f848b04c610541a881490435053e060803300760d341ae84db138e098c328823d0e6a225419f90ad0c5e1084015822b285e25f4022900b026e09fc06181c50d9e27340de40c1806605a4060825d08d6053a060c13f006608f498c889107ae403c060919882d30d340b4825d27e60c8a0b4c23d112240446f2923c82bf11ac1ae414984d6425209fc0530dfa00cc0a4806180fe057c0b4806104ca08f444c88cf112204fc15f416984ca08f444c88cf11220d7409fc22b0ca204fa0afc01527e616ca0a4c03300a6005401d8d290256201c8ef85b3029211cc235842c827f04fc5778f79057d04fe7bc835c810700ec31284e500a60f8c1ff803d05c212542e29189097a4e8a03dc4e50b2d017e13e8a488067005401d805f00f613943128c3b0b2200cc20585c5082d00ce01d807b0c4a13942c891fb1876017c041897f11221b3c01982b4827b1d0c16540838076014c9d2805f00f630ec1ff81b9257e0b8203dc0570076017c03c8053274a005403d841108ce34041f2840b09b6047c4bf822d005650bc4488895112e4ad409b9011215a40ec2448495247a011420b827f01861e1c367809d00fe43a4621836702be103a03dc46900bf014c01d93a5002a017c27286251876164403d83e5082e047c24a876480f7017c01d93f323f6164c0288899119e583409e807e80bf014c01d93a5002a017c244807b07ca047c5cf854a80f7014c02f849f01061224156803b274a1bec09f862f005601ec9f9859300a225f4b0a88991122225406188fd202242b48d18049026e02a41ef820b066e528c03f9391050e40d446b8443119101ee9f9813880bf014c15680d900764e9400a817f27e6017c208847708960f9420f84db023e25fca1788991122225409b814d119e23f480890ad247a05a4015822b008a030c064807b107218bc21494a30dfe01fc3e8825f05ea077c1ce81c70ce501ee1f2897f112e40ec03d4169802a017c029803b27e6107c9d283e512fe22548569337082d01ee2078c43046d017e029803b027e18bc2149611055a03649d2801500be13843c386ff13be2f2489d834080bf4fcc2c9803b027e18bc0288899119e277c03f805f00f60b9202fc05123722ce402f82be827f4fcc4ef807f08fe09942488899119e04f639a82b300f70bd403d413985c2522c14c40f7892a0b8a03dc22b1a81017e44f8c5f1236222426b8495208a0cbc2e482210baa2c5a01dc0f7002a168401d801500be014c03d813d06d6105c09c9113076e0f9209ec739007603dc19181390bc501ee01d801509ae01ec1b58139020250ba03dc03b01ee493499f8322807700ec07b801500be01ec20584170a6628243a1840e80f700ec02f80f70e720b7c2998a09027d00ee07b8015007610349268390807703dc00a813d007645ac205403b827a04642cc805f0b2203dc02b807b002a05a412e94a50076224409b901122ba405413f856500fe123c2188811233505a609e81190b32135c02f859101ee015c03d8015277e50bc44881372022457480a838d04fe1f5c2b2848f17e904f600a813d03120f9209ec16909ae017c2c8805304ba1b3c64991af12fa2264448827f11fa404409e93708313110402f416981ee017c22083fe827f1cd41c6413d826e1594107413180fe04d41fc8a5122ee28ba07bc0f702622fac02f83cb06fa043c00a840d00ae05a403b8015081a405c9f9826b070a0aac84a87d704c612cc1d68a94826303dc029805f00ae1a441be8015081a277c03f81230fbe160a07bc05300be005415680d900ae0cec07b807f090604f42cc8131027e01dc0b4846706d6105c957849f1a5642a40c4801927d905a62cc8131090601dc03f80150fbe05a209fc05f067603dc03f8483027a005499f836b04ca529401d81370bad04f602980150a5a014c132805511224044807813d0ba604e4a179433094609fc06e8351027e449c695413f89ca27d4170413da022139459383490c3a1614a6240f78676014c02f8015027a0dac99f80f7082d04f602f833b0892017c19d805700ee10d408c85990b9643240978895112e42b488e903b081204dc09c813f027a11f423d832b0056031c29980450d7e295c11281a3067d10262cc812f00ee046452290a9018e1024517443582324cfc21a81370a724efa2ebd33f0a732244808901504fe1efc39a833e8a5b0dac1f29113267e105a224c52d00a6112421a85390ba70d24889832a8a5b014c15680d909ca04dc09c84730692130430e85850a2e481c2fd88070a5a2482224c0fd02020d242608e60886b135ca17433b80a6017c00a85910892277c03f833b0ba6105c9df8d2b0a66226444b80170032282447e911d081e30dc21a45d38892017c4ef807f0fbe04642cc80570b0704d403b801502d10cee02b805f00ee277c03f8449023216642c8801509ae160ca17813722ba204420787db0675160e02b805f00ee277c03f8449023216642c8801504ca1f7c01d813722ba204419d420f80fe00541f282650b2244fc8ae820e8893017c4ef807f002a11041f2826500a22254856802b264e031c2e944418d22014a107c3dd06a2083a094c5910c3a04a4457416982d2297a07bc0f71a550f2e02f84e513ea))) (q (ReplayFast.packedGroup 6 0x13c63e8396815b135c21c8891112a404448c88ed215a468c19785c9208a0f7c2ec80ad0a4e084411792ec8017042403f811d001619e424a8b288017024402c828505060a0406c818b021201fc005827f0e42119c205841f082e02e48f380250485002e26e802b0e425aa41158b8f04be0bd423b844b082e22644488895017e00f44679011215a22a426084110802077c0f391a3008a0f943bd8505001618d40a680c908b24062084c18b00b20a0406c809104fe042439096a9095a105c135803d082211ac0c1836a8213062c02c8281012209fc0af94df123646e44bf81090816107c1f291e70a2e18ac18e415f80b20a0406c84dd012209fc01981b102be09bc6e8957b2872091c25b86b509621b441a881c305aa0cac916846b06320bc40ca82e08387009424f81f51a7a070a0afc03300b209fc04881b101b20ae4172826b007a091c15f836102bd06c600981cd057208c4172826b093e516c25584b70362117a0c5c05905020364048827f006600ac364905f031601fc13989011e4e09241a8866d0416224444a900f123242b4a6f821b206a0d748cc81c884371b24139824903a6004c00c8f2706c6130c244846108be0adc24282d50345082e48088808393270414c418b823a013c02c827f20be0244261828101b200ac448891929be02fc15c823105ca039c969849f034e004c0e982bf25b248b4235836906b902fe44a88a9215a2264467822b04be0bd481a840103ce12247b3409180b209fc01980bf03160a040488407248209b496986c9058a13e40e2801903a65aa411583bf26d20ecc235837727b601fc5c7825f05ea52e2048c059017e062c669828104fe10dc015849b25ae4d2c82f8299057208c4262862b25a607140e98cf500fe04745cd80912131062e05f805904fe00cc1d192d720be0a3205fc059006600ac05f847507460a2496a8404817f015c14080bf0e4232e41e140bf89ba015c2058079080e171c1054059817e13740c58059038e14020c5c0bf09ba457c44f91b912fe228448e805902120f9468093a529be0dac20b846b007a1042084c97f005630d40628051101a013c06c807f04a203f44e393a5099a107423182990cb2062c01281cd2b920a2c17c89b2817f016401984750e7210141448053017e11ac91e8365113e4e948dc897f072d02fe1448053006610bc1cf805d09ae40544be889f04ca098c8dc807f051a013c05f89c680bb0bfc1cf94b10079014e02983a280b300ac00a805d01b204240d08891112a40444888059202a48f409b82ff073e238c01e839724ea0e8a0d0c01512fe06841cb410980ba036426e915f113e22848dc891d12fe537c0e381c907720b8424f81a725f60f5c14c846b171e0d2403f82730211072626e915f113e46e40d0c21f173601fa02ec1a109121fc40d08489002a08b4a30805d11120e7c8dc897f03920e5c85d807e834300540d0821b0efe0bfa10dc43b113e46e44bf82208343086c0d0843b113e46e4110c1c900fe087c156849c843f18acb6288808343086c00a8397098a08b40d0839f08d601741b2849b274a0e8a0d0c9d3103a4d740d0421b802a00ac08f897f11224044815923d29620e7c11681a7256a126c1d1420f810246644bc887c8417126c9a587211e69024644880911129071e24d81c6813b0d84ae3809c812342b404841c9823a31a20e3d15f2182227c8dc890f22ca013a0dec11f0d5905c661282730d92144c0d18171245a4b9c98d81d30a4905c613986c90a361fcc11c817103a2371c18041b98986117c1b9845c834709cc36484c329da06c43384189894e1ae435d85a70a0a087a0b4d267091a2fa20acc4752d82105a077c4e32a6a03bc46c414f9e9a051e26a807e8287115cb6081ec827f04dc05d4139879e0e7c8ff82f08263555c27195352d3623641f58177062202f4336893c803701cc8e0826d2a6a5a6c17d801902ae006a07bc07d02b10306ae283be81071ce423a407b80fa04c2030c2c5077e089c018804480bf1b7c1e14047a04a0b8201dc2c103be09fc6104033802a011c680803b00a6017c01e841709ae10e4015803306d6112c23b8081138e125403083e512fe50bc5cf92b5165222440a38143045e089433b81c910f1018602986fd00bf00540238411006611ac1b5404780f601fc1328033027e2a24029803b00c2005402b8133047a224402380f701061f7c2bd802b00be0ba41488811137e1602023c03300a600ec030807b00fe099411e8897207622448079011027e04cc544862509ca005402b81d50182011c3ef857b0b4e140c01593f300f2167440885491046179c533405f80f2017a03dc07b00a600ec030813f006603dc0b4803d0272094412e826305720d7417286cf052200ac4e380810af610e44ca413980c200ec029807b027e03dc019823d010615ec0878895215a05fc02b802b027201e41578235008a29b452383bb07820ea41da8a71150229cc53a832d0fae26ba09cc14f029103de1f1803d0271020e9d4835d007a2ce4195407b80a600ec03080c101ee265c12e803d010615eca00889127e60b7c24a807a8107018409f93f3010503de029803b027e018406081d5006608f407b804682d31ce406c414f86a21052023c895215a224401583e3007a271c04082e10872125443c8047165103de2bd82bc8183014c01d80610b96) (q (ReplayFast.packedGroup 6 0x88636795de84370e8c10d821d85ce098c29e421b874607d410d80c7075e40149c1813702ae0ecc8e6837684370e8c0288895215a086c10e8044843f1844912421da7e608ac162421b87460b9c0288899119e000c9f982c50b3e40da105c20b04a2095412e8259058a0b9c108c3c300fe37440fa89130d924d141d1817f055a01f41d295252bb60efc271803920e604dc108924528465674243853b0bdd0846364934506ee4af41db83b88417082c17381c68417031c02a8895215a05fc156807d045a011401481f5261a1b7a005c00b09010816005844c8403002c21341538016054a0fac00b074d07ae005837083c7002c11141df801608720eec00b0409076e00581ea83a3002c0ee41c98016076a0dfc00b037d06d600581b48367002c0d941a580160692033c0671491071e39683a2838748c490341bb8cce114c59a408383761cb404141bb88161c84202406580ca00540dcc7430e6a102a0c9c81909b21844b4c40ad8016277c0a4901706e2122c1a89537040901c62cc817f24d209b40638115015a01c426a807f026a064c17282f504be2c6a0c9c59902fe005403884d5026a01fcb4d826d24d2138c0778019022a031c336945b090e12242a7936715c6097c162407182fe02b4b4d81d303a20064a9a801500e2064c27188d926d20fac1a14193876e0caa056c01502fe00c4b609351015a0e8a038d69b00320054147817f026e236403884e7027204ec089c3652d820caa020c17f2192224444a900f115201041b5929926be466491083c308220d4409b936112e60562020d0c9112e4474063828f02fe010423a96c1082e00e446c8a0f026e104430581928083432444a88a9215a226446780c727e6277c20f807f05ea097c02081130b724c9a0d8c35711ee100a0d0c0311809062eaed83be830749a41c0840682e31c841cf40cf819e07040dd8419026505960058509074d037609b900f01b9058600581e282bf1cb41cb414d841a13140088ec482530c9418980d127ad04963968474823b031c05041098d9209cca59410382e206e207fc53109e9014e092805281d7244493a40d5a2ce0c7c3b64061880e031c030409181220aaa05fc4ff06b902e60e6841d241207047b693b8812b576c20b408f84be01fa02cc40524920ae202bc10d009d014e0b283610ff603ac1bc916724f1010e08182008067044464e402b8d6e09948134011842a4bf2005c0430066002c02b889120220044063845708760e42008c0110086015c448901100a62254856802b26b1014e029843b080d015e021800b00a243242af404380560044005805900a60ebc26e80c726720ddc02182c50a0208ac047804504fe222448091b90a19010e02c801100160ebc015805309ba4ce41bb83a5055a036402b807700664b241df808f04fe4c9c13481cd23ce1224a4284b70da20c84a748042811f13748d2915e80b300ac019800b00ae126c96b8095264e0aac22b84dd2482071a021c26905b10046019800b0056016405c80bf0222031c008828d080a089c0b040118016004402c80bf018e02e401584c30066015c06a82b901fe0ffc1af932706461224047804281ff0ae41f380d90a2e0abc022922b11120b7c8dc849f0372143206ac00b00b202fc063802b20562284856918a817f00cc22b839109ba147205cc059002200cc2d7405980b2227c8dc897f114242b40158011001602e41be83d9018e4bec022822b053102e602c88a1215a227c8dc82ad01b200ac00880330016145c8a780b90856115c15596a9206a14340f68489037102e68d280598056004426180330016016422b94f5073e02b41cb8517229e481c146880900fe02fc28640ad818e25fc9938895091242b497d804504560a3202cc00b00ae01dc00884dd22be09fc02c4091ad5207b202cc1030d9209b427c9502802300cc005801100b211d4206846709ba43241af889106d6404407f840b015a03548af841104fe024405c40ad80b2002c20690c91122404407f80ad081503fe019843b08e902b602c8011083e00cc23a800b081a432444a88a9112240441af836b09ba047c2cc80d5018e50bc8af8411026e09fc2c884d100fe04d498a827880b300cc00587210bbe115a021c49700fd004600880330016015c02c807f04ca031444c8891119e2464056807701fe115ca6f8043093e07b207fc4c1018a2254856803301fe1c84146802b017d03fe1ec914c815b0044019809c80b300440198059013b1c841cb40918a265b3202cc0330016016402ec49308ad016602b800b219222448079011022200cc01580c7264e53d407f848900b204a41d540598e420d92008c033001611d420683e50982031c9648417093e444c930914d0822004420f846b092e143c1b5400b8066016413f8091001602b4115810908ea203413186511132224459c88cf202201740f3846b18be0bd41b28137013a01fa084c033001602b4217809100b209fc01584c30342225405f90ad00fe40d424481a2815b00cc005805904fe0a34056905f08e902b636a8091001600cc14694b100b209fc01581091132225444b8601215a40ec0568489092a453417f805d072e00f4235811f1cce0d94abd807f04ca159c35a91e7003d02b60e68033085e52c423c824104fe15b420280b904d2479c27887630ece12dc35a84b1038602b417f410992fe) (ReplayFast.packedGroup 6 0x4e0c273821d0b22433c0d685fb0a4246a433a8055043e224448c813d092a0b7a09ec0390052081c238813c843f01544488895123242b42378049045a0b7a10ed0f10032464c0c4826f18aa058c4b9948903fa139c8d6862502dd062600a81888427036495f845a83fb00549c190d921e200e4173810d821a101a01fc03f078a01fa0fdc11f07b90796411816e839b0b7c19184392c4d06269c181630c4a570c8ce897318aa006401b9193054609f41d083a9277238120adc04f237646f2071d5570cb6411c190868b0ebe444418d84f302ed014ea52903d29e500b610e802d00a6077430581de80a7087410f802d02b613a42718237003d00b610f821d02b612dc25a802d09d2138c0298189003e0ab4b1d81cd01c506262338189083d07362458575088a0e4c8e082be8313060400f40e3851a12a417240bf86220c3c1c54053805a13a4271821f00a611d405cd6a9082d014e016805303aa13a427184b50172043c05f83648173111423f4053805a13a4271804f112a42b4390933705fd00b610f821d02b618140da802d00a607d414480e280a712ac0da811f03b607341318055112a42b40d9817f0172062402981a5044e48ca0c4c4ab03b6047c0da826300aa225485680b903ba15d410281c901c6098c02a889720762254454889911fa233c30082ad031107361318055112e40ec44a88a9215a226447e88cf0c0207742ba81b3040a07240bf8079055a0a240fa80b900a60626135807f0fbe0bd40f2825707360e74064818907a257fa029c28903ea098c02a88972076226430081dd0aea014c03f87df0b4e140c22f825700261adc88c81e28173127c99b81be80a7098c0e8820100a607ac20a835102920892016c11f03ba15d40da81b3096e13240e680b903f6093482e802d00f210a49f982c9250a133c0fe8873077a52fa0fdc1b504d2038e2d681a4817300940fa8165086e0a240d291af037a07ec697402d839a093482e83e906a207742ba81d10402038c03f934503d600b405c841504ba0692071c3e906a2073424882650fbe226447e839b07320bcc1fa91311a36084c9dc81c101c600b212dc7390349095e2d38f670dc5090e178860b03d908e63968456843f08e410f84e3002a090c17f82478e5a0b7a121c239043e090c00a8405048e5aa415c424791d6060a121c0152bb64b04146838111d60e8a033c27100ce417a120d5db059508e610f84e3002a087466782378272182c0a1421f802a08740ad84b7095613ac0d9821f133e01fc09181dd03a2080497183590c8a1f443f5822f05ee07d2117c49f0cb60c24973421f83a208040d2811f009e03ac44c889503ea233c454849f25f6076c12a8227020601fc078c2f501e21002081c49f25f6040a075c04f01d6225210ec15b09ce137c27281b303c606fc117821d09ce13940f184df037e00c425b84ab133e01fc091821f046308042b181db2d6e2e22117c4e7036a1394112c72103c5056e0ad84e709ca078c26f81bf0b56537a111c1e3037e00c410fc16903e90876aed81a482b718242cc88390112077427182f1043a0e7c0ad87230822576c112839282b718240ad821d1072166404481dd073e055c271834d043e0bc20adc61709ce137c27281e303be06fc0ad81eb043f5adca00421d89d20772108c25b072106a616a83e72bb610ba048c09108ad05e62738a12829b00540f140338066077a072c767216902663d796d280c3555c16a405b89d20a3c07291e9203a01bc00c805a800f031c0038b8f264e225400088a904f100ce030805702c200cc28180c70222465c02781bf1122225c807911d03524ca40da814d03d605e40409435091207746e68098829b08040e8858b1a3205345cc807f03ba087c0d9417983d605e4040943503b906a6088804f112a244400a9041036901869b28057843a09441d780610746015c16281a904b20974108421d875e044402a8895215a031c004850311520474000804500c20e8c02b82c5045a06a60fa84070e4249a41e140dd853613a487a806f278e00d40b594ea80c30b9c02b82c503ea56249f984ed080e01f444a914b215a037202bc1f50352018413580570292277c57f821d00a20d441bb81371122403ca6c405783ea01841d781a92a4a0e8cb608721077e0f0c02b84d50261018603081c7080d018620381d5075e07d4173825700fa01448a58895215a01820d4c07f0012140c1d7825f035107ce30581f281831cf439882e7074500260048407038e03041d981f5044656041d842238012101c39e82e684371cf4203413f8daa16b2060c009080e03041e185cb0b59043692683be81bb46241df40c1802a0e8c004872d080d00260fa821b00120ebcb608721077e0f0c038810b0771015e0fa807113560ee2004c22f06ee086c0fa807301ba0f0c35b80c100fe099408680571122088c80781f52b9a3d6c0048993077e04fc9a940c1843603741e186b703ea01cc11783772a4a4f541d984d90afe03041dc812b138e013c4c78ca8818315fc26c86b703ea043ca0088911b0a03048f040dd83ea01cc11783772a4a08c49ea83b3046e15fc1dc810f280254d417d889106a2037211bc62b155508c600d81f4845f086c0fa8721078608bc1a383ae845f086c39083c303ea47fc1df84e32a6a01c426a88d9243a247c1dc422580e60bea111d6350765)))) (q (q (ReplayFast.packedGroup 6 0x6cc01087230369008637d800f21b642ec82f8215037e01fc0ed825f06060bd4aed81a525a6039c136801d0026074c17e8b8d04322e5c3848b928023003c0d98011001e0a4439481e28023003c0d981a50e621cf40a681b4801f04f40109637001e011c024805907da004420282ff074640949de828c80230044b1b804900c60b7c00788f080c7012401087310481012609e80590042058c0414047a1b22af41d8400f827a58dc02c84e726c2003c2c787c711de0252007c13d26c20164b1b82950c4a00841f687a100c6058c273883122020fc40078019049e12c48638389055e011c230854108c9011e29084b10c760adc354804908bd004602c87a1004204f42738047013616149fa87c71062440400784c10b0a139c9fa806300420a5428b9207002211940ca91588137011c09e83972c6e4d841ff95db05c1011e02c8021027a058c023808380724404418858f0629011e02380832c6e0ffa041c13d0b0a188486685212c6e101416f840721b20e3c05140478106026c02383b88107008409e805907da026c04140a3898a1264984409b855a00844d590d901820ec2041c2ad07724f2414c4059827a58dc04d840500b21c842054059813604f4b1b8063052a058c31295c314ce49b42fe853321220b7c018808300b2101c2028c9f04a20286b5b823c80b3016416f40838b1e12f41c48083080d026e09e81630c4a17f4936858f097a299cae19637052a018c396809b07120e8c041c08321b1026e09e86250e5a058c2fe853305fe4b04146408382aa4a82010c02100c7036409e872d2961008604d80630a66172c0bf81631072189c2a285410a860084b1b82af046a028ca35851b2b86139c14a813d0142020c0bc86a906fe1db4230800f0026572cadc864281472dec5a98af516ea0ce40548423129e25344b888b71686212c0a98b6516fa0f548408b6c813758dc03185330042189c41c816302fe172c04d80a3055e08d4250946b16f62d4c5ba8b730846253c4a68971116e1dcc182830702a5028e04d963700c614cc01081630c4e570c09e84e7055e028c25784c3239e033c0668570819f148402440a3804258dc157809b00c614cc14a852102c6189cae1813d09ce028c354845d0912033c086c405051a068417f40cf848e317481040a3855e148405180498912043401881250092222444391b9123220345738474814708d422e88a70b61026eb1b80630a6a14cc14a802102c6189cae1813d09ce15343d78551055e08d404d946b0146473c257858f02ba1172051c4e723890286261808281372bd45b9809b26822d92031c1630c4e04f427390c70bf617f4b1b84af104e018c050803922224d842439047014600242b590d906621bba051c13d02c6189c050911127a200e4273848727fe4d8407240a180c6058c31385fd104e139c2fd858f027a431cae180a12b964ab400c8037019e1ebc2b7868f09421154321922c8143058c31395c309ce018c2fe88270bf616342c784af027a4f44b1b90c72b7202843d583310eda028c2b4851f01061aa437740a38ab21284051815da5ce020a092c2b92bb60a32086c2ff017f1c8420b40a386661192050d5b90ad615bc25084550f11018e0b186270bfa209c27395c30199017e5b58b6906de2dc2010c063017e008406c9525055a4362010c0bf0042017c050854500c6058c31395c309ce454403991f5014502fe05f802100be018c27b89ab0a3d02fe0b186272b86139c010805f014215143ab915100e6018c281946b021a02fc84c8406817f008402f80a10a8a0434031946b0a0604f484c80be821b271c0fb847e817f062c1d140a3821a0f0a050c53300bd018e01085170042017c09e854125f6146c29984f702c6189cae184e700c605bc4108827071247f43b684b12b4256e4347830f2559008602f813d0042453c2999637012b0284205809508e902862db8721249a1012031cc1529624ea41f1845b1e363402010d6370042436400440218042058c31395c3190600d482f8dfd00c602fa010d3af00e6002486c8bbb004202841f1402182c6189cae1802109ce12bc8e7805f0a6a14ccae580cd1bfa1ebc1e44021a75e01cc00490d9052a058c31395c309ce05e401086c9024a13ea02fc1630c4e570c273941727a2431c2fd84af0ae6163c2c6963700be028c483800921b204940ae40cfa7724342051c13d09ce0bb4a5893a907c6028401c845b280222446c2919102ba3402050c769062e04f44b79369004a116c475952480bf189c0b184e70bf616349e880cf00be1d5c4b780250a3d017e050813d02c6189c9e89637019e4ebcae584e70bf616342c78573095e431ca0b95c3014604948fa805f23fa48b49b095b92b41049613d94230de5028e2818a8902be01fc12c8055112e40ec2d387df09f60492050c1630c4e4f44b1b850309ce17ec2b984af282e075441c817f0b960ffc191810f009e225444b88a920764ed42d38423129e2394050807f0fbe057420540a186da020405080a301925352067c62702c6139c2fd85fd104e00642c6858f218e4f44a0b95c3019e37bc12740cf806a00dc01c8019001e018c067824d247e0bb4265942323fa2fba067c251019e084c193413d83fa058c273948918aa062409e862703c904f6152951b21e200648c9818904de11fc00a825102c61b3c01c8029002e) (q (ReplayFast.packedGroup 6 0xa4cb0881c127720a5c02c82db05ba01bc01281f1095611942ad8460808f002c04d8047010e127c0f4853700ba002c08890c9112e447405580ad80820f92055c00b059a00e427182ad01b205c404e860b292204dc88896b5052e4dcc3d7830a810f025400540478016018415680d9008e02ac00584c309c6127c0f4852f0a7e021c22e404780160184261809b055a036405684e3093e07a416685370a5e0dfc04386f311de117405d8595245a05ac3428046815b002c055c143015301c4051c00b072e5b04170409b8016139c2c893612d66002c00780958286021603b87210d820bfa030c00b00c25b0425d842e80f30184b60842e80ef0564005405980160a5c2098df68093063c5284047810a0c9a021c11b092a09945c086a514a900ee4d5800a8067002c00783c72d4a2522008ca010017002c02480108017012400581e3007606cc39881a48017010c0b080470ffa1314019862d2096271c00585030a2e32740fa400b801600ee019804302c218ac0ee8047008605840cc80750365002e0218161008e131401981dd034a01e402c862b15564f34005807f03d6473404080550afe04dc44c8891112a2384467900f1152463c1a893bd03b6089c17a8279130e00ea02cc1a5008e00cc021816104a2096403f812b13a9011e0da8049044900ce0218161008e0694019807f00b202dc0f5405981a60162019c07703be07741b68117006607ac0ba813b025a2912041d35524b500ce0ef804903c6045c03b81dd09b2010c0b0858b006606d435b826500aa224439181b3018e020c04a80b1016a18a4abe92850bb902564c688ed012a55f451892850bb6290a04ac137017a14ac2e68a388107077c0ee804903c6136403b8117006606d435b80c704ca015439181b31122020c4c688ed012a04dc0bd852b07e6173c52140958092078c01981b50e4606cc0ef80c700ee077402181610c52020c51885d11475020e02181610c52012402381a501a20c343d78425251900ce0218161098a077c02481e30066031c0218161098a4a7c0ed84972d520252023c1df03ba010c0b08047036a1314041807f04b24e5c08b8897223a026c2c580332926145c3088b990365026e0ef808300fe077412c8047036a0ab403b81eb02ea04ec53282710281020e02381b5008605844fc805983be077499281ea808f0124023405384c62034857900a809300540da804302c201240d296db03ea130402981db04c62ce41158651037e402c27081c50d9e0a445e485570441014e9f981a48087020c0d9804300a601640ef8119277e224480780ad0151016602c800f03ba15d40298043002a06d44ef93f3029207ac0ed835104c6105202cc00f0086005404d81b480930054024405380fe028c0ef811b008600540da87df010606cc055805900a6405c0ee40ab808602a600a825b0369028e0218015036a01fc05181db04b6010c04181b3001e07742ba8015036a1f7c0e8820103f2525409182890c0a00b4448889703ea246481d94e30a06410c5e48675104a02a40df84d3092a4992054c49f0d0e02ac9dc85b48147003c0218015036a4fcc04dc13f0349025624f81be8107010c00a87350369016600a81b504c24fcc0ed40118086078c0b08011036a003c0ef8059034a5b6c0fa9113259206fa008c1e3008607440b08083253e0044b5481da810713140078032808f1c9c0f1404383c61c840f18047008623340fa4043836a010c3ff81d10402078c261807b03b627840e882012d52040c0df407b898609ec332914f113a1bda021c1b503c601fc03d81f50106010c0ed4083898608aca4a825f1132224444a88cf123222a4a6f81bf093e03c203dc07f024603aa031c6cb0d1900f651682a6805700ac007803d26c250a4ad48056807b003c0f6803d00ae51ac9b3403d8056003c0f685990232116c03084e700e20e0c16f80c700f500ae015800f26ca077a015c1f503a200460d381be801f003c008802b00fe00f4b0681eb021e013c44a891124ea07d201ec00f002200ac03f960d03d6043c0e8803d037e018c93881a480c700c421c81eb021e15ec135808100c606d457984a903c5018e0a686c90986267c023c729036500ae008800f03a2048c01581b5029a011c01e81bf0462018a023c00f0022048c0fa804703b6494c5c44047801e07d401581b5002a0db43128011277a018c02384fb235a088c26f85332a85018e007802b036a053439681a48057003c008812309222244807889911fa180444a82650fbe07440e4820500c6069414481f5007a06fc21c80310106076c17a839d07360d441e8802b03c61b3c148820f049e07ac00e90b28057361401585790af615dc326865706b5020e9f9822480c7003c00887df0daa166439381e309ca1b3c03184c702ca12fc2b981bc80c7003c0e8803d249a06fa024c7390369011e0078289036a05340088c3b037e00c40b440118092004400781a5008e405c0f14047801e018c0da8047002201240d28cb903ea0b4c03f80c511222464a6f9113037d018e024800f034a011c0cc80108093003c02481b5008e01668d788951222493482081bf222607d2024c0470b0a004400792eb2176049c0f5807f18e6225486d90ad231206fa023c00f02c1008605481528023003c0088161004205340f181b5001e1b3c64981f5051253bc0d24021801e) (ReplayFast.packedGroup 6 0x4c2011c00b0df61c8415680d9008601dc0808023008e04e44608891201e5ac4a9c402380161bec01180a30e4201dc02180792d820ab406c85172d760b2c02c81930271016600584c5055a036400184e7038644da011c00b0df61c8401140538202020a024ca59009228ba023c00b09ce000c02b80472852567424480d700b2014c1b581011182460492a88950c8a107c45496e32cc6040413a914903fd0166005801d0971011e0058057003a050c021806300b249a4023405982024952014c2ab291607b200ec6cf00e2002c14d8061055a0364154802909de139c3ee88292396300402c8015003a00643208b311ffa34ac299942900d217cc02b8489098e035c0c6840f0eda1eb48798353068a021a038c00b0536139c3ee8003044100a600584e723961a1c01440698016139c25f85f50fb9016e2bf84a880b3002c001805a802f002c01c8d2b093e005c057404780160a34b6082e48087002c00181128053002c14d800320862f2459882208037002c2b082ea802f0c449ab400780164fbc24f809701360d52001c00b002e025403f8003000e005400d805700a6045c0278897223a00a409b816d2db6103c3db84108053002c00380150036005c02b805305363ff4888802928d64c9a00dd4ab0015001e0058017012a01fc0018007001e01cc0ab9653052611fc00d828f12ba540c1288055112e40ec046828917ca024200dc00b012a005c00d80078016005c04a807f00ae11fc021946b0286018c0279181232e001c0639327112a19141728001215a22a413b8d2121d9010e00b8057012a11fc03f8043008e014c06383fd26ca013cb6d805d112e44740c88197026e238c57d40438016010c00b805724d20162021c10b0015005e005804302ae01cc17d800b0086055c80280730526003c04a807f000601c423f828f12ba01a40379503002e12d412880fb00aa0d4444c889711fa40ec04685a301220e6c39182f505190246390839480e3002cb2980438016010c260858b140201c4077809880e3002c021858b0982280403880930016010c2c584c1140201c403c828f055a03644d5969b2a6a09b4364813900260da491d80d50e8e145496c854700e9010e0058043002a111c156818301de02a404840438016025400180430c0a0224848816d227e0fb48ce8017026a4422021c00b012a01fc00180ab07c21c8405683dd072a07e4021829b0aea0b2c72d83d2815b1cd4055c00b012a01fc7a680ad081902564ef8094813b1b04165409b8016154cb754095812a02660498046812b135400540938e6a1ca423a408d881e0f94b37841080e3002c00180710729011e00180470729021e0e7865280f301e40054071ad820b2a02ec09d07c9011e390840e804f002c03f826504be01dc158841e8007002c0018629004e01cc0ab81270dad009e001862900ba015c28b81290016017402b8003008e1fe43f682ad01b2009c24f820d0be24dd416640278016009c04a800b0006162c02e818500ad01760138053004e000c023880100b9018e03b87212c5a0bfa02ec07f022e5b6c24d92552302107c3228117009e225445490ad1759011e01380030b16011c02b80530936031c08890c9112a42b44b2804c80a70ab42e0840c808f145c260934e804f000c314858b055a0364262802717321ff4177829f2096094428185170c8a03f49db8056804701c403b40038006008c02b804700a601641f2841f023e495202cc00b00b2047c038800b0556126c9bf814680b3002c14c814f24a9014e005804700a649a41f240538016000c023802324d2015c9b2840c8047002c0238003055a03640398157214610a43178023052651acb0881c127720a5c16d825104ee0f947b483c2808f002c001804712ba0012023c003000a008e00582ad01b201cc0ab84290c5e0a4c02c961122850016b6d80568007002c02e80471e12018c043800300a6125417081ed05ca090c08c865114aa14a2001c00b010e018c011805d008e3c2414d8061055a03640f494810f0e44442908537066a414c09b87af0b26014444c88cf00060a64115865103ce277c002807e8007002c2c98051112a42b444c88cf0536023415f822b0ca2079c80586cf05e6000c0e28249008a030c168408d8016164c0288897207622548568891124a2264300829b09d215d404682ab0456194480582091792000c03f88170ace12942f2408d8aea046430594f30bc21f44ac6408780ba4fcc023406380160174023801507ca103408c80408047002c02e80471e120054244849f0046014c20f822b00c5014e2c9800b00a60144448891904560afc14c82e5236600c4269846d0d6a16f2029c59300a22254856902105ca1944029406387ca103420b8b3d277d008e005805d008e127c031829b09d2018415680d9010e008c046842504660b5a046c00b02ce4ab2011c00b004a0a6c27482ad01b20c3c01b809303964ab401184530cce03b45914087801601740238061055a036406e8025093e018c14d84e904ea0b3c043830f006e072c956802301c203b4046847f0376080ca5f8252810f002c02e804700c20ab406c80dd059e09d4012849f00c6005404391cb09621b3436581e1245a241c07f84f5064e151c04c4087a0e22cc410194bf026a11fc129406380160c6c4ad80632be9017600582ad01b201cc0ab84290c5e))) (q (q (ReplayFast.packedGroup 6 0x19144fd896b118e01fc0ec80c9009501e600889c7009e0034058801100c201e4034857f0102271c4488895201e244406f8351277a493c02140798046003484980b080230034058858b0022008c48f4011801a02c400a80cd00a64e64031800f004e02d4056812700d24a140a8862b2d8a11fc465400d80f20044031800d00c2020c9d28072810702ac041801100c6003403080e100f20044031800d00c2047c0538055112a22a444889191132233c03f8099014202ec317800f00d215d40558083098601dc03580d907021b2402182f501a600b427980d50a06117424f809a81ab035420040d3a07e1f4401e80d5008e2d9a053c0790156020c0478381008502860088063001e01a40558083014201fc05380eb008502860088063001a018405580e1010500360088063001e03b405080730102026403b80dd04a2034c02984390062537c48d88b1001a1b2443440d381ba094403c84c301320284069801100c6003c03580d90046127c07780b90a5e0dfc2aa8c7f0ded037603c80a100e6026406980770022018c007806923e2473444881371232537c0298023093e02a41a580b8814301e403580d9098202ac04180a10046037432d86610d4e1d8c11740dd814217c403c40a181ba034c04c80770142014a06ec0790156020c03580d904a2037402980230d92247ca7f92bc81bb094405580830022018c083800f00d215fc040809900ee10e401894df123622c400680df038a05f2055c09900ee1b540088063001e1c8c00f40998022018c007808d802a03b2008c07901320054041801102fe037403e80b701ce0234b5280aa81cf01cc9df88972076447444a88a91122403c0bf807d022a031c0738061025e03441a283b7228e04148cc81870af6065c2d28329036103760088073022a01a430580690aea005404190030fae007a04dd4df00a5026603c8117002201cc9df8891124a05fc03e8077259200ac0298069093e15d430584d90131004608980690982026c8648891201e4d7c030858b0021026e03b817f00fa4b2402980dd0135045e03b87210105044e37e80772592444c0294029805200940558245008102f606080bc81db03b400f410f803a008ca4f410dabb60e5a085c57d00c5040e5a287fd2b75000e001821a8203000c0d4406780060432005c067001503ee001821081f3000c09240f793de002a078c003039903be0f4800a81db000c0dc40eb8306002a073c00301ed038e07c800a80db01b400540e187b6002a06ec2170015007e001801e80cb000c03240d79772002a06ac003055d033e001848e819b000c1c740c5800626ea061c91300150306b10800a817f4d8400540bd800644ba05dc003071902ce059800a81730b3400540b7a6ee002a05ad5e5001502c6005800321b102beaab800a815b56dc00540ab878e002a054d1110015028eaaa800a81374fbc0054099a91a002a04bd07300150256944800a81232544005408d9292002a043c973001501f6001807c806f00dc0054035806a002a042c4e90015020e001840a80f3000c203407780061012039c00307fd01c600183fa80df000c1f7406b80060f9a034c0030725018e001839080c3000c191405d853a002a02dc00308650166150800a80a7000c16f4047800608d2021c00305710106037800a807301ac005402982da002a013c15700150096273800a8047138c005401d8072002a00bcdfd00150016438834f077a5a8a001c00b000a0aec005800523d6000c0058ccf0009000e00b80030e4202e200bc003000a003c1cf82ff08ea10e413180168007002c0028003085e06041464003803a001400780030046107c1ae82bf00b60b92011c01d017e00140078003004611cc216805b08cd008e005818100090076005926900160014007807300060a341ae82bf05ca15fca6f891b11624adc17d40178016000c11e8895112200c41b280812bc63d6c43e83510d6a07147a440058016001400b8143002a10349f98028802f002c00282ad01b2005c1e79361008d005e00282ad01b2005c20685cb0016005402140178016172c00282ad0b82015c0f485370016000c46c81770e420fcc4a88456800b000c011800506ca4fcc00580050006008c1b2801506d60d744068895215a2264467826305360ab406c96db266e40e402b832b038a44449f68016800b002c01182ad01b2001400a842f264a0e7c273804726c2130c17f8a13003a0a3499b888923724efc4d58396803b0ab406c8277004a453c11d81ef24590016002801d004e4c9420840278202013c448900f000a009c9af800b0202013c44a88a9003a0a6c15680d900065b6c15f8057018e02048a2807f00820bc4888819d002d010644a88a9215a224421c80310081009e9f98005804611d40028027010901060eb8044804f002c080802308ea013c448900f26c24d7c0b8402380061bec390802300a60104013836a8083002c24f82cd000607a4297936109c601e415680d909860dfc07185f10aaa1bba013c00b02021c8437d802700820172013c00b0df6014c01193610e42127c0f4841100b2009c12882cd0a5e01e415680d90982145c93085f1002618e40c987f5081e4d3c25e934280b304ec8e6405380161c8415680d90006011c02b805908220dac08080530d6a58ec92a841e80b31bec15680d9008e008c00580438006) (ReplayFast.packedGroup 6 0x3b41c080ed000e01f4017801d00361e943d08173085900760018001001a08b402380ed000e01f40178015000a2c340d68b6f005a5acc032805516aa226413988e102660b04074827f00c210fa00dc043000603b4003807d003600640fd842108fd006600380ed00fa06dc0cf81ab001a08b40238005162600b400c401b802a019200cc00d045a004c92b88de8027000402186c9002a0034160827f1946035c0548019006a00dc12790df0d1e0fb43828394800f000c0768015000a0034003801300ca006c08f8381008e08b45238a6d076a04d200dc00d000a03b400a800700ca014444c88e10026009c1c08001008e08b4523819b035e0b0453c827f005a0102009c0ed001a001c1c08001008e4682003c00d01da0054002897f112a244493a81c6800b000c00680ed002a057a000c01302fe01f401c8001004a008a000c0030026000406384630072007c0148015001a05fc1fa810d00da0b8402b80070009000600993bf112a22a48568029018e006c08e80010039006e00980c7277e2254856800d07f201fc00f80390ffe00a428185090416453c261822d008e01140268a81146600c4244859b08ba29e4322801b04ce0b9201cc0030086007c36a8013001a0fe403f817f07ba4efc44b903b00720f4c318808903e6250caf3833f0a160b1c1b08aa88073000c021801307ba007c9df8895215a01e200fc043002605fc03b801f01da02fc04e401f808600e4012801e8073010c011801e8053044400940238006004c0bf83f50c4600844e3812f009200a401d4021800600ca00ec0110089004e010800f011a000c01083f50026002403583968013005c317800f0006005c08f897f112a225c85689112076012c93a83bf0766002400e85750a0621ec0728063021e169c34587d106362b7a00bc00300860f7446683b08027010c050804300060084006806f001e007c1fa862f0026043400282e08027010c01f80210c5e01bc007801f07ea019402888972076001400984890702003439680668027010c00f86c90986003497d822d008e008c08484cf00fe11fc01e87af002e140c22e92d90cb6004c01c824d0dd2017a01cc10900ba0164176823f064e2d742dd80ff0cd1008e26181a308fe005c281845d25b2004ca76843f0dd24a1443940178072280c2d340058d92130c00e8023093e03bc0658053017214dc023807b0ebe0d549ff801700b2150c2a28761106e0012032c6c909860034128825501860e0437980f9248a0b9424f80b8807f010c010862f001e007c08f803f00fe0dd41c383810086000c00f800d045a011c01e8b6316162d9c099802d09f900fe0218021001e007c261803e80c3006404a403f808600840078109003d00861fa8021001a1574021800300c2015c215838506fa1ffc261806923e201c444c82ab119e09cc36486f70c8a08a40f382f3079a00fc1b0812e80c3000c1be806909363da2010c00d00fe008402185cb003e000c1be812100d201f409a8a4904e20aac07d82f517ee291a010c003008601fc1be8121019e0fdc1e7862300d201f409a91f100662964448889517d6108c80788a90af6020491095a5129a0dbc45b8021013d00e601685a8805f11fc07089c6805302cc51e402781fa11fc4e3802706c203cc0518027096a00e2001c003005200bc0494003800600bc05880570982021401488390d9e03dc0324003805e02c403082e7000600a2030c4c1001e0214014883900c900a6017808700ea00a4017840d00c2020c0f64075805e02c403a4087801e007a03ac057001e00bc00f4029805205fc03e402980ea05fc02b8517098200bc043801f01ee18749038f31100200a2043c07502fe015c04e8083805e02fc00f4075805e02c2032c091058641bc043403b8022291a017ccef005e05fc01d80c5011e026426286290206140c28b85110a32015c07a82ef25fa191437a825108a100ee0478099005e05fc03f807d00760054b498629250a029443b402f80ea1914017800d00fe020c0078259067a0ecc31580648107020c017c02f002a18ac11c800c80eb02642629120805f00bc032c00d00fe096400a8099098a170c28b929f01fa16fcaa385890b0e191402a806f11324b9c467837b049500be006807f04b201d400a85cb0132026c32280a7005e544c04587ab0cde18e4032833d00110196006807f04b2140c087806508fe4eda032c3a300ca0efa053c015014301ac1ca409b80ea005426286ef2a8e1b1c36285110a32026c3b682ef0879026e03594b081331ff4047c00d002a010c4a9408380760f3a014c0290259016e060805a80f71b24a76824f04e6038a03cc04b005501de058805680e7003c0128a2f017a294201ed6a3007901c661c807a80df02bc080406d82b60032035c72d001901a6459800c80cb576c00640638046339a030d24d0019014e011945a80974624006404390720192008c22d001b004403988cd0019004600680b100d6004403c80cd00a600c49cc8063001e18ac034804b047a0944030890d11ba113c28186451556023c036804280c301842bf80530102271c8078f5b01e2037c35a89c480970044030800d016201e406680532732018c00780690afe00c404089c7002a01dc0378071086e224444a900f12323d6c22c80f11222036c98494590d7a237422781450296148c33f877b0a0e)) (q (ReplayFast.packedGroup 2 0x40218005001e01f40128033138e04bc5288009070a016c0638345145d00260018005001e01f4019812f138e001c063837d021600aa003c00114a2001405b800f00e628bc20d80d0800b03b4003807d005e006c00a806f000a003400b8009009e06ac0cf8421113201fc47082590032002c00880128037) (ReplayFast.packedGroup 1 0x2800f001a00242ae80c700060444002800f00fa0004010812f000d00060008043000a003c03e8111009e225c88e8191026e025c04e40098006)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok42614 : (runProg 6 (evenMask 217) (s42614,get4 s42614 0) p42614).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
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
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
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
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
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
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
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
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z947 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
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
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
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
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1625 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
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
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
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
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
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
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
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
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2405 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2443 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2445 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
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
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2556 := (m.upC 49 0 [51, 57, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2864 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2868 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2870 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2876 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2877 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2879 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2915 := (m.upC 56 0 [57, 60] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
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
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2954 := (m.upC 57 0 [56, 49, 41] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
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
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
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
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4271 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4327 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [49, 50] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [49, 62] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [50, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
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
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 49] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 28, 50] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 42, 47] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 42, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 42, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 49, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 49] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5907 := (m.poolC false [23] [24, 58] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 15] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [58] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6128 := (m.poolC false [6, 29] [58] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6137 := (m.poolC false [6, 39] [24] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 39] [58] 0 0 (by decide))
  have Z6140 := (m.poolC false [6, 39] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 53] [58] 0 1 (by decide))
  have Z6161 := (m.poolC false [6, 54] [24] 0 0 (by decide))
  have Z6164 := (m.poolC false [6, 54] [58] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [58] 0 1 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6236 := (m.poolC false [12, 15] [58] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6247 := (m.poolC false [12, 23] [58] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6261 := (m.poolC false [12, 39] [24] 0 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6263 := (m.poolC false [12, 39] [58] 0 0 (by decide))
  have Z6264 := (m.poolC false [12, 39] [58] 0 1 (by decide))
  have Z6282 := (m.poolC false [12, 53] [24] 1 0 (by decide))
  have Z6284 := (m.poolC false [12, 53] [58] 0 1 (by decide))
  have Z6285 := (m.poolC false [12, 54] [24] 0 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6288 := (m.poolC false [12, 54] [58] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 63] [58] 0 1 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6296 := (m.poolC false [15, 17] [58] 0 1 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 33] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6316 := (m.poolC false [15, 34] [58] 0 1 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6319 := (m.poolC false [15, 39] [58] 0 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 45] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6340 := (m.poolC false [15, 53] [58] 0 1 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6344 := (m.poolC false [15, 54] [58] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 23] [58] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 29] [24] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 29] [58] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 39] [58] 0 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 45] [58] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 46] [24] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 53] [24] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 53] [58] 0 1 (by decide))
  have Z6393 := (m.poolC false [17, 54] [24] 0 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 29] [58] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 33] [58] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 46] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 53] [58] 0 1 (by decide))
  have Z6485 := (m.poolC false [23, 54] [24] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 54] [24] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [24] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [24] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [58] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [58] 0 1 (by decide))
  have Z6498 := (m.poolC false [29, 34] [24] 1 0 (by decide))
  have Z6500 := (m.poolC false [29, 34] [58] 0 1 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6504 := (m.poolC false [29, 39] [58] 0 1 (by decide))
  have Z6512 := (m.poolC false [29, 45] [58] 0 1 (by decide))
  have Z6513 := (m.poolC false [29, 46] [24] 0 0 (by decide))
  have Z6514 := (m.poolC false [29, 46] [24] 1 0 (by decide))
  have Z6515 := (m.poolC false [29, 46] [58] 0 0 (by decide))
  have Z6516 := (m.poolC false [29, 46] [58] 0 1 (by decide))
  have Z6522 := (m.poolC false [29, 53] [24] 1 0 (by decide))
  have Z6524 := (m.poolC false [29, 53] [58] 0 1 (by decide))
  have Z6525 := (m.poolC false [29, 54] [24] 0 0 (by decide))
  have Z6530 := (m.poolC false [29, 63] [24] 1 0 (by decide))
  have Z6532 := (m.poolC false [29, 63] [58] 0 1 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 39] [24] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 39] [58] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 39] [58] 0 1 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 45] [58] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 46] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 54] [24] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 63] [24] 1 0 (by decide))
  have Z6568 := (m.poolC false [33, 63] [58] 0 1 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 46] [24] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 46] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6593 := (m.poolC false [34, 54] [24] 0 0 (by decide))
  have Z6596 := (m.poolC false [34, 54] [58] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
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
  have Z6628 := (m.poolC false [39, 63] [58] 0 1 (by decide))
  have Z6661 := (m.poolC false [45, 53] [24] 0 0 (by decide))
  have Z6662 := (m.poolC false [45, 53] [24] 1 0 (by decide))
  have Z6663 := (m.poolC false [45, 53] [58] 0 0 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6665 := (m.poolC false [45, 54] [24] 0 0 (by decide))
  have Z6668 := (m.poolC false [45, 54] [58] 0 1 (by decide))
  have Z6672 := (m.poolC false [45, 63] [58] 0 1 (by decide))
  have Z6678 := (m.poolC false [46, 53] [24] 1 0 (by decide))
  have Z6684 := (m.poolC false [46, 54] [58] 0 1 (by decide))
  have Z6701 := (m.poolC false [53, 54] [24] 0 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6703 := (m.poolC false [53, 54] [58] 0 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6705 := (m.poolC false [53, 63] [24] 0 0 (by decide))
  have Z6707 := (m.poolC false [53, 63] [58] 0 0 (by decide))
  have Z6709 := (m.poolC false [54, 63] [24] 0 0 (by decide))
  have Z6712 := (m.poolC false [54, 63] [58] 0 1 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 12, 46] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 15, 46] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 29, 46] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 46] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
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
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [12, 17, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 29, 46] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [12, 29, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 29, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [12, 29, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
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
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 53, 63] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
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
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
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
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 29, 45] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 29, 46] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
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
  have Z7686 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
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
  have Z7721 := (m.poolC false [29, 45, 54] [] 0 0 (by decide))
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
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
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
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [45, 54, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [46, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h4 h6 h8 h10 h38 h52 h56 h68 h70 h74 h85 h104 h108 h116
  have u4 := posOk (f:=f) (i:=4) ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mpr h4)
  have u6 := posOk (f:=f) (i:=6) ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mpr h6)
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u6 (R u4 (R u1 Z36 1) 4) 6)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u6 (R u1 Z201 1) 6) 37)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have good : Claims4 f s42614 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3200,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z932,Z4564,Z932,Z932⟩,⟨Z1626,Z6122,Z1626,Z1626⟩,⟨Z2433,Z7348,Z2433,Z2433⟩⟩,⟨⟨(R u10 (R u1 Z411 1) 10),Z3326,(R u10 (R u1 Z411 1) 10),(R u10 (R u1 Z411 1) 10)⟩,⟨Z1158,(R Z4797 u8 8),Z1158,Z1158⟩,⟨Z1813,Z6456,Z1813,Z1813⟩,⟨Z2632,Z7458,Z2632,Z2632⟩⟩,⟨⟨(R u6 Z673 6),Z3614,(R u6 Z673 6),(R u6 Z673 6)⟩,⟨(R Z1357 u74 74),Z5065,(R Z1357 u74 74),(R Z1357 u74 74)⟩,⟨Z2112,(R Z6618 u104 104),Z2112,Z2112⟩,⟨(R u56 Z2810 56),Z7634,(R u56 Z2810 56),(R u56 Z2810 56)⟩⟩,⟨⟨Z778,Z3876,Z778,Z778⟩,⟨Z1510,Z5394,Z1510,Z1510⟩,⟨(R u37 Z2294 37),(R Z7120 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u121 Z2973 121),Z7735,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3240,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z989,Z4688,Z989,Z989⟩,⟨Z1648,Z6236,Z1648,Z1648⟩,⟨Z2465,(R Z7372 u104 104),Z2465,Z2465⟩⟩,⟨⟨(R u10 (R Z481 u2 2) 10),Z3385,(R u10 (R Z481 u2 2) 10),(R u10 (R Z481 u2 2) 10)⟩,⟨(R u85 Z1188 85),(R Z4832 u8 8),(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R (R (R Z1867 u68 68) u104 104) u116 116),Z6492,(R (R (R Z1867 u68 68) u104 104) u116 116),(R (R (R Z1867 u68 68) u104 104) u116 116)⟩,⟨(R u56 (R u52 Z2658 52) 56),Z7487,(R u56 (R u52 Z2658 52) 56),(R u56 (R u52 Z2658 52) 56)⟩⟩,⟨⟨(R u10 Z690 10),Z3661,(R u10 Z690 10),(R u10 Z690 10)⟩,⟨(R u91 Z1390 91),Z5092,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2170,Z6684,Z2170,Z2170⟩,⟨(R u56 (R u52 Z2860 52) 56),Z7655,(R u56 (R u52 Z2860 52) 56),(R u56 (R u52 Z2860 52) 56)⟩⟩,⟨⟨Z812,(R Z4044 u8 8),Z812,Z812⟩,⟨Z1528,Z5463,Z1528,Z1528⟩,⟨Z2348,Z7142,Z2348,Z2348⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7762,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z149 4),(R u56 Z3269 56),(R u4 Z149 4),(R u4 Z149 4)⟩,⟨(R u85 Z1073 85),(R Z4749 u8 8),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u101 (R u65 Z1698 65) 101),Z6296,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u121 Z2529 121),Z7405,(R u121 Z2529 121),(R u121 Z2529 121)⟩⟩,⟨⟨Z560,Z3471,Z560,Z560⟩,⟨(R Z1222 u8 8),(R Z4865 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u101 Z1936 101),Z6532,(R u101 Z1936 101),(R u101 Z1936 101)⟩,⟨(R Z2722 u21 21),Z7519,(R Z2722 u21 21),(R Z2722 u21 21)⟩⟩,⟨⟨Z733,Z3746,Z733,Z733⟩,⟨(R u91 Z1424 91),Z5156,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u108 Z2251 108),Z7065,(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u56 (R u52 Z2876 52) 56),Z7685,(R u56 (R u52 Z2876 52) 56),(R u56 (R u52 Z2876 52) 56)⟩⟩,⟨⟨Z828,Z4216,Z828,Z828⟩,⟨Z1546,Z5650,Z1546,Z1546⟩,⟨Z2377,Z7171,Z2377,Z2377⟩,⟨(R u121 Z3136 121),Z7794,(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩⟩,⟨⟨⟨Z331,Z3297,Z331,Z331⟩,⟨Z1113,(R Z4767 u8 8),Z1113,Z1113⟩,⟨Z1761,Z6356,Z1761,Z1761⟩,⟨Z2584,(R Z7436 u104 104),Z2584,Z2584⟩⟩,⟨⟨Z645,Z3550,Z645,Z645⟩,⟨Z1254,Z4905,Z1254,Z1254⟩,⟨(R u101 Z1996 101),(R Z6570 u104 104),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u56 Z2768 56),(R Z7540 u104 104),(R u56 Z2768 56),(R u56 Z2768 56)⟩⟩,⟨⟨Z758,Z3835,Z758,Z758⟩,⟨(R u85 Z1481 85),Z5333,(R u85 Z1481 85),(R u85 Z1481 85)⟩,⟨(R u108 Z2267 108),(R Z7087 u104 104),(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u121 Z2939 121),(R Z7706 u104 104),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨(R Z906 u2 2),Z4432,(R Z906 u2 2),(R Z906 u2 2)⟩,⟨(R u91 Z1580 91),Z5768,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2405,(R Z7312 u104 104),Z2405,Z2405⟩,⟨Z3179,Z7840,Z3179,Z3179⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3204,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z938 27),Z4584,(R u27 Z938 27),(R u27 Z938 27)⟩,⟨Z1631,Z6130,Z1631,Z1631⟩,⟨Z2438,(R Z7354 u104 104),Z2438,Z2438⟩⟩,⟨⟨(R u65 Z443 65),Z3352,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1173,(R Z4801 u8 8),Z1173,Z1173⟩,⟨Z1818,(R Z6462 u104 104),Z1818,Z1818⟩,⟨(R Z2641 u116 116),(R Z7463 u104 104),(R Z2641 u116 116),(R Z2641 u116 116)⟩⟩,⟨⟨(R u10 Z677 10),Z3619,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u27 Z1377 27),Z5074,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u10 Z2135 10),(R Z6622 u104 104),(R u10 Z2135 10),(R u10 Z2135 10)⟩,⟨Z2824,Z7640,Z2824,Z2824⟩⟩,⟨⟨Z789,Z3882,Z789,Z789⟩,⟨Z1514,Z5409,Z1514,Z1514⟩,⟨(R u101 Z2310 101),Z7126,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨(R u121 Z2977 121),Z7740,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩⟩,⟨⟨⟨Z88,Z3251,Z88,Z88⟩,⟨(R u52 Z1002 52),Z4708,(R u52 Z1002 52),(R u52 Z1002 52)⟩,⟨Z1652,Z6258,Z1652,Z1652⟩,⟨(R u108 Z2473 108),Z7383,(R u108 Z2473 108),(R u108 Z2473 108)⟩⟩,⟨⟨(R u27 Z518 27),Z3415,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1194,(R Z4842 u8 8),Z1194,Z1194⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z6502 u104 104),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R u52 Z2662 52),Z7503,(R u52 Z2662 52),(R u52 Z2662 52)⟩⟩,⟨⟨Z707,Z3689,Z707,Z707⟩,⟨(R u27 Z1395 27),Z5117,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2194 u44 44),Z6704,(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u56 (R u52 Z2864 52) 56),(R Z7661 u104 104),(R u56 (R u52 Z2864 52) 56),(R u56 (R u52 Z2864 52) 56)⟩⟩,⟨⟨Z816,Z4084,Z816,Z816⟩,⟨Z1534,Z5493,Z1534,Z1534⟩,⟨(R Z2355 u38 38),(R Z7147 u104 104),(R Z2355 u38 38),(R Z2355 u38 38)⟩,⟨(R Z3075 u44 44),(R Z7770 u104 104),(R Z3075 u44 44),(R Z3075 u44 44)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z164 u2 2) 4) u8 8),(R u56 Z3275 56),(R (R u4 (R Z164 u2 2) 4) u8 8),(R (R u4 (R Z164 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z4753 u8 8),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨Z1726,Z6316,Z1726,Z1726⟩,⟨(R u52 Z2545 52),Z7410,(R u52 Z2545 52),(R u52 Z2545 52)⟩⟩,⟨⟨(R u10 (R u4 Z579 4) 10),Z3483,(R u10 (R u4 Z579 4) 10),(R u10 (R u4 Z579 4) 10)⟩,⟨Z1233,(R Z4874 u8 8),Z1233,Z1233⟩,⟨Z1958,(R Z6538 u104 104),Z1958,Z1958⟩,⟨(R u101 (R u85 Z2736 85) 101),(R Z7523 u104 104),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨Z739,Z3756,Z739,Z739⟩,⟨(R u91 Z1428 91),Z5171,(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u108 Z2255 108),Z7072,(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨(R u57 Z2915 57),(R Z7689 u104 104),(R u57 Z2915 57),(R u57 Z2915 57)⟩⟩,⟨⟨(R Z852 u21 21),Z4276,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨Z1550,Z5711,Z1550,Z1550⟩,⟨Z2381,Z7296,Z2381,Z2381⟩,⟨(R u121 Z3143 121),(R Z7805 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩⟩,⟨⟨⟨(R Z347 u69 69),Z3306,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R u85 Z1122 85),(R Z4777 u8 8),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z1786,Z6366,Z1786,Z1786⟩,⟨(R Z2588 u116 116),Z7442,(R Z2588 u116 116),(R Z2588 u116 116)⟩⟩,⟨⟨Z654,Z3572,Z654,Z654⟩,⟨(R u57 (R u27 Z1270 27) 57),Z4911,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2000 101),Z6584,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨Z2797,(R Z7545 u104 104),Z2797,Z2797⟩⟩,⟨⟨Z763,Z3843,Z763,Z763⟩,⟨(R u85 Z1493 85),Z5350,(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2271 108),Z7094,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z2943 121),(R Z7711 u104 104),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z913,Z4464,Z913,Z913⟩,⟨(R u91 Z1590 91),Z5773,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2411,Z7333,Z2411,Z2411⟩,⟨Z3184,Z7847,Z3184,Z3184⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3208,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u27 Z954 27),Z4620,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1640,(R Z6139 u104 104),Z1640,Z1640⟩,⟨Z2445,Z7361,Z2445,Z2445⟩⟩,⟨⟨(R u10 Z463 10),Z3372,(R u10 Z463 10),(R u10 Z463 10)⟩,⟨(R u85 Z1178 85),(R Z4807 u8 8),(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u52 Z1824 52),Z6474,(R u52 Z1824 52),(R u52 Z1824 52)⟩,⟨Z2646,Z7474,Z2646,Z2646⟩⟩,⟨⟨(R u10 (R u6 Z682 6) 10),Z3635,(R u10 (R u6 Z682 6) 10),(R u10 (R u6 Z682 6) 10)⟩,⟨(R u91 Z1381 91),Z5079,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 Z2144 108),Z6661,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨Z2850,(R Z7644 u104 104),Z2850,Z2850⟩⟩,⟨⟨(R Z798 u8 8),(R Z3980 u8 8),(R Z798 u8 8),(R Z798 u8 8)⟩,⟨Z1518,Z5432,Z1518,Z1518⟩,⟨(R u101 Z2317 101),Z7131,(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨(R u121 Z2981 121),(R Z7746 u104 104),(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z92 1) 4),Z3259,(R u4 (R u1 Z92 1) 4),(R u4 (R u1 Z92 1) 4)⟩,⟨Z1016,(R Z4734 u8 8),Z1016,Z1016⟩,⟨Z1656,(R Z6264 u104 104),Z1656,Z1656⟩,⟨(R Z2485 u104 104),Z7389,(R Z2485 u104 104),(R Z2485 u104 104)⟩⟩,⟨⟨(R u91 Z544 91),Z3443,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u56 Z1205 56),(R Z4850 u8 8),(R u56 Z1205 56),(R u56 Z1205 56)⟩,⟨(R u101 Z1892 101),Z6513,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u56 (R u52 Z2666 52) 56),Z7509,(R u56 (R u52 Z2666 52) 56),(R u56 (R u52 Z2666 52) 56)⟩⟩,⟨⟨(R Z721 u70 70),Z3696,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u27 Z1399 27),Z5127,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u108 Z2200 108),Z6712,(R u108 Z2200 108),(R u108 Z2200 108)⟩,⟨(R u56 Z2868 56),(R Z7666 u104 104),(R u56 Z2868 56),(R u56 Z2868 56)⟩⟩,⟨⟨Z820,Z4120,Z820,Z820⟩,⟨Z1538,Z5596,Z1538,Z1538⟩,⟨Z2362,Z7158,Z2362,Z2362⟩,⟨(R Z3100 u116 116),(R Z7775 u104 104),(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R u56 Z3279 56),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z270 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨Z1095,(R Z4757 u8 8),Z1095,Z1095⟩,⟨(R (R Z1737 u2 2) u38 38),(R Z6320 u104 104),(R (R Z1737 u2 2) u38 38),(R (R Z1737 u2 2) u38 38)⟩,⟨(R u52 Z2554 52),(R Z7426 u104 104),(R u52 Z2554 52),(R u52 Z2554 52)⟩⟩,⟨⟨(R (R Z612 u68 68) u74 74),Z3527,(R (R Z612 u68 68) u74 74),(R (R Z612 u68 68) u74 74)⟩,⟨Z1241,(R Z4883 u8 8),Z1241,Z1241⟩,⟨(R u37 Z1962 37),Z6548,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7529,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨Z747,Z3763,Z747,Z747⟩,⟨Z1447,Z5186,Z1447,Z1447⟩,⟨(R u108 Z2259 108),Z7077,(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R u121 Z2930 121),Z7695,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4308,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u27 Z1554 27),Z5732,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨Z2386,Z7301,Z2386,Z2386⟩,⟨Z3158,(R Z7810 u104 104),Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R Z352 u69 69),Z3313,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u85 Z1128 85),(R Z4786 u8 8),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨Z1791,Z6380,Z1791,Z1791⟩,⟨Z2592,Z7447,Z2592,Z2592⟩⟩,⟨⟨Z663,Z3578,Z663,Z663⟩,⟨(R u121 (R u91 Z1296 91) 121),Z4920,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2064,Z6596,Z2064,Z2064⟩,⟨(R Z2801 u120 120),Z7556,(R Z2801 u120 120),(R Z2801 u120 120)⟩⟩,⟨⟨Z770,Z3860,Z770,Z770⟩,⟨Z1502,Z5371,Z1502,Z1502⟩,⟨(R u108 Z2275 108),(R Z7110 u104 104),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u57 Z2947 57),Z7722,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z922,Z4516,Z922,Z922⟩,⟨(R u91 Z1597 91),Z5782,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨Z2417,Z7338,Z2417,Z2417⟩,Z3192⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3219,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z977 91),Z4668,(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1644,Z6161,Z1644,Z1644⟩,⟨Z2455,Z7367,Z2455,Z2455⟩⟩,⟨⟨(R u10 Z472 10),Z3378,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨Z1183,(R Z4826 u8 8),Z1183,Z1183⟩,⟨(R u4 Z1831 4),Z6486,(R u4 Z1831 4),(R u4 Z1831 4)⟩,⟨(R u56 (R u52 Z2652 52) 56),Z7480,(R u56 (R u52 Z2652 52) 56),(R u56 (R u52 Z2652 52) 56)⟩⟩,⟨⟨(R u6 Z686 6),Z3642,(R u6 Z686 6),(R u6 Z686 6)⟩,⟨(R u91 Z1385 91),Z5085,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 Z2155 108),Z6665,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R Z2855 u120 120),Z7650,(R Z2855 u120 120),(R Z2855 u120 120)⟩⟩,⟨⟨Z805,(R Z4012 u8 8),Z805,Z805⟩,⟨Z1524,Z5443,Z1524,Z1524⟩,⟨Z2329,Z7136,Z2329,Z2329⟩,⟨(R u57 (R u27 Z3012 27) 57),Z7757,(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3264,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R Z1040 u68 68) u116 116),(R Z4743 u8 8),(R (R Z1040 u68 68) u116 116),(R (R Z1040 u68 68) u116 116)⟩,⟨(R u37 (R u1 Z1672 1) 37),Z6286,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u121 Z2516 121),Z7400,(R u121 Z2516 121),(R u121 Z2516 121)⟩⟩,⟨⟨(R u91 Z554 91),Z3463,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨Z1212,(R Z4858 u8 8),Z1212,Z1212⟩,⟨(R u101 Z1898 101),Z6522,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u37 Z2706 37),Z7513,(R u37 Z2706 37),(R u37 Z2706 37)⟩⟩,⟨⟨Z726,Z3718,Z726,Z726⟩,⟨(R u27 Z1404 27),Z5150,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2207,Z7059,Z2207,Z2207⟩,⟨(R u56 (R u52 Z2872 52) 56),Z7677,(R u56 (R u52 Z2872 52) 56),(R u56 (R u52 Z2872 52) 56)⟩⟩,⟨⟨Z824,Z4156,Z824,Z824⟩,⟨Z1542,Z5612,Z1542,Z1542⟩,⟨Z2371,Z7164,Z2371,Z2371⟩,⟨(R u57 Z3112 57),Z7786,(R u57 Z3112 57),(R u57 Z3112 57)⟩⟩⟩,⟨⟨⟨(R (R Z321 u5 5) u8 8),Z3291,(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u6 Z1109 6),(R Z4761 u8 8),(R u6 Z1109 6),(R u6 Z1109 6)⟩,⟨Z1755,Z6340,Z1755,Z1755⟩,⟨Z2560,Z7432,Z2560,Z2560⟩⟩,⟨⟨(R Z639 u5 5),Z3540,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R Z1250 u120 120),(R Z4891 u8 8),(R Z1250 u120 120),(R Z1250 u120 120)⟩,⟨(R u37 Z1972 37),Z6561,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R u56 Z2755 56),Z7534,(R u56 Z2755 56),(R u56 Z2755 56)⟩⟩,⟨⟨Z753,Z3816,Z753,Z753⟩,⟨Z1470,Z5319,Z1470,Z1470⟩,⟨(R u108 Z2263 108),Z7083,(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R u121 Z2935 121),Z7700,(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z887,Z4348,Z887,Z887⟩,⟨(R u27 Z1564 27),Z5750,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2395,Z7306,Z2395,Z2395⟩,⟨Z3173,(R Z7817 u104 104),Z3173,Z3173⟩⟩⟩,⟨⟨⟨(R (R (R Z402 u68 68) u70 70) u104 104),Z3317,(R (R (R Z402 u68 68) u70 70) u104 104),(R (R (R Z402 u68 68) u70 70) u104 104)⟩,⟨Z1136,(R Z4792 u8 8),Z1136,Z1136⟩,⟨Z1799,Z6393,Z1799,Z1799⟩,⟨(R u52 Z2600 52),Z7452,(R u52 Z2600 52),(R u52 Z2600 52)⟩⟩,⟨⟨(R Z669 u69 69),Z3596,(R Z669 u69 69),(R Z669 u69 69)⟩,⟨Z1344,Z4985,Z1344,Z1344⟩,⟨(R u121 Z2096 121),(R Z6608 u104 104),(R u121 Z2096 121),(R u121 Z2096 121)⟩,⟨(R Z2805 u120 120),Z7564,(R Z2805 u120 120),(R Z2805 u120 120)⟩⟩,⟨⟨Z774,Z3868,Z774,Z774⟩,⟨Z1506,Z5377,Z1506,Z1506⟩,⟨(R u37 Z2284 37),Z7116,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨(R u57 Z2953 57),Z7730,(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z928,Z4544,Z928,Z928⟩,⟨Z1620,Z5907,Z1620,Z1620⟩,⟨Z2429,Z7343,Z2429,Z2429⟩,Z3196⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3201,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z933,Z4568,Z933,Z933⟩,⟨Z1628,Z6124,Z1628,Z1628⟩,⟨Z2434,Z7350,Z2434,Z2434⟩⟩,⟨⟨(R u10 (R u1 Z415 1) 10),Z3339,(R u10 (R u1 Z415 1) 10),(R u10 (R u1 Z415 1) 10)⟩,⟨Z1167,(R Z4798 u8 8),Z1167,Z1167⟩,⟨Z1814,Z6458,Z1814,Z1814⟩,⟨Z2633,Z7459,Z2633,Z2633⟩⟩,⟨⟨Z674,Z3615,Z674,Z674⟩,⟨(R Z1358 u74 74),Z5066,(R Z1358 u74 74),(R Z1358 u74 74)⟩,⟨Z2117,(R Z6619 u104 104),Z2117,Z2117⟩,⟨(R u56 Z2811 56),(R Z7635 u104 104),(R u56 Z2811 56),(R u56 Z2811 56)⟩⟩,⟨⟨Z781,Z3879,Z781,Z781⟩,⟨Z1511,Z5400,Z1511,Z1511⟩,⟨(R u37 Z2296 37),Z7122,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u121 Z2974 121),Z7736,(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3245,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u4 Z992 4),Z4692,(R u4 Z992 4),(R u4 Z992 4)⟩,⟨Z1649,Z6245,Z1649,Z1649⟩,⟨(R u108 Z2467 108),(R Z7374 u104 104),(R u108 Z2467 108),(R u108 Z2467 108)⟩⟩,⟨⟨(R u10 (R Z484 u2 2) 10),Z3386,(R u10 (R Z484 u2 2) 10),(R u10 (R Z484 u2 2) 10)⟩,⟨(R u85 Z1189 85),(R Z4835 u8 8),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u37 Z1879 37),Z6498,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨(R u56 (R u52 Z2659 52) 56),Z7488,(R u56 (R u52 Z2659 52) 56),(R u56 (R u52 Z2659 52) 56)⟩⟩,⟨⟨(R u6 Z691 6),Z3663,(R u6 Z691 6),(R u6 Z691 6)⟩,⟨(R u91 Z1391 91),Z5100,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2181,Z6701,Z2181,Z2181⟩,⟨(R u56 Z2861 56),Z7657,(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z813,Z4052,Z813,Z813⟩,⟨Z1529,Z5466,Z1529,Z1529⟩,⟨(R Z2351 u38 38),Z7143,(R Z2351 u38 38),(R Z2351 u38 38)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7766,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩⟩,⟨⟨⟨(R u4 Z161 4),Z3271,(R u4 Z161 4),(R u4 Z161 4)⟩,⟨(R u85 Z1077 85),(R Z4750 u8 8),(R u85 Z1077 85),(R u85 Z1077 85)⟩,⟨(R u101 (R u65 Z1703 65) 101),Z6302,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2537,Z7406,Z2537,Z2537⟩⟩,⟨⟨Z565,Z3472,Z565,Z565⟩,⟨Z1229,(R Z4866 u8 8),Z1229,Z1229⟩,⟨(R u101 Z1937 101),Z6534,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u101 Z2729 101),Z7520,(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨Z735,Z3749,Z735,Z735⟩,⟨(R u91 Z1425 91),Z5162,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u108 Z2252 108),Z7068,(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u56 (R u52 Z2877 52) 56),Z7686,(R u56 (R u52 Z2877 52) 56),(R u56 (R u52 Z2877 52) 56)⟩⟩,⟨⟨Z829,Z4252,Z829,Z829⟩,⟨Z1547,Z5661,Z1547,Z1547⟩,⟨Z2378,Z7172,Z2378,Z2378⟩,⟨(R u121 Z3137 121),Z7795,(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩⟩,⟨⟨⟨Z332,Z3300,Z332,Z332⟩,⟨(R u6 Z1114 6),(R Z4768 u8 8),(R u6 Z1114 6),(R u6 Z1114 6)⟩,⟨Z1762,Z6358,Z1762,Z1762⟩,⟨Z2585,Z7438,Z2585,Z2585⟩⟩,⟨⟨Z647,Z3564,Z647,Z647⟩,⟨(R u57 (R u27 Z1258 27) 57),Z4906,(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z1997 101),(R Z6572 u104 104),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R Z2778 u38 38),(R Z7541 u104 104),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨Z759,Z3837,Z759,Z759⟩,⟨(R u85 Z1482 85),Z5340,(R u85 Z1482 85),(R u85 Z1482 85)⟩,⟨(R u108 Z2268 108),Z7089,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u121 Z2940 121),(R Z7707 u104 104),(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨(R Z907 u2 2),Z4436,(R Z907 u2 2),(R Z907 u2 2)⟩,⟨(R u91 Z1584 91),Z5769,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2406,Z7317,Z2406,Z2406⟩,⟨Z3180,Z7841,Z3180,Z3180⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3205,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z941 27),Z4588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1632,Z6136,Z1632,Z1632⟩,⟨Z2439,Z7356,Z2439,Z2439⟩⟩,⟨⟨(R u65 Z447 65),Z3353,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1175 85),(R Z4802 u8 8),(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨Z1819,(R Z6463 u104 104),Z1819,Z1819⟩,⟨(R Z2642 u116 116),(R Z7465 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩⟩,⟨⟨(R u10 Z678 10),Z3620,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u91 Z1378 91),Z5075,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u10 Z2136 10),(R Z6623 u104 104),(R u10 Z2136 10),(R u10 Z2136 10)⟩,⟨Z2843,Z7641,Z2843,Z2843⟩⟩,⟨⟨Z790,Z3883,Z790,Z790⟩,⟨Z1515,Z5416,Z1515,Z1515⟩,⟨(R u101 Z2311 101),Z7127,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨(R u121 Z2978 121),(R Z7742 u104 104),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z89 1) 4),Z3252,(R u4 (R u1 Z89 1) 4),(R u4 (R u1 Z89 1) 4)⟩,⟨(R u52 (R u4 Z1005 4) 52),Z4724,(R u52 (R u4 Z1005 4) 52),(R u52 (R u4 Z1005 4) 52)⟩,⟨Z1653,(R Z6261 u104 104),Z1653,Z1653⟩,⟨(R u108 Z2474 108),Z7385,(R u108 Z2474 108),(R u108 Z2474 108)⟩⟩,⟨⟨(R u27 Z522 27),Z3417,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨Z1199,(R Z4844 u8 8),Z1199,Z1199⟩,⟨(R u101 Z1889 101),(R Z6503 u104 104),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u52 Z2663 52),(R Z7504 u104 104),(R u52 Z2663 52),(R u52 Z2663 52)⟩⟩,⟨⟨Z713,Z3690,Z713,Z713⟩,⟨(R u27 Z1396 27),Z5121,(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2195 u44 44),Z6705,(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨(R u56 (R u52 Z2865 52) 56),(R Z7662 u104 104),(R u56 (R u52 Z2865 52) 56),(R u56 (R u52 Z2865 52) 56)⟩⟩,⟨⟨Z817,Z4088,Z817,Z817⟩,⟨Z1535,Z5507,Z1535,Z1535⟩,⟨Z2358,(R Z7149 u104 104),Z2358,Z2358⟩,⟨(R u108 Z3090 108),(R Z7771 u104 104),(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩⟩,⟨⟨⟨(R u4 (R Z165 u2 2) 4),Z3276,(R u4 (R Z165 u2 2) 4),(R u4 (R Z165 u2 2) 4)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z4754 u8 8),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R Z1733 u38 38),(R Z6317 u104 104),(R Z1733 u38 38),(R Z1733 u38 38)⟩,⟨Z2547,Z7423,Z2547,Z2547⟩⟩,⟨⟨(R u4 Z582 4),Z3489,(R u4 Z582 4),(R u4 Z582 4)⟩,⟨Z1235,(R Z4876 u8 8),Z1235,Z1235⟩,⟨(R u37 Z1959 37),(R Z6539 u104 104),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u101 Z2738 101),Z7525,(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨Z740,Z3757,Z740,Z740⟩,⟨(R u91 Z1429 91),Z5177,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u108 Z2256 108),Z7073,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R u57 Z2917 57),Z7691,(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨(R u65 Z859 65),Z4292,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1551,Z5712,Z1551,Z1551⟩,⟨Z2382,Z7297,Z2382,Z2382⟩,⟨(R u121 Z3144 121),(R Z7806 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩⟩,⟨⟨⟨(R Z348 u69 69),Z3309,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u85 Z1123 85),(R Z4783 u8 8),(R u85 Z1123 85),(R u85 Z1123 85)⟩,⟨Z1787,(R Z6370 u104 104),Z1787,Z1787⟩,⟨(R Z2589 u116 116),Z7443,(R Z2589 u116 116),(R Z2589 u116 116)⟩⟩,⟨⟨Z656,Z3574,Z656,Z656⟩,⟨(R u121 (R u91 Z1284 91) 121),Z4912,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R Z2009 u104 104),Z6590,(R Z2009 u104 104),(R Z2009 u104 104)⟩,⟨Z2798,Z7552,Z2798,Z2798⟩⟩,⟨⟨Z764,Z3854,Z764,Z764⟩,⟨Z1496,Z5361,Z1496,Z1496⟩,⟨(R u108 Z2272 108),Z7107,(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z2944 121),Z7718,(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z918,Z4468,Z918,Z918⟩,⟨(R u91 Z1591 91),Z5774,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2412,Z7334,Z2412,Z2412⟩,⟨Z3186,Z7848,Z3186,Z3186⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3209,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z967 91),Z4648,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨Z1641,(R Z6140 u104 104),Z1641,Z1641⟩,⟨Z2449,(R Z7362 u104 104),Z2449,Z2449⟩⟩,⟨⟨(R u10 Z465 10),Z3373,(R u10 Z465 10),(R u10 Z465 10)⟩,⟨Z1180,(R Z4810 u8 8),Z1180,Z1180⟩,⟨(R u4 Z1825 4),Z6482,(R u4 Z1825 4),(R u4 Z1825 4)⟩,⟨(R u56 (R u52 Z2648 52) 56),Z7476,(R u56 (R u52 Z2648 52) 56),(R u56 (R u52 Z2648 52) 56)⟩⟩,⟨⟨(R u10 Z683 10),Z3637,(R u10 Z683 10),(R u10 Z683 10)⟩,⟨(R u91 Z1382 91),Z5081,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 Z2145 108),Z6662,(R u108 Z2145 108),(R u108 Z2145 108)⟩,⟨Z2852,Z7646,Z2852,Z2852⟩⟩,⟨⟨(R Z799 u8 8),(R Z3991 u8 8),(R Z799 u8 8),(R Z799 u8 8)⟩,⟨Z1519,Z5438,Z1519,Z1519⟩,⟨(R u101 Z2320 101),Z7132,(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨(R u121 Z2982 121),(R Z7747 u104 104),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3260,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z1026,(R Z4735 u8 8),Z1026,Z1026⟩,⟨Z1657,Z6282,Z1657,Z1657⟩,⟨(R u57 Z2493 57),Z7391,(R u57 Z2493 57),(R u57 Z2493 57)⟩⟩,⟨⟨(R u91 Z546 91),Z3445,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨Z1206,(R Z4852 u8 8),Z1206,Z1206⟩,⟨(R u101 Z1894 101),Z6514,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨(R u52 Z2671 52),Z7510,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R (R Z722 u70 70) u74 74),Z3706,(R (R Z722 u70 70) u74 74),(R (R Z722 u70 70) u74 74)⟩,⟨(R u27 Z1400 27),Z5138,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u108 Z2201 108),Z7053,(R u108 Z2201 108),(R u108 Z2201 108)⟩,⟨(R u56 Z2869 56),Z7673,(R u56 Z2869 56),(R u56 Z2869 56)⟩⟩,⟨⟨Z821,Z4140,Z821,Z821⟩,⟨Z1539,Z5606,Z1539,Z1539⟩,⟨Z2365,Z7160,Z2365,Z2365⟩,⟨Z3105,Z7782,Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R u56 Z3281 56),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38),(R (R (R u6 (R Z271 u5 5) 6) u8 8) u38 38)⟩,⟨Z1106,(R Z4758 u8 8),Z1106,Z1106⟩,⟨Z1750,Z6326,Z1750,Z1750⟩,⟨(R u52 Z2556 52),Z7428,(R u52 Z2556 52),(R u52 Z2556 52)⟩⟩,⟨⟨Z618,Z3530,Z618,Z618⟩,⟨Z1244,(R Z4886 u8 8),Z1244,Z1244⟩,⟨(R u37 Z1969 37),Z6550,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u101 (R u85 Z2746 85) 101),Z7530,(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨Z749,Z3799,Z749,Z749⟩,⟨Z1450,Z5198,Z1450,Z1450⟩,⟨(R u108 Z2260 108),Z7079,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R u121 Z2931 121),Z7696,(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4327,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨(R u27 Z1558 27),Z5735,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨Z2388,Z7302,Z2388,Z2388⟩,⟨Z3166,(R Z7811 u104 104),Z3166,Z3166⟩⟩⟩,⟨⟨⟨Z387,(R Z3314 u120 120),Z387,Z387⟩,⟨(R u85 Z1130 85),(R Z4787 u8 8),(R u85 Z1130 85),(R u85 Z1130 85)⟩,⟨Z1796,Z6382,Z1796,Z1796⟩,⟨(R Z2593 u116 116),Z7448,(R Z2593 u116 116),(R Z2593 u116 116)⟩⟩,⟨⟨(R Z665 u69 69),Z3579,(R Z665 u69 69),(R Z665 u69 69)⟩,⟨Z1307,Z4939,Z1307,Z1307⟩,⟨(R u57 Z2067 57),Z6598,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R Z2802 u120 120),Z7558,(R Z2802 u120 120),(R Z2802 u120 120)⟩⟩,⟨⟨Z771,Z3861,Z771,Z771⟩,⟨Z1503,Z5373,Z1503,Z1503⟩,⟨Z2276,Z7112,Z2276,Z2276⟩,⟨(R u57 Z2949 57),Z7724,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z924,Z4520,Z924,Z924⟩,⟨(R u91 Z1598 91),Z5850,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨Z2418,Z7340,Z2418,Z2418⟩,Z3193⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3233,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z979 91),Z4672,(R u91 Z979 91),(R u91 Z979 91)⟩,⟨Z1645,Z6164,Z1645,Z1645⟩,⟨(R Z2460 u44 44),Z7368,(R Z2460 u44 44),(R Z2460 u44 44)⟩⟩,⟨⟨(R u10 Z475 10),Z3380,(R u10 Z475 10),(R u10 Z475 10)⟩,⟨Z1184,(R Z4827 u8 8),Z1184,Z1184⟩,⟨(R u52 (R u4 Z1834 4) 52),Z6489,(R u52 (R u4 Z1834 4) 52),(R u52 (R u4 Z1834 4) 52)⟩,⟨(R u56 (R u52 Z2653 52) 56),Z7481,(R u56 (R u52 Z2653 52) 56),(R u56 (R u52 Z2653 52) 56)⟩⟩,⟨⟨Z687,Z3644,Z687,Z687⟩,⟨(R u91 Z1387 91),Z5089,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 Z2157 108),Z6668,(R u108 Z2157 108),(R u108 Z2157 108)⟩,⟨(R Z2856 u120 120),Z7651,(R Z2856 u120 120),(R Z2856 u120 120)⟩⟩,⟨⟨Z806,(R Z4016 u8 8),Z806,Z806⟩,⟨Z1525,Z5452,Z1525,Z1525⟩,⟨Z2341,(R Z7137 u104 104),Z2341,Z2341⟩,⟨(R u57 (R u27 Z3014 27) 57),Z7758,(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3265,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R Z1041 u68 68) u116 116),(R Z4744 u8 8),(R (R Z1041 u68 68) u116 116),(R (R Z1041 u68 68) u116 116)⟩,⟨(R u37 (R u1 Z1677 1) 37),Z6288,(R u37 (R u1 Z1677 1) 37),(R u37 (R u1 Z1677 1) 37)⟩,⟨(R u121 Z2519 121),Z7401,(R u121 Z2519 121),(R u121 Z2519 121)⟩⟩,⟨⟨(R u91 Z555 91),Z3465,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u56 Z1214 56),(R Z4861 u8 8),(R u56 Z1214 56),(R u56 Z1214 56)⟩,⟨(R u101 Z1899 101),Z6524,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u37 Z2708 37),(R Z7514 u104 104),(R u37 Z2708 37),(R u37 Z2708 37)⟩⟩,⟨⟨Z728,Z3719,Z728,Z728⟩,⟨(R u91 Z1421 91),Z5151,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2211,(R Z7060 u104 104),Z2211,Z2211⟩,⟨(R u56 Z2873 56),Z7679,(R u56 Z2873 56),(R u56 Z2873 56)⟩⟩,⟨⟨Z825,Z4164,Z825,Z825⟩,⟨Z1543,Z5632,Z1543,Z1543⟩,⟨Z2374,Z7165,Z2374,Z2374⟩,⟨(R u57 Z3118 57),Z7788,(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩⟩,⟨⟨⟨(R (R Z322 u5 5) u8 8),Z3293,(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨Z1110,(R Z4762 u8 8),Z1110,Z1110⟩,⟨Z1758,Z6341,Z1758,Z1758⟩,⟨Z2573,Z7433,Z2573,Z2573⟩⟩,⟨⟨(R Z640 u5 5),Z3542,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R Z1251 u120 120),(R Z4901 u8 8),(R Z1251 u120 120),(R Z1251 u120 120)⟩,⟨(R u37 Z1973 37),Z6564,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨Z2758,Z7536,Z2758,Z2758⟩⟩,⟨⟨Z754,Z3823,Z754,Z754⟩,⟨(R Z1473 u21 21),Z5320,(R Z1473 u21 21),(R Z1473 u21 21)⟩,⟨(R u108 Z2264 108),Z7084,(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨(R u121 Z2936 121),Z7702,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z892,Z4384,Z892,Z892⟩,⟨(R u27 Z1565 27),Z5751,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2398,Z7308,Z2398,Z2398⟩,⟨Z3174,Z7834,Z3174,Z3174⟩⟩⟩,⟨⟨⟨(R (R Z403 u70 70) u104 104),Z3319,(R (R Z403 u70 70) u104 104),(R (R Z403 u70 70) u104 104)⟩,⟨Z1139,(R Z4793 u8 8),Z1139,Z1139⟩,⟨Z1801,Z6450,Z1801,Z1801⟩,⟨(R u52 Z2604 52),(R Z7453 u104 104),(R u52 Z2604 52),(R u52 Z2604 52)⟩⟩,⟨⟨(R Z670 u69 69),Z3602,(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R Z1354 u74 74),Z4988,(R Z1354 u74 74),(R Z1354 u74 74)⟩,⟨(R u121 Z2102 121),(R Z6610 u104 104),(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨Z2806,Z7565,Z2806,Z2806⟩⟩,⟨⟨Z775,Z3873,Z775,Z775⟩,⟨Z1507,Z5379,Z1507,Z1507⟩,⟨(R u37 Z2285 37),Z7117,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u57 Z2954 57),Z7731,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z929,Z4548,Z929,Z929⟩,⟨Z1621,Z6110,Z1621,Z1621⟩,⟨Z2430,Z7344,Z2430,Z2430⟩,Z3197⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3202,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z934,Z4572,Z934,Z934⟩,⟨Z1629,Z6126,Z1629,Z1629⟩,⟨Z2435,Z7351,Z2435,Z2435⟩⟩,⟨⟨(R u1 Z417 1),Z3341,(R u1 Z417 1),(R u1 Z417 1)⟩,⟨Z1168,(R Z4799 u8 8),Z1168,Z1168⟩,⟨Z1815,Z6460,Z1815,Z1815⟩,⟨Z2636,Z7460,Z2636,Z2636⟩⟩,⟨⟨Z675,Z3616,Z675,Z675⟩,⟨(R u27 Z1363 27),Z5072,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u10 Z2124 10),(R Z6620 u104 104),(R u10 Z2124 10),(R u10 Z2124 10)⟩,⟨(R u56 Z2813 56),Z7637,(R u56 Z2813 56),(R u56 Z2813 56)⟩⟩,⟨⟨Z784,Z3880,Z784,Z784⟩,⟨Z1512,Z5402,Z1512,Z1512⟩,⟨(R u101 Z2304 101),Z7123,(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨(R u121 Z2975 121),Z7738,(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3246,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u52 (R u4 Z999 4) 52),Z4700,(R u52 (R u4 Z999 4) 52),(R u52 (R u4 Z999 4) 52)⟩,⟨Z1650,Z6246,Z1650,Z1650⟩,⟨(R u108 Z2468 108),(R Z7375 u104 104),(R u108 Z2468 108),(R u108 Z2468 108)⟩⟩,⟨⟨(R u10 (R Z485 u2 2) 10),Z3390,(R u10 (R Z485 u2 2) 10),(R u10 (R Z485 u2 2) 10)⟩,⟨(R u85 Z1190 85),(R Z4836 u8 8),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u37 Z1880 37),Z6500,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨(R u56 (R u52 Z2660 52) 56),Z7501,(R u56 (R u52 Z2660 52) 56),(R u56 (R u52 Z2660 52) 56)⟩⟩,⟨⟨Z700,Z3665,Z700,Z700⟩,⟨(R u91 Z1392 91),Z5115,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R Z2191 u44 44),Z6702,(R Z2191 u44 44),(R Z2191 u44 44)⟩,⟨(R u56 Z2862 56),Z7658,(R u56 Z2862 56),(R u56 Z2862 56)⟩⟩,⟨⟨Z814,Z4072,Z814,Z814⟩,⟨Z1530,Z5468,Z1530,Z1530⟩,⟨(R Z2353 u38 38),Z7144,(R Z2353 u38 38),(R Z2353 u38 38)⟩,⟨(R u121 (R u91 Z3041 91) 121),Z7767,(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z162 u2 2) 4) u8 8),(R u56 Z3272 56),(R (R u4 (R Z162 u2 2) 4) u8 8),(R (R u4 (R Z162 u2 2) 4) u8 8)⟩,⟨(R u85 Z1083 85),(R Z4751 u8 8),(R u85 Z1083 85),(R u85 Z1083 85)⟩,⟨(R u101 (R u65 Z1704 65) 101),Z6310,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨Z2541,Z7408,Z2541,Z2541⟩⟩,⟨⟨(R u10 (R u4 Z567 4) 10),Z3475,(R u10 (R u4 Z567 4) 10),(R u10 (R u4 Z567 4) 10)⟩,⟨Z1230,(R Z4867 u8 8),Z1230,Z1230⟩,⟨(R u101 Z1939 101),Z6536,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨(R u101 Z2732 101),Z7521,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z737,Z3750,Z737,Z737⟩,⟨(R u91 Z1426 91),Z5164,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u108 Z2253 108),Z7070,(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u56 (R u52 Z2878 52) 56),Z7687,(R u56 (R u52 Z2878 52) 56),(R u56 (R u52 Z2878 52) 56)⟩⟩,⟨⟨Z830,Z4271,Z830,Z830⟩,⟨Z1548,Z5709,Z1548,Z1548⟩,⟨Z2379,Z7293,Z2379,Z2379⟩,⟨(R u121 Z3138 121),Z7796,(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩⟩,⟨⟨⟨Z334,Z3302,Z334,Z334⟩,⟨(R u6 Z1115 6),(R Z4769 u8 8),(R u6 Z1115 6),(R u6 Z1115 6)⟩,⟨Z1763,Z6360,Z1763,Z1763⟩,⟨Z2586,Z7439,Z2586,Z2586⟩⟩,⟨⟨Z648,Z3566,Z648,Z648⟩,⟨(R u57 (R u27 Z1267 27) 57),Z4908,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z1998 101),Z6580,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨Z2784,(R Z7543 u104 104),Z2784,Z2784⟩⟩,⟨⟨Z760,Z3839,Z760,Z760⟩,⟨Z1483,Z5342,Z1483,Z1483⟩,⟨(R u108 Z2269 108),Z7092,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u121 Z2941 121),(R Z7709 u104 104),(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨(R Z908 u2 2),Z4444,(R Z908 u2 2),(R Z908 u2 2)⟩,⟨(R u91 Z1585 91),Z5771,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2408,Z7319,Z2408,Z2408⟩,⟨Z3181,Z7842,Z3181,Z3181⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z3206,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨(R u27 Z947 27),Z4596,(R u27 Z947 27),(R u27 Z947 27)⟩,⟨Z1634,(R Z6137 u104 104),Z1634,Z1634⟩,⟨Z2443,Z7359,Z2443,Z2443⟩⟩,⟨⟨(R u65 Z450 65),Z3355,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u85 Z1176 85),(R Z4803 u8 8),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u52 Z1821 52),(R Z6464 u104 104),(R u52 Z1821 52),(R u52 Z1821 52)⟩,⟨(R Z2644 u116 116),(R Z7466 u104 104),(R Z2644 u116 116),(R Z2644 u116 116)⟩⟩,⟨⟨(R u6 Z679 6),Z3632,(R u6 Z679 6),(R u6 Z679 6)⟩,⟨(R u91 Z1379 91),Z5077,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u10 Z2137 10),(R Z6624 u104 104),(R u10 Z2137 10),(R u10 Z2137 10)⟩,⟨Z2845,Z7642,Z2845,Z2845⟩⟩,⟨⟨Z793,(R Z3975 u8 8),Z793,Z793⟩,⟨Z1516,Z5418,Z1516,Z1516⟩,⟨(R u101 Z2313 101),Z7128,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨(R u121 Z2979 121),(R Z7743 u104 104),(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z90 1) 4),Z3257,(R u4 (R u1 Z90 1) 4),(R u4 (R u1 Z90 1) 4)⟩,⟨(R u52 (R u4 Z1008 4) 52),Z4728,(R u52 (R u4 Z1008 4) 52),(R u52 (R u4 Z1008 4) 52)⟩,⟨Z1654,(R Z6262 u104 104),Z1654,Z1654⟩,⟨Z2477,Z7386,Z2477,Z2477⟩⟩,⟨⟨(R u27 Z531 27),Z3420,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1201,(R Z4847 u8 8),Z1201,Z1201⟩,⟨(R u101 Z1890 101),(R Z6504 u104 104),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u56 (R u52 Z2664 52) 56),Z7506,(R u56 (R u52 Z2664 52) 56),(R u56 (R u52 Z2664 52) 56)⟩⟩,⟨⟨(R (R Z718 u70 70) u74 74),Z3691,(R (R Z718 u70 70) u74 74),(R (R Z718 u70 70) u74 74)⟩,⟨(R u27 Z1397 27),Z5124,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u108 Z2197 108),Z6707,(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u56 (R u52 Z2866 52) 56),(R Z7664 u104 104),(R u56 (R u52 Z2866 52) 56),(R u56 (R u52 Z2866 52) 56)⟩⟩,⟨⟨Z818,Z4096,Z818,Z818⟩,⟨Z1536,Z5545,Z1536,Z1536⟩,⟨Z2359,(R Z7150 u104 104),Z2359,Z2359⟩,⟨(R u108 Z3094 108),(R Z7773 u104 104),(R u108 Z3094 108),(R u108 Z3094 108)⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z167 u2 2) 4) u8 8),Z3277,(R (R u4 (R Z167 u2 2) 4) u8 8),(R (R u4 (R Z167 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1093 u69 69) 85),(R Z4755 u8 8),(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z1734 u2 2) u38 38),(R Z6318 u104 104),(R (R Z1734 u2 2) u38 38),(R (R Z1734 u2 2) u38 38)⟩,⟨Z2548,Z7424,Z2548,Z2548⟩⟩,⟨⟨(R u108 Z598 108),Z3491,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1238,(R Z4880 u8 8),Z1238,Z1238⟩,⟨(R u37 Z1960 37),(R Z6540 u104 104),(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u101 Z2740 101),Z7526,(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨Z742,Z3758,Z742,Z742⟩,⟨(R u91 Z1430 91),Z5180,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u108 Z2257 108),(R Z7074 u104 104),(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R u57 Z2924 57),Z7692,(R u57 Z2924 57),(R u57 Z2924 57)⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4296,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨Z1552,Z5714,Z1552,Z1552⟩,⟨Z2383,Z7298,Z2383,Z2383⟩,⟨(R u121 Z3150 121),(R Z7807 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩⟩,⟨⟨⟨(R Z349 u69 69),(R Z3311 u120 120),(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u85 Z1125 85),(R Z4784 u8 8),(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨Z1788,(R Z6371 u104 104),Z1788,Z1788⟩,⟨(R Z2590 u116 116),Z7444,(R Z2590 u116 116),(R Z2590 u116 116)⟩⟩,⟨⟨Z657,Z3575,Z657,Z657⟩,⟨(R u121 (R u91 Z1293 91) 121),Z4915,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u56 Z2028 56),Z6592,(R u56 Z2028 56),(R u56 Z2028 56)⟩,⟨Z2799,Z7554,Z2799,Z2799⟩⟩,⟨⟨Z765,Z3858,Z765,Z765⟩,⟨Z1500,Z5363,Z1500,Z1500⟩,⟨(R u108 Z2273 108),Z7108,(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z2945 121),Z7720,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z920,Z4476,Z920,Z920⟩,⟨(R u91 Z1592 91),Z5776,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨Z2414,(R Z7335 u104 104),Z2414,Z2414⟩,⟨Z3187,Z7852,Z3187,Z3187⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3210,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),Z4652,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1642,Z6158,Z1642,Z1642⟩,⟨Z2450,Z7364,Z2450,Z2450⟩⟩,⟨⟨(R u10 Z466 10),Z3375,(R u10 Z466 10),(R u10 Z466 10)⟩,⟨Z1181,(R Z4811 u8 8),Z1181,Z1181⟩,⟨(R u52 (R u4 Z1828 4) 52),Z6484,(R u52 (R u4 Z1828 4) 52),(R u52 (R u4 Z1828 4) 52)⟩,⟨(R u52 Z2649 52),Z7477,(R u52 Z2649 52),(R u52 Z2649 52)⟩⟩,⟨⟨(R u10 Z684 10),Z3639,(R u10 Z684 10),(R u10 Z684 10)⟩,⟨(R u91 Z1383 91),Z5082,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2148,Z6663,Z2148,Z2148⟩,⟨(R Z2853 u120 120),Z7647,(R Z2853 u120 120),(R Z2853 u120 120)⟩⟩,⟨⟨(R Z801 u8 8),(R Z4007 u8 8),(R Z801 u8 8),(R Z801 u8 8)⟩,⟨Z1520,Z5441,Z1520,Z1520⟩,⟨(R u101 Z2322 101),Z7134,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨Z2998,Z7754,Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3262,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1038 u68 68) u116 116),(R Z4740 u8 8),(R (R Z1038 u68 68) u116 116),(R (R Z1038 u68 68) u116 116)⟩,⟨Z1658,Z6284,Z1658,Z1658⟩,⟨(R u57 Z2497 57),Z7395,(R u57 Z2497 57),(R u57 Z2497 57)⟩⟩,⟨⟨(R u91 Z548 91),Z3446,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u56 Z1208 56),(R Z4856 u8 8),(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨(R u101 Z1895 101),Z6515,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2700,Z7511,Z2700,Z2700⟩⟩,⟨⟨(R (R Z723 u70 70) u74 74),Z3710,(R (R Z723 u70 70) u74 74),(R (R Z723 u70 70) u74 74)⟩,⟨(R u27 Z1401 27),Z5141,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u108 Z2203 108),Z7054,(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u56 (R u52 Z2870 52) 56),Z7675,(R u56 (R u52 Z2870 52) 56),(R u56 (R u52 Z2870 52) 56)⟩⟩,⟨⟨Z822,Z4148,Z822,Z822⟩,⟨Z1540,Z5610,Z1540,Z1540⟩,⟨Z2367,Z7161,Z2367,Z2367⟩,⟨(R u57 Z3106 57),Z7784,(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R u56 Z3282 56),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38),(R (R u6 (R (R Z272 u2 2) u5 5) 6) u38 38)⟩,⟨(R u6 Z1107 6),(R Z4759 u8 8),(R u6 Z1107 6),(R u6 Z1107 6)⟩,⟨Z1752,Z6330,Z1752,Z1752⟩,⟨(R u52 Z2557 52),Z7429,(R u52 Z2557 52),(R u52 Z2557 52)⟩⟩,⟨⟨Z621,Z3536,Z621,Z621⟩,⟨Z1248,(R Z4887 u8 8),Z1248,Z1248⟩,⟨(R u37 Z1970 37),Z6552,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨Z2753,(R Z7531 u104 104),Z2753,Z2753⟩⟩,⟨⟨Z751,Z3805,Z751,Z751⟩,⟨Z1457,Z5316,Z1457,Z1457⟩,⟨(R u108 Z2261 108),Z7080,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u121 Z2932 121),(R Z7697 u104 104),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z883,Z4328,Z883,Z883⟩,⟨(R u27 Z1559 27),Z5736,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨Z2389,Z7304,Z2389,Z2389⟩,⟨Z3168,(R Z7815 u104 104),Z3168,Z3168⟩⟩⟩,⟨⟨⟨(R (R Z400 u68 68) u70 70),(R Z3315 u120 120),(R (R Z400 u68 68) u70 70),(R (R Z400 u68 68) u70 70)⟩,⟨Z1132,(R Z4788 u8 8),Z1132,Z1132⟩,⟨Z1797,Z6390,Z1797,Z1797⟩,⟨Z2594,Z7450,Z2594,Z2594⟩⟩,⟨⟨(R Z666 u69 69),Z3589,(R Z666 u69 69),(R Z666 u69 69)⟩,⟨(R u10 Z1324 10),Z4942,(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2086,Z6600,Z2086,Z2086⟩,⟨(R Z2803 u120 120),Z7559,(R Z2803 u120 120),(R Z2803 u120 120)⟩⟩,⟨⟨Z772,Z3864,Z772,Z772⟩,⟨Z1504,Z5375,Z1504,Z1504⟩,⟨(R u37 Z2278 37),Z7113,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u57 Z2950 57),Z7725,(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z925,Z4528,Z925,Z925⟩,⟨Z1606,Z5851,Z1606,Z1606⟩,⟨Z2424,Z7341,Z2424,Z2424⟩,Z3194⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3234,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u91 Z980 91),Z4676,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1646,Z6168,Z1646,Z1646⟩,⟨(R u108 Z2462 108),Z7369,(R u108 Z2462 108),(R u108 Z2462 108)⟩⟩,⟨⟨(R u10 Z478 10),Z3382,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u85 Z1186 85),(R Z4828 u8 8),(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u52 (R u4 Z1837 4) 52),Z6490,(R u52 (R u4 Z1837 4) 52),(R u52 (R u4 Z1837 4) 52)⟩,⟨(R u56 (R u52 Z2654 52) 56),Z7482,(R u56 (R u52 Z2654 52) 56),(R u56 (R u52 Z2654 52) 56)⟩⟩,⟨⟨(R u10 (R u6 Z688 6) 10),Z3645,(R u10 (R u6 Z688 6) 10),(R u10 (R u6 Z688 6) 10)⟩,⟨(R u91 Z1388 91),Z5090,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2160,Z6672,Z2160,Z2160⟩,⟨(R Z2857 u120 120),(R Z7652 u104 104),(R Z2857 u120 120),(R Z2857 u120 120)⟩⟩,⟨⟨Z808,(R Z4028 u8 8),Z808,Z808⟩,⟨Z1526,Z5461,Z1526,Z1526⟩,⟨Z2342,Z7139,Z2342,Z2342⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7760,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u56 Z3266 56),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u85 Z1069 85),(R Z4745 u8 8),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 (R u1 Z1678 1) 37),Z6292,(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,⟨(R u121 Z2523 121),Z7402,(R u121 Z2523 121),(R u121 Z2523 121)⟩⟩,⟨⟨(R u91 Z557 91),Z3469,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u56 Z1216 56),(R Z4862 u8 8),(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨(R u101 Z1901 101),Z6525,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R u37 Z2712 37),Z7516,(R u37 Z2712 37),(R u37 Z2712 37)⟩⟩,⟨⟨Z729,Z3722,Z729,Z729⟩,⟨(R u91 Z1422 91),Z5152,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2222,Z7062,Z2222,Z2222⟩,⟨(R u56 Z2874 56),Z7680,(R u56 Z2874 56),(R u56 Z2874 56)⟩⟩,⟨⟨Z826,Z4168,Z826,Z826⟩,⟨Z1544,Z5635,Z1544,Z1544⟩,⟨Z2375,Z7166,Z2375,Z2375⟩,⟨(R u57 Z3123 57),Z7789,(R u57 Z3123 57),(R u57 Z3123 57)⟩⟩⟩,⟨⟨⟨(R (R Z323 u5 5) u8 8),Z3294,(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u6 Z1111 6),(R Z4765 u8 8),(R u6 Z1111 6),(R u6 Z1111 6)⟩,⟨Z1759,Z6344,Z1759,Z1759⟩,⟨Z2574,Z7434,Z2574,Z2574⟩⟩,⟨⟨(R Z642 u5 5),Z3543,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R Z1252 u120 120),(R Z4902 u8 8),(R Z1252 u120 120),(R Z1252 u120 120)⟩,⟨(R u37 Z1974 37),Z6566,(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u56 Z2764 56),Z7537,(R u56 Z2764 56),(R u56 Z2764 56)⟩⟩,⟨⟨Z755,Z3830,Z755,Z755⟩,⟨(R u85 Z1475 85),Z5325,(R u85 Z1475 85),(R u85 Z1475 85)⟩,⟨(R u108 Z2265 108),Z7085,(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u121 Z2937 121),Z7703,(R u121 Z2937 121),(R u121 Z2937 121)⟩⟩,⟨⟨Z898,Z4428,Z898,Z898⟩,⟨(R u27 Z1566 27),Z5752,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2401,Z7310,Z2401,Z2401⟩,⟨Z3175,Z7835,Z3175,Z3175⟩⟩⟩,⟨⟨⟨(R (R (R Z405 u68 68) u70 70) u104 104),Z3321,(R (R (R Z405 u68 68) u70 70) u104 104),(R (R (R Z405 u68 68) u70 70) u104 104)⟩,⟨(R Z1147 u70 70),(R Z4794 u8 8),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1808,Z6452,Z1808,Z1808⟩,⟨Z2606,Z7455,Z2606,Z2606⟩⟩,⟨⟨Z671,Z3603,Z671,Z671⟩,⟨Z1355,Z5014,Z1355,Z1355⟩,⟨(R u121 Z2106 121),(R Z6612 u104 104),(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨(R u56 Z2807 56),Z7566,(R u56 Z2807 56),(R u56 Z2807 56)⟩⟩,⟨⟨Z776,Z3874,Z776,Z776⟩,⟨Z1508,Z5380,Z1508,Z1508⟩,⟨(R u37 Z2290 37),Z7118,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨(R u57 Z2956 57),Z7732,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z930,Z4556,Z930,Z930⟩,⟨Z1622,Z6112,Z1622,Z1622⟩,⟨Z2431,(R Z7345 u104 104),Z2431,Z2431⟩,Z3198⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3203,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z935,Z4580,Z935,Z935⟩,⟨Z1630,Z6128,Z1630,Z1630⟩,⟨Z2437,Z7352,Z2437,Z2437⟩⟩,⟨⟨(R u1 Z424 1),Z3351,(R u1 Z424 1),(R u1 Z424 1)⟩,⟨(R Z1170 u21 21),(R Z4800 u8 8),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨Z1817,(R Z6461 u104 104),Z1817,Z1817⟩,⟨Z2639,(R Z7462 u104 104),Z2639,Z2639⟩⟩,⟨⟨(R u10 (R u6 Z676 6) 10),Z3617,(R u10 (R u6 Z676 6) 10),(R u10 (R u6 Z676 6) 10)⟩,⟨(R u27 Z1365 27),Z5073,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u10 Z2126 10),(R Z6621 u104 104),(R u10 Z2126 10),(R u10 Z2126 10)⟩,⟨(R u56 Z2815 56),Z7638,(R u56 Z2815 56),(R u56 Z2815 56)⟩⟩,⟨⟨Z787,Z3881,Z787,Z787⟩,⟨Z1513,Z5405,Z1513,Z1513⟩,⟨(R u101 Z2307 101),Z7125,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨(R u121 Z2976 121),Z7739,(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩⟩,⟨⟨⟨(R (R (R Z87 u68 68) u70 70) u74 74),Z3247,(R (R (R Z87 u68 68) u70 70) u74 74),(R (R (R Z87 u68 68) u70 70) u74 74)⟩,⟨(R u4 Z1001 4),Z4704,(R u4 Z1001 4),(R u4 Z1001 4)⟩,⟨Z1651,Z6247,Z1651,Z1651⟩,⟨Z2471,(R Z7376 u104 104),Z2471,Z2471⟩⟩,⟨⟨Z512,Z3413,Z512,Z512⟩,⟨Z1193,(R Z4838 u8 8),Z1193,Z1193⟩,⟨(R u37 Z1885 37),(R Z6501 u104 104),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R u52 Z2661 52),Z7502,(R u52 Z2661 52),(R u52 Z2661 52)⟩⟩,⟨⟨Z701,Z3670,Z701,Z701⟩,⟨(R u91 Z1393 91),Z5116,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2193 u44 44),Z6703,(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u56 Z2863 56),Z7659,(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z815,Z4080,Z815,Z815⟩,⟨Z1533,Z5491,Z1533,Z1533⟩,⟨(R Z2354 u38 38),(R Z7146 u104 104),(R Z2354 u38 38),(R Z2354 u38 38)⟩,⟨Z3052,Z7768,Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R (R u4 (R Z163 u2 2) 4) u8 8),(R u56 Z3273 56),(R (R u4 (R Z163 u2 2) 4) u8 8),(R (R u4 (R Z163 u2 2) 4) u8 8)⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z4752 u8 8),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨Z1712,Z6314,Z1712,Z1712⟩,⟨(R u52 Z2544 52),Z7409,(R u52 Z2544 52),(R u52 Z2544 52)⟩⟩,⟨⟨(R u10 (R u4 Z576 4) 10),Z3477,(R u10 (R u4 Z576 4) 10),(R u10 (R u4 Z576 4) 10)⟩,⟨Z1232,(R Z4869 u8 8),Z1232,Z1232⟩,⟨(R (R Z1957 u70 70) u104 104),(R Z6537 u104 104),(R (R Z1957 u70 70) u104 104),(R (R Z1957 u70 70) u104 104)⟩,⟨(R u101 Z2734 101),Z7522,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨Z738,Z3752,Z738,Z738⟩,⟨(R u91 Z1427 91),Z5165,(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u108 Z2254 108),Z7071,(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u56 Z2879 56),Z7688,(R u56 Z2879 56),(R u56 Z2879 56)⟩⟩,⟨⟨(R u1 Z833 1),Z4272,(R u1 Z833 1),(R u1 Z833 1)⟩,⟨Z1549,Z5710,Z1549,Z1549⟩,⟨Z2380,Z7295,Z2380,Z2380⟩,⟨(R u121 Z3142 121),(R Z7803 u104 104),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩⟩,⟨⟨⟨Z336,Z3303,Z336,Z336⟩,⟨(R Z1117 u21 21),(R Z4776 u8 8),(R Z1117 u21 21),(R Z1117 u21 21)⟩,⟨Z1765,Z6362,Z1765,Z1765⟩,⟨Z2587,Z7441,Z2587,Z2587⟩⟩,⟨⟨Z650,Z3570,Z650,Z650⟩,⟨(R u57 (R u27 Z1269 27) 57),Z4910,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z1999 101),Z6582,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨Z2796,(R Z7544 u104 104),Z2796,Z2796⟩⟩,⟨⟨Z761,Z3841,Z761,Z761⟩,⟨(R u85 Z1487 85),Z5345,(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R u108 Z2270 108),Z7093,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z2942 121),(R Z7710 u104 104),(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨(R Z909 u2 2),Z4448,(R Z909 u2 2),(R Z909 u2 2)⟩,⟨(R u91 Z1586 91),Z5772,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2409,Z7332,Z2409,Z2409⟩,⟨Z3182,Z7846,Z3182,Z3182⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3207,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z951 27),Z4616,(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1635,(R Z6138 u104 104),Z1635,Z1635⟩,⟨Z2444,Z7360,Z2444,Z2444⟩⟩,⟨⟨(R Z455 u74 74),Z3359,(R Z455 u74 74),(R Z455 u74 74)⟩,⟨(R u85 Z1177 85),(R Z4806 u8 8),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u4 Z1822 4),Z6470,(R u4 Z1822 4),(R u4 Z1822 4)⟩,⟨(R Z2645 u116 116),(R Z7467 u104 104),(R Z2645 u116 116),(R Z2645 u116 116)⟩⟩,⟨⟨(R u6 Z680 6),Z3633,(R u6 Z680 6),(R u6 Z680 6)⟩,⟨(R u91 Z1380 91),Z5078,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2138 u44 44),(R Z6628 u104 104),(R Z2138 u44 44),(R Z2138 u44 44)⟩,⟨Z2849,Z7643,Z2849,Z2849⟩⟩,⟨⟨Z796,(R Z3979 u8 8),Z796,Z796⟩,⟨Z1517,Z5431,Z1517,Z1517⟩,⟨(R u101 Z2316 101),(R Z7129 u104 104),(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨(R u121 Z2980 121),(R Z7745 u104 104),(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩⟩,⟨⟨⟨(R u4 (R u1 Z91 1) 4),Z3258,(R u4 (R u1 Z91 1) 4),(R u4 (R u1 Z91 1) 4)⟩,⟨(R u52 (R u4 Z1009 4) 52),(R Z4733 u8 8),(R u52 (R u4 Z1009 4) 52),(R u52 (R u4 Z1009 4) 52)⟩,⟨Z1655,(R Z6263 u104 104),Z1655,Z1655⟩,⟨(R u108 Z2480 108),Z7387,(R u108 Z2480 108),(R u108 Z2480 108)⟩⟩,⟨⟨(R u91 Z541 91),Z3441,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨Z1202,(R Z4849 u8 8),Z1202,Z1202⟩,⟨(R u101 Z1891 101),Z6512,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u56 (R u52 Z2665 52) 56),Z7507,(R u56 (R u52 Z2665 52) 56),(R u56 (R u52 Z2665 52) 56)⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),Z3692,(R (R Z719 u70 70) u74 74),(R (R Z719 u70 70) u74 74)⟩,⟨(R u27 Z1398 27),Z5126,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u108 Z2198 108),Z6709,(R u108 Z2198 108),(R u108 Z2198 108)⟩,⟨(R u56 Z2867 56),(R Z7665 u104 104),(R u56 Z2867 56),(R u56 Z2867 56)⟩⟩,⟨⟨Z819,Z4116,Z819,Z819⟩,⟨Z1537,Z5587,Z1537,Z1537⟩,⟨Z2361,(R Z7151 u104 104),Z2361,Z2361⟩,⟨(R u108 Z3097 108),(R Z7774 u104 104),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩⟩,⟨⟨⟨(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R u56 Z3278 56),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38),(R (R (R u6 (R (R Z269 u2 2) u5 5) 6) u8 8) u38 38)⟩,⟨(R u85 (R Z1094 u69 69) 85),(R Z4756 u8 8),(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z1735 u2 2) u38 38),(R Z6319 u104 104),(R (R Z1735 u2 2) u38 38),(R (R Z1735 u2 2) u38 38)⟩,⟨(R u52 Z2553 52),Z7425,(R u52 Z2553 52),(R u52 Z2553 52)⟩⟩,⟨⟨(R u108 Z610 108),Z3495,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨Z1239,(R Z4882 u8 8),Z1239,Z1239⟩,⟨(R u37 Z1961 37),Z6546,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7528,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z744,Z3760,Z744,Z744⟩,⟨Z1446,Z5184,Z1446,Z1446⟩,⟨(R u108 Z2258 108),Z7076,(R u108 Z2258 108),(R u108 Z2258 108)⟩,⟨(R u57 Z2929 57),Z7694,(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u65 Z866 65),Z4304,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1553,Z5716,Z1553,Z1553⟩,⟨Z2385,(R Z7299 u104 104),Z2385,Z2385⟩,⟨Z3155,(R Z7809 u104 104),Z3155,Z3155⟩⟩⟩,⟨⟨⟨(R Z350 u69 69),(R Z3312 u120 120),(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u85 Z1126 85),(R Z4785 u8 8),(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨Z1789,(R Z6372 u104 104),Z1789,Z1789⟩,⟨(R Z2591 u116 116),(R Z7445 u104 104),(R Z2591 u116 116),(R Z2591 u116 116)⟩⟩,⟨⟨Z660,Z3577,Z660,Z660⟩,⟨(R u121 (R u91 Z1295 91) 121),Z4918,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R (R Z2033 u8 8) u38 38),Z6593,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R Z2800 u120 120),Z7555,(R Z2800 u120 120),(R Z2800 u120 120)⟩⟩,⟨⟨Z768,Z3859,Z768,Z768⟩,⟨Z1501,Z5366,Z1501,Z1501⟩,⟨(R u108 Z2274 108),Z7109,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨Z2946,Z7721,Z2946,Z2946⟩⟩,⟨⟨Z921,Z4512,Z921,Z921⟩,⟨(R u91 Z1596 91),Z5780,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2416,Z7337,Z2416,Z2416⟩,Z3188⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3211,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z973 91),Z4664,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨Z1643,Z6160,Z1643,Z1643⟩,⟨Z2451,Z7365,Z2451,Z2451⟩⟩,⟨⟨(R u10 Z471 10),Z3376,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨Z1182,(R Z4812 u8 8),Z1182,Z1182⟩,⟨(R u52 Z1830 52),Z6485,(R u52 Z1830 52),(R u52 Z1830 52)⟩,⟨(R u52 Z2651 52),Z7478,(R u52 Z2651 52),(R u52 Z2651 52)⟩⟩,⟨⟨(R u6 Z685 6),Z3641,(R u6 Z685 6),(R u6 Z685 6)⟩,⟨(R u91 Z1384 91),Z5083,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 Z2154 108),Z6664,(R u108 Z2154 108),(R u108 Z2154 108)⟩,⟨(R Z2854 u120 120),Z7649,(R Z2854 u120 120),(R Z2854 u120 120)⟩⟩,⟨⟨(R Z803 u8 8),(R Z4008 u8 8),(R Z803 u8 8),(R Z803 u8 8)⟩,⟨Z1521,Z5442,Z1521,Z1521⟩,⟨Z2325,Z7135,Z2325,Z2325⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7756,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3263,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1039 u68 68) u116 116),(R Z4741 u8 8),(R (R Z1039 u68 68) u116 116),(R (R Z1039 u68 68) u116 116)⟩,⟨(R u37 (R u1 Z1666 1) 37),Z6285,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u57 Z2503 57),Z7396,(R u57 Z2503 57),(R u57 Z2503 57)⟩⟩,⟨⟨(R u91 Z550 91),Z3460,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u56 Z1210 56),(R Z4857 u8 8),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨(R u101 Z1896 101),Z6516,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u37 Z2703 37),Z7512,(R u37 Z2703 37),(R u37 Z2703 37)⟩⟩,⟨⟨Z724,Z3716,Z724,Z724⟩,⟨(R u27 Z1402 27),Z5145,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u108 Z2205 108),Z7058,(R u108 Z2205 108),(R u108 Z2205 108)⟩,⟨(R u56 (R u52 Z2871 52) 56),Z7676,(R u56 (R u52 Z2871 52) 56),(R u56 (R u52 Z2871 52) 56)⟩⟩,⟨⟨Z823,Z4152,Z823,Z823⟩,⟨Z1541,Z5611,Z1541,Z1541⟩,⟨Z2369,Z7162,Z2369,Z2369⟩,⟨(R u57 Z3110 57),Z7785,(R u57 Z3110 57),(R u57 Z3110 57)⟩⟩⟩,⟨⟨⟨Z300,(R u56 Z3284 56),Z300,Z300⟩,⟨Z1108,(R Z4760 u8 8),Z1108,Z1108⟩,⟨Z1754,Z6338,Z1754,Z1754⟩,⟨Z2559,Z7431,Z2559,Z2559⟩⟩,⟨⟨Z622,Z3539,Z622,Z622⟩,⟨(R Z1249 u120 120),(R Z4888 u8 8),(R Z1249 u120 120),(R Z1249 u120 120)⟩,⟨(R u37 Z1971 37),Z6558,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u56 Z2754 56),Z7533,(R u56 Z2754 56),(R u56 Z2754 56)⟩⟩,⟨⟨Z752,Z3806,Z752,Z752⟩,⟨(R Z1469 u21 21),Z5317,(R Z1469 u21 21),(R Z1469 u21 21)⟩,⟨(R u108 Z2262 108),Z7081,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u121 Z2934 121),Z7699,(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z885,Z4332,Z885,Z885⟩,⟨(R u27 Z1560 27),Z5737,(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2392,Z7305,Z2392,Z2392⟩,⟨Z3172,(R Z7816 u104 104),Z3172,Z3172⟩⟩⟩,⟨⟨⟨(R (R (R Z401 u68 68) u70 70) u104 104),(R Z3316 u120 120),(R (R (R Z401 u68 68) u70 70) u104 104),(R (R (R Z401 u68 68) u70 70) u104 104)⟩,⟨Z1134,(R Z4789 u8 8),Z1134,Z1134⟩,⟨Z1798,Z6392,Z1798,Z1798⟩,⟨(R u52 Z2597 52),Z7451,(R u52 Z2597 52),(R u52 Z2597 52)⟩⟩,⟨⟨(R Z668 u69 69),Z3591,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨Z1329,Z4981,Z1329,Z1329⟩,⟨(R u121 Z2093 121),(R Z6606 u104 104),(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨Z2804,Z7560,Z2804,Z2804⟩⟩,⟨⟨Z773,Z3866,Z773,Z773⟩,⟨Z1505,Z5376,Z1505,Z1505⟩,⟨(R u37 Z2281 37),Z7115,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨(R u57 Z2952 57),Z7726,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z927,Z4536,Z927,Z927⟩,⟨Z1608,Z5872,Z1608,Z1608⟩,⟨Z2427,Z7342,Z2427,Z2427⟩,Z3195⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3239,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u91 Z982 91),Z4684,(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1647,Z6234,Z1647,Z1647⟩,⟨Z2464,(R Z7371 u104 104),Z2464,Z2464⟩⟩,⟨⟨(R u10 (R Z480 u2 2) 10),Z3384,(R u10 (R Z480 u2 2) 10),(R u10 (R Z480 u2 2) 10)⟩,⟨(R u85 Z1187 85),(R Z4831 u8 8),(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z1846 108),Z6491,(R u108 Z1846 108),(R u108 Z1846 108)⟩,⟨(R u52 Z2656 52),Z7486,(R u52 Z2656 52),(R u52 Z2656 52)⟩⟩,⟨⟨(R u10 (R u6 Z689 6) 10),Z3651,(R u10 (R u6 Z689 6) 10),(R u10 (R u6 Z689 6) 10)⟩,⟨(R u91 Z1389 91),Z5091,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R Z2168 u74 74),Z6678,(R Z2168 u74 74),(R Z2168 u74 74)⟩,⟨Z2858,Z7654,Z2858,Z2858⟩⟩,⟨⟨Z811,(R Z4040 u8 8),Z811,Z811⟩,⟨Z1527,Z5462,Z1527,Z1527⟩,⟨Z2345,Z7140,Z2345,Z2345⟩,⟨(R u121 (R u91 Z3029 91) 121),Z7761,(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩⟩,⟨⟨⟨(R Z139 u68 68),Z3268,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨(R u85 Z1070 85),(R Z4748 u8 8),(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 (R u65 Z1692 65) 101),Z6294,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u121 Z2525 121),(R Z7403 u104 104),(R u121 Z2525 121),(R u121 Z2525 121)⟩⟩,⟨⟨(R u91 Z558 91),Z3470,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u56 Z1219 56),(R Z4863 u8 8),(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6530,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨(R u37 Z2714 37),Z7517,(R u37 Z2714 37),(R u37 Z2714 37)⟩⟩,⟨⟨Z732,Z3724,Z732,Z732⟩,⟨(R u91 Z1423 91),Z5154,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u108 Z2250 108),Z7063,(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u56 Z2875 56),Z7681,(R u56 Z2875 56),(R u56 Z2875 56)⟩⟩,⟨⟨Z827,Z4183,Z827,Z827⟩,⟨Z1545,Z5636,Z1545,Z1545⟩,⟨Z2376,Z7170,Z2376,Z2376⟩,⟨(R u121 Z3132 121),Z7790,(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩⟩,⟨⟨⟨(R (R Z324 u5 5) u8 8),Z3296,(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u6 Z1112 6),(R Z4766 u8 8),(R u6 Z1112 6),(R u6 Z1112 6)⟩,⟨Z1760,Z6354,Z1760,Z1760⟩,⟨Z2577,Z7435,Z2577,Z2577⟩⟩,⟨⟨(R Z643 u5 5),Z3546,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R Z1253 u120 120),(R Z4903 u8 8),(R Z1253 u120 120),(R Z1253 u120 120)⟩,⟨(R u101 Z1995 101),Z6568,(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u56 Z2766 56),Z7538,(R u56 Z2766 56),(R u56 Z2766 56)⟩⟩,⟨⟨Z757,Z3833,Z757,Z757⟩,⟨Z1476,Z5332,Z1476,Z1476⟩,⟨(R u108 Z2266 108),Z7086,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u121 Z2938 121),Z7704,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨(R Z904 u2 2),Z4431,(R Z904 u2 2),(R Z904 u2 2)⟩,⟨(R u27 Z1570 27),Z5756,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨Z2404,Z7311,Z2404,Z2404⟩,⟨Z3178,Z7836,Z3178,Z3178⟩⟩⟩,⟨⟨⟨Z406,Z3322,Z406,Z406⟩,⟨Z1148,(R Z4796 u8 8),Z1148,Z1148⟩,⟨Z1812,Z6454,Z1812,Z1812⟩,⟨Z2613,Z7456,Z2613,Z2613⟩⟩,⟨⟨(R u10 Z672 10),Z3613,(R u10 Z672 10),(R u10 Z672 10)⟩,⟨(R Z1356 u74 74),Z5015,(R Z1356 u74 74),(R Z1356 u74 74)⟩,⟨(R u121 Z2109 121),(R Z6617 u104 104),(R u121 Z2109 121),(R u121 Z2109 121)⟩,⟨(R u56 Z2808 56),Z7633,(R u56 Z2808 56),(R u56 Z2808 56)⟩⟩,⟨⟨Z777,Z3875,Z777,Z777⟩,⟨Z1509,Z5381,Z1509,Z1509⟩,⟨(R u37 Z2291 37),Z7119,(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨Z2972,(R Z7733 u104 104),Z2972,Z2972⟩⟩,⟨⟨Z931,Z4560,Z931,Z931⟩,⟨Z1625,Z6114,Z1625,Z1625⟩,⟨Z2432,Z7347,Z2432,Z2432⟩,Z3199⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p42614 ok42614)
