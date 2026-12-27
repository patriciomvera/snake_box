import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s34843 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 57349) (lf 57349)) (node (lf 55528357437477) (lf 7896017195049270280216) (lf 55528357437477) (lf 55528357437477)) (node (lf 8657575969) (lf 990888683031461936) (lf 8657575969) (lf 8657575969)) (node (lf 16040960235) (lf 122055320911886) (lf 16040960235) (lf 16040960235))) (node (node (lf 221195) (lf 3539297) (lf 221195) (lf 221195)) (node (lf 12550774947) (lf 1080989266169593896) (lf 12550774947) (lf 12550774947)) (node (lf 7449731087) (lf 81372987424776) (lf 7449731087) (lf 7449731087)) (node (lf 140753663525040) (lf 6493974574551758274586) (lf 140753663525040) (lf 140753663525040))) (node (node (lf 10268893319) (lf 1144021517937393688) (lf 10268893319) (lf 10268893319)) (node (lf 16174686383) (lf 1135043461646352504) (lf 16174686383) (lf 16174686383)) (node (lf 1117015867118911640) (lf 78074720927756) (lf 1117015867118911640) (lf 1117015867118911640)) (node (lf 17114816731) (lf 1062937480238071840) (lf 17114816731) (lf 17114816731))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 8120639513) (lf 12013699092) (lf 8120639513) (lf 8120639513)) (node (lf 1843297) (lf 8707863078881247084556) (lf 1843297) (lf 1843297)) (node (lf 141304224751809) (lf 129754184122416) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 873787397950718084) (lf 3277117) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125906229469349) (lf 6641584558137745408030) (lf 125906229469349) (lf 125906229469349)) (node (lf 6778691589) (lf 120952453726259) (lf 6778691589) (lf 6778691589)) (node (lf 13429788191944845590572) (lf 6493974571253223391252) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 927837191354310790) (lf 3342701) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 7315234829) (lf 1135039059036438572) (lf 7315234829) (lf 7315234829)) (node (lf 14430134419) (lf 6493992579054663139336) (lf 14430134419) (lf 14430134419)) (node (lf 2007157) (lf 96767358402586) (lf 2007157) (lf 2007157))) (node (node (lf 10330428900450345598996) (lf 878300894658461736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 1532083) (lf 999873890375589896) (lf 1532083) (lf 1532083)) (node (lf 14967070875) (lf 693631313126834188) (lf 14967070875) (lf 14967070875)) (node (lf 141304224653533) (lf 9445804910420125663264) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 122606352326811) (lf 131954818703432) (lf 122606352326811) (lf 122606352326811)) (node (lf 4362559541) (lf 1153006175592538138) (lf 4362559541) (lf 4362559541)) (node (lf 123710025212065) (lf 8781316789903305113614) (lf 123710025212065) (lf 123710025212065)) (node (lf 3227907) (lf 1153043558988234822) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3342663) (lf 11074117765) (lf 11074117765)) (node (lf 11342766243) (lf 9297969747952281223198) (lf 11342766243) (lf 11342766243)) (node (lf 5436416009) (lf 16577708126) (lf 5436416009) (lf 5436416009)) (node (lf 1957999) (lf 792714902975676436) (lf 1957999) (lf 1957999))) (node (node (lf 1204243) (lf 3473785) (lf 1204243) (lf 1204243)) (node (lf 61026184060943) (lf 9371846808334429126708) (lf 61026184060943) (lf 61026184060943)) (node (lf 52232641470535) (lf 74772159971336) (lf 52232641470535) (lf 52232641470535)) (node (lf 16980549813) (lf 8707854079378573721626) (lf 16980549813) (lf 16980549813))) (node (node (lf 12416393353) (lf 963877534184423468) (lf 12416393353) (lf 12416393353)) (node (lf 466967) (lf 98415686582284) (lf 466967) (lf 466967)) (node (lf 9298167940976811344076) (lf 738667309400621068) (lf 9298167940976811344076) (lf 9298167940976811344076)) (node (lf 141304358887647) (lf 999889283538616356) (lf 141304358887647) (lf 141304358887647))) (node (node (lf 1318945) (lf 1135024766928781398) (lf 1318945) (lf 1318945)) (node (lf 434221) (lf 10738393120) (lf 434221) (lf 434221)) (node (lf 15504007331) (lf 6493992582353198022670) (lf 15504007331) (lf 15504007331)) (node (lf 3326221) (lf 15838576720) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3539285) (lf 1122313) (lf 1122313)) (node (lf 31338833158153) (lf 7084360464600666636328) (lf 31338833158153) (lf 31338833158153)) (node (lf 1925339) (lf 5460875831733246869512) (lf 1925339) (lf 1925339)) (node (lf 140203773255855) (lf 1062930883168305172) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 99516071190675) (lf 138551552344075) (lf 99516071190675) (lf 99516071190675)) (node (lf 131404458745999) (lf 1080987068756918336) (lf 131404458745999) (lf 131404458745999)) (node (lf 16711868569) (lf 122054918258696) (lf 16711868569) (lf 16711868569)) (node (lf 1693419988264583224) (lf 792721500716531744) (lf 1693419988264583224) (lf 1693419988264583224))) (node (node (lf 1812111373) (lf 900827139937992756) (lf 1812111373) (lf 1812111373)) (node (lf 1564839) (lf 98415820800014) (lf 1564839) (lf 1564839)) (node (lf 105785658228184424664121374) (lf 9395814412) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 70926889590881) (lf 96762392526896) (lf 70926889590881) (lf 70926889590881))) (node (node (lf 12953329817) (lf 136355549569144) (lf 12953329817) (lf 12953329817)) (node (lf 12953575599) (lf 999889283538378788) (lf 12953575599) (lf 12953575599)) (node (lf 1892455) (lf 990869989521670158) (lf 1892455) (lf 1892455)) (node (lf 3195163) (lf 9445804944504986124382) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 286727) (lf 3244337) (lf 286727) (lf 286727)) (node (lf 88255274414894044227608610) (lf 8412553050711841521688) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 141300197744801) (lf 16577331248) (lf 141300197744801) (lf 141300197744801)) (node (lf 16040943843) (lf 130851414065166) (lf 16040943843) (lf 16040943843))) (node (node (lf 13758734477) (lf 3539301) (lf 13758734477) (lf 13758734477)) (node (lf 128655344107682) (lf 6862999537914772619308) (lf 128655344107682) (lf 128655344107682)) (node (lf 130856783569038) (lf 6051225685288554807304) (lf 130856783569038) (lf 130856783569038)) (node (lf 2056437) (lf 87971265249306) (lf 2056437) (lf 2056437))) (node (node (lf 10671546503) (lf 878307491057238046) (lf 10671546503) (lf 10671546503)) (node (lf 132504104607917) (lf 806222407751811080) (lf 132504104607917) (lf 132504104607917)) (node (lf 8255152219) (lf 5682263784414951669772) (lf 8255152219) (lf 8255152219)) (node (lf 2072701) (lf 120957017227296) (lf 2072701) (lf 2072701))) (node (node (lf 34636831121423) (lf 1026927930309902400) (lf 34636831121423) (lf 34636831121423)) (node (lf 16711622837) (lf 720660606197432346) (lf 16711622837) (lf 16711622837)) (node (lf 70925010329681) (lf 130851279847436) (lf 70925010329681) (lf 70925010329681)) (node (lf 141303956250849) (lf 122052099571782) (lf 141303956250849) (lf 141303956250849)))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 125906229436549) (lf 8264898036627138740254) (lf 125906229436549) (lf 125906229436549)) (node (lf 1459221260487163908) (lf 655411) (lf 1459221260487163908) (lf 1459221260487163908)) (node (lf 139104396091621) (lf 8191075026037589147668) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10805698697) (lf 3309935) (lf 10805698697) (lf 10805698697)) (node (lf 11611185293) (lf 9150422825756193669166) (lf 11611185293) (lf 11611185293)) (node (lf 5704933397) (lf 8191093033839028895752) (lf 5704933397) (lf 5704933397)) (node (lf 8121131061) (lf 10335338522) (lf 8121131061) (lf 8121131061))) (node (node (lf 84122774184073) (lf 963877533915988008) (lf 84122774184073) (lf 84122774184073)) (node (lf 3557072917) (lf 1112518859460280328) (lf 3557072917) (lf 3557072917)) (node (lf 53332555817045) (lf 84671790792716) (lf 53332555817045) (lf 53332555817045)) (node (lf 1153060609606910172) (lf 8191147092427720228900) (lf 1153060609606910172) (lf 1153060609606910172))) (node (node (lf 122608365609119) (lf 963886881576763476) (lf 122608365609119) (lf 122608365609119)) (node (lf 3959857197) (lf 792721498770374688) (lf 3959857197) (lf 3959857197)) (node (lf 17248821469) (lf 693632413309550606) (lf 17248821469) (lf 17248821469)) (node (lf 3547567) (lf 1071986461069115462) (lf 3547567) (lf 3547567)))) (node (node (node (lf 2617319431) (lf 3293515) (lf 2617319431) (lf 2617319431)) (node (lf 11745419427) (lf 9150422816960100646942) (lf 11745419427) (lf 11745419427)) (node (lf 647179) (lf 15972810803) (lf 647179) (lf 647179)) (node (lf 13503584176538450182222) (lf 96766955749396) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 8412580091001303466042) (lf 11879702695) (lf 11879702695)) (node (lf 12618104422856248573974) (lf 1062924286098456584) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 9298276040562678857908) (lf 8707863086577828479002) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 85232590957989897410068490) (lf 1116999921515298860) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 516135) (lf 9395658764) (lf 516135) (lf 516135)) (node (lf 1135028616763703500) (lf 90169349013516) (lf 1135028616763703500) (lf 1135028616763703500)) (node (lf 9445881521099734106334) (lf 1153011673150914596) (lf 9445881521099734106334) (lf 9445881521099734106334))) (node (node (lf 53328528793625) (lf 131956429316192) (lf 53328528793625) (lf 53328528793625)) (node (lf 11658900736126495391788) (lf 1062937480976498720) (lf 11658900736126495391788) (lf 11658900736126495391788)) (node (lf 6778806309) (lf 8191093037137563779086) (lf 6778806309) (lf 6778806309)) (node (lf 3260687) (lf 1153051255569743952) (lf 3260687) (lf 3260687)))) (node (node (node (lf 9740205152083657170950) (lf 3473751) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 10920724719606218145800) (lf 9150395800859894513704) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 15906480269) (lf 639585918575034376) (lf 15906480269) (lf 15906480269)) (node (lf 9372026984762365821102) (lf 120956211920916) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 954846693886673028) (lf 878300893584719896) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 35737416622121) (lf 1117024661869101120) (lf 35737416622121) (lf 35737416622121)) (node (lf 16711852233) (lf 129751499767816) (lf 16711852233) (lf 16711852233)) (node (lf 1153058410315284664) (lf 8707655924293503942688) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 6241345549) (lf 131954483036212) (lf 6241345549) (lf 6241345549)) (node (lf 2023591) (lf 1062947927880466446) (lf 2023591) (lf 2023591)) (node (lf 123710025097375) (lf 990868890010124300) (lf 123710025097375) (lf 123710025097375)) (node (lf 14167680482238421270592) (lf 1071953475719970864) (lf 14167680482238421270592) (lf 14167680482238421270592))) (node (node (lf 1008911880453079192) (lf 1144050657881211000) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 12819325087) (lf 16577232932) (lf 12819325087) (lf 12819325087)) (node (lf 13208400242012120989734) (lf 1071934784022298638) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3211553)))) (node (node (node (node (lf 1335429) (lf 3473717) (lf 1335429) (lf 1335429)) (node (lf 95119098552483) (lf 1080969473886257176) (lf 95119098552483) (lf 95119098552483)) (node (lf 1153027620231119024) (lf 135804450734150) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 2056427) (lf 693635711173345300) (lf 2056427) (lf 2056427))) (node (node (lf 9961593105863866925062) (lf 3457383) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 26941055082509) (lf 9371756731943835041836) (lf 26941055082509) (lf 26941055082509)) (node (lf 184724396580942) (lf 84671522357256) (lf 184724396580942) (lf 184724396580942)) (node (lf 2056439) (lf 738675006653104154) (lf 2056439) (lf 2056439))) (node (node (lf 1253401) (lf 1008913529518686238) (lf 1253401) (lf 1253401)) (node (lf 16174686377) (lf 1112485874110955528) (lf 16174686377) (lf 16174686377)) (node (lf 6107586587) (lf 666609716033650700) (lf 6107586587) (lf 6107586587)) (node (lf 8658067549) (lf 122056528871456) (lf 8658067549) (lf 8658067549))) (node (node (lf 52228882882575) (lf 1135014321366990912) (lf 52228882882575) (lf 52228882882575)) (node (lf 12416524441) (lf 98416626106394) (lf 12416524441) (lf 12416524441)) (node (lf 53332555735073) (lf 5903624714399380570126) (lf 53332555735073) (lf 53332555735073)) (node (lf 9482770506747171700960) (lf 140746078945350) (lf 9482770506747171700960) (lf 9482770506747171700960)))) (node (node (node (lf 106501) (lf 3195205) (lf 106501) (lf 106501)) (node (lf 8412526037914533249156) (lf 6641602572536254922782) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 12027664488512367419398) (lf 129754385449040) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 139104127590605) (lf 6493992585651732906004) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 11879424137) (lf 3391859) (lf 11879424137) (lf 11879424137)) (node (lf 130304007577765) (lf 7084387492795500675124) (lf 130304007577765) (lf 130304007577765)) (node (lf 14832804051) (lf 9445471630853560107016) (lf 14832804051) (lf 14832804051)) (node (lf 7852564533) (lf 990876586591518746) (lf 7852564533) (lf 7852564533))) (node (node (lf 10268893321) (lf 1135014319756378152) (lf 10268893321) (lf 10268893321)) (node (lf 134702322458773) (lf 806232303625043980) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510321749) (lf 6051252709085342334988) (lf 6510321749) (lf 6510321749)) (node (lf 70927023726687) (lf 90165322760228) (lf 70927023726687) (lf 70927023726687))) (node (node (lf 122606218043535) (lf 131955624009812) (lf 122606218043535) (lf 122606218043535)) (node (lf 8389091373) (lf 87966299349024) (lf 8389091373) (lf 8389091373)) (node (lf 1153045214564941984) (lf 6051252710184853962766) (lf 1153045214564941984) (lf 1153045214564941984)) (node (lf 3178761) (lf 14764703824) (lf 3178761) (lf 3178761)))) (node (node (node (lf 4764852231) (lf 3244369) (lf 4764852231) (lf 4764852231)) (node (lf 15503515783) (lf 1080989265498505246) (lf 15503515783) (lf 15503515783)) (node (lf 1679555) (lf 17180917879) (lf 1679555) (lf 1679555)) (node (lf 140203907735787) (lf 990873288056553492) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 131404458762415) (lf 1080987068354265146) (lf 131404458762415) (lf 131404458762415)) (node (lf 15101255893) (lf 999873890375827464) (lf 15101255893) (lf 15101255893)) (node (lf 974935) (lf 6493992592248802672672) (lf 974935) (lf 974935))) (node (node (lf 119857371898002) (lf 900827139535339566) (lf 119857371898002) (lf 119857371898002)) (node (lf 1515699) (lf 1112518859728715788) (lf 1515699) (lf 1515699)) (node (lf 53332690001951) (lf 792710505600253964) (lf 53332690001951) (lf 53332690001951)) (node (lf 9408965512754617893054) (lf 8781641061171104284708) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 6510092321) (lf 1035953271707844708) (lf 6510092321) (lf 6510092321)) (node (lf 4362592287) (lf 1153009474127421472) (lf 4362592287) (lf 4362592287)) (node (lf 13134604257418382426148) (lf 9445471634152094990350) (lf 13134604257418382426148) (lf 13134604257418382426148)) (node (lf 3391763) (lf 8781650099156684619868) (lf 3391763) (lf 3391763)))) (node (node (node (lf 13490004103) (lf 3277149) (lf 13490004103) (lf 13490004103)) (node (lf 101716168319113) (lf 1080969474959999016) (lf 101716168319113) (lf 101716168319113)) (node (lf 6376005711) (lf 8707502788712033533960) (lf 6376005711) (lf 6376005711)) (node (lf 132507192107185) (lf 122055723565076) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 954862087250813060) (lf 954870333587488792) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1369129474381430824) (lf 1080989268317077576) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15101141145) (lf 9445795890026731372552) (lf 15101141145) (lf 15101141145)) (node (lf 8523833451) (lf 999887084515278880) (lf 8523833451) (lf 8523833451))) (node (node (lf 6241394709) (lf 878307492936286266) (lf 6241394709) (lf 6241394709)) (node (lf 4362543157) (lf 792714901700608020) (lf 4362543157) (lf 4362543157)) (node (lf 140202699579551) (lf 1071933684510752780) (lf 140202699579551) (lf 140202699579551)) (node (lf 141304359002353) (lf 1062946276331094064) (lf 141304359002353) (lf 141304359002353))) (node (node (lf 1351843) (lf 6862900447727854010392) (lf 1351843) (lf 1351843)) (node (lf 17114325151) (lf 1112519960850972708) (lf 17114325151) (lf 17114325151)) (node (lf 135255904018598) (lf 9530114062) (lf 135255904018598) (lf 135255904018598)) (lf 3522851)))) (node (node (node (node (lf 1597575) (lf 3424567) (lf 1597575) (lf 1597575)) (node (lf 125906229436579) (lf 8412679151501408124952) (lf 125906229436579) (lf 125906229436579)) (node (lf 1153027619828400288) (lf 2023494) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 68726792429613) (lf 84672327663636) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 11745222791) (lf 3195245) (lf 11745222791) (lf 11745222791)) (node (lf 59926672416781) (lf 9371810775139363586092) (lf 59926672416781) (lf 59926672416781)) (node (lf 5704933395) (lf 720650712538939400) (lf 5704933395) (lf 5704933395)) (node (lf 2056371) (lf 8781388854094412939290) (lf 2056371) (lf 2056371))) (node (node (lf 31337759285257) (lf 1116999920575774750) (lf 31337759285257) (lf 31337759285257)) (node (lf 483379) (lf 98415418146824) (lf 483379) (lf 483379)) (node (lf 16846135515) (lf 8781316788803793485836) (lf 16846135515) (lf 16846135515)) (node (lf 141304224768221) (lf 129753110380576) (lf 141304224768221) (lf 141304224768221))) (node (node (lf 86441664369572614550765582) (lf 1008916280780783688) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1531963) (lf 10335182874) (lf 1531963) (lf 1531963)) (node (lf 12987084341976450596896) (lf 8117234003248553295886) (lf 12987084341976450596896) (lf 12987084341976450596896)) (node (lf 9482770504547611443392) (lf 1071977664975962182) (lf 9482770504547611443392) (lf 9482770504547611443392)))) (node (node (node (lf 9463472261) (lf 3342661) (lf 9463472261) (lf 9463472261)) (node (lf 3154452519) (lf 8412526032412612132894) (lf 3154452519) (lf 3154452519)) (node (lf 1646665) (lf 14764703795) (lf 1646665) (lf 1646665)) (node (lf 8855504637150434525356) (lf 8191093040436098662420) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 96766553849992) (lf 3375481) (lf 96766553849992) (lf 96766553849992)) (node (lf 1433647) (lf 9297996781644673400884) (lf 1433647) (lf 1433647)) (node (lf 14832803989) (lf 8191147077034557440008) (lf 14832803989) (lf 14832803989)) (node (lf 16712114389) (lf 1071941381092147226) (lf 16712114389) (lf 16712114389))) (node (node (lf 101715094446217) (lf 878307491996762156) (lf 101715094446217) (lf 101715094446217)) (node (lf 9002839869819446395028) (lf 76970511982604) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 139103322218715) (lf 8117288045344570212364) (lf 139103322218715) (lf 139103322218715)) (node (lf 115457138711704186634616894) (lf 1062939679261245476) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 8191210140627843104918) (lf 1008923977362178134) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 8389140533) (lf 1112510064977739808) (lf 8389140533) (lf 8389140533)) (node (lf 6913024035) (lf 87970459942926) (lf 6913024035) (lf 6913024035)) (node (lf 3178765) (lf 14898937936) (lf 3178765) (lf 3178765)))) (node (node (node (lf 11208302727) (lf 3375445) (lf 11208302727) (lf 11208302727)) (node (lf 22542605918217) (lf 7379472340983537303592) (lf 22542605918217) (lf 22542605918217)) (node (lf 1794255) (lf 8117197971152999383048) (lf 1794255) (lf 1794255)) (node (lf 140203907735727) (lf 1153002877057810452) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 3556974613) (lf 3211649) (lf 3556974613) (lf 3556974613)) (node (lf 12819226767) (lf 9298194943326812946490) (lf 12819226767) (lf 12819226767)) (node (lf 15101255881) (lf 1152996279988125704) (lf 15101255881) (lf 15101255881)) (node (lf 2023639) (lf 90170691190816) (lf 2023639) (lf 2023639))) (node (node (lf 2214813717) (lf 1116999921649516590) (lf 2214813717) (lf 2214813717)) (node (lf 2023609) (lf 806234502782550030) (lf 2023609) (lf 2023609)) (node (lf 69825364451359) (lf 8707655913298387664908) (lf 69825364451359) (lf 69825364451359)) (node (lf 70927023841345) (lf 129753378816036) (lf 70927023841345) (lf 70927023841345))) (node (node (lf 106113677910169) (lf 1144039662764933220) (lf 106113677910169) (lf 106113677910169)) (node (lf 4228243487) (lf 90165322604580) (lf 4228243487) (lf 4228243487)) (node (lf 129757741858980) (lf 96766553096206) (lf 129757741858980) (lf 129757741858980)) (node (lf 3424537) (lf 8781713149551467921500) (lf 3424537) (lf 3424537)))) (node (node (node (lf 13490266249) (lf 3375457) (lf 13490266249) (lf 13490266249)) (node (lf 828759099802173576) (lf 9298059825442386935848) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 7449731143) (lf 666607516339306504) (lf 7449731143) (lf 7449731143)) (node (lf 1153054011731837104) (lf 130851816718356) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838675991) (lf 1035935126880305176) (lf 5838675991) (lf 5838675991)) (node (lf 11879702697) (lf 1144046261109768278) (lf 11879702697) (lf 11879702697)) (node (lf 1008923978503880856) (lf 6493893502061884063756) (lf 1008923978503880856) (lf 1008923978503880856)) (node (lf 16980599019) (lf 1153009474127577120) (lf 16980599019) (lf 16980599019))) (node (node (lf 172045) (lf 1026927929907249210) (lf 172045) (lf 172045)) (node (lf 4362543129) (lf 98416223453204) (lf 4362543129) (lf 4362543129)) (node (lf 9371954918371161194654) (lf 8707854071681992327180) (lf 9371954918371161194654) (lf 9371954918371161194654)) (node (lf 141304358904033) (lf 8707854091473201627184) (lf 141304358904033) (lf 141304358904033))) (node (node (lf 1351717) (lf 7379454317788934766616) (lf 1351717) (lf 1351717)) (node (lf 70922862583857) (lf 98418102501424) (lf 70922862583857) (lf 70922862583857)) (node (lf 7315742819) (lf 8191345238716696985614) (lf 7315742819) (lf 7315742819)) (lf 3375401))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 90117) (lf 90117)) (node (lf 55528894308389) (lf 8412526029114077249560) (lf 55528894308389) (lf 55528894308389)) (node (lf 70922862469153) (lf 11811577904) (lf 70922862469153) (lf 70922862469153)) (node (lf 15906726115) (lf 8781650056275731136526) (lf 15906726115) (lf 15906726115))) (node (node (lf 1155085) (lf 3375461) (lf 1155085) (lf 1155085)) (node (lf 102266259734690) (lf 1117024660258488360) (lf 102266259734690) (lf 102266259734690)) (node (lf 16040845519) (lf 8707529810309797806088) (lf 16040845519) (lf 16040845519)) (node (lf 958563) (lf 720660607472500762) (lf 958563) (lf 958563))) (node (node (lf 14429659287) (lf 878294296917508126) (lf 14429659287) (lf 14429659287)) (node (lf 106114751766697) (lf 1144050660901109880) (lf 106114751766697) (lf 106114751766697)) (node (lf 1794139) (lf 8707502790911056789516) (lf 1794139) (lf 1794139)) (node (lf 17114816699) (lf 1071944679627030560) (lf 17114816699) (lf 17114816699))) (node (node (lf 18144022454287) (lf 954870336271843392) (lf 18144022454287) (lf 18144022454287)) (node (lf 12953526453) (lf 9933086740) (lf 12953526453) (lf 12953526453)) (node (lf 53332690051153) (lf 8781650055176219508748) (lf 53332690051153) (lf 53332690051153)) (node (lf 141304224686305) (lf 130853695766576) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 1089541) (lf 3309885) (lf 1089541) (lf 1089541)) (node (lf 125905424130181) (lf 6862945487022662680606) (lf 125905424130181) (lf 125905424130181)) (node (lf 178127595274312) (lf 120958292295760) (lf 178127595274312) (lf 178127595274312)) (node (lf 1639378441399468076) (lf 720657308937617428) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 9597722761) (lf 3162479) (lf 9597722761) (lf 9597722761)) (node (lf 11879686309) (lf 1144046258291195948) (lf 11879686309) (lf 11879686309)) (node (lf 8043744303020015894674) (lf 738665110377365512) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 8389599349) (lf 8781442897289941483546) (lf 8389599349) (lf 8389599349))) (node (node (lf 10330428896601853558792) (lf 878307491728326696) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1466531) (lf 9127223304) (lf 1466531) (lf 1466531)) (node (lf 14698569883) (lf 693631313797922828) (lf 14698569883) (lf 14698569883)) (node (lf 139104664527069) (lf 792723699068698660) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 122606352326807) (lf 1117002671837872200) (lf 122606352326807) (lf 122606352326807)) (node (lf 4362559533) (lf 738678303241830432) (lf 4362559533) (lf 4362559533)) (node (lf 17248821471) (lf 6051225688587089690638) (lf 17248821471) (lf 17248821471)) (node (lf 3252619) (lf 15838576710) (lf 3252619) (lf 3252619)))) (node (node (node (lf 11074183301) (lf 3162443) (lf 11074183301) (lf 11074183301)) (node (lf 11745435815) (lf 8412553054010376405022) (lf 11745435815) (lf 11745435815)) (node (lf 1646728) (lf 15838576691) (lf 1646728) (lf 1646728)) (node (lf 69826438324327) (lf 792714903646765076) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 1812111379) (lf 3506553) (lf 1812111379) (lf 1812111379)) (node (lf 61026049777679) (lf 1080987067951611956) (lf 61026049777679) (lf 61026049777679)) (node (lf 52232641372183) (lf 990866690986786824) (lf 52232641372183) (lf 52232641372183)) (node (lf 16443547861) (lf 8781641055673546145818) (lf 16443547861) (lf 16443547861))) (node (node (lf 6789122479188201341064) (lf 1008913530458210348) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 516147) (lf 135799081926668) (lf 516147) (lf 516147)) (node (lf 1008927827197329612) (lf 738667310071709708) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 141304358756543) (lf 11006509092) (lf 141304358756543) (lf 141304358756543))) (node (node (lf 2214846489) (lf 1144031966183538774) (lf 2214846489) (lf 2214846489)) (node (lf 8389042221) (lf 16577200160) (lf 8389042221) (lf 8389042221)) (node (lf 8634112179769926238370) (lf 738668408912248846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3162383) (lf 15972810832) (lf 3162383) (lf 3162383)))) (node (node (node (lf 40134926082057) (lf 3359063) (lf 40134926082057) (lf 40134926082057)) (node (lf 31339370061833) (lf 7379508369780556333096) (lf 31339370061833) (lf 31339370061833)) (node (lf 1053962173398220994) (lf 5682236760618164142088) (lf 1053962173398220994) (lf 1053962173398220994)) (node (lf 9372026984762366017742) (lf 1071938082557263892) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 99516071190661) (lf 878288798956634136) (lf 99516071190661) (lf 99516071190661)) (node (lf 8781505959783715618958) (lf 9298167925027583557696) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 15101239497) (lf 8707863076682223829000) (lf 15101239497) (lf 15101239497)) (node (lf 1693423836756623416) (lf 8117360113933724549152) (lf 1693423836756623416) (lf 1693423836756623416))) (node (node (lf 221205) (lf 954870335466537012) (lf 221205) (lf 221205)) (node (lf 1564823) (lf 9529876494) (lf 1564823) (lf 1564823)) (node (lf 140202833862875) (lf 1062926485121712140) (lf 140202833862875) (lf 140202833862875)) (node (lf 70926889590849) (lf 990888681219342384) (lf 70926889590849) (lf 70926889590849))) (node (node (lf 15100813465) (lf 138554572824700) (lf 15100813465) (lf 15100813465)) (node (lf 12953575583) (lf 11006271524) (lf 12953575583) (lf 12953575583)) (node (lf 61029808136231) (lf 999877188910628878) (lf 61029808136231) (lf 61029808136231)) (node (lf 3359007) (lf 130857722298476) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 9518673074317735018500) (lf 3309873) (lf 9518673074317735018500) (lf 9518673074317735018500)) (node (lf 88255274378863047984037892) (lf 8486340027006813945880) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 141300197695649) (lf 1071953476324278320) (lf 141300197695649) (lf 141300197695649)) (node (lf 16846282987) (lf 140747018862606) (lf 16846282987) (lf 16846282987))) (node (node (lf 112161729912964) (lf 3359079) (lf 112161729912964) (lf 112161729912964)) (node (lf 128655344124066) (lf 7084360466799689891884) (lf 128655344124066) (lf 128655344124066)) (node (lf 1513262256791076936) (lf 6493947543058389352456) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007267) (lf 8707583863400931000346) (lf 2007267) (lf 2007267))) (node (node (lf 14429708439) (lf 900827138461597726) (lf 14429708439) (lf 14429708439)) (node (lf 16174686381) (lf 693629112828510216) (lf 16174686381) (lf 16174686381)) (node (lf 6241869851) (lf 5903624713299868942348) (lf 6241869851) (lf 6241869851)) (node (lf 8389615725) (lf 8707854082677108604960) (lf 8389615725) (lf 8389615725))) (node (node (lf 52229017165839) (lf 1035935129564659776) (lf 52229017165839) (lf 52229017165839)) (node (lf 12953526441) (lf 738675004706947098) (lf 12953526441) (lf 12953526441)) (node (lf 53332689952801) (lf 140746884644876) (lf 53332689952801) (lf 53332689952801)) (node (lf 141303956250817) (lf 655430) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (node (lf 6641602578041397330052) (lf 8412471989217083588638) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 178127595274244) (lf 1466448) (lf 178127595274244) (lf 178127595274244)) (node (lf 132507057823917) (lf 87970862596116) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11879440521) (lf 3342703) (lf 11879440521) (lf 11879440521)) (node (lf 15906218149) (lf 1080969475362652206) (lf 15906218149) (lf 15906218149)) (node (lf 7852499029) (lf 90169080578056) (lf 7852499029) (lf 7852499029)) (node (lf 8389566565) (lf 1062934181703106586) (lf 8389566565) (lf 8389566565))) (node (node (lf 10268893333) (lf 1026927928699289640) (lf 10268893333) (lf 10268893333)) (node (lf 93091568007182266614972436) (lf 806222408020246540) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 68725718605909) (lf 8707556834106585333772) (lf 68725718605909) (lf 68725718605909)) (node (lf 1139548161054703836) (lf 96768029491236) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 122606218076311) (lf 1008922877850550356) (lf 122606218076311) (lf 122606218076311)) (node (lf 483381) (lf 87965628260384) (lf 483381) (lf 483381)) (node (lf 15101304993) (lf 8117261024846317568014) (lf 15101304993) (lf 15101304993)) (node (lf 3358983) (lf 1153051255569743942) (lf 3358983) (lf 3358983)))) (node (node (node (lf 4764803079) (lf 3342667) (lf 4764803079) (lf 4764803079)) (node (lf 15503515811) (lf 1080969474288910366) (lf 15503515811) (lf 15503515811)) (node (lf 876635) (lf 15972884590) (lf 876635) (lf 876635)) (node (lf 13503516619794991923246) (lf 8707655917696434176020) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 14161191059) (lf 3391869) (lf 14161191059) (lf 14161191059)) (node (lf 12819243183) (lf 1080969476167958586) (lf 12819243183) (lf 12819243183)) (node (lf 14967038163) (lf 1071931485487415304) (lf 14967038163) (lf 14967038163)) (node (lf 991351) (lf 8781650062872800903194) (lf 991351) (lf 991351))) (node (node (lf 102815008776339) (lf 1135014320024813612) (lf 102815008776339) (lf 102815008776339)) (node (lf 516119) (lf 12013633548) (lf 516119) (lf 516119)) (node (lf 1135030266232471756) (lf 8707601870102859120652) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 9445881521099734106302) (lf 8191345250811324891172) (lf 9445881521099734106302) (lf 9445881521099734106302))) (node (node (lf 53330676293663) (lf 1117015865977405536) (lf 53330676293663) (lf 53330676293663)) (node (lf 1564735) (lf 1071944679626792992) (lf 1564735) (lf 1564735)) (node (lf 7852630117) (lf 90169483231246) (lf 7852630117) (lf 7852630117)) (node (lf 3293455) (lf 1153052355081388112) (lf 3293455) (lf 3293455)))) (node (node (node (lf 9740205152083657170948) (lf 3490135) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 92919941079177) (lf 8486340035802906968104) (lf 92919941079177) (lf 92919941079177)) (node (lf 129757137707148) (lf 8117206978352254140424) (lf 129757137707148) (lf 129757137707148)) (node (lf 9372026984762097385646) (lf 8707854076080038838292) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 954862087250813074) (lf 878304192119652376) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 35737416605737) (lf 1135039060378615872) (lf 35737416605737) (lf 35737416605737)) (node (lf 14295834777) (lf 130851011411976) (lf 14295834777) (lf 14295834777)) (node (lf 2056315) (lf 8781442900588476366880) (lf 2056315) (lf 2056315))) (node (node (lf 761883) (lf 1116999922052169780) (lf 761883) (lf 761883)) (node (lf 2023575) (lf 806229005626982420) (lf 2023575) (lf 2023575)) (node (lf 140202833862815) (lf 999876089399083020) (lf 140202833862815) (lf 140202833862815)) (node (lf 14167680482238152835136) (lf 990888681219424304) (lf 14167680482238152835136) (lf 14167680482238152835136))) (node (node (lf 1335331) (lf 1144052856904466556) (lf 1335331) (lf 1335331)) (node (lf 17114325179) (lf 1062939679261089828) (lf 17114325179) (lf 17114325179)) (node (lf 135255904018658) (lf 1152999578522927118) (lf 135255904018658) (lf 135255904018658)) (lf 3326241)))) (node (node (node (node (lf 1597573) (lf 3506485) (lf 1597573) (lf 1597573)) (node (lf 99517145063587) (lf 8265042148516679974936) (lf 99517145063587) (lf 99517145063587)) (node (lf 1153027620231119008) (lf 573491) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 1941613) (lf 693635711844433940) (lf 1941613) (lf 1941613))) (node (node (lf 9961593105864873598986) (lf 3506535) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 59926672416805) (lf 7084387488397454164012) (lf 59926672416805) (lf 59926672416805)) (node (lf 184724396580936) (lf 8707556831907562078216) (lf 184724396580936) (lf 184724396580936)) (node (lf 2023651) (lf 8191093043734633545754) (lf 2023651) (lf 2023651))) (node (node (lf 13745439023113) (lf 1026927928028200990) (lf 13745439023113) (lf 13745439023113)) (node (lf 16174817457) (lf 74771488727048) (lf 16174817457) (lf 16174817457)) (node (lf 8255135771) (lf 8117234002149041668108) (lf 8255135771) (lf 8255135771)) (node (lf 8389501021) (lf 8707863089876363362336) (lf 8389501021) (lf 8389501021))) (node (node (lf 52231030431759) (lf 1144021520621748288) (lf 52231030431759) (lf 52231030431759)) (node (lf 16711622825) (lf 990876586591281178) (lf 16711622825) (lf 16711622825)) (node (lf 70925010313249) (lf 6051198666989325418510) (lf 70925010313249) (lf 70925010313249)) (node (lf 9482770506747171700928) (lf 999920069864292422) (lf 9482770506747171700928) (lf 9482770506747171700928)))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 8412526040113556504708) (lf 7084324430306089467934) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 12027736546106405347334) (lf 130853897093200) (lf 12027736546106405347334) (lf 12027736546106405347334)) (node (lf 139104127590573) (lf 738671707447132180) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 11879587981) (lf 3473779) (lf 11879587981) (lf 11879587981)) (node (lf 130304007577741) (lf 8412553066105004310580) (lf 130304007577741) (lf 130304007577741)) (node (lf 14295916693) (lf 792708305905909768) (lf 14295916693) (lf 14295916693)) (node (lf 7852433461) (lf 999883785980477466) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954912905) (lf 1144021519011135528) (lf 88520954912905) (lf 88520954912905)) (node (lf 828761849185206420) (lf 1112477078286237708) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8389402717) (lf 6493974566855176880140) (lf 8389402717) (lf 8389402717)) (node (lf 70927023726655) (lf 990882084149575716) (lf 70927023726655) (lf 70927023726655))) (node (node (lf 122608365592719) (lf 1117009268907638868) (lf 122608365592719) (lf 122608365592719)) (node (lf 1024059) (lf 98417028759584) (lf 1024059) (lf 1024059)) (node (lf 6913040483) (lf 720654010402734094) (lf 6913040483) (lf 6913040483)) (node (lf 3211529) (lf 1062970465587003472) (lf 3211529) (lf 3211529)))) (node (node (node (lf 79187223900077411688054791) (lf 3260753) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 8486285992611741450374) (lf 1135039058096914462) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1794253) (lf 6493884492663606050824) (lf 1794253) (lf 1794253)) (node (lf 140203907735783) (lf 9932685332) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 7748434236364146507923) (lf 3441023) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 131403519221903) (lf 8486529196882861523002) (lf 131403519221903) (lf 131403519221903)) (node (lf 14430150857) (lf 9127460872) (lf 14430150857) (lf 14430150857)) (node (lf 2040055) (lf 738678305187987488) (lf 2040055) (lf 2040055))) (node (node (lf 119859250970779) (lf 954870335063883822) (lf 119859250970779) (lf 119859250970779)) (node (lf 1564857) (lf 1071955127001006092) (lf 1564857) (lf 1564857)) (node (lf 69825498701855) (lf 8117360102938608271372) (lf 69825498701855) (lf 69825498701855)) (node (lf 2105473) (lf 122056797306916) (lf 2105473) (lf 2105473))) (node (node (lf 53330676293657) (lf 131956697751652) (lf 53330676293657) (lf 53330676293657)) (node (lf 8523358271) (lf 90164651515940) (lf 8523358271) (lf 8523358271)) (node (lf 130307497681061) (lf 792711604440793102) (lf 130307497681061) (lf 130307497681061)) (node (lf 3490067) (lf 9445732885811436437596) (lf 3490067) (lf 3490067)))) (node (node (node (lf 13490004101) (lf 3162463) (lf 13490004101) (lf 13490004101)) (node (lf 6789194545579406164104) (lf 7822320299542938452008) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 7449747535) (lf 8781289765007005958152) (lf 7449747535) (lf 7449747535)) (node (lf 141303419363505) (lf 8707863083279293595668) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 1237015) (lf 963877532842246168) (lf 1237015) (lf 1237015)) (node (lf 1369129474381414440) (lf 1135039060915486792) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 16711950489) (lf 9445804897225986129928) (lf 16711950489) (lf 16711950489)) (node (lf 8523833435) (lf 10737991712) (lf 8523833435) (lf 8523833435))) (node (node (lf 270349) (lf 900827140340645946) (lf 270349) (lf 270349)) (node (lf 3825639449) (lf 98416223371284) (lf 3825639449) (lf 3825639449)) (node (lf 140202699514015) (lf 1152998479011381260) (lf 140202699514015) (lf 140202699514015)) (node (lf 141304359002305) (lf 1071953475720052784) (lf 141304359002305) (lf 141304359002305))) (node (node (lf 15235063971) (lf 7379409281792660979736) (lf 15235063971) (lf 15235063971)) (node (lf 1581121) (lf 96765009772592) (lf 1581121) (lf 1581121)) (node (lf 1108016365720846502) (lf 1062927584633421838) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3195173)))) (node (node (node (node (lf 1335443) (lf 3473719) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 1080981568514342936) (lf 99517413531813) (lf 99517413531813)) (node (lf 1728707) (lf 129754385449030) (lf 1728707) (lf 1728707)) (node (lf 1639378441399517284) (lf 8707556838504631844884) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 11745353871) (lf 3244397) (lf 11745353871) (lf 11745353871)) (node (lf 3020201997) (lf 1080987067414741036) (lf 3020201997) (lf 3020201997)) (node (lf 6107619411) (lf 87970057289736) (lf 6107619411) (lf 6107619411)) (node (lf 1859763) (lf 792718201510559770) (lf 1859763) (lf 1859763))) (node (node (lf 31338296188937) (lf 1135014319085289502) (lf 31338296188937) (lf 31338296188937)) (node (lf 417827) (lf 74774777298952) (lf 417827) (lf 417827)) (node (lf 14832853147) (lf 9445399575458545303564) (lf 14832853147) (lf 14832853147)) (node (lf 139105067180253) (lf 130852622024736) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 88521357615255) (lf 1026930679290298440) (lf 88521357615255) (lf 88521357615255)) (node (lf 12819325083) (lf 12013748250) (lf 12819325083) (lf 12819325083)) (node (lf 12987084341976316379168) (lf 8191020979543525720078) (lf 12987084341976316379168) (lf 12987084341976316379168)) (node (lf 9482761497348356702400) (lf 14898937926) (lf 9482761497348356702400) (lf 9482761497348356702400)))) (node (node (node (lf 10000343173) (lf 3162439) (lf 10000343173) (lf 10000343173)) (node (lf 6912548903) (lf 8486313008707584557086) (lf 6912548903) (lf 6912548903)) (node (lf 5436416071) (lf 14765416540) (lf 5436416071) (lf 5436416071)) (node (lf 9298240007368015970476) (lf 90169885884436) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 96767761825932) (lf 3408249) (lf 96767761825932) (lf 96767761825932)) (node (lf 26941189316623) (lf 8412580087702768582708) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416725) (lf 96766150443016) (lf 16443416725) (lf 16443416725)) (node (lf 16712114357) (lf 1153006175592775706) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268876937) (lf 900814488306286603) (lf 10268876937) (lf 10268876937)) (node (lf 1098977826827436180) (lf 98415686500364) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 139103053766869) (lf 87970325725196) (lf 139103053766869) (lf 139103053766869)) (node (lf 115457138711701987074490430) (lf 1071946878650204196) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 8191210140627843104910) (lf 1026938375871692886) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 532525) (lf 999887084515123232) (lf 532525) (lf 532525)) (node (lf 15504023779) (lf 8707583856803861233678) (lf 15504023779) (lf 15504023779)) (node (lf 3195149) (lf 1062971565098647632) (lf 3195149) (lf 3195149)))) (node (node (node (lf 10134610055) (lf 3391829) (lf 10134610055) (lf 10134610055)) (node (lf 26940786663433) (lf 6641611585233067819048) (lf 26940786663433) (lf 26940786663433)) (node (lf 1925327) (lf 76974940848136) (lf 1925327) (lf 1925327)) (node (lf 132507191861423) (lf 990873288056635412) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 5704458261) (lf 3277185) (lf 5704458261) (lf 5704458261)) (node (lf 16040583343) (lf 1080973874617188416) (lf 16040583343) (lf 16040583343)) (node (lf 16711950551) (lf 120955406614536) (lf 16711950551) (lf 16711950551)) (node (lf 2039929) (lf 8707601881097975398432) (lf 2039929) (lf 2039929))) (node (node (lf 2214813709) (lf 1135014320159031342) (lf 2214813709) (lf 2214813709)) (node (lf 1564851) (lf 1112479277443743758) (lf 1564851) (lf 1564851)) (node (lf 69825364418639) (lf 76971183226892) (lf 69825364418639) (lf 69825364418639)) (node (lf 70927023808609) (lf 130852890460196) (lf 70927023808609) (lf 70927023808609))) (node (node (lf 12953329823) (lf 131956831969382) (lf 12953329823) (lf 12953329823)) (node (lf 8523341871) (lf 98417297195044) (lf 8523341871) (lf 8523341871)) (node (lf 134155788370084) (lf 8707655914397899292686) (lf 134155788370084) (lf 134155788370084)) (node (lf 3490073) (lf 129757271130206) (lf 3490073) (lf 3490073)))) (node (node (node (lf 7379454317793297612932) (lf 3440993) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 828759099802157192) (lf 8486511172588747358248) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 5302181903) (lf 666607517010395144) (lf 5302181903) (lf 5302181903)) (node (lf 132507124990128) (lf 140747421515796) (lf 132507124990128) (lf 132507124990128))) (node (node (lf 5838659603) (lf 131954482806808) (lf 5838659603) (lf 5838659603)) (node (lf 132503030849705) (lf 1117024664016584800) (lf 132503030849705) (lf 132503030849705)) (node (lf 1117015867253227672) (lf 639588117598289932) (lf 1117015867253227672) (lf 1117015867253227672)) (node (lf 16980599003) (lf 990879885126402080) (lf 16980599003) (lf 16980599003))) (node (node (lf 6241296397) (lf 131954483085370) (lf 6241296397) (lf 6241296397)) (node (lf 8120705081) (lf 135799618797588) (lf 8120705081) (lf 8120705081)) (node (lf 9371954918371161129118) (lf 8781641047976964751372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (node (lf 141304358904001) (lf 8781641067768174051376) (lf 141304358904001) (lf 141304358904001))) (node (node (lf 55528088969251) (lf 8264898033328603856920) (lf 55528088969251) (lf 55528088969251)) (node (lf 4362543153) (lf 96765009854512) (lf 4362543153) (lf 4362543153)) (node (lf 8255283307) (lf 120955809267726) (lf 8255283307) (lf 8255283307)) (lf 3408169))))) (node (node (node (node (node (lf 286725) (lf 3178801) (lf 286725) (lf 286725)) (node (lf 55528894341157) (lf 8486313005409049673752) (lf 55528894341157) (lf 55528894341157)) (node (lf 96718788228421268019740704) (lf 12013928496) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (node (lf 16846266603) (lf 9445732842930482954254) (lf 16846266603) (lf 16846266603))) (node (node (lf 1206988890263601156) (lf 3391845) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 128654538801314) (lf 1135039058768003112) (lf 128654538801314) (lf 128654538801314)) (node (lf 14966972559) (lf 8781316786604770230280) (lf 14966972559) (lf 14966972559)) (node (lf 111830139851395718072385586) (lf 720660608143589402) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 10671546515) (lf 878296495940796446) (lf 10671546515) (lf 10671546515)) (node (lf 11879686313) (lf 1144052859924365436) (lf 11879686313) (lf 11879686313)) (node (lf 6376104027) (lf 8781289767206029213708) (lf 6376104027) (lf 6376104027)) (node (lf 16846119099) (lf 1153009474127659040) (lf 16846119099) (lf 16846119099))) (node (node (lf 52229017165851) (lf 963877535526600768) (lf 52229017165851) (lf 52229017165851)) (node (lf 12416622761) (lf 16577101844) (lf 12416622761) (lf 12416622761)) (node (lf 70925010329693) (lf 9445732841830971326476) (lf 70925010329693) (lf 70925010329693)) (node (lf 141304224686273) (lf 140749300564016) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 872488965) (lf 3350935) (lf 872488965) (lf 872488965)) (node (lf 125906229502117) (lf 7084306415907579953182) (lf 125906229502117) (lf 125906229502117)) (node (lf 178126521434116) (lf 135804450734160) (lf 178126521434116) (lf 178126521434116)) (node (lf 139104396091627) (lf 720657309608706068) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10805698701) (lf 3211631) (lf 10805698701) (lf 10805698701)) (node (lf 11879686285) (lf 8486313017503677579310) (lf 11879686285) (lf 11879686285)) (node (lf 1744981) (lf 738665111048454152) (lf 1744981) (lf 1744981)) (node (lf 8121131109) (lf 84667764621338) (lf 8121131109) (lf 8121131109))) (node (node (lf 10330428900450345598984) (lf 900827139132686376) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1466515) (lf 12013600776) (lf 1466515) (lf 1466515)) (node (lf 16846119067) (lf 8117261023746805940236) (lf 16846119067) (lf 16846119067)) (node (lf 1153060609606975724) (lf 792723699739787300) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 105014166282383) (lf 1135017070347386952) (lf 105014166282383) (lf 105014166282383)) (node (lf 532539) (lf 806234503990509600) (lf 532539) (lf 532539)) (node (lf 15101321377) (lf 6493947546356924235790) (lf 15101321377) (lf 15101321377)) (node (lf 3326211) (lf 15972810822) (lf 3326211) (lf 3326211)))) (node (node (node (lf 1105927) (lf 3195211) (lf 1105927) (lf 1105927)) (node (lf 11342766215) (lf 8486340030305348829214) (lf 11342766215) (lf 11342766215)) (node (lf 745551) (lf 15839158380) (lf 745551) (lf 745551)) (node (lf 61030076833839) (lf 8117360107336654782484) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 82814444134824463330082835) (lf 3539321) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 61027123585039) (lf 9150620987438333214772) (lf 61027123585039) (lf 61027123585039)) (node (lf 12618104422856248672278) (lf 999873890375745544) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 16443547829) (lf 9445723842328297963546) (lf 16443547829) (lf 16443547829))) (node (node (lf 1269787) (lf 1026927928967725100) (lf 1269787) (lf 1269787)) (node (lf 417831) (lf 1112510063635562508) (lf 417831) (lf 417831)) (node (lf 1135030266232520916) (lf 8117306059743079727116) (lf 1135030266232520916) (lf 1135030266232520916)) (node (lf 140204578824415) (lf 1062939679261327396) (lf 140204578824415) (lf 140204578824415))) (node (node (lf 6509830175) (lf 1026943873429831776) (lf 6509830175) (lf 6509830175)) (node (lf 1024053) (lf 1062937480237834272) (lf 1024053) (lf 1024053)) (node (lf 1876069) (lf 738668409583337486) (lf 1876069) (lf 1876069)) (node (lf 3211535) (lf 17180917840) (lf 3211535) (lf 3211535)))) (node (node (node (lf 9740205143286557491204) (lf 3408215) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 10920724719606218145828) (lf 8486313014205142695976) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 15906611405) (lf 6051171642093026263048) (lf 15906611405) (lf 15906611405)) (node (lf 9372026984762366017710) (lf 1153002877057892372) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 117110136316053) (lf 878294296514854936) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 1080989267780206656) (lf 1450033) (lf 1450033)) (node (lf 16711950549) (lf 8781650052977196253192) (lf 16711950549) (lf 16711950549)) (node (lf 17249018101) (lf 8191147090228696973344) (lf 17249018101) (lf 17249018101))) (node (node (lf 6241345557) (lf 1008913530995081268) (lf 6241345557) (lf 6241345557)) (node (lf 2023615) (lf 12013649934) (lf 2023615) (lf 2023615)) (node (lf 140202833862871) (lf 1071933684510670860) (lf 140202833862871) (lf 140202833862871)) (node (lf 70926889394241) (lf 999895880608301104) (lf 70926889394241) (lf 70926889394241))) (node (node (lf 123708011454617) (lf 139654084452478) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114341567) (lf 12013830180) (lf 17114341567) (lf 17114341567)) (node (lf 13208400242012121219110) (lf 9530032142) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3440927) (lf 140753461313646) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1106053) (lf 3326257) (lf 1106053) (lf 1106053)) (node (lf 88255274414894044026257412) (lf 9150422813661565763608) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 141300197630113) (lf 12013142086) (lf 141300197630113) (lf 141300197630113)) (node (lf 1958123) (lf 9445795893325266255886) (lf 1958123) (lf 1958123))) (node (node (lf 1171471) (lf 3408231) (lf 1171471) (lf 1171471)) (node (lf 1417261) (lf 7379508371979579588652) (lf 1417261) (lf 1417261)) (node (lf 1513262256791076936) (lf 693629114103578632) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 2007251) (lf 6493992588950267789338) (lf 2007251) (lf 2007251))) (node (node (lf 14429642887) (lf 954870333990141982) (lf 14429642887) (lf 14429642887)) (node (lf 12953460905) (lf 806229004821676040) (lf 12953460905) (lf 12953460905)) (node (lf 8255168603) (lf 6493920523659648335884) (lf 8255168603) (lf 8255168603)) (node (lf 70926889492573) (lf 8781641058972081029152) (lf 70926889492573) (lf 70926889492573))) (node (node (lf 52231030448159) (lf 131954483134528) (lf 52231030448159) (lf 52231030448159)) (node (lf 12953526425) (lf 792718200235491354) (lf 12953526425) (lf 12953526425)) (node (lf 70925010329633) (lf 8781713105571002810380) (lf 70925010329633) (lf 70925010329633)) (node (lf 141303956119745) (lf 129749620490310) (lf 141303956119745) (lf 141303956119745)))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 8412526040113757855906) (lf 1080956280149180446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 56630687899719) (lf 974928) (lf 56630687899719) (lf 56630687899719)) (node (lf 139104396091565) (lf 8707583860102396117012) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 11879587983) (lf 3482023) (lf 11879587983) (lf 11879587983)) (node (lf 15906218125) (lf 1080987067548958766) (lf 15906218125) (lf 15906218125)) (node (lf 6241820693) (lf 8707601867903835865096) (lf 6241820693) (lf 6241820693)) (node (lf 8389566549) (lf 1071941381092065306) (lf 8389566549) (lf 8389566549))) (node (node (lf 88520954929289) (lf 131954482937896) (lf 88520954929289) (lf 88520954929289)) (node (lf 101716973625493) (lf 1112470481216372748) (lf 101716973625493) (lf 101716973625493)) (node (lf 6241869909) (lf 8781343810401557757964) (lf 6241869909) (lf 6241869909)) (node (lf 1153060609204256988) (lf 8707655926492527198244) (lf 1153060609204256988) (lf 1153060609204256988))) (node (node (lf 122606218076303) (lf 1026937276360065108) (lf 122606218076303) (lf 122606218076303)) (node (lf 8389091381) (lf 98417028677664) (lf 8389091381) (lf 8389091381)) (node (lf 141302345474209) (lf 84671925010446) (lf 141302345474209) (lf 141302345474209)) (node (lf 3383707) (lf 1153052355081388102) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1543626759) (lf 3178833) (lf 1543626759) (lf 1543626759)) (node (lf 11745419399) (lf 1080973872335487006) (lf 11745419399) (lf 11745419399)) (node (lf 1486246157188972554) (lf 16577839214) (lf 1486246157188972554) (lf 1486246157188972554)) (node (lf 13503584176538449985582) (lf 8781442893991406600212) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 11879702671) (lf 1080973874214535226) (lf 11879702671) (lf 11879702671)) (node (lf 14967038103) (lf 1152996279988043784) (lf 14967038103) (lf 14967038103)) (node (lf 1040503) (lf 129752707727386) (lf 1040503) (lf 1040503))) (node (node (lf 120409073901723) (lf 1144021519279570988) (lf 120409073901723) (lf 120409073901723)) (node (lf 319511) (lf 9396215820) (lf 319511) (lf 319511)) (node (lf 1826911) (lf 8781388846397831544844) (lf 1826911) (lf 1826911)) (node (lf 9445881521099733975230) (lf 120957285662756) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 4362346521) (lf 1135030264486920288) (lf 4362346521) (lf 4362346521)) (node (lf 4362592315) (lf 1071955128343183392) (lf 4362592315) (lf 4362592315)) (node (lf 7315693605) (lf 8707601871202370748430) (lf 7315693605) (lf 7315693605)) (node (lf 3326223) (lf 122060555403356) (lf 3326223) (lf 3326223)))) (node (node (node (lf 10268778631) (lf 3539287) (lf 10268778631) (lf 10268778631)) (node (lf 101716705222821) (lf 1080966176425066536) (lf 101716705222821) (lf 101716705222821)) (node (lf 1695823) (lf 8190993954647226564616) (lf 1695823) (lf 1695823)) (node (lf 9372022478413690945710) (lf 8781641052375011262484) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 7822230218758660702340) (lf 878307490654584856) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1369121227842879528) (lf 1144046259633373248) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 16711852185) (lf 140746616209416) (lf 16711852185) (lf 16711852185)) (node (lf 8523849851) (lf 87966299504672) (lf 8523849851) (lf 8523849851))) (node (node (lf 2214764557) (lf 1135014320561684532) (lf 2214764557) (lf 2214764557)) (node (lf 9076653869361316282518) (lf 720657307662549012) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 140202699612375) (lf 9395896332) (lf 140202699612375) (lf 140202699612375)) (node (lf 14167680481138641207360) (lf 999895880608383024) (lf 14167680481138641207360) (lf 14167680481138641207360))) (node (node (lf 10699552943005363372067) (lf 6198817661073102192664) (lf 10699552943005363372067) (lf 10699552943005363372067)) (node (lf 12819226783) (lf 1062939679999754276) (lf 12819226783) (lf 12819226783)) (node (lf 1108016365720846502) (lf 990869989521752078) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3391779)))) (node (node (node (node (lf 1204359) (lf 3359031) (lf 1204359) (lf 1204359)) (node (lf 125905424130211) (lf 7896161310237346398232) (lf 125905424130211) (lf 125905424130211)) (node (lf 1153027620231053472) (lf 1466438) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 68726792478821) (lf 8117261028144852451348) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 81605370723245044522893318) (lf 3539303) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3288702989) (lf 8265006130714777223212) (lf 3288702989) (lf 3288702989)) (node (lf 5839167571) (lf 6493974564656153624584) (lf 5839167571) (lf 5839167571)) (node (lf 2056419) (lf 90170288537626) (lf 2056419) (lf 2056419))) (node (node (lf 18143619768329) (lf 1035935127282958366) (lf 18143619768329) (lf 18143619768329)) (node (lf 8855301943827497320616) (lf 98415418064904) (lf 8855301943827497320616) (lf 8855301943827497320616)) (node (lf 14967087323) (lf 81373255860236) (lf 14967087323) (lf 14967087323)) (node (lf 114852675792889672658419804) (lf 8781650066171335786528) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 86440483642843358226989070) (lf 954873085252239432) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 16711622809) (lf 990890334647713818) (lf 16711622809) (lf 16711622809)) (node (lf 70925010214945) (lf 666610814874189838) (lf 70925010214945) (lf 70925010214945)) (node (lf 9482770506747171569856) (lf 14764703814) (lf 9482770506747171569856) (lf 9482770506747171569856)))) (node (node (node (lf 172037) (lf 3260741) (lf 172037) (lf 172037)) (node (lf 8412526040113757855876) (lf 1080958479172468766) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 12027736550504451858438) (lf 140749501890640) (lf 12027736550504451858438) (lf 12027736550504451858438)) (node (lf 9298240007368016167116) (lf 738671708118220820) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 11879587977) (lf 3506547) (lf 11879587977) (lf 11879587977)) (node (lf 130303739076749) (lf 8486340042399976734772) (lf 130303739076749) (lf 130303739076749)) (node (lf 121510330785941) (lf 792708306576998408) (lf 121510330785941) (lf 121510330785941)) (node (lf 16980582645) (lf 10335420442) (lf 16980582645) (lf 16980582645))) (node (node (lf 101715631349909) (lf 878300894926897196) (lf 101715631349909) (lf 101715631349909)) (node (lf 1098979476296319140) (lf 806234502648332300) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8389369941) (lf 720652910891106316) (lf 8389369941) (lf 8389369941)) (node (lf 115457138711704186634747998) (lf 999889283538534436) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 7010483411371519295630) (lf 1135023667417153620) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4362510381) (lf 135800424103968) (lf 4362510381) (lf 4362510381)) (node (lf 7181475939) (lf 720654011073822734) (lf 7181475939) (lf 7181475939)) (node (lf 3227913) (lf 1071977664975962192) (lf 3227913) (lf 3227913)))) (node (node (node (lf 9597689991) (lf 3293521) (lf 9597689991) (lf 9597689991)) (node (lf 1384489) (lf 6641602578033813061672) (lf 1384489) (lf 1384489)) (node (lf 1925325) (lf 630578719320277000) (lf 1925325) (lf 1925325)) (node (lf 132507192058031) (lf 1062930883168223252) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1220629) (lf 3539327) (lf 1220629) (lf 1220629)) (node (lf 11745419407) (lf 9150611983537613340730) (lf 11745419407) (lf 11745419407)) (node (lf 16711868629) (lf 1062924286098538504) (lf 16711868629) (lf 16711868629)) (node (lf 2089207) (lf 8117306070738196004896) (lf 2089207) (lf 2089207))) (node (node (lf 119859250946194) (lf 1026927929101942830) (lf 119859250946194) (lf 119859250946194)) (node (lf 1515687) (lf 1153019920293822476) (lf 1515687) (lf 1515687)) (node (lf 69825364451415) (lf 8191147079233580695564) (lf 69825364451415) (lf 69825364451415)) (node (lf 70927023841401) (lf 8707863092075386617892) (lf 70927023841401) (lf 70927023841401))) (node (node (lf 10625756967207516225560) (lf 1117018065000661092) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 4228341791) (lf 98417297113124) (lf 4228341791) (lf 4228341791)) (node (lf 134706081079461) (lf 8117360104038119899150) (lf 134706081079461) (lf 134706081079461)) (node (lf 3375385) (lf 129757136912476) (lf 3375385) (lf 3375385)))) (node (node (node (lf 11342651529) (lf 3277151) (lf 11342651529) (lf 11342651529)) (node (lf 828759099802173604) (lf 8265042157312772997160) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 5436465167) (lf 6051198663690790535176) (lf 5436465167) (lf 5436465167)) (node (lf 141303419347121) (lf 8781650059574266019860) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 1677910035) (lf 1008913529116033048) (lf 1677910035) (lf 1677910035)) (node (lf 106114751783085) (lf 1144046260170244168) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711753881) (lf 5903597691702104670220) (lf 16711753881) (lf 16711753881)) (node (lf 8523833403) (lf 1062937480237989920) (lf 8523833403) (lf 8523833403))) (node (node (lf 6241394701) (lf 963877535123947578) (lf 6241394701) (lf 6241394701)) (node (lf 8120639541) (lf 81371846983700) (lf 8120639541) (lf 8120639541)) (node (lf 9371954918371161194702) (lf 8191345237617185357836) (lf 9371954918371161194702) (lf 9371954918371161194702)) (node (lf 141304358969585) (lf 8191345257408394657840) (lf 141304358969585) (lf 141304358969585))) (node (node (lf 1368227) (lf 6641584554839210524696) (lf 1368227) (lf 1368227)) (node (lf 4362592289) (lf 135801497763888) (lf 4362592289) (lf 4362592289)) (node (lf 1925227) (lf 1071934784022380558) (lf 1925227) (lf 1925227)) (lf 3309861)))) (node (node (node (node (lf 1597587) (lf 3506487) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 1144046256949018648) (lf 95119098552453) (lf 95119098552453)) (node (lf 1859779) (lf 130853897093190) (lf 1859779) (lf 1859779)) (node (lf 1639370194860933164) (lf 8781343814799604269076) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 13892837519) (lf 3260781) (lf 13892837519) (lf 13892837519)) (node (lf 7315234853) (lf 1080989266438029356) (lf 7315234853) (lf 7315234853)) (node (lf 14430150867) (lf 8707583853505326350344) (lf 14430150867) (lf 14430150867)) (node (lf 1728691) (lf 792718202181648410) (lf 1728691) (lf 1728691))) (node (node (lf 84626873552489231146975240) (lf 1144021518340046878) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 417811) (lf 990866690986631176) (lf 417811) (lf 417811)) (node (lf 14967070931) (lf 5903651734897633214476) (lf 14967070931) (lf 14967070931)) (node (lf 141304224719085) (lf 140748226822176) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 88521357615247) (lf 1035937878545055816) (lf 88521357615247) (lf 88521357615247)) (node (lf 16845856923) (lf 16577151002) (lf 16845856923) (lf 16845856923)) (node (lf 15101321437) (lf 81373390077966) (lf 15101321437) (lf 15101321437)) (node (lf 3162371) (lf 1062971565098647622) (lf 3162371) (lf 3162371)))) (node (node (node (lf 11074084997) (lf 3211591) (lf 11074084997) (lf 11074084997)) (node (lf 6912532515) (lf 1080962877219045406) (lf 6912532515) (lf 6912532515)) (node (lf 4899528713) (lf 16577691740) (lf 4899528713) (lf 4899528713)) (node (lf 9298226494919463764140) (lf 8707601874500905631764) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 96767761825928) (lf 3424633) (lf 96767761825928) (lf 96767761825928)) (node (lf 61026184060967) (lf 1080969475765305396) (lf 61026184060967) (lf 61026184060967)) (node (lf 1098999269653364884) (lf 8707655911099364409352) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549861) (lf 8191345245313766752282) (lf 16980549861) (lf 16980549861))) (node (node (lf 10805780617) (lf 900827139401121836) (lf 10805780617) (lf 10805780617)) (node (lf 466995) (lf 76973800472588) (lf 466995) (lf 466995)) (node (lf 139103322218709) (lf 8781370831999322030092) (lf 139103322218709) (lf 139103322218709)) (node (lf 141304358985967) (lf 1153011673150832676) (lf 141304358985967) (lf 141304358985967))) (node (node (lf 8191210140627843072142) (lf 131955758227542) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 8389140525) (lf 10737836064) (lf 8389140525) (lf 8389140525)) (node (lf 15772459235) (lf 8781370833098833657870) (lf 15772459235) (lf 15772459235)) (node (lf 3244301) (lf 1071978764487606352) (lf 3244301) (lf 3244301)))) (node (node (node (lf 11208351879) (lf 3473749) (lf 11208351879) (lf 11208351879)) (node (lf 31339370061861) (lf 6862972514117985091624) (lf 31339370061861) (lf 31339370061861)) (node (lf 1794243) (lf 8707493781512778776584) (lf 1794243) (lf 1794243)) (node (lf 140203773485231) (lf 999880487445594132) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 46732801155093) (lf 3309953) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040452239) (lf 1080980471687053376) (lf 16040452239) (lf 16040452239)) (node (lf 15101255833) (lf 8707854069482969071624) (lf 15101255833) (lf 15101255833)) (node (lf 1693423836756623476) (lf 8781388857392947822624) (lf 1693423836756623476) (lf 1693423836756623476))) (node (node (lf 270363) (lf 878304193998700596) (lf 270363) (lf 270363)) (node (lf 1466535) (lf 98415820718094) (lf 1466535) (lf 1466535)) (node (lf 69825364418591) (lf 990868890010042380) (lf 69825364418591) (lf 69825364418591)) (node (lf 70927023808577) (lf 140748495257636) (lf 70927023808577) (lf 70927023808577))) (node (node (lf 15100813471) (lf 1117019164512288870) (lf 15100813471) (lf 15100813471)) (node (lf 8523341855) (lf 135800692539428) (lf 8523341855) (lf 8523341855)) (node (lf 1099008066820260004) (lf 8781442890692871716878) (lf 1099008066820260004) (lf 1099008066820260004)) (node (lf 3522841) (lf 130856782774366) (lf 3522841) (lf 3522841)))) (node (node (node (lf 106507) (lf 3490145) (lf 106507) (lf 106507)) (node (lf 11745468579) (lf 1080987067146305576) (lf 11745468579) (lf 11745468579)) (node (lf 7449862223) (lf 8117233999950018412552) (lf 7449862223) (lf 7449862223)) (node (lf 1153054011731837104) (lf 8781713109969049321492) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 5838725143) (lf 1116999920173121560) (lf 5838725143) (lf 5838725143)) (node (lf 12953460911) (lf 1135039062526099552) (lf 12953460911) (lf 12953460911)) (node (lf 1117010369560772760) (lf 639588118269378572) (lf 1117010369560772760) (lf 1117010369560772760)) (node (lf 16980598971) (lf 999887084515360800) (lf 16980598971) (lf 16980598971))) (node (node (lf 761877) (lf 1135014320964337722) (lf 761877) (lf 761877)) (node (lf 3825541145) (lf 990873288056397844) (lf 3825541145) (lf 3825541145)) (node (lf 9371954918370892693662) (lf 9445723834631716569100) (lf 9371954918370892693662) (lf 9371954918370892693662)) (node (lf 141304358772929) (lf 122057602613296) (lf 141304358772929) (lf 141304358772929))) (node (node (lf 55528357404707) (lf 9150341748868272947224) (lf 55528357404707) (lf 55528357404707)) (node (lf 4362477601) (lf 135801497845808) (lf 4362477601) (lf 4362477601)) (node (lf 7449960547) (lf 8707854072781503954958) (lf 7449960547) (lf 7449960547)) (lf 3424553))))) (node (node (node (node (node (lf 90119) (lf 3211569) (lf 90119) (lf 90119)) (node (lf 88253503491431971867082756) (lf 7896044216647034552344) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115691323553) (lf 11812134960) (lf 106115691323553) (lf 106115691323553)) (node (lf 1941739) (lf 129751902421006) (lf 1941739) (lf 1941739))) (node (node (lf 11610988677) (lf 3457381) (lf 11610988677) (lf 11610988677)) (node (lf 128655344124076) (lf 1144046258022760488) (lf 128655344124076) (lf 128655344124076)) (node (lf 16040714383) (lf 9445399573259522048008) (lf 16040714383) (lf 16040714383)) (node (lf 2023669) (lf 8117288053041151606810) (lf 2023669) (lf 2023669))) (node (node (lf 14429642899) (lf 878304192522305566) (lf 14429642899) (lf 14429642899)) (node (lf 12953460909) (lf 806221308240166920) (lf 12953460909) (lf 12953460909)) (node (lf 6241869907) (lf 9445372553860781031436) (lf 6241869907) (lf 6241869907)) (node (lf 9372081034554964132026) (lf 8191345248612301635616) (lf 9372081034554964132026) (lf 9372081034554964132026))) (node (node (lf 18144022421519) (lf 1008913531800387648) (lf 18144022421519) (lf 18144022421519)) (node (lf 12416622745) (lf 1153002877057654804) (lf 12416622745) (lf 12416622745)) (node (lf 53332690051105) (lf 129751768203276) (lf 53332690051105) (lf 53332690051105)) (node (lf 141304224555201) (lf 120952453726278) (lf 141304224555201) (lf 141304224555201)))) (node (node (node (lf 1409359877) (lf 3440961) (lf 1409359877) (lf 1409359877)) (node (lf 125905692565637) (lf 7379454321087469649950) (lf 125905692565637) (lf 125905692565637)) (node (lf 178127595175940) (lf 122057803939920) (lf 178127595175940) (lf 178127595175940)) (node (lf 139104127639781) (lf 8117288049742616723476) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 11879440525) (lf 3285391) (lf 11879440525) (lf 11879440525)) (node (lf 15906250925) (lf 8412553062806469427246) (lf 15906250925) (lf 15906250925)) (node (lf 6241820755) (lf 8117306057544056471560) (lf 6241820755) (lf 6241820755)) (node (lf 8121131093) (lf 999883785980395546) (lf 8121131093) (lf 8121131093))) (node (node (lf 10330428900450345582600) (lf 954870334661230632) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1482805) (lf 16577003528) (lf 1482805) (lf 1482805)) (node (lf 1810525) (lf 8191048000041778364428) (lf 1810525) (lf 1810525)) (node (lf 1153060609606975708) (lf 8117360116132747804708) (lf 1153060609606975708) (lf 1153060609606975708))) (node (node (lf 122606352326799) (lf 1144024269602144328) (lf 122606352326799) (lf 122606352326799)) (node (lf 8389140539) (lf 738678307805233184) (lf 8389140539) (lf 8389140539)) (node (lf 141302345490593) (lf 693632412638461966) (lf 141302345490593) (lf 141302345490593)) (node (lf 3514795) (lf 17180917830) (lf 3514795) (lf 3514795)))) (node (node (node (lf 1006706695) (lf 3244363) (lf 1006706695) (lf 1006706695)) (node (lf 15503532199) (lf 1080966175753977886) (lf 15503532199) (lf 15503532199)) (node (lf 876623) (lf 15838666860) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 8191147083631627206676) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 11142328850567662002214) (lf 1144046258828066868) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 12618104419007622332438) (lf 9127378952) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 16443416757) (lf 122056126218266) (lf 16443416757) (lf 16443416757))) (node (node (lf 3959676955) (lf 131954482970668) (lf 3959676955) (lf 3959676955)) (node (lf 417815) (lf 999897532962947084) (lf 417815) (lf 417815)) (node (lf 1135030266232520908) (lf 8191093036038052151308) (lf 1135030266232520908) (lf 1135030266232520908)) (node (lf 140203773386943) (lf 1071946878650286116) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 35736342749209) (lf 131956428505099) (lf 35736342749209) (lf 35736342749209)) (node (lf 1024045) (lf 1062947929088426016) (lf 1024045) (lf 1024045)) (node (lf 7315693667) (lf 8117306060842591354894) (lf 7315693667) (lf 7315693667)) (node (lf 3244303) (lf 1071986461069115472) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9740205152082650513412) (lf 3424599) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 10920724715757726105608) (lf 1080962877890134056) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 14832738445) (lf 6493893499862860808200) (lf 14832738445) (lf 14832738445)) (node (lf 8855513644349823500462) (lf 8191345242015231868948) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 810731505810817156) (lf 878297595049787416) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 26941189365801) (lf 9298185939426093072448) (lf 26941189365801) (lf 26941189365801)) (node (lf 15101239449) (lf 9445732839631948070920) (lf 15101239449) (lf 15101239449)) (node (lf 17249018041) (lf 96767761055776) (lf 17249018041) (lf 17249018041))) (node (node (lf 221197) (lf 1026927929504596020) (lf 221197) (lf 221197)) (node (lf 1368215) (lf 16577052686) (lf 1368215) (lf 1368215)) (node (lf 140202833862863) (lf 1152998479011299340) (lf 140202833862863) (lf 140202833862863)) (node (lf 70926620958785) (lf 11811733552) (lf 70926620958785) (lf 70926620958785))) (node (node (lf 15101075617) (lf 1135043458626453624) (lf 15101075617) (lf 15101075617)) (node (lf 12819325103) (lf 11006828580) (lf 12819325103) (lf 12819325103)) (node (lf 13208400238163494748198) (lf 1062927584633339918) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3490079)))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 1204357) (lf 1204357)) (node (lf 88255274414894044227608580) (lf 8265006119719660945432) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 869299194036617376) (lf 7986610246) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1925347) (lf 5903651739295679725588) (lf 1925347) (lf 1925347))) (node (node (lf 9961593097067773902854) (lf 3424615) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 3288703013) (lf 8412526040109193527340) (lf 3288703013) (lf 3288703013)) (node (lf 184723389923400) (lf 693629114774667272) (lf 184723389923400) (lf 184723389923400)) (node (lf 2007219) (lf 738675005982015514) (lf 2007219) (lf 2007219))) (node (node (lf 7895918115861830975622) (lf 963877533244899358) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 132504104607913) (lf 738665109102297096) (lf 132504104607913) (lf 132504104607913)) (node (lf 6376087579) (lf 666609715362562060) (lf 6376087579) (lf 6376087579)) (node (lf 8658067565) (lf 9445723845626832846880) (lf 8658067565) (lf 8658067565))) (node (node (lf 52228882915343) (lf 1116999922857476160) (lf 52228882915343) (lf 52228882915343)) (node (lf 16711688377) (lf 98416626024474) (lf 16711688377) (lf 16711688377)) (node (lf 70925010313297) (lf 5682263785514463297550) (lf 70925010313297) (lf 70925010313297)) (node (lf 141303419248833) (lf 130849266335814) (lf 141303419248833) (lf 141303419248833)))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 8412490009117514285188) (lf 9150341752166807830558) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 12027736550504854519879) (lf 2023504) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 132507057627309) (lf 8781370836397368541204) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 10805682313) (lf 3359091) (lf 10805682313) (lf 10805682313)) (node (lf 97318390243469) (lf 1144046258425413678) (lf 97318390243469) (lf 97318390243469)) (node (lf 12544308438262509879316) (lf 8781388844198808289288) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 7852564565) (lf 1153006175592693786) (lf 7852564565) (lf 7852564565))) (node (node (lf 10805780631) (lf 1116999921246863400) (lf 10805780631) (lf 10805780631)) (node (lf 134702591025301) (lf 806229005090111500) (lf 134702591025301) (lf 134702591025301)) (node (lf 68725987057749) (lf 9445426597056309575692) (lf 68725987057749) (lf 68725987057749)) (node (lf 2089087) (lf 8781442902787499622436) (lf 2089087) (lf 2089087))) (node (node (lf 122608365592731) (lf 1035944475614822484) (lf 122608365592731) (lf 122608365592731)) (node (lf 483373) (lf 87968916750368) (lf 483373) (lf 483373)) (node (lf 17248821409) (lf 8707556835206096961550) (lf 17248821409) (lf 17248821409)) (node (lf 3424519) (lf 999920069864292432) (lf 3424519) (lf 3424519)))) (node (node (node (lf 2617368583) (lf 3211601) (lf 2617368583) (lf 2617368583)) (node (lf 15503581351) (lf 1080987066475216926) (lf 15503581351) (lf 15503581351)) (node (lf 1695949) (lf 17180917811) (lf 1695949) (lf 1695949)) (node (lf 13503584176538181550126) (lf 81369229738004) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 14161207443) (lf 3359103) (lf 14161207443) (lf 14161207443)) (node (lf 16040468655) (lf 8486511182484352008250) (lf 16040468655) (lf 16040468655)) (node (lf 1108007568553951382) (lf 990866690986868744) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 974951) (lf 130852219371546) (lf 974951) (lf 974951))) (node (node (lf 102265185853586) (lf 878307492130979886) (lf 102265185853586) (lf 102265185853586)) (node (lf 93696104730989123072213014) (lf 16577036300) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 69825498701911) (lf 792710504929165324) (lf 69825498701911) (lf 69825498701911)) (node (lf 9445881518900173848766) (lf 8707854084876131860516) (lf 9445881518900173848766) (lf 9445881518900173848766))) (node (node (lf 6509830169) (lf 1144037463741677664) (lf 6509830169) (lf 6509830169)) (node (lf 4362592303) (lf 1071944680231256096) (lf 4362592303) (lf 4362592303)) (node (lf 7852564517) (lf 8781388847497343172622) (lf 7852564517) (lf 7852564517)) (node (lf 3358995) (lf 8707863122861712195676) (lf 3358995) (lf 3358995)))) (node (node (node (lf 11342520455) (lf 3195229) (lf 11342520455) (lf 11342520455)) (node (lf 97318121808009) (lf 9150422822457658785832) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436465223) (lf 78074452492296) (lf 5436465223) (lf 5436465223)) (node (lf 141303419363565) (lf 9445723839029763080212) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 954862087049461892) (lf 900827138058944536) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1369129474381430828) (lf 1080987069293789256) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 16711950537) (lf 8781713103371979554824) (lf 16711950537) (lf 16711950537)) (node (lf 8389615707) (lf 990879885126320160) (lf 8389615707) (lf 8389615707))) (node (node (lf 270357) (lf 1144021519816441908) (lf 270357) (lf 270357)) (node (lf 1515577) (lf 738671706172063764) (lf 1515577) (lf 1515577)) (node (lf 140202699612319) (lf 1062926485121794060) (lf 140202699612319) (lf 140202699612319)) (node (lf 141304359002361) (lf 11811815472) (lf 141304359002361) (lf 141304359002361))) (node (node (lf 11208532131) (lf 6346391613663047041048) (lf 11208532131) (lf 11208532131)) (node (lf 17114325167) (lf 1071955128611618852) (lf 17114325167) (lf 17114325167)) (node (lf 135255434215590) (lf 999877188910710798) (lf 135255434215590) (lf 135255434215590)) (lf 3457315)))) (node (node (node (node (lf 1335431) (lf 3408183) (lf 1335431) (lf 1335431)) (node (lf 99517413499043) (lf 8265105198911463276568) (lf 99517413499043) (lf 99517413499043)) (node (lf 9445602264933327044768) (lf 974918) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 59930565189677) (lf 8191048004439824875540) (lf 59930565189677) (lf 59930565189677))) (node (node (lf 10671480967) (lf 3178861) (lf 10671480967) (lf 10671480967)) (node (lf 7315267629) (lf 1080969475228434476) (lf 7315267629) (lf 7315267629)) (node (lf 6107603027) (lf 720650711867850760) (lf 6107603027) (lf 6107603027)) (node (lf 2056403) (lf 8707601877799440515098) (lf 2056403) (lf 2056403))) (node (node (lf 18143619751945) (lf 131954482855966) (lf 18143619751945) (lf 18143619751945)) (node (lf 434227) (lf 74772159815688) (lf 434227) (lf 434227)) (node (lf 14832853203) (lf 8707529812508821061644) (lf 14832853203) (lf 14832853203)) (node (lf 141304224768237) (lf 9445732852826087604256) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 86441664369572614550798358) (lf 963880284506996808) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 9150449853405299277976) (lf 999883785980239898) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 12987084341976450695200) (lf 666610815545278478) (lf 12987084341976450695200) (lf 12987084341976450695200)) (node (lf 9482770506746634698944) (lf 1062970465587003462) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 303109) (lf 3293509) (lf 303109) (lf 303109)) (node (lf 1368103) (lf 6862999530218191224862) (lf 1368103) (lf 1368103)) (node (lf 12027736550504854511622) (lf 999920075568562268) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9298240007368016167084) (lf 8117306064141126238228) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 87970460827784) (lf 3252619) (lf 87970460827784) (lf 87970460827784)) (node (lf 1062946280693858444) (lf 9150422829054728552500) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16443482325) (lf 8117360100739585015816) (lf 16443482325) (lf 16443482325)) (node (lf 16712114405) (lf 1062934181703188506) (lf 16712114405) (lf 16712114405))) (node (node (lf 10805780629) (lf 878304193461829676) (lf 10805780629) (lf 10805780629)) (node (lf 1098979476296319124) (lf 1112479277309526028) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 12839492374438441861204) (lf 720652911562194956) (lf 12839492374438441861204) (lf 12839492374438441861204)) (node (lf 115457138711704186634747966) (lf 11006427172) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 8191075032088930599054) (lf 1144030866671910996) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 532533) (lf 990879885126164512) (lf 532533) (lf 532533)) (node (lf 7181492323) (lf 8117288046444081840142) (lf 7181492323) (lf 7181492323)) (node (lf 3326217) (lf 1153042459476590672) (lf 3326217) (lf 3326217)))) (node (node (node (lf 10134560903) (lf 3342673) (lf 10134560903) (lf 10134560903)) (node (lf 26940786663461) (lf 7084324435803647606824) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695939) (lf 630578719991365640) (lf 1695939) (lf 1695939)) (node (lf 140203907735759) (lf 1071938082557181972) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 46730922074131) (lf 3178881) (lf 46730922074131) (lf 46730922074131)) (node (lf 16040452263) (lf 9150620990736868098106) (lf 16040452263) (lf 16040452263)) (node (lf 14430150809) (lf 1071931485487497224) (lf 14430150809) (lf 14430150809)) (node (lf 2023655) (lf 8191093047033168429088) (lf 2023655) (lf 2023655))) (node (node (lf 981886983952621714) (lf 131954482987054) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1515671) (lf 806229005224329230) (lf 1515671) (lf 1515671)) (node (lf 52232909938719) (lf 96766418878476) (lf 52232909938719) (lf 52232909938719)) (node (lf 70927023841377) (lf 8781650068370359042084) (lf 70927023841377) (lf 70927023841377))) (node (node (lf 10805829785) (lf 1135032463510175844) (lf 10805829785) (lf 10805829785)) (node (lf 8523341883) (lf 135800692457508) (lf 8523341883) (lf 8523341883)) (node (lf 134156258156770) (lf 8191147080333092323342) (lf 134156258156770) (lf 134156258156770)) (node (lf 3408153) (lf 130856648556636) (lf 3408153) (lf 3408153)))) (node (node (node (lf 13490135177) (lf 3318163) (lf 13490135177) (lf 13490135177)) (node (lf 792726454291169416) (lf 9150485872852442087464) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6375989319) (lf 6493920521460625080328) (lf 6375989319) (lf 6375989319)) (node (lf 140753663541484) (lf 129752305074196) (lf 140753663541484) (lf 140753663541484))) (node (node (lf 2080579607) (lf 1026927927625547800) (lf 2080579607) (lf 2080579607)) (node (lf 106114751783081) (lf 9372081006510169096264) (lf 106114751783081) (lf 106114751783081)) (node (lf 1117015867253227720) (lf 6051171644292049518604) (lf 1117015867253227720) (lf 1117015867253227720)) (node (lf 17114833147) (lf 1071944679626948640) (lf 17114833147) (lf 17114833147))) (node (node (lf 761889) (lf 1008913531397734458) (lf 761889) (lf 761889)) (node (lf 4362543145) (lf 81369229582356) (lf 4362543145) (lf 4362543145)) (node (lf 8265145767599913156766) (lf 120955675049996) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 141304358969537) (lf 120958090969136) (lf 141304358969537) (lf 141304358969537))) (node (node (lf 1859747) (lf 6862945483724127797272) (lf 1859747) (lf 1859747)) (node (lf 35738356162593) (lf 96762392371248) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449976939) (lf 1152999578523009038) (lf 7449976939) (lf 7449976939)) (lf 3326245)))) (node (node (node (node (lf 1597603) (lf 3522871) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 6346436652957855711262) (lf 125905692598437) (lf 125905692598437)) (node (lf 6778691657) (lf 130849870561350) (lf 6778691657) (lf 6778691657)) (node (lf 1639378441399517228) (lf 6051252713483388846100) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 13892968591) (lf 3309933) (lf 13892968591) (lf 13892968591)) (node (lf 59926403915789) (lf 1117024660526923820) (lf 59926403915789) (lf 59926403915789)) (node (lf 14698602707) (lf 8781370829800298774536) (lf 14698602707) (lf 14698602707)) (node (lf 9224480056518695862450) (lf 8117360110635189665818) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 10330320810210796666888) (lf 878296496611885096) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 1482931) (lf 990890333439754248) (lf 1482931) (lf 1482931)) (node (lf 16846151899) (lf 6493947545257412608012) (lf 16846151899) (lf 16846151899)) (node (lf 141304224719069) (lf 8781713116566119088160) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 105014166282395) (lf 131954817695755) (lf 105014166282395) (lf 105014166282395)) (node (lf 1126004372998078618) (lf 1071955127940530202) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 141302345490653) (lf 8707529813608332689422) (lf 141302345490653) (lf 141302345490653)) (node (lf 3195139) (lf 1071978764487606342) (lf 3195139) (lf 3195139)))) (node (node (node (lf 10000375941) (lf 3227975) (lf 10000375941) (lf 10000375941)) (node (lf 6912598055) (lf 9150395795362336374814) (lf 6912598055) (lf 6912598055)) (node (lf 44535120453641) (lf 1112518865097424988) (lf 44535120453641) (lf 44535120453641)) (node (lf 9298240007367613317292) (lf 8781388850795878055956) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 96767761809544) (lf 3449251) (lf 96767761809544) (lf 96767761809544)) (node (lf 34637904994319) (lf 9371810779537410097204) (lf 34637904994319) (lf 34637904994319)) (node (lf 1761367) (lf 8781442887394336833544) (lf 1761367) (lf 1761367)) (node (lf 16980549845) (lf 120956614574106) (lf 16980549845) (lf 16980549845))) (node (node (lf 12416458905) (lf 954870334929666092) (lf 12416458905) (lf 12416458905)) (node (lf 516153) (lf 135799081844748) (lf 516153) (lf 516153)) (node (lf 139103322218701) (lf 6493992581253686394892) (lf 139103322218701) (lf 139103322218701)) (node (lf 141304358985951) (lf 990882084149657636) (lf 141304358985951) (lf 141304358985951))) (node (node (lf 8191210140077751713934) (lf 1117010368419266646) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1024065) (lf 12013797408) (lf 1024065) (lf 1024065)) (node (lf 15772475619) (lf 9445453619753585475598) (lf 15772475619) (lf 15772475619)) (node (lf 3293453) (lf 1153043558988234832) (lf 3293453) (lf 3293453)))) (node (node (node (lf 747680011046158471) (lf 3490133) (lf 747680011046158471) (lf 747680011046158471)) (node (lf 26940786647049) (lf 6862999535715749363752) (lf 26940786647049) (lf 26940786647049)) (node (lf 1925315) (lf 8781280757807751200776) (lf 1925315) (lf 1925315)) (node (lf 140203773452463) (lf 9932767252) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 5704687637) (lf 109964249595915) (lf 5704687637) (lf 5704687637)) (node (lf 131403384938639) (lf 1080981571198697536) (lf 131403384938639) (lf 131403384938639)) (node (lf 16711868617) (lf 8781641045777941495816) (lf 16711868617) (lf 16711868617)) (node (lf 13872528070710259515448) (lf 792721500045443104) (lf 13872528070710259515448) (lf 13872528070710259515448))) (node (node (lf 6241394715) (lf 878307492533633076) (lf 6241394715) (lf 6241394715)) (node (lf 1466519) (lf 135799216062478) (lf 1466519) (lf 1466519)) (node (lf 105784551419033653416149022) (lf 999876089399001100) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 70927023611969) (lf 8781713118765142343716) (lf 70927023611969) (lf 70927023611969))) (node (node (lf 123708011454623) (lf 1135033563021803622) (lf 123708011454623) (lf 123708011454623)) (node (lf 12953575611) (lf 990882084149420068) (lf 12953575611) (lf 12953575611)) (node (lf 134156258156708) (lf 78070694854670) (lf 134156258156708) (lf 134156258156708)) (node (lf 3162395) (lf 140752387571806) (lf 3162395) (lf 3162395)))) (node (node (node (lf 122891) (lf 3514795) (lf 122891) (lf 122891)) (node (lf 12550791341) (lf 9150593959243499175976) (lf 12550791341) (lf 12550791341)) (node (lf 6375989263) (lf 8191020976244990836744) (lf 6375989263) (lf 6375989263)) (node (lf 140753663541424) (lf 9445795896623801139220) (lf 140753663541424) (lf 140753663541424))) (node (node (lf 10671562903) (lf 1135014318682636312) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 1144046261780856928) (lf 132504104607919) (lf 132504104607919)) (node (lf 1117015867253129368) (lf 8190993956846249820172) (lf 1117015867253129368) (lf 1117015867253129368)) (node (lf 17114816747) (lf 10738073632) (lf 17114816747) (lf 17114816747))) (node (node (lf 761869) (lf 1144021520219095098) (lf 761869) (lf 761869)) (node (lf 8120639529) (lf 9932529684) (lf 8120639529) (lf 8120639529)) (node (lf 9371950412022486253726) (lf 122055186694156) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 141304224751857) (lf 8781650074967428808752) (lf 141304224751857) (lf 141304224751857))) (node (node (lf 29140078370853) (lf 6862972505321892069400) (lf 29140078370853) (lf 29140078370853)) (node (lf 8657575985) (lf 990888681219186736) (lf 8657575985) (lf 8657575985)) (node (lf 8255299691) (lf 8781641049076476379150) (lf 8255299691) (lf 8255299691)) (lf 3457321))))))
set_option maxRecDepth 524288 in
private def p34843 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x36cc69a80a3192d1d162238a950c3e11d4172911b224a0ffc3a28c690eda02bc6d9476d88ea11c46f188991192236423685950ed21cbc3b681771bc11db628a91068e8b11d42388de308e637a444e88a710e2226446488d9109e1d4c236844500c202f42d287451bc21ca42c7853709261db457184a508721b6c0f085008e8b119c28a857b0a86151c3a291298d7e1c92892d11b088e2a5430f889911921d4c1729129014a105440382e508da0ffc17782b90142028c00a8019192e4494896c1771985449664b859508e233143a9846d0b3a4492894d11b014a111c54a861f1132232442791290882124a892c4670e5a4494778815d1d4d44a62ca8ef2a2372a5423a911b19f644140bf8167005a37846d3912b1b29446e2238a950c3e2264464880708da44a488d80a918aa44140bf8167005a330c6468c7922570324396511ba23a015488d80a0a253111c54a861f11322324403847108e611b4030911d224635946af83ff05de0ae40508015001a017402d91291aba05ac88b8d20a253169459f8b3b0a2a1cb42bd8d210e8e058c1b68d0f027e449e25c80e8a2470094882511d85ca02fa88dc2b91f2f0ffc1774a9588ea379c1ff9123014a11d46f383ff08da448c88e84711f3a1d4c17284151dea165488d8987152a3e5c04491258a2a444a891c46d1ac6443c464880705de0ae4050801502fe059c7cb872d1d5544861cc911f8c1a0a2a887cd63221e05cc0548ef4a23b11c47ce911b0b3a3e5a88dc4711f3a05ac0be8eab1caa446606491178a42054288ac4471f3a0a5c30f51138af62b84888d0cb0cf9443e3dd8899088e187c6648d63221b0094042510b8882097c24982f32213435c42a51078b3a15ea882c44721c5440e36c86d50afd4406229844f21ff1b6436a8574a1fb06cc1f780a0a1f707c401050df834e437a44fc0850f7e21dc44f870f0c3d43e60128066a1ef05fc69a50f5834e06b474150f383e20ada878c1f1051543be0d3857aa1db1d042bd50eb83e208ba871d0e3010943a62388f9aa1cf1024205836ca1cb0c941918020a1c73fcc30f50e184be081a86fc2dd0141437612a82f2a1b71c2430f50d98f3619643ca50d790ee202a86ac1a70aed434e00790d188d2022a80bc465202d3fa611d8fe8a19f1644249457d90ee227a2bcc57d08b215e2866c45b08c215da865c6570ca2118a82bc6d507d6415a3a6c6d50e99432637e87248f871f0c46387b0a18f0d5c1a981bea18b16842a3484b90961132861c831109d430601890bf810a123485ec7c1104a215a85dc3e5082142e602380850f7a019c840c8b70f69233e84088cea16f1f1485ac8c9113142ce1f2877b082d42c646888ce8dd31b4c1c986e8a15f42bc0424831919220c2857c7c1104a20e2856c83f116e1f1a855c6cf1fd142a67b790a788763d9a852c2470bdd428e07e8495098d428636986e8a09b1b4c826509f86320f540a386cb070203dc13d509d827a07a284dc4b10d3d426609b80e6a12f1b4c1c9904ca12b0fbc333506d8d7a41b2849c38b07ca0c3c20850918d961a9c7f886e110c742044314ff984ca0d3c7fc87f884f7065c1a7827b0fc9423e0be8d24a11b08e4838508b8daa1bdc3a450899176421e466885aa10b41cc0915083863e0e0c3608336a0b31b5c82c4815869e1b8440a908191a222e2838c37f0d9641c23ffc8ad0ffd41fe1c18410a0fb18b4394507b81be14c40a38e14917b22fc45e50799e560a546a450778d7a1c9a83ac12520e71e9c461433b863e0cea838c2690dc21ffc45688c0a0df0c7c1c18336a0db18a4392506b901e22ea0ddc4b901dd06de0db8363037541a61858680a0cf059468e482b8d821c9a3d4c7a910551f6645f87d8a0cb0354090506390d222464568890a0c31b4c35b905906aa1ba282fc6d30d760e2437448af919a1f5a3d6c7ad115e1a1282ed03d0fa9416e40787d6a0b316ec2f7480f919a203a82bc7030e9941563d68815069d1ff641388bf0ff9222e468888aa0a7018c64050518242413e1a78ff90fa9413635a86e89c1f05d4707504b8d320db2824c6c506711f6e0b4815b1c4d1e9e3d387daa08f0c8436a87030d3d0cd618f833486730c7c19c5045827601ea821c88b11a21f52820c20104c940fe44588d10ff140f64688862a0771bdc3a550398c0e29860f882848e5b146c0a84333863e0cca394c72d0d121ca22efc37b06ea29822ecc6bf0e5510662ec868b0bbd105620c835308292c065748b010eb22c0a81bc1a1206b03240a850338d86175a1c8c39104f140c644d902f916e20ca816c3610821132636884c884f722fc40c427784ee0d5413d502b805e0a44042902985da409e3dd88c9100d40961678666a04702143d1c7bd0f4620cc21350218706104a80fc8a710e140762e68426a037173401b8426a033092c1248666a02f181c23150158c02118a809c2ad0c71404641b87f590ee1fd2807c51d0d3d40361609000a017181c804c2ad0c75401e2908462810b01f40425005806e097c21e90038096019a800c07f01213ffe1c684169ffb131434288651ff72334458483b918e20ea7fcc8d110293fde02880909feb231c3e14ff3913e21dc3df487d90fe21f27f8c49509893fbe1f58703073d3fb624380a08be7093c2f94feb899e040c2804fe98b6617927f3c211043a008236ec6cb0db9) (ReplayFast.packedGroup 6 0x31a403581731add01ae237806b1f9706b461ac17302ba348a035c29707fa0b9423c846f08da111c892857b057201ac387861f1132232489f406b882a3f2c61a865900d531a669b816702f23a146348e249e6b06b4778c15d1d6d325e224847b08ee11bc7788f351bde36d464b816f1b2d3cd6897847908de11b479a915f2236441c0d68c9722c705740b78e12a2370ff4236911b035a057475c511ba2361dc43b98ae122c30714525515f88f211bc2368f03220e06b47428c9702c638928aeccfd02e636d28adc47708de35ac0b98efca2af34dc0b38e84a25f11dc2378fb89f4305742a3851b1d653cd62338f349de33bc42244f358a2a151a778c46f1ada11bc757c1731dfd3a9e0d6911899972264464884e95c70ae4177406b952e0adc16e860d03e20a2c8928669035a3fba034c06b000201a2404c363081d1ed617987b5116e2022433c8bf10cd1f060f882308edb1844307869e8893112438487c10eda3e34665870f1f223a9c7c4847f1bbe0294384846715c63cd2753cf9108ce14548ab476d88921db47d187131f29378e3a0912e8edb11c423a87c108921c24233876d0fbe02946f1476d8f8211c4224876d1f3a11c43878fa11de2119c384815d1d4e2b8e28d85a90a8d1fae41287ea8edb1f04233847508921c2428a876d1bce1c3c8ab8dea8edb11cc3e084490e122b8c0d981ad0eda1c3c77a815d1d551db623382e508da1db48ad8ef902ba3aba8adc5150b3e1d042a085750db2127426a84b70f2a103c1a88355226e118c20e85ef05ba19b289bc60b0c121a7a571c4490e121f042398ae30e1e3ea428a913695c71454571913788ce11b416e913695c711cc28a846722ae3eb23e0c4490f822b8c87ac17f1f29358e0d390ec99973e343898f8695c7358c3898d5c8f83112457187c119963e2c2388f9d0e1e3e842d690c50a3643d2874c28b002e0282862c7090a8d332e38487df8a2a43123e0d0e915c63e2c23a85a108a61fa422487090fbe379c6b180a90062332404284410f82209441c8425094a15123efc47308ea168422984490e1211b438787df1bd237ac876874103b615d42a2880b89aa1e523efc4490e1e11cc2d0854d08a61fa4384846d034e02a4665915b004a02141df816702f21efc2a2887710160bbc15c80a1002a05443ef515b9ace43b46b24ae395c643a28acc383081d2b8e5718f8aa2af167c2a34ae388ea2b8a8aac01705152b8e5718db302e633ea874d0e91f153e7e4578f8f08fa3e22457c47308e23e7a42dc8af10b5454e0d09116889311247c55151822203a28a7c52102a545360fb828aa1db169c876514b8e8e15ea8a4c7410cd1451e35a872aa28b097c79b5143883a1a7a8a0c60d227b0aa4530513b83e20a0a89cc1f1045544c61c6840ea22b0e2c20850f59abe059c7534f9388c20a2a79aceed02ba3a92741c04103e244c269ac52102ad31a60d6912a95c72b8c0d6913d22723a0a571cae31a6a44f40b78521206a343a571c17302fe059c0bc8eef1d0644ac71147e9852e0a546b14745904a1f02224c44708ea11cc57187450892379c30f889b116e20cc23a84711bc61fa46d981a11b4e059c67d816b1bc2168428a84670a8602bc2528c69113b1104410c02b08491fa644e88a71042226446487e908ea11c46f1818107fa05dc6f0851502e633ec0ae816f1b4e3654064803f192e05546f583990b2a0f240ea83270222039a224c74508e211240d3819d1d4e02940b38d5e992f1454233859f2259112623884491de2325c66280a302e6357a64bc44908e23bc488a81771f260ff423a847315c62264464880705e63e74891825f1abe3cd4646c46718ab010460ec2a9011511263a2818108ea11cc5718447035a32342248c1d07fa05747558eaf0c3e165444c88c90fd2201c42781d505e6018c2494c1d991a1d1462a90f5183a1454233859d02c644ea646c745035a325c89e815d0146323289fc80705dd44f60b9815d1a4143ce306828b21e60a1a64bc745192e43d4051913982ce34d2224c44922723072437c8c910dd30763a290f502d63bba224c745035a315423a847315c6307422384490c3e3e8a88ec60d0cd1112623385150b3e06b444b88c7089205740b785430fbf12e470844498fbe14540c0846d0892111487a82dd223a0524061913b9c4644b625c8542a23b0e6487bc60d0516007c2314c5580c2447260ec4730edb3bdc0ae8eac8e8b11d46f2847508e62b8c3a2847108da1db40548c1d1996330c0bf80a518a9223e44788bf11a53076239847515c61db40528fa3224635823b6c47508e62b8c3a2847108da43dc04180a3183a1db4665912c983b11c47cd8ef3183a44e60bb8f94983b3bcc1fe847508e62b8c3a290f708da111c2338515183a3eb47d5861f1132232440382ef057244de0508019226b18342314c1d88da145488183fd088e446c3a087431f52307430f88991192201c17782f30572095412f80a11e76003400b805d00b60db4898832d226705bc72b5131855208aa897c5a30af5443e28a857aa1ef0b9423690f707fa443c464880705de0ae4892c0a100aa02fa887c4471132187c8874ccb998a332c66691078a2a1d0488350f788e211cc2368ef91de23bdc87b87411dde446e28a91078b3e15ea571cae3052e379a571c28d051e0a5c79c8fa9152b0b743068a608edb)) (q (ReplayFast.packedGroup 6 0x428a443c6cf1fd11f6e0b087da8bcf1b3c2f345e98d9e17a22f2c6cf0bc9131636884c490ff1b447f846e38d961b8a36fc6cb0dbd1b8636586e0898f1b4426347398d9a1ce239dc6cd0e751cd636687348e6f1b3439b414981020522049c07f01250cae18b832a812b01fc04a408f80fe023a416cf9f08de22ba412c483220d1f4641687d0900720b44014801905a20023eec82d0fb91fb645f87ec8f3f22fc3cf47a5904a1e923fbc8250fed1f3641287cc9033232440c400b9192002a3f9c8c90fe51ebe43f87ae90d721fc435485f90fe217a0f6c8ad03d92216456888690ef233445847cf919a1f3a3d5c8cd0f5521ce46688ca9093233444240c591a20312029c8d100a51f8e46887e2908f21dc46e482390ee208a422c8a711b51e8645b87a0907f22dc41f47f1918e1fc23cec8c70f39210e46388a2903b231c4394685916a1a1240dc8b30d091136423844c903321142264817909211323f8c84308990d3e40e834e8fdf206c1a747ed90320d3a3e9c817069d07b63f781ec8fa31fc40f647cf8fda07b2062c7cf01891ebe3e980c48f571f4406240538f56014a3cfc7af00a5002e3cf800a8f4b1e9400547a18f42002a3cec79d00153fde23d807f1fed429636b90a4a0771b5481d50938ef6424a2efc37f0bbd1d2636a87488ea31b543a8474b8daa1d2a251c41b09451d3e36a874e81a70c940694337863e0cda2f7c6d70bdd17ce36b85f28bd71b5c2f545ed8dae17b22f8c6d70be1170e20e85c2899f1b6426751978efe425a81cc2ab20714656252854290eb229c43a519380360a040aa51918546298209ac36d026a0cb4073518f90621eca8c6c2a3045d462e11586c520dd455e28c9156a1f700f487d5189889e11642a151878e121512454c87711514616151822ca3071cc432650d5890a14542d090d4a303010c117409180a201fc3d987c5107a0194033808f012210c407c83d9047245e28bfc031053e1734811517d8dfa0a228bdc05700b20db28bcd0f900ca0df47fc5177890614542d08576a07f40fc1325175a06218728b9c4a5097e04442d584f88f6f20943db5171897e044427c516f887e123a8b6c60d059e0a127fdc04b21f108d61a786851ff6205a116c235002208b28b5c40f22d30e0c1c680e6a2af145c34f4f9f9f3e11dc23c8fbc986b30d48ab481f869e20b440f51478f2e451c3cc47e191921f828b3c2a9152945968b2816b02ee3a128b2cefb02ba3ac28b0c38b081d4536307914ca2bf0db402e82d5014145763d987bb91921eea8adc41b08c53fbe1908fee9d7b261c4c9875b131d21c643888a71069349e75e8d7502d6349a75ec16702fe3af289fc19d225544be380874ca25b1c4c30f5123895a39da813d02705dd446e16c836c9ac70f8c6b181bc873f0c841f4839ea2070d5c0dc4d1d9a3a05cc0ae81771a493d1616e8fec9a3b3d140bf816b1a393d1669c81671d0d182e34a860b0bde19b26f6c321073d358e1ab840e95c70ff417744498c221a7a035c44900d611bc23d8df091370aa4419c1f1051101ae03580a500d6112423b846f1066069c0ce8eb302ce35aa44cc60d050d20ce224806b113611dc23780a91066226462b816702f2323c8958c7a906720cc5718d6902d605f469191191a212b8e0b3817902fe3d1244ccd63113235ac0b381791d6644ac72e48999bda11b42d08515220e15ec881914b11322b8a6f6cd6f02ce05e475b912b1cc1226644c846d088e1c3c30f9123114237b4406c825101937b65a0889905ca0bbc17982b904aa097c0508d43002a003400b805d00b605441b68fef1a4637b40b1822b065a3442571cd7302ce05e45714d6388da02a41ff8d6318ae334466c817f220e333a6b1c3bf07fe2264236912d2236358c891817f1f65358e6b48d7302d6358c2908d22a25b35ac8918fbaa23711b48838d7322463f2244cc2971131226e23c847708de35c47de81a702fe3ed40b381791135444e24e869e9f4316748964ded856e0b7464bc60d21e122c6458868480d7112423b846f00d6325c7d781771df9325e035844908f611bc64b8fa102ee37b2888c03f019203ba7d0cfa108de06b40ae8fcb82ee3ac27d0c46f02ba05bc0bb8f459d62446472d4f35802e08ba64bc06b089211ec2378efb1b6a325c0d6816b1d09325e224846f00d6325c77d4ebb85ba18348744c9782d605f474291191c4920ce7d7817f1ad5208667e817f1bd91f9e43f87e680d7112423b846f1042119c419806b1dfa05740b78eb31cba146c064803f097205542a480ef18d31b04864406b8b3a01aa571ce6522563aea44dceb92256398a419c5a900d5208617280bb08de456c6348fcb02e605740b78d2322563442035c44908f611dc2378c9700d6119c4108def1b6a14540ae816f0a8e150c6d48d970d7e032439286fd02a92086035846708ee11bc4108efd02ba05bc7d08eb31cba146c064854302aa1afc864482180d60b9420a846f10423c041fe883291330a341478a951e8920ce23784791f8e1454233846d1e6a15ec88886590cba263423148218a2a01ac23382e5082a11bc2368447052e446c1fe912f0c3e226444d88c9116e201c4198ae3035a05742a184a5014620846474ae385ca2b8c888c57b01420064889911122c144be23390c4a23711bc77f4821887a2082035c47b08de456c8ae846f0a2a) (q (ReplayFast.packedGroup 6 0x20c47fa91c51c764bf481a88ad1d2a3d6c040850b02d21fc46a485f725f14bf60c081a71b96023c000853108494bee0258430a5f311a47ac52f7a18610923fec3770ff94bd682f822a8c7f1a9436e46378c6e115431f45f38caa17ca440c7dd1101092601090e504920db23fec2690ffa1012979c0f703920492978c6f90df6118a977c1d7013606f2976c3db0e6d4bae21d848ca5d3119c2a152e7888222d2972c60d23214b8e35486e0a5c30f7c6f652df8dda1cda96ec77107de196481d52db8d4e048496cd0730dbd4b5e36086fd1bda0d4c1f3903906694b5606e81208c2b108c30a87f0a5a7111c428848ea5a311d4247929b20014b3e300863aa4ff1bdc3a6524380fe063c287927f011d40763de87bb205e40749218426a59b1454965c48308c54b26017829f01094b1e2c1848aa58b213c45852c3907e22c2960c2a303e2118428d851914c20a241658deca57f0abc04552bd8b1e122a904c4a324114aee2d49292a57320ec8408508a56f150c2a585030e124ad63f888970c3d4336866857507e21d2a921c04b0f6620f4032806708660df492152b3a1023ff2284c04b0a0a1422408c7ff1021498e93190348ff709943fd85d0a563012c01587b3109e01940e7848ca55f118431c48498a36150a3fdc8490ff54ab62308542a557167c8d452a9807e022a913c027244d4a9e25884b724154a963e9848ca54704fc097836ca353120c8d452a1a3421ec2904c63f0c721be4904529f8e4216b42a384610c694a768d0884ca5371f3442b52998fe2213294bc84d1fea3fa294ac59109191fde3fb88a08fa71edc42b47ab80161eac3e952938e42150241fc83f10a14a4642a848ea51f18747f9cff301094a3685e8084a517142c40c51b9834e46e2016c02d01094a261768093250f3fd44025285802a01ea941c52103794a0615481f114c2008404d824d0212017a93fc7cd109549be362926ea3f318348fc527d818e0db293dc00900cd49de21e802b24ed49e637e8dec902f0a4c2fb881724b9082e808820aa36b46d42135277a00a17348bc52618a3e498240bc57d102d49d601b85cd085549ce0f89206a2a3014423d808e9ffb00ac212915100c914262848507005610f4218806501f23ff28a8c4a522a13ff62128427086210cc25585b31ff949c682f84fa9f4314547d0526f844a0cd2936c2c101254036240900ca4d70dd436f5265806a012c21e9264a4d3129421243eb8e060fac3a55267808e00d4932d227231e4712931c3e902a9471601a91c4a4c31844231525f854a022a92ec5cd2459496e2ce8540a4b3119431c4141822201ea098c14102620db292bc515202d495623e87f0a4a70e1c19b51e3883e262288dc1f123c506ce16a911a836306c40d9836ca4a303240aa524f84320082926c5a90a8110d6219843508ee1312925c05b00ba0db2289c5110a264926257924790be1a12922c4950b6612bc2e8888510b9490e11d903f110d219624a84c5095e421c4325241a26e401a91fc11b103e21b291ec181011d48ee09d88daa08b00ec8225239807a01ec13780baa46f11fc0c5808ea46b0324919c03b246312e409d80e8a45f132c251522d8bee18728c6c1f1231948ae3009006a453011c0325227822e0192912c60d200d488e14282892443090c1f382e2a43b11a490e521f88d20ad4020808aa43b0ab4045521b8522021290cc1f70b85485e9068ff6a42b11fc0c780928427032407382130041484e07386c701d1484625c80eaa41f16b42a3520d8f8a1eec042520b8c0a4826301869ea3ef11948fb520781ce03a4902c6c70669480e362833aa40307dc2ed51ff845608bc2ea8336a3fb19d4390863aa3f710cc15c85e10ccd03c60788206a3f30b7414551f78c7218f48fac7210cfd47ce02180e8a3e314941ce8154a3df095403351ed854e18e28e4c47f239147ae00d822ea39b0a4412f91cd1ff546068c08336a3d33fd48d78ff6a3cf10cc856d0ad1fed47968dd806481e30c9c075c0f1001e03aa8f1c2ab045d478628c851b1bd9477e30382a70509474623285d50ba647428eec71b0d3d476e291869ea3b30b7481c51d78b6608ec2f286af23ab223442485d0a2b71c8c38d915722b61a7a8e9c19d206947468ab85470a861c6c84d51bd8c020ac48de51cf852240148e6d15d2219472e4189081236746cc88651c9831e023a8e3c2ab0c71471625684248ea31e6c3cc86f70ea1470e1f587030ea1206e2e8888510354706227845b0c7146fe44887eea37b19c431c51078902441a8ddd18f084946e6242857aa36f0b3481c51b5907620ba8d9c031087a3fec8d8c201084d46be15c9038a35b0f9c6f651ab807e03ba8d4c7410ae9469e382839ea34b0db48d1c105021200828d0cff5011d467e2d58546a33b0d8413a48cd8b8e23328cdc2a522d9401e2419006a3330ae48005179a31e109a8b7c43d0849452e3d38124a20f011c80650ed90ee2232851c5e1097e10da84fc5051095408e29088ac9fe3064440f4feb895a10aa09ac04302693fa6023808e9f3f0a6488648dd808e400246dc0c901d123460428001200123360f687ee91970b047fb48c98bee0b0432648c7808e1ee47fa9000917f07b440d48b7804a45e2305c6910c1522d6018902291671b647f548b188de45ba457c1c3213d22b624190ec914f120c8a548a38da2) (ReplayFast.packedGroup 6 0x4d140168073044e146c28a845d267a06fc1b58109020a4c8c13e8020a68b01cc28d851508c2469c1448287064607dc16d81bf06d64d12016c51b00e61184008802d234e0a22043cd490b9a361a016c02d010e01cc28a851b00224d1c0df836b06be11848d3911f0cbe48649a2d157044f1c7c25b8544805b1454039851b00224d1c0df836b06be4a7c8ab85bb08b217141468461268a199c15c82cf044e1c841568545094a008c523802c844f089c20c5345844e4d12043c51500e6146c0089347037e0dac1af846108b2021c113929f22ae16ec33193458cde106294fc71f0d861512043c46108a611649a28669253e0b3c043534787da0fa488f53458ce619bc0435343896e455a9a0c54f10fd4cfe8588878810f021c15b803d01714cf61b283ed26454cee23a8092948f00ec01f80b8812b014423d809480e701cc2a284b7148d4ce623a848ea66f430c2475335806a1092998c48f006a4bda996c4411cbd4c8623084530cde18d2523c07303d2146c28c92e1081a10242058453148e19bc96782ad05562e7499182d705724c82935c6a924d54c8605c866f173a114c967828d08c218d42e285450a3609d42ed869b0b7612e499084a5265a134c8568023005b10ac41788391fea1d14042802d1fee3582996c4ff08724c7c995cd1502c634a298fc031215e1092948c46f091d2e76230845914a71b5c36a8662948f01cc2a281e9081a1024205846108b2291c98f877b0cda0ae425c81e90a36146497083f32652294c5ce5289805241e6023806694a714542308a53251202bc948828d051207c414e9078a5234a441778e4902c2355a948c807100a1eec7fa802d1fee48547cd402d9a0200b46ce52898a2a294c23084530172315420c921922ae2c9c6048be918822d9c12f8297031e11fc9444b9d8a3611847668b9d1d423ad46d69157052e11d40fb921905de0a2440292911fea02bc800804719214a4614685c501720adc8bd803d043e01ec21c9331252222d469153298a364cca98fc1e9148e4c84039851b0a324b84204840b08c211643c886670daa0b5c994931f05124cac44d932d0b86455c192831f265e4cce5cd816317014cbe02180e6a65b07a4990846108b2199c15c840b08121e4436a931f26560a342a285c5044e0894996836d265e031c073532f8a8a129427f8439265e000445a933308514cbe0f4840d265d4cce4178ff51ac23fdc68053319d4222d40b18d0ca65f10e40f483f3265e37649688f6ea65f146c9488eb500d60bbc4028ff52002058c6cb532d8d3640ca995c7910daa07a420682b7015e021c230932b22ae10642e1532b88ba0d7c02f90e4a5230bbc03590d725214ca699087910daa146c28c92e1081a145c28a846108ba133c1af810d020e455c0fb82890b8600841138087056d4c8623084590eee1e2c3314a4780e615140f4851b0a324b8436b93232642135436b81e907e6102c206851b0a324b84039846108124c8c98f8289051a1b5c99193210caa0ae42a284e909720cdc5234a5382c639da523c51b0a2a294c5238ea11d524c9617792871fed291e99290a905de201452393279fea3fda523cf9b031e291a992cacd028e2932529cd9d02c636b2523ca53147a0eb45235323a23e45341919156a643197c32a879080e707a428d851925c2118422c853b0e3e1e043b987850cc619a415c807309f54c7e22e801b002e00440878248a4fb010c07580e9063e49f2856d17b00f501ce36b85e10a2e146c28a846108ba12fc267835f021a041c8ab81f705120084459828d0046021c0398439215a4c7c3dc8084a63f3fd498f8e011fee3e6a98fc83b1fea4c7c6f28477085d4c7e23f88dd242a3242856cd7f1a02358423f90ad085d4c7628c851b08b20b740568ebb234e02948794ebb83d24b8475d5315887e3cda97cc5f708e61fc28d0d1a10f71000e0018f42a4630a6430f5105830215da001c0031c7644140be8f4ca30f3cdc456d3050876185642788312389000e98d918700064be47a94003800644147a6400388a62f9c5f19315115a1414427884d10a21eec7fa908102ee3b640018d49006202140b48e95206a48c40ce8cab2612372a001c83110de11a401f8f59000614dc252813701d203240b58e94800714d421280030c294be698d92f8a60f14142388818a5f344147a692f91db24c1c0af8e94a60f44147a692f91db24c544278831238a38ec4268ff51d4e372c98e9306a5f34c544268ff5115a4be40c081a71b96023c98ec0511e6d4c6e21d8f36a6333d0c8c3c46f1e6d44167a191050882461c655510588ce35242328f591e860a8488253178f7a1eec817884f084a123425285810a89461e23391871a91152e02884328a8b1514229854aa62b22b4246531388aa0a2a988c7310ac14c3e0288430a61b0ab4985c607051142f685e8490a613009402388dd011e43e403283d901ee0b9c11c88b6a60f023c91b818122323d4a982c43b25294c0e0b98ed8a463032401d817f24623d32980c7bf0f960214000808ea30f05e40b38e3b246a3a52882c031010a1eec42787bd205e114c2128493091e12942c0918722094bfe00d8288a5f34be47a6846708ca3d0c6a48f59091a00c442787bb25fb0a8404252f988a605ac74a90351c7647148178851091a3d0a456c4530b0616442c78f531db23d74247884f109a)))) (q (q (ReplayFast.packedGroup 6 0x50762c78490a32b46549b3541b88ea01fc18e831b008e1104015848f0f4a215a870c31b062e4382a0cc04b17f1185630a9294a82f11bc21f9362a4bb0a4c92e525b8a2a496aa0ac2c12055504e9c2836ca823007c142540f8876406aa06d15d00d1502e03283d9047203dc45b540988ca150aa03c0e10041501629c8462a58f11c496352598c0e49629f7c47127dd500e0239236a287106c8a1540188ce4aa401f80c90a36444407485490d820e1c15483348b6b15842da9249892a1bc49244ffd81923ff29ffc2b50c794ff6222848ca7f700a49fcc25f271111de28284770fe14fde2b5874ca06f148481b53f58c0e0a1294bc475252e4a528d3c467109105360a691a68417082c21353f384be4e2a9f8d1c502414fbe2c5848ca61f10f498753ed88ea4a529f5c47f011d495628292548cd7120c2f546658cd6116c33253e98192053a9f3c4cd0aed197632e866108c54b9616792e4a7cb154409340e58d8e039492953e386fe1b7a9f0c38107294f7e25c8336a7bb042c0df53db81f204829ecc38327af1b0419a53d584de08ba9e9c3ef0e9d4f463ac93cf8dda1ce29e6c87d0b314e462409390a7974a6c90a53c98e364dfa37ac6f50e714f1e026804f0fd94f161f18412a7870e2419b53c187121aec19a53bf88f647ea226d02f089942ee1c7877721754ef612782e2a7771d0c0d4857aa7731adc37453b7a20a21329dac093250e0bba9d9d10905dd4ec61ff87110ed14ebe2c0857aa75b0bb41bb82eea7570a3c571521b805e486a9d4c28d15294e9e1479368a74b0ae48a053a3a20e0b049d043af88fe0eba9d0d28705d94e7e34f9137083a4b329cec59109214e6e22f866ca7331f4c2495389809610fc9c488b0a72f0e1c1995391a72240029cac45f00414a6694c848aa7274a840324f35801a3cd29c8c7cb115219329c7c47926c54e3601e918c8b7716ec2f5538b88ea011c24793898fa6019a9c3c43f11621f4c7fd5385819a066c0a85383870a0cca9c0c4831bc507be13581ef04554dfe2ea85d30d3d4df62c1937b88e21242958c46f25614abe22992aea6f30dd419552bd88e6471486192bca6ef0c641ea881ea6eb08ec9b9c5b30bcd4dc60c48fe8a6df11cc248510588f644129b6c7bd21021ee441d804b08f201948b8843090670aac419481b8bee17fc40d536b91a61ce28fdc0511fea20ec8fd9000a6d30ff41795367806210929b2c5b30bf643b4855510590763fd4028930f011e12fc88250f9808e4c2410090f88c4b119423086250a914d8e0258432a6c30a64042535f888e0a7c30e4871884a21c429b52938a2a167c949535d8a2a4aee23292baa5ab0dcc96a412781fa21fa08fc1270682047a9adc6ed0e694c8e2379322a6b33f049abc43b1f4544561869114a6ab110402384750f721ef47fa90812002023c0338bf901ee0f6411c837d20a14d4e0238475254b4a940325351916613da9a7c04b087a01929a6c47908614d1600d801101d91f063e082b6a67b0c4c20a5329892a12ba408c81106554c761c68412a1f71104246506b88e6123a558d06b06552a4e2d592e895170c1c20a4a8988f64c3a32ac47509190ebe0c78fe8872b1a9c36f43918ad60fc43a7427d9b961734703422787760f041d78ab0820304041d283ab151506ee02392a100cd04b618f83250375040654483b7152501ce9a28072805b00b498e871f04fa089c99483910a760e5428b851b0a2a116409680b905ba0284080865484fb146c28a91a7267a09f416e934c825b04cc096806d01a643ea113d31d0e3e4ca41c88721005a0adc113934b827a02e2999cc2f08763062994c51b08c21164167867304fa14667f78668872302bc98e853b072a145c28c851b0a2a0e446f683630cab133c9994391a63a1c7c1c88395005a09f416b934b0dae197c32a93290f314d2e98e871f08a60e5462a8721015e14ec1c884612696455c20c9218a69b03fc0df5179805645e45fc534b8db24cce22184f6a63b00b40f083950a8a146c28c931d21b212dc13e5329825e439a990cde5031e3aa2401c803112947967f7866ca35745ec01043918d1e0c84191846105121a6c9a3839097f311040158064945700c404243918d1e0c8413e82cf06ba00b4515813d07212c2623a900094570c7c28d8a2b0f82010c9994a2ba64214541af851b06b61a3c190827d05ba06fc167802d027a28ac5848bdb88822c92584c51b005a0c8c230832105121a3c13e82cf264204f422e8b09008a439415b803f26652c26016832308c20c84144868f04fa0b3c990851506be146c1ad82dd037e0ae40888a2b16122f6c25282b726660c7c19291aa872b00b409b839497b700ac8f24b09a5a22c22515cc3116322d846138b9117b62fe412f818f0b9a28aa1cac6d30dca00b41ca851b08c2116409784ed2652455c9a4914d1fde19a43bf8544a6930b5c16d836ca68f175c15585daa6431c8499053458532042287dc45d21f54c8e3dd884f091d4c767f792e10f294b6633792cea53f4b640924ebb84be3202140c3290419041e083802084fb09f4991402d8a32146c22c802d05ba09f498e8ebb0e424c848d3929f264509f623084590dae1b54336422785ba146c2308285050e005c8d38fec82130a5414d8f2c80e70a5c1478d4a805b01cc28d851508ba00b49a2810907d20a048d181be8213) (ReplayFast.packedGroup 6 0x51d62e68f2aa707035410d93828283028c0a0547388e611bc7d45471a7de3f6aa37c06b091d51b6321856087ef0c7c191868f0d36175c1184129807604a406380e8831b0fdc0c680db03a905060a08d86a8d709c4135836c87930ffc38783c8a8d317dc5b15467865a4cba571c29715c505066ab91f5028235246b09465a03611bc817946390a20d128f7c021018e06ca0a5c129018e043a0a0c1411a75041608291ee82833584237834510aa050414b814a9c1f00d4213414b8572435c57141419ac211bc1a2884f216a00f402a8141029644947f68d8900f217dca31861f0e1205dc7078d76829701e46b0846f068a213c01e814b28c70a340f88a61045608bc3079424829742d40f894630bea0a2c0ae81771a5235dc0b7814b24663452a31c61f0e2605746bb8a4d9a5205bc91a8d14828335842378345109a01548fa8141224a3fb422d84850cf636246bf899f149a4be42ac8af503e2470c1454141830205042c58d7f035a0574694414188de0d1414b803d00aa215c3f5885521ae0ff49b481d504aa0502969d01b006e1734149902f25a645d2a30c5f722e9517e2b88794a86b00f41389434a8bb006c115545987de0f843ca51f5a8b247d4518512d852e44b2a2cc0a328b1516e8908148a8b347d46b6545788763582a2ac43b1829514e2bf84dd0af54ad62fb92b4a89712e4a00544388ce022a16fc2e105be04c2a20c0810a164e749d7d2f9109922962fb884f114a4dbc326872f275d50d6196822a8abf0614287855ea6871cc4576528d8a36054a928c5a923d92d8e0408b62a49f1484a2552438b9a0a4c30e51f5888210ec66380a31ac147be1f4814b037147b62a393430a8947ae28d92509d0f015401e90e49c1f1164227854909c6151a3edc7db1c1e05b40bd8e869c1f1f6c7078e14a3b708a492751d3801e47aa8cfc04523de3cd2870c17302fe3bea7e9c45308c218ea78bc19d02a5189623286370c4a18f2610c43b1f29300e7a684ad1c752f860188bd9a51a123a5e8c60723d92eee239846f1ded2ea62b5857109f52e862c1858f1e2d2e5e784817b1c552e2e21d8ef29713119431a84610a812e1e227943496e311e497d4b6f96fe4fba5b6c47116c7143c3f84b1d84aa01a2518ccd313df10f47c547a1864a0c840aa43478b1616547e9433d8f420cf45b143458876123a1a1cb0b21c22e2a19ec053051a00c404287bf0fea0d1c1a18b89067a43841558bd88687014c1468031010a1efc411834506861c843848319062e05cc5d083c902f20ffc5e8913f170d1e7e21d9290868751040188053051a02141a284650fbe059c1a18b9708e24c5c054844116150d1e0298345068e0a9c5b8434780a60a9c5d44345868a5104610805305562c7402982ab187205ec1468031010a1eec42787bf0fea02a4591844121c24b1c5b7903717c10d16a218c0280a7014c92143438a36467a19ec0a9162d06560f88b8c80a730a4a2081c116da1714a2187a1068e0cf418e834506860c6c18b803100fa300c5d8844108760a5404287b90f3a1e7c02987e50faa04940ca8167173106560e08145033a065451889ef0d8a04dc92945258a4a476a5d8c031084e20e43a28b7d852a02125b6d44328a62db45b8846500622df414a80850f7e208c8e98ba1852a0c6418b87090e420f240b383ff17412e3614491ad05092df6a21945316da2df428d819d02a200742328607202e18f424391f496e32dc40b38b8c96e3051428d817916e12db65b68b8982e62ec25b6cb6d02e6059c5c44b6d977605cc0bc8b6c9777510c5d480311d4e0a5404287bb109e05cc5dd8471091e10ec5d54ba982e62ea29bdc58b26f530860bf8c20a8a705fc61c54518f762e4a5efd0c309252c7658e816917160a4490d87bf0fea43840548b0a963b2f7c148921b0f7e1fd487080a91639474e303863c976f114c230863c9727213c9be4b7da55e49645c9817f16f92dc65c691d316e12e4e0bf8bb696fb05e40b38b7d23a62e4a5dbc173176d47ce09b91f2a887510c921544f8026007c115544d890a0282a25c0c902ad51263628334a88f1a2434a85daa88b1b64085836ca88702b4a20c173177948063038289106648028c1c47d230550fe018843b16fe4a42a1ec4272877430c96352438f422d8a105c0370415234623f92428427010c109422788ea2342080c22702014c162379304a2f311048bc52db87024b6a870c02921c14c3e23d930ea777169c9dd54398d4a1b82016c5ad00594bbe1f692ee818b0c7406247af863a1eba3e8c31b0fa107b618d81ec8f9f0c6c3e74feb806a3faa0f7c03d03dd4f461e993d08a9711ec2a546f587ae1bd29bcc6a926f14b8e1ba92e2a45f14749174fa188ce3e82811c1a1204545d68ba8426a1fb121487e543788ce4aa2419c607106548663079218a86b116c31d542396fe123a8c0d18104592dfe86184268f43508c6098167006201fc18e831b00a211ec3ce87a10f721f1c0bc80851fee023c5bf829b057206048959039171550ce28d8546a8631c242a4542f8b56150aa11d423187150b61f082e2a857181c31d54298b0a4c42a13c19f27d20f7c0f454258d8a175aa11cc29182611d4018807f063a0c6c028843b0f3a20bc42684250a62123291cc13b247148ee01d923aa84300ec09988daa12b425433153d5807a4f52a0fc5a10a85)) (q (ReplayFast.packedGroup 6 0x82c74d8f429d0b05dc7d84e819d0205bc73084b928023bc2740c1771f6527ce4f98fc119a63a041058ed29d0327cc6698fc11d0238947d08efb1d4e3a14285808100d60a5c38992b522ce3c0a740ce8102fa3bea740cc8d00563b4c80d85cd0526097c41b87f50652083a509d49d084d27ce6698fc1041612147408f751d2206b42908ea71c6a045c0b88f3f0b3a469c2bb84d309ae27cc0e28a129eeb3a046468e9b1d4e3f2a74dcc8d1d353b9641d85090fe13a6e7d881711cbd3a060af8cd31f823a047d84e978bee11e43f84e8d8bee11e440c4e8184163e846468e811c69082e015901b0b9a0a4c12f883904161edc93d4e81822e3a0441c87b700d2097c7a14e81a0363d0a73fc86b024d388e14b8713256932561f2874e975f12cca4c4049828247d4a458049273e2ebc5e5c4731f052ebe0248baf273e32540158bcb1c464e9c7758ed10bee524a711ce231da24cdc80d4e23992a388c247884f1062406c44e8f2f1e4e12b4a208e311d4e3a32711c48f0a2a32544278851216a20c4840901b113a3cbc25285f7211238c408b94191e452f2e0248baf273e32540208bcb1c463b9477585f71cfe3b8c2c1848b109e21344288831260e2d8c84091c5000e3a047fe8e209cff0104247884f109a42d44188b63113a3a042528e969c4701245d7939f1796010464a802b091e213c4268851191a20c4840889d084e12942e28e9b1c463dd4a1880c901d2044473f543182ee39127bac5f702ee3dd45b18e9e9d3705dc7bd4e9788ce146c0458e970a912f2e6468e9b1dd63b8c247884f109a20c4a3e91c517953a6e64a848f0056213c41884270b8a3e0c711884d005650c475390eb04aa4e247b1947d1d3550c601594671c81325664a8cbf08e617dca3a8cb927de21345b18c8b27de213c41890b5286205dc65b5431a036328402084670a36512c63b808b266a0a3425294310c3d51d6a3a8cb70bee526c6468ca0a93700dca49c5cd053a45d2a3ac4730b22122c427884d106251f48e28c8b1d4e31da9d3c02b28ea2dbc7be503f910e08ec08d903ea73f2ebc0249167273e11bc7b3539f891e213c418901b1e55475e38c871f273d388e0b88f76979738847538e80975f01247c0470b8fa643ea178c54109aa1e4211ac04b08de00ac427884d10a220c441d9081113a109c9b191d700cd012602493a725a60bc476c4119a38a38aa024d49305e24e9c02488b120d6459c77b4049909e42d4418804922ce04642fb8235225a3bba11ac02b293504665dd8bca809300ac4278831084e171c2e585c5113a2144840885521ae42d40359167179617dca568baf17560a5c30f82a921d61c2ca1b82551c4601a403382f305da12a408c811300920f3c11a54ad8056213c418949b884e1714a334bcb8056213c41884270b8e172c44e884d107642d45e78bcb1dee386c9c492fb26c60a5c30f8495110e1c2c8765499819648ba9d3c2f11e310d0e2e2949885e3524c1788343274e05dc9698f4c933f110c33d899ea92b21fc8318886a74f4e9c8678fd4a74f215486b8f5921b7097c9d34343868651ba844d437292a3a5e14690da8687524c4278831113a129474b92d305e205bc1a18e332802057474743438056213c41884270b8e227435784a510a24204426883b0fe642d4969852708de422497d94190bee1b449948495022a21644328b631c7650dca00828d0686187c38587ac9d2f0bc4a49946f0056213c42887f31062420444e84a529363a5c12f806900ce04440048e77286e0a340784e979c7a50040ae8e96a9372144840811700d2097c7ac548998aa06cc22a913ca6d30a5c9b442f185e251ba0f9c1f30b850bc617894930056526aa33d49927114226237804b28cd386e025948885e3524c8b38e1b05e241ac8678fd885e300ac1784e1b9c3641ac7f14e1ba92600ac4278831084e171444e86af094a21448408527295a386c3a984030b2a19f420a8ae115b613bc26c84f115d22b7c50883810dc242249944e1b855250dc70d54ad822e39fea4c80689c3739fc0ae85a9234e386aa55c4cb235152a638f8540a94f11bc025936300ce529612d91d4a927524c64d547d810251f2a49d49319d24b4c0b78c75294a05dc65354a5a5a612e4a00815d1911527e20187310ed1491e24a92472651524ea499167293e41ac67554a3852e1c4ca50c5f70c3d527e42a90d7109e42d414b936915c6095415c94970c3a52762e290eaa937213c41884270b8a215486b829726d2526612a90eb80820aa487554978bea44f2a4ac4670a91524e8b38cef292600d464182a9286e05dc66e5493a0d60bc642a90d7109e20c402084270b8a0ff415481f1045e095417894918572523e89e845518a9523606b879ca3ab16cc8ea85e4a917050405f548988de00ac427884d10a220c441d9081113a109c9b192fb00ce1abc11d849526c9521e9698d48a90b22444604b6d81022db2a41c5c70b9600ac458846f2712213c42690b51062206441d861f113a125c377936310ee22344435481911651fe45c86e0810f213c4188087084d519e01588b12712213c426885104b620c441d9081084a109c9b192fb244e1abc855932910bf217c449414181460502a2dc01b0182516a09cc13928cd05060a08d6ca8fb142c97c547b906e51e62be8622a8ef173476c54618b9a5182066c0cd0041) (q (ReplayFast.packedGroup 6 0x1a1221ac31b117d07b6024843d263e00c402580651076042403e8e63288212a408981ed0f9e21a444685e508694d7e11e81eca24b4d7c72f4c97992e01242ff8299224a04249d351e5826e16ac2a281e927b203aa78bc51b1e2d325e2ff804900624d84a3387b91076516c0219029026e121c14c912502120b743068c9700d628c47c5804b23c951a606384cea8cf44940848cd2a24f04dc89351e5a63e10cc25285e111b64792a2dc1091cbe05e40244ffb887a3feaa20d48d00c94ea672f81611d694e9e5188f3911694d7e0b68efe953b0adc54e5125815240a608490291dfd429e18f80eca05305cc0244f398b9a3d0a610c16d1cbd17fe0848fc08a1b17fc28687f085bf06b41cf410985be429c0844bcb8d7a177216fc109088210ec16f80a9198d2e2e8149360952b11cc8fa42df85be0424452c43b0882331a16fc04900622a549b087bb109e1ef481787bf0afa0a64084843b17160b7c79b85cd24ea188c9af84a50e1212449ce85810a8a308216fc43b00624d843dd884f17164dec7cd84851832305402a87bf21ae0a6421c8083007a2f2c89282b9114a0bb423982551f4a0b7c03d48a5909e10ec248939d0b2a30847d38515104a22947d24bcb835a056c7544a95a6ae042602481091f022a541508bcb17c12a568bf8a951e71472e2398be0846b213c42891cb04694a46237901c9e7300c404287bb109e4a447b34109809204240188f388213012408493a9274e33a2a18c61105094ea602493a928e600c45becb7d091d4ea6024810919d24ea432081f90062021498f87b90f7a20ec840902f084e1abca538fa2a74f3d648e78fa2a73f0e0c1b64109815201240848ee702b605b40ba8ea11c9248d47bb4a95851a2a547954fab8b8a22d2084c0490062042479cd3610f76213ca374109809200c40848f391f523e765be906a9e7301240188de3a5222df642787bb16f904260248031273e042477a8eab1bc6213c3dd921b010a4ea479c4de3890e4fbc7ce81ad0a42378c7d593238b2a124a084c4870092020c9cf82dd224a00c49918ecd035a042404287bb109e51c478c5323809200c4991539f80923e8c01893232522213c0ad87bb24363b6a991ca95051a4c4e9918084914f11f45b1420b8b42145445340498092029410552b58afa48b2934c82f24d149ee24281a70141082e1058d6ca3eb17dc3255175894a2272890c32d01d5082e02480a50415437e36c86d50af13bc614b87130c45082ea2b820b1aad386e2c78492933f21b43ee93f0841745d470d8045001a0054778820b091e213c4288831210222745fc84a50222267c6ae91c501d2343a4cfc0491de2082c6c38e1b008a123c428908117f200ac03382632242437c4cf51219ac2123c4278831113a2144840884d1076070497d912124f5386e70d917588de358270dcef10092082c6c392d3091e213c85a8831113a129470d91750bee44b46bb5175906235ec6a691c51a3204dc02188db02d634b24cfc02b091e213c41888512102213441d80610382012c9c492fb0866506413184c322ea17dc6bb899f08ed45d601584271af6410e443904327e1386e70d848f109e20c444e92d321be129441887e11aba35048e2850505ba343c7f681d7008606040ce80e928b6348286fc6410056123c4278831084e2144840884d10760704025938925f610cca0c82630986221c44987a721bd386e2478e1b22ea36244278831109a35746af91c528fa343c81b8d20a2eb123c4278831113a2144840884d107600ac0e0938925f6506493d8263224303e443687dd21bf4fc46bb4e1ba1be35fa16cc04b2241082e77880491b0e0b6403592d31a9200ac24788512102213c41884270b8a213400a9111002e467c8ba820b051a386a8bac28d091e213c418889d094a215445490b5222216ac70d91751abe359424281a70a2a17dc2bd861f0e5e1c2432685411fde0ae49895175891e213441d92fb097e43546bf4e1ba222190470d5121805647d40334e1b8056123c4278831084e2d345a48d611a52386c040948285b3521c035848f10aa2134454917522424ad415c85ab169e2d2c6c4820b0bee460c16c82d5033a146c9c28d8b2546439c0f452b5a2ea123c4278831113a129442685ab041606748c480a0a24345d4247884f1062227425287e105ba448242fd32910be221a890cfed030206740eb91211a2a34a402180e90a1e516a890cd290a1e030c0a481f122414a0625f844309f149ee97d941901f221fa8bac48f109a20ec8ba8d7ea3eb4bec219941901f252528bad0d5097e4bec6b0481b8bfa206a86fc48521bd44460ce872c9de33bc462d508981ca0cdc36085449f970f842084f758da613fa778c0a900913a9e01a8d14841734a4a348d8882834f5c0754049a3ea0504024948b04163dba74dc4270c4340c4310420b84163bfa740c5f724a930961ff8f0493e71c242a2420b99a63a041058e9b13e630940bb8f3e984b512c0ae8e9093e73a6c01f8cd3005627cc3d98831084a12946468177184a308c0ae8eb101924444074832d025652224f9ccd313e63a0474d802b191a3a9c7788f75022205dc01f8c2518463ac406491f118aa484c8a1845308aa4a0481a4f7580ca012c0bb8f869de30ff414b802b02ee459c7da85f708fa45d45b185c5100a43748754ea782ee3eba74dccd31d02) (ReplayFast.packedGroup 6 0x4d42e285d50ba6109c417902f1fea214416588bf19a50b2e23a88dd164e4c44a3a4135a0720b2c1648833064207c4021823317a24abc31b92d708ca03249c28c3d0269311e180903896cf2d9c0b98db896cf310c029903905960b245b38b6502ce05fc6d68dfb0192146c9c2813480a7310c14d8dcb00a632ac14d8173016a3b62029c29b1e860a6c0018be7051a014c23a9309106205cc0b3817f1db23a547a6912b0a3607748ca4c4385363eac6218c471c0e3d6497280430b7a3f8c6748481008e4c240b3817f10623b347ea912b1ffa060495054678086519aa2dc47f1d2d515606480e6a7cb17145e85209a55e48225efcbdf084d4e7e2328bd0a623181c23291570c761c6c34f9143096a405c2a1846d25fb16042464e098ce241ac70452e78572095418a51ab975e1a7a812c4810a1e063c98845bd854609bc01e901d18a207c411594350d8a175c349841d0d2a16f45c6828501920b2c8d54df59fea37d27d5c17305423eac1509024a56b152c54491511fee08fc855906327c9472e1f286689f573eac109519f90624bf2853c325214d3eae7d58c50a31b140c81a5025881a51dc45a501d863e0c8c1154df5a25606048a84c978c1a4092616d2e51e35308607c8864916f0c7c9cf42df859e447a109c2df19a60b7c20680311dfe45fc7a182a1116a02142e287bd210222dc6f882a303e20b348cf919105064ad422f861107d230840f882a3008646341198021042637b245bc031010a45fc6148c2d05ca22dc80e8f8a85bf0b7c64b82a10062144c9728cea992f0b7c8bf8caa96ef168c8d442df992e0a845bb8031010a1eec42787bd21024b9c2e291cb081a4b9415181f123223c6c141861127de51547ee8df505be4ad264bc2a116ee472c15c8c9725ca0b346fa4b778062021417291cb16ee45fc79b511d8e824472a2ac0850f76213c3dc8ff508ea4a449c6cfe90392195288ec2cf22394ad68c8845b05460b348cf80a0a3e742c439c4ff3871e104a206c0ad081928c64528a309e7351546154b1986420c8c1454af182fe059c7584a9588862bc24f7cc0d087a2c6244fc0c923e51a1654a88a910aa41aa30dc4272062186a245c5890915185e676843d1f4d103634292e50c2e3ce4150840d1f8a3fcca2d46178c2e10ec22080b5198d1a1605a868519a61a144f786168d0b185c21d8fa5054200c434285c50c2e110444f82a1081a00c46288ced010a1efc2be8cf38e1e528244fc40d0c2e0a8444f8031256a3d6c2e680b519e6021438794790f7d4ad61508031256a173434252b5a172185a44fc441087a3e3c22080310bee227c2e68ff30c39227e2fb889f1e91494e95a87bea29b1b1492950b9a6363d0a628c26f2719185e150861700623f940bc8c509fcb05e46ce4df5a29a37d2628d40b1cbd313e5938b2506d9185e30b840d0542521c97288b503f20b9401890b91fca313c62888b7016a33b285cc5c50e1e010c0f882a3006208bc9ea8255291642e4675548b8062502ca5088a10e8a44346695487a90e185aa44d2e51c11521e021817f02ce37eca338dac8c3717dc30d548382fe39a29c9c1791cbd4e3e0bc8e7a9d2f011c9c94617a71e185c74b547582fe336aa39c5050a6d185e018807d08ea45fc001940b2672213c4268831084e109430b84a50fe2140c296942f1e994ebe9d7906aa1f320c44268851084e3fd484090f8a6131ecc3e293089cdf05e40bf8e6ea8e3112c29b4141826e12e40a081eca8df032409a501d80624072a33c0c9224d516e3878622a5fb109c2e2918ca03b11ec80e5291a21a457491448b7916e4432947c4a511b5312e36986d50f31103605a8c4b081a28c474bd17f1e85103674b8c4b081a28c433981f905ca00c46148cd3185a3f0c97e88b78902011c3dc87bd1fea42040479001116e0192206ce97189610327f9c0311fe510361508a31081922fe46e84811f851036206803119a6443402387b90f7a3fd4840806704aa4b947e18481117e400274bcdf118971034947929128b60a7c6558441189619cc74b545ba51e2294a06c031281702143dd93a7909e4ce2948c2a12521312e01884752672506c4278855109a214441888a91fea420421393090c2e19246255291a51e4b940fc803105ca229404287bd21021ee47fa84750a2631246758c4b008e2374047940b00cd4a3e948928f271f45fc6e55291a5ca0a848a6528f888231ba8a6c03118de38242208512a1db1bcc876509b894a40a697b848e9d2f0a340188e81992e0ae418a82552715325e02392d0916f03dc1ec82c3116d22fe15c88be96ef00c494848bf85460c5242ec83123291ebe25b909a8c931b34367864888930a2c8a684488d0b17dc94745ff88e64cda289c47317b103c600480f08953097ca06921a886b0ae4815421381c2084a084c85d02361ffc1324049821201247b741ed8b5612e42a2404982123e2ca3390290382012401885ff26c21ef484087b9053201f421e804b1ff622d498f806504c6096c2e585c703da0354035883b26c64bec24a80f902421f543eb888b207a421c2f2887f1d0212ba0f6c5ff00920a64a33843d116a171c2e5803126c21ef48408ffb04b64c7c93b87b90212325c0f693610f7a420402580650f7220ec3df857d00fa17dc74b9231271e2dc429584970dde1b3c07c843528821e745bb85130f5e))))) (q (q (q (ReplayFast.packedGroup 6 0x283a586d28715c504b619183212619021e6028087177e2d94096815b186e2e6a51ac43b00a50a0679c8faa825b2d2c05882811fea04b451a8475161a2c7c0238b951fd12c361408475161a2d5c028804716292d5e7fa832306420c94047900103020ae47c98156961b28d45a58b0d02e211045ab4281825a21345aa8c3a806700cc140412d969628d4953812d16d602c45868b8f168f10fc8664a35946a2d2c0588b4696ab11d49ce4b47968e057c58f4b479876292e23a81831fd228f67fa884d273928d61ad835f028a06d451a8b46825b00fc0964a3583060c8c190831f054a0a0c17e8301146a292c1da8a3c968f0d6c1af8145036a060c16f8b53168e454459d4b479fea2d1c426936e85bf0c8c19082de968f3fd442685950b162d545a3882516a62cec21d906a965f0604190832516562cbc0c581570a422d1a61bc35b06be0c84192814f25061e825cad23703022e525abc59100562d5c5b593ed26a600fc4278111106245d48534b9586420c945ca8d35186d4db61918321054e4c2a97cc2b9223d4b262208052810f021c5df51b38f7620c43db91b2810f301496480a717360c8c190815b010d4b26953817718754ae616984870c0219c433340879676021c5a982d3223d313e1ae835b06a20d7c62752b1897200ec09d90a6a54f146c3d0519f90a6467c9538d60a4a70a7c92992c8a54f02ac4528faa800f001c97c529388823eaa8dac2a119e5467e4298f8a9f7f1b1434f48599f6e161c7df4853814e021c0558c9b010e21648cf885305420a6c78c91b71db1467e0438efe90b3021c69d4853804a52ba084d1b525f5021e053808681f751f442640c588021da2043c087015605cc62d4087814e05cca53843d08f24cdc07d94a7233e021c062843d08f202ac44e84a51aee4a544268851107642045b89419097e0444a3c93452782110c27e40c5887a11e40558d49266e149c015843d0096035423c889d084e1abc247884d10a220ec40e9081282e2dc4a0c8067092a4ca408a81fb04022164432858b018a229c287818528d9031606a80c50f3a110c153893a810f05cc015843d08f20b940849293010e4a52084c0d50a4e361c21e85ff021121164228852a33f010c015843d20d64e244278255233d0426015843d20d64e24427884d10a220c441d9081113a109ca0b810916e14a4e6a285ff1af1449629594a08fef1fdc10650f9a60e213c96350cd809622c43e9922681f7029c07d90cd1ad942261c39088a19b03ec892421388b6167426590cc81f702ac07d8c5b087611e40258d3b1a2a489c84094628213506435785e302124ca20fec84f109a21443f88831257103ee07d80ab042607f4109843b21f12e2633a8b88842710ec0558213252605b48db8e76a52710ec23c8e2b0c2a123a87cc0ab042646dc64e4615909e21444189081113a036ca0c40fb81f6352476c816d21f103eea5680fb254e185421d94868c2b02ac21d847918b634540258615244e35dc3d9908108ca20c4428889d29264fbc2528d8b252635fa953c0fb1a752e262d4872108ca2e24953863481f74db407d80ab03fb05b464040fb82ea01f421d8037009605b495887bb106202148d9889d084e1ec484085cf03fa20ec428879d16e24fbc07d8864a6db02ac64d80ab006e110c14d843b08f24c7c04290c1094a16049b654af887e11e45ec5257890a495aa56c0a7294f3bfca4dc1731ad95266360833aa92b029c69e54938b2a12428fec45b089e47f24a2c93504062512a46c45b2321522e21d8fa4a90f361c2ffc5ff2035518601b9460a8f30b348ef5457a8ae35b2a0fc15d1a754c462d58afe9c2b059c0bf8e14a5af00c44188624a5771c847ef52af89724aea1a3c591068d4a862c98faea52305d472d504b8d22412a8cad0bd010912d625a80cb01d1462e0239226a2fb4a0c0aa4fe584de00f40f8918b18a12e0e0bc948280a72e0c02980b51d5f05e40b98e2a9707014c8be8fe5272611d419e803128164ce40bc8c8117063aba312c427084a171425286249fcb014c7f2517d80a63eac0bc8e76a1f305cc70f4ee588de4baa124c249049a0db2757c03121f2213a704c4651fa6151a11ac46f006201f4427884d10a21eec4189081236608d421384251dca22fe35784a71035216e41880db0849014e0298e09117e216a73fc5951f4d23768be8b8c917f00c4a0580b51d5d216e704805310b65034669485b80a622fc70480d5067a503401880850f7a420498f87b91fea20ec9488f8b006241e41be804708f64c3c9b191511fee1b4407c823b07b2216c1a792371cfd216e1be804711ba023c11c885aa0a31ad4393501d854e18ea704c053006237c404287bb109e40746dc8e09219e37ea704c053006202143dd884f117e38243de902f084e17149cf501d917e37c40298031010a1eec427901d1bf64b1c700903702d236b280ed31f094a11942d58c430a8a380439084711c16311e2c490c098871454a0f4c3da65203e409a4bc38fba04825b3c59521812d7e0c28da896bb2d745af869e917f014c7d588bf281a3f0245fcfab1c0d216e07b83d920a10b2e257813590b60482029cc4300a604d4146803102e605fc021826f203a314462385c50baa174c213902f10a202d45e18f0926223bfa09acb6700a6310c146808302fe311c05b8031106640e497283210572) (ReplayFast.packedGroup 6 0x23727adc5f72461116e22d86349ea70fcc86e4f4d873220ca7a1c48124d93cde21e8117237648a276cc65907de1d2a74ad3211f3538ee1f382889a932c045828d489b970fb41714b058eba2c126a4c75515d52c163b18b0499570fb4a224c0385ee0e2c7e54be7a74240025dfc3df2229000e0018f428b6b1c849074003977e3d4c0018ed917ce35242da8cab0146372c0c5937b109a3fd48a88f3697cf4c0c001c5b519562f8c6018e950b56000c28d8543097238ec05781791a912f8e6018e950b6a32ac5df8f5326323d342c18be717c635240188f5b1db250842528f3721724bdc9754f5b97c635240ba8f4c97c716d46558f4d015e2f8a5f3cf4d0b6a32ac71d8f5b1a9205c45f34f5b9c7605ec7a64c039806059c6a44f59899e13ea795cbcd27b207b2601cc0302ba3b62601c5b5015e32aa5f3c0af1db12d8e05380488b6b16d46a48b6302ce3a525b1c5b51a922d8c0bf8f4c96c72d8c76c9287109e16d46a480030b56146c220885c96c716d40b98d488b6b4a1c4268ff5109e20c4220802b084a12942da852718062d8c5f1c1771db12d8e01f8bbf1ea6029409b88db1b960ebc74a45b5888200ac943884f10621094252884d1fea2efc7a98f4d0b6a3b642d591a71d2a0ebc0528dca8b6b4a1c4278f4d088200ac4188425094a109c5df8f5326322f8c5f3858b0b6a3a54a00816f1c7516d6357884d103a143c2af815916c606142da4be9804e51025dfcbe91e563d6c6e58f43015632ac5df8f59014e4a4c6a44f5b9e8642e47ad8f4d17d23cac98c8f5d1956011c8d480b31db2292c94b92951d2a06044288521206a42048c351a99eb63d340468d49258602da7aed0b9011a2fa479580b100a635227add0b91eb635240468be900a63caa7adcf431f4238ec98d8be91e5602c4655802701663b6408b8f43263248a49a98e97210216540c088511eba41ac4128f5a97d346a47a68be91a924c647a193151956028c6e5931b091e213479b8ff5262e14541728bbf2632232c8828f5b0b3e183434091faa62f120c98b8f5aa62b2efc172804900c23d0c8d48f4d0a2a2fa46a482e52632000c05e85a1262a150c24784a528c6213a8d4cbbf17d235240bb8ed91e864c640578cab014a372c02382e52352441c8008f5b057218349f585e118363cda9f5c4830cda199c3a08680a62b02bc98a8caaa3532fa46a481771db23d0c0578cab1fea21349435187a44e38ea5f4cbbf1eb20a647a1931900624c6c5ec4be5809202e25dfc00317d22f947a191871e9a14548d48d4927d6029405980af0b421f7c6e58f2b1956150c38d8723094a450c5df8f5b220e1f14a31c83111394fae76c816f28c5475ea238634a353475c9815187a30e46a46a45187a30e3b649d993eb28c738eca26c03f24394fae0b28e94a76714840d08151001e48728c3c2ad1e864ecc71d9319230d4ece00192a8a73b3fd480651a982ea46a298bc8cb1e6d4c5698a8f42a61b3fd4426906aa57f068439651d782f2059c95f51a9a5863b62178c59f0a2a46a43a084cb23ae0bc2985c1ad0af54476241911ca58705a40bd92bf9d2a40dc71d528791623cda941c0552899170612585c10bdd48460c19150a3df07c48f751f98156014a8bac78b2141433606c9378972f0dcc06e832a8b87180c2e14493a01a4a6c24945678ace2e5c69d45678ace35dc0b68e688acf05c40ba8d148ac7159c2b184629f27119439092d89a6b010495f4c45808e4faa61dc02f2815306e961941697df0ae45eac32306420a8c1414bcd826e48425b9c03b16e52f1e18f832521312cee622936d16752c662908321064a2c625c0c48322912cee1908c45167620cc5c04bbf8c024b325c0cc4f1702021c09b8ba51696021c09b8441063e2c5498f84a501d52e06627844106a20d741398b81180a2f94221825f063e0ca45314ba5863e0c9401f80e6973f1104835929b220d2cee6228b3b00462e7c5b28ba51e7211d458a8bd8975b180423292cc974b04b45a54b3b96762d945cfc0a9010d2cee59d808716e704cc192831f01cd2cee622812d15760a345cf843b167605e45b94b9fa81a2d2a5cdc0ab00912e5614d8084971f0c844194b59a6da311258cc1a102ad1a761718b18810f021c1728b5900921a72597c323064247e234ec69d010e0c8c1908b2f05722e3c59582c1223e2d4a5c7cb65165e0ae4043832306420b0488f8bcd02b630dc5cf4b31909e21343dd8ff5044d2cbe5df808705ca283c1468b2f16ca11d4598822701261efc3dd90d7109e0bbc0e5849096631f2c7fa90d7109a0bbc0e88490965f021c1728a0f051a1a745988b2b08ea2cbc1fe93b4965f2cac0c18b2e96d301bc0104b5d80624c5c0424b5996b211bc0438bbf07fa0c8c303832105160ae458a93b306892d665df869d02e62cea58ac28d15770c8c190930a8d3b04b404382e50d361a64347869d00922aec5b48b5d162a10ec9698b58959310ec9694abb8d361a3c0438b8f172a07e42ee82e506b60d442078abb08764b4c6224abb86420c7c60d85cd07fa2aec1d58ac8972b0b940248b95162a2f525cac2e5009210ec0288b1506460c8496882b90582447c5f74b8f810e0b940248bad178e283c21d82a925a62e92456c46f11592d5e22092d2963f0b940244b158552283e1ae835b06460c8414182890c1a0b8a0e1c1c3038a)) (q (ReplayFast.packedGroup 6 0x4b443e9938b109a08e41be8ff52082023c3fc939787b203dc82a539588821f4a8bcc04722f142be3b086e2a0cf10742ed442b806242bc2154d39883611442a384bc9a4b1c1c8a14d1387c20bf420b4d0987ca1d323edc7db1a12349468981591a71342e380900e9a1334248338d0a9a1305c40af8d08a52302fc5cd80baa1e30a4400147d388ea1f4a847c03921a12f869488e24870f11045f042878aa6349a036c387050e01b41b081e1081d42262a983dd279d3b0622b939a9d1710f47cd48b7a1621bd237cc8cf0db906e602480bc812f006c145406d83720f8c45b809700da4fa40a9939708c243c2346c4690c6901b6143806d03ca1054069c5a9232101b60dc83e3116e025c072838703c201b49f480d31a3a151410793948287050c10bc17702d63a2a0a1cf0b02ba3b02069c0e501a6151404b81b907c601b49f481e12321034e1c393d7191a0e1c9eb921f0d82025c39586f9113501b60f081b907c6423c04b8387066e1aec9cb8143007a1a34072807700da13dc4599089272e453ca0380d31c2a022c10b802108ae11742bd54c982fe05ac68f5407889e114c2bd5395a1e24f5a0dcc287070e06e245bc287070e0f840dcc40f116e1a1ca0340e187c606e2069c38701c2034a164c2c903ea4e541454d0780a6341aa5ed43123f234ec6b68d7f29263582a18c0ab23f2340289dcd2902d635da7f2c45108ba150a198c16702fe3afa143c09701ca44ec3608331272e0a1c8f58fe50a8a0794970541f8aba049a7f2c307286d0a1e198939701c2025c0f0830705fa46440aa8461050d0cc689d8331070e07841838fe50285501e09b8336a63b316c2208d6ca5c346aca0f8d28a357059c0b98e88a3234644744816b1e1144ee04b838722760cd28c8c17702ba3afa89dc2fd060e44ea8bec6290bad423e36a83e5116d053e0a781b49c2b38548478d0902d6344a847c163211d38560bc8e1481a70cdc34680d2829f45f40a741d9803e0a2a04bc3df012e4e5c1c381d9026e103a349c5350a6626aa0ecc3df070e025c19a8687116e1a240fa82c925c24e5c09b81d90d262ee618382848d27117c23080e300ba06f481a424d9f5633a20ecc3df012e4e5c09b931d070e0cd434492e10a4240d42d1939727b24f0407283130f2215c427b813b0885025e1c383df03c2103c0f882a3012e412c1649430812f0e1c1ef81e1081e07c41519407049a07640de82cd2322025c22f80e283b30f7c0f0931d03b2168c34941d9870e0f7c0f0840f03e20a8ca038331049a0c7c45b9143059207648c8860f23551a4e1ef81e1070e103c126814d06d207c415194070d2651e40de90ff08ae038c09d805e8d270f7c0f08387081e07c4151940706622ee415194070d260cc42eb4bb9881e0a8c1869180849b2ee41c383df03c2103c0f882a30592501ca18824d25c12ee61c383df03c2103c45b904b0d0e4b8419b912b206a114c69a87058e0a2ccc0bb8b448e0b05fc0b98bb8849b0da4198831f206a11743828523049a038c34f822504a24862126c45d08c2038c1268a60a8931bf481c872aa80f0e1c19b81430d8a4f520ecc3df03e207640de8105081e017405580210086050a8edd1db2891038e0719406848b0914a5e545b8486026c6e5520d8316516a7e5c031241a48da4cfc46f005610f40258ee51f96213c4268851106220ec840842525f6019c25380f906fa267c26254c78c0e0aac41981f10c7218ec2ea85d311ba1bf48a1869f0a46118a3d1c02b0f4644328cdc01123352d5623a8183011e3fd44268b54a98b062c7a154c3822213faa60c475105e40bc7fa883b10a245445448551091952fe82b866491330b3c44c544184365102a5ec241004152ee858873a8dff1bfc3a454b988ca14543908546a96f090c17154b588763eaa80ac487202952ce2d687210a894ab63a183ed0af5083e22a92ac8413181c1434005841e001410454b18e0a2e32a3bd4771e3152be1018002a95b0d841a982728377063c0dd54a7a2a24a6c7724c438972310a959c8312565524e02893a0a90f417c2805271979a12e42d58129096a133c938547d80963f2aa36c06510ba1eca929c5cd24a5518e26784fe9fdb12dc92d41958c0e0652170c2e11fd9410611c82e7208151061c293d69957090c655540d863e0e141b64d4984364f02582c7751db12c066a48b01160a2bb29d0d3ef253648da9b2c2a5286d4d7e91b929b26f5400e014825f20054c8612f8002a62b17340014d498e5e35222dac4650b69479625c91e4974316445d048c989022322931c5a1262945d61c79174972f032493146b38d662e5a105c1a904154c6e2dc935e8297015c0a552ef81fe4bba5d9c087176530c659d8c30812311ec04853198b964d9298bc6ff08c52ab655693d315fd28f62378a3d11954c5628a92e8a56b3fd441d92b4a627060c94e52f7826e4bae01f88daa5870324290818102a14a7623a8047253a43ea8f3c0510e82120c3348663057217848f352a588fe01fc3f85283835e0e6c92741ad85ba06b4941529388765032944c03108764c4a943c039243949b6014825f00cd48c6156863c84f70f641be8239022609ea907c7e5032d47ee12f92888fa7123c3e99228a3634b4415c913ca3534a4c02451878056420481791b120f1437622094609f9711bc21f92a49ebb0ad431c41eb83d6) (q (ReplayFast.packedGroup 6 0x282607c92d4940f1aec56086b5078a2bda502c78320f9280e2d7905e86070e2c18184109403036c81449ff87160c0c20749f78d722d624fac6d1069e21ac26449f1870250e248ac3810ca122be92580a08e03037c06d88e88caf006c88f456da90a17921b7c1e11ffd022618983e50ef60dbc54581db148a022433f43d581ee4dda044c7010cb2195c04490f686df0c4c1f2877b20fe424c54581e103b62914208836f03ce070485d891506260f943bd907f21262a2c0f081db148a3b643a580890e9a10441b790bb07aa15b431586808ca341d4370456d8c8219442b68a371492290c4f888870406223440790cc8adb08ec36786410ada2b5455b8a0d1552221c18b80f713e915b6320856d1566221c35294808adb190418b88af0ad927d61ec91be8adb08ec3678641141227fc475888707b2432c44a856d103e03f450348af862e08ec36792e31172222c9cb8887154d19463678a2313ee29bc52f8a5d0d520c5c11f939728fd18be01b902887ab0c4c1f2877b20fe424c54581e103b6291476c874b0112194c320874d0a9a10441b781e721761b541418a05115e280431583d52286432c90c8d0a87ab1d345228ed90e96022431687df038219045028651229e0a2c008862b047619042a6801b003e039c865856d0c5e27d41ea4a01862628021eac3d5140528063bd868087ab0f5418c86cf140127d61ea83190d9e27d4500c0f7140127d61ea83190d9e27d407e8a01869e1f9c0a3819693eb285c50c86c320f62852317c23b0d9e221c44a937701ee03f41d58a008113022431790f2915f0eac4fa8a6914b608fc4574a05940a0eac5104a05940a0eac51c906d07662902502c887111622e41d59439147d24563a586530e9a153476c8915140a0eac51d4a05940a0eac5324a0587562a945628a05047222ba48ac915156a282c56b8a6b159e03dc35480d917de04843b087d715b2203c37b906d0656080c5694a458e06415c7f7874b222e148400e94ef2195245648a8a450e06415c7f7874b244a53be3178680849f198c1278668959b2b6c57983a715992e560178b94a9db17042f7841d004122de45b88789eeb1b647ba54eba5ca476402453cba7964df2a74c7092855539e0d381e8a32b11d48ca54e595f62bf43b18ae0a17b42f490d54e3a17a4d82191c4a5064553862fb87f0a9bf1b6427b54dd82f6058475f54db8ce24b3aa6cc35706a606f28eed0c90201429e853915708ca12d48ee8548a9af0e0c1c58230a9ab0f7c1f0828aa5b3117c228801f050a0bf41f08415081e0b541aa92d905c50b5638b871d228507d60fa82d527e94586a569160a9a71b0419b54d184be00a43e15295807e434405e512988de10fc94a4661a5e244a22b9c6fd0c5218c49bf8799298e148c068866102a215cc8e153fda0aa22e4371501f87fe0a3c1774835906a40bc80f885127fa14daa67d02f10a24ce2868c2b321a153362c18505253152e60a88e14a83f0a64916889711423fd43a2900d00024d82a02c51b22562e5c0de51fd854e47f480b53a384be4e8a99bc47508824cda9e3c0c9007e4aca9e1c8dd0c754db6303846908c547be3bb874aa34b041c0a5449f893e4dfa8c3c59f297145262208047230e1f1c584464f88fe0b04398864ea28f0ab452c50dd855a4fd282ec2b5286d416e83591d5282d30c6a4e922c8f87011c83c87c3201930161608897114215f40038843101a215446482ef0ebe4dba3d6c4830cde4522378c04323dd17f685886f10f5a17f439b4bef81b20484839926a8a7f14fca024bd587de1bdc93f903b0e4e2eb439248638d4e507c43186de96b30e3c850415388264f141ef8152966b0fb48d246b38d66416c96a4b2b8a3e15d2583c0f902490476031811c86731aec9e1410d8d760e2419c4107821a041a408c0f703924b52263c0f9092a0374263905d0245099e35882031022099a425c6ff211618ea215c47508e63412191c5c508550b7e21e936285030a045ac8c04859b17dc240884a850330ac6028087081a0a045ea82de8503301459580a7180a021c2068281160e0b3459a832321b90b3660282cd16573014043840d05022f545958b07008e11042ff92d117de2cd25eac08701663012140cc05016230149b68c3105022d2a5a9c741228d2c9627484e30f350b7e16f8b52859b0b345ea4b1586ba0d4413c83f685072c545928283051a533c33d4b15962a2c92141d36d050630ac059808685070a0c0018b2518620a7c5a5432385420a7459a4283a6da2c94146869b0d1e0c8c190831f0bae0a0c116539d890a16840d3910e964b2c9461548c7918e4432141c2fb05052c96592808701662c9459d8087081a2d2a7fdc0251ff602129b5c801118a4f8a8aec2c109022f9a7fdd15d1ff51bce220938a800f11cc2fb889710861924450880d1fea0b04464900d01260bbc9d683d3000e15649e386f326d54be64198048989f01449ce4b659fea441a592cb2518562cec309867a965f22f43714b2585be4be4597835d06a20c8c1908279180a2c946158087014a2d94023847529a2313ca6654d1863e3a0a97ccb2f015e021c6154b2f965e2d946158b4b25f23ce499c52f986460c8497c8b30a99f2cbc5074c4fa642313aa66d2f917cd27ce3df842b0afa12944f98622a99715c41f8810b0e9a1a5c267539b888200ac0238475091e) (ReplayFast.packedGroup 6 0x3f142548fa7040e11742288013003a15cc25280e9285e39ba2b9c43b08f600c481444a98106081c046934a840f00c4009801d0ae6197c7c2865d1e7a37ac90d829101521efc3de8617199a1fd4840931f04be12a493684a502220024103832701ba03b472c465d8cbe3e142b98e0b0152012430b86130df63d24658865d0cd51cfe2e294228df7382c054865f1f0a473c148928919b1197e041865e8cd728ac45a931f1ff61ee43dd86af04b620ec427905a8ae73f1404185730cbf02d405686171a0d15ce32e8a2b0f76213c70580a929d6185c83592891f59158e25693308a7f359c0578ccc894700c414a91a10109124e4b883b31321108e07c8381210a1b7a192c2ab176d032e2cb8881023d02560658d15012a05f46bb4095864a032c68a85c5092602543e28831084502565a785d30baa2d2c8ab883320720e7415c80d102a244440c08d01012a3582249c0cb2655108e01a9457084d0c960658d1502de34ea065cb4f169617142118c5b0056032c69d84931ada109c5b7902f1afe214419290cf1aed124e211931c8197108c62d802b0b8a032c2498d8b0cde35b498e8d8908e6508a249c5d50ba62d3c0218493026e108c25184a511b644ea251cc5b00564c7425140cb8baa174c5a78043092635dc211931d0195128e6bb8711094635fc81b913a892704dc29f40cb8196362c2118c5b005617146b6858f17bd032e2118c5b00862d3c5a585c5092635fc2b9937f0196449c2b18d768ae7124c6bf842318b61c5c0f68d770b8a158e6b6802b088250f2249c5af0846316c0158b4f1696174c2ea85c5175e4dfc28f87170e7e4d1c5c38d6d263a43bc21393371a01108e5a78b4b0baa108c5d7832524164dfc6b08d770a3e515c2b185a5015235b4680846f0926163c6c580b51aae15cc8f38d890c4f4c3446545bb8e7e169428f93bb1656133426f946b215915ce237866f091e3624627884c892702a468080510ae6120c6c48493016a355a2b9c0a91a024edc32a456396962d3c21183250ad235da211c4230ac635dc054856982ee34ea211cd011afe108c2b18d76884735b409d80430b8a515c2c18d61294e53040c78423251e34a22b1cb4f0276175402185d30a7f12e48534325897211945d793c924b5034619280d126fd07be1aa833703dd14e62d7878103c213ea251c5050b0a21c2245c4710915127e5a28b3302e22cb2084c24f20b2198a006c1090086010400684599ada3ec4170c17b1cbd00360848043007a0104011800f0b8a184c59d8459001a0b8424f84a31a2a3624256844108e640a2251c49f02f6520a24fcd771cd2159c8a994dc88b31c2417084591aee05e4734445988b234546bf84ad1fd611042c1883488b311040bd8427287639c2170ccdb18b605ec640400d801a189c31482e10906198a170c6d70026174c31386310cd6118c978851d26fd088e28f937e821304242b984a3093e088c38d800d007a010401185d30c4e18a42e285ef0a7216ec12785690cbd04262b984a3093e088c38d8721001a010c01e80130ba6189c31886330c52171429c810908c6198c28b8abb0ac64dfa084c45908da010c01e8041004607e432f833d10ba4e3c170853f0212379460b9308821311640118109009612fca61946c8cbf2d2c5a78c5b1ac2042425f87af09ed15a602980b88a7300f4251871b0086010400886270c6218cc2b48539096205e45a58b4f26fd15ce25187210da641341a891d08ad34cb4640453f98b6014c14a8cba821311b4084453990922372251c0130c4e14fc008800f0c66128c2b4872d11b9128e00886270c66237424f800f0b5618cc313853914c205541f381510a7a15cc0de810b094515ce29c871b0c4e18cc953815502a24dfc53083e70a770dac0de449f8446004c31386310c6615cc231853f157614ec2e986bd093e455c36984f68ae71c6c021803d0ba618cc2438abb0ae6158c3d74573890e1c6c2b9465d852a3e122b9c03d1462116423680430082008c00785c50ac64dfc25184bf0ae635840848c5a8ae728c4213902f10a211b49c992fd2311158e5188b27185e2e146268c190c2a41aa291c0531bb10b8654f8aa30eb62a6a114cae915c21d6c5764223807a110a006c633157618c400686f70daa08a411185d30c4e18cc35e862905c24dfa006c6f70ba6189c31886330d7a00343a3874115761bea006c03d0446010400686330c52148c81d83e507de43f451d45238ede1dcc39086270c62004c2b186d50d7a148c1908fef0ae65122291c6330d7a4802170c2e12116470c3b9810085c300f4020801305c21c843b985230cbe51240804523947e19742918fef020128fe18a8667090e02e2170c6f7001a1bec68483f107de0b8451dc31501711bee93f80130daa1d2c68592ca893f1b6437d849e8b7f17bc2f885bf0e8e120c3344097812e055251cc29922ba0b040008b8a8697153c858903d279e0d2c9a04a3786a60d5404d94d905c61534320935a94470e2c18790b294430f8417e8a1983c244c24acc3bf076e2ae2003c0072941204e37e872a8d631adc2eb434d92b61d8c4ac40cda86a006c09c405780ae0332195c381210a285a133c521090a4c2a08ec3730d62080c195826710260d343d3811c942f1a9c3704a1581ee0f4482a4a0d86fa50e217bc3e105ee105a505c78116b1281e503917515e9)))) (q (q (ReplayFast.packedGroup 6 0x2a7c2778989083e260211bc20707e608dc397875915ee1d8c52184ef09ca2a7c4d28239936a107c4eb4237877e27ac103837107e6279c1bd83cf13ae1a9411b948107a908de1df89eb040e0dc456a83f313ce0dec1e789d70992297c26c89c10d4a1b2c1c883eb123625f41e8831901fa20541038a5b083a08dc11c85ed14d2299411f867f05f60d32264c9e7040e107c4da943911722314445903d07aa0e4448d83eb12fa132426889c089931b2c07e9377040e107411b85ed14ca08fc216834d099215349e943d594b6190432c8653069a299411f90aa879f0efc1b889e706f6081c56a83f314b627ac1e78a5f07aa29a411c8ac114ca1a0c1a682e90ff2190433c826900c228c23fcc41b0ff210b44e08565099e0d8c3a747f988be007c7b3828523be41a2341c20707e60dc41df89eb14b62b045328ad513ce0dec1e783d514d208e452f83ef0cb23b643a783910e0615342b2891b12fa27041e88319085a03f44fa4679900223143fc888b0bca1a0c370423994b608ec11c8a650be60d321eac20714b610748528a6507aa08fc1a686591a120bec315867887ab279c1038a5f14b610748528a6507aa228c58289b491471a9c37088b9111640f426e89c1085a17a445186411acd0f564f3820714b61b2c47f8b05136a285c46284fd0aca532c82b891b07aa25f2582c41d08361b0c81990470c560ec44be43cf877e0dc44f3820715aa0fcc52d89eb1582110c27884d909c6299403088ff138226d407c83cf155229a21e7c6a706f608ec50b90711186100c8a54371877e0dc454f89e286e30efc10389d706e20f3c75e4371877e275c1b889cd079f13bc4d2841f09ca26d21b8c3bf13d62b044ef86cf20be25b418b83712076269427489b520da1ba426f84f50d12270447f8b0501f2074c4ad92d5079e08fc827506d92da275c00f80131262416e11894aea077417c4eb801f0026107c4da86b90dd208c4596502d934e276420f89b6953f2a7c7ffc62b0d613fc64aa841f12a52436489841f12192b1620e8ac49f5b0fc49fb4f3d883e2712790c9d3083e26c2380c70112c603644784af795ee264c4c88757130d0eae4b883ab12bd37466e8898c94d729ac55b4f1d88ba11442a384e50a913af64f18765139137ae1db896a95b337ac75e476395b21d8c3ae89ea828f245c0a3897a9df31074a1246b1883a1ac2740c301050938364e4876713c137ae6f589cf0eba272a6f5c7670ebe27a26e8c9e50ebe27226dfc9c50ece27526b3c3911235342e36285dc9a13117c00f8ed90e060a22683c41d0d6e1772678c41d0bad33b60748338999b27844f2875513c532c63ad89e0989f117435c8d388953007c00986bd0951313622f845717df0f848e54bb7803e45b25d7c45100260c1c0454b8b861210525c2c0130032078403d4b4b88be5042359c0f70d650bfe184845f003e0bfc1424ac1883a2b025a2c41d214a2ad4187867896671af49a34b2d9262275ca57896c8c33274c30c89e2964f2c9c59689cf0eaa2732596c75b0ec227aa593c9e713d21d5c4e545f3883a17ca4a2c94503fe08044b34a419482269257bcaf713d61d7c4e64af78eca1d644e74ad595aa279c3b389cc95b327a43ac89e6953f4ee454f4ad792be0f0c49c4ad58ec61d944e54ad38dfa20aa567c3df05152b164ce90a512492b0632985ea93170d548164871883a21c44c54ab9883a2744852892a956f1b5437b9142956b300c8498ec09567263c84989e885ef079c17b4aa980f2110a553c9a3134a1d544d3434d869a253a552caa5129129a65348930954b279c1de898e953f107400f801325ea29be35b85da94d70d4434790a094cb29944ef4a6992461d8c4974a6593ba1d8c4c54a5f9302268c3b189a494bb27944f0875d1319296e4f189e10ec62632524c9c913c61d844f04a4588be007c1538288948727943ac89e29483018c47f4a3fa20a21341a24a3b88ba115ca29465d8cba24440e98908910301447e54871a14a248a254c6c10461081e1038f1d02e6362c2548fc4906b1f1495987c68df7257c335c3ad12e1197e8f18982895312a47c2865f0026434232fc4a91f0a114469a866b09523e1405886170cbe029c22f801f050a0ae418082fd0df63744658802b1d011bee14e8cf122923832335c4a91f0a197c22f801f050a0c044a3465f89520a947c243b187620e8c1d3894a876324e41d889908753197c49c83a912bd197e1d183a1126919760e481c7130d15ce4838977039223aa29fc53f126e0f0c4be453f87520eb44a544a989520b943408013243912a629f82070ae636fc25489a10146110a2b9c2071df211bc254845f08ae0d144268ff5277e232c790453f85ca081c20a83fd131912a6103843b1df1081e103853f095215cc0528e0a8ae7081c6c5453f8c2e02bc6b9843b1acd12a61038d8b1f4e01442b980af1f8a117c25491b1196112a67d38fc50a7e12a47c282d980564e2c12dc25b04c600ac99b8425084e014423a88b12836306c968884d10a21b3c44382bf1fea20ec84082d9112a3fc47f44573815e07e42548f8519da110c9908277124914fe04684a91f0a114429f806129a2441c05c8ff5109a41ac62a8f488a7f12042548f85040e14fc4658ff5109a0d1466c80af1ae512a610380b31b1509969cb87f904c9081e103808d095202d430b80528953) (q (ReplayFast.packedGroup 6 0x8dc20d810b099e168ca2f4237846e018c4c840df80c6037c4f546198c76175a2f4c619128d0f0e4f1845f08a218ec4a38ef9078625a22c9c551138515fe0318753137a27844f289170d464f8c37683dd0aba47cc45c456b87720e9c4ae4517883a29ba109c5170425077e1f281de8acb00ac9a7434b8eae0d2a286c46927fd14261c093da89b700c421344c98eae4222263c381142d12be17c945a888b1ad450540638e12018a209c4450a1108d621e823481230094048440780564d521eac5f72631084e34b821287a3184c8d443cf8382467a1a6c47d0a190c26a458fc285f7080400141d9883a4292031c2fb01be279403181d907ca104c03181d9070625a41e18a8b128d0bfe22f801f17710bee17d806303b2105217dc2ff00c50bd64a2892b1242081448f41e39e7a26aa08ec1d900c60e3c06f811d03c6279208ec06303b2037c103845d08a2004c22b801d023a0bd419382fb139e281c27a84e91202137c2a089b701da03742ba852f1c4e163473342fb871e0c4c85942f580c60e3c17a80df20be25ba08ec063071e10e408e82f5153e0a0c369806303b2037c22f845d205a25bc35c82751a490bd603181d903c5047621c8063071e076454f80df023a129481681e387ca104a08ec06303b2037c5ac832708722a7c1c7801f00261ae481690b314460c241188927128a42e2031c0df046e107420d899303c6257c17a898d153e2624031841f13061ae4823866a80c708dc17a820705f6261c4c6811d11da078c4af845d08a2004c00e898109d2260c2a080ed0a5e037403185951cb50bee17a823705f50bd611b81e312be037c4c982f520ae19aa187c18f1d110bd611b8207131e1d844c381e312be0dd418b80df132615342b2856b130a242433580fd046e263c365820714b6037c4c9841d08361c0c82383eb1db21904329834d14ca0f6411f87ef069e224443590ab10fe2624361898283c7037c11b8993083a106c0f190470925078e11b81d920be263c35182070ec2261c06f899308ba114434486c70d8a3eb44c185491312242429a841f14be13642d889850a9a13c407e886501b623b20ecc23708ba11440e0830f03b2078c4c3898d023a151c82f8062823b2a7c4c484ed1306107c27a898080c7257c4c68013003a23b4031898301da14bc06e8e6880c72a7c4c4841b0d7213a425e86e91302035449180630239078e0ec8237061e13944c186ad09b626140e0845d08a2152429a81e313061254009801d11da03a406d8e51095e218427787dd130210f408f41d983ce0c3c06f81d906b60f941ef81df12fe1aec1d6896e83b30764187838f08210b2620d86b9097907661e780df05fe2794203830f071e004c00c801d03b247bc3a782f50592412a17ac45d08ae068c9f341d988be2edc17a81d9079f037c17f89e5003e0fac183916c861f081c187876101be08dc1e78993130e0f442d2905687a30f3c11b8492879f081c187876103ce2c9c5248089078e250a1c8c62b043e10621b9c3df20fd0c3e06f8237131e27a41f2830f0706104411b898f040e0c4c0f38a4886333b64142430f878a25aa06fc237040e1cbc18c8b27199a037c3aa898f05ef079c99e427587060f7c20940df840e0c643978b27046e26440f380de83cb03a470a40df840e0c6439782371322037c1c18b2703ca09d422e845108ae15242d884d9278a15fa0f2c275136a08dc4c880df0706081c18c872f199a0a0c5938aa7083e275c36281df05ee079420942f78d8a004c00e80e920dd09d618c82371322081c3978ccd06261cbc1038319199a0a0c11b899101be1b1c0ef8b2707060dc20efc45f08ba0d941ef8d2481bf0c644f382070e5e107413a90a513be2c9c06f89b509c62a9c11b8991071625b43548375062e077c11f82f712b509d606f89b50632081c3978b27002600642718aa709ce07fe03d8a3083bf1b3427384d10dc223fc4e088b901f210b444590550e6617a206fc96d046e264410383190e5e333459380df06e6077a06fc96d0632279c103872f199a24c483680df03f207fc20c862b1295037e4b683750d521b8445d880f01be4de20efc2371322081c18c872f199a2c9c1c5830f04ea07e420a81c103be079448d86b311fd0dce1b0835506260dc60f384168633081c18c837106e613941c84373840e0c641b884e5136225a426d84ef09e626f44d088fb1e420dcc9dc9061125a276c031842d098d0dc64f1875713910c66397820708ba11440098457003a0c641b884f509de13a447f84df139a417c4da8541138215d44b680ed0a9e03e406e837310fe399c436859317850dc654f83192076269218cca9f040e1d5c18c89c509ca0e442798a9f12ce13bc2728013003a03b427289ad11ee03744cd84db13760dc455c842d1ca50dc6009801904aa01ec8294319840e1d5c22e84510026007418c84f509de13a447a905f135615044b280ed01ba1a4c7344319840e1d5c18c8371079e0f444fb89aa87a313941c884f309ca136c4d48013003a03b454f841d07a2249c85289af085a1c0472943d192c6007c009825520b50f3e4cc84e513290dc610387570632107c1b889988723004c00e84f319d90dc620f86ab040e13cc82f84db11de25844cb80dd06e22184388932886e3107c3ee83c3141224f40e08b8a86331cbc11b820715ee0bee272898d1306) (ReplayFast.packedGroup 6 0xa120e3c28300da071c3bc8237156e2244072865f0d820bec20f83b712c50bee1db8946838f071c1df82fa89271b543ac8703288e089449b44778d8634e21d0d2752062490a0e3c06d05060bec0e3820708ee1dc436a83a112fa1c0c3ac83b712d90e861d083b10ec225b223bc06d0506071c1038771083a106c4eb841f136a0edc4b686c7208e0e944be42fb850601b417d89911122039432f42fb80da1c2423b84931312107c4c1841d0836411c36382fa88ef1c2436a84770e061d6417d4477932225c42b587610761105e4c882fb878a257a0e3cad5156e224435e8dbf083e26ac3b389b281cb1af455b406d838e266403689811342039417d89a30ece081c20b8771077e269204dc09b0509105e4c0899905f6268c3b382070f2a07444d383d31332268c3b3837b0506101441388bd072a2654321847685f726041d389a70ebe0f4c103877f134a0bec1de83b911aa24f44b087a91a920744492837708090e9e14183a681cb2684141806d038e105c07283a78eea228c11b40e5838e01b44d08417130226644d18767040e1dc44d283a70ca60ee407289608ca7268c4d2898106f626643b389950a5e0e54461887d0e72072c485865309ed1ce64cc841b0b2e1b862a69350874f14044c0899913461d9c1038771134a107420d83b9074e25844b986c7208d105e4c08999134e1d7c10384170f2a26644d38417050611dc321845d08a2150c1db83bb074a258449e89730d8218b4409464381ca0edc4b04477883a106c28086bf1eea1a7c37e83a512e5105e3af82070efe26941de83b9074e24f44b089731a922494174827f12a10bee9e884c90a9a153c48586e9132d01b60e3806d05f6105c1f2877306de26841418ab70d7e1ad4280441780da071c4cc89a713421e14103875b088a268a1e5c08b25210bfe17e8bb885f70bf417f4103861a2862036c9a500c601b43bd89a080db26940318753038e26644d386ed00da249420b89970a9e190c4ce847713461e4435183130dba22e4858867905f64f3c4a8890b0796040a321c417134a018c32189a71332265c2a789a50dda018c3a989a30f220dfc2f990af12a222e41ed91f2882f26944d386ed00c61d4c4cc8417133a190c4d1879106fe17cc857895111720f6c858873909921534374890a8c871e2c3b14417934a018c20b84778f16268220bc9a5134e1bb403187531332268c3c886a306261b7445c90b10cf213244a8890b28b2040e0ed8a37081d01b64d289a70dda018c3a981c7133209541c589a105061e2c56289a30d46105c03688b9216219e426489511956242a036d26b0d662584477810300d9105e4d186a300c61d4c4cb854f0df21bb403187530cf20bec9ad89511216190425741c7838e26821d1c28105ca105a17dc3dd0aba4f3a0e3c1c7124a0e8c4d1837f05f61d4c3c787830ef216bc4c089a5134e0f4c35186df1172230445d888b216222143ff887327a24b7c23b896f133511de320847d0dda268c3518753124a0dfc46f86e112d626742d9864726ea190c33d86130e2a174423b94cd100a3bfc9d58f6e92d7190420e85ea85f7071c1d189a300c626944b582fb12ff18b483442fb924a266c00f8013045e0bec49e46e186020c2c4a8904112790e8e141841d08361b4c3c48063134a1ad434f86fd12e60bdc4c086e106160e8a370c063134a1b4c141841d08361ad434f86fd12e61a0431683a3874624f20e3c1c713461e248cb80631349071e18881c700c626944b5899b0dc2256c4c046e18d4a018c4d2820704aa2b14188828306f61d7437089a711724b7455b888b12a21b0411f896121560ed4320893d0c5a19f20e3c255158a106c3a9878f0f061de42d18981134a269c1bd86a30dda0f4c36f88b921624f4439b86790c822544257890b0aba265c26e84d1099e23bc4ca80f3038e0ee41de92db12c24e0c49e496f877a0ee449e89610ec318ac3b0496b85061e0c35e8207156e269c3ae82f71301256e0f38414929b26cc4d1841f13a92526477841f11ed251e35e86c112cd251620e917c92870c7c360869e92830ed449b493fa4d61b7c3538962920b25244a6893f120a25041bd88628bbb107431485dc927338344c64935852e3c62473c41d0836239c34f4923930a153c4c94921802600748b4491f8026106c00e90990979245e07384bc91d70d641b2840e91cf117400e86fd0e32055468e48c599622722451c6b5156d224635f8ab690cb10f46684861a07a21fa3b1c41d0ec617aa40ac6bd22f920064f2864713b51fe61f180ff029d1fbe0ef840e84d30dfc11d936b04d11f762a685530a9e246c37489c08d5310f43544761844a1d82354c43b19690dd635483748ec7117c009801908ae007412794ed0cc51d8620e8d0a8eb3107420d831f1f7d1cce476895f131e261439989828df724e41dc89348ad715ac37d475593c226f447d896913621cce06e842286eb0dd4558926a8dd3106c08584ce8d9b117422b81a10af51ae64f4854f1395090e47c890111ea090c47e46b387021b7a34bc38106f2263a1a5c0630ea6261c4c1852f069621e42cb465980c61d4c4d988f106f619622f1c5e3177a4152341c3e71065090e35180630ea61be437680630ea61324471867911ce090c655864111e6153c39a46798c8e4bb2335c3a711d5196635180f9253d090e1218dca8ca7))) (q (ReplayFast.packedGroup 6 0x77e1ad81de843f087c09183c3043e09d4091841d0d7a175c2168abb05a910b6999806c86333be400f80130631087e091841d1666087a202c405124d0fce4c78983130a264c1f98908880b24bc494893312060fce2ef8862843f040c13a8793060e1e440f3812300da28c41f9838b13fe087c8ce43f38f260c1c3c881e708be007c009801900f62884567913084eb040c10383f314ba0a1c0f38275061a105213ac103040e0fcc52e828703ce048c06f86bd083a176c2eb8633289e09d441943a386a20d6c1d143f38246040c06f86bd12890f5e16083718062485a1b7c05106930a647e5424385ea000a0ebc4cf06ae0d8c20841c792721e641034123838e075c35f806d0206107420d801914623ce403093330d3e1bac37e824312f227644ea83d7069212f406a90450276095447b8ab906de0e0437188b9118642c43d387370cf2048c320895501ee12bc489436f883a42943a9875d1312274c1868ab50cfd0d2629e8719138a1d6c1034243838e075c35f806d1e72107420d93330d3e040c22f8451003e004c22b82430a7a12e48ad871926b2081c98a8ad920de08c45a28287918a2792121c06d038e075c99986bf1e72107420d869f0dfa28c422e84510026006400e84bd208a04ec07381552882022c1989456840b08144e785931239081610289110a9e243a102c5530aba26e20ffc9cf12020dbc48e41d780da040c06f81d704861e4c14381ff062228c40308255040a1d4c0e384d10b5242a417b861907fa26444c78871130a23b4355842d084605c47ca42f79de610ec77f41ff80da004c00c81fe850f081427381c6848708140eb810301be071c22f84510f1e18d414384e704850a1e22f84510206037c3c783708487040c036841d0026006402480bd00f60e2c207836107c231342f683091002255a102c06d0206037c0eb87910f2a0c4c518845f003e08145108acf1431081622e80df0f221e5418980130836006422b807b0716103c1b183e30af6518a0ebc10301be01b422e84510836115c0e085af0f221e540ed81e10af6151c27f84cf01e6075c4e688ff13ce275c4f587dd07021a94745865083af16bc22e84570206076c2bd801d02a20fcc39c8b85015e075c55989cb050e24620ebc5af08160c4c141841d00c202a45c290a50d46106c22e84570206076c2bd81e109fe133c07981c1122a090a0e3c06d020640b429f820503ae0bdc20f80df047210742f58309135e191c7f881c70f1e0efc32f41c7838e1e5217bc94d00da26b40eb82390d46040c81686ed01be1d4c17b86130dba22ec43985350e290bde0368103205a14fc10281d701be19ec20e801f002610120ebc2050a7e040c816806d083a007c00982f7040e1e0c0eb8349080b0c2c1888675060208bc2f5935906123fc498a864713a1075e081841b26a2117422b857b03ae14021a4c94d00da14fc17b82070f0a197c3c181e30e120a0c081902d08ba106c22b94df05aa13dc459854d0af607440c083d306f617cc1a484051dbe20a421d93cc86933c6414b83488be71cec59788d28693528444b88a11fea1d147a18a2b1b722d8c69d42f7840a14fc081902d129a01b43a9875d0cbe0c4c33f42058a7e040c816894d00da08141a487530eba1d6c4c482f703c50d261a4894d00da08144d686a70c8214fc081902d0836081c3c187850cbe0dec1e984f70dbe22cc45c854d29750d264a68205135a1a9c08180df0ea61be429f810301be01b481682390dda1d4c10286410e6e4bb439a83d307ba25542a68989121a1e3c9778500840b190429f8103205a2534036841f040a037c11c87530dda18fc45c888b21621cdc976834912a642ac2f989ae840b01b429f8103205a2534102865f06261e14103875b12b6078a102c6a50c82106c1bd875d07a61b7c10388b90f0642c4370873a838f2884280410380da071c10281031e4115ae4a488f0860b2f6c4f74103860a040a1b7c38125e5040e10281c706de117c228863500da4d642f48a311492081c3cd83e50ca6040c2b5845d003a27fc0ed80af02a20adc2a3821b265e3852329c1c706de15ac52482070f360f940368013003228c403d8b85226115ae0e3836f1492081c3cd8451040a117c1b8c63500da0c1c2b5430586de08140e3830500c608dc4f389d707ca079c352865306e2344c172830d12ae24c42738a412119194e11b8063003e004c1c5838329ae2cb2182c653040a117c0e3845106de18d403680130032139c39c807b060a15aa39cca3100d91c0e381843d08763352381ccc908823e32329c77d0ea6071c102836f08be114431a84e709a216bc02480bd0c87018430c864313ce26444e088ff0c7e0dec07c81cd20e9190e1df898c8c33275c1df89888ad717a49ac453f9e4201b223bc41d0836250a1b7c205038e01b41b788911e410dbe79c806c840b01b41028f3901c90c661158418840b071c10289e285f7039c280822588ba11da102c3c505f610743628225038e081217dc1c712d1089611285da840b1b1422f8451083a18620e3c283038e0f943bd831300c60814072808920fe25b2044c77b05060394044845f003e0bec381831885f7022429f4205838e1dec031831307ca0dbc04482fb129623fc4f389d713e222ec407856b12da0814866456b81121dec189845f003e0dcc14442fb838e022422f801f25ba) (q (ReplayFast.packedGroup 6 0x16a4009801d0bb203ba04dc45d0f4200740aa86fd02a20774228801301160bec04d91430d7e1c7c077c0ef0acd026e22e801d02a2077417d830508a2004c045815507d2001421c836b013602dc0de80770b3e039c029849e8137117c22e801d02a2007c04d430588a2004c045845d003a054422f801f06210bee2288013011611743d0801d02aa1bf4164815103ba060413a858101ba117c00f820714ba0bec1828311813602ea182c6870dae037422f845706020c44336944f0bba0bd45f88bd717ba529c4298b5a85f709d406e820708ba1e8400e81550dfa0b2452e801302a207748a186bf01de1144009808b08be007c2b382850e460c0494842c98da61ad48a1427588be007c0f3878715160a1417e841484730ea44b8894112b9087e20e8bca83b30edc1d2895c821737ac4c740e5883613ec0f4810b1752133a06ec01d0daa1bdc23b8005088601dc0098439155207640f1889101da450c25480e50e12000c17a828d04722e6c10f93152036086c4d688f712ce20bc2f080dd1076394c2a58d9c84731b5437b847722860074009889101da1c8c3808e69290605dc68a80af1c55087e00e801301da1c0473b421b800600dc98a8e9b135a275449588f713a217dc2db84c7047615b20f1c013050230ac59d861325a60fdc00141d98d6a1dbc535400580da01d435a80051e722ada002c06d1462078c002807508be004c00c8457015e086c03d919703b20e4c33180750d6a1b4c03687092142515c18482d500624d6415085f721c5086e09e800483c700140368281060a02a409e82e505060d741ad845f0026006422b807b03b2198c34e410f942a1f52065c10f0e72001403680750196280c84e86d30d76107420d831f0d3e117c22e81e30e0e0fa40098019027a01ec2288547015e515c9e0946b270a0cc20f1c10f046e1ce40098019000a04f403d80750196280c84e86d30d76107420d831f0d3e02a405a845f003e411c1f8873d296e0a2a065c0050e7204f408782370e7201843a98005038201d4369806d083a004c20d801908ae00740738f1d059201ec1c98f390dca16bc27c869f03d21ba42a685bb0a2e08e42b581e30e021a4c065410f800a01b4009801d03c2086c08780e71462079c22e801d03b605442288547015e3852087c0050812076c0f08075071e1b4c03680130032007418f86bb066a0cdc07484d5021e28c4a358b848437117400e800503b605440f381e100ea018c06f891b20be273422e84510a8e01d420e801308360074073896d189e086c4da904720f625f210dc07500da1ad435b82388207040c21d84411989040e4328f88820312bc080896d076a252a080c3bd0df5001603a86d300da107420d800502061ad4080877f1e721a7c16a87190436175c7904101840e0404141828107462ecc201898c820301d40818445003a117408180750da61ad420e841b0d3e1bf40aa8ab70202081c002806d0026006410f8dd109e6139407387010a7e341c13a93b900f509d622881b91a6a30d421d844118f1087e081810100ea1ad4002906923b9040603a81030d6a0014369841d0836088434f8123043e1bf431681008443184c22e8b3b17661e840ae8b90843f081c03a81030d6a0014369806d08be1174228841d0026106c22b801d0d3e2adc8ad86fd02aa048c6e884f309ca039c8b28701087638440b58e5082471b4c35a841d08361a7c37e8a450829040e03a8103000a01d4369806d08a21074009801d0dca3ce4928821b01de159c00280750dca1b4c228841d00da3ce4928821b0246117c90f85170c6a1e243c581e30cbe074417b4123800a01d4369806d08a210740918f390dca49442eb821b0472087c1e28962843f107c1e289668437004c20d801d09da245a091c0750207037c11b83e51fe500160368a31000a040c5cd80750d760e2400c833524720ce2081c0750da60c7c20e841b0d761a7c1c4845f08a2040c19a83390246088482f87170c79048e00c9044820701d400c83391a924112002c075000a487c9e0400580261144045828d00ea0ce4193806d00320074081807b01d2095410d84a526b242e498a8005202249d2081c07502760ce203ac41d024609d410f8103102a01d2081c30b062219d418c407580ea087c13a87530246040c036845f083a007c009801907220bec518862b00f608ac2ed86c3082e1e542d184dd06ea4bbc1424375880a0fcc1ba8904882f004c00c807b08ba106c22b878f09ee22cc2bd83e314310bee081812304ea0e4417d8075002600640dc807b085a105c1ef8a18882f105c1db83bf12d912be56b8990885b040c091827507220bec0dc80750026006403d90450092040c091827505f6087c3a9845d003a055421687950b46139c26e81b707e60e944ac442d883600743c787f9044a28ec9a842fb802600742d7879503c20bea1c8c12300ea01b40098019146201ec822914c86eb0bac8544075824601b499980750eb20884a23407580da087c0918275095e4ccc518807508a20e44141845d00260dd4216924d0a0216bc0458566885b114420e841b0d86494425e4375946201d43a9845d0026007406a92af01da1b0c83381f904e213442168aa506ea25b41de895e89a3247c3f744af84ea114410f8123083a40cc1c8806d002628c403a85010b5e0f2a216c6fb12950f0e1b2835b05a9) (ReplayFast.packedGroup 6 0x74421c870908be107422b814f0dfa09fc8a18c550cd21afc35e85ed0e02086a0a7c45d0836115c00e8155029e15ec267820505aa07660b7815d1c2d074604d80dd0216060c0e381bf06b6078a0c1c1d9024606fc04d800508ba00743c081d106420d7c1ad82810f422ecc0438b9105ca06e4024807716c2053c11c8183039e238a0e8c1d9037e117400e81d10591076608581bf01360374002845d08a2004c00e8207050e374454584e909ea022c2a180e90acd042e09180dd08ae0a0c08586b50efe0b2485086770d020d54180860a8217048c0df809b01ba1144009810b040e2b6454583130795042e0df800508ba00740f28443021611dc0e8c6fd0e32070e0aa919082170794141809b083a042c7f287190f5d042e00e8013000a01dc073841b0f0a06fc04d80dd08ba115c085836303a207fc1f683e7255a133c10282d503b2070c48441ff82160d84002807701ba2aa43c28397003a004c0738123003e006417d94ed04623b0433d830b0485074622e801d07360552085c00500ee026c06e8aa90f0a0e5c00e801301ce048c5cd8283083a1d4c0df845d003e006422b822109a60bec11881ff0a9a15ec26681b5288a053c13a82530bd61904085947712ce0edc4c4410b8472074408583050bbe233c49f41d183a2264a182c73b07ea0f6c4a74275837e0c0413f830483ff007c0098231000a037404d84d300ee00740738123173601840df845d0dd2054413a810b0bbe24fc45c88c321621e9c0ff86f505aa49e42b942d59d12058c714427588ba00740a882751d1251dc6dc818f122509d611c85870b163ec211cc8f5039a261a110c00500ee026c06e8123173601843c28753155206fc22e84570aea007411081b702aa1bf42ec84fa8443007400980e708ba054411086a10d121afc3998ded03b1088620d8813097a07641f941e5800a1a1c4a2809b0d220d6409181bf01ba1cac7f293df08ba115c87f836506d61b640f28b63037a081462041e5803e004c554823108724a44221830b01560bd40298b36824706fc228801302460a0c316808b03ca1c8438282d483cb079409181bf01360374103933d15b10796091862d05061dfc164844520be1bf411c4123837e026c06e81e504ea081c11081231ba109d636981bf08ba1c8416a87a1010e45920f2c1bf013603740e38287040e1c841e181e305aa23ac5d7870483c70d4414082e5081d06fe00281bf03af02bc22141bf813600140df8fe509d206fc18880b5000a078c00280dd0136075c103872100f23f9435f801f0026007491981e506b20beca6982310f82090a0ebc1d715b1079622f8451083a115c8ad91430e32081c340828683c701e421c81e283af1d4c14382830d02117c228841d08ae456c1ac8365082106fe04d80dd000a079410381bf03c213d456c41bf800a110c04d800501ba07940eb81bf03d2081c00f801300f21114143894512fe08bc9ec8242837f081c22e8457003a076c6e88ad90506428416484df08860d5c1a986fd0aea02a40aa81be83af026c06e81e5040e117422b86b515b2076c2bd809b01ba081c35a828715b20c4c35f841b03ae13ea0f2c09b01ba001422f801f002609d43c2877f15520c7c2218077016a07a40f286890d7e1af436087c109f61ba43668b8c83cb0014221807708ba0074002809b04ea0c7c409815500260d7426981e486bb026c13a877f09f6026c22e80dd08ae15d413a878503d2001418f8813128a247c252845d003a05545548439003e004c2218b9b218e4814117828d263e44ea18fcaa90efe0a0c00f80130c5a1c7431482d5045e110c36c835927ae01dc48f84fa84eb026c06e800508ba115c18f835d04ea1c5c1c881c703b615ec1ba82d50db20e4e1028d2686eb004c1ba439180260b241bacbc71c290d7605a8442863f117400e87a102aa054437e81db0592071a13ac00517ca01dc0308753083a106c13a86bf09d212f4269903313c203544de89d30d4a108c47d4275802600740f2409b84ea16bc00e809b000a1b0427184f1002603a419d845118aa007404d80050d82138c278801301d20cdc1ac8275063e239a18cc4390886168ca5e42758136001427184f10026007413a80e929a509d6103809b000a13bc13a80dd07060c6213ac00501ba026c13a801d09e2004c27180e92106114404586c108ba2974103833706b211dc37e87190657055470a4275803a13c400984e301d21b0400f8945155208bc19d4147931e23b44c280ef81f20caa04dc09b0dfa09d4069c1d90755026e04d80050026007407780d3050613c407384e30e022de45b5808703ba051a069c27501ba0b24069820714ba03bc4bf823881a716bc06943118886001217dc6bd083a007c00985d70bb618cc8ff40d38136034a077c09b064203bc1038ded06ca450c38f85af2321087e1858e8081df037419082c904ea29743a9809b12fe46b45a5409b84ea037422e801d0f4205540a886fd07d20774164809b01de0bec1568049043e0c44103831992fe2972188c1dd0e3e167c29d9142843f0074009800508ba05440ee80dd04ea1e840aa86fd013603bc16482fb055a06e403b80e700f2114462a821f051a10e438485d9140a1c043b1821b843639da17dc0dd000a004c00e80bf252201dc31680e714ba081c390856681df0b24228801306160a9c92f8a5d040e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23c447e88ed11fe240447b88f311ca1ab4365837b01160f4c45c888b21624f4496f86410bd623e49ba826909860ff42f140d380ea001400c82370b52136427187790b02110c03b806108721d4c34b80e511c226444da89e7138227ac36580d30d4e125407c842307a6424445c84ad0aaa156c7d88c390bfa4a62072c07500321364271844300ee018407289831352073432c40e580ea1364221807700c200641df80db028d034e0028019046e1d4c9f0808b136902860159394813700ac81440638032034a00fc005003208dc3a9841d003e145c2ed80750d421b0c36280630f3613c426c844300c21d52031c01f083a176c3628419000a00643158100803f042c2218077000a006411b801f00c61174228924d0026007407480a10b5e026c2b340a1803a004c0748005003208dc22e8451249a1e54072808902a21f6c04dc4510026307200fc10b00c6007c009801d09ea2aa404d8fff19da08aa04dc10b09de13d40028019046e1b9c3728cf100c61174228924d08be107420d87970c76411c93782b5003a004c076845d0655018e20e90330d86001400c8237003e004c20d80cb09d62aa422184e309d201843ca879b1582411c315822b00c6026c24983bd12e1026e00280190761022e0028019046e1d4c35186b30dbe0dec4764063800a006411b87531322273447f893113be25f44a581d304760f3417587fc8033022c031811d0f1601d422180610032134c05084eb0ef61d4c002845d08a2151c0df809b0d46050c0e18fb102e2161c4dc842311e9070e0458063023a1dec050878b00ea0064269809b0d46110c03084eb08721d4c25284710b16070a0a1c08b00c604743bd80a10f1601d400c84d30886117400284510a8e050c784808b00c604743bd80a10f1601d400c84d3037e110c22e800508a2151c0a18eff0116018c08e877b01421e2c03a801909a6026c351844300c213ac21c8753094a11c42c181c3a05226e447a8035084506fe050808b00c604743c5877b003201d422184d308ba001422885470286115c2ba81c3037e3c420e1c08b00c604743c58075014211743bd84570032134c2ba8fcc837f028422e808b00c604743bd84570f1601d400c84d30aea3ee40458063023a1e2c03a844300c2006426984eb0ea602840b88591139626e447a86a30845050e22e84570aea00740ed80af040a0544693411d8032028408584eb000a022c031811d0f22117c20e801f0026106c00e81430d86089482380e7124249bc144414388ba028400284510a8e006408584eb09a6022c031811d0f22117c31a81bf08ba107420d801d078a050c0aa8151208e076c36389650a6623a40e78f0a82870ecc22e84571fde050c4ba897703b614cc2bb89070aa23f3a0dfc0a1021600140458063023a1e4422e801d037e076c0a88fef076625ea0dfc0050bd20c1c04580a10216018c08e879107ca007c009915913fe08c498a89d2823b13a400c408b8032001404589e709d2042e00280ca8117001405089cd00321b6c03a810b155213ac49888ff06fe047404589d7141a230c3d384eb11fe110c26980611382048e0e78b0681170c4c22e8451083a007c009841b08ae40cc31586c30bb6110c0ef84bd09a650d4208840f01161dec0ed90350aea0e4a08ec005014211742288546821700144f140a1803213942718074811313ec5d486e88033117c00f82ff014200641f2800508ba114420a91310efa048c2a08567000a006404480a121760f9420783830716117422884150efa150408582a908ba107420d801d08321b2482381c28217513c20c824281bf1a4c4da85311399028622e801d03b6054400981e101d2001422881e70a820064085845d003a076c0a88fef0026078407481e70eee0ce408e80de8113006400280a121761144002845d0142022400e81db02a2004c0f080e903ce1504085c07503ae385206fc45d003a05442288541136a25f44e6891b20f625b2050c45f08a20c4c183863a81130064002845f08a20284156863b0c7a1dec8598063070602244b640a180320f94002845d08a2004c00e9159014215042b38a1901d902863be84148033001406f810b03ce1e343c7807509e216a40e381bf03a202ec00c83e103c500660f3801908ae02841f181e38246159a0e8c45f08a240220e3c44301620c620dfc10b000a037c3c6807508862e6c554878f09b2168c0f3892d13c6358c2bf4123802600748ac80ec82170014065810b00ee110a085c00508ba11442a08013003a042c07481230885042e221814f021641bc002845d08a215043808e6902ee38aa0a7c013003a03a2085c00508ba11442a0810b029e0e0c06f87910626117420d8457081e0d8c1f1857b1eb1053e00280df08ba11442a0810b0f222aa436485670146053c741841883070d5c404414f800a1b2434382830c564b62085c00501be004c00e8443021603b409186e50872001406f84430f1601e4085814f071e077c207414f800a117c228801f00260c1c05880ab0c761ac411985e905ea014c6a5412388ba007405781db2971042e009801d19d903766498cdd02be327204dc6b9137d001604d80dd08be007c0858183038e0bfc04d80dd0216060c0e3845f003e535404d80dd0216060c0e381bf081e24841aa835708a2004c09192910116456414688eb000a06e403c80770092) (ReplayFast.packedGroup 6 0x10ec1a2884f10624714a268d9085ab3b9c16a82ff060a05ac744430584363bbc6db8f0b0876014496992d1274a3b5217fc21b05f74a1c05e4019831e006217ac005207207c4a1a82d726922cd48d242eba9460a5c60242c79b7a3c7c028843b25a61e7c96882c7109e0ae4a4b881885ab3b9c77982c9843636e421d86271e350b1e3138edc851352c4144428b9b6e3c34465929b0689086e051815182a2326a0f0c60727850546779846f087e07840148151043634ec14f8bd884eb4b1c78842378052012c4268147039b213411b883b0d9e505a0a8cf190436078477981511a7610fc13a8db882a307340a88f1b050f4ae42e0947884ff20f48d9884084eb4e9c134c7bb1729094624185150b3a441210dc1e11de6086c237843f04a2123a10dc21b1b710996014884f109a21444189081084e109403381fb17d1094603f8029009611bc21f884f109a21444188ff51076051c8408ff722a2505c97d8067047e0f6407e86cf04c20d3c40f886b112a094432287f10936155c2624251910e109a125c55125f5089603f802908de10fc427884d1fea20ec7fb9151282e4bec9c482c30c8a0b1407e826110324954112424380fe11bc427884d10a220c47fa883b21023fdca0b84130c8a1fc211cc1511e3508de03f8029009611bc21f884f109a21447fa883b21023fdc8a8941725f6019c11f83d901fa09843f6881f0fca22542f285b710324c1c285819684631f549f842258fda142c9074221a72e1f5210dc0a70399081e60d823f087e4e243e9837d04c907f60fe819683c307840e68ef3000634ec102ca3502a230b20d8c1b1115d07fe28a82f1090643fa0f0cef3000600ac0f041fd8fca219c26241e588de10fca1190290f3e306c9c485b30d5e214411d90810ff60df42b241cd839a3b9a0ebc5152555073677981cd03ca4fec0eb41e5887e00ac6f188b100924e244268cf51fea232c12d41d783ae01243cf884d1fea232c6dc41d788de10fc01594232712171412a90eb03ad07360e68ee683c70d3492341cd839a4fec77941cf855a3e4a0e6cee71de6073c0e6800300820ad4a2141d1a84640a435791d4839b3bcc0e681d11dce3c64458884f0f763e7c69d41d19de60734237843f03a200a49fd8ee90b9a508a0e8c1d11dcd0786237843f037f06fc9c441d388de10fc83585f703f907460e881d300561904025846f087e4e244588c1b04c6213c4268851106220ec84092fb00ca03e40efd0432845075e21f804904b636c20e9c02b087e4e244588255109e21344188ff514263b7402488cb1b610746237843f1e163b8c0158b572712508c1a18ed4839b3b9c77981cd039f00ac237843f16fa34ea0e6cef3039a073c2378029087e4e24317825f095a513471041cf80524fe477141cd8c263bcc78481c7805611bc21f879f2712508c8148c1b109a214435784ad0b6620ec84085d125f6159444480f906fa2f0a0e1c46f087e1e7ca1190291836213442886af0b6608ec41d90810ba247545b88565110603e443041bf84aa5274a11415190a63bca0a7c6070515051e18d831d0f39050e1239058824b00148fe41238e4238241468b5c823b0a54515410f8d86444a085d4370a360014064803f02a22e5c0de9193234504063548f61088232ca079d29b298903b628d940881cb00141f58bad20ad037e40182c681a7262ca1640cb800a092c128802081170c348b04089800a44bc98b874c80db10fc801406385822c34465401f8bee301430e401d88de28fa00cc583294d004e2378ee5107e10ca002c01f000a004c00c82370ea60074036806309e213642778643088501d67d18f191c0e3f6ca498fc080c700640028013046e1e5c3cd86e500ea107420d90470672018a03ac019000a004c11b879b003a01b427a8b25029d007600284390195004e0028075011600640028013136a0efc4c140138032022406981cf003a044400980e9000a08dc03a878901be032c22e83a708ae137c2ba84510a8203b407283bf130903b64f587dd01b6399a072c0d300ea001400c82370196137c3c483a7077e264c491834a81a7001400c823700ea1e244c383bf1399022e27480ca8113001400c823700ea1e241d3845d08a2115c06584f509be13a447f88f5120215d4479924d11e214bc2a78fcc80eb001400c8237083a106c03a8aa90886018403b80d30f2a2b0404480e5011623c447683b911d21b1c823866a811701d4554844300c201dc0698019000a08dc3ca8ac10112039434b80ed131e261c4c1808b09a6230c4c287a7024503b603a8aa901a6006400282370f2a2b0403a844300c201dc04483bf01cb01d400f8019000a26444da89cd1262279c47f89d709a6074c1bb86a5138203e432840898032001411b879500ea110c03b8061003e129427d808901ca26444e6893113ce23fc4eb891b039628341bb80ed1185039603a844300ee006400282370f2a129404484fb08ba114492680610ea6039434b865d01da230c9f0898f125e272c48c89dd0a5e4bcc367823b1872043a076c87d0f4e001400c82370ea6106c092811f01e603dc25684cf122215342cb40e580ea110c03b8019000a08dc3ca84a501121174228924d11da23d4471852f03960ef47ca8fb11e124a240eb8d7681a701d4221807700c22aa400f8005003208dc3a9841d0ef2138c2d784d901a6)) (q (ReplayFast.packedGroup 6 0x18f21b2c03702320fcc1b2845d0b2a162c70280a319cd117601b843b055a50dc30384671dca213c42a8831108e109c2e2863d0e124a1c1b5845d08c6029c63744639f0a32e439880c488bb1174a4f816f190d11760b78c7e86d705bc6424365887611bc043909b036b1674233845107460ab4303925b234e1c6c46e801b03ee48bc34f836b06ca06d486f43f3855a50dc1f9845d014e118c053803728fa045c6ce43f38a4e15341f9447780c210ec2d4846f1dca51f4427884d022220c441d889d25f6129494044638b2a162c702445fa73249b222ec52708ba10bc1f8c46f0b160fc41a2442f805210fc237947d1dca045c4278855109a21441f88831108e20ec8408b6f113a4bec03685cf26523e1484384010e6222ec217445d88ae16542c58fe088af00a4025843f08de51f40098ee5022e213c426885107e220c441d908116de227497d80670b9e217a228c7231fd9112e025843f08de00ac772801328fa213c4268117106220ec44e842708621abc9224423a2a23fdc0c082b90cae055a08ac11508450cce1c18332885f131c3b54423884610ba0a5c4cd029510ce0588f80885f000c1458fd4885b120c1ba83d2884705dc08c441d89120d4220dc6cf0da210ba20bc483173a43fa209c1172419103e4298cee880b10ec025802b28fa505c033903f084d081e028906b109a4b447fa820722a10f0e015947d113a051c91f812684072274213806d256a1ec2100c0490876329c79382d91b8d04561e18405022a02c40558d010232164421d88ad294e52f40af8d1503024464694411b801e4a1208ac119080a0f0c100800318b600a4025843f22522144840806704b2213441d94170bc23fd42c8947d022a046c5a48b4d08de080c2078d8921564ae444a8d0126e2207a207cb49169a214c1218d00840710ec982803716fd080600181190b22021c21d88ad260a00dc221884f109a21444189081084e109425280a704024a5464042018b8a20ec23482b308de012ca3e806725f60444100820303f612fc49d8a8d0f3a13f435d80c10da6417c33a9208880b0f0c20280b11aed10161e184051aed0dee241837b07a5101608c843b014e37ec0018cdb07ef01441fad3a107e71e7c1f8c02b009610ec237884f109a2144418883b2102227421392fb2832489c2e78c2087db109c1f4c5c507b711a4303901287a7120c529900f06a10f36384900a8787046421d83cd0786000c01b83d31aee22b49828d15109e04ec4188425094a345401d88db1a390f4e21d879f109a3fd40bb8469014637ec02893a124223f341d38ebe879b04640bb83c31fae35dc7bb8305014637ea1e1c11902ee0f0a1e5c08125150f0e3cf8851210210ec1e183cb079a05bc63e43cd809640149138e4487871e7c4289081289a0f0a1e5cca71c6e045c2b243c39aa635148028c58877b11a495443b989060dd208cc1191de509a6134884e83fb17dc028807f08de41ac07d92d1299a213c42682c51d1a3fd441d850722a210c407e81fc80af120c1c84005800a015a1dbc0050cc10ed600291a2849300141244107800a041a1d9c00517a90ec6002936c848b001412240e3800a038a1d5c00523b50ea60029014874f001491543a3800a495a1cbc0050de10e4e0028e868723001489a438f800a48921bfc00521c90dee00292f086ef00149664375800a49821b1c00524810d7e002900686bb001480b4351800a118a0a6c0051fcd00860028020811300143008055090e405416e8f45029a447c2e086670cda19bc1f8856f01110d365d08f0e840b08141469288840b4b5c0a8c84f0f3d04660a88119040a0d321a7c83109b50d36018843b08de2df47734321800a01540f882ab207250d437841518642046421d91f902a10d2e0028bac865710ec8fc4119823234ea190c11906423b4418f8d3086430c849448d3a86430a6c1478d32863f0a54944431d8ce6447207dc0fb20d50c6625690288233046405881508233046477341eb8c0e10ec237879f2846213c2e2800b03d618f2185c2c125a10b262c4901f2212124208ccef305920c2c08c821ba2820ae416a8ff68233001421d821b023202f4164830b05f6119c30692cd06324b4c78c43198876014403f846f1db62e8c5d38ed725a253043cf82bb109a3fd441d91512392152c54485571d1213042a89299246a0f547078e1e860f47a4426430591960b5694d879e858f07bc171428b887651920cbc0372845046677382d5043602f408c828b060a0b1c779843b08ea1904247884d1fea3fdc15c914108ea123c4268ff522a220ec54480fd0a961b3c7fb82bb07b2213c41890b510de24d40a283070e2644b4311844b0bf217ec855888d11261f9c0cb8583098214dc3578877281e2e8a183cedb238a18bc1888e2c858f001401c821b1b6636ec237893508761c4c969848f1b62213c85a88310c4647142e28d9103e243ac0648b688517086c1458319058e2eac77b82eb1de90b1e10d831900fe2eec21d879f109a0c1c7fa915111960b1c0c0918c86332eec6d98dbd1b760d1417fcccb2945046616a82ff1de610ec002846924563c2413a884f1062513408c4313a5364b1a188c4a5061b04ec975430b843636e217fc21b05fe0a2c779843b289a0c1c8358f1a860f213c42688311fea232c8e28e2e85172eec1458eee85ff2eec10d8db31b6e) (q (ReplayFast.packedGroup 6 0x4d605981df289a3f5466d81c101aa01247bb81351bf608047eb4243a24249f20efc0b30382513402482431c0e31bc6ec84db03bd090e0e0944d08de01fc28b802b0f3e4e2c60d941b284640a4296823b0d9e129c298929907aa090c283420380564cdc101451780a232ec674830515924b4467593a50005141e03f8237038d13f66ed8c7100da373227bc04918cd13d69c2946e893f2b2463241df88de123c426883b25f6306c4289081109e20c40159419271203e413181de840319043098ac9093e0802279c71328e244b2276c51f06a113ae46584ab89561f1216cc43f1ef60b646ff44db810601d4052843f20d62144840884f1062012c0418075038200fc06a813501f607f426d8ffd1b49136e21f84c385fe41aa255d0b5294504d621f846f20d6213441d92fb10a242044278831095237540158425084e50649c486af265203e41318134886710fc835884d10a23fd484088cb00da071c6fe43c38056306c9c4825f0895086e6d092111c3901d608c84ab022a01d410d9457260a21347fa94eb1a0201440af93a11fee34a46bf82b9207210ca0e9c1190956164408a8075043611bc0e9807f00a22d3462d843f22524a5c9d0884f109a061c0c488311fea20ec7fb92fb282e08fc1e141d38956045403a821b0c8207e408c8d0118b644a44289081109a20ec42788310b22074c30983448957045403a821b1aed10ce235838e843704640bb821b0865127e0288457a74a4b42219d1671bf506fe01581be880b01246d541ff8a422dda0e9d30510a24204426883b109e20c421d859100961014015889d282e109c03384ab294901d608a811903fe01d40e981771aed074e0e98118885f32445a38e1883a7184c151807f00a210bc2c88b55086628f49b7884f109a3a347fa850322a206040e98457016222b47244457a06a16f475041d38b224dbc4268ff522a206042fb846f10aa22a4324807f109e3a34281805116aa074c81a88ad095232020e9cc911732074a219c59100a23b3c21d88ad294e4e8473c818122323f72217cfd7081f0c142548f770162336a151c1771bf5037601a873e80eb04540ff807503f2046404380dd012a35dc6c494571a0228f4a498d570386314462d40dd83f236345a88d791a0628f402888ad1ab24d7c0af8d171b02070c695804318ba032415181f1250650d48bd802080eb037490f843b00e9037608c842f081e487c7f180dd1c0e28f421940dd8b2231c4a5388ad0302037488c8c82881f10bc6fd8fd719b602c41828f7686cb39141828d9883ff04640bb811503fe35dc2078364868b0d14024436586ca046422b921f08c511de0158b6e88af115c0518cea88af44a4426883b282e07e4225c02b087e11bc9c4823b03a10d961b281f902323f342c580a30896336a0ffc11902ee04540ff8d76885f15340fc81c283ff07fc207c61316c50d9630984631fad07fe2a681f90386487c2074115823204541b2801307ee07fa1a2c2e5080907fe0438d87000611941a285810b2a162c6c58d7f0cde07fa1a2c03708ca2d245a6843b0c82149c2378ee5093e115c427884d1a02316c418881d07520d1421384250a06146c6bf85cf0b9234a40c2815916da157c9248560868b0d2c5cd401386ca004c21d83450bfe000a1a2c28b1a99004e1a28365022a004c08c40c59a5a44ac68c40139b0e014421d93a11afe119421d805108de021c28a80031b120c140cb85c5169e355c2ce8b891b16165499180130c5e215442684a5108e3fd42a08ff70e12191c062434586ca340408a83650006130c1a2842f0156355a217c03706ca0454293811909b6214c6aa8c530b1611dc2174345823204541b28003068a057452644e782de3452272c5950b1636121a2c46f068a2144840900518b5136e62f8d830b16115a261cd010746361a1fac4631b190d9608a8365039f0fdc0e743f1814e36720e7c11907e219040e784c307ea127a261c05108764e847aa8515090612be2ce801c839f014421d93a10c820d2c001849f0b2a073c7ef445d899e13e21f8c119000612bc1f884db08ba119c05884c289b7136c26ec0491c0d136e23384c3014613460b78d9c8987320463783a90a36056464843f18a4e19041f88456895f046425c803f1f4212bc25e80a3243a381a25ec03f243a33a2257c6410a4e115c2c085950b16151495d8fda838700ac0e1938889530c142fb846f087641ac42a88a90c9217fc015941b040d0d961b283f78516000a1b2c115036a0d9408c8fe3095212bc058852707ee10ec02893a119c6167421d846f0c5e1e7c252884d234e3fd49088c92895f0d947f183051f010fde21d83f689530c1421d805127423d547968fa11c7a12a40588cac895300d418281e487eb10ec237862f0f3e065c95a884c836b04541b283f50232000c028846f010e10ec9d084a9016218bc67084a5036912a621d811900a24e84001846f010e12a4182862f094a06d49438cb889530ab467580392885127e21d8051274200dca538ee50026061c427884d10623fd441d8425084e3fdc54485c9093708fc43f90630bc90fd61b2811907ea000a249c061011a02f21fac43f00a2149c1fa446390a601221b2c36508b9103e5cd840e88bb2d8c703440f881e01220cbc46f0876065a1f9c3fd08023e121b2c003055a181c233846f087600dc1b287210e7e) (ReplayFast.packedGroup 6 0x23c04d84a50a8616ac08a409b813613f401a91ba813711bc04d849e811f31849fd8d9280db023c036801900ca487c309808d010606d40e9c51b055a0ec486992bf0911023e036928700da019400c805108de023405e851b08ce18041a882ad243a434c01180110e5a4fd40c081dd0cb6023c2a192590f8a12942e28831085101b600c846718aa14f400c846718aa01b20dfcc8d003101b6028807f026a06fc03681d31e5a157c65e41d3810604540e9830519de2ca400c8065254e146c23385ab0a86129425884b7266a0d8ca608ce283a7020c08a801900ca146c23385ab0a86129499b933480db11bc71e8c831c9601b4a6882030e1506fe0418115038206fc00c80650a3611bc247884f1062020c08a84670b56150c2529334837f0064293813503d6154c2b54127809237f200cc4db0876074c59d8019037e049c02081f9026a020c03a81c1014a02cc90f8dfd1ef230fc7358cdd004e10cc99b8fd9084e103c0f88c55291e1714119845305b60b5c11783852825074e0418517010601d43098049037e37ec05781bf0c2601240ef84a905b208047bb41bf810601d4057808303a610ec09380a5046e06fc2378562837f04d423781bf18c108de028949125a108963a38668824f020c03a80af1462020c03a80b3010601d40528225024e08dc0578c6a846f049c0418075014a08946ea93fb044a049c0418dc7014a01d2112c52d010601d40578003010601d40528127026a37646ce8c6f238a463c03641278106049c03a41fd844a41aa093c0b304b6156c09382371eee0704028807f03fa00a47c1906b109a306c0a3853083fb07f4797423784b6156c7bb864100ca070403f8003046e386c9638f8520463df212dc0031592049e2ad812704b63c9c09a85611c89096e237855d00560c62093c55b04b607040468135058e10cc7af81271cf90b1e163855a84b7156c12d864107850b1e90e801121ba0ae47fb87c721020d9212dc55b0c820704237825b1ef2141c247425b8ab619040328469074e3ddc0e08507258e3df2093c05100fe1312032c0650166046412d8061024e04d4217425b824e01940588c9080cb01940938ea0843702bc0598c8a824f006464681270377070429d412782c6046405980650ab903760248dda80cb11bc06e848f00ca0464427812710aa435c0dd883126d2095401a8a12824f019406e812701460374237848f10aa435c032811915c60ae49b48255052e21347fa81bb109e42d409a91411862086a093c61305ca06e206ec0dd00ca049c0dd921f163d049e03082e5017903760dd81271d9a04d42378c910146096c06e8d8e84b70064032811904b60c14767425b869636b4a498ec68377019429d412780ca049c0dd853b05ca11bc12d921f0091096e70380dd855207c430388dd01ba14320ddc12700ca0b9400c8467026a14ec15481bb243e028c64141bb83e2367c63088330ace181c81c828906a22e341f3865b0d120b1a093c06502320b54908406583760064057846700ca049c62a804b08de123c42890810c260b94024802b07ee019c185825a824f01940dd8019015e119c5648c55191101960dd80190382149c093855327f60192093c1bb003202bc1728467026a31540f58127014a127a093c05106162b2409341bb837602bc1728457192601246d7830507851316132852e8377058c0dd445780321e7c861921d0022008c156860708ad06ee00c846718aa029409a8d9d015e04d40dd84c5190638f4a688e7c898b181c26241bb803202bc233813508de18341bb84c5190638f4739802b04be06ea262c019243a0ab40118011050a0ae47fb87c51062115e46e8624881f0ab41548f4e847b0ee45a94065804e012c061808108de0192089c4830722183414440659162213c42688511836002c41d908125f6019408985b9047a020498d87d110d222542f285f71d1a229c28884c4880b164408c43f79b464fec6314365a3f6000a00cc08300ea02cc1fb856d0032184c1b28e9f080a0c1402892d1274a3b0a1b2c613009237ec207836503f23ddc093c46f006a030c0288081024d0d960288613009204d41b284571cd90fde1fb8018824f1e7c96894232052213c42682bb0b8e4ad40058ff51076529c3e891c9151221b4093456d88de158c09a816b1c3115ae1458e3083d731dc5648c74803300647ea921f03d5159e0f881e08ac301fc2b043f1802207820f5c0191d7e156c025801907e202040f5855f1e9d07ae2ad801907e2030c040804b005611a415681ea8ac3012c2afc2650f3d0fc609a8e688033156c015846f0abe0c6409a8e19026a39dc0e0813508d20acc1f8802b0032533c4cf84270b8a163c2378151079617d431c86751cf5157e2ad802b08de0c640e081350a6639222aec1351c91156e0578cdb08de158c09a8c808aab12d4a344135826a512c09a84670aaa04d42338c55026a029429f455598aa14ea2a9c02b009611bc45893892052508c426885104c61abc41d908125f630f45fc455198aa373229fc467028114f6057853b810604520a0cc4323ca431c0a043ed90620fb2299c02b2712097c0e345318d9e0892297c2031dc904d6041813500ea02bc518452d8106145e0598074813f0aa40f8913d0512027c1a84135826a136e057808300e904d6041813500e9077e0248cb718d63374182820119bd)))) (q (q (ReplayFast.packedGroup 6 0x35c00994571afe4b4428a859d003901de0f58065011a0a2a00ec01d05725232032c1fd042601dc3098235004e070406b81f9002610ec23180491b0601942c582cb27dd01de11a8013004e0704109807710a6362203bc2350026009c0e083f5087608d403a802701ae004c16380f900ee035425c813b01de1c8419292ae81df01840e084e50cfe0fcc20a8add15c22b6c50884d909de2b7c0778ae881f3009c0e08013017d01de0f582c708de10ec3cf884d1076106c42b87eb10aa22a403a8235004e035c00980770e4216a407c9331094a151207cc0131a2901de0e081f909ca19fc1f9841515c22b6c572807900ee136427784e314e2284456f8ae915ba0df407c84950d4e131c8488b491aae34546c5881b117206348c182bd20a90b1e06b8013012907ae11a81ea842708d401381c10026084c3098d8908c63402109c013046a01d401381c1010e34042ce851507ea1214232845121fe0d44905821309624d7211ac01328ae0b1c11a8013004e01449d08d7e8597213c4268851106220ec8408344858f004ca2b823509060b1a11ac0d725ca004c680823500910b1e03a8515095d08d603a8027046a004c1a5805126be35fa13fc65b207108d606b801323b23402101c04308ca146c89583a9172e06f40f883b480eb009c0e0807480cb214c0a8402780ca035c972802680cb004c6ab8119046a009c03282030f3e21347fa9151030210ec41d8a89097e45dc0098d7f08761e7c426883b15121b447fa91510302152c427805125a20aec03f801308de4724260855710322d2469483d522563a9ca114207840e1e7a12dc5ab03da2f3425c87210e460cb485084fa8497160ca394235802635dc0098d5704060194009945708de123c426883b0a96178454486d1109e42d402892d105760ae430980270c1a4fac8968ef1169235fc26083d48407019400994570406361a103c84d1fea3fdc15c903901ad080e06b846f060e123a032c0650c260b1a032c0131b0e004c0328d0081f700f415582f480cb035c8ec80278026362403281190026009c07d82031a0203ec0098d870952096a101c01308de02ac62d843f1162213c4268851088620c441d9081113a4bec8b9941881f7004c024824b1aad009e009823505ca02b46808d871aee09fc009807f0bee04fc6bf8b49169a035c0fc843f040e03ec01382031a5108d600982c700a208d48068d87095635da163c04903fb004c680406580ca07aa0e6c2e3296e0d548c04065839a046416381fd00c90b1e0e686130232035c0fc801300ca071c6bb42af8dfa20ca032c065016a0a2e11a824b80260c1468042358026355a0f9c60509d9073e30181f2839b073408c80131b12073c6bb81fd80c2110c2d5802b087e11bc8359029109a2144252883b21024bec8b89418839f004c06b8613236e14cc6ab41cd823202a40324197819653b20a8cc5f0156341208ac4650c0219c416782a717a24fd4a6d8f930d7a17040fb81148283119425c884902810456167889906f652fa06bc197039e0454157800301ae004c6bb8b49087e070423780ad1a0205440e6848e82a3004c0568d011aee2d245a6843f038207f206bc1cf022a035c2d085150006004c14582351b0d035e15781cf022a065c00981c1000635fc06b80ad1a01035e03f8029009610fc23794c1084e035c7fa883b028e092c7fb915126c64bec772819303221b3c11f8557109e214440c90810c8a019c8558261237d035e21f80292982109c44e86af00fe012c3d8884d2832019c963826103f6054400580f501ae1264165424b9fea20ec1259150855f073c08a819704ff004c12dc0b518b508d621d846f0c5e1294a044203a06e34520e7c003172a1eec0a841978026065c0e78d5682431f5c09041cf8006073c1638202839f073c0cb82ae8407096c0e7833d087645fc0cb846f180e148c65d827f25f612fc1018f7702f6392411a92c71efa40dc0b48ea08407080c86a8f7c84b7096c163c29b2525096e0e7819704b60abe08c81751eee10ec23782050e423e1414d8b6684b7065c21d80a90a45080e21d846f040a1c847c2829b188d073e21d917f1f02065e00182af08764b4c10180130786316c147879f109a20ec7fa885521ae10ec01b81970b920abc12d807f00a23fdc8a8854b1512051c15d82bf0d9e179407e8895039e207a12dc203022a004c12d42af8026080c9fd8c5b0026080c182811504b702a468041d1887611bc3cf884d1fea20ec7fb854b0576074211bc29117b1080e237843b006243c45ec413fa60e2e4a097c13f025e457a100c3bf05dd07ae0098d8883bf514490d41d38f72120c0288ff5107640048a882b90302199c8519176839f09741fd82f2837f18043d641bb852200bc2c79194836b00bc09ac2912329026e012843f08de4e1c4588bd9109a0b9c99340658026316a00cc29917b1004e00c801300ca023e02082af28850196041806480db119c8cd925e80cb045405980138876004c08c81bf0375004e0368013014a3762009c01900ca02bc04d846718aa020c00940658032119c62a809b00ca020c0478013003202940e9408f8136020c04780a50025026e00c846718aa006404d80af039d026e00c809b014a073a04dc08f0032119c032851b010604542d58543094a11bc90e80232051023e036801900ca146c23381350106) (ReplayFast.packedGroup 6 0x2fcc0a5430f914a014a0efd04f27e1064e0c785832539052e2208029008e01fc2c192c7253a213c42882650322064c4189081113a109c83c84a704c209640fd87aa80cb0b3c001814b014601920d6c175023101960d6811900ca01540ae8ea8835b02a40a5406580ca05cc0674065829601940d680a9015634ec7848ee703be3c42183c47128450c16246884f1062471421283111c550bd601d80f88297052c167c0551f15052e943814b00aa04640b98d60846b19c416782a71132477c2e081f7192e19942418b872382415c38e85da829702bc0a5420585360a546e0420385360a54791414b80aa3e2c0a480551ac2000c02a85ab00620a6c6f2814b1f4e46542c481c786963e6a0a5c6010cde1c840168234829301546b0805521e9035e82c8664819f01546b040c38346052a044d17b019e0082032c4650a360ea202ac06505ca0a0408a805480cb035c90f830500aa004c04480c301ae019461a40898112004c0618d3702de344207dc16b1a45030e02a8089002603ec6b582f5018503ee04480131ad6030c5a08b4301f6035a061c08900262d045a180d70c02015468884650b56071c67e80c31a46146c0a48350838f476406b4149a3a20812061c0510a1e030c0c791c90f8a1f847a6814881af0154044801308ca035c183851b075233f418784650a360ea467e83a70406042c6da816f038d0c66232833b0d8e1c8c2a440d7811a022400983070632035c187c0bd01be09dc28d85ab05ea4ba425b844314620cec53183c1061d0c6694380d6860f0c1c00980df04ee022430080d71462110c18c828d2886004414683c711ba29e218cc01301ae037c13b830f855a28c42218a58860f004c04492871ad90b660578d6c8597119415683f12439096e0c5830e840b180415590390cb618e20e1d1270aaa096a044c3050112070c10282d900aa026c14a8a2b0f723fd409e85ab08ca45440c082cb0a362124211872d213a16d4252839b001e005498f8439222a01ea165c0510f723fd40098fb923923ad211ac4650c6a0c8c2a0408985b20154232808883870c1c01882050026000c0e18235052a36d48d79216846b08d40e1820500260a544408df0846b004c77f81c300aa081418380130062119414a8a2b0f723fd411a83a71bde485c15c82ca846b004c02a834b046a37ba0e1c1c3060f0c1c102829105b2015423280131dfe22040448df0860f004c7dc83058696015216cc0131ede0b6400991cf19a50bd622182e18b5607b45e6813709721c84a4342d98386020c05c42d596f62de434f42cba0723d02163c19d27d10af6064920685174374126c0112439081e2c28d72840702a40578cfc838f365c0518d1080ab004c7d88203011a071c02a821300aa071c0098175040d015602a81c7002635b401f90d0846b0144009923724223aca109ca3100a5015602a801305c1081e05a8efe80ab071c0098d6d016601520e3c1c7040b004c7b74203838e004c7b782871be1071e00981c701ae07960bf8fb083c700ec064920701ce0e0c0f441c7a43e004c7d88003250e334c51890050f6620c48e2944d1cbd070e8ec800281f30324010407780ee44ba06fc0df19a5038e1f98c251dc1037e9908f6e81af004c6b6409b802637c203bc36120b2425202ace5f02e23bfa009c05500ee004c25480de8027004c03b94b501c501de02a80770026009406b81f90136079203bc05500ee0b94009802501ae07e40f240dd815a046203bc05500264b143dd8a2b01ba01dc02a40dd852a037203ac2951f2d015603a80f900264a4c0468a3500a210ec02a80df06160a8465e40df802600c421d80d703f211bc3cf9029287e21343578ff510763fdc8a8854b07b208fc8ea90ab0032037a07cc20700eb004c21d805508de01d4126803103c603e203ac43b0026035c03a91b700a501d600981c300aa01d4633817902e6059c63b8119227e32420e1c1c30406071c1028013011a28d421f80d703f230045ff929301224e6c1a742058136004a101c1c3011a004c0e3843b00a6004c018805501ae11bc65b801919ba40e415c8295242d070e0e1801308763eac0e38fd5038610ec0098053236e035a0e3c17f0025070e009846f087600c40e181c700320f440fec17f1ba9071e0e1801300ee05fc093407780260cf403b801301ae07e40ba81c683c7006427b41c3802601540bf831f196d03e60248c7080ef012c0098031087601f406b81f908de123c814943f1836213430a86af0d9e112c2d9883b0386078c9a6405581f2015403b41d1897207b42d584fb088a07a202ac05500260a8494940e388de10ec309803100920064291405580260cac013c055004e3e0418284dc80ab10ec0e8843b002600c40c680270c822cec06b803d08de2f64814943f051a12942e281f1207220cc02a9221045d015602a803d03e2181c190823301c61a4446d8b8c83d712241ae418d81f206320e8d1f9002506360c680270c82004c21d82050e4219fc0098031087611bc5ec943f051a171492c418d9706004a013c02701f30cac00940ef887650c2002c0052691009e0098077004e4a4c14a8f80804f004c59d80d7004e30247c1817901f6392203bc01300ea37640548173023101d618f801280cb1804232835f0405009e009803101ae07e40e8401d812a3142009c077004e0194028935f00ea)) (q (ReplayFast.packedGroup 6 0x40e4415907705f246120e7c1cf08ca08de30382ab0c75073e90f81cf046e262c017942d2071091e7e2821980263e9a0e7c247055608dc01781cf207207be34194b6839f00bc31b85d5039e470c90041cf846e02e40e7802f0c6e1754580826d043220cc81c83e705c601640f782f5050d09b611b835f017108de05a8a3106ca004c18f41cf8c6e3f4c82f93b9046e00bc31b85d521420d4c1aa81ce846f0d7405a8a31088644e4021823704da0774a5c426d95de2b6c3b28af2848f11a415a942a843b1d3c3a483530d124282108c44f08b507861df8832839f0b8c81c41b18b4652aa0cbc44108ed05361558566829311940f04113871e044a087c297079104261c98320801f003c1d340d788c20a22044c5d3039d01e603f94e080ef1b3c1ea406f805e47da02ac07f059900be017921f00aa184c19c814900de1c841bd406f805e487c01791d900f20d2c03c806f078600ba037c07908ca00bc0378601238d01be309805506720524037802f0c66003431480d700ee10441c1838b227101de02a8089016a01da03cc33100de184c02a8339029200bc03c8483021e065c01e814d036209ac0848c032126182c1b141b1829a0d320cbc10f0171053630085d30baa18a40a6410f80f2120c037802f0c0219c41588bef021e00f413780b505fa408433385c104550536318842c80f3184c02a8339029200bc03c80b9007a053411a41098716065c601830307ca042433241978c0247045f78410829b184c02a833902920abc017407980de00bc30086710562043c13780b500ee47041168bef204101de017826f007a0ac4338806f0c26015419c814901ae49fc810822b0b820bf4332406f80de01e423484830c26015419c814903e60d2c017804100ee0d8a03cc06f0696184c02a8339029200bc03b82d100f10426852868b0d2a1c9a03cc079068a00ba03cc06f090601dc30980550672052401786010ce20ac403c826f27aa0c5411685c10d820ecc331407980de120c300867114a600bc158861300aa0ce408780ad05a64ae418382470b7e09b40d8406f805e01bc03b860102860f0c02a861306720524017806f00ee010411a406f805e476403b802f032e11948de861300aa0ce40a4810906c202e403785ab017501be05d9097043a08440378079029a0e9c13f436180ee00bc0cb84650c020f0c31c4197805e47640cb861300aa0ce40a48077005e02e4168c03d046b20cc5698232838700ac3794197821200bc338826f1462110c0cb80ad06c1065e084802f04de043e518805506c90426017807721d600bc8ec802f00ee0424087414388d23d72087c34d0171042603b861300aa0ce40a4802f0c0219c415891bd062a47048e98f3508d20b44169927f0212198c183803d032d01de30980550672052401786010ba617543148631085a01da084c055016a0226518836480ef184c02a8339029218c4314802f046a01dc1cd81c3028600bc30980550672052484b81090c5208d42e985c5015e0abc38d810f07520224419905707ce19921d4cbf517622cfa087c439266616ac09e8501021e09fa044c08926fd070e0e1802f0c26015419c81490c5208d431880770737487c05d41c3805e184c02a833902920424157813d001a18cc2d581c303e247fc1ac91d0855f17541578726821300bc30980550672052431482350c620e6c03bc601090e0ea403b81088737487c05c43618b62071c577433996763032138c1191dd9085619c8389026642b206bc36107ca0f8406b4089807a09c410a808928d504c609886e72159052601782ab029109fe09e84fe8293052423286010c7a0e6c232860104fe0d421cdc02f0baa174c02a839a84ff00bc232827f259d0f0e2328601106640e416d865b23c20d421cdcc1922ad05261cd8148877f0dcc89c43ad87fe0d3a1d3c4a1020d0e6e90f802e86f743d46b04107820e133a1b2c0531ac1071e0e3836506f64a8477e438584b62d7c6da42238a3a088a0e3c1c710b23c121bdc58d0b0a3bea1b2c595174216247834363905608ca1afc03d22710d76007945c869f2b2c55e83ad15d50d3601e911a868f28ac6b94345a3b202e2198d1d9005d0cae021911a864b51149ee8571049d07960f28d6c846707c4155823286470cc489d428786460a1c6be432382fe059c76240fb95e203ec6b4431f80a635b2103cd69040e35aa183c31505a602da16ec7410b4e1e62167caff15f61d74570428782d634ba11bce6f1a3605f46be4235a5ca00ba0e3c3470699064e1838f2880cb16245ef402f800600bc02a8065198d00be017806500aa08d413b8a3108863d9c12f828f228d052e0c9814a837f32dc0be8c76822b2f7ca1185830b1e11d4702402f859e00bc00140cf852a3ca2017c06500aa331c0678065146200bc02a81bf08e200a408a82371ecd06fe0178055038d04563098b3b022900be0178002828b16bc705402f805e01547ca402f819e05140328055050e0c7c220802f05ba163c02a81be85bb015403280cf028a0a1c18f8441005e3d9c7cd82770886097c53a85a5017d00be01784710b06080c85f41bf85ba06fa18fc055198d0516032814506230b9405c41bf9f3606fc7d3414580aa3e5403280551ac2051402a830f82d23aa20a2c055028a0c3c7b18f6502ea05ec08c90371c81051619e814500aa0c3c6598dd31ec6) (q (ReplayFast.packedGroup 6 0x33c054873108fa16240e78b11055611944199259029a08dc37e80d12221089e04b873108fa16240e780cf001a02a40f5c17f196d073e01281bf8922213c42a87bb108e021409ac3c707761da204bc27f012e003401784710b1204d405281918026359209ac491109e1eec08e40d388824302067c0ad0019025e006802f015a3e0a006c753005e073c0678097184e3ef46f78f6d001a0b047a083ff051e08b46b580af2746334204bc1cf0ea600bc04b81350e62064406983ff05164f4c15682cb15da434c0ed872c81a71cc43a982270ea600bc1ff81bf27a6034c57641bf955e32545554191826a1cc404b8469019e073c3a9802f050200347928191055a5134165884b21a6390c28d872d06520c640ed8a9107762afa0c8cf6b055a0ef40be8e42826b025c06781cf0ea600bc6198f73001a3d1c09a80af19ae097c14782ad0c0e513490e82cb1cc6004428d832924460c6452a4135805e3ed40be944d1cc5025e0678753026a1cc40df823503d6064467e83ff04ae0ae4303802f02ce36a428d824b012e0fac0ed8aec84af0b4c67e424b8a3607e4017912b251a365c18c824a8323033c09a81bf046a07ac23e87310ea60b040c883ff051e4ed40fc802f0302063c691851b22564a3418c8d1104970fac13641eb8ea607ac16083ff045a2d040068d42845b0a541164235837e04d4067823510421cc43a981911ad2081c282817d0e224ec468888d911ae21bc7fa8537220e03ec252942118ad0646160847d0e620cf4148921b282a0dc43df87b904ba095c86b88a91fea0bbc327864d1e860fe436785b70bce06448df4235819e1d4c11a800d1a8605fc79f4235984605fc5a041eb96c200346e241bf819e073c0df8d51005e059c74e851b03d506fe0e780cf1aa205fc7b5413584fe033e0e78753005e184c59d800d019e04d405781bf046a0ffc1258dc918da0a3c220825f05e64424835424b973e338211ac4731e52092c65c41bf9efe3d5c7018ce5006e11049f94193859a215209ac02f026a1cc40df81930b12086e3a983ff0b5609ba0c9c7530c262cec00680cf015e073c0c98dc118ce00dc220848b07da213a0c9c1cf0ea6184c59d800d019e06fc09a802f015e1cc4238858908d21d4c248884d103a40940c98289046a086a0c9cca1005611041f48192846b0ab411a90d30563077439641bf826a033c0df873108e21624234849110aa211c1ff83cd0ed107f642293b0837f073c3a986131676003406781fd05120ab405783bd037d0a26238824a83fb3c9c9be884f10620f6c2e2944d1fd638c209ac471019e1d4c3098b3b001a073c0178135015e07f46e78c73049700dc12541fd805e02bc0fe82b10b1216ac0a08289190a0ca41ff8ac306662b82158c471195e0a6e015824b88820fa4a1141fd8b1237747978cbf253a06040c7828922563a8a09ac0cf0ea6184c59d800d039e00bc09a84710ea607f416482278572082623482ad0c0e0f6c31d82090dfa41da0fecf5126fa213c437871102d6092c74c817d094a4bdc71f41359892377479780af0535033e09a8d7f039e1d4c3098b3b001a07f409a802f1fba089c70082c105a60b04067826987fe08b68138a2a844f35540a081791c8d04d63a98613167600340e7802f0b1211c409a8227045a42f41348d0084df2bfc64a8ae084d311c4168422d805e073c3a98613167600340fe813508ca08b467c873108e216243a98491109a20748128d1f0b5608d657f908b286508b611384710b1209a42484227805e073c3a98613167600340fe8135045a089c0098d40844f11c42c48491109e1eec11382051455089e2388589092221347fa884f0f76004c1608203044d08b609a87310b1211943a98d3f1b8200c41379194826b11c42c4822d026a0ac2116cf2f1a9a373c01882b483fb1d4c3098b3b001a073c01781fd045a11cc11a82f51bae33fc6fc858f21790bd67be8d7f05820b4e90d87bf059b435c80f42359a8e05fc7a5422d9efe3d5c6c18fd10376380a0fec58908e2073c166822d03fa42f468041fd83fa33e2116c2cd039e1d4c3098b3b001a08d4238822d05a30b04164422d859a00dc0e78589045a0b3e0098d4e859b1d4c3098b3b001a0b3467b817f1b8d0b360e787530c262cec00682350e6211c42c482af0922215442688471fea403400082cd27623512166c589055e0ad614a9194855f004c791423588e216240178235055e0ac66ee90bd1a090abe01781359b1200dc2c4813500263da214dcc0b1ef6052c65f428980fe11c42c48441008e43ec22f82651c9908d60098f3a839f02cc11a8d6d046a00bc0e7875305ca0a0400684650ea608a46bf85891b120a1e3989310828316ac0a04235839e08d49c9831f08720b8213fc02f1f8509be146884b262109b61948ac6846b02d4017875305ca0a04006823500060a6c7ee8473070e338211ac0310b12000c9648c6f045b0a6c8ca42298dfe1d2484591d6839f02d43a982e5050200340f28229039e316a114c053088251d20e7c003259234046bf8d77169a2d240a54149859e08a43b3875f16050036136802f039e07c441982ab20721bf41f394b705c60d9c1b48355045a49640a4800d01a20922116c8330dfa08b483b8234845b20cc37e82ab20ee534c1164235808608d2136c26d08ca00bc30392c1083909b60e788330dfa) (ReplayFast.packedGroup 6 0x6940dfc0df04ee106498a8a80819f033ca6241a59f6206940bb8efe834b02bc08e4107893a041a08ec1e5021204d4238803100260474a714143828601e20a9c0131f4505460098f94828723242ac8f42827f000c1948e68826b004c6b0411d8b063e52078cb9709e9006e08880f0801f006c007411585260a646a1410980523ee206cc5cd006e007c92e831706361fda00fc2930b9a007a069c4411951013614c85f705821204a0f8a39201a23244658f43275a192c11d9375009a0f748df40d19e86033e3e68054817f00bc7d2409780263e92032c753001a019405f80d1012e3bf47b68403019e10540758469055a053454b828f1e81033e77e81c7019d025e06880bf001a025c07580d10596025e00687530b62025c2ca80d9017f019400680bf01a20acca1b80d31dfa05bc72e40d381a202fc159943708ca0194006875301a6042428d8d3521a61cb405394d9273e41240a98401152e0f0455e4109856650dc0ec40d3801a0462068c0651f72019404b817301a1031601580c481a3004c6af40c58882508a05fc00d0ea6071c2d880bf012e1d4c2008ae105fa082205fc09700ca05cc0bb8d74812f00347888065801a1d4c0328097017e0344062841501a603ae156809d8a36423c86980bd0e5a02741d840d38ea60fcc15684650ea600bc425943726863ae40ac8e6281a302fc04b8065001a1d4c0178401018a0acc0688731014e119401782b3109650dc8b1851b1a6a434c18c872d29b24f1454c83c1157d0346a1b816f1cc50316032949b012d02fe04b80651d09025e0068eff00cb00343a9802f00ca0b9404b8469017e100c0688731082a0312068c0bf0026025c01780d102ba3ab4a25913281a3019405f82e50b1200343a980cf8b62036205fc0bf0e62003404b80650ea600bc1ff82e5082a11a4062caed055a212a05fc00d012e0194238802f017e028c14d8c9e817f0b9417d409780ca0b942c4800d0ea600bc04b84650232100c9bd8855108e02fc398949f0e1208dc20a822915d902fe9bd884f0f76004c017811d1ac9025e03282e508e216240068753005e16c405d811901a21cc405f8d89002642f40b681751ea239b4608810880cb00343a9802f019e025c2328065059e04640628119005e0452062c731082a0fcc576874f23861bfc845884b06a618d4937814280cb0314053800d019e025c062811901d600bc39880ab0ea60192062c09708ca00343a9802f018a0acc42580d30e620acc551858908e212443988855108e04d2069c2b3286e02c423284710b12034c248884d1fea04fc0b78da0827f500c1b540d39b7a38bc0698c9e818b025c067800d005e031469d82a7027d050e200834e81a316243a980d0827f1194398858908e2124442a8847080253a43b440c588e2162469e8d0509224d7c0c58857008a011c3f58c5f080207540b7815d022234640628d2d007653649cf80c907564cbc9034115855a50dc0b78e4c81d70234232802f02a24f940cb40d3888201fc023865504ca34d476e4097819e16240068753005e16c404b80d30232036620a83f315c1034e2c487530232034c39880d1880209ba04bc5890ea6025c0688f7b02ee3baa068c589138e1d4c0688c491a7a3c345e78dbd0162327c0158441029604fc08a8edd0bea17140a140d3a92a029c06c40d181a6034405880d982ee35ea069c4710b1243ec4268ff5280605dc6ff40d182ee337a067c00d019e00c439884710b1206fa067c02f02e63c6a04bc73115fe3254845821d29c900360068fb9001a00a60098f9a801b03440698465012e033c17280290e6200343a9802f014a44fc78b83eb07fe2bb41b983df08222b1c1c680eb143a036468840eb87be00bc1f5829502f208d418182ab01522a1c71a825f18f503460698465019e1d4c01780eb029a03440698465012e1cc401480cf07fe053457682cb1a46058c7958d1081d7034c2328097019e00a43a9802f029a03ac068c74f238632543a4908b06a60342075c3ff0e622bb479593a881a7033c01483ff01a6025c1728731001a1d4c01781a5014a35a4103850527621c4446c886f0a6e116425282c7026e03ac1f5837315d9069605280fa81a7025c06780290e6200343a9802f02fe2bc4069874f238632543a4908b06a60b1c34483370759034e14a8aa305563cfc7c391cf0152333a068c689066a0eb2067c0cf00523dba032c44314622bd48e18c9521162b32014c0970e6200bc2c48029043600a404b800d0ea600bc032874f23861bfc84593d30152069406885890e62004c9b781fd1985034623e802b0882508c2e2821121d1019601480970b121cc457f81e707fe2bb2014c097001a1d4c01780d1006e00a423280cf044e1bfc84580a90c6a171408080648053033c014800d015207ac0528c528053034404b858908fa1cc43a9802f0052033c220848b109e20c444e84270b8a073c37f908b0d1a18dc146801301a6353a0e7c1c115fe2bd427884ef09b228745818af901b6131c839850881a3073c068800d014a02b40548c52839f034400681cf019e029469f41cf81a2025c0068753005e0294067802b0882122c4278831113a109c25285c5039e354c23282270dfe422c31a42278b120a1a0e7d2bd1a1a227ca6440d1812e162423e8731001a073c11380d1015a02a4650423590962a8a068c00d012e))))) (q (q (q (ReplayFast.packedGroup 6 0x1ac0cf807a80d701ac6c3806b173601ec0098de708ea03ee9ab801300621fa45ec40c388e642f2035c29700f604d403d8b9b0026379403d8a2b0f7e15f40098031004e01ac3a9940b232a10e42c48f9b021e0ffc8da822d06120ae4089406b804e1d4c394807b02a2163c3868afd07fe01aa03dcf6f015e01ec0548df080f703ec06180fb1f1a01ec81b8d6f052a0dc41eb82b91f8e044e241818c81f703ec6b6410f834201c207dd39300f640dc01d80270b4a1d4c1ff829701f64ac462181ed179a113c88086c10e4a1bdc595910f035241fc0a48a971a92137c10a40c39ade05e4730407b828a01ec0138753021e3ecc01387530186043e01d813d24e1030e01d807b027a009c6b48f871f5e00c49b080510f7e1ee44118ff523924544758818128aa4fa41938399021d01ee29381e480d7079c5754027815e030c10c80c300263d9c061802702690136160921b20561ee412a8ff500f6011480640278186009c0bc806a804f009c81b80c3009a00bc05481130246004c6d3918702d23782091c4752672048c16082951661048e0098ead024605a47cc4113804e40dc061804d08720b840098f9500260c3a026c04d034501ae0098e52809b030c0a980c30432030c0098d61053228ac3dc8ff50f7e22a486b80310186004c01385a5027a06c4054806b003210e47ba8f951bca305460b8c13009a073c7d2844f08aa1d04811820b104a075c1278112839f305460b8c1305e201347d241b18186004c0bf8d608347067c061c0af1ede35b414a80c304fe02a46f883d71f15030e7b78d6d0346030c14a80a91f8606c46f983d71f1906c60548fc31be205e40b381b11196393c75292351f0d06c616082950f8a1f2c85a90d704023d6a0d1c1a302fe35420d1c0c3015205fc6b78cfd1ab613ac6b840c3804e18340d180c3004e02a47c28fc91f6e3e446b98df7053211ec0e983468347183424180a90e82408c5c0824f05b6068c41281d70996044c34786990d364ac45a0817905a9068e81180fa833706c489b41138346169420b8483064a439c37382dc818705f401380c31a22399481181691c25030e293802708d6044c0f884830722183481b80c30b4a105c05480d7051a063415c82d703361d0411e866321ce1a6c2f7419b9f2235cc1b88df6831b183428c90f282270ee430680c30b4a105c241813d01520adc5078113203207dc1e984bb268a0cbc1b693490449009e05780270432066a013c0590336063401341238b5e048a0c6c72103da073c6b086130319073e30985af08ca1c84a1981ed031a058675481611ca5009e0e78d610c26009a0e7c613004e43d20cdc05903363f120dbc29107ad066e0cd8d6d0b5e1194390943303da4ea20cdc45901f630bc5b985af027a509ca1080c90076515401780a9091206dc0ed819b0ea20e24274917b06da01ec1208020836f2dcc81a8453298e078a08ec19f1edd016602c811d033f004c7b3411d80b23dba08ac9f3145503ce86b88a91fea013202cc11500b2054a043c58b01e5016608e8059191a07540cf808704320452043c109023a012408a808700b104168a08fa4810f16a405780870072119c23881a50b16062c9bd935f149e213402281b71fea146ca2191a70126151c35f84b10572358c8c98c4b0042041422441a5815e046202cc04900b202ea0cfc1150263012408fc0131bc901665f2811500b204d4009811b82ce3aa202cc1a5022a042423880590239041e39681e91ea6046a02cc01300b23e9a038c13d0b561cb4946909d177e046a02cc297037e1cb40cf813d0b564a9c01e81db189607c408f802100b201c40988106837f004c0df8439091e213c3dd8a2b1ac106fe09e85ab254e3dd408f811a834b000c14b85cd034904567e08109023a04547e281bf039d07462fb83a0825340d45cb8129037906fe0e88c8d03fa3bfc0df8d6c83fb0a646b641d18b52012420c931525220a5c0fe810b03a23b4c0b78e3483fb06dc1c28a5083a3119c28d91a70a8e129438481c7a8f649d20dfc8811f15045608a811d038e06fc6468d6c838f020c5f24115822a3f120d2c4191539047e13585ad0a364e14a3590e7033e427208ac11d022a00f40578109023e05142d6813d007a48d489381ed0972003c38c853903a20e7c57083a515a1047e09e80af00c20704293859b10f61f6408f8145a72635b208fc5ad0382035489381ed0972047c00784fb14361dbc2a78a1c8137026c6ef4115a62a10640578115153903ce079936e823b051408e8152828b3f0408ec1a50212047402481c7028a07f46fd84711e124dec0c5884d1fea531404993a51fad07f60a281c700920694084811d015e11c46fd8cdb03b300ac062844106864e2a0a2c1d9037206940ec811d038e04242c1804903fa0aa414b8145153507f69be884d0a0a4a942fa937d109a3fd402081f1227a0ae458493cb008a011c64880f903d705f464041d9834a042408e80af08e2160c9be884f10de42d40bb8ef102d613cc744841f08420c120e3c1c702a206920eac419262a28c454a41c7834a042498a800326fa0a4c42790b51062188c29a9274820f140408384fe834b3ec40d281b9038e073e0248df0838f042408e81c70082069458a8c2f055211fc03f8505052e1c4c7118fc32282183416d82d711364a8c0be8e5f048612ec4098aa0838f) (ReplayFast.packedGroup 6 0x1104017847320d62e7c28980c5109e0a342e292d70e4608143038a6103e21a0c0e64113805611047ce410f8016039207fc03f0192497c2299035172e53640de80ff24e60ed207ac167192103ce252870901db0a742e681c681bb19ec02c4057a1a6004446e82b110910136021903904660cb41cb400b8016067a020c2a11455002e00580a7001603740b981348017002c07a80ed008203cc159943709a1010607a82a5001603d402b80ed01e650dc0268d9d022e010422081f11c02065c9f785c510a208bc8408b1c809b50dc079804d02de03ca026cd9f1b3601346c940f3816636e2076c05701ea002c220804701da0acca1b80f32742043c73840f3856650dc0598e2b08ea00ac2208a01014103b602b80f5001603b4152943701e60104a2140f3808e11049d0802b0226045c8c5815926a61ecc2c08831084a12948d38ec901e63a4a089c04708824e8473980f31c7103b607a80b30231017e303835080af047c00580f500ae02cc28a859d02320acca1b802b0882049402f944301da004425290dd113a0bf418088310225017e02f810f822e028202fc0131c2239642ca931280af002c07a805f0a2a119c02b80130166119c08c8fa901e634d479d405f80be0a94059802b0882043c23a87b30f8a213c9148fe90caa072408c410fa86e004c059802b088220c421284a50b3a046472a91a702b23aaa07cc4670fbe498c35f85a10a2a120c1bb90ff03360eda02fc5f708e611048358855115219244268ff50bfe011c0e180a128364b447f480f706fa0b141618ff88017043c053800a809b17340cb404580be03e2005c045022a002c0178641009a046ca44827c823700ac220943d1c0101369728441005600bc13e8427205e214470d804c808b0454005810f008a046c017802b0882533c8918424823700bc05992e5008e110409e811b27423f6a08dc02b08823c4ca3b943c808b01140054115801637ec0178fd5008b046c02240f388ea11042e6901b22f220bc8178ff510a24e32005c11f02a2043c2208047016604cc00581151e2a03cc9638e89109e21444189081238a05147174115808e11040b8815f27da4e84765884f10a24f1c73a400b808e110408a800b02e24e8494a8e708017011c23a807f0056110413a884f109a21444188ff5028e42047f48b09245241e415c82c5058603dc1be800b2072052208ac115008e1104091815f27da4e84764884f10a220c4840814502e239ca0a2c03f1ff9048e08a8475178a2f24789814b03b2048a09ec441027904ce0878151016604cc0a24149974e077a0a2c0130882051472992670231051622092950279002e23a8bc1177a002a09ec2171e3244640c092968267110408a8f1b02e2292c94b8e7925863b3a091c47500fe00ac2208beb1eaa2fb4a1e9029117e43e208dc441299e406a08ac47500fe00ac22085f720d64ebc81480c52836213c42a852b216a22a4a5086492735043e07a813502a205d406e40f58882014c09a400b808e01fc0158441091e508c0e180a1109e2134130825903f620c47fa800b1fd22c2407a810e8227011c3d987c520f24b9c584410fa72e08c2083c42b005611040098d6516722cf467d906b00fe508c814884f275e4e6c85a912481f7119c1bb83b90b3a18243d791a681871c8433a80c281e70c4c1d740e58026331a061c607203901c60fb828480df149481a404d863a382a022d2e5000500f692e90b71e8500b6a5182c111422034571402187be0f8c927400d801a067c7b7800d801a02bc09a82d9001b02a4038804d001a01bc061811f009a003401d802d018611d4017807103e2004c018803d015e03ec3f4936100321efc21c90d701ca128c0228021037e046a072c13d0b5a06049c081071d2901be141803b0cf616b403740c380e201340068283007616b4061867b00df119430382ab20721c84037868305c617542e9836922ae151a061c2951be228ac3dc8ff51f1645440c088251f72063c75a9467272501ee09a8d6c80e302a403d8071013702bc09a4073873a4bfc8f8407180e201ec026800d08ca00ec2d68721286607b4009816080e301cc038407b80e601ec16c408582a63f02039c02f010a054c05780850026358402685ab015e00bc039931502290216026802f015e01cc7e085ab015e4c5408a8d6c809b02bc026406b88ea4df4282807910990136035817f026a0132013c299004e0212038c67b001901ae0a8804d815e079201dc681005e19fa013c7bf01e61ee2006c00d033e3dbc006c06b005e009c006803b013602a40098de50b4211943a98097009a05340d08849251a039403884d30af101361608475002602bc3a9804d1a82407c86b8855091e10e4621810f1a1e058c690404d8582004c1018268807701ac0178027001a02bc01d803d0152044a01dc09b0026009c03580a9005e00ec67d8dc31bc237a42c780c28077026c009802700d600340178475007601346ae8d411aca50741608192809b004c09182c1009a0b4c799404d802605ec0dd8e32807700ec0999037026a004c091804d028a3cca026c291187610e40264145802606ec0b48e8e82473cec0dd8f98813701ac04d8027001a02a4035802f007a009c089c753207220cc0f882ab0b4a07bc1f5822b03c2417c0a4409b815e01ac054802f1ada01ee04d8f8b000606dc7e1406b815e)) (q (ReplayFast.packedGroup 6 0x26e0008cb4812f000458d408780023d02040c0011e4901ae0008f4880d30004652405780023b4a01ec0011e7d007e0008e34803b00046a1401380023d1a004c0011685001e6f88001803a00240008013000e0b9400681ad1f29007600480010026001c172800d0232056c754816d246a394a000c007000202ac0cf40018002376400080070012020c0778de48013001c00480a3026900260098de50003007403581c1011a007c09a8001243e002200ec01d02e601aa00ec007000202c400e8009810201ac0348009007a004c23a808700ae1242043c59102a101a65f18009807a01ac0098069010e00247b3408780d200f403582af0582044a034c06b000201a40438135012e05bca268e70812f04d40358fa1002605bc7294069807a067a004c1b524360a443df87b921ae3fd4004403d80d6004c034803d02ea3e52034c007016201ac0098475012e124442787bb002601a204bc00108ca030c73f4081802602fc000406b8232001c01cc0b5001900060098fa30026001c5cd80011bc900261608f4303960bba000c0010012001c1728033801a023400fc083017500260cf8009000e00049728c510b8a007c08c8fab291617dc15080808013000400980091e4642a48bf4009800200e40048fab081a05440ba82f68013004c23a8007081a04647cd8003262a056c0c5829f1d524c047e592350fea00240198e528073103408c8039002600c47d590b929160a7c18e8e7f232900e67d59253217100de744850f01a100a62339432800300040038b9b026a00dc0358029191a0a8a014c06b000204d401c802926f621347fa818b26760ae40098037033e021c082406b826a069400340378006001c01c8b9b005201ac009829d1bca4dec4279315216a188c3f9803726be00241e2820c80d702740034001800e00f40068001023205dc0a840398162001a00fc0b5000d000628a80010906007c09a4001813600f4000809700d6001c01c82a9288501ae02480130a2a0464035859d1f4203040628dc31b2a074425291a702b2369a062c0d90026119c5e98c05218a5282060c01302de3902000c03d0322004c6a78b39167a012467d94570001028625b94a88137026c003409d801a0462040c61d08ea15f442a9301038a1242035c29d052e3c8a034cd61172a000a02bc85521ae3d9c16093aa807b004c00380b11ac1006e39880dc80333fd40a1400b8a420d42003c0e500ae002c17281b90016006c99b889d094a11d402b82e50092004c2208019091e21347fa8fe9000e01a42d591a71d290066005801b266e2274252805705ca001c9318be4800f0704005801b266e22740158441084e011c23a807f00ae0b940248013000e054c5ab92d10b8e506c0e180a1091e0ae415d8263109a215c7fa8fe901ee00640348081007a01aa040d1411e6501ae07b84ad27e22dd4110406980ae02740054019888211d4015801916ae004c79d8f9903b2041a01ec1110382129401580d5148e03a406087a50f9e048200fc4670721006e02b800b05ca04c2003c057021e0b940dc80c500d6119c62a810f00d217dc035801f018a16ac8d384a50742119ca1987090102049c160812305ca006c02b80d3161e047c14b8006803f020400f806b0b560314233810f00fe01a42fb801b08e60a5c95b84b918aa31d40b18c88803f043c09180690036007c01e8b0b031e2c82035c0810036336c087812300d2006c0358b2105d5020602b810f05ca0124091801b18da01a42fb80c508e604cc63584670102318c2d591a7094a0e84092408188ce0b9402480810a1e205c092413385fe4df2091c057021e0b9409181b8824f01a408782c100361a143678b230001048e08780c50246498c252801300d217dc1d0846700363154651412598aa3192091c069021e006c091801319862c4c175412380ae043c1728049003631ba08fc6410ea61624398867d155901a602b8ce90037031400582e500ae06e4220802b08e640a4252906b10a2420442782e500922e7c00d8b5700d2119c54985030a364ebc0408c551b4501a65cf8dfb0882130a00dc7f305ca012408f812708ce1294015855104be01a400d80db1b3d006ea1b828d0035047e25284ad1b3e04dc975816b1b5d0006160807f002611cc835830b275e1a1442a8001009e22a4a1190291192172c2e39373092e43b2089c3fd0459031602b810f013b0b945f240578026331c062811f0016044c091805700260b9408c802f055a50dc04e8e5702b23ab2062c11f0016044c091805708e603142e2846505ca181c1568115013a2374008944280af04d401780131f4a00ac220847300ae41aa091c00b023e048c08c8013005e04947cc84050266487c79d413387fa0a3c8854125a43e1104835885521ae0464009812502e2513486d8e32824b004c86d8f328247047c0528123023e004c220802f1bd23e6499b91c5289a395a091c00b023e0294009802b088211cc5cf90291bc212b4a268d94823f004c0898d60822b181c9184057a052213c252883108ca181c156921d00ae189200dc25f24da006c03441138016004c0178113023e04547d2411f867a00bc14a801300561104289910d1bd23e6460f817502f6101a089c00b052a00bc089882d070d044e1d1800b022600bc009817f1f31046e15588332072446c11981f507ce503208ac2e50056) (q (ReplayFast.packedGroup 6 0x1bbc43b4021800a00bc04180290042120c029806d0082018a036c00501060084017809100c711ac082838f012d014e0108483000a00bc0418029011a014c8d58a31246a148423583908043014401780050052018c065802100da047414c81091f960412065c09101f20412048c005010e00a2031c08d00a646ac518923503c9010603185150b3a02448828040812300c421e8101013a4d840ad87b91bea044a010c08d0972018c0488021008646ac063c8db02565012048c051020610f40808349013901063dc8040810f48d48d54081916e06ea031c083035a06a4031820680db06b40ba8192804345fc040805701b20dbc0434005800a008403d80291f4240dc048404588861402010c005004201ec014800d008a01b4048c18d02d604c2036c137007e16ac25c9127096a031c221845c808b00a409b92eb096600fc0649213174a0034046806d057a0d5c1ac835523e21a7c0fb804480db00a401f81370192484c8938ba5005e18348f8914118aa1cac16b844f08a603c481a86d314a607740ed90d9007500860368005805e0014048807b0042034401440218052032c20c81b90a4203240aa803f1f4204ec90980e70042204c9e080e3010a4c5406640e38b461d043ca40cd81c6058457340cb8052023461b81b90906315422a9119035606bc29080c902aa00fc7d0813b061a04e490980211026032c01d85a30e82202c0ff40cb94a651ac1b6917b0492032c80c82528123001403d809100520334068cfa12321033601491190302032401f80d3008e10f441a9150812301ec0588106800b041403d8005092600a49b280f8800b00bc048808d00f6034405e9191000a06b40bb8192800b00a418684a5011a30dc01f80f9037a049c38980ed00ae0aa4a4781f1019a001207cc1770319036e02880c281a300a4058809d017e03440af811281a3023407f4091811a00a425c8091026205740824091821604a40e44029805e02140df820d01a200a424180db0b4a10340e0809101a5036e2a68641020a045c06940d1841a00a406880611462034c933816c81a3018451880db01f603e406840fb831a1694241802b030e01ea06dc0611462120c06d818d0a2a167407e90ff04e203440ac80fb022103f60308a3104a1036e3d8918b0209024621e80fd02da45fc0d0819f0346024428a8831220a4d9c3d880db0ac905b621e91c5105e20ec23d841b10721edc015804700fe051c7fa854d02ca05b207cc1cf01f203120c3c51524c64414934416da2a23fdc914827b20f1045e21e847b0056045c8c58e970f661ec40c388311fea20ec21384251fee4c3c16f85c7093500a60df802902fa0632036c0b300f500a60df8029041a01b406980fd80564d843de90810f7220ec7fa8299008e01fc23d837122a24c3c15f82bb01fa00ac0a3883b053210f48e78ffb0f464c7c20d8be904c62332036c16d020a103408e4029841a01b40df80d300f6042493b843d0056104c0828211031216ac0144211887a11ec01583af031e1f1442d8e968313119c0c44029887a11ec015804700fe469c01484a50e12109441b882f107215f47fa883b028e1edc80082df261e41e415d82e70982187c03b862280db0474036807a841b083408340f388ce21240798028841b06fc1068215001a084210ac20d011a014c9ac840d042305b4082420d841a06fc006816f02090836058807a82c31c3c389816083ab003404d41b58a360d42010c03f019200848b5418998aa047a031d12b030207540da847b00a2128a027c5f7058212041fe829700c62b8c9da8807100a062c0c490b51fea210c30f8cf3245a40348fa88c90b8e013c9e7888f0bcd009e018802684171f14806401990860062104c2c1052a231a0f3c16d03cd081e0ad8122812f056c0984055812e01543e6820483fb173493a829d0c41078e0fe81c880f3142c03c400b8c0e0dd400581948033120400c40fba54e03ea050c5a901410656155819480e71844039411588d2045203cc48100f1025e240807f0bee081a013c09b012e078c01381b6840f113493a42058102441c034420390ba20f2100c1812256096a0fec40d036d07ee99087c283df1034042405f8a42017a094c51b025107a612f805681bf315403440018002037a071c00101c5079e0008be083cb000487041e380022c5a0f0c0011f85077e0008c2a83b300045a041d7800235c20eac0011add074e0008c0e839f000460641cd80023c0a0e5c00116f107260008c56838f000469b41c58002348a0e1c0011ae506fe0008e5e837b00045da41bb800216620dbc00119a906d60008f8c836300047dd41ad80023c020d4c0011ee106960008f72834700047b541a180022fea0cfc00117ed066e0008bfc832f00046b4419380023eca0c8c001184506360008fb082c300047db415380023bf20a8c0011cb905360008c7a829700046884149800238920a2c0011c85050e0008cd6827b00047da413580023db2099c0011dc104c60008eb4824f000477d41258002384a091c0011d6d04860008eb8823f0004748411980022e42089c001191d04460008ea4821f000474e41078002334a082c0011dfd03be0008c2881d300047c740e58002330206cc0011e61034e0008f8a81a300046ad40c580023e1a061c0011ec103060008f90817f000466740bb8002336204ec0011931) (ReplayFast.packedGroup 6 0xd405980571e6e056425291a7023d006600c801b01a601e40418fa100b60044013801f00d601a401a870f087a186a013c01b01a6020c03c801100b617dc14e8027005a015404e402d88ce498c02887de804f020c03c8fa1008d006e0588082803301e4041808f0006006c03c85150106119c0508fa1067600640df401ba62a004200cc32900220a740418613054a10645474005806e009c172802d00c2006c0028019011a00cc09e8467097202f4a0081ed0a7e1c240fc8090806f021c019c02d004e00442fb80630e620b942a68096804f009c03d8079023a4d9400d402d8032063400d8083007e00cc2a68011000a0234016810b006e02c40d2810f0bee036c468403788ce497c04d4033806e0b9400d8011000a006401381d7032e072491a800d038a00cc0e3403785ca006c0028019011a00dc05f80bd0286119c25c813725d6016201bc2e5003600640068037031608040934037803600dc020923500a5010601b800500820574090403780220b94006801b000a006409381cd289600da029c019000a04f4020c0410021006e023801b02090146252870903f9011e0b781be80830b04029401b8106006c028402d815e02cc04d401b85ca0044309854d000a00b4020801b008d0166172800d08fe004403f81130a1e205c06f404780220b9446488ab0f9a0322020c005005a06fc0b18120805b020c2a68011000a184c0498047001a19f401680590082119c2d5884928661294384807101e631540094071801a0104233801103a20242020c011000a006402040478166020a016c281002211fc309801903aa068c7c2804708ce16ac4249433096212dc384802d219248f4946402d802200140d285f703361f143e590b51152187c016828d057201cc0384041827a02fc2fb8040812f001430980dc8127153404187530022001430980b301b90246008829700ef315400880050026081485b94a080a72c34a6240338a1e033a011c0cb14a900460418091010a01e4234800503f2023404b82ad0c0e48748478011017a0a1415c8e3b05c60da401181a500a601dc023825f036a11b41478be68047181c156921d00220a1404680051c760b8c1b493bd057211a484780bd0046434c09684810b5601dc28d91f12866212439680330b6a1ebc0c085c3012618a400087c700ca420405d861720f101de2d58607055a4874008812d08d201dc46e91ec816b480ca4c8114812f025c0598104812f05bc1599437037d024600180b5010901e600c818c80ef1a543078b8c80ab10f4a3040418e62018a00cc027003201ea016c5f72305006600c80b3018d006602d8041058202dc240805500f2006488c81810956024a00cc0790082016ca518077005a225c00c815280f3015403c800d016e010401f805b289a06dc09b910711b61f14252802b10621c0c2124079816e51340bb81ac80ab010402d8055294601dc016889700f23a2202ac09100aa02dca2681b080ab010402d80c90f8a42d402a80972946048a04bc00500aa153402d804101921f2443a8481031e025c06e40c98582441c7a192150226003412d4055a89a02da020c0b7008251340d440418082043c06680b70192016c2fb819b050200fc240807f206e003409b81d5026a236c90980470a0a1294259876d213e01543e691992279010602d85f701a20754020804711a204d2068c15f026503360bb8132816f02dc063c177020902de0638085001a02dc02381ea81975264901863c816f487c05b800d00b605f400f828f1d764572063c077016f05f40a24077801a016ca5188971fea441c03b40718eda01c434f4091810a02dc0418091289a04140df926501a502e621e8426816f024408280b5020e000c04180b100b602dc147811c816f020c05880b707fa047205bc0830162047406982c1264902d690f80828123009c03d804180820146059811c80830b9400680050122050c0728051016a053410590b502ca044c9d98040816b0b94006800501220394028814300fe40dc089850b04163a3425e4091946202448e2882f16ca0782048c02b03c2120488381fb0f8a06fc81b921f026202142fb83ca810f009c0028d888107009c03d4063808e0b049c84033a1a6454a013c0270066024404180cd00c602fc28a859d09725022031c063011a00cc109408382f206fc043808d0066020c05b408782d200cc04890370261018e031811c804f0214019802714623eac08e4027810e016c24082c10532231c1728033004d021e01981b700c7018c02d403382fe06340668033016a021a048c16702620424048808d019602e406884b90402031c62280430f8a1eec5ca930281a3032c75780b980b619040bc8083011a02e40df40cd82f206fa05cc5ab0a36032425c91eb2256519c5e681ed172e449ca04820f03b64f0405c8c690022087c3a840cb82fe063204bc5052851024604881730139024607a80910136020c0f18179029a02340bf80bf28ce0502048c083011a0c4203bc8cb01c901b636786d1086e074a031c4810411016e00281e080a700340a1404d855a093406b4041836e528c0a14031a39e0312014c43524f50086021804d00b6046a002c0d3005e0014320802103de0034518811d010a014423d803100fe0a649b0931f116a0dc43dc86af0b8e0aec41d814708362a242a58495215601dc44690e30fe2)))) (q (q (ReplayFast.packedGroup 5 0x4134541402d8eb6414454140278eae132499f81ba8017001401f835b0d322c643a5939d009900160ef8027006e135426684d7015a002c0d385a721be1d4c01f80a9038215340008277005a0ae493d805d0be2439c00281bb145229fc53d89fb07b21b2c1c0823f01ee03bc9fe400590f621e445e87e3008a00141a080f70dc627f2022c9ed144a28bc1bc86e2800b0f640024037815a002c2d387530152069c0e0854d006e000413b8443146229dc5138a7514e606ec43d8879117a1f8c1ca833f0682001201bc0ad004e002c0d385a70ea602a40e0854d09be138400082771462289c4fc8a7514e603dc0dd887b10f21f643f18811000a298c19f90650219009e01381a70b4e15e43a1848521be02a401b88af0dce110c27f4037857200b605280a9015a002c0008003005a01ea013c1a70b4e15e43a1848521be04ba005c027001600dc0d385a721be2e3c24284d7099a011c2048044808f169ca7340458816457a01bc0ad009200dc04c9038806f02b4024935d006e011c0c84037834e169c86f8037090a114c9dd800b099a02a493d812f03661b9c0224037815a0124242803700be0652005c1a70b4e12142bb8453015a002c024404d82320644052816903b1011e052837f03b2010c0bd81ca807f00bc013c0ad0091008e06081c300d647347c2401f804e001c05182ad014e07d401f8023008e007c303800708d212140268350803f013c00f8159023d013e1fe800d0382097c147816f024a05440c2804f14ae28cca56910304e5013e045818301c2287a023c15d021d00fe303800708d2027a011c007014a001c05382ad0c0e028c23481330292027402b803f06520a3c13b8022804f5134013403f83d204ca013c03f000e029402080a3243e02d413b8001020a28c42218027027e298a020c0a7000d00fe00380a7000e02940754037890a07ca01ac04b00560ff43da8066801b00d401b84b9001a041a01bc107000e028c0b984e6806b06340838007014605fc03d4027800e009c0b880a30031009e2938026800b00140cc403380ca091a006c03300f6001c01a80ab001a3aba01ac00701560034019923b25c100ce0518006805b40ac08e402783ce05c40a54007800a001a00dc12110a6044200cc01b003201240828027289a487c00f402782ea01ea00dc1050032041c08e83fd051e034c12f87b520090066053817f0ad1005e1e781e08023005c0a7400580f2020c02d800508ce0064008801b015e498c3ef84a50e12074414b801905ca01da00dc05b020a0064027801080330064002c0050211006608e808300f2023c00880190b9a006c06980790b3a020c7d0801f00d2) (q (ReplayFast.packedGroup 4 0x12400083eb0016069407491cf1066004a005c0ad023a0a5400580a9020e44343df88a921ae00140568049002a008c0548107000a00fc00083eb0e5e20cc01282b9002249ea012c64d05da11e48a24023867a009438880c0802b008c00580a9020e443401f8005015a012400083eb034e0cf401280271066036400a825f0051009622387bd205e1ee441d8025009602e48e7916f00da22fa011c0a9020e00fc00280ad009200041f5802d0c2e20cc011402d80021cbc00580a9020e01f488687bd205e1efc42388a90f72009401684791ff645bc3f8864d05d214a43b4402d834e0004002803f07d6002c0548107221a1efc86b8027002a49ec15c8074802b00540ab830e804f00fc002800107d6118428f874b21fa0fbc8aa400b8016009c0528196804f02b4013400b801600b405681a2805b00b401f80a90a2a168486a84bf015a06940618049020200da016c0ad03a9002e0548107001600b4018400b800a00fc00083eb005a002a01bc46504062dc2016c2e5004f0e8c024400b85ca4be401e4001800a02b401d80ad0152002c0008026801702b402485a52372069ca03800b08c2437c11191c6804f4e740d385a52372147c13380ad015200140e0854d04ee28b453e8a87004e2a144158a67005a06ec040887b14da22f493c926b06a6) (ReplayFast.packedGroup 3 0x4419140198016006425c94b28033002c00bc001002e00ca001c039020e0054005944d0006473c03d4011802201ba009c2450025001e00c800680370084003400b800e002c0244017801600ea00ac00b0239004e005827880230674003400b800e02b40828011005e002a008c0130021002e00b815b0015004e003802f002a005a005c0070036010403d8007001600bc00a400b800e02b47578007001606740b98238801703548958013000e02ac00c800a802f010403d4015815602145188faa802702b400340118082021400b80068017001c09e8853018900162e2832a8003001c052807b007e00140548107015a))) (q (ReplayFast.packedGroup 2 0xca26801c800700040b981048003002c00b813700160004017882d0072041c21e802b0006010c02585af0022110c28084f90dce12fc0078013086220f44188005084d0046005800300320004017882d0072041c21e802b094a12ec212882f10760b7c00585e1011200e4a2685af026e010c5e384431eea) (q (ReplayFast.packedGroup 1 0x34c00a8001020a000c006825f087a0a3c01a400380160014004921f00020414006800300c2035400381968013002c001905d0012076404a801a800b) (ReplayFast.packedGroup 0 0x58001003e01ec0bc81bf0003)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34843 : (runProg 6 (evenMask 217) (s34843,get4 s34843 0) p34843).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H3 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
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
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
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
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z734 := (m.upC 14 0 [15, 30, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z744 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z852 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z868 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z890 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z911 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z913 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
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
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z951 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z964 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z973 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1073 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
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
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24] (by decide))
  have Z1363 := (m.upC 26 0 [27, 30] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1367 := (m.upC 26 0 [24, 30] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1392 := (m.upC 26 1 [10, 58] (by decide))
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
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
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
  have Z1522 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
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
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2417 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2827 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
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
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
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
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3289 := (m.lowC 63 0 [62, 59, 55, 47, 31] (by decide))
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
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
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3934 := (m.poolC true [35] [4, 32] 0 1 (by decide))
  have Z3966 := (m.poolC true [61] [4, 32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 50] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 42] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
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
  have Z4484 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [35, 55] [4] 0 0 (by decide))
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
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4657 := (m.poolC true [47, 55] [4] 0 0 (by decide))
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
  have Z4700 := (m.poolC true [50, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 28, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 28, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 28, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 50] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 28, 49] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [28, 50, 61] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6009 := (m.poolC false [3, 46] [24] 0 0 (by decide))
  have Z6013 := (m.poolC false [3, 51] [24] 0 0 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 45] [58] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6085 := (m.poolC false [5, 51] [24] 0 0 (by decide))
  have Z6086 := (m.poolC false [5, 51] [24] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 51] [58] 0 0 (by decide))
  have Z6088 := (m.poolC false [5, 51] [58] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [58] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6153 := (m.poolC false [6, 51] [24] 0 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 51] [58] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 12] [24] 1 0 (by decide))
  have Z6173 := (m.poolC false [9, 15] [24] 0 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [24] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [24] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [58] 0 0 (by decide))
  have Z6201 := (m.poolC false [9, 39] [24] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 45] [24] 0 0 (by decide))
  have Z6217 := (m.poolC false [9, 51] [24] 0 0 (by decide))
  have Z6218 := (m.poolC false [9, 51] [24] 1 0 (by decide))
  have Z6219 := (m.poolC false [9, 51] [58] 0 0 (by decide))
  have Z6220 := (m.poolC false [9, 51] [58] 0 1 (by decide))
  have Z6229 := (m.poolC false [9, 63] [24] 0 0 (by decide))
  have Z6233 := (m.poolC false [12, 15] [24] 0 0 (by decide))
  have Z6237 := (m.poolC false [12, 17] [24] 0 0 (by decide))
  have Z6245 := (m.poolC false [12, 23] [24] 0 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6269 := (m.poolC false [12, 45] [24] 0 0 (by decide))
  have Z6270 := (m.poolC false [12, 45] [24] 1 0 (by decide))
  have Z6273 := (m.poolC false [12, 46] [24] 0 0 (by decide))
  have Z6277 := (m.poolC false [12, 51] [24] 0 0 (by decide))
  have Z6278 := (m.poolC false [12, 51] [24] 1 0 (by decide))
  have Z6280 := (m.poolC false [12, 51] [58] 0 1 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6289 := (m.poolC false [12, 63] [24] 0 0 (by decide))
  have Z6293 := (m.poolC false [15, 17] [24] 0 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [24] 1 0 (by decide))
  have Z6295 := (m.poolC false [15, 17] [58] 0 0 (by decide))
  have Z6301 := (m.poolC false [15, 23] [24] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 34] [24] 0 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6315 := (m.poolC false [15, 34] [58] 0 0 (by decide))
  have Z6317 := (m.poolC false [15, 39] [24] 0 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6320 := (m.poolC false [15, 39] [58] 0 1 (by decide))
  have Z6325 := (m.poolC false [15, 45] [24] 0 0 (by decide))
  have Z6328 := (m.poolC false [15, 45] [58] 0 1 (by decide))
  have Z6329 := (m.poolC false [15, 46] [24] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 51] [24] 0 0 (by decide))
  have Z6334 := (m.poolC false [15, 51] [24] 1 0 (by decide))
  have Z6335 := (m.poolC false [15, 51] [58] 0 0 (by decide))
  have Z6336 := (m.poolC false [15, 51] [58] 0 1 (by decide))
  have Z6337 := (m.poolC false [15, 53] [24] 0 0 (by decide))
  have Z6338 := (m.poolC false [15, 53] [24] 1 0 (by decide))
  have Z6339 := (m.poolC false [15, 53] [58] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6345 := (m.poolC false [15, 63] [24] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [24] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [58] 0 1 (by decide))
  have Z6369 := (m.poolC false [17, 39] [24] 0 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 39] [58] 0 1 (by decide))
  have Z6377 := (m.poolC false [17, 45] [24] 0 0 (by decide))
  have Z6381 := (m.poolC false [17, 46] [24] 0 0 (by decide))
  have Z6385 := (m.poolC false [17, 51] [24] 0 0 (by decide))
  have Z6386 := (m.poolC false [17, 51] [24] 1 0 (by decide))
  have Z6387 := (m.poolC false [17, 51] [58] 0 0 (by decide))
  have Z6388 := (m.poolC false [17, 51] [58] 0 1 (by decide))
  have Z6389 := (m.poolC false [17, 53] [24] 0 0 (by decide))
  have Z6391 := (m.poolC false [17, 53] [58] 0 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6396 := (m.poolC false [17, 54] [58] 0 1 (by decide))
  have Z6459 := (m.poolC false [23, 34] [58] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 39] [24] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6463 := (m.poolC false [23, 39] [58] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 39] [58] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 45] [24] 0 0 (by decide))
  have Z6471 := (m.poolC false [23, 45] [58] 0 0 (by decide))
  have Z6477 := (m.poolC false [23, 51] [24] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 51] [58] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 51] [58] 0 1 (by decide))
  have Z6487 := (m.poolC false [23, 54] [58] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6585 := (m.poolC false [34, 51] [24] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 51] [24] 1 0 (by decide))
  have Z6587 := (m.poolC false [34, 51] [58] 0 0 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6595 := (m.poolC false [34, 54] [58] 0 0 (by decide))
  have Z6605 := (m.poolC false [39, 45] [24] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6613 := (m.poolC false [39, 51] [24] 0 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6615 := (m.poolC false [39, 51] [58] 0 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6654 := (m.poolC false [45, 46] [24] 1 0 (by decide))
  have Z6657 := (m.poolC false [45, 51] [24] 0 0 (by decide))
  have Z6658 := (m.poolC false [45, 51] [24] 1 0 (by decide))
  have Z6660 := (m.poolC false [45, 51] [58] 0 1 (by decide))
  have Z6664 := (m.poolC false [45, 53] [58] 0 1 (by decide))
  have Z6676 := (m.poolC false [46, 51] [58] 0 1 (by decide))
  have Z6689 := (m.poolC false [51, 53] [24] 0 0 (by decide))
  have Z6690 := (m.poolC false [51, 53] [24] 1 0 (by decide))
  have Z6691 := (m.poolC false [51, 53] [58] 0 0 (by decide))
  have Z6693 := (m.poolC false [51, 54] [24] 0 0 (by decide))
  have Z6695 := (m.poolC false [51, 54] [58] 0 0 (by decide))
  have Z6696 := (m.poolC false [51, 54] [58] 0 1 (by decide))
  have Z6697 := (m.poolC false [51, 63] [24] 0 0 (by decide))
  have Z6699 := (m.poolC false [51, 63] [58] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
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
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 45, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 45, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 45, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 46] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 46] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 45, 46] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 45, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 45, 53] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 46, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 46, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 15, 45] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 45] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 46] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 45] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 45, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 45, 53] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 45, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [12, 34, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 39, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 45, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [12, 45, 53] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 45, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 46, 51] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 46, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 34, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 34, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 45, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 45] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 45, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 45, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 45, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 39, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 54, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [45, 46, 51] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [45, 51, 53] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [45, 51, 54] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [45, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [46, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h8 h14 h30 h34 h38 h52 h56 h72 h85 h94 h98 h99 h104 h108 h116
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u78 := (R u14 Z671 14)
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u33 := (R u37 (R u34 (R u1 Z1666 1) 34) 37)
  have good : Claims4 f s34843 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z896,Z4983,Z896,Z896⟩,⟨(R u30 Z1622 30),Z6471,(R u30 Z1622 30),(R u30 Z1622 30)⟩,⟨(R u101 Z2729 101),(R (R Z7163 u52 52) u116 116),(R u101 Z2729 101),(R u101 Z2729 101)⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),Z3764,(R u37 (R u1 Z212 1) 37),(R u37 (R u1 Z212 1) 37)⟩,⟨(R u85 Z1073 85),(R Z5404 u56 56),(R u85 Z1073 85),(R u85 Z1073 85)⟩,⟨(R u37 Z1974 37),(R (R Z6760 u52 52) u116 116),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R (R Z2911 u104 104) u116 116),Z7295,(R (R Z2911 u104 104) u116 116),(R (R Z2911 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z546 91),Z4120,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u72 Z1237 72),(R Z5869 u56 56),(R u72 Z1237 72),(R u72 Z1237 72)⟩,⟨(R u108 Z2275 108),(R (R Z6897 u52 52) u116 116),(R u108 Z2275 108),(R u108 Z2275 108)⟩,⟨(R u121 Z3143 121),(R Z7465 u104 104),(R u121 Z3143 121),(R u121 Z3143 121)⟩⟩,⟨⟨Z724,Z4516,Z724,Z724⟩,⟨(R u27 Z1404 27),(R (R Z6218 u52 52) u116 116),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2435,Z7028,Z2435,Z2435⟩,⟨Z3303,(R (R Z7682 u52 52) u116 116),Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3602,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z924,Z5195,Z924,Z924⟩,⟨(R u34 Z1732 34),(R Z6605 u104 104),(R u34 Z1732 34),(R u34 Z1732 34)⟩,⟨(R Z2778 u38 38),Z7190,(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R Z352 u69 69),Z3817,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u30 Z1115 30),(R Z5504 u56 56),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨(R u121 Z2106 121),Z6794,(R u121 Z2106 121),(R u121 Z2106 121)⟩,⟨Z2946,(R (R Z7339 u52 52) u116 116),Z2946,Z2946⟩⟩,⟨⟨(R Z588 u44 44),Z4264,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6009,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u101 Z2317 101),(R Z6923 u99 99),(R u101 Z2317 101),(R u101 Z2317 101)⟩,⟨Z3198,Z7488,Z3198,Z3198⟩⟩,⟨⟨Z754,(R Z4576 u56 56),Z754,Z754⟩,⟨(R u30 Z1501 30),Z6289,(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2465,Z7051,Z2465,Z2465⟩,⟨Z3321,(R Z7790 u99 99),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3651,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u91 Z964 91),Z5245,(R u91 Z964 91),(R u91 Z964 91)⟩,⟨(R u34 Z1831 34),(R (R Z6676 u52 52) u116 116),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨Z2806,(R Z7229 u99 99),Z2806,Z2806⟩⟩,⟨⟨Z406,Z3862,Z406,Z406⟩,⟨Z1158,Z5616,Z1158,Z1158⟩,⟨Z2181,(R (R Z6848 u99 99) u104 104),Z2181,Z2181⟩,⟨(R u121 Z2979 121),Z7385,(R u121 Z2979 121),(R u121 Z2979 121)⟩⟩,⟨⟨(R u108 Z611 108),Z4340,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨(R u27 Z1365 27),(R Z6070 u104 104),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2376,(R Z6950 u99 99),Z2376,Z2376⟩,⟨Z3245,(R Z7541 u104 104),Z3245,Z3245⟩⟩,⟨⟨Z777,Z4644,Z777,Z777⟩,⟨(R u30 (R u14 Z1517 14) 30),(R (R Z6335 u52 52) u116 116),(R u30 (R u14 Z1517 14) 30),(R u30 (R u14 Z1517 14) 30)⟩,⟨(R u121 Z2529 121),Z7083,(R u121 Z2529 121),(R u121 Z2529 121)⟩,⟨Z3380,(R (R (R Z7812 u52 52) u104 104) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3715,Z141,Z141⟩,⟨Z1003,Z5341,Z1003,Z1003⟩,⟨(R u101 Z1901 101),Z6731,(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨Z2852,(R Z7269 u104 104),Z2852,Z2852⟩⟩,⟨⟨Z488,Z3966,Z488,Z488⟩,⟨Z1194,(R Z5734 u56 56),Z1194,Z1194⟩,⟨(R u108 Z2259 108),(R (R Z6874 u52 52) u116 116),(R u108 Z2259 108),(R u108 Z2259 108)⟩,⟨(R (R Z3076 u44 44) u52 52),(R Z7426 u104 104),(R (R Z3076 u44 44) u52 52),(R (R Z3076 u44 44) u52 52)⟩⟩,⟨⟨(R u14 Z676 14),Z4432,(R u14 Z676 14),(R u14 Z676 14)⟩,⟨(R u91 Z1387 91),(R Z6138 u104 104),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2406,(R (R (R Z7005 u52 52) u99 99) u116 116),Z2406,Z2406⟩,⟨Z3276,(R (R Z7652 u99 99) u104 104),Z3276,Z3276⟩⟩,⟨⟨(R u72 Z820 72),(R Z4712 u56 56),(R u72 Z820 72),(R u72 Z820 72)⟩,⟨(R u91 Z1584 91),Z6381,(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨Z2594,(R Z7139 u99 99),Z2594,Z2594⟩,⟨Z3443,Z7848,Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3547,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z905,Z4996,Z905,Z905⟩,⟨Z1642,(R (R Z6480 u52 52) u116 116),Z1642,Z1642⟩,⟨(R u101 Z2738 101),(R (R Z7168 u52 52) u116 116),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R u72 Z289 72),Z3783,(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u85 (R Z1093 u69 69) 85),Z5431,(R u85 (R Z1093 u69 69) 85),(R u85 (R Z1093 u69 69) 85)⟩,⟨(R (R Z2009 u99 99) u104 104),Z6765,(R (R Z2009 u99 99) u104 104),(R (R Z2009 u99 99) u104 104)⟩,⟨(R u121 Z2931 121),(R (R Z7303 u52 52) u116 116),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨(R u91 Z555 91),Z4212,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨Z1242,Z5958,Z1242,Z1242⟩,⟨(R u37 Z2284 37),Z6901,(R u37 Z2284 37),(R u37 Z2284 37)⟩,⟨Z3158,(R (R Z7475 u52 52) u116 116),Z3158,Z3158⟩⟩,⟨⟨Z732,Z4532,Z732,Z732⟩,⟨(R u91 Z1424 91),Z6233,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2443,(R (R Z7032 u52 52) u116 116),Z2443,Z2443⟩,⟨Z3307,(R (R Z7771 u99 99) u104 104),Z3307,Z3307⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z929,Z5201,Z929,Z929⟩,⟨(R u34 (R Z1736 u33 33) 34),(R (R (R Z6613 u52 52) u104 104) u116 116),(R u34 (R Z1736 u33 33) 34),(R u34 (R Z1736 u33 33) 34)⟩,⟨Z2790,Z7197,Z2790,Z2790⟩⟩,⟨⟨(R u72 Z384 72),Z3824,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨(R u85 Z1127 85),Z5529,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u34 Z2126 34),Z6801,(R u34 Z2126 34),(R u34 Z2126 34)⟩,⟨(R u57 Z2950 57),(R (R (R Z7366 u52 52) u99 99) u116 116),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z593,Z4284,Z593,Z593⟩,⟨(R u30 Z1324 30),Z6020,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨Z2330,(R (R Z6928 u52 52) u116 116),Z2330,Z2330⟩,⟨(R Z3208 u94 94),Z7507,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨Z760,Z4592,Z760,Z760⟩,⟨(R u30 Z1505 30),Z6301,(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨(R u108 Z2473 108),(R Z7060 u104 104),(R u108 Z2473 108),(R u108 Z2473 108)⟩,⟨Z3339,(R Z7794 u99 99),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3668,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u91 Z973 91),Z5255,(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R u37 Z1881 37),(R (R Z6693 u52 52) u116 116),(R u37 Z1881 37),(R u37 Z1881 37)⟩,⟨(R Z2827 u56 56),(R (R Z7234 u52 52) u116 116),(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u85 Z1175 85),Z5657,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R Z2195 u44 44),(R Z6853 u99 99),(R Z2195 u44 44),(R Z2195 u44 44)⟩,⟨Z2998,Z7389,Z2998,Z2998⟩⟩,⟨⟨Z644,Z4360,Z644,Z644⟩,⟨(R u27 Z1371 27),(R (R Z6085 u52 52) u116 116),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R Z2380 u78 78),(R (R Z6955 u52 52) u116 116),(R Z2380 u78 78),(R Z2380 u78 78)⟩,⟨Z3258,(R Z7545 u104 104),Z3258,Z3258⟩⟩,⟨⟨Z784,(R Z4660 u56 56),Z784,Z784⟩,⟨(R u30 Z1522 30),Z6339,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u34 Z2551 34),Z7090,(R u34 Z2551 34),(R u34 Z2551 34)⟩,⟨Z3386,(R Z7816 u104 104),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3721,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R Z1014 u52 52),Z5349,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨(R u101 Z1941 101),(R Z6739 u99 99),(R u101 Z1941 101),(R u101 Z1941 101)⟩,⟨Z2856,(R (R Z7279 u52 52) u116 116),Z2856,Z2856⟩⟩,⟨⟨(R Z507 u78 78),Z4072,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1206,(R Z5747 u56 56),Z1206,Z1206⟩,⟨(R u108 Z2263 108),(R (R Z6878 u52 52) u116 116),(R u108 Z2263 108),(R u108 Z2263 108)⟩,⟨(R Z3100 u116 116),Z7431,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R u14 Z680 14),(R Z4456 u56 56),(R u14 Z680 14),(R u14 Z680 14)⟩,⟨(R u91 Z1391 91),Z6158,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2417,(R Z7010 u104 104),Z2417,Z2417⟩,⟨(R Z3288 u56 56),(R Z7658 u99 99),(R Z3288 u56 56),(R Z3288 u56 56)⟩⟩,⟨⟨(R Z826 u78 78),Z4728,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 Z1591 91),(R (R Z6388 u52 52) u116 116),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨(R Z2619 u52 52),(R Z7143 u99 99),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3568,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z910,(R Z5008 u56 56),Z910,Z910⟩,⟨(R Z1654 u94 94),(R Z6580 u99 99),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u101 (R u85 Z2746 85) 101),(R Z7179 u99 99),(R u101 (R u85 Z2746 85) 101),(R u101 (R u85 Z2746 85) 101)⟩⟩,⟨⟨(R Z323 u8 8),Z3789,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨Z1107,Z5442,Z1107,Z1107⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R Z6775 u52 52) u116 116),(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2935 121),(R Z7312 u104 104),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z565,Z4228,Z565,Z565⟩,⟨(R u72 Z1246 72),Z5984,(R u72 Z1246 72),(R u72 Z1246 72)⟩,⟨(R u37 Z2294 37),(R Z6909 u104 104),(R u37 Z2294 37),(R u37 Z2294 37)⟩,⟨(R u30 Z3174 30),(R (R Z7479 u52 52) u116 116),(R u30 Z3174 30),(R u30 Z3174 30)⟩⟩,⟨⟨Z742,Z4548,Z742,Z742⟩,⟨(R u91 Z1428 91),(R Z6262 u104 104),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2450,Z7038,Z2450,Z2450⟩,⟨Z3311,(R (R Z7775 u99 99) u104 104),Z3311,Z3311⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z42 1) 34),Z3633,(R u34 (R u1 Z42 1) 34),(R u34 (R u1 Z42 1) 34)⟩,⟨Z933,Z5209,Z933,Z933⟩,⟨(R Z1787 u33 33),(R Z6618 u104 104),(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨Z2796,Z7203,Z2796,Z2796⟩⟩,⟨⟨(R u72 Z391 72),Z3835,(R u72 Z391 72),(R u72 Z391 72)⟩,⟨Z1134,Z5587,Z1134,Z1134⟩,⟨(R u108 Z2144 108),Z6805,(R u108 Z2144 108),(R u108 Z2144 108)⟩,⟨(R u57 Z2955 57),(R Z7371 u104 104),(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨(R u108 Z600 108),Z4308,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨Z1353,Z6042,Z1353,Z1353⟩,⟨(R u14 Z2342 14),Z6932,(R u14 Z2342 14),(R u14 Z2342 14)⟩,⟨Z3219,(R (R Z7531 u99 99) u104 104),Z3219,Z3219⟩⟩,⟨⟨Z768,(R Z4608 u56 56),Z768,Z768⟩,⟨(R u30 Z1509 30),(R Z6317 u104 104),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2485 u104 104),Z7068,(R Z2485 u104 104),(R Z2485 u104 104)⟩,⟨Z3351,(R (R (R Z7804 u52 52) u104 104) u116 116),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3691,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u91 Z982 91),(R Z5299 u56 56),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨(R u101 Z1890 101),(R (R Z6699 u52 52) u116 116),(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨Z2834,(R Z7259 u99 99),Z2834,Z2834⟩⟩,⟨⟨(R u65 Z450 65),Z3881,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1183,(R Z5689 u56 56),Z1183,Z1183⟩,⟨(R u108 Z2250 108),(R Z6858 u104 104),(R u108 Z2250 108),(R u108 Z2250 108)⟩,⟨(R u57 (R u27 Z3015 27) 57),Z7399,(R u57 (R u27 Z3015 27) 57),(R u57 (R u27 Z3015 27) 57)⟩⟩,⟨⟨(R (R Z666 u69 69) u78 78),Z4384,(R (R Z666 u69 69) u78 78),(R (R Z666 u69 69) u78 78)⟩,⟨(R u91 Z1378 91),Z6092,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨Z2389,(R Z6974 u104 104),Z2389,Z2389⟩,⟨Z3263,Z7555,Z3263,Z3263⟩⟩,⟨⟨(R u14 Z793 14),Z4676,(R u14 Z793 14),(R u14 Z793 14)⟩,⟨(R u27 Z1559 27),Z6345,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R Z2563 u52 52),Z7094,(R Z2563 u52 52),(R Z2563 u52 52)⟩,⟨Z3403,Z7835,Z3403,Z3403⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3746,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨Z1029,(R Z5369 u56 56),Z1029,Z1029⟩,⟨(R u37 Z1960 37),Z6745,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨Z2889,(R (R Z7283 u52 52) u116 116),Z2889,Z2889⟩⟩,⟨⟨(R Z511 u78 78),Z4088,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z5775 u56 56),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u108 Z2267 108),Z6882,(R u108 Z2267 108),(R u108 Z2267 108)⟩,⟨(R u57 Z3116 57),(R Z7456 u99 99),(R u57 Z3116 57),(R u57 Z3116 57)⟩⟩,⟨⟨(R u14 Z684 14),Z4472,(R u14 Z684 14),(R u14 Z684 14)⟩,⟨(R u27 Z1395 27),Z6185,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨Z2427,(R Z7014 u104 104),Z2427,Z2427⟩,⟨Z3292,(R Z7664 u104 104),Z3292,Z3292⟩⟩,⟨⟨(R u85 (R u65 Z862 65) 85),Z4925,(R u85 (R u65 Z862 65) 85),(R u85 (R u65 Z862 65) 85)⟩,⟨(R u91 Z1598 91),Z6396,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R (R Z2645 u99 99) u116 116),(R (R (R Z7148 u52 52) u104 104) u116 116),(R (R Z2645 u99 99) u116 116),(R (R Z2645 u99 99) u116 116)⟩,Z3486⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3575,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z918,Z5030,Z918,Z918⟩,⟨(R Z1658 u94 94),(R (R (R Z6588 u52 52) u99 99) u116 116),(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨Z2771,(R (R Z7184 u52 52) u116 116),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z332 72),Z3811,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨Z1111,Z5463,Z1111,Z1111⟩,⟨(R u57 Z2074 57),(R Z6785 u104 104),(R u57 Z2074 57),(R u57 Z2074 57)⟩,⟨(R u121 Z2941 121),Z7318,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z579,Z4244,Z579,Z579⟩,⟨(R u57 (R u27 Z1267 27) 57),(R Z5998 u104 104),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u101 Z2310 101),Z6915,(R u101 Z2310 101),(R u101 Z2310 101)⟩,⟨Z3187,(R (R Z7483 u52 52) u116 116),Z3187,Z3187⟩⟩,⟨⟨Z749,Z4564,Z749,Z749⟩,⟨Z1447,(R (R Z6277 u52 52) u116 116),Z1447,Z1447⟩,⟨(R Z2460 u44 44),Z7047,(R Z2460 u44 44),(R Z2460 u44 44)⟩,⟨Z3315,(R Z7785 u99 99),Z3315,Z3315⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3641,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u27 Z941 27),Z5241,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1818,(R (R Z6657 u52 52) u116 116),Z1818,Z1818⟩,⟨Z2802,Z7210,Z2802,Z2802⟩⟩,⟨⟨(R (R u72 Z402 72) u104 104),Z3858,(R (R u72 Z402 72) u104 104),(R (R u72 Z402 72) u104 104)⟩,⟨Z1148,Z5596,Z1148,Z1148⟩,⟨(R u108 Z2156 108),Z6824,(R u108 Z2156 108),(R u108 Z2156 108)⟩,⟨(R u121 Z2975 121),(R Z7375 u104 104),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z605,Z4328,Z605,Z605⟩,⟨Z1357,(R Z6065 u99 99),Z1357,Z1357⟩,⟨Z2358,Z6940,Z2358,Z2358⟩,⟨Z3234,(R Z7536 u99 99),Z3234,Z3234⟩⟩,⟨⟨Z773,Z4624,Z773,Z773⟩,⟨(R u30 Z1513 30),Z6328,(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨(R u57 Z2503 57),(R (R Z7078 u52 52) u116 116),(R u57 Z2503 57),(R u57 Z2503 57)⟩,⟨Z3372,(R (R (R Z7808 u52 52) u104 104) u116 116),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3707,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z992,Z5317,Z992,Z992⟩,⟨(R u101 Z1895 101),Z6725,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2841,(R Z7264 u99 99),Z2841,Z2841⟩⟩,⟨⟨(R u14 Z471 14),Z3888,(R u14 Z471 14),(R u14 Z471 14)⟩,⟨(R u85 Z1188 85),Z5700,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u108 Z2254 108),(R Z6862 u104 104),(R u108 Z2254 108),(R u108 Z2254 108)⟩,⟨(R u121 (R u91 Z3041 91) 121),(R (R Z7407 u52 52) u116 116),(R u121 (R u91 Z3041 91) 121),(R u121 (R u91 Z3041 91) 121)⟩⟩,⟨⟨(R u14 Z672 14),Z4412,(R u14 Z672 14),(R u14 Z672 14)⟩,⟨(R u91 Z1382 91),Z6114,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨Z2398,Z6979,Z2398,Z2398⟩,⟨Z3268,(R (R Z7561 u52 52) u116 116),Z3268,Z3268⟩⟩,⟨⟨Z809,Z4692,Z809,Z809⟩,⟨(R u27 Z1570 27),(R Z6369 u104 104),(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R (R Z2590 u98 98) u116 116),(R (R Z7114 u52 52) u116 116),(R (R Z2590 u98 98) u116 116),(R (R Z2590 u98 98) u116 116)⟩,⟨Z3434,Z7840,Z3434,Z3434⟩⟩⟩,⟨⟨⟨(R u72 Z186 72),Z3758,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨(R Z1040 u116 116),Z5380,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u37 Z1970 37),(R Z6755 u99 99),(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R Z2907 u116 116),(R (R Z7288 u52 52) u116 116),(R Z2907 u116 116),(R Z2907 u116 116)⟩⟩,⟨⟨(R u27 Z522 27),Z4104,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u72 Z1233 72),(R Z5834 u56 56),(R u72 Z1233 72),(R u72 Z1233 72)⟩,⟨(R u108 Z2271 108),Z6889,(R u108 Z2271 108),(R u108 Z2271 108)⟩,⟨(R u121 Z3136 121),(R Z7460 u99 99),(R u121 Z3136 121),(R u121 Z3136 121)⟩⟩,⟨⟨(R u30 (R u14 Z688 14) 30),Z4492,(R u30 (R u14 Z688 14) 30),(R u30 (R u14 Z688 14) 30)⟩,⟨(R u27 Z1400 27),(R Z6202 u104 104),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2431,Z7024,Z2431,Z2431⟩,⟨Z3298,Z7675,Z3298,Z3298⟩⟩,⟨⟨Z883,Z4942,Z883,Z883⟩,⟨Z1615,(R Z6462 u104 104),Z1615,Z1615⟩,⟨(R u37 Z2706 37),Z7158,(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3508⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z898,Z4985,Z898,Z898⟩,⟨Z1626,(R (R Z6477 u52 52) u116 116),Z1626,Z1626⟩,⟨(R u101 Z2732 101),Z7165,(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨Z247,Z3775,Z247,Z247⟩,⟨(R u85 (R Z1089 u69 69) 85),(R Z5412 u56 56),(R u85 (R Z1089 u69 69) 85),(R u85 (R Z1089 u69 69) 85)⟩,⟨(R u101 Z1998 101),Z6761,(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2916 57),(R Z7298 u99 99),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨(R u91 Z548 91),Z4192,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨Z1238,(R Z5870 u56 56),Z1238,Z1238⟩,⟨Z2276,Z6898,Z2276,Z2276⟩,⟨(R u121 Z3144 121),(R Z7466 u104 104),(R u121 Z3144 121),(R u121 Z3144 121)⟩⟩,⟨⟨Z726,Z4520,Z726,Z726⟩,⟨(R u91 Z1421 91),(R (R Z6219 u52 52) u116 116),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2437,Z7029,Z2437,Z2437⟩,⟨Z3304,(R (R Z7683 u52 52) u116 116),Z3304,Z3304⟩⟩⟩,⟨⟨⟨Z35,Z3603,Z35,Z35⟩,⟨Z925,Z5196,Z925,Z925⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u38 38),(R Z6606 u104 104),(R (R u34 (R Z1733 u33 33) 34) u38 38),(R (R u34 (R Z1733 u33 33) 34) u38 38)⟩,⟨(R (R Z2779 u38 38) u56 56),(R Z7193 u99 99),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z380 72),Z3818,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u85 Z1122 85),(R Z5505 u56 56),(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2112,(R Z6797 u99 99),Z2112,Z2112⟩,⟨(R u57 Z2947 57),Z7341,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R Z589 u44 44),Z4272,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u121 (R u91 Z1295 91) 121),(R (R Z6013 u52 52) u116 116),(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u101 Z2320 101),(R Z6924 u104 104),(R u101 Z2320 101),(R u101 Z2320 101)⟩,⟨Z3201,(R Z7503 u99 99),Z3201,Z3201⟩⟩,⟨⟨Z757,Z4580,Z757,Z757⟩,⟨(R u30 Z1502 30),Z6293,(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨(R u108 Z2467 108),Z7054,(R u108 Z2467 108),(R u108 Z2467 108)⟩,⟨Z3322,(R (R (R Z7791 u52 52) u99 99) u116 116),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3661,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u91 Z967 91),Z5252,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R Z6689 u52 52) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116),(R (R (R (R Z1867 u98 98) u99 99) u104 104) u116 116)⟩,⟨Z2817,(R Z7230 u104 104),Z2817,Z2817⟩⟩,⟨⟨(R u1 Z411 1),Z3863,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1167,(R Z5634 u56 56),Z1167,Z1167⟩,⟨Z2188,(R Z6850 u99 99),Z2188,Z2188⟩,⟨(R u121 Z2980 121),Z7386,(R u121 Z2980 121),(R u121 Z2980 121)⟩⟩,⟨⟨Z612,Z4344,Z612,Z612⟩,⟨(R u27 Z1367 27),(R Z6072 u104 104),(R u27 Z1367 27),(R u27 Z1367 27)⟩,⟨(R Z2377 u78 78),(R Z6951 u104 104),(R Z2377 u78 78),(R Z2377 u78 78)⟩,⟨Z3247,(R (R (R Z7542 u52 52) u104 104) u116 116),Z3247,Z3247⟩⟩,⟨⟨(R u14 Z778 14),Z4648,(R u14 Z778 14),(R u14 Z778 14)⟩,⟨(R u30 Z1518 30),(R (R Z6336 u52 52) u116 116),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨Z2537,(R Z7086 u99 99),Z2537,Z2537⟩,⟨Z3382,(R (R (R Z7813 u52 52) u104 104) u116 116),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z161,Z3716,Z161,Z161⟩,⟨Z1006,Z5342,Z1006,Z1006⟩,⟨(R u101 (R Z1904 u69 69) 101),Z6732,(R u101 (R Z1904 u69 69) 101),(R u101 (R Z1904 u69 69) 101)⟩,⟨Z2853,(R Z7270 u104 104),Z2853,Z2853⟩⟩,⟨⟨Z499,Z4056,Z499,Z499⟩,⟨Z1199,Z5736,Z1199,Z1199⟩,⟨(R u108 Z2260 108),Z6875,(R u108 Z2260 108),(R u108 Z2260 108)⟩,⟨(R (R Z3077 u44 44) u52 52),Z7428,(R (R Z3077 u44 44) u52 52),(R (R Z3077 u44 44) u52 52)⟩⟩,⟨⟨(R u30 (R u14 Z677 14) 30),Z4436,(R u30 (R u14 Z677 14) 30),(R u30 (R u14 Z677 14) 30)⟩,⟨(R u91 Z1388 91),(R (R Z6153 u52 52) u116 116),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2411,(R Z7006 u99 99),Z2411,Z2411⟩,⟨Z3277,(R Z7654 u99 99),Z3277,Z3277⟩⟩,⟨⟨(R u72 Z821 72),(R Z4716 u56 56),(R u72 Z821 72),(R u72 Z821 72)⟩,⟨(R u91 Z1585 91),(R (R Z6385 u52 52) u116 116),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2613,(R Z7140 u99 99),Z2613,Z2613⟩,⟨Z3460,(R (R Z7849 u52 52) u116 116),Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u33 33),Z3550,(R (R u1 Z18 1) u33 33),(R (R u1 Z18 1) u33 33)⟩,⟨Z906,Z4997,Z906,Z906⟩,⟨Z1651,Z6487,Z1651,Z1651⟩,⟨(R u101 Z2740 101),(R (R Z7169 u52 52) u116 116),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3784,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u85 (R Z1094 u69 69) 85),Z5432,(R u85 (R Z1094 u69 69) 85),(R u85 (R Z1094 u69 69) 85)⟩,⟨(R (R Z2032 u38 38) u56 56),Z6767,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2932 121),Z7304,(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨(R u91 Z557 91),Z4216,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u72 Z1243 72),Z5965,(R u72 Z1243 72),(R u72 Z1243 72)⟩,⟨(R u37 Z2285 37),Z6902,(R u37 Z2285 37),(R u37 Z2285 37)⟩,⟨(R u30 Z3167 30),Z7476,(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩,⟨⟨Z733,Z4536,Z733,Z733⟩,⟨(R u91 Z1425 91),Z6237,(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2444,(R (R Z7033 u52 52) u116 116),Z2444,Z2444⟩,⟨Z3308,(R (R (R (R Z7772 u52 52) u99 99) u104 104) u116 116),Z3308,Z3308⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z39 1) 34),Z3619,(R u34 (R u1 Z39 1) 34),(R u34 (R u1 Z39 1) 34)⟩,⟨Z930,Z5202,Z930,Z930⟩,⟨(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R (R Z6614 u52 52) u104 104) u116 116),(R (R u34 (R Z1737 u33 33) 34) u38 38),(R (R u34 (R Z1737 u33 33) 34) u38 38)⟩,⟨Z2792,(R (R Z7198 u52 52) u116 116),Z2792,Z2792⟩⟩,⟨⟨(R u72 Z385 72),Z3825,(R u72 Z385 72),(R u72 Z385 72)⟩,⟨(R u85 Z1128 85),(R Z5538 u56 56),(R u85 Z1128 85),(R u85 Z1128 85)⟩,⟨(R u34 Z2134 34),(R (R Z6802 u52 52) u116 116),(R u34 Z2134 34),(R u34 Z2134 34)⟩,⟨(R u57 Z2951 57),(R Z7367 u99 99),(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨(R u108 Z595 108),Z4292,(R u108 Z595 108),(R u108 Z595 108)⟩,⟨Z1331,Z6030,Z1331,Z1331⟩,⟨Z2335,Z6929,Z2335,Z2335⟩,⟨(R Z3209 u94 94),(R (R Z7508 u52 52) u116 116),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨Z763,Z4596,Z763,Z763⟩,⟨(R u30 (R u14 Z1506 14) 30),(R Z6313 u99 99),(R u30 (R u14 Z1506 14) 30),(R u30 (R u14 Z1506 14) 30)⟩,⟨(R u108 Z2474 108),Z7062,(R u108 Z2474 108),(R u108 Z2474 108)⟩,⟨Z3340,(R Z7795 u99 99),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3670,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R u91 Z977 91),(R Z5264 u56 56),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u37 Z1885 37),(R (R Z6695 u52 52) u116 116),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2829 u56 56),Z7235,(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R u65 Z441 65),Z3874,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u85 Z1176 85),(R Z5659 u56 56),(R u85 Z1176 85),(R u85 Z1176 85)⟩,⟨(R u108 Z2197 108),(R Z6854 u99 99),(R u108 Z2197 108),(R u108 Z2197 108)⟩,⟨(R u57 (R u27 Z3003 27) 57),Z7390,(R u57 (R u27 Z3003 27) 57),(R u57 (R u27 Z3003 27) 57)⟩⟩,⟨⟨Z656,Z4364,Z656,Z656⟩,⟨(R u27 Z1372 27),(R (R Z6086 u52 52) u116 116),(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R Z2381 u78 78),Z6956,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3259,Z7552,Z3259,Z3259⟩⟩,⟨⟨Z787,Z4664,Z787,Z787⟩,⟨Z1553,Z6341,Z1553,Z1553⟩,⟨(R u34 Z2558 34),(R (R Z7091 u52 52) u116 116),(R u34 Z2558 34),(R u34 Z2558 34)⟩,⟨Z3388,(R Z7817 u104 104),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3722,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨Z1018,Z5358,Z1018,Z1018⟩,⟨(R (R Z1957 u98 98) u104 104),Z6742,(R (R Z1957 u98 98) u104 104),(R (R Z1957 u98 98) u104 104)⟩,⟨Z2857,Z7280,Z2857,Z2857⟩⟩,⟨⟨(R Z508 u78 78),Z4076,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1212,(R Z5748 u56 56),Z1212,Z1212⟩,⟨(R u108 Z2264 108),(R (R Z6879 u52 52) u116 116),(R u108 Z2264 108),(R u108 Z2264 108)⟩,⟨Z3105,Z7432,Z3105,Z3105⟩⟩,⟨⟨(R u30 (R u14 Z681 14) 30),Z4460,(R u30 (R u14 Z681 14) 30),(R u30 (R u14 Z681 14) 30)⟩,⟨(R u91 Z1392 91),Z6170,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2418,(R Z7011 u104 104),Z2418,Z2418⟩,⟨(R Z3289 u56 56),(R Z7661 u104 104),(R Z3289 u56 56),(R Z3289 u56 56)⟩⟩,⟨⟨Z830,Z4732,Z830,Z830⟩,⟨(R u91 Z1592 91),Z6389,(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R (R Z2641 u99 99) u116 116),(R Z7144 u99 99),(R (R Z2641 u99 99) u116 116),(R (R Z2641 u99 99) u116 116)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3569,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z911,Z5014,Z911,Z911⟩,⟨(R Z1655 u94 94),(R (R (R Z6585 u52 52) u99 99) u116 116),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨Z2753,(R Z7180 u104 104),Z2753,Z2753⟩⟩,⟨⟨(R Z324 u8 8),Z3791,(R Z324 u8 8),(R Z324 u8 8)⟩,⟨Z1108,Z5443,Z1108,Z1108⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z6776,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2936 121),Z7315,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z567,Z4232,Z567,Z567⟩,⟨(R u72 Z1247 72),(R Z5993 u99 99),(R u72 Z1247 72),(R u72 Z1247 72)⟩,⟨(R u37 Z2296 37),Z6911,(R u37 Z2296 37),(R u37 Z2296 37)⟩,⟨(R u30 Z3178 30),Z7480,(R u30 Z3178 30),(R u30 Z3178 30)⟩⟩,⟨⟨Z744,Z4552,Z744,Z744⟩,⟨(R u91 Z1429 91),Z6269,(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2451,Z7039,Z2451,Z2451⟩,⟨Z3312,(R Z7782 u99 99),Z3312,Z3312⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z934,Z5211,Z934,Z934⟩,⟨(R Z1788 u33 33),(R Z6622 u104 104),(R Z1788 u33 33),(R Z1788 u33 33)⟩,⟨Z2797,(R Z7206 u99 99),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z393 72),Z3839,(R u72 Z393 72),(R u72 Z393 72)⟩,⟨Z1137,Z5592,Z1137,Z1137⟩,⟨(R u108 Z2147 108),(R Z6820 u99 99),(R u108 Z2147 108),(R u108 Z2147 108)⟩,⟨(R u57 Z2956 57),(R Z7372 u104 104),(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨Z602,Z4312,Z602,Z602⟩,⟨(R Z1354 u94 94),Z6044,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u14 Z2345 14),Z6934,(R u14 Z2345 14),(R u14 Z2345 14)⟩,⟨Z3220,(R Z7533 u99 99),Z3220,Z3220⟩⟩,⟨⟨Z770,Z4612,Z770,Z770⟩,⟨(R u30 (R u14 Z1510 14) 30),(R Z6318 u104 104),(R u30 (R u14 Z1510 14) 30),(R u30 (R u14 Z1510 14) 30)⟩,⟨(R u57 Z2490 57),(R Z7073 u99 99),(R u57 Z2490 57),(R u57 Z2490 57)⟩,⟨Z3352,(R Z7805 u104 104),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z113,Z3692,Z113,Z113⟩,⟨Z985,(R Z5308 u56 56),Z985,Z985⟩,⟨(R u101 Z1891 101),Z6719,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨Z2837,(R (R (R Z7261 u52 52) u99 99) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z455,Z3883,Z455,Z455⟩,⟨Z1184,Z5693,Z1184,Z1184⟩,⟨(R u108 Z2251 108),(R (R (R Z6859 u52 52) u104 104) u116 116),(R u108 Z2251 108),(R u108 Z2251 108)⟩,⟨(R u121 (R u91 Z3029 91) 121),(R Z7403 u104 104),(R u121 (R u91 Z3029 91) 121),(R u121 (R u91 Z3029 91) 121)⟩⟩,⟨⟨(R (R Z668 u69 69) u78 78),Z4388,(R (R Z668 u69 69) u78 78),(R (R Z668 u69 69) u78 78)⟩,⟨(R u91 Z1379 91),Z6094,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨Z2392,Z6976,Z2392,Z2392⟩,⟨Z3264,(R (R Z7557 u52 52) u116 116),Z3264,Z3264⟩⟩,⟨⟨Z796,(R Z4680 u56 56),Z796,Z796⟩,⟨(R u27 Z1560 27),(R Z6365 u99 99),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨Z2574,(R Z7109 u99 99),Z2574,Z2574⟩,⟨Z3408,Z7836,Z3408,Z3408⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3750,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1036,Z5373,Z1036,Z1036⟩,⟨(R u37 Z1961 37),Z6746,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨Z2894,Z7284,Z2894,Z2894⟩⟩,⟨⟨Z512,Z4092,Z512,Z512⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z5784 u56 56),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u108 Z2268 108),Z6883,(R u108 Z2268 108),(R u108 Z2268 108)⟩,⟨(R u57 Z3117 57),(R (R (R Z7457 u52 52) u99 99) u116 116),(R u57 Z3117 57),(R u57 Z3117 57)⟩⟩,⟨⟨(R u30 (R u14 Z685 14) 30),Z4476,(R u30 (R u14 Z685 14) 30),(R u30 (R u14 Z685 14) 30)⟩,⟨(R u27 Z1397 27),(R Z6198 u99 99),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨Z2428,(R Z7015 u104 104),Z2428,Z2428⟩,⟨Z3294,(R Z7665 u104 104),Z3294,Z3294⟩⟩,⟨⟨(R u65 Z866 65),Z4927,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1606,(R Z6459 u99 99),Z1606,Z1606⟩,⟨(R Z2646 u99 99),(R Z7149 u104 104),(R Z2646 u99 99),(R Z2646 u99 99)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3577,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z920,(R Z5032 u56 56),Z920,Z920⟩,⟨(R u101 (R u65 Z1703 65) 101),(R Z6590 u99 99),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨(R (R Z2774 u38 38) u56 56),Z7185,(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z334 72),Z3813,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u30 Z1112 30),(R Z5490 u56 56),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨(R u57 Z2076 57),(R (R Z6789 u52 52) u116 116),(R u57 Z2076 57),(R u57 Z2076 57)⟩,⟨(R u121 Z2943 121),(R Z7334 u99 99),(R u121 Z2943 121),(R u121 Z2943 121)⟩⟩,⟨⟨Z582,Z4248,Z582,Z582⟩,⟨(R u57 (R u27 Z1269 27) 57),(R Z5999 u104 104),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u101 Z2311 101),Z6916,(R u101 Z2311 101),(R u101 Z2311 101)⟩,⟨Z3192,(R (R Z7484 u52 52) u116 116),Z3192,Z3192⟩⟩,⟨⟨Z751,Z4568,Z751,Z751⟩,⟨(R u85 Z1487 85),(R (R Z6278 u52 52) u116 116),(R u85 Z1487 85),(R u85 Z1487 85)⟩,⟨(R Z2461 u44 44),Z7048,(R Z2461 u44 44),(R Z2461 u44 44)⟩,⟨Z3316,(R (R (R Z7787 u52 52) u99 99) u116 116),Z3316,Z3316⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3642,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u27 Z945 27),Z5242,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u34 Z1819 34),(R (R Z6658 u52 52) u116 116),(R u34 Z1819 34),(R u34 Z1819 34)⟩,⟨Z2803,(R (R Z7211 u52 52) u116 116),Z2803,Z2803⟩⟩,⟨⟨(R (R u72 Z403 72) u104 104),Z3859,(R (R u72 Z403 72) u104 104),(R (R u72 Z403 72) u104 104)⟩,⟨Z1154,Z5602,Z1154,Z1154⟩,⟨(R u108 Z2159 108),(R (R Z6825 u52 52) u116 116),(R u108 Z2159 108),(R u108 Z2159 108)⟩,⟨(R u121 Z2976 121),(R Z7376 u104 104),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u108 Z606 108),Z4329,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨(R Z1358 u94 94),(R Z6066 u99 99),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2361,(R (R Z6942 u52 52) u116 116),Z2361,Z2361⟩,⟨Z3236,(R Z7537 u99 99),Z3236,Z3236⟩⟩,⟨⟨Z774,Z4628,Z774,Z774⟩,⟨(R u30 (R u14 Z1514 14) 30),Z6329,(R u30 (R u14 Z1514 14) 30),(R u30 (R u14 Z1514 14) 30)⟩,⟨(R u121 Z2516 121),Z7079,(R u121 Z2516 121),(R u121 Z2516 121)⟩,⟨Z3373,(R Z7809 u104 104),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3708,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z995,Z5327,Z995,Z995⟩,⟨(R u101 Z1896 101),(R (R Z6727 u52 52) u116 116),(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨Z2842,(R Z7266 u104 104),Z2842,Z2842⟩⟩,⟨⟨(R u14 Z472 14),Z3890,(R u14 Z472 14),(R u14 Z472 14)⟩,⟨(R u85 Z1189 85),(R Z5713 u56 56),(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u108 Z2255 108),(R (R Z6870 u52 52) u116 116),(R u108 Z2255 108),(R u108 Z2255 108)⟩,⟨Z3052,Z7408,Z3052,Z3052⟩⟩,⟨⟨(R u14 Z673 14),Z4416,(R u14 Z673 14),(R u14 Z673 14)⟩,⟨(R u91 Z1383 91),Z6116,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2399,(R (R Z7001 u99 99) u104 104),Z2399,Z2399⟩,⟨Z3270,(R (R Z7562 u52 52) u116 116),Z3270,Z3270⟩⟩,⟨⟨(R u72 Z811 72),(R Z4696 u56 56),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨(R u27 Z1571 27),(R Z6370 u104 104),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R (R Z2591 u98 98) u116 116),Z7115,(R (R Z2591 u98 98) u116 116),(R (R Z2591 u98 98) u116 116)⟩,⟨Z3437,(R (R Z7843 u52 52) u116 116),Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z191,Z3760,Z191,Z191⟩,⟨(R Z1041 u116 116),Z5398,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨(R u37 Z1971 37),(R Z6756 u104 104),(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R (R Z2908 u104 104) u116 116),(R (R Z7289 u52 52) u116 116),(R (R Z2908 u104 104) u116 116),(R (R Z2908 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z528 27),(R Z4108 u56 56),(R u27 Z528 27),(R u27 Z528 27)⟩,⟨Z1234,(R Z5847 u56 56),Z1234,Z1234⟩,⟨(R u108 Z2272 108),(R Z6892 u99 99),(R u108 Z2272 108),(R u108 Z2272 108)⟩,⟨(R u121 Z3137 121),(R Z7462 u104 104),(R u121 Z3137 121),(R u121 Z3137 121)⟩⟩,⟨⟨(R u14 Z689 14),(R Z4500 u56 56),(R u14 Z689 14),(R u14 Z689 14)⟩,⟨(R u27 Z1401 27),(R Z6204 u104 104),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2432,Z7025,Z2432,Z2432⟩,⟨Z3299,Z7676,Z3299,Z3299⟩⟩,⟨⟨Z887,Z4945,Z887,Z887⟩,⟨(R u30 Z1617 30),(R Z6463 u104 104),(R u30 Z1617 30),(R u30 Z1617 30)⟩,⟨(R u37 Z2708 37),(R (R Z7159 u52 52) u116 116),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3509⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3545,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z901,Z4986,Z901,Z901⟩,⟨Z1631,(R (R Z6478 u52 52) u116 116),Z1631,Z1631⟩,⟨(R u101 Z2734 101),Z7166,(R u101 Z2734 101),(R u101 Z2734 101)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),Z3776,(R (R Z270 u8 8) u38 38),(R (R Z270 u8 8) u38 38)⟩,⟨(R u85 (R Z1091 u69 69) 85),(R Z5413 u56 56),(R u85 (R Z1091 u69 69) 85),(R u85 (R Z1091 u69 69) 85)⟩,⟨(R u101 Z1999 101),Z6762,(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2929 57),(R Z7299 u104 104),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨(R u91 Z550 91),Z4196,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u72 Z1239 72),(R Z5871 u56 56),(R u72 Z1239 72),(R u72 Z1239 72)⟩,⟨(R u37 Z2278 37),Z6899,(R u37 Z2278 37),(R u37 Z2278 37)⟩,⟨(R u121 Z3150 121),(R Z7467 u104 104),(R u121 Z3150 121),(R u121 Z3150 121)⟩⟩,⟨⟨Z728,Z4524,Z728,Z728⟩,⟨(R u91 Z1422 91),(R (R Z6220 u52 52) u116 116),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2438,Z7030,Z2438,Z2438⟩,⟨Z3305,(R (R Z7684 u52 52) u116 116),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3613,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z927,Z5197,Z927,Z927⟩,⟨(R (R u34 (R Z1734 u33 33) 34) u38 38),(R Z6608 u104 104),(R (R u34 (R Z1734 u33 33) 34) u38 38),(R (R u34 (R Z1734 u33 33) 34) u38 38)⟩,⟨Z2781,(R Z7194 u104 104),Z2781,Z2781⟩⟩,⟨⟨(R u72 Z381 72),Z3820,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨(R u85 Z1124 85),Z5516,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨Z2117,(R Z6798 u104 104),Z2117,Z2117⟩,⟨(R u57 Z2948 57),(R (R Z7362 u99 99) u104 104),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R Z590 u44 44),Z4276,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨(R u121 (R u91 Z1296 91) 121),(R (R Z6014 u52 52) u116 116),(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨(R u101 Z2322 101),Z6926,(R u101 Z2322 101),(R u101 Z2322 101)⟩,⟨(R Z3206 u94 94),(R Z7504 u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z758,Z4584,Z758,Z758⟩,⟨(R u30 (R u14 Z1503 14) 30),Z6294,(R u30 (R u14 Z1503 14) 30),(R u30 (R u14 Z1503 14) 30)⟩,⟨(R u108 Z2468 108),Z7056,(R u108 Z2468 108),(R u108 Z2468 108)⟩,⟨Z3327,(R (R (R Z7792 u52 52) u99 99) u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z88,Z3663,Z88,Z88⟩,⟨(R u91 Z970 91),Z5253,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R u37 Z1879 37),(R (R Z6690 u52 52) u116 116),(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2819,Z7232,Z2819,Z2819⟩⟩,⟨⟨Z429,Z3864,Z429,Z429⟩,⟨Z1168,Z5644,Z1168,Z1168⟩,⟨(R Z2193 u44 44),(R Z6851 u99 99),(R Z2193 u44 44),(R Z2193 u44 44)⟩,⟨(R u121 Z2981 121),Z7387,(R u121 Z2981 121),(R u121 Z2981 121)⟩⟩,⟨⟨Z618,Z4348,Z618,Z618⟩,⟨(R u27 Z1368 27),Z6080,(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R Z2378 u78 78),Z6953,(R Z2378 u78 78),(R Z2378 u78 78)⟩,⟨Z3251,(R Z7543 u104 104),Z3251,Z3251⟩⟩,⟨⟨(R u14 Z781 14),Z4652,(R u14 Z781 14),(R u14 Z781 14)⟩,⟨(R u30 (R u14 Z1519 14) 30),Z6337,(R u30 (R u14 Z1519 14) 30),(R u30 (R u14 Z1519 14) 30)⟩,⟨Z2541,(R Z7087 u104 104),Z2541,Z2541⟩,⟨Z3384,(R (R (R Z7814 u52 52) u104 104) u116 116),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3718,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R Z1011 u52 52),Z5347,(R Z1011 u52 52),(R Z1011 u52 52)⟩,⟨(R u101 Z1939 101),Z6734,(R u101 Z1939 101),(R u101 Z1939 101)⟩,⟨Z2854,(R Z7271 u104 104),Z2854,Z2854⟩⟩,⟨⟨Z501,Z4060,Z501,Z501⟩,⟨Z1201,(R Z5739 u56 56),Z1201,Z1201⟩,⟨(R u108 Z2261 108),Z6876,(R u108 Z2261 108),(R u108 Z2261 108)⟩,⟨(R u108 Z3090 108),Z7429,(R u108 Z3090 108),(R u108 Z3090 108)⟩⟩,⟨⟨(R u14 Z678 14),Z4444,(R u14 Z678 14),(R u14 Z678 14)⟩,⟨(R u91 Z1389 91),(R (R Z6154 u52 52) u116 116),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2414,(R Z7007 u99 99),Z2414,Z2414⟩,⟨Z3280,(R Z7655 u99 99),Z3280,Z3280⟩⟩,⟨⟨Z822,(R Z4720 u56 56),Z822,Z822⟩,⟨(R u91 Z1586 91),(R (R Z6386 u52 52) u116 116),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R Z2616 u52 52),(R (R (R Z7141 u52 52) u99 99) u116 116),(R Z2616 u52 52),(R Z2616 u52 52)⟩,⟨Z3463,(R (R Z7851 u52 52) u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3551,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z908,Z4999,Z908,Z908⟩,⟨Z1652,(R (R Z6570 u99 99) u104 104),Z1652,Z1652⟩,⟨(R u101 (R u85 Z2742 85) 101),Z7171,(R u101 (R u85 Z2742 85) 101),(R u101 (R u85 Z2742 85) 101)⟩⟩,⟨⟨Z300,Z3786,Z300,Z300⟩,⟨Z1095,Z5433,Z1095,Z1095⟩,⟨(R (R Z2033 u8 8) u38 38),(R Z6770 u99 99),(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2933 121),Z7308,(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨(R u91 Z558 91),Z4220,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u72 Z1244 72),Z5966,(R u72 Z1244 72),(R u72 Z1244 72)⟩,⟨(R u37 Z2290 37),Z6905,(R u37 Z2290 37),(R u37 Z2290 37)⟩,⟨Z3172,Z7477,Z3172,Z3172⟩⟩,⟨⟨Z734,(R Z4540 u56 56),Z734,Z734⟩,⟨(R u91 Z1426 91),Z6245,(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2445,Z7034,Z2445,Z2445⟩,⟨Z3309,(R (R Z7773 u99 99) u104 104),Z3309,Z3309⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z931,(R Z5204 u56 56),Z931,Z931⟩,⟨Z1773,(R (R (R Z6615 u52 52) u104 104) u116 116),Z1773,Z1773⟩,⟨Z2794,Z7199,Z2794,Z2794⟩⟩,⟨⟨(R u72 Z387 72),Z3830,(R u72 Z387 72),(R u72 Z387 72)⟩,⟨(R u85 Z1131 85),(R Z5568 u56 56),(R u85 Z1131 85),(R u85 Z1131 85)⟩,⟨(R u34 Z2135 34),Z6803,(R u34 Z2135 34),(R u34 Z2135 34)⟩,⟨(R u57 Z2952 57),(R Z7368 u99 99),(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z596,(R Z4300 u56 56),Z596,Z596⟩,⟨Z1347,Z6036,Z1347,Z1347⟩,⟨(R u14 Z2336 14),Z6930,(R u14 Z2336 14),(R u14 Z2336 14)⟩,⟨(R Z3210 u94 94),Z7509,(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨Z765,Z4600,Z765,Z765⟩,⟨(R u30 Z1507 30),(R Z6314 u99 99),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨Z2477,(R (R Z7064 u52 52) u116 116),Z2477,Z2477⟩,⟨Z3341,(R Z7796 u99 99),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3689,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u91 Z979 91),(R Z5273 u56 56),(R u91 Z979 91),(R u91 Z979 91)⟩,⟨(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R Z6696 u52 52) u116 116),(R (R u37 (R Z1888 u33 33) 37) u38 38),(R (R u37 (R Z1888 u33 33) 37) u38 38)⟩,⟨(R Z2830 u56 56),Z7236,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R u65 Z443 65),Z3875,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u85 Z1177 85),(R Z5668 u56 56),(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u108 Z2203 108),(R Z6855 u99 99),(R u108 Z2203 108),(R u108 Z2203 108)⟩,⟨(R u57 (R u27 Z3012 27) 57),(R (R Z7392 u52 52) u116 116),(R u57 (R u27 Z3012 27) 57),(R u57 (R u27 Z3012 27) 57)⟩⟩,⟨⟨Z660,Z4368,Z660,Z660⟩,⟨(R u27 Z1374 27),(R (R Z6087 u52 52) u116 116),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2382,Z6957,Z2382,Z2382⟩,⟨Z3260,(R (R Z7553 u52 52) u116 116),Z3260,Z3260⟩⟩,⟨⟨(R u14 Z789 14),Z4668,(R u14 Z789 14),(R u14 Z789 14)⟩,⟨(R u27 Z1554 27),Z6342,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u34 Z2560 34),Z7092,(R u34 Z2560 34),(R u34 Z2560 34)⟩,⟨Z3390,(R (R Z7833 u52 52) u116 116),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u72 Z172 72),Z3724,(R u72 Z172 72),(R u72 Z172 72)⟩,⟨Z1026,(R Z5359 u56 56),Z1026,Z1026⟩,⟨Z1958,Z6743,Z1958,Z1958⟩,⟨Z2858,Z7281,Z2858,Z2858⟩⟩,⟨⟨Z509,Z4080,Z509,Z509⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z5749 u56 56),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u108 Z2265 108),(R (R Z6880 u52 52) u116 116),(R u108 Z2265 108),(R u108 Z2265 108)⟩,⟨(R u57 Z3106 57),(R (R Z7453 u99 99) u104 104),(R u57 Z3106 57),(R u57 Z3106 57)⟩⟩,⟨⟨(R u14 Z682 14),Z4464,(R u14 Z682 14),(R u14 Z682 14)⟩,⟨(R u91 Z1393 91),Z6173,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2420,(R (R (R Z7012 u52 52) u104 104) u116 116),Z2420,Z2420⟩,⟨(R Z3290 u56 56),(R Z7662 u104 104),(R Z3290 u56 56),(R Z3290 u56 56)⟩⟩,⟨⟨(R Z852 u21 21),Z4921,(R Z852 u21 21),(R Z852 u21 21)⟩,⟨(R u91 Z1596 91),Z6391,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2642 u116 116),(R Z7146 u104 104),(R Z2642 u116 116),(R Z2642 u116 116)⟩,Z3479⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3572,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z913,Z5021,Z913,Z913⟩,⟨(R Z1656 u94 94),(R (R (R Z6586 u52 52) u99 99) u116 116),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨Z2758,Z7182,Z2758,Z2758⟩⟩,⟨⟨Z326,Z3792,Z326,Z326⟩,⟨(R u30 Z1109 30),Z5457,(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨(R u57 Z2067 57),Z6781,(R u57 Z2067 57),(R u57 Z2067 57)⟩,⟨(R u121 Z2939 121),(R (R Z7316 u52 52) u116 116),(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z570,Z4236,Z570,Z570⟩,⟨Z1249,(R Z5994 u99 99),Z1249,Z1249⟩,⟨(R u101 Z2304 101),(R (R Z6913 u52 52) u116 116),(R u101 Z2304 101),(R u101 Z2304 101)⟩,⟨Z3179,Z7481,Z3179,Z3179⟩⟩,⟨⟨Z745,Z4556,Z745,Z745⟩,⟨(R u91 Z1430 91),Z6270,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨Z2455,(R Z7044 u99 99),Z2455,Z2455⟩,⟨Z3313,(R (R (R Z7783 u52 52) u99 99) u116 116),Z3313,Z3313⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z44 1) 34),Z3637,(R u34 (R u1 Z44 1) 34),(R u34 (R u1 Z44 1) 34)⟩,⟨Z935,(R Z5218 u56 56),Z935,Z935⟩,⟨(R Z1789 u33 33),(R Z6626 u104 104),(R Z1789 u33 33),(R Z1789 u33 33)⟩,⟨Z2800,(R Z7207 u104 104),Z2800,Z2800⟩⟩,⟨⟨(R u72 Z396 72),Z3840,(R u72 Z396 72),(R u72 Z396 72)⟩,⟨Z1140,Z5593,Z1140,Z1140⟩,⟨Z2150,(R Z6821 u104 104),Z2150,Z2150⟩,⟨(R u121 Z2973 121),(R (R (R Z7373 u52 52) u104 104) u116 116),(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨Z603,Z4320,Z603,Z603⟩,⟨(R Z1355 u94 94),Z6046,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u14 Z2348 14),(R Z6937 u99 99),(R u14 Z2348 14),(R u14 Z2348 14)⟩,⟨Z3232,(R Z7534 u99 99),Z3232,Z3232⟩⟩,⟨⟨Z771,Z4616,Z771,Z771⟩,⟨(R u30 Z1511 30),(R Z6320 u104 104),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨(R u57 Z2493 57),(R Z7074 u104 104),(R u57 Z2493 57),(R u57 Z2493 57)⟩,⟨Z3353,(R Z7806 u104 104),Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3694,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z989,Z5314,Z989,Z989⟩,⟨(R u101 Z1892 101),(R Z6722 u99 99),(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨Z2839,(R Z7262 u99 99),Z2839,Z2839⟩⟩,⟨⟨Z459,Z3886,Z459,Z459⟩,⟨(R u85 Z1186 85),Z5695,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u108 Z2252 108),(R Z6860 u104 104),(R u108 Z2252 108),(R u108 Z2252 108)⟩,⟨(R u121 (R u91 Z3038 91) 121),Z7405,(R u121 (R u91 Z3038 91) 121),(R u121 (R u91 Z3038 91) 121)⟩⟩,⟨⟨(R (R Z669 u69 69) u78 78),Z4400,(R (R Z669 u69 69) u78 78),(R (R Z669 u69 69) u78 78)⟩,⟨(R u91 Z1380 91),Z6098,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨Z2394,Z6977,Z2394,Z2394⟩,⟨Z3265,Z7558,Z3265,Z3265⟩⟩,⟨⟨(R Z802 u8 8),Z4684,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u27 Z1565 27),(R Z6366 u99 99),(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨Z2585,Z7112,Z2585,Z2585⟩,⟨Z3432,(R (R Z7837 u52 52) u116 116),Z3432,Z3432⟩⟩⟩,⟨⟨⟨(R u72 Z184 72),Z3754,(R u72 Z184 72),(R u72 Z184 72)⟩,⟨(R Z1037 u116 116),Z5375,(R Z1037 u116 116),(R Z1037 u116 116)⟩,⟨(R u37 Z1962 37),Z6750,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨Z2900,Z7285,Z2900,Z2900⟩⟩,⟨⟨(R u27 Z515 27),Z4096,(R u27 Z515 27),(R u27 Z515 27)⟩,⟨Z1229,(R Z5785 u56 56),Z1229,Z1229⟩,⟨(R u108 Z2269 108),Z6886,(R u108 Z2269 108),(R u108 Z2269 108)⟩,⟨(R u57 Z3118 57),(R Z7458 u99 99),(R u57 Z3118 57),(R u57 Z3118 57)⟩⟩,⟨⟨(R u14 Z686 14),Z4484,(R u14 Z686 14),(R u14 Z686 14)⟩,⟨(R u27 Z1398 27),(R Z6199 u99 99),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2429,Z7022,Z2429,Z2429⟩,⟨Z3295,Z7673,Z3295,Z3295⟩⟩,⟨⟨(R u85 (R u65 Z868 65) 85),Z4939,(R u85 (R u65 Z868 65) 85),(R u85 (R u65 Z868 65) 85)⟩,⟨(R u30 Z1609 30),(R Z6460 u99 99),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨Z2700,(R Z7150 u104 104),Z2700,Z2700⟩,Z3495⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3578,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z921,(R Z5053 u56 56),Z921,Z921⟩,⟨(R u101 (R u65 Z1704 65) 101),(R Z6594 u99 99),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R (R Z2776 u38 38) u56 56),Z7186,(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z335 72),Z3814,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u30 Z1113 30),(R Z5495 u56 56),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u121 Z2093 121),Z6790,(R u121 Z2093 121),(R u121 Z2093 121)⟩,⟨(R u121 Z2944 121),(R Z7335 u104 104),(R u121 Z2944 121),(R u121 Z2944 121)⟩⟩,⟨⟨Z586,Z4252,Z586,Z586⟩,⟨(R u57 (R u27 Z1270 27) 57),Z6005,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨(R u101 Z2313 101),Z6917,(R u101 Z2313 101),(R u101 Z2313 101)⟩,⟨Z3195,(R (R Z7485 u52 52) u116 116),Z3195,Z3195⟩⟩,⟨⟨Z752,Z4572,Z752,Z752⟩,⟨(R u85 Z1493 85),(R (R Z6280 u52 52) u116 116),(R u85 Z1493 85),(R u85 Z1493 85)⟩,⟨(R u108 Z2462 108),(R (R Z7049 u52 52) u116 116),(R u108 Z2462 108),(R u108 Z2462 108)⟩,⟨Z3317,(R Z7788 u99 99),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3644,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u27 Z951 27),(R Z5243 u56 56),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨(R u34 Z1822 34),(R (R Z6660 u52 52) u116 116),(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨Z2804,Z7212,Z2804,Z2804⟩⟩,⟨⟨(R (R u72 Z404 72) u104 104),Z3860,(R (R u72 Z404 72) u104 104),(R (R u72 Z404 72) u104 104)⟩,⟨Z1155,(R Z5604 u56 56),Z1155,Z1155⟩,⟨(R Z2168 u98 98),Z6826,(R Z2168 u98 98),(R Z2168 u98 98)⟩,⟨(R u121 Z2977 121),Z7383,(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u108 Z609 108),Z4332,(R u108 Z609 108),(R u108 Z609 108)⟩,⟨(R u27 Z1362 27),(R Z6067 u99 99),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨Z2367,Z6944,Z2367,Z2367⟩,⟨Z3239,(R Z7538 u99 99),Z3239,Z3239⟩⟩,⟨⟨Z775,(R Z4636 u56 56),Z775,Z775⟩,⟨(R u30 Z1515 30),(R (R Z6333 u52 52) u116 116),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨(R u121 Z2519 121),Z7080,(R u121 Z2519 121),(R u121 Z2519 121)⟩,⟨Z3375,(R Z7810 u104 104),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3712,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1000,Z5328,Z1000,Z1000⟩,⟨(R u101 Z1898 101),Z6728,(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨Z2847,(R Z7267 u104 104),Z2847,Z2847⟩⟩,⟨⟨Z475,Z3891,Z475,Z475⟩,⟨(R u85 Z1190 85),(R Z5721 u56 56),(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u108 Z2256 108),Z6871,(R u108 Z2256 108),(R u108 Z2256 108)⟩,⟨(R (R Z3073 u44 44) u52 52),Z7409,(R (R Z3073 u44 44) u52 52),(R (R Z3073 u44 44) u52 52)⟩⟩,⟨⟨(R u30 (R u14 Z674 14) 30),Z4424,(R u30 (R u14 Z674 14) 30),(R u30 (R u14 Z674 14) 30)⟩,⟨(R u91 Z1384 91),(R Z6134 u99 99),(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2401,(R Z7003 u99 99),Z2401,Z2401⟩,⟨Z3271,(R (R Z7563 u52 52) u116 116),Z3271,Z3271⟩⟩,⟨⟨(R u72 Z812 72),Z4700,(R u72 Z812 72),(R u72 Z812 72)⟩,⟨(R u27 Z1572 27),(R Z6372 u104 104),(R u27 Z1572 27),(R u27 Z1572 27)⟩,⟨(R Z2592 u98 98),Z7116,(R Z2592 u98 98),(R Z2592 u98 98)⟩,⟨Z3439,(R (R Z7844 u52 52) u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z201 1) 37),Z3762,(R u37 (R u1 Z201 1) 37),(R u37 (R u1 Z201 1) 37)⟩,⟨(R u85 Z1069 85),(R Z5399 u56 56),(R u85 Z1069 85),(R u85 Z1069 85)⟩,⟨(R u37 Z1972 37),Z6758,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨(R Z2909 u104 104),Z7290,(R Z2909 u104 104),(R Z2909 u104 104)⟩⟩,⟨⟨(R u27 Z531 27),Z4112,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u72 Z1235 72),(R Z5848 u56 56),(R u72 Z1235 72),(R u72 Z1235 72)⟩,⟨(R u108 Z2273 108),(R Z6893 u104 104),(R u108 Z2273 108),(R u108 Z2273 108)⟩,⟨(R u121 Z3138 121),(R Z7463 u104 104),(R u121 Z3138 121),(R u121 Z3138 121)⟩⟩,⟨⟨(R u30 (R u14 Z690 14) 30),Z4508,(R u30 (R u14 Z690 14) 30),(R u30 (R u14 Z690 14) 30)⟩,⟨(R u27 Z1402 27),Z6209,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2433,Z7026,Z2433,Z2433⟩,⟨Z3300,(R (R Z7678 u52 52) u116 116),Z3300,Z3300⟩⟩,⟨⟨Z890,Z4949,Z890,Z890⟩,⟨(R u30 Z1620 30),(R Z6464 u104 104),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R u37 Z2712 37),Z7160,(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3510⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3546,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z904,Z4994,Z904,Z904⟩,⟨Z1640,(R (R Z6479 u52 52) u116 116),Z1640,Z1640⟩,⟨(R u101 (R u85 Z2736 85) 101),(R (R Z7167 u52 52) u116 116),(R u101 (R u85 Z2736 85) 101),(R u101 (R u85 Z2736 85) 101)⟩⟩,⟨⟨(R u72 Z285 72),Z3780,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u85 (R Z1092 u69 69) 85),(R Z5414 u56 56),(R u85 (R Z1092 u69 69) 85),(R u85 (R Z1092 u69 69) 85)⟩,⟨(R u101 Z2000 101),Z6763,(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2930 121),Z7301,(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨(R u91 Z554 91),Z4208,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u72 Z1241 72),Z5954,(R u72 Z1241 72),(R u72 Z1241 72)⟩,⟨(R u37 Z2281 37),Z6900,(R u37 Z2281 37),(R u37 Z2281 37)⟩,⟨Z3155,Z7474,Z3155,Z3155⟩⟩,⟨⟨Z729,Z4528,Z729,Z729⟩,⟨(R u91 Z1423 91),Z6229,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2439,(R (R Z7031 u52 52) u116 116),Z2439,Z2439⟩,⟨Z3306,(R (R Z7770 u99 99) u104 104),Z3306,Z3306⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3616,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z928,Z5198,Z928,Z928⟩,⟨(R (R u34 (R Z1735 u33 33) 34) u38 38),(R Z6610 u104 104),(R (R u34 (R Z1735 u33 33) 34) u38 38),(R (R u34 (R Z1735 u33 33) 34) u38 38)⟩,⟨Z2784,Z7196,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z382 72),Z3823,(R u72 Z382 72),(R u72 Z382 72)⟩,⟨(R u85 Z1125 85),Z5526,(R u85 Z1125 85),(R u85 Z1125 85)⟩,⟨(R u34 Z2122 34),Z6800,(R u34 Z2122 34),(R u34 Z2122 34)⟩,⟨(R u57 Z2949 57),(R Z7365 u99 99),(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨(R Z591 u44 44),Z4280,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1307,(R (R Z6016 u52 52) u116 116),Z1307,Z1307⟩,⟨Z2329,Z6927,Z2329,Z2329⟩,⟨(R Z3207 u94 94),Z7506,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨Z759,Z4588,Z759,Z759⟩,⟨(R u30 Z1504 30),Z6295,(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2471,(R Z7059 u99 99),Z2471,Z2471⟩,⟨Z3337,(R (R (R Z7793 u52 52) u99 99) u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3665,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u91 Z971 91),(R Z5254 u56 56),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R u37 Z1880 37),(R (R Z6691 u52 52) u116 116),(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z7233,Z2824,Z2824⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1170 u21 21),(R Z5649 u56 56),(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R Z2194 u44 44),(R (R (R Z6852 u52 52) u99 99) u116 116),(R Z2194 u44 44),(R Z2194 u44 44)⟩,⟨(R u121 Z2982 121),(R (R Z7388 u52 52) u116 116),(R u121 Z2982 121),(R u121 Z2982 121)⟩⟩,⟨⟨(R u14 Z621 14),(R Z4356 u56 56),(R u14 Z621 14),(R u14 Z621 14)⟩,⟨(R u27 Z1369 27),Z6082,(R u27 Z1369 27),(R u27 Z1369 27)⟩,⟨(R Z2379 u78 78),Z6954,(R Z2379 u78 78),(R Z2379 u78 78)⟩,⟨Z3257,(R Z7544 u104 104),Z3257,Z3257⟩⟩,⟨⟨Z783,(R Z4657 u56 56),Z783,Z783⟩,⟨(R u30 (R u14 Z1520 14) 30),Z6338,(R u30 (R u14 Z1520 14) 30),(R u30 (R u14 Z1520 14) 30)⟩,⟨(R u34 Z2547 34),Z7089,(R u34 Z2547 34),(R u34 Z2547 34)⟩,⟨Z3385,(R Z7815 u104 104),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3719,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R Z1013 u52 52),(R Z5348 u56 56),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u101 Z1940 101),Z6736,(R u101 Z1940 101),(R u101 Z1940 101)⟩,⟨Z2855,Z7278,Z2855,Z2855⟩⟩,⟨⟨(R Z506 u78 78),Z4068,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1202,Z5741,Z1202,Z1202⟩,⟨(R u108 Z2262 108),Z6877,(R u108 Z2262 108),(R u108 Z2262 108)⟩,⟨(R u108 Z3097 108),(R (R Z7430 u52 52) u116 116),(R u108 Z3097 108),(R u108 Z3097 108)⟩⟩,⟨⟨(R u30 (R u14 Z679 14) 30),Z4448,(R u30 (R u14 Z679 14) 30),(R u30 (R u14 Z679 14) 30)⟩,⟨(R u91 Z1390 91),(R (R Z6156 u52 52) u116 116),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2416,(R Z7008 u99 99),Z2416,Z2416⟩,⟨Z3283,(R (R (R Z7656 u52 52) u99 99) u116 116),Z3283,Z3283⟩⟩,⟨⟨(R u72 Z823 72),Z4724,(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R u91 Z1590 91),(R (R Z6387 u52 52) u116 116),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨(R Z2618 u52 52),(R Z7142 u99 99),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z909,Z5005,Z909,Z909⟩,⟨(R Z1653 u94 94),(R (R Z6571 u99 99) u104 104),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R u101 (R u85 Z2745 85) 101),Z7173,(R u101 (R u85 Z2745 85) 101),(R u101 (R u85 Z2745 85) 101)⟩⟩,⟨⟨(R Z322 u8 8),Z3787,(R Z322 u8 8),(R Z322 u8 8)⟩,⟨(R u30 Z1106 30),Z5437,(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),(R Z6771 u104 104),(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,⟨(R u121 Z2934 121),(R Z7311 u99 99),(R u121 Z2934 121),(R u121 Z2934 121)⟩⟩,⟨⟨Z560,Z4224,Z560,Z560⟩,⟨Z1245,Z5973,Z1245,Z1245⟩,⟨(R u37 Z2291 37),(R Z6908 u99 99),(R u37 Z2291 37),(R u37 Z2291 37)⟩,⟨(R u30 Z3173 30),Z7478,(R u30 Z3173 30),(R u30 Z3173 30)⟩⟩,⟨⟨Z739,Z4544,Z739,Z739⟩,⟨(R u91 Z1427 91),(R Z6258 u99 99),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2449,Z7037,Z2449,Z2449⟩,⟨Z3310,(R (R Z7774 u99 99) u104 104),Z3310,Z3310⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z932,Z5205,Z932,Z932⟩,⟨(R Z1786 u33 33),(R (R (R Z6616 u52 52) u104 104) u116 116),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2795,Z7200,Z2795,Z2795⟩⟩,⟨⟨(R u72 Z390 72),Z3833,(R u72 Z390 72),(R u72 Z390 72)⟩,⟨Z1133,(R Z5583 u56 56),Z1133,Z1133⟩,⟨(R Z2140 u44 44),Z6804,(R Z2140 u44 44),(R Z2140 u44 44)⟩,⟨(R u57 Z2954 57),(R Z7369 u99 99),(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨(R u108 Z598 108),Z4304,(R u108 Z598 108),(R u108 Z598 108)⟩,⟨Z1349,Z6038,Z1349,Z1349⟩,⟨Z2341,Z6931,Z2341,Z2341⟩,⟨Z3211,Z7510,Z3211,Z3211⟩⟩,⟨⟨Z766,Z4604,Z766,Z766⟩,⟨(R u30 (R u14 Z1508 14) 30),(R Z6315 u99 99),(R u30 (R u14 Z1508 14) 30),(R u30 (R u14 Z1508 14) 30)⟩,⟨(R u108 Z2480 108),Z7065,(R u108 Z2480 108),(R u108 Z2480 108)⟩,⟨Z3343,(R Z7803 u104 104),Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3690,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u91 Z980 91),(R Z5294 u56 56),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1889 101),(R (R Z6697 u52 52) u116 116),(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R Z2831 u56 56),(R (R Z7257 u99 99) u104 104),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R u65 Z447 65),Z3880,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u85 Z1178 85),Z5688,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R Z2222 u99 99),(R Z6857 u104 104),(R Z2222 u99 99),(R Z2222 u99 99)⟩,⟨(R u57 (R u27 Z3014 27) 57),(R (R Z7393 u52 52) u116 116),(R u57 (R u27 Z3014 27) 57),(R u57 (R u27 Z3014 27) 57)⟩⟩,⟨⟨(R (R Z665 u69 69) u78 78),Z4380,(R (R Z665 u69 69) u78 78),(R (R Z665 u69 69) u78 78)⟩,⟨(R u27 Z1377 27),(R (R Z6088 u52 52) u116 116),(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2388,(R Z6973 u99 99),Z2388,Z2388⟩,⟨Z3262,Z7554,Z3262,Z3262⟩⟩,⟨⟨(R u14 Z790 14),Z4672,(R u14 Z790 14),(R u14 Z790 14)⟩,⟨(R u27 Z1558 27),Z6343,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u34 Z2561 34),Z7093,(R u34 Z2561 34),(R u34 Z2561 34)⟩,⟨Z3401,Z7834,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3743,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨Z1027,Z5360,Z1027,Z1027⟩,⟨(R u37 Z1959 37),(R (R Z6744 u52 52) u116 116),(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨Z2887,Z7282,Z2887,Z2887⟩⟩,⟨⟨(R Z510 u78 78),Z4084,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z5770 u56 56),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u108 Z2266 108),Z6881,(R u108 Z2266 108),(R u108 Z2266 108)⟩,⟨(R u57 Z3111 57),(R Z7455 u99 99),(R u57 Z3111 57),(R u57 Z3111 57)⟩⟩,⟨⟨(R u30 (R u14 Z683 14) 30),Z4468,(R u30 (R u14 Z683 14) 30),(R u30 (R u14 Z683 14) 30)⟩,⟨Z1394,Z6177,Z1394,Z1394⟩,⟨Z2424,(R Z7013 u104 104),Z2424,Z2424⟩,⟨Z3291,(R (R (R Z7663 u52 52) u104 104) u116 116),Z3291,Z3291⟩⟩,⟨⟨(R u65 Z859 65),Z4922,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u91 Z1597 91),Z6394,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R (R Z2644 u99 99) u116 116),(R Z7147 u104 104),(R (R Z2644 u99 99) u116 116),(R (R Z2644 u99 99) u116 116)⟩,Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3574,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z914,Z5029,Z914,Z914⟩,⟨Z1657,(R (R (R Z6587 u52 52) u99 99) u116 116),Z1657,Z1657⟩,⟨Z2760,Z7183,Z2760,Z2760⟩⟩,⟨⟨(R u72 Z331 72),Z3810,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u30 Z1110 30),(R Z5460 u56 56),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u57 Z2070 57),(R Z6784 u99 99),(R u57 Z2070 57),(R u57 Z2070 57)⟩,⟨(R u121 Z2940 121),Z7317,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z576,(R Z4240 u56 56),Z576,Z576⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5997 u104 104),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u101 Z2307 101),Z6914,(R u101 Z2307 101),(R u101 Z2307 101)⟩,⟨Z3186,Z7482,Z3186,Z3186⟩⟩,⟨⟨Z747,Z4560,Z747,Z747⟩,⟨Z1446,Z6273,Z1446,Z1446⟩,⟨(R Z2458 u44 44),(R Z7045 u104 104),(R Z2458 u44 44),(R Z2458 u44 44)⟩,⟨Z3314,(R Z7784 u99 99),Z3314,Z3314⟩⟩⟩,⟨⟨⟨(R u34 (R u1 Z45 1) 34),Z3639,(R u34 (R u1 Z45 1) 34),(R u34 (R u1 Z45 1) 34)⟩,⟨Z936,Z5235,Z936,Z936⟩,⟨(R Z1791 u33 33),Z6654,(R Z1791 u33 33),(R Z1791 u33 33)⟩,⟨Z2801,Z7209,Z2801,Z2801⟩⟩,⟨⟨(R (R u72 Z401 72) u104 104),Z3854,(R (R u72 Z401 72) u104 104),(R (R u72 Z401 72) u104 104)⟩,⟨(R Z1147 u94 94),Z5595,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R u108 Z2155 108),Z6823,(R u108 Z2155 108),(R u108 Z2155 108)⟩,⟨(R u121 Z2974 121),(R Z7374 u104 104),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u108 Z604 108),Z4324,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R Z1356 u94 94),Z6048,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R Z2350 u38 38),(R Z6938 u104 104),(R Z2350 u38 38),(R Z2350 u38 38)⟩,⟨Z3233,(R (R (R Z7535 u52 52) u99 99) u116 116),Z3233,Z3233⟩⟩,⟨⟨Z772,Z4620,Z772,Z772⟩,⟨(R u30 (R u14 Z1512 14) 30),Z6325,(R u30 (R u14 Z1512 14) 30),(R u30 (R u14 Z1512 14) 30)⟩,⟨(R u57 Z2499 57),Z7076,(R u57 Z2499 57),(R u57 Z2499 57)⟩,⟨Z3359,(R Z7807 u104 104),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3696,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z990,Z5316,Z990,Z990⟩,⟨(R u101 Z1894 101),(R Z6723 u104 104),(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2840,(R Z7263 u99 99),Z2840,Z2840⟩⟩,⟨⟨Z463,Z3887,Z463,Z463⟩,⟨(R u85 Z1187 85),Z5699,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u108 Z2253 108),(R Z6861 u104 104),(R u108 Z2253 108),(R u108 Z2253 108)⟩,⟨(R u121 (R u91 Z3040 91) 121),Z7406,(R u121 (R u91 Z3040 91) 121),(R u121 (R u91 Z3040 91) 121)⟩⟩,⟨⟨(R Z670 u69 69),(R Z4408 u56 56),(R Z670 u69 69),(R Z670 u69 69)⟩,⟨(R u91 Z1381 91),Z6106,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨Z2395,(R (R Z6978 u52 52) u116 116),Z2395,Z2395⟩,⟨Z3267,Z7559,Z3267,Z3267⟩⟩,⟨⟨(R u72 Z808 72),Z4688,(R u72 Z808 72),(R u72 Z808 72)⟩,⟨(R u27 Z1566 27),(R Z6368 u99 99),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R (R Z2588 u98 98) u116 116),Z7113,(R (R Z2588 u98 98) u116 116),(R (R Z2588 u98 98) u116 116)⟩,⟨Z3433,(R (R Z7838 u52 52) u116 116),Z3433,Z3433⟩⟩⟩,⟨⟨⟨(R u72 Z185 72),Z3756,(R u72 Z185 72),(R u72 Z185 72)⟩,⟨(R Z1038 u116 116),Z5379,(R Z1038 u116 116),(R Z1038 u116 116)⟩,⟨(R u37 Z1969 37),Z6752,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R (R Z2906 u104 104) u116 116),(R (R Z7287 u52 52) u116 116),(R (R Z2906 u104 104) u116 116),(R (R Z2906 u104 104) u116 116)⟩⟩,⟨⟨(R u27 Z518 27),Z4100,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨Z1232,Z5788,Z1232,Z1232⟩,⟨(R u108 Z2270 108),Z6887,(R u108 Z2270 108),(R u108 Z2270 108)⟩,⟨(R u121 Z3132 121),(R Z7459 u99 99),(R u121 Z3132 121),(R u121 Z3132 121)⟩⟩,⟨⟨(R u30 (R u14 Z687 14) 30),Z4488,(R u30 (R u14 Z687 14) 30),(R u30 (R u14 Z687 14) 30)⟩,⟨(R u27 Z1399 27),(R Z6201 u104 104),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2430,(R (R Z7023 u52 52) u116 116),Z2430,Z2430⟩,⟨Z3297,(R (R Z7674 u52 52) u116 116),Z3297,Z3297⟩⟩,⟨⟨(R u85 (R u65 Z875 65) 85),Z4940,(R u85 (R u65 Z875 65) 85),(R u85 (R u65 Z875 65) 85)⟩,⟨Z1614,(R Z6461 u104 104),Z1614,Z1614⟩,⟨(R u37 Z2703 37),(R Z7151 u104 104),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3496⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3579,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z922,Z5193,Z922,Z922⟩,⟨(R u34 Z1726 34),(R Z6595 u99 99),(R u34 Z1726 34),(R u34 Z1726 34)⟩,⟨(R (R Z2777 u38 38) u56 56),Z7188,(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R u72 Z336 72),Z3816,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨Z1114,(R Z5503 u56 56),Z1114,Z1114⟩,⟨(R u121 Z2102 121),Z6791,(R u121 Z2102 121),(R u121 Z2102 121)⟩,⟨(R u121 Z2945 121),Z7337,(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨(R Z587 u44 44),Z4256,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6006,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u101 Z2316 101),Z6920,(R u101 Z2316 101),(R u101 Z2316 101)⟩,⟨Z3196,Z7486,Z3196,Z3196⟩⟩,⟨⟨Z753,(R Z4573 u56 56),Z753,Z753⟩,⟨(R Z1496 u94 94),Z6286,(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2464,Z7050,Z2464,Z2464⟩,⟨Z3319,(R Z7789 u99 99),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3645,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u27 Z954 27),Z5244,(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1825,Z6664,Z1825,Z1825⟩,⟨Z2805,Z7213,Z2805,Z2805⟩⟩,⟨⟨(R (R u72 Z405 72) u104 104),Z3861,(R (R u72 Z405 72) u104 104),(R (R u72 Z405 72) u104 104)⟩,⟨Z1156,Z5607,Z1156,Z1156⟩,⟨Z2170,Z6827,Z2170,Z2170⟩,⟨(R u121 Z2978 121),(R (R Z7384 u52 52) u116 116),(R u121 Z2978 121),(R u121 Z2978 121)⟩⟩,⟨⟨(R u108 Z610 108),Z4336,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u27 Z1363 27),(R Z6068 u99 99),(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨Z2369,Z6947,Z2369,Z2369⟩,⟨Z3240,(R Z7540 u104 104),Z3240,Z3240⟩⟩,⟨⟨Z776,Z4640,Z776,Z776⟩,⟨(R u30 (R u14 Z1516 14) 30),(R (R Z6334 u52 52) u116 116),(R u30 (R u14 Z1516 14) 30),(R u30 (R u14 Z1516 14) 30)⟩,⟨(R u121 Z2525 121),Z7081,(R u121 Z2525 121),(R u121 Z2525 121)⟩,⟨Z3378,(R Z7811 u104 104),Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z139 u99 99),Z3713,(R Z139 u99 99),(R Z139 u99 99)⟩,⟨Z1001,Z5340,Z1001,Z1001⟩,⟨(R u101 Z1899 101),Z6729,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2850,(R (R (R Z7268 u52 52) u104 104) u116 116),Z2850,Z2850⟩⟩,⟨⟨(R u14 Z478 14),Z3934,(R u14 Z478 14),(R u14 Z478 14)⟩,⟨Z1193,(R Z5728 u56 56),Z1193,Z1193⟩,⟨(R u108 Z2257 108),Z6872,(R u108 Z2257 108),(R u108 Z2257 108)⟩,⟨(R Z3074 u52 52),(R Z7425 u99 99),(R Z3074 u52 52),(R Z3074 u52 52)⟩⟩,⟨⟨(R u14 Z675 14),Z4428,(R u14 Z675 14),(R u14 Z675 14)⟩,⟨(R u91 Z1385 91),(R Z6136 u99 99),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2404,(R Z7004 u99 99),Z2404,Z2404⟩,⟨Z3274,Z7564,Z3274,Z3274⟩⟩,⟨⟨Z813,Z4704,Z813,Z813⟩,⟨(R u91 Z1580 91),Z6377,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R (R Z2593 u98 98) u116 116),(R (R Z7137 u99 99) u104 104),(R (R Z2593 u98 98) u116 116),(R (R Z2593 u98 98) u116 116)⟩,⟨Z3441,(R (R Z7845 u52 52) u116 116),Z3441,Z3441⟩⟩⟩,⟨⟨⟨(R u37 (R u1 Z207 1) 37),Z3763,(R u37 (R u1 Z207 1) 37),(R u37 (R u1 Z207 1) 37)⟩,⟨(R u85 Z1070 85),Z5400,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u37 Z1973 37),Z6759,(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R (R Z2910 u104 104) u116 116),Z7291,(R (R Z2910 u104 104) u116 116),(R (R Z2910 u104 104) u116 116)⟩⟩,⟨⟨(R u91 Z544 91),Z4116,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨Z1236,(R Z5849 u56 56),Z1236,Z1236⟩,⟨(R u108 Z2274 108),Z6896,(R u108 Z2274 108),(R u108 Z2274 108)⟩,⟨(R u121 Z3142 121),(R (R (R Z7464 u52 52) u104 104) u116 116),(R u121 Z3142 121),(R u121 Z3142 121)⟩⟩,⟨⟨(R u30 (R u14 Z691 14) 30),Z4512,(R u30 (R u14 Z691 14) 30),(R u30 (R u14 Z691 14) 30)⟩,⟨(R u27 Z1403 27),(R (R Z6217 u52 52) u116 116),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2434,(R (R Z7027 u52 52) u116 116),Z2434,Z2434⟩,⟨Z3301,Z7680,Z3301,Z3301⟩⟩,⟨⟨Z894,Z4967,Z894,Z894⟩,⟨(R u30 Z1621 30),Z6469,(R u30 Z1621 30),(R u30 Z1621 30)⟩,⟨(R u37 Z2714 37),Z7161,(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3512⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34843 ok34843)
