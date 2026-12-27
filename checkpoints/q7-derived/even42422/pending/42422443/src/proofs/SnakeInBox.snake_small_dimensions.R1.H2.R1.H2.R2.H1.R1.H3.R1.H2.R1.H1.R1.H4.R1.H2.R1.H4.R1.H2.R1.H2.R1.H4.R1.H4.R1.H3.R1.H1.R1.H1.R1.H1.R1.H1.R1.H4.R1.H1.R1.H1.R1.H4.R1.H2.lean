import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1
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
private def s13192 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 122059079008326) (lf 155655) (lf 155655)) (lf 12953526449) (lf 17249050861) (lf 12013142024)) (node (lf 52229017165851) (lf 68725987057749) (lf 3195163) (lf 1112510067527876678)) (node (lf 128105521225897) (lf 131407277777063) (lf 3391869) (lf 1044943972181000204)) (node (lf 1564823) (lf 132507057856689) (lf 16644964472) (lf 87971265249306))) (node (node (node (lf 1294479) (lf 1044956066809086032) (lf 1294479) (lf 1294479)) (lf 15436792007) (lf 9445881521099733975230) (lf 140749501890572)) (node (lf 122608365592731) (lf 140202699579551) (lf 3424565) (lf 15839158380)) (node (lf 7449485359) (lf 136904835670185) (lf 13423050780) (lf 891790796242714638)) (node (lf 12953526425) (lf 1728691) (lf 1035937876733116456) (lf 108862389141536))) (node (node (node (lf 18143619751945) (lf 130857453863016) (lf 18143619751945) (lf 18143619751945)) (lf 909383) (lf 141304359002305) (lf 16576544788)) (node (lf 123705863938201) (lf 70925010214945) (lf 3342661) (lf 557064)) (node (lf 1369129474381414440) (lf 132507057823949) (lf 16107536428) (lf 1044913185855504398)) (node (lf 12953493661) (lf 1040503) (lf 9298276000423524368428) (lf 11811717168))) (node (node (lf 18143888236565) (lf 16376365269) (lf 3547567) (lf 98418102501424)) (node (lf 6912548903) (lf 64328745918533) (lf 3178861) (lf 163852)) (node (lf 1482931) (lf 132507192058031) (lf 16107700288) (lf 11811553300)) (node (lf 12953575599) (lf 8523849851) (lf 1135032463845720164) (lf 1044943972181000260)))) (node (node (node (node (lf 1006706695) (lf 140750776959046) (lf 1006706695) (lf 1006706695)) (lf 17248559281) (lf 16980549853) (lf 129754385448968)) (node (lf 88521357615255) (lf 139103322218709) (lf 3457321) (lf 1466448)) (node (lf 163831125229612) (lf 9076870068535266394278) (lf 3383707) (lf 122052099571724)) (node (lf 1515577) (lf 1085498367919587504) (lf 139654620758136) (lf 122056126218266))) (node (node (node (lf 1812111379) (lf 1153049056546455632) (lf 1812111379) (lf 1812111379)) (lf 1900745) (lf 70927023841401) (lf 806241099852414990)) (node (lf 8191075032088930599054) (lf 1144037465621446814) (lf 3408183) (lf 15972884590)) (node (lf 105015240155279) (lf 16040960235) (lf 139648446742556) (lf 87970459942926)) (node (lf 16711622809) (lf 8121131061) (lf 9298167911833444024360) (lf 999887084515360800))) (node (node (node (lf 101165808427158) (lf 9445732885811436437596) (lf 101165808427158) (lf 101165808427158)) (lf 909327) (lf 141304358904001) (lf 140749501890580)) (node (lf 1008894837821505688) (lf 141302345474209) (lf 3342673) (lf 122052099571720)) (node (lf 132504104607917) (lf 132507057627309) (lf 105564793733166) (lf 127552879132686)) (node (lf 864793395117523100) (lf 2023655) (lf 1026930679088971840) (lf 8560181059691454447664))) (node (node (lf 51129237069845) (lf 122609976533143) (lf 3293449) (lf 1062947930162167856)) (node (lf 15503581351) (lf 15638241507) (lf 3285391) (lf 84666958954508)) (node (lf 1515701) (lf 1144046262788374758) (lf 15034024032) (lf 655380)) (node (lf 12819325087) (lf 16980599019) (lf 1117024663211278420) (lf 14898937924)))) (node (node (node (node (lf 145137145552902) (lf 9445777909713082318918) (lf 145137145552902) (lf 145137145552902)) (lf 9445602264933327044768) (lf 115457138711704186634747966) (lf 98418102239244)) (node (lf 122606352326807) (lf 9298154428528259072156) (lf 3309867) (lf 122057803939920)) (node (lf 7315234829) (lf 66527500755045) (lf 85772107743256) (lf 15570108428)) (node (lf 4362543129) (lf 111830139851395718072385586) (lf 9150593952646429409308) (lf 8781650062872800903194))) (node (node (node (lf 10182836931263069331474) (lf 129757136912476) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 15705260236) (lf 70927023808577) (lf 98415820800014)) (node (lf 8191210140077751713934) (lf 70925010329693) (lf 3408193) (lf 98312)) (node (lf 131404458745999) (lf 16846282987) (lf 123156577386536) (lf 9530015758)) (node (lf 8254873627) (lf 16980582645) (lf 900825490133614636) (lf 127554087092256))) (node (node (lf 1270046982634954770) (lf 119861130461395) (lf 141303956250849) (lf 98417028759584)) (node (lf 319523) (lf 140752589652128) (lf 3318163) (lf 17180917768)) (node (lf 1080961229026328744) (lf 8855504637150434525356) (lf 136351119769646) (lf 9445723835731228196878)) (node (lf 1135009372759752860) (lf 13872496543863466164280) (lf 9371954901322555981888) (lf 120958090969136))) (node (node (lf 51129505521677) (lf 16846135515) (lf 3244301) (lf 127555362160708)) (node (lf 31339370061833) (lf 16443580645) (lf 3506547) (lf 10737680396)) (node (lf 1564857) (lf 1144045712696983726) (lf 16644636792) (lf 130849266335764)) (node (lf 17114325151) (lf 9372081034554964132026) (lf 9372063005305799114848) (lf 17180917828)))) (node (node (node (node (lf 17985536013) (lf 15838576720) (lf 17985536013) (lf 17985536013)) (lf 127008023060679) (lf 141304358887647) (lf 1466380)) (node (lf 87421577519247) (lf 140202833862875) (lf 3244337) (lf 130853897093200)) (node (lf 15906250925) (lf 1621353597059760168) (lf 86871887822876) (lf 999920069864292364)) (node (lf 12953526453) (lf 2023603) (lf 8265006128515753967656) (lf 87966299488288))) (node (node (node (lf 10671562903) (lf 129757271130206) (lf 10671562903) (lf 10671562903)) (lf 778321) (lf 70926889394241) (lf 1044933529370951694)) (node (lf 53330676293657) (lf 70925010329633) (lf 3195205) (lf 1071934784021839880)) (node (lf 35737416622125) (lf 200118431940652) (lf 95669054717996) (lf 8560181040999756775438)) (node (lf 1126004372998078618) (lf 16443547861) (lf 1035937877001551916) (lf 8191345248612301635616))) (node (node (lf 119857371906203) (lf 12544308438262509879316) (lf 9482761497348356702400) (lf 1071955128343183392)) (node (lf 1876149) (lf 128658297356515) (lf 3359079) (lf 84664140333068)) (node (lf 434227) (lf 1957999) (lf 16107601972) (lf 990876586591076372)) (node (lf 8523358271) (lf 9445854497302812360888) (lf 131956429357152) (lf 130853695766576))) (node (node (lf 14832345243) (lf 14967070875) (lf 3162383) (lf 108863664291910)) (node (lf 15637749927) (lf 108203214782563847118798886) (lf 3473785) (lf 108856349327372)) (node (lf 1564851) (lf 141303419363561) (lf 136354475212896) (lf 15972810772)) (node (lf 11806208975238511067168) (lf 14020102025499227619420) (lf 135799215603720) (lf 13288210502))))) (node (node (node (node (node (lf 286727) (lf 127556637229126) (lf 286727) (lf 286727)) (lf 12953526433) (lf 17249050845) (lf 1466376)) (node (lf 18144022421519) (lf 1567305453124878364) (lf 3277083) (lf 1112516664597741638)) (node (lf 1044936280432255142) (lf 128108608413863) (lf 3416479) (lf 1153030364848504844)) (node (lf 1368215) (lf 141303419347121) (lf 16913399932) (lf 10335322138))) (node (node (node (lf 1425551) (lf 1153042459476590672) (lf 1425551) (lf 1425551)) (lf 1646790) (lf 9445881518900173848766) (lf 98415820308494)) (node (lf 122606218043535) (lf 1144037465621479638) (lf 3473717) (lf 16577822828)) (node (lf 91277957943850287122137102) (lf 9150666052579048063176) (lf 123155772080156) (lf 9529622542)) (node (lf 16711688377) (lf 9224480056518695862450) (lf 131954818482216) (lf 9445624766435030515744))) (node (node (node (lf 31337759285257) (lf 140753058660456) (lf 31337759285257) (lf 31337759285257)) (lf 581647) (lf 141304358969585) (lf 1466388)) (node (lf 123708011454621) (lf 141302345490653) (lf 3211601) (lf 108857020432392)) (node (lf 132503030849709) (lf 132507057823917) (lf 136350985551916) (lf 1152999578523009038)) (node (lf 16980123829) (lf 974951) (lf 9372062976718496792620) (lf 891809488611885104))) (node (node (lf 18143888236557) (lf 122609976631495) (lf 3383707) (lf 12013928496)) (node (lf 6912598055) (lf 13134604257418583777378) (lf 3195245) (lf 120952453234700)) (node (lf 1532083) (lf 140203907735727) (lf 136352327729216) (lf 120952453627924)) (node (lf 12953575583) (lf 8389615675) (lf 1144039663100477540) (lf 655428)))) (node (node (node (node (lf 1543577607) (lf 8560280150977884684358) (lf 1543577607) (lf 1543577607)) (lf 17248559265) (lf 16980484317) (lf 98415820259340)) (node (lf 88521357615247) (lf 9298167940976811344076) (lf 3162411) (lf 974928)) (node (lf 1417261) (lf 9076843046387410583718) (lf 3408255) (lf 140746078945292)) (node (lf 4362543157) (lf 1153054011731837104) (lf 139654889193596) (lf 127553684439066))) (node (node (node (lf 5570256915) (lf 1153052355081388112) (lf 5570256915) (lf 5570256915)) (lf 1794253) (lf 70927023841377) (lf 78069889392654)) (node (lf 8191210140627843104918) (lf 1144036915530088606) (lf 3359035) (lf 17181335680)) (node (lf 131404458762415) (lf 15906726115) (lf 92369580261406) (lf 96766553096206)) (node (lf 9150449853405299277976) (lf 8389566565) (lf 9298275998224501112872) (lf 1153009474127659040))) (node (node (node (lf 12349341849) (lf 9445804944504986124382) (lf 12349341849) (lf 12349341849)) (lf 22549364817) (lf 141304224751857) (lf 98416626106394)) (node (lf 1008911880453079196) (lf 140752589668572) (lf 3490133) (lf 127550328799240)) (node (lf 132504104607913) (lf 139104127590605) (lf 13423198254) (lf 129751902421006)) (node (lf 1135012671697354924) (lf 2023639) (lf 1080987068756918336) (lf 11811815472))) (node (node (lf 51129237069837) (lf 1108007568553951382) (lf 3326217) (lf 135802974158916)) (node (lf 126455515512999) (lf 15906676963) (lf 3482023) (lf 84667764260876)) (node (lf 2007221) (lf 1080995317913796782) (lf 15302459492) (lf 120952453726228)) (node (lf 17114325179) (lf 17114816747) (lf 1117024664016584800) (lf 15570108484)))) (node (node (node (node (lf 145138219294726) (lf 14764703824) (lf 145138219294726) (lf 145138219294726)) (lf 21743960133) (lf 115457138711704186634616894) (lf 12013043724)) (node (lf 105014166282383) (lf 9298167940976408625308) (lf 3457327) (lf 127555362160720)) (node (lf 59926672416781) (lf 57731273498665) (lf 94568200896536) (lf 15838576652)) (node (lf 8120705081) (lf 2056437) (lf 9371954881531346681884) (lf 9445732849527552720922))) (node (node (node (lf 10182981046451145187346) (lf 130856648556636) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 15906611405) (lf 70927023611969) (lf 12013649934)) (node (lf 1318945) (lf 53332690051105) (lf 3440961) (lf 78070694395912)) (node (lf 855780697969049742) (lf 1126030764565946594) (lf 136350717116456) (lf 1044913185855406094)) (node (lf 11585104751532957909018) (lf 16712114405) (lf 9150449846254446313516) (lf 129753110380576))) (node (node (lf 102815008792731) (lf 1744981) (lf 9482770506747171700960) (lf 12013797408)) (node (lf 12148121769) (lf 6913040483) (lf 3514795) (lf 78069889089548)) (node (lf 1080969475564880044) (lf 9298240007368015970476) (lf 138550143057966) (lf 9445804900524521013262)) (node (lf 1135012671294636188) (lf 136905641238713) (lf 9298276011418640646208) (lf 122057602613296))) (node (node (lf 51129237020685) (lf 14832853147) (lf 3260685) (lf 129754385449028)) (node (lf 57727649128457) (lf 16443613413) (lf 3252619) (lf 990879885126008844)) (node (lf 1515687) (lf 132507192107241) (lf 16913072252) (lf 140746078945300)) (node (lf 1581121) (lf 2072701) (lf 9372081019704308629600) (lf 999920069864292420)))) (node (node (node (node (lf 147337511141389) (lf 15972810832) (lf 147337511141389) (lf 147337511141389)) (lf 126458200129735) (lf 140204578824415) (lf 120958292295692)) (node (lf 122606218076311) (lf 140202833862871) (lf 3309873) (lf 140749501890640)) (node (lf 1941677) (lf 132506789404901) (lf 94568469331996) (lf 1153042459476590604)) (node (lf 12416622761) (lf 2056403) (lf 9150449844055423057960) (lf 10737975328))) (node (node (node (lf 14429659287) (lf 130856782774366) (lf 14429659287) (lf 14429659287)) (lf 909393) (lf 70926620958785) (lf 1071955127135223822)) (node (lf 106113677910173) (lf 70925010313297) (lf 3227973) (lf 5368872968)) (node (lf 35737416605737) (lf 200119438647340) (lf 105564659515436) (lf 8781541969884674048014)) (node (lf 12953542837) (lf 16443416757) (lf 131954818514988) (lf 9445723845626832846880))) (node (node (lf 119859250954395) (lf 14765695186) (lf 3162371) (lf 1071944680231256096)) (node (lf 125356406571176) (lf 1876069) (lf 3408231) (lf 87963077869580)) (node (lf 483379) (lf 140203907735787) (lf 13423296570) (lf 1153006175592333332)) (node (lf 4228341791) (lf 1153058410315284664) (lf 1035953272043389028) (lf 140749300564016))) (node (node (lf 14832378013) (lf 14698569883) (lf 3227925) (lf 108859637760070)) (node (lf 12416589993) (lf 108203214755541699262988326) (lf 3187075) (lf 557068)) (node (lf 1466535) (lf 132507192074417) (lf 138553498501216) (lf 999920069864292372)) (node (lf 11806492703664705568800) (lf 16980599021) (lf 12012650504) (lf 1044943972181082182))))) (node (node (node (node (node (lf 286739) (lf 129755660517446) (lf 286739) (lf 286739)) (lf 17248559289) (lf 139104664527069) (lf 120958292295688)) (node (lf 34636831121423) (lf 1567320846489067548) (lf 3375401) (lf 1153057307581481030)) (node (lf 3959808045) (lf 131407143526599) (lf 3539325) (lf 655372)) (node (lf 2023591) (lf 141303419314353) (lf 17047617662) (lf 10335420442))) (node (node (node (lf 11678236815) (lf 1044957166320730192) (lf 11678236815) (lf 11678236815)) (lf 15570903238) (lf 9408965512754617893054) (lf 806229005224329230)) (node (lf 122608365592719) (lf 1008928926708973726) (lf 3522869) (lf 15972810803)) (node (lf 97318524477583) (lf 9150666052579048063144) (lf 125354795368476) (lf 84671925010446)) (node (lf 12416524441) (lf 8389599349) (lf 1117002670025932840) (lf 10738073632))) (node (node (node (lf 10738671766) (lf 130857722298476) (lf 10738671766) (lf 10738671766)) (lf 909407) (lf 141304358969537) (lf 122057803939860)) (node (lf 123708011454617) (lf 123710025212065) (lf 3244369) (lf 655368)) (node (lf 132503030849705) (lf 139104396091597) (lf 98967723868206) (lf 120955809267726)) (node (lf 16980123821) (lf 2040055) (lf 9372080991117006307372) (lf 108863462883376))) (node (node (lf 51129505521691) (lf 122609976631447) (lf 3211529) (lf 16577331248)) (node (lf 11745435815) (lf 13134604255219359170628) (lf 3244397) (lf 140746078453772)) (node (lf 1482805) (lf 131407411994799) (lf 138551351017536) (lf 108857020432404)) (node (lf 17114341567) (lf 8523833403) (lf 1117019164847833190) (lf 120952453726276)))) (node (node (node (node (lf 2617319431) (lf 9445723866517553774662) (lf 2617319431) (lf 2617319431)) (lf 106115288670369) (lf 9445872513900345131228) (lf 12012650508)) (node (lf 122606352326811) (lf 9298167940976811344028) (lf 3195179) (lf 2023504)) (node (lf 3288702989) (lf 9076870068535266164902) (lf 3441023) (lf 14764703756)) (node (lf 8120639541) (lf 1007735) (lf 9150359765465805717532) (lf 129752707727386))) (node (node (node (lf 46730922074131) (lf 122060555403356) (lf 46730922074131) (lf 46730922074131)) (lf 1925325) (lf 70927023841345) (lf 98415820701710)) (node (lf 8191210140627843104910) (lf 1843297) (lf 3350935) (lf 1071977669606621276)) (node (lf 131403519221903) (lf 16846266603) (lf 95668115193886) (lf 891790796243107854)) (node (lf 4228341787) (lf 8389566517) (lf 9372080988917983051816) (lf 120957017227296))) (node (node (lf 1270031589472165906) (lf 14430150867) (lf 141304224751809) (lf 1071955127940530202)) (node (lf 1008911880453079192) (lf 123709958095008) (lf 3195229) (lf 15838576648)) (node (lf 864788446912544936) (lf 9298240007368016167116) (lf 123156980039726) (lf 130851414065166)) (node (lf 1135012671697354908) (lf 113643749955258445950943288) (lf 9150593972437638709312) (lf 990888681219424304))) (node (node (lf 18143888187405) (lf 14967087323) (lf 3178765) (lf 12013142084)) (node (lf 1384489) (lf 134706081112293) (lf 3359091) (lf 990876586591076364)) (node (lf 93696104730989123072213014) (lf 1144046262788374702) (lf 15436677222) (lf 122052099571732)) (node (lf 12819226783) (lf 17114816731) (lf 1135039062526099552) (lf 15838576708)))) (node (node (node (node (lf 145138219417609) (lf 14898937936) (lf 145138219417609) (lf 145138219417609)) (lf 21744091205) (lf 115457138711701987074490430) (lf 135802974158860)) (node (lf 122606352326799) (lf 1826911) (lf 3178801) (lf 135805256138832)) (node (lf 1450157) (lf 66527500754985) (lf 16107372568) (lf 15972810764)) (node (lf 3825541145) (lf 2007251) (lf 9372062967922403770396) (lf 7305703374689027883040))) (node (node (node (lf 1237015) (lf 140752253354076) (lf 1237015) (lf 1237015)) (lf 15839494349) (lf 70926889590881) (lf 990890333842407438)) (node (lf 53330676293663) (lf 70925010329681) (lf 3522881) (lf 9529573384)) (node (lf 1071961176731410598) (lf 1941613) (lf 138549740404776) (lf 108861181181966)) (node (lf 12819325083) (lf 16712114389) (lf 9298023798844391161900) (lf 130852622024736))) (node (node (lf 120407194837147) (lf 46734814781461) (lf 9482770506747171700928) (lf 999897534305124384)) (node (lf 15369412777) (lf 15504023779) (lf 3391845) (lf 78070694395916)) (node (lf 1080969475564880040) (lf 9298226494919463764140) (lf 139649654702126) (lf 84666958954516)) (node (lf 4362592315) (lf 141303956185273) (lf 9372062987713613070400) (lf 127555160834096))) (node (node (lf 10805813403) (lf 14967070931) (lf 3293453) (lf 130853897093188)) (node (lf 10920940896786848227366) (lf 1099008067021611234) (lf 3408249) (lf 891809487940616204)) (node (lf 1515671) (lf 141303419363565) (lf 17047289982) (lf 15570108436)) (node (lf 35738356162593) (lf 70926889492573) (lf 12012584968) (lf 1153042459476590660)))) (node (node (node (node (lf 147337511141389) (lf 17180917840) (lf 147337511141389) (lf 147337511141389)) (lf 14362935495) (lf 140203773386943) (lf 129754385448972)) (node (lf 105014032031887) (lf 123710025162911) (lf 3375413) (lf 14765416540)) (node (lf 1433647) (lf 128108608659657) (lf 95667980976156) (lf 1071978764487606284)) (node (lf 16711622837) (lf 2056371) (lf 9371810772940340330536) (lf 990879885126303776))) (node (node (node (lf 14429708439) (lf 140752387571806) (lf 14429708439) (lf 14429708439)) (lf 663567) (lf 141304359002361) (lf 1153019920428040206)) (node (lf 123705863954589) (lf 53332555735073) (lf 3260741) (lf 11811553288)) (node (lf 1369121227842879528) (lf 139104396091627) (lf 13423181868) (lf 9445624756539425865742)) (node (lf 12953542813) (lf 9298276040562678857908) (lf 1117002670294368300) (lf 9445732852826087604256))) (node (node (lf 119859250970779) (lf 16376307922) (lf 3252619) (lf 98418102403120)) (node (lf 2751782947) (lf 59930162520133) (lf 3457383) (lf 4563566604)) (node (lf 417827) (lf 132507192090799) (lf 13423345728) (lf 1071944679626637332)) (node (lf 8523341883) (lf 1121531563521933496) (lf 131956697792612) (lf 8191345257408394657840))) (node (node (lf 120957017759898) (lf 16846119067) (lf 3277077) (lf 135802974240838)) (node (lf 15637815465) (lf 131407277777123) (lf 3219847) (lf 120952453627916)) (node (lf 1466519) (lf 141303419363505) (lf 139653010145376) (lf 1153042459476590612)) (node (lf 96718788228421268019740704) (lf 141304224719085) (lf 98417028366344) (lf 1153030364848586822))))) (node (node (node (node (node (lf 141839281831942) (lf 130855172161606) (lf 141839281831942) (lf 141839281831942)) (lf 12953460897) (lf 16980549869) (lf 122057803939848)) (node (lf 52228882915351) (lf 123709890928845) (lf 3424553) (lf 655411)) (node (lf 163830319906850) (lf 131407143297191) (lf 3359103) (lf 120952453726220)) (node (lf 9076653869361316282518) (lf 1153054011731837160) (lf 138555109113976) (lf 120956614574106))) (node (node (node (lf 11678236815) (lf 1153043558988234832) (lf 11678236815) (lf 11678236815)) (lf 15570903238) (lf 2105473) (lf 806232303759261710)) (node (lf 7010483411371519295630) (lf 1144037465621479582) (lf 3359031) (lf 15973376110)) (node (lf 131403519221927) (lf 9150666052578913616040) (lf 138548935098396) (lf 7305631307199385174030)) (node (lf 16711622825) (lf 8121131109) (lf 1080980470076440616) (lf 990879885126402080))) (node (node (node (lf 12349284502) (lf 140753327095916) (lf 12349284502) (lf 12349284502)) (lf 778255) (lf 141304358904033) (lf 129754385448980)) (node (lf 864779649745649816) (lf 141302345490593) (lf 3293521) (lf 120952453726216)) (node (lf 132504104607919) (lf 139104396091565) (lf 102266258800686) (lf 122055320911886)) (node (lf 16979959965) (lf 2089207) (lf 1080980470881746996) (lf 8117459201921619902512))) (node (node (lf 15944730714125) (lf 118211661586583) (lf 3227913) (lf 1044933531652653104)) (node (lf 15503532199) (lf 130307766132963) (lf 3309933) (lf 720660604922314764)) (node (lf 1387172460663054386) (lf 140203773452463) (lf 139650862661696) (lf 13288128532)) (node (lf 12819325103) (lf 17114833147) (lf 136355549610104) (lf 140746078945348)))) (node (node (node (node (lf 4764803079) (lf 9445732873716808532038) (lf 4764803079) (lf 4764803079)) (lf 141300197630113) (lf 2089087) (lf 98416625664012)) (node (lf 88521357582479) (lf 9298167940976811278492) (lf 3244331) (lf 120958292295760)) (node (lf 7315267629) (lf 1908841) (lf 3473791) (lf 14898937868)) (node (lf 4362543145) (lf 1007715) (lf 1008916278163537948) (lf 130852219371546))) (node (node (node (lf 46731190542357) (lf 127558113624156) (lf 46731190542357) (lf 46731190542357)) (lf 1925339) (lf 70927023808609) (lf 78073312083982)) (node (lf 8191210140627843072142) (lf 53332690051153) (lf 3375425) (lf 1153042462899437660)) (node (lf 131403384938639) (lf 16040943843) (lf 13423149096) (lf 78070694838286)) (node (lf 8254906427) (lf 7852564533) (lf 900822191598682156) (lf 122056528871456))) (node (node (lf 1270046982769180699) (lf 14698602707) (lf 141304224686305) (lf 1153019921233346586)) (node (lf 1008911880453062808) (lf 1153045214564941984) (lf 3277149) (lf 15972810760)) (node (lf 8855301943827497320616) (lf 9298240007368016167084) (lf 16107552814) (lf 140747018862606)) (node (lf 1135012671697289372) (lf 13872528070710259515448) (lf 9298167925027583557696) (lf 999895880608383024))) (node (node (lf 51129505521685) (lf 14832853203) (lf 3195149) (lf 1466436)) (node (lf 26940786663433) (lf 15906709733) (lf 3391859) (lf 1153006175592333324)) (node (lf 1515699) (lf 1144046262788341934) (lf 1966280) (lf 127550328799252)) (node (lf 17114325167) (lf 17114816699) (lf 9298276029010826690656) (lf 15972810820)))) (node (node (node (node (lf 17985404941) (lf 15570108496) (lf 17985404941) (lf 17985404941)) (lf 178127595274309) (lf 141304358985967) (lf 12013142028)) (node (lf 122608365609119) (lf 69825498701855) (lf 3211569) (lf 129754385449040)) (node (lf 15906250925) (lf 66527500738601) (lf 139648178307096) (lf 17180917772)) (node (lf 8120639529) (lf 2007219) (lf 900814494748737576) (lf 96767761055776))) (node (node (node (lf 2080579607) (lf 127558247841886) (lf 2080579607) (lf 2080579607)) (lf 663623) (lf 70926889590849) (lf 999897533097164814)) (node (lf 53330676293661) (lf 53332689952801) (lf 3547567) (lf 999877188910170120)) (node (lf 1450033) (lf 68726792429613) (lf 139649252048936) (lf 8191246159524894654478)) (node (lf 16845856923) (lf 16712114357) (lf 9371810775139363586092) (lf 140748226822176))) (node (node (lf 102265185861787) (lf 51132995510293) (lf 9482770506746634698944) (lf 1071944679626792992)) (node (lf 1876137) (lf 15772475619) (lf 3457381) (lf 9529573388)) (node (lf 1080969475564863656) (lf 9298240007367613317292) (lf 13423247412) (lf 84667764260884)) (node (lf 4362592303) (lf 1153058410315284712) (lf 9372081002112122585152) (lf 129754184122416))) (node (node (lf 121506840682651) (lf 16846151899) (lf 3326221) (lf 108857020432435)) (node (lf 11879653543) (lf 1892455) (lf 3449251) (lf 11811553292)) (node (lf 2023609) (lf 132507192107185) (lf 16107962464) (lf 15838576660)) (node (lf 70922862469153) (lf 14020102025499227619436) (lf 98415820259336) (lf 1153043558988234820)))) (node (node (node (node (lf 1215997190170861574) (lf 999920069864292432) (lf 1215997190170861574) (lf 1215997190170861574)) (lf 15436677319) (lf 9445881521099734106302) (lf 130853897093132)) (node (lf 122606218076303) (lf 122610245099679) (lf 3391797) (lf 15570722920)) (node (lf 3288719375) (lf 136905372803273) (lf 102265050841116) (lf 1153043558988234764)) (node (lf 12953526441) (lf 1859763) (lf 1026930677478359080) (lf 891800692518862880))) (node (node (node (lf 117658348617879) (lf 129757942218856) (lf 117658348617879) (lf 117658348617879)) (lf 778311) (lf 141304359002337) (lf 12013142036)) (node (lf 123708011454623) (lf 70925010313249) (lf 3293509) (lf 5369266184)) (node (lf 1369129474381430828) (lf 139104396091621) (lf 123156845821996) (lf 9530114062)) (node (lf 12550840477) (lf 991351) (lf 1144024268058640428) (lf 96762392510512))) (node (node (lf 1286173) (lf 134155184283858) (lf 3318163) (lf 1112497971423395888)) (node (lf 3154452519) (lf 59930430971973) (lf 3309929) (lf 5368872972)) (node (lf 417811) (lf 140203907735783) (lf 123158187999296) (lf 96762392346644)) (node (lf 8523341871) (lf 1153058410315186360) (lf 1117018065336205412) (lf 13288128580))) (node (node (lf 1302559) (lf 9224371956933029675162) (lf 3162395) (lf 13289021510)) (node (lf 15637881001) (lf 131407277777095) (lf 3375485) (lf 13288128524)) (node (lf 1564839) (lf 141303419347177) (lf 16108011622) (lf 1153043558988234772)) (node (lf 12953575585) (lf 141304224653533) (lf 12013043720) (lf 120959567364166))))))
set_option maxRecDepth 524288 in
private def p13192 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x168c2ee83170bcd0a4e089833a851b0a34115829286af07b409a404b80ee012a1a7c4cf050508b6039801683fb0d3c11683568353121c0fe4049835201222d0c3e10821167e21681d903f50c5618a85a50b420c442cf43158bbe0c5c18a85da8bbf179418985de918b0ca41a948c387ce1082460c26d0461217e42f82a303e2107a45fc22f06a122ae0388016878b0f1419243e986ae0d441f488aa917b03f408b815689a70ffc145414d89a604b4049820d01f6053245dc003098122e6194836c916310641b444c1821e041a25ec2571106133c458447d831a0f32235c183026900ce25e84c108fa11ac0198001002122de26a83f6895b00842568022916b0594018486180062182459c0a3014a061a256c1ed095922c6159828289d3047401144cb84ca09421c8c26304a1027603684e90359026604e809884b309642658390876f045c06d41b1915e005a0d6c041002105b60d681b102d9085e25b8216833b0edc0ce48af896e0852456c32d11570cac1d148a584de0e8c196823089d70dcc19482ef11490f6e194837309d506760ce83da914b0ba445248a984f60e8a453c4db08b60b8a452c233069a1014451c26f04612286450800e89d313a400b487d8652045c43e48a189d20062190c07304ae0c8244fc47108ce00421fec3fd0745220e12b8212884b07ac1f7842490fb0ddc1a8487b86520dcc1a8487784d200fa438c4191111140e1bc88830832140a42ac3f50675213607e81568a0708bc1b4450180e6007210bc257042d115e20c845689f704b401144f18122061a275c2ff06d50bf6089801885d30ba417e82d889a704b40124413822621620b3c3a902cd0f0e1e18876879f0f0c42642fb87860bea17cc3c305f10efe1df83ce879b0efc1e643d1877e0f421e0c3c1082510461e084108997134c26544d789d6135a26ac5030a01116e28184d4800f13ec003439189e20e42003c45b000d137e1e484de86170f24185439b878e0e6a1d9c3c5076509861e2826087af0f241eb41b982c606e2212c3c70849107e1e3841e87bb0f141ee43d9878a0f62211c3c70845214e1d78852909f0f2442a430987920c22186c3c9061916761e5884e84d70f2c1354399873221f2138c0670052167400e426f84e209ba277c12501d512b60928186895309b4162887a894b004c008819509490f7e10a83df067111ae256846a82db05b41c884ef095116b607f818689fb04bc01140998132061a137c26f0745120627e848089d31194237c4fd08dd133e26784e9097916ae1f68420828303cc00c8871028116a62d585a9085e16b244ec5670abe10bc2b1424d849a0e8a007c0f3001d21b616f88648dcf047409f44f390da0b7c373447b89e611ea44dc0e50269216e136885a913303cc0094883858e220a44bc41d054d2256160824a899b13f426648938986092a448c26d054d223e136841905860a9a446c22b07960f1c151487d82f60e7c1844319863208523f8c349068a074a3cdc239047a1fc416087e90f36221c39847f190fa1fc21e9c3d3074521f643e87df846e1f7a241c4e90905220e20c82a690fb08f439882ad10fa08ac43f84190546220c444888b8452087a441c21911052226116837905fe0da2443c0950041216642c8018910b04540a6485990b20cea441c02306c215ba440c23d0e8d21ce11c880089a303cc439449b89a2126a43fc23b0fdd21f611c87e890f70254152487980da005a049c08f0126061a43bc0e1109921d615e824a89cf1344273485f845e0a921adc35b046112ce1e381eb096510861e38420816305d40b880b090b70b1414744c98972130a23bc477095a13221edc3c507b506961e281a48a130064238801308cf13cc23344e389fa138a224c3c510bd06ce0f284490421056e0ad81b28a0f14242834857830208423aac029009912e627e84b88dcf0f7c10a459d809a11fc236432189ee005a0d2c321034913de10984b788ee12b426044b5896a12dc28244a189ee1282255c509095512fe035875483f312c40fc41a7878a069c25f4167877e06340b3459b83de0daa252c0f502da216c242446188c21292244c48909d613e20b3c3d102ce02b624f84f4815302a40c080ac8b3301a4373450f80ce1c62276c2d505e9137627584dc89cb0f141db819d07b1118e23184ed07210c2e16a830a893f140c24f44b387de1082253c463094e05b2243c4b309ee121a26cc50909b1137e0748361061912fe1d883d88927058c24944bb82c60f1c1f783a289270fbc42b447d89d211f222fc24d04b9012e1398058808b012c0ba8044882b16742cc842f0b350c6625f831908be137a1efc4e5072b13cc25d426183460f7a12dc3c5034b069c1ef40cd833e069406641df84b60e5413041238782077c20a81230a1e13ac24943d781d20b5418443b387660f5a1cdc03d054207c4135839b084121ce00c813d10e311bc27e8496891713ec245486f85be0852436c2df067121ae142847310d313a4267449188be1242433c3290461219610a845d88ba12ea431c2750745123627e848c801f003c00948618242041a42fc3b107b521760d0821089df140c277445d88ba11c400c485b8a12129a23cc4fb08f111fe27d847e90b3139c268847481cf0f24073818690af07ac0dc485581ce0c22429c18b10a305640b3484f807609aa426c2d305f1) (ReplayFast.packedGroup 6 0x20141fc878b05fe1a8c3508095014a162c281812f108e0bc4464883108de0aec449415b82b600140fa811310da08ec42041f582b608ec422415b805600140ad811305fa21b422e823708de08e42098803098620dc12580950b160ab41408229105e087c1368367054d056e41f878b012a1b34013811d00770434268402b800a123c089841307e6117417e846f0986092c14082ad04a608e411d823708ea126c24e802b0f421eb43d787b504da0a2c1fc802100460a8408e8889027e10e43db402b800a123c089841308ba0bf423784c30496219416e82e1047611b423f8475093600ec015404f90e20a2a015c3f305020ab412986a510661aa414684c100be01e43c7847d009a013c01583e304b100ee002848f05fa11bc261824b0582044c209845d0502219417082db047611d424d849d02b60fe4011811d027a04fc07681f5017217742628363078600ec28a44c5808a145a0adc005093a123c0ad82370ecd056e17e846f0986092c160811308262194170847108f6119c23a849b008a008c08e88d1027e07d405c815b0a2a0de436844c180fe02d43738026893b001424782fd08e20e5423784c308da11fc089845d0476092c2098281047221bc3d88841106e20bc1608843111e01fc04f8774891f00142478776892b03b40b280da891f0434190801908da11bc3d9883108fe130c11d82390496211441c82c1108e223c03f809f11b50fd6122876c82b701b404e84b102b5001e003801080c701b4031876d013e1d5a1e9c07b05190016002870485e30bfc17482c504da09a413182a708360d8c1d182f107a50f0e1b1836706490a0e44184cf04ae01a4141431387960f1c15440058dee08ec38a8237000a08e438983f50dfe1c3c386809507861c4418982ff09ce140c26387170576092a1fac23b0e2a001411b82390e261bfc1fc834f0e1e025405282c504da098c1348027054e04bc1b183670836087c08783df04520b6c24743138e1e1c44386809505fe140c38b83f506250f4e0c3830107a5123e30c818706020ba41e9c3d30649012e045804a863b0c74110448b823a041a240c0410ed111a60d6876880670104441825700de00ca002c0050e0911862618874881308dc3e243f9843a088417f822887e30c1c110438d846e1e8219dc3d506490c4e087833a85ef0bdc10f42f985fe0882016c41b07e1001e016800682bf0c4c078c2d3114e0be2002c6f70de21c4c011811d0d62008403f84c5049621d4160810f07be0b84002810f0582238400184c1119e123c24580f108f6138424a833b027e07d405b86e102b7057c0188851093a11842048505071a0fe2002c10f08ca11a42718481091a126c19d84c1021204fc255800507c607d405b84ff009a056a262c4c3098a123423388bb11c306b437048df846e1bfa235c7691106204a0c0c18108d5237611d87d88fa708e43e948db88fa1e323c5c23910711dd63ba847d0f151ec643787b08b5b08ec38a40a582620294013430181f216b2075c30101d50d5e01083570045236603f802689ef01ac14244ad840e074a047c021011e12b21a7c3c907960882080c11707020bbc07e83c501b60584080433d846607f419e8354841b095c1a78882803b13dc00e410180460494049820d0202055a34ec69d04ae190a258c4b111051ef615782bb0f79235e08c8352914b08cc45248bd81b605140114031808206b40008030915f0e041eb48a981f6162242dc16300b5213615b82c11091167e13e88a88b3722bc46444c98992092a23bc4771191162e04a80248b1305a406d4567839601d40dc409381260082283c3cb007a061a280c1cb00a6074a1e2c3c90789059e177816701fa07f4201c1c301b50f96119840b00f6216a1e0c42d07810ace21582b2879b0eac1e64193886e064a028c06700a102b60c680ac8787043c2794167870222f20acc15902cd0ea60c683a8859307741f240498592100a01dc03b00910cbe18983c285d30cbc17444bd8b12159c21b858a86a708cc1a944b783ee04fa148c40b052108b62cd8368842f085c116415f82be05640208030852309cc03c8290896b01bc25e4279811a09e403a8058896312dc280447d80c21d52143c28703bd02b61d480ad08f90f061f083c10b3d12ae1f183f8879b0cdc1fb4197874e0c5c0cb83cc8327064c1d283e303f60f0625a83f687530ea4428415b8956056a159c3e103b2127424f84610a0e12c428283c103f60acc1fc445f870a21321f2c3e507810eee1dd845e89070ddc24141a988ea1244083418f831e06a407a48d591aa1e0403587ac91ab018c0388786913f002444f801886a7102c1a948d380e2006a468c13d031e04fa181c30301d510260058408919f04f424b848d020d02260448058919b0bcc17583a2919702f4010479b8f36092a45fc22b117d0bee16982fa9193043400c48c7865208cc46085ab04610cf6119822f067a0a421ebc2ef03f90c6e18d83d689a710040fe4489840203ec0ab42c384da0b0c2694409801a129a1e8c0f509120f4217ac40b08120bd2241c11711890146014848300a1179e17f826b044117960b181610bc9100e03d84030519179603d820b080607322efc3751189120e24184730039007e004801e8bbb0f842d083f90bb71354285447d875211f22d2c4610a09117622e82128b470f241e38368890f)) (q (ReplayFast.packedGroup 6 0x440fc8036802300dc008803d025a009c01b811110ca0b6c00c8237002211bc2618035112a03f401e812d06f603ac07e83c504460c9c33f8082810b045406d814f04120672041c239101220041ea88b2807b08ec11b8806806b004411b80070f410046088886505b600dc1a7801101fa00d4181802701060dec17f83f906de0c9401e81f105420e6c1ea826b0742061a041c86505b608ec07e801908e211ec233811501b605943bc804b80da00c201ac01908ea124411d811d025a041c001809d0ef1004601b834f0222219416d830f000e03f40088303004e00d41bd82ff07f20dbc192803d03e20a841cd80ab04d60f541d08098806b08ec00387b480230064238846708ea124443282dd05c20b6c22e823b000e04dc08e8125025a04a40838109000603440098011032a03d4242865b0cb2195c09b81151152061c3ae803504aa12940d78462806f020c3628083006e1cfc0888009003211c4233801301da012c1bd8084810708f401b8007026e044411d801908de08dc26180830e4e1cec07e8239112a1cdc39e8419044614bc2a5857501be048a041c11110ca0b6c11d80fd01060e140aa874d05fe0dbc22283248107044407e80070e52020c042c11502a1020e00c846f09860dec12582c1052500de01b80e101061acc12186c2810704741878007026e1cfc0048111003211b4238847908ce090c00f879f0cf619dc0418085094a03440d440e1828a00dc08e8007047a044400c8475046e1244393810700060274390403781c21b14070811d061e1cfc0048111113e006423a846d08e2124423c8467003e00dc08e8137020e04240ae80d103b61a2c25240e181c2050c11e83850bf217dc07e81490476219435c82db0256049c17f832507aa08e40c383d30d6d0526085820908bd050e070811d070a0c3c09b81110476219400c847508e21244233814305fe041c00180d1002214240ca80f5090a13641e7857e81c30384088828e81c30384362800702221cfc0a4889e828b08f435a40e181fa03840a182ff0222219416d8325033a045406d4143847a010a070c37b0286051c18f814501c20bc43a1414989021e920a2c0e1047a1d3a070c1110a76150c21b88588093103c44e8431086615e2003c00709f604540888049010f08a429e404981c2012400380fd010e20ac4438239109503860038023029a0444070833b01c20124088814d051a001c19a8887069e008404581150912023c1d0839d073e1794199823504fe08c2070c04902220534146820f000e04940598137028605141ef82df110e052418682250b72165c2d880e1031e07540ec85af084a16fa0a4c149000d0a361ef82df047620a20a6c0fd010e01240038887047609144134149869e045402883df05b622f44548161011d0126024814902220a3400384f309fa1a54349811502990a3602481490222109c19a8387000e0f7c16f828c8677089408a85ba851b1a4c34a808f01f601420a4c049022205220fcc23b09f61b3a0a4c15b0452216400c853d029211bc2ae84c30872092a06ec1151151012600384fb02220f7c07e8051000e03f408882db110e012411180dd040e221206ec427028604a40a380db084616c40ce85bf086216f2024c007069e008c0a1812501b605844548092805f127c0fc4007822221b419d811502220a340248137081212c4017800700f608f4410402f847a1b2a003c0090032227c432845d08da11c416d82e108ce004c076819501b61394204802f000e163406e83d0881308f43b743d384d2088219dc28d0e910c4e15d84f6852708ec3a9428f822a14f2146c28f05260a341bd804a85e309244154293851e1cfa028c20700a10a3e11e828d06f6010a146c20701fa01420fac2db10c905b611e88168073033c01c80ca82b708a42b7405d8b3e0172043c385041e014608a8156809301240288111003211c41ca823d08d50146088804908ba1c8c12b874480930444024404b8492206a024c45d04a60122021c23b0e990076145828f04a6017c00e402b869e1a02002c02b0fae0014088800500561d8402187cb09621f44279823b0faa1f4c3ec86650cc612a4149840880871e5c43c847509221af404e800305e100ae0158819000a044c0ad802b03ea1a3434586890d0e1b1400c886508ba21b423a847105c20b7440b849108ce0e543b4846b04aa0a341fc8293102a012c3c2827100fe021c0288027023a041c00180d10022010c0b64293812a0294149858a851b1fe4146823f10290a36089801908e20e5423582c505190bc62458022852704bc178428d85fa11c41ca846b04b3044c22e825308260fcc1e941f5800a056c015881b0226006423a84e7052611c41ca845d04a611ac0fa83f3058a0f4a0adc00500561e9440c815b10361b143b482fd08e2119c23a8491022621840d641f5848a20520adc00500562064089886505b621b440b82fd08ea126c344868d09fa056c1bc856f04460bfc010802307f204c4283803d06020cea0adc7a5103a13a425b402b82b600ac00281f5021a006422e846f0476094c26188450496104c156828107e60f4c41941f583ea044c17e845d046e11d423782390826094c24d84c304960a0415683f304b20fe414683d310590a3617f82ad012a0c4c05280270a060474097813f08721aac178883484b30f4c3ff41f5846e) (q (ReplayFast.packedGroup 6 0x5120b0c2c708ad057620085de82b308cc1614105820a20d4157881c820f10a42b2410585620ad440940b7907a205415d882c816b0cac16c40af820a156a03cc02303da0082038c2990461015e035801680ab000c19a801b073a0e5c0b18161040e01e408a807b081a072a018c01b0006001c11e862c800719bc350800300aa006c057805f002e11cc434811902c6058410381cb07e600c403880b5047608f435684fb00ad02d600b847310d20c8414282bb0c9102be0b18161040e04640e44031823200c202ac0b709f6048201dc11701fa0bbc06d40038d4202bc05a80030076006c11e80550c46009c04a82390c8901561948321004618d411988c1035d00ee194811d0cc600ec2fd83210c0a08cc11c88c10c0d000e0bd816f061e040c00d8397074217d4308860d01e608f43058023023a000c085803100aa186c12f860f04ae0a0c15d85a706ea1882009c11b0061000e09e84970932123423380130006041a057c0af016902de11d861e816b05ec1ab81a8815f1a8430c816d06520e5c1d08161016a042c05b82ef06e60bfc0fc80db043e0694057825d0bd205642e340b7821a199a05ac01908e20e5410980b506e61a7a05ac69f015f0ca40bc82ff03f20da4463869c81170ca411988c080f3058c0b08207022a0722038c16302c204640ca40578036058c0b08119040e00c40e581c90c6a0fcc20080750c7a0c4c312405582c6022c03a80568063058c0b0840b00f6074200dc031026e01c400d80050ce600c430c811300aa130c237801880ab00c409b861900e2006c002823b049608dc3cd82390cfe044c0bc83a102fa008c010811d0032104c23a84e709360ce4468813f027a0eac33a8079044202bc1ae8231053e1954055859d017202dc02a8510815f05842ac857f10a20cbc26e84a280f305841b083670ab201e42c2401b8c6600c408f80710062006c08780ad821a187200dc031026e05ec0bc813302c215142a780ad016a109c00d854d08a2113c2a88553074a06341d4849f09ea0efa00dc0af006204dc29c81630a8e05842a2816f057a0adc00d8549038a06cc2a9855502ba176c164401b815e125c23780b70036048611e860a816b00c409b817b02f204cc0b78211016a1522056c031027e02b405ac03104aa07dc057c23d0c4d02b6018813700e205ec0bc813302c215142a788d1027e02b41ac81630a8e075409e842706f2048407985fd015e15342238451089e15542a8855307c210441d484a10a1902be21383590062058c2a3813f03aa14e40b0854502f205f405b82bd016a147405781c70832154c2aa83ad0bb9048611e8638815b0e241c5830f084e02b42a8844b088611442a985550a9a0eb403cc2b310a101c601881db00e2073403c8121023614e2090c121041d02d609f80b50a5901e60e6861900e2076c0ec807904761de432688d904e1076610a8401039a058c0b0811b039607cc35381d908ea126c01881db024204fa0e6c1cd06ea076c08d8540839b00c409b817902de058c0b08211042a102c0e6805f046a08fc12ac23d0c7908fe10a861903b600c409b817902de08440b181610816073402f801b046a192403c864f08da11fc038802500fe1d5211ac1db0c32006c23784c3112a194a10ac65303b211bc261821510ea1aba10ac46f098622520ecc61903b60764018407183b6194c018811d042a0fcc2058071058212dc24b84cd046a186c142806f0c1908d6018865303b6047403884b7092e11bc0ecc1370036017c08d81d880e30854205840107e6076c32986210d5e0af4038886b11a5085630c81db02c6058410a801b00be046c0e84215806204740ed816302c211d424d813f03e6046c0e541f9874205f40fc420f823e18ea0fcc2ff1162179a0edc619021a00c20ecc17902de058c0b081c903a2100410841af847218da0d4c23d047618ea0cac4010395063e11e8632806300c4329416d846e19fa018c6630cde05b401880110c3100c630e86090c8e0454018416d822e180c30c80310c85059e1bb832911ad0596119886682ab22ac237846080f301e40aa415d875a12aa0aac27310b5053611983e9080a07f20a4c2ed1149051616b8308828708ec38280110fc504a60e1814e824b0e0c092412788160342092c3ff03f9048e11c883a8213019c3c240f784721c72068c46f0972005c10a821300be034207ac2bd1099038615f881e813708a429040398072011a04cc09b013205b2068c2db04a60cf204dc7490133020c08b838102cd021e08b81fc810b026c0c34083810600443a54083802208f440c406389920852025c40b04660d52020c1e506d900de0dc81ca806b03dc18384ee802300440888115010d00c6036804110f206c423882db08ce11ec00a84950061004600886c5006e004401a81110096009401a81110022047400c847108ce11d42488107000611a2025c01910ca0b6c031808301fa11c423d8467022a036c0b2804b0eda0fd411f87710eca0dec17f80850649020e096811d003211d42488107000602741fa877080c703f400c847108f6119c43282db00c604b4075808280c7219416d801908e2119c23d8099052a03f408a808301b6018c181816500621dc412087648133219416d801908e2119c23d80fd024a020e14a811501ba036c031816102ca22cc0188640806b004400387a48023) (ReplayFast.packedGroup 6 0x9dc0164365816e084a1aec87705950d5e1af82a086a715cc2b884290ae907560ea8526851b0a3407c85ef085a1732121c2cf0486157c09d853e8093012425e433d8abe153409c853e843308642b7433b850604cc1b6433788b2105c1fe4331830e08be114825683e3060c117810283db07c40f6836c845f039c117432f8e16208c3b982170fcd02ee05d8156865b1c1c197870880b3167c02c40578f26015c38f4153822e054a18fc0d702ad07960f281b104721fda0f2c2390e3d053e0a782b5055e1fd40d8871a829f053c38c81b10fe5053e15d877f0e3e085c3fb412b86ee04ac45c81e5029d054e1bb812b117207940a942e18a0e087207ac0f505c10aa62038354812f025c20e82a8863708a410e430b86c2222a150c2a10441090e167853080f301e4010420d8e6a091c40041f585620832093c3ab078104262b384ac81fb0dd420081088133046c2c4400f801e0ddc11b832911ae0c6c121830f01fa1b5404c872e801f0c2c11b87cb046e1b1418f832d046e0cc40fa8817001e2284232810b024d07d6119832906e607d2199c097112d0c7e18f8331846e1f8a18fc30b06420c7a171c16305c50cbe158870a86370c6c196c23710250c9e11283770add0c6e121831b06160c9c11b8769046e0c8427d872e864f08dc3af83210f7d0c7e11b8768863708dc40b830b021a08dc45086c482db09ac09d85d302da1752189c43f118506560ca836a861b0894297430b846e1c1214ac86702c60a520bfc17f061608b2184c11b10f50a4611982908097046c025430582360c12183c11b06a90b9e19682e6860b0dd42694303859e15a2178c35d04610bb6002872a85cf09dc11842e5800a1d2a171c5a310c608c2170c1c90f750b7608d83d685af0b4415241299166009a07ec117007607141c080fd025a04a2169c3dd08b10b261ee8452849b0ee412642c7847a1b5a14bc42d0862161a0d2c5ab034a1082117c0e506d504461d681110b4a0fda017c139005e214a0fcc0c510b9060e0ba818302050786117885e825f0f1c0fc40eb825e03aa039c3b1052d01060f0804080df01cc037414b800619b2088c18b0221051e0a5819f028e0dc210ac2150fca0b043ce42c3904612d4413416384ee058a15fc17510ad01a637586df00d21c1a139c27302c90af6177822905250ade3b982b10ed90ace3be82b50ef501ce03984bf0ec50a9e141830b06d10a5e22681a2852b09d44664293867e15ba0d9c41d06d9052e0cf814b0365065e19b83ab062e065c27c84f509ae1354171838f079900960f181e100490a3e3ac80670dd90a161e480e9030d0a0e1b480e906d909c6194837306d109ae138826a8437046c0fe41618bd617b421b85ca8213082c0b0406780ce042208cc3cb0792086a033c07300da019c3c0811907ca08e43c441198232019c141823d0e490a0e0028782823301b4033878102321e0c008878c823308cc08c840b07ca0a1411d8282851b17c42f984370ba10a161bb88c4850708e43c8407380ce01cc3c3427184e216d421485b284e310c421685c084d717142db84370b85097e0bf8171020507d62058353069a042c0fa425d84c6088203cc0790155095e183821e84ab0fec1d14235887a230a0d1c1a307b106a60f285aa82230eb4428401b8cde02b4344801b0cc502b6001868880ab089c2b7401f803e186408680ad00aa0cd412a40ad8c32015400f80ad022219a2056c619003e044c0564055803e08d41c283810352015412b423584ba0ddc1cc823484bb097412f837d00a9097e0d4826b04be187a135c23b04b9097e088801e84bb06a400f82578222185a11ac33506ee000c34c8241111619e20c7c0030cf1048616280951121007e344823b003d006e00d80070c31032e20a85a9085a10dc21c85f0803f007c353403185a6136c22d82e4803f063c00f81210c2d007e018818f003e095c00180cb0d2608d426842578062063c00f82570d2608d4268860084af007c0c7803105fa08f423a825709ce0ce2018c18f04ba18640c780310d110976330823d0c51095e31c82df0c59063e0c7825709f6001432e4257866a0ddc12ac0030cc1063e00f818f066a000c34980cb066a000c11f8616831f007c0c78137000a184c2ff823f89d213420c7c137000a19c2065c0030c01007e1bd837306f206a411f818f0cc2185c34d86010c62006423a846d09ce126c23c824710aa1a443478235096e04fc00f81af03e601fc162807b80f6032a11fc0050cdd08d608f8630842b0aec15f8798842715e42bd84290af9083e2148536828f07840a3821080cb0794210406191aa019437686e300c21bca0fcc3ed10c501be37486fd00d21b72032c0650b321b6a032c06f00ca1b620eec20905a101ae0ee806b00d21b920eec71b00ce1df20eac1dd03aa16420eec435085616520edc5230a320a5c29441d984560a9a082c021026502de08280b683ab10a42c941cd85de0c9a087c3e303ba1684285810f116d058e198823081f310c40b140eb81f203aa0e4c2bd0f79071e08a8488811f0d3c047419383aa064a05ac2eb0169071608b88ae835f006c32841a980061a5a0d2c3eb0461024e27e8092834311bc449414985ce052205ac305016906561168132831b0d8418d40c98192032c0d0804682db10ac2e64163885210bc2e740b1816203320a2c36501d2)))) (q (q (ReplayFast.packedGroup 6 0x8a408c829480af014c00b8341069603c402b805b00a6080c10282d080af0d04078834b00a6005c02b805b86360ca42d1829b04c6017c1b688cd03ce00b202bc34b068200e400b811b065205c40b4805b0832015c28080210675015e08d81690696015c03e81d280b7015c168805280af0d2c08d816903a6014c00b80fd01820ecc06b81aa80a7005c08d80b50652014c02b801f86a20d5400f840707f6016c1a783a280b709d41184057802e014c078834f0529014e01c80170456014c182805b00ae018410881e3112d01860cf809880af016c0788017111a08ac08d8057068a01940308897014207a403e81ce80cb05d40b8816911160d841af802303b21404053405b80a603c400b888d0456015c1a2833300c2080c02d406180be0a941ab82a280bf09a4198405b81660cd40c48099019a0d5c11485750ae615ac093855c80b3139412d80da80af014c0788017111a046c024c0b50091014e1a0815a8073005c09b801b06520ddc2d1811b016a012401c805303ba016a029c20700b500e600b832906ee04dc00d80b5007221f417982e28073005c09b801b06520ddc2d1811b016a00e4024c1fd080e0fec1d18263063500e600b81370036054c19483770b46046c05a82f300b6080401c804908360e8c13180d704420d9c0a840498b460a0c04281d88073005c09b801b0072018403e809a807308ac19483770b46046c05a803903fa037420383fb0746098c1f882a5012e13c201cc32906ee046c05a82f3069609e411585a300720a0c0ec82a303da071c2834039840e107420d805903720e8c06a81cf04c602ec15240178236005c0ae82cb016e01bc08d801702ba0ca4078803906aa0fec0e1806500ba036a01cc2bd016e03c400b80bf00de046c0ae803900920afc03c4049869e080c04940398236005c0ae806f05e6068c05f80390152012443381a900a6018402b405d833e01d202bc1d503b603d4413405380c2148a024c039002e02fc03e40398236005c0ae806f05e6068c16d80bf03fe01240d2805303aa00e4109404980de080c0ff80b70236005c0ae82f303460b6c078832900be07940d2821300ea01740a7820f009203cc02b40b7802e21f415e848280df046c00b815d0596005c05f811b065202dc08d8017017e01bc0ae82db00a502fe08d80b50652219c1a7827b04fa03c42cf88cd055101be08d8017065201bc05bc35507f6219c13f824f063501be15e806e81630ae415887a680df08a4035c5730ad210e42ae40698582072415a87b880b70ddc08d831e80af1afc36486c703ea1aea024c825048e1d0200bc01708020b2c024405184560a1c1284049802e0d1420080b70aed00e601c806900ce0adc3b5403980d60aec15a828f0a1e0aca00bc051007201441bb8057002e06ec0e0837509ca0d04115811b00b60b2c1ac83650fb601ac28d85270a52149428f83ab021d005e028801700730d7c445401780a20dd4165805102360ca400f837700ae05a403a837509ca01243ed80170586090a00bc11b00a20ddc1ba805709ca0ca400f816900ea0d3c00b803880d701ac37780670eb50126135828d019601740b6813b01f210d42eb40398072033a00bc01f00be024c02481e5017e01bc261846f0162005c38d82af0e3d02c6298853f0af6065c2bc405780a20d041bb811b01b6015c0cf822f0205015e02883410236036c1ba81d3039612cc0588057059d02c61948051003e0ddc1a0811b01b60dd40e584b300ea05cc0e9825b04be02c403e80490a021f6c08282c3067901d612f81830206039c072837080af01d4028837504b60ab41858107017e092c261846f00ae1d441238848817f209c12387428163046c0e9807500a20d0406d830b016101be3cd82390efe2124190871e80af08e402b405d80ba0ac415d87ce80a3046c0fe80d900a101763ee82b50f99014e0f2806f00d60a3c37782170eb50146078811b03fa0ca42d180bf00a20104029805d040a105c466822904ae052c0c3804505c1017616d82cf0966074402f857703ca053c10a81b10659014e02880bf00a60b34102811b03fa0bcc1644053859e0174161857680a3014405f811b01e207f417983290b4608ac0e981cb00fa06d402981b70042233419d84b301860b3416940c3804205cc0ca81df0432094205fc11b00a203c40fe82db065204cc0ff8203041602fc25981d100be030c2bb814f065a15040958108817f168c141818702c202fc0fc835c82c308a40ab405d80ba15da0abc0b70bb104ce114811b03a601d40e581fd05e60cd40998493016611541ee81890ae615d42ae8557075a0f02099c2570236072c028832909660db408d81cb03ce074c0ab88cb0265055e08d81d300be07f416d816082570434196410983621efa028c0510236035c0fe4059840e072c0f583ef00b101762c2842b0b050166103810880a308a408d812b026e006c0fe82f30652168c05a805102ae0b341008209029602dc02e805900c2163a02ec07d037a01720b0c0b7076605840f242c381ea1eac3b982c30fcd0b86133803e83cb079419741f184be067c0f842978ac2160421885848297095c17040f1866a000c0a586170c7e0c8434740e381c603c2083c4bd052e041c2b140c7869e007c0638277037600b41d1420f8a6a083c299430b8616008a13bc26304ea08841af82aa805b) (q (ReplayFast.packedGroup 6 0x10609881b2807f028c13282d6805b0bbc0c383010131009600f803b04560bbc1748013066a003c0c78373023600ac02d82dd00a20ca42d180eb012a088c01281cd064603fc0168367025100b645c82ab02620994142402b803e0dcc19480490056003c009802d066a063c023841906e60ca42d1804105d20bbc01d811b05ba018402d822b0386084406d830104ca024415280c5007d00ee177830880730f2c126402f84ea0e42016c02b003e07140e1803a8057007c007801305d20bbc1b98335031e0ca408d82dd00960c1445f85a300b60144012801f0026088c1b981cd066a003c0c781df09960c0420e8297101100960ce844901fe036a00fc335001e004c0c7801f08020cd40078013031e007c2058335001e004c0c7801f005e0094029802b09f601cc19482250072017c1a2805510ce058c02c802d080e09d402b402580260cd4007818f003e00bc012802b09f601cc19482250072017c1a288670352017402a405f83e2121a029c32905d60bcc19f834b05c500be19a800f0026063c00f802b00a600ba02ac347080500be0398335031e08942b8802f0ad60154186819f0306097c073856d062200e202ac3170ff608f439c402f844a0a4a015c05300a200ac19a800f0026063c00f8329044a01542b78347068a0b9c1188275005e016420383a305b2137c011405982ee0614081405787460b6426f858a80731fec40887c90e0200e423b824a80ab08942ae808100aa0d1c1a2802f00ae069c2b84057887610c42b480710ae9014e009832680a3003c00988730ff101260078013041900be112852f00d21572015c329066a003c009818f003e0cfc1a582eb05e60b8c0078013066a063c00f8025867e0ca40bf833f0652230c153401f80260ca400f80510652009418380250056007a012c013044e00bc130801f001e08cc02b805900c60d24012804900fa0d4a012c05f012a014c012406380ae086a02fc377010d016602b8013044e00bc130800f066a0d642b785710ad602141d3836306be152c02c856c80af004c1a080548057022c009800f05b600aa017c01f00260ca4017805186ea10641538304805f004c113801f0116004c007856f06ee00bc024855d00a207dc1c6879e805f00bc443801e80570a54335867d00561a1415d8062805f004c11380650ade015c2b5802f023614f2017c01f0026022c2b9855d06ee003c194833500d6017c01783630166152c09c805080d71394037857106c610dc2a581390fb500be2ae855700be062c1b1854b03ae00ba02bc34105e60bac009801f001e0cd402b40658026007c007832900ca15bc1bb830d0aba15cc0348349010208c4035842d053215d2034c56b01b614f4272813b0ae20c5c3e440658026007c007833505d60bcc2b7834100af01d4097835a803f007c1ba805680b30c4407140518f861bd43e381550f2901263fe880d0e0605543d1401f8092004c194833506b2007c119822500b20d341aa805106be0d8c2b5857300ca0eac069806880cb08942b58557075e069412f806880a3003c009822500a20d4c27282610026089403240598026007c024800f00b101d604284e50346017a02cc2f305d60b6c119886704de1854335859b0cbd007e0098227003d00e63fd82bb1015007e01c801f0966046c0fe83630a9602bc29e401f803e016401c80130092003c042811b004b0ca4012819f0332036a012c02500ea084404983c9062a1a0a042c35301031ff411e873c80a707f41b18026803f016419a801f00a501f60fe83630045014e08d800f0026012401c805300b20ca4032806f0ae615c41a9853d032e0c32037c19b00e9016601c811b00b101a62b5830d0a96037c0af856c80cb0cd402fc5730aae15d42ae83e1085a0442029c5e10b92014421685e28073003c009805100a6089402b834100720d4c0d4835a8073014c0098225066a017c00fc4b3007202cc00f405f801e004c0288053020d015e009805480a7014c1a182f307b206240d184e50026089419a85730aba155c00f81cb075a02cc25983c10ae9014e08d82f3034613940098329054e12cc0e540518ffa08e4407404986ee004c2418233044a0b2c0ab4013866a004c02480ad05fe09c41f38373065208b42d182ef016a01441e98301064a0ec412e83a280a30dcc19482ff045a09c42d182ef07b602d44618313046a11041e183370602099c110404980260dcc16e401787760a2a009c0170116004a016c2bf04be067c07381468027004c00b8273066a0124016817d02de05e40bd800300361804348864b035e02ac081869301e60204295402d802e02d4194804b05e60d3c016404982ce005a009c0170652004c025404780820cea01cc55b0aba15cc0c98570805b09bc0b2401385e6005c11980b50652004c11481191145007e18182c300d202c407087a8802f046c05a8329002e015c00f8057060a014c01c8061005900e602b830500a60124016c2d1016a046c02b803901e2005c029805100b60d14194822904ae0464081831b01b609a414e816b008e031c1d181bf0059016e19485a303fa101c12a405184c60142024c057060a014c168811b02d201241a281cb0fe2015c01c830500b2014c00b80b5017a08a40ef8277043e0ef425d8361020e1f6c29e855d0272152a024c057023605dc0788049002d015e00b805701e2) (ReplayFast.packedGroup 5 0x13a4396400b8006014400b801b02260bf42388467003200740798141047a007c2688899002a064442c862f0c56075c005800d0172129c21c84af03f500760018019002608f43994019802e000c028801b022608fc00180188037000c01f85ad0026008c445836102b500663f5801380061f7c001802d00061bec11d800300a2005c009802100460bf423a849b0226047409e80ef08de130c273830f046e1e6c2098339075600643f782ff05f215fc14f82f0803300c417d4013866a04dc009401780061fb4007887f000708f4001801b0032005a00dc23d0006005c0158003002e04dc002801b007a009c00e823b0006005c09b8005005e006c3a6826d0e521b5c17e811308de104c22e84c307e6094c44a824b0e9e0ab4027402f802e000c0158003002e04dc00286d7002e006c00e82c504b100ae09b80050091009e3a4822905be03cc17b8318803b006c0018017026e001436b874505fa044c237841308ba130c140824a8037000c00b813705c9006609b802a8007000c11d8056800700ec0218017021a005c00c846f098611741298027046604dc00780030046092c156840b052200740c0826d00f1000e00b823b069e009c09b83350006003c00d8122804f08ec00780551065006e09084a904da08cc118832b05ce003c011826303de22b420f889b026a056407483b50072222c1bf8324802f005c028823d11ba003c176401780b2011c00d8027002e08ec0078122802f00ec007834f002e0e041a7804b046609b411882e7022e0714092814d04c600bc14481e0804f014402c80270f16004411d84fb01ed009e0288237004e014c402402780b2011c00d803504760d3c4228115004d00d602c801b008e014400881430e2a0104008834f0e2213cc0858027825a00d402080a5004e04a4445809f01ba05a410084ed05aa0bd41c9803680b301441638083008708f4007804280af003c38a404780a2011c007805709f6020a02bc04709f60b1a020c12d0082009a023c0510b5a011c11d805586421de2029c01111bd014602887c0802f222c11480170439014643f84fb0059012611c8746802f08cc136826305ce08c41958145115a213c0138405053a012400b8039076d012e0a48263063a0872024c26d04c60a7445284050515011e11d883280830dec17f82a106dd00fe11e86d2807b08dc39a403b801e00f2016c23d0e6100ae00286b4802700ac3f180050e7e091c009402b8472004a012c4810d89004e0098814803f068417e4013910200143f4400f803e0bbc1828329003e0dcc01580510082004c19a800f031e168c27580eb05d20bbc01d811b00b60094016822b007d))) (q (ReplayFast.packedGroup 3 0x434006811b008a000c2894025804200bc0128245005900961f2802b002e0c840134019801e00ba004c00f005600bc013800b004a002400c8321002d0066003801305fa11b423f84750936044c162801900ce00d4014804d00fe00da004c01d0016002404e800c806f047c09f81f300f50096123802c8007000c012403580061e12018c0030d1100be0018818805b000c40a402b80061f8a013c0030ed10086001881a803f000c3fc401d80061b1200dc0030e7d0066162826d00ee022404680c8802f000c409401380061f2a006c0030f49002e382800380061b0400b800300a208dc009800b0df21f84089823d09a2) (q (ReplayFast.packedGroup 2 0x102c00e800d022e00ac0688465004e000c03681ad10f200540d8800108e203b416d847b116a036a00bc143005d001e003800d002e00740158033004d001e0058013003e00bc003802a803f004c01880210202090400f8229011e008c10f81c701f6063404c40138016004c19a80050055004e01780250026) (ReplayFast.packedGroup 1 0x700560024002800b0056004400c800300010026001801a800f000c00780008007092400480208003006c0108013002e001c009801f0016)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13192 : (runProg 6 (evenMask 217) (s13192,get4 s13192 0) p13192).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H4_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z686 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z689 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z938 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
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
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [30, 18] (by decide))
  have Z1388 := (m.upC 26 1 [30, 10] (by decide))
  have Z1390 := (m.upC 26 1 [18, 10] (by decide))
  have Z1391 := (m.upC 26 1 [18, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1462 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1647 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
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
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2951 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2955 := (m.upC 57 0 [56, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3014 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3142 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 43] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 43] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [24] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 12] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6129 := (m.poolC false [6, 33] [24] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6131 := (m.poolC false [6, 33] [58] 0 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 43] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 51] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 39] [58] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 43] [24] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 46] [24] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 53] [24] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 54] [24] 1 0 (by decide))
  have Z6290 := (m.poolC false [12, 63] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 43] [24] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 46] [24] 1 0 (by decide))
  have Z6341 := (m.poolC false [15, 54] [24] 0 0 (by decide))
  have Z6342 := (m.poolC false [15, 54] [24] 1 0 (by decide))
  have Z6343 := (m.poolC false [15, 54] [58] 0 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 34] [58] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 43] [24] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 43] [58] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 51] [24] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 53] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 43] [24] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 51] [24] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 53] [24] 1 0 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6574 := (m.poolC false [34, 43] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 51] [58] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 63] [58] 0 1 (by decide))
  have Z6601 := (m.poolC false [39, 43] [24] 0 0 (by decide))
  have Z6602 := (m.poolC false [39, 43] [24] 1 0 (by decide))
  have Z6603 := (m.poolC false [39, 43] [58] 0 0 (by decide))
  have Z6604 := (m.poolC false [39, 43] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6610 := (m.poolC false [39, 46] [24] 1 0 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6616 := (m.poolC false [39, 51] [58] 0 1 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6622 := (m.poolC false [39, 54] [24] 1 0 (by decide))
  have Z6626 := (m.poolC false [39, 63] [24] 1 0 (by decide))
  have Z6630 := (m.poolC false [43, 45] [24] 1 0 (by decide))
  have Z6638 := (m.poolC false [43, 51] [24] 1 0 (by decide))
  have Z6642 := (m.poolC false [43, 53] [24] 1 0 (by decide))
  have Z6644 := (m.poolC false [43, 53] [58] 0 1 (by decide))
  have Z6645 := (m.poolC false [43, 54] [24] 0 0 (by decide))
  have Z6646 := (m.poolC false [43, 54] [24] 1 0 (by decide))
  have Z6647 := (m.poolC false [43, 54] [58] 0 0 (by decide))
  have Z6650 := (m.poolC false [43, 63] [24] 1 0 (by decide))
  have Z6666 := (m.poolC false [45, 54] [24] 1 0 (by decide))
  have Z6670 := (m.poolC false [45, 63] [24] 1 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 43] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 43, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 43, 63] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 43] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 45] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 43, 45] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 43, 53] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 43, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 45, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 45, 63] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 43] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 15, 43] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 43] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 43] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 63] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 39, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 43, 45] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 43, 46] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 43, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 43, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 43, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 43, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 45, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 12, 45] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 12, 63] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 45] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 43, 53] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 45, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 43, 45] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 43, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 46, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 34, 63] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 43, 45] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [15, 43, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 43, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 45, 46] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 43, 45] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 43, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 43, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 43, 53] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 43, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 45, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 43, 45] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 43, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 43, 63] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 45, 51] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 51, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [39, 43, 45] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [39, 43, 53] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [39, 43, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [39, 45, 51] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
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
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [46, 54, 63] [] 0 0 (by decide))
  intro h8 h21 h36 h38 h39 h44 h56 h66 h72 h82 h85 h94 h103 h104 h108
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u39 := posOk (f:=f) (i:=39) ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mpr h39)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := posOk (f:=f) (i:=82) ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mpr h82)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u67 := (R u66 (R u65 Z19 65) 66)
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u68 := (R u82 (R u66 (R u65 Z64 65) 66) 82)
  have u70 := (R u82 (R u66 (R u65 Z67 65) 66) 82)
  have u74 := (R u82 (R u66 (R u65 Z69 65) 66) 82)
  have u98 := (R u82 (R u66 (R u65 Z71 65) 66) 82)
  have u18 := (R u82 Z883 82)
  have u27 := Z1360
  have u91 := Z1361
  have u30 := (R u94 Z1500 94)
  have u37 := Z1871
  have u101 := Z1872
  have u33 := (R u39 (R u37 Z1878 37) 39)
  have u45 := (R u39 (R u37 Z1879 37) 39)
  have u53 := (R u39 (R u37 Z1880 37) 39)
  have u5 := (R u39 (R u37 Z1881 37) 39)
  have u57 := Z2912
  have u121 := Z2913
  have good : Claims4 f s13192 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z7777 u44 44) u108 108),(R u1 Z9 1),(R u1 Z9 1)⟩,(R u94 Z1643 94),(R u94 Z3199 94),(R (R Z5998 u68 68) u104 104)⟩,⟨Z728,Z2341,Z3443,Z6580⟩,⟨Z1033,Z2627,Z3874,(R Z7005 u70 70)⟩,⟨(R u91 Z1388 91),Z2898,(R (R (R Z4898 u8 8) u56 56) u72 72),(R (R Z7300 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R Z7804 u104 104),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z348 u67 67) u69 69) u72 72) u103 103)⟩,(R (R (R Z1817 u67 67) u97 97) u103 103),Z3260,(R Z6098 u70 70)⟩,⟨Z766,Z2427,Z3566,(R (R Z6642 u44 44) u108 108)⟩,⟨(R u21 Z1152 21),Z2693,(R (R (R Z4758 u8 8) u36 36) u72 72),(R Z7044 u74 74)⟩,⟨(R u91 Z1426 91),(R u121 Z2944 121),(R Z5377 u36 36),(R (R Z7454 u44 44) u108 108)⟩⟩,⟨⟨⟨Z576,(R (R Z7828 u44 44) u108 108),Z576,Z576⟩,(R u39 (R u37 Z1970 37) 39),Z3294,(R (R Z6204 u74 74) u104 104)⟩,⟨Z816,Z2455,Z3641,(R (R (R (R Z6841 u44 44) u68 68) u98 98) u108 108)⟩,⟨(R (R Z1227 u8 8) u56 56),Z2791,(R (R (R Z4809 u8 8) u56 56) u72 72),(R Z7148 u104 104)⟩,⟨(R u94 Z1538 94),(R u57 (R u27 Z3012 27) 57),Z5506,(R (R (R Z7645 u44 44) u98 98) u108 108)⟩⟩,⟨⟨Z672,(R (R (R Z2169 u74 74) u98 98) u108 108),Z3339,(R Z6462 u104 104)⟩,⟨(R u27 Z945 27),Z2558,Z3810,(R (R (R (R Z6910 u44 44) u70 70) u74 74) u108 108)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z2839,(R (R (R Z4855 u8 8) u56 56) u72 72),(R (R (R Z7231 u44 44) u74 74) u108 108)⟩,⟨(R u91 Z1584 91),(R u57 Z3106 57),(R Z5777 u36 36),(R Z7737 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R (R Z7781 u44 44) u108 108),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u94 Z1647 94),(R u94 Z3203 94),(R Z6018 u68 68)⟩,⟨Z751,Z2367,Z3512,(R (R (R Z6602 u44 44) u104 104) u108 108)⟩,⟨(R (R u21 (R Z1066 u5 5) 21) u53 53),Z2642,Z3881,(R (R Z7011 u70 70) u104 104)⟩,⟨Z1394,(R Z2908 u104 104),(R (R Z4902 u8 8) u72 72),(R (R Z7378 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z411 1),(R Z7814 u104 104),(R u1 Z411 1),(R u1 Z411 1)⟩,(R (R (R (R Z1870 u68 68) u98 98) u104 104) u108 108),Z3265,Z6122⟩,⟨Z772,(R Z2433 u103 103),Z3574,(R (R Z6647 u44 44) u108 108)⟩,⟨Z1182,(R u101 Z2729 101),(R (R Z4767 u8 8) u72 72),(R (R Z7075 u44 44) u108 108)⟩,⟨(R u91 Z1430 91),(R u57 Z2950 57),Z5401,(R Z7463 u104 104)⟩⟩,⟨⟨⟨(R (R Z616 u68 68) u108 108),Z7836,(R (R Z616 u68 68) u108 108),(R (R Z616 u68 68) u108 108)⟩,(R u39 (R u37 Z1974 37) 39),Z3299,(R Z6230 u74 74)⟩,⟨(R Z825 u72 72),Z2477,Z3696,(R (R Z6858 u68 68) u104 104)⟩,⟨Z1242,Z2795,(R (R Z4815 u8 8) u72 72),(R (R Z7154 u44 44) u108 108)⟩,⟨(R u94 Z1547 94),(R u121 (R u91 Z3040 91) 121),(R Z5711 u36 36),Z7656⟩⟩,⟨⟨Z678,Z2214,Z3357,Z6482⟩,⟨(R u91 Z980 91),(R u82 Z2571 82),Z3823,(R (R Z6922 u70 70) u98 98)⟩,⟨(R u94 (R u82 Z1344 82) 94),(R Z2853 u103 103),(R (R (R Z4861 u8 8) u36 36) u72 72),(R (R (R (R Z7265 u44 44) u74 74) u104 104) u108 108)⟩,⟨(R u91 Z1591 91),(R u121 Z3136 121),(R Z5811 u56 56),(R (R (R Z7749 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u8 8) u36 36),Z7793,(R (R (R Z163 u2 2) u8 8) u36 36),(R (R (R Z163 u2 2) u8 8) u36 36)⟩,Z1657,Z3233,(R Z6054 u70 70)⟩,⟨Z757,Z2380,Z3524,(R Z6610 u104 104)⟩,⟨(R u21 Z1105 21),Z2649,(R (R Z4733 u8 8) u72 72),(R (R (R Z7018 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1400 27),(R u57 Z2929 57),Z5175,Z7390⟩⟩,⟨⟨⟨(R Z480 u2 2),(R (R Z7820 u44 44) u108 108),(R Z480 u2 2),(R Z480 u2 2)⟩,(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u103 103),Z3271,(R Z6138 u104 104)⟩,⟨Z776,Z2438,Z3615,(R (R (R (R Z6724 u44 44) u68 68) u70 70) u108 108)⟩,⟨Z1194,(R u101 Z2740 101),(R (R Z4792 u8 8) u72 72),(R (R (R Z7130 u44 44) u98 98) u108 108)⟩,⟨(R u21 Z1467 21),(R u121 Z2973 121),(R Z5454 u36 36),(R (R Z7470 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z643 u5 5) u45 45),(R (R Z2112 u73 73) u97 97),Z3307,(R Z6318 u104 104)⟩,⟨(R u21 (R u1 Z842 1) 21),(R (R Z2487 u104 104) u108 108),Z3756,(R (R (R Z6868 u44 44) u68 68) u108 108)⟩,⟨(R Z1250 u72 72),Z2802,(R (R Z4823 u8 8) u72 72),Z7162⟩,⟨(R u94 Z1551 94),(R Z3076 u44 44),Z5737,(R (R Z7667 u44 44) u108 108)⟩⟩,⟨⟨Z686,(R u101 Z2310 101),Z3375,(R Z6554 u98 98)⟩,⟨Z1006,(R u82 Z2582 82),Z3840,(R (R (R Z6939 u44 44) u70 70) u108 108)⟩,⟨(R u91 Z1379 91),(R Z2858 u103 103),(R (R (R Z4865 u8 8) u36 36) u72 72),(R (R Z7270 u74 74) u104 104)⟩,⟨(R u91 Z1598 91),Z3155,Z5851,(R (R (R Z7753 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R Z7800 u44 44) u104 104) u108 108),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z270 u2 2) u5 5) u8 8) u38 38)⟩,Z1799,Z3245,(R (R (R Z6074 u44 44) u70 70) u108 108)⟩,⟨Z761,Z2411,Z3547,(R Z6622 u104 104)⟩,⟨(R u94 Z1136 94),(R (R Z2670 u36 36) u56 56),(R (R Z4751 u8 8) u72 72),(R Z7022 u70 70)⟩,⟨(R u91 Z1421 91),(R u121 Z2938 121),Z5366,(R (R Z7445 u98 98) u104 104)⟩⟩,⟨⟨⟨(R u91 Z544 91),(R (R Z7824 u44 44) u108 108),(R u91 Z544 91),(R u91 Z544 91)⟩,(R u39 (R u37 Z1960 37) 39),Z3280,Z6154⟩,⟨Z796,Z2445,Z3633,(R Z6746 u68 68)⟩,⟨Z1203,(R (R (R Z2776 u38 38) u53 53) u56 56),(R (R Z4799 u8 8) u72 72),Z7141⟩,⟨(R Z1499 u85 85),(R u121 Z2980 121),(R Z5468 u36 36),Z7474⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),(R Z2140 u44 44),Z3316,Z6342⟩,⟨(R u82 (R u66 Z929 66) 82),(R (R Z2537 u81 81) u97 97),Z3784,(R (R Z6901 u70 70) u74 74)⟩,⟨(R u57 (R u27 Z1258 27) 57),Z2806,(R (R (R Z4834 u8 8) u56 56) u72 72),(R Z7182 u74 74)⟩,⟨(R u27 Z1560 27),Z3100,(R (R Z5770 u36 36) u56 56),(R (R Z7671 u44 44) u108 108)⟩⟩,⟨⟨(R u94 Z707 94),(R u101 Z2317 101),Z3382,(R Z6570 u104 104)⟩,⟨(R u82 Z1019 82),Z2616,Z3862,(R (R Z6992 u70 70) u98 98)⟩,⟨(R u91 Z1383 91),Z2890,(R (R Z4886 u8 8) u72 72),(R (R (R Z7276 u44 44) u74 74) u108 108)⟩,⟨(R Z1627 u30 30),(R Z3181 u30 30),(R Z5960 u68 68),(R (R (R Z7769 u44 44) u104 104) u108 108)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R Z7778 u44 44) u108 108),(R u1 Z10 1),(R u1 Z10 1)⟩,(R u94 Z1644 94),(R u94 Z3200 94),(R (R (R Z6002 u44 44) u68 68) u108 108)⟩,⟨Z729,(R (R Z2351 u38 38) u45 45),Z3446,Z6588⟩,⟨(R Z1040 u68 68),Z2630,Z3875,(R Z7008 u70 70)⟩,⟨(R u91 Z1390 91),Z2900,(R (R (R Z4899 u8 8) u56 56) u72 72),(R (R (R Z7355 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R Z7807 u104 104),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103),(R (R (R (R Z349 u67 67) u69 69) u72 72) u103 103)⟩,(R (R (R (R Z1866 u68 68) u98 98) u104 104) u108 108),Z3262,(R Z6102 u74 74)⟩,⟨Z768,(R Z2429 u103 103),Z3568,(R (R Z6644 u44 44) u108 108)⟩,⟨Z1173,Z2694,(R (R Z4761 u8 8) u72 72),(R (R (R Z7046 u44 44) u74 74) u108 108)⟩,⟨(R u91 Z1427 91),(R u121 Z2945 121),(R (R Z5378 u36 36) u56 56),Z7460⟩⟩,⟨⟨⟨Z579,(R (R Z7829 u44 44) u108 108),Z579,Z579⟩,(R u39 (R u37 Z1971 37) 39),Z3295,(R (R (R Z6206 u44 44) u74 74) u108 108)⟩,⟨Z819,Z2464,Z3690,(R (R Z6848 u68 68) u104 104)⟩,⟨Z1231,Z2792,(R (R Z4810 u8 8) u72 72),(R Z7151 u104 104)⟩,⟨(R u94 Z1539 94),(R u57 (R u27 Z3014 27) 57),Z5507,(R Z7652 u104 104)⟩⟩,⟨⟨Z673,Z2207,Z3341,(R (R Z6466 u44 44) u108 108)⟩,⟨(R u27 Z954 27),(R Z2563 u18 18),Z3811,(R (R Z6911 u70 70) u74 74)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z2841,(R (R Z4856 u8 8) u72 72),(R (R Z7251 u74 74) u98 98)⟩,⟨(R u91 Z1585 91),(R u57 Z3112 57),(R Z5778 u36 36),(R (R (R (R Z7741 u44 44) u98 98) u104 104) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z7783,(R u1 Z90 1),(R u1 Z90 1)⟩,(R u94 Z1648 94),(R u94 Z3204 94),(R Z6030 u70 70)⟩,⟨Z752,Z2376,Z3517,(R (R (R Z6603 u44 44) u104 104) u108 108)⟩,⟨Z1095,Z2644,Z3882,(R (R Z7015 u70 70) u104 104)⟩,⟨(R u27 Z1395 27),(R Z2909 u104 104),(R (R Z4903 u8 8) u72 72),(R (R Z7379 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u1 Z424 1),(R Z7817 u104 104),(R u1 Z424 1),(R u1 Z424 1)⟩,(R u101 Z1891 101),Z3267,(R Z6129 u98 98)⟩,⟨Z773,(R Z2434 u103 103),Z3589,(R (R Z6650 u44 44) u108 108)⟩,⟨Z1183,(R u101 Z2732 101),(R (R Z4768 u8 8) u72 72),(R (R Z7111 u44 44) u108 108)⟩,⟨Z1446,(R u57 Z2951 57),Z5415,(R Z7467 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z617 u68 68) u74 74) u108 108),Z7848,(R (R (R Z617 u68 68) u74 74) u108 108),(R (R (R Z617 u68 68) u74 74) u108 108)⟩,(R (R (R (R Z2037 u8 8) u36 36) u38 38) u56 56),Z3301,(R Z6262 u104 104)⟩,⟨(R Z827 u72 72),(R (R Z2482 u104 104) u108 108),Z3713,(R (R Z6859 u68 68) u104 104)⟩,⟨Z1245,Z2796,(R (R (R Z4816 u8 8) u36 36) u72 72),(R (R Z7155 u44 44) u108 108)⟩,⟨(R u94 Z1548 94),(R u121 (R u91 Z3041 91) 121),(R Z5734 u56 56),(R (R (R Z7660 u44 44) u104 104) u108 108)⟩⟩,⟨⟨Z680,(R Z2219 u108 108),Z3359,(R Z6536 u98 98)⟩,⟨(R (R Z985 u67 67) u81 81),(R u82 Z2574 82),Z3830,(R (R Z6924 u70 70) u104 104)⟩,⟨(R u94 (R u82 Z1351 82) 94),(R Z2855 u103 103),(R (R (R Z4862 u8 8) u36 36) u72 72),(R (R Z7266 u74 74) u104 104)⟩,⟨(R u91 Z1592 91),(R u121 Z3142 121),(R Z5847 u56 56),(R (R (R Z7750 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z7797 u44 44) u104 104) u108 108),(R (R (R Z164 u2 2) u8 8) u36 36),(R (R (R Z164 u2 2) u8 8) u36 36)⟩,(R (R (R (R Z1734 u2 2) u33 33) u36 36) u38 38),Z3234,(R (R Z6062 u70 70) u98 98)⟩,⟨Z758,Z2381,Z3540,(R Z6614 u104 104)⟩,⟨Z1111,Z2651,(R (R Z4736 u8 8) u72 72),(R (R (R Z7019 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1401 27),(R u121 Z2931 121),Z5177,Z7391⟩⟩,⟨⟨⟨(R Z481 u2 2),(R (R Z7821 u44 44) u108 108),(R Z481 u2 2),(R Z481 u2 2)⟩,(R u101 Z1939 101),Z3274,(R (R Z6142 u44 44) u108 108)⟩,⟨Z777,Z2439,Z3616,(R (R Z6740 u68 68) u104 104)⟩,⟨(R Z1195 u85 85),(R Z2748 u85 85),(R (R Z4796 u8 8) u72 72),(R Z7133 u98 98)⟩,⟨(R Z1470 u30 30),(R u121 Z2974 121),Z5461,(R (R Z7471 u44 44) u108 108)⟩⟩,⟨⟨Z647,Z2117,Z3311,(R (R Z6322 u44 44) u108 108)⟩,⟨(R u82 Z920 82),(R u57 Z2490 57),Z3763,(R (R Z6891 u70 70) u98 98)⟩,⟨(R Z1251 u72 72),Z2803,(R (R Z4824 u8 8) u72 72),Z7172⟩,⟨(R u94 Z1552 94),Z3093,Z5750,(R (R Z7668 u44 44) u108 108)⟩⟩,⟨⟨Z689,(R u101 Z2311 101),Z3376,(R Z6558 u98 98)⟩,⟨Z1008,(R u82 Z2585 82),Z3854,(R Z6940 u70 70)⟩,⟨(R u91 Z1380 91),Z2886,(R (R (R Z4866 u8 8) u36 36) u72 72),(R (R Z7271 u74 74) u104 104)⟩,⟨Z1606,Z3158,Z5852,(R Z7754 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z7801 u44 44) u104 104) u108 108),(R (R (R Z271 u5 5) u8 8) u38 38),(R (R (R Z271 u5 5) u8 8) u38 38)⟩,(R (R Z1812 u97 97) u103 103),Z3251,(R Z6078 u70 70)⟩,⟨Z763,Z2414,Z3550,(R Z6626 u104 104)⟩,⟨(R u94 (R u82 Z1139 82) 94),Z2674,(R (R Z4753 u8 8) u72 72),(R Z7026 u70 70)⟩,⟨(R u91 Z1422 91),(R u121 Z2940 121),Z5370,(R (R (R Z7446 u44 44) u98 98) u108 108)⟩⟩,⟨⟨⟨(R u91 Z548 91),(R (R Z7825 u44 44) u108 108),(R u91 Z548 91),(R u91 Z548 91)⟩,(R u39 (R u37 Z1961 37) 39),Z3283,Z6162⟩,⟨Z806,Z2449,Z3635,(R (R (R Z6756 u68 68) u74 74) u104 104)⟩,⟨Z1212,(R (R (R Z2777 u38 38) u53 53) u56 56),(R (R Z4802 u8 8) u72 72),Z7143⟩,⟨(R u94 Z1527 94),(R u121 Z2982 121),(R (R Z5469 u36 36) u56 56),Z7478⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),(R (R (R Z2165 u74 74) u98 98) u108 108),Z3317,Z6343⟩,⟨(R u82 (R Z931 u81 81) 82),Z2541,Z3786,(R (R Z6902 u70 70) u74 74)⟩,⟨(R u57 (R u27 Z1267 27) 57),Z2834,(R (R (R Z4839 u8 8) u36 36) u72 72),(R Z7187 u74 74)⟩,⟨(R u27 Z1565 27),(R Z3101 u108 108),(R Z5774 u36 36),(R (R Z7672 u44 44) u108 108)⟩⟩,⟨⟨(R u94 Z713 94),(R u101 Z2320 101),Z3415,(R Z6571 u104 104)⟩,⟨(R u82 Z1026 82),Z2618,Z3866,(R (R (R (R Z6994 u44 44) u70 70) u98 98) u108 108)⟩,⟨(R u91 Z1384 91),Z2892,(R (R Z4887 u8 8) u72 72),(R Z7278 u74 74)⟩,⟨(R Z1629 u30 30),(R u94 Z3193 94),(R (R Z5962 u68 68) u74 74),(R Z7772 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z7779 u44 44) u108 108),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u94 Z1645 94),Z3201,(R Z6006 u68 68)⟩,⟨Z732,(R (R Z2353 u38 38) u45 45),Z3508,Z6600⟩,⟨(R u21 Z1044 21),Z2632,Z3879,(R (R (R (R Z7009 u44 44) u70 70) u104 104) u108 108)⟩,⟨(R u91 Z1391 91),Z2903,(R (R (R Z4900 u8 8) u56 56) u72 72),(R (R (R Z7370 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),(R Z7808 u104 104),(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,(R (R (R Z1867 u68 68) u98 98) u104 104),Z3263,Z6106⟩,⟨Z770,(R Z2430 u103 103),Z3570,(R (R Z6645 u44 44) u108 108)⟩,⟨Z1180,Z2695,(R (R Z4762 u8 8) u72 72),(R (R Z7061 u44 44) u108 108)⟩,⟨(R u91 Z1428 91),(R u57 Z2947 57),(R Z5379 u36 36),(R (R (R Z7461 u44 44) u104 104) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z613 u68 68) u74 74) u108 108),(R (R Z7830 u44 44) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108),(R (R (R Z613 u68 68) u74 74) u108 108)⟩,(R u39 (R u37 Z1972 37) 39),Z3297,(R Z6214 u74 74)⟩,⟨Z822,Z2465,Z3691,(R (R (R (R Z6856 u44 44) u68 68) u104 104) u108 108)⟩,⟨Z1234,Z2793,(R (R Z4813 u8 8) u72 72),(R (R Z7152 u44 44) u108 108)⟩,⟨(R u94 Z1541 94),(R u121 (R u91 Z3029 91) 121),Z5508,(R (R Z7653 u44 44) u108 108)⟩⟩,⟨⟨Z675,Z2209,Z3352,(R (R Z6468 u44 44) u108 108)⟩,⟨(R u91 Z967 91),(R Z2565 u18 18),Z3813,(R (R Z6916 u70 70) u74 74)⟩,⟨Z1307,Z2845,(R (R Z4857 u8 8) u72 72),(R (R Z7257 u74 74) u104 104)⟩,⟨(R u91 Z1586 91),(R u57 Z3118 57),(R Z5780 u36 36),(R (R Z7742 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z7786,(R u1 Z91 1),(R u1 Z91 1)⟩,Z1649,Z3205,(R (R Z6034 u70 70) u74 74)⟩,⟨Z754,Z2378,Z3519,(R (R (R Z6604 u44 44) u104 104) u108 108)⟩,⟨(R u21 Z1098 21),Z2645,Z3883,(R (R (R Z7016 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1398 27),(R u57 Z2919 57),Z5099,(R (R Z7380 u44 44) u108 108)⟩⟩,⟨⟨⟨Z463,(R (R Z7818 u44 44) u108 108),Z463,Z463⟩,(R u101 Z1892 101),Z3268,(R Z6130 u98 98)⟩,⟨Z774,Z2435,Z3613,Z6666⟩,⟨Z1184,(R u101 Z2734 101),(R (R Z4770 u8 8) u72 72),(R Z7128 u98 98)⟩,⟨(R u21 Z1461 21),(R u57 Z2953 57),Z5417,(R (R Z7468 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z640 u5 5) u45 45),(R u121 Z2093 121),Z3303,Z6286⟩,⟨(R Z828 u72 72),(R (R Z2483 u104 104) u108 108),Z3743,(R (R (R Z6866 u44 44) u68 68) u108 108)⟩,⟨(R Z1248 u72 72),Z2800,(R (R Z4819 u8 8) u72 72),(R (R Z7156 u44 44) u108 108)⟩,⟨(R u94 Z1549 94),Z3074,Z5735,(R Z7661 u104 104)⟩⟩,⟨⟨Z682,(R u101 Z2304 101),Z3372,(R (R Z6538 u98 98) u104 104)⟩,⟨Z989,Z2578,Z3833,(R Z6926 u70 70)⟩,⟨(R u27 Z1377 27),(R Z2856 u103 103),(R (R (R Z4863 u8 8) u36 36) u72 72),(R (R Z7267 u74 74) u104 104)⟩,⟨(R u91 Z1596 91),(R u121 Z3143 121),(R Z5848 u56 56),(R (R (R Z7751 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z7798 u44 44) u104 104) u108 108),(R (R (R Z167 u2 2) u8 8) u36 36),(R (R (R Z167 u2 2) u8 8) u36 36)⟩,(R (R (R (R Z1735 u2 2) u33 33) u36 36) u38 38),Z3236,(R Z6068 u70 70)⟩,⟨Z759,Z2382,Z3545,(R Z6616 u104 104)⟩,⟨(R u94 (R u82 Z1132 82) 94),Z2656,(R (R (R Z4747 u8 8) u56 56) u72 72),(R (R (R Z7020 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1402 27),(R u121 Z2933 121),Z5191,Z7425⟩⟩,⟨⟨⟨Z512,(R (R Z7822 u44 44) u108 108),Z512,Z512⟩,(R (R (R Z1957 u70 70) u98 98) u104 104),Z3276,Z6146⟩,⟨Z787,Z2443,Z3619,(R (R (R Z6741 u44 44) u68 68) u108 108)⟩,⟨(R Z1196 u85 85),Z2753,(R (R Z4797 u8 8) u72 72),(R (R Z7138 u44 44) u108 108)⟩,⟨(R u94 Z1476 94),(R u121 Z2975 121),Z5462,(R (R Z7472 u44 44) u108 108)⟩⟩,⟨⟨Z648,Z2126,Z3312,Z6330⟩,⟨(R u82 Z924 82),(R u121 Z2516 121),Z3776,(R (R Z6893 u70 70) u104 104)⟩,⟨(R Z1252 u72 72),Z2804,(R (R Z4825 u8 8) u72 72),(R (R Z7178 u74 74) u98 98)⟩,⟨(R u27 Z1554 27),Z3096,Z5751,(R (R Z7669 u44 44) u108 108)⟩⟩,⟨⟨(R u94 Z700 94),(R u101 Z2313 101),Z3378,(R Z6562 u98 98)⟩,⟨(R Z1011 u18 18),(R Z2588 u98 98),Z3859,(R Z6973 u70 70)⟩,⟨(R u91 Z1381 91),Z2887,(R (R (R Z4867 u8 8) u36 36) u72 72),(R (R (R Z7274 u44 44) u74 74) u108 108)⟩,⟨Z1614,Z3172,(R (R Z5954 u68 68) u70 70),(R Z7758 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z7802 u44 44) u104 104) u108 108),(R (R (R Z272 u2 2) u5 5) u38 38),(R (R (R Z272 u2 2) u5 5) u38 38)⟩,(R (R (R Z1813 u67 67) u97 97) u103 103),Z3257,(R Z6090 u70 70)⟩,⟨Z764,Z2415,Z3563,(R (R Z6630 u44 44) u108 108)⟩,⟨Z1148,Z2676,(R (R Z4754 u8 8) u72 72),(R Z7029 u70 70)⟩,⟨(R u91 Z1424 91),(R u121 Z2941 121),Z5372,(R Z7447 u98 98)⟩⟩,⟨⟨⟨(R u91 Z557 91),(R (R Z7826 u44 44) u108 108),(R u91 Z557 91),(R u91 Z557 91)⟩,(R u39 (R u37 Z1962 37) 39),Z3291,Z6166⟩,⟨Z807,Z2450,Z3637,(R (R (R Z6822 u44 44) u68 68) u108 108)⟩,⟨(R (R Z1224 u8 8) u56 56),Z2781,(R (R (R Z4803 u8 8) u36 36) u72 72),Z7144⟩,⟨(R u94 Z1529 94),Z2998,(R Z5470 u36 36),Z7482⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),(R (R (R Z2167 u74 74) u98 98) u108 108),Z3322,(R Z6454 u98 98)⟩,⟨(R u27 Z938 27),Z2547,Z3789,(R (R (R Z6907 u70 70) u74 74) u98 98)⟩,⟨(R u57 (R u27 Z1269 27) 57),Z2836,(R (R (R Z4849 u8 8) u36 36) u72 72),(R Z7200 u74 74)⟩,⟨(R u27 Z1566 27),(R Z3102 u108 108),(R (R Z5775 u36 36) u56 56),Z7673⟩⟩,⟨⟨(R (R Z719 u70 70) u74 74),(R u101 Z2322 101),Z3417,(R Z6572 u104 104)⟩,⟨(R u82 Z1028 82),Z2621,Z3868,(R (R Z6995 u70 70) u98 98)⟩,⟨(R u91 Z1385 91),Z2894,(R (R Z4888 u8 8) u72 72),(R Z7282 u74 74)⟩,⟨Z1631,Z3195,(R Z5970 u68 68),(R Z7775 u104 104)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R Z7780 u44 44) u108 108),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33),(R (R (R (R u1 Z18 1) u2 2) u5 5) u33 33)⟩,(R u94 Z1646 94),(R u94 Z3202 94),(R Z6010 u68 68)⟩,⟨Z737,Z2366,Z3510,(R (R (R Z6601 u44 44) u104 104) u108 108)⟩,⟨(R (R u21 (R Z1065 u5 5) 21) u53 53),Z2639,Z3880,(R (R Z7010 u70 70) u104 104)⟩,⟨(R u91 Z1393 91),(R Z2906 u104 104),(R (R Z4901 u8 8) u72 72),(R (R Z7377 u44 44) u108 108)⟩⟩,⟨⟨⟨(R (R (R Z352 u67 67) u69 69) u103 103),(R Z7811 u104 104),(R (R (R Z352 u67 67) u69 69) u103 103),(R (R (R Z352 u67 67) u69 69) u103 103)⟩,(R (R (R Z1869 u68 68) u104 104) u108 108),Z3264,Z6110⟩,⟨Z771,(R Z2432 u103 103),Z3572,(R (R Z6646 u44 44) u108 108)⟩,⟨Z1181,Z2699,(R (R Z4766 u8 8) u72 72),Z7073⟩,⟨(R u91 Z1429 91),(R u57 Z2948 57),(R Z5386 u56 56),(R Z7462 u104 104)⟩⟩,⟨⟨⟨(R (R (R Z615 u68 68) u74 74) u108 108),(R (R Z7831 u44 44) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108),(R (R (R Z615 u68 68) u74 74) u108 108)⟩,(R u39 (R u37 Z1973 37) 39),Z3298,(R Z6222 u74 74)⟩,⟨(R Z824 u72 72),Z2471,Z3694,(R (R Z6857 u68 68) u104 104)⟩,⟨Z1236,Z2794,(R (R Z4814 u8 8) u72 72),(R (R Z7153 u44 44) u108 108)⟩,⟨(R u94 Z1546 94),(R u121 (R u91 Z3038 91) 121),(R Z5621 u56 56),Z7654⟩⟩,⟨⟨Z676,Z2211,Z3353,Z6478⟩,⟨(R u91 Z971 91),Z2568,Z3816,(R Z6917 u70 70)⟩,⟨(R (R Z1329 u18 18) u30 30),Z2850,(R (R Z4858 u8 8) u72 72),(R (R (R Z7258 u44 44) u74 74) u108 108)⟩,⟨(R u91 Z1590 91),(R u121 Z3132 121),(R (R Z5783 u36 36) u56 56),(R (R Z7747 u98 98) u104 104)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z7790,(R u1 Z92 1),(R u1 Z92 1)⟩,Z1652,Z3211,(R Z6038 u70 70)⟩,⟨Z755,Z2379,Z3521,(R Z6606 u104 104)⟩,⟨(R u21 Z1099 21),Z2647,Z3884,(R (R (R Z7017 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1399 27),(R u57 Z2923 57),(R Z5150 u36 36),(R (R Z7381 u44 44) u108 108)⟩⟩,⟨⟨⟨Z472,(R (R Z7819 u44 44) u108 108),Z472,Z472⟩,(R u101 Z1901 101),Z3270,(R Z6131 u98 98)⟩,⟨Z775,Z2437,Z3614,Z6670⟩,⟨Z1193,(R u101 Z2738 101),(R (R (R Z4789 u8 8) u36 36) u72 72),(R (R Z7129 u98 98) u104 104)⟩,⟨(R u21 Z1462 21),(R u57 Z2955 57),(R Z5444 u36 36),(R (R Z7469 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z642 u5 5) u45 45),(R u121 Z2102 121),Z3304,Z6290⟩,⟨(R Z829 u72 72),(R Z2485 u104 104),Z3746,(R (R (R Z6867 u44 44) u68 68) u108 108)⟩,⟨Z1249,Z2801,(R (R (R Z4822 u8 8) u56 56) u72 72),(R (R Z7157 u44 44) u108 108)⟩,⟨(R u94 Z1550 94),(R Z3075 u44 44),Z5736,(R Z7662 u104 104)⟩⟩,⟨⟨Z684,(R u101 Z2307 101),Z3373,(R (R (R Z6542 u44 44) u98 98) u108 108)⟩,⟨Z995,(R u82 Z2580 82),Z3835,(R Z6931 u70 70)⟩,⟨(R u91 Z1378 91),(R Z2857 u103 103),(R (R (R (R Z4864 u8 8) u36 36) u56 56) u72 72),(R (R Z7268 u74 74) u104 104)⟩,⟨(R u91 Z1597 91),(R u121 Z3144 121),Z5850,(R (R (R Z7752 u44 44) u98 98) u108 108)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R Z7799 u44 44) u104 104) u108 108),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38),(R (R (R (R Z269 u2 2) u5 5) u8 8) u38 38)⟩,(R (R (R Z1737 u2 2) u33 33) u38 38),Z3239,(R (R Z6070 u70 70) u104 104)⟩,⟨Z760,Z2392,Z3546,(R Z6618 u104 104)⟩,⟨(R u82 Z1134 82),Z2662,(R (R Z4750 u8 8) u72 72),(R (R (R Z7021 u44 44) u70 70) u108 108)⟩,⟨(R u27 Z1403 27),(R u121 Z2934 121),(R Z5317 u36 36),(R (R Z7427 u44 44) u108 108)⟩⟩,⟨⟨⟨(R u27 Z518 27),(R (R Z7823 u44 44) u108 108),(R u27 Z518 27),(R u27 Z518 27)⟩,(R u39 (R u37 Z1959 37) 39),Z3277,Z6150⟩,⟨Z793,Z2444,Z3620,(R Z6743 u68 68)⟩,⟨Z1201,Z2771,(R (R Z4798 u8 8) u72 72),Z7140⟩,⟨(R u94 Z1483 94),(R u121 Z2976 121),Z5463,(R (R Z7473 u44 44) u108 108)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z2135,Z3314,Z6341⟩,⟨(R u82 (R u66 Z925 66) 82),(R u121 Z2525 121),Z3780,(R (R (R Z6894 u44 44) u70 70) u108 108)⟩,⟨(R Z1253 u72 72),Z2805,(R (R (R Z4828 u8 8) u36 36) u72 72),(R (R Z7180 u74 74) u104 104)⟩,⟨(R u27 Z1558 27),(R Z3099 u108 108),Z5752,(R (R Z7670 u44 44) u108 108)⟩⟩,⟨⟨Z701,(R u101 Z2316 101),Z3380,(R Z6569 u104 104)⟩,⟨(R u82 Z1016 82),Z2594,Z3861,(R (R (R Z6975 u44 44) u70 70) u108 108)⟩,⟨(R u91 Z1382 91),Z2889,(R (R (R Z4885 u8 8) u56 56) u72 72),(R (R (R Z7275 u44 44) u74 74) u108 108)⟩,⟨Z1626,(R Z3180 u30 30),(R Z5958 u68 68),(R Z7762 u98 98)⟩⟩⟩,⟨⟨⟨⟨(R (R Z321 u5 5) u8 8),(R Z7803 u104 104),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,(R (R (R Z1814 u67 67) u97 97) u103 103),Z3259,(R Z6094 u70 70)⟩,⟨Z765,Z2421,Z3564,(R (R Z6638 u44 44) u108 108)⟩,⟨(R u21 Z1151 21),Z2690,(R (R Z4756 u8 8) u72 72),(R Z7030 u70 70)⟩,⟨(R u91 Z1425 91),(R u121 Z2943 121),(R Z5376 u36 36),(R Z7453 u104 104)⟩⟩,⟨⟨⟨(R (R Z560 u67 67) u73 73),(R (R Z7827 u44 44) u108 108),(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u39 (R u37 Z1969 37) 39),Z3293,(R (R Z6202 u74 74) u104 104)⟩,⟨Z813,Z2451,Z3639,(R (R (R Z6840 u68 68) u98 98) u104 104)⟩,⟨(R (R Z1225 u8 8) u56 56),Z2790,(R (R Z4806 u8 8) u72 72),(R (R (R Z7145 u44 44) u104 104) u108 108)⟩,⟨(R u94 Z1532 94),(R u57 (R u27 Z3003 27) 57),(R Z5472 u36 36),(R (R Z7644 u98 98) u104 104)⟩⟩,⟨⟨Z671,(R (R Z2168 u74 74) u98 98),Z3326,Z6460⟩,⟨(R u27 Z941 27),Z2553,Z3799,(R (R (R Z6909 u70 70) u74 74) u104 104)⟩,⟨(R u57 (R u27 Z1270 27) 57),Z2837,(R (R Z4852 u8 8) u72 72),(R (R Z7230 u74 74) u104 104)⟩,⟨(R u27 Z1571 27),(R Z3103 u108 108),(R Z5776 u36 36),(R (R (R Z7734 u44 44) u98 98) u108 108)⟩⟩,⟨⟨Z724,Z2325,Z3441,(R (R Z6574 u44 44) u108 108)⟩,⟨(R u82 Z1030 82),Z2626,Z3873,(R (R (R Z7002 u44 44) u70 70) u108 108)⟩,⟨(R u91 Z1387 91),Z2896,(R (R (R Z4894 u8 8) u56 56) u72 72),(R Z7286 u74 74)⟩,⟨(R u94 Z1635 94),Z3198,(R (R Z5990 u68 68) u98 98),(R (R Z7776 u44 44) u108 108)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p13192 ok13192)
