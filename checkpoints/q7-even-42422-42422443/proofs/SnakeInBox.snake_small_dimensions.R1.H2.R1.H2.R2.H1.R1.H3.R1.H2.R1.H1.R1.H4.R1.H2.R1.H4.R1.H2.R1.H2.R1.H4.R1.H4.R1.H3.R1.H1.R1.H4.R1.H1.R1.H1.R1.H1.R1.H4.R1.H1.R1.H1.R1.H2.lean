import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28927 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3252619) (lf 57349) (lf 57349)) (node (lf 7449468943) (lf 417818) (lf 7449468943) (lf 7449468943)) (node (lf 134704470204565) (lf 936856480001851418) (lf 134704470204565) (lf 134704470204565)) (lf 2023669)) (node (node (lf 945853788350218387) (lf 1144021519816441908) (lf 945853788350218387) (lf 945853788350218387)) (node (lf 1368215) (lf 96766553096206) (lf 1368215) (lf 1368215)) (node (lf 123709890928797) (lf 9445615761434799013924) (lf 123709890928797) (lf 123709890928797)) (lf 17114816699)) (node (node (lf 14832378013) (lf 7379508363183486566428) (lf 14832378013) (lf 14832378013)) (node (lf 12819226783) (lf 140749300564016) (lf 12819226783) (lf 12819226783)) (node (lf 106993846205060452603936802) (lf 9445777922907221852254) (lf 106993846205060452603936802) (lf 106993846205060452603936802)) (lf 1157564758855778496)) (node (node (lf 6641602578041397330052) (lf 9371954890327439704108) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 15638012103) (lf 8781532962685419290638) (lf 15638012103) (lf 15638012103)) (lf 57731273269289) (lf 3227973))) (node (node (node (lf 1597575) (lf 878288798956634136) (lf 1597575) (lf 1597575)) (node (lf 3288719405) (lf 16577511494) (lf 3288719405) (lf 3288719405)) (node (lf 14430150809) (lf 7674584212968361459744) (lf 14430150809) (lf 14430150809)) (lf 8121131093)) (node (node (lf 7822122132367603810436) (lf 1135014321366990912) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12416622761) (lf 114359142055956) (lf 12416622761) (lf 12416622761)) (node (lf 105785658228184424395685918) (lf 7674737344151785357360) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 1153060609606975724)) (node (node (lf 855771900802154638) (lf 6862963501421172195358) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 869299194036617376) (lf 120960238452816) (lf 869299194036617376) (lf 869299194036617376)) (lf 64328208785445) (lf 3195157)) (node (node (lf 1384489) (lf 139650057355316) (lf 1384489) (lf 1384489)) (node (lf 15705260226) (lf 7674566191972782178324) (lf 15705260226) (lf 15705260226)) (lf 1117020816129425576) (lf 3260753))) (node (node (node (lf 2617368583) (lf 878304192522305566) (lf 2617368583) (lf 2617368583)) (node (lf 417827) (lf 16577839214) (lf 417827) (lf 417827)) (node (lf 1117015867253227672) (lf 8191237162221244547104) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 1040503)) (node (node (lf 7895918115861830975622) (lf 1135030264486920288) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16778748082) (lf 15838576666) (lf 16778748082) (lf 16778748082)) (node (lf 53332690051105) (lf 8707800059272789360708) (lf 53332690051105) (lf 53332690051105)) (lf 140203773386943)) (node (node (lf 106113677910173) (lf 9298185920734395400222) (lf 106113677910173) (lf 106113677910173)) (node (lf 11953940565910847266882) (lf 130857453863016) (lf 11953940565910847266882) (lf 11953940565910847266882)) (lf 134706081079493) (lf 3178789)) (node (node (lf 828759099802173604) (lf 136352327729216) (lf 828759099802173604) (lf 828759099802173604)) (node (lf 15034097864) (lf 7674728321559367811092) (lf 15034097864) (lf 15034097864)) (lf 59930565189677) (lf 3277151))) (node (node (node (lf 5301854223) (lf 900827139535339566) (lf 5301854223) (lf 5301854223)) (node (lf 466983) (lf 1071964475467087940) (lf 466983) (lf 466983)) (node (lf 1126021967399051474) (lf 8191345248612301635616) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 17249018089)) (node (node (lf 10404368998033204142098) (lf 123155503644696) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 8389042205) (lf 108862657576996) (lf 8389042205) (lf 8389042205)) (node (lf 15101321377) (lf 9445795924111591833670) (lf 15101321377) (lf 15101321377)) (lf 70926620958785)) (node (node (lf 1017911383462019235) (lf 136350717116456) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 127008023060679) (lf 6493974567954688507918) (lf 127008023060679) (lf 127008023060679)) (lf 131407277777095) (lf 3473717)) (node (node (lf 7315234853) (lf 139653010145376) (lf 7315234853) (lf 7315234853)) (node (lf 51132995510293) (lf 8781650059574266019860) (lf 51132995510293) (lf 51132995510293)) (lf 69826438291503) (lf 3244397)))) (node (node (node (node (lf 286727) (lf 3449251) (lf 286727) (lf 286727)) (node (lf 131404458762415) (lf 10737836064) (lf 131404458762415) (lf 131404458762415)) (node (lf 12618104419007622332438) (lf 936857579513495578) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 2007219)) (node (node (lf 83417800140907063963435012) (lf 1008913531397734458) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1515577) (lf 120955809267726) (lf 1515577) (lf 1515577)) (node (lf 1008927827197329564) (lf 8707800041680603316260) (lf 1008927827197329564) (lf 1008927827197329564)) (lf 2072701)) (node (node (lf 18144022454287) (lf 102265050841116) (lf 18144022454287) (lf 18144022454287)) (node (lf 4362477601) (lf 122058944790596) (lf 4362477601) (lf 4362477601)) (lf 15504007331) (lf 3293443)) (node (node (lf 8412526040113556504708) (lf 8486511175887282241582) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15638077641) (lf 8191291195521168441358) (lf 15638077641) (lf 15638077641)) (lf 13282196222757368004680) (lf 3211591))) (node (node (node (lf 1089541) (lf 900827138058944536) (lf 1089541) (lf 1089541)) (node (lf 4362477609) (lf 16577593424) (lf 4362477609) (lf 4362477609)) (node (lf 16711868569) (lf 8781388857392947822624) (lf 16711868569) (lf 16711868569)) (lf 7852433461)) (node (node (lf 7822230220957885309060) (lf 13423370312) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12953526425) (lf 129752305074196) (lf 12953526425) (lf 12953526425)) (node (lf 140202833862815) (lf 8560226095687728234544) (lf 140202833862815) (lf 140202833862815)) (lf 1153060609204256988)) (node (node (lf 8191210140627843072142) (lf 8264979101420431556638) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 9445602264933327044768) (lf 130855843250256) (lf 9445602264933327044768) (lf 9445602264933327044768)) (lf 130307766132963) (lf 3326229)) (node (node (lf 89464347826477860678582308) (lf 9298059835337991585850) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465167) (lf 8781370836397368541204) (lf 5436465167) (lf 5436465167)) (lf 1925227) (lf 3408215))) (node (node (node (lf 11208351879) (lf 878307491728326696) (lf 11208351879) (lf 11208351879)) (node (lf 1466515) (lf 1071955127135223822) (lf 1466515) (lf 1466515)) (node (lf 1794139) (lf 9445615759235775758368) (lf 1794139) (lf 1794139)) (lf 2089207)) (node (node (lf 1261038683667218452) (lf 1144039658134208579) (lf 1261038683667218452) (lf 1261038683667218452)) (node (lf 4362559517) (lf 96767761055776) (lf 4362559517) (lf 4362559517)) (node (lf 70925010313297) (lf 8781650085962545086532) (lf 70925010313297) (lf 70925010313297)) (lf 9445881518900173848766)) (node (node (lf 106113677893785) (lf 6862963506918730334248) (lf 106113677893785) (lf 106113677893785)) (node (lf 125908377215173) (lf 140753461313646) (lf 125908377215173) (lf 125908377215173)) (lf 9003074085041039229124) (lf 3326245)) (node (node (lf 1044936280432255142) (lf 9298185943824139583560) (lf 1044936280432255142) (lf 1044936280432255142)) (node (lf 5839167571) (lf 7674737328758622568468) (lf 5839167571) (lf 5839167571)) (lf 1639370194860933164) (lf 3440993))) (node (node (node (lf 11678113926) (lf 1116999921649516590) (lf 11678113926) (lf 11678113926)) (node (lf 93696104730989123072213014) (lf 1062958375723958342) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 68725987057749) (lf 8707863089876363362336) (lf 68725987057749) (lf 68725987057749)) (lf 9445854497302812360888)) (node (node (lf 18143888236565) (lf 6641539521041959993372) (lf 18143888236565) (lf 18143888236565)) (node (lf 11658900736126092673052) (lf 127554355527716) (lf 11658900736126092673052) (lf 11658900736126092673052)) (node (lf 15101305041) (lf 9445723872015111913552) (lf 15101305041) (lf 15101305041)) (lf 141304359002337)) (node (node (lf 88253503491431971867082756) (lf 7084360466799689891884) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8486466154191170060422) (lf 7305649321597894688782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 131407143297191) (lf 3178813)) (node (node (lf 7315267629) (lf 138553766936676) (lf 7315267629) (lf 7315267629)) (node (lf 14295916741) (lf 9445795896623801139220) (lf 14295916741) (lf 14295916741)) (lf 13503584176538181550126) (lf 3162479)))) (node (node (node (node (lf 548899) (lf 3187075) (lf 548899) (lf 548899)) (node (lf 855780697969049742) (lf 11006271524) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14967038151) (lf 1062963868517138458) (lf 14967038151) (lf 14967038151)) (lf 2056403)) (node (node (lf 83418980840616371656237060) (lf 1144021520219095098) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 8120639541) (lf 130851414065166) (lf 8120639541) (lf 8120639541)) (node (lf 1826911) (lf 8707863092075386617892) (lf 1826911) (lf 1826911)) (lf 8389501021)) (node (node (lf 52228882915343) (lf 116558702215196) (lf 52228882915343) (lf 52228882915343)) (node (lf 96718788228421268019740704) (lf 140750642741316) (lf 96718788228421268019740704) (lf 96718788228421268019740704)) (lf 57731139264581) (lf 3547567)) (node (node (lf 2751782919) (lf 7822257255745224917044) (lf 2751782919) (lf 2751782919)) (node (lf 876623) (lf 9445669792535699652622) (lf 876623) (lf 876623)) (lf 128108608659625) (lf 3195211))) (node (node (node (lf 1220741) (lf 1035935126880305176) (lf 1220741) (lf 1220741)) (node (lf 106114751783081) (lf 16577691740) (lf 106114751783081) (lf 106114751783081)) (node (lf 14295834777) (lf 8117360113933724549152) (lf 14295834777) (lf 14295834777)) (lf 16712114357)) (node (node (lf 5838675991) (lf 14228676692) (lf 5838675991) (lf 5838675991)) (node (lf 16711622809) (lf 11006148634) (lf 16711622809) (lf 16711622809)) (node (lf 1144037465621479638) (lf 8560280138883256778800) (lf 1144037465621479638) (lf 1144037465621479638)) (lf 115457138711704186634616894)) (node (node (lf 35736342749209) (lf 105563719991326) (lf 35736342749209) (lf 35736342749209)) (node (lf 581699) (lf 129757136912476) (lf 581699) (lf 581699)) (lf 130307497681061) (lf 3490073)) (node (node (lf 10920940896786848227364) (lf 138550948364346) (lf 10920940896786848227364) (lf 10920940896786848227364)) (node (lf 7449862223) (lf 7674584206371291693076) (lf 7449862223) (lf 7449862223)) (lf 909419) (lf 3178845))) (node (node (node (lf 891803995751956615) (lf 1008913530189774888) (lf 891803995751956615) (lf 891803995751956615)) (node (lf 93091568007182266614972436) (lf 891811143516471332) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 6107586587) (lf 8781541979780278698016) (lf 6107586587) (lf 6107586587)) (lf 13872528070710259515496)) (node (node (lf 10268893333) (lf 16913031292) (lf 10268893333) (lf 10268893333)) (node (lf 8389091381) (lf 120957017227296) (lf 8389091381) (lf 8389091381)) (node (lf 12987084341976450695248) (lf 9445795923012080205892) (lf 12987084341976450695248) (lf 12987084341976450695248)) (lf 70927023841377)) (node (node (lf 8265006124671624773784) (lf 95668786282536) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 8412670170696942895236) (lf 7674512145478718750734) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 9003074083391570215076) (lf 3162411)) (node (node (lf 1342130966160048162) (lf 139651399532616) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 14698586323) (lf 8191291198819703324692) (lf 14698586323) (lf 14698586323)) (lf 139104127639781) (lf 3424613))) (node (node (node (lf 5436088335) (lf 878307492533633076) (lf 5436088335) (lf 5436088335)) (node (lf 1515671) (lf 1044949474772582480) (lf 1515671) (lf 1515671)) (node (lf 12839492372788973043740) (lf 9445795903220870905888) (lf 12839492372788973043740) (lf 12839492372788973043740)) (lf 8523833403)) (node (node (lf 51129237069845) (lf 7084306414808068325404) (lf 51129237069845) (lf 51129237069845)) (node (lf 8523341871) (lf 107763951239216) (lf 8523341871) (lf 8523341871)) (node (lf 123709890896033) (lf 9445732879214366670928) (lf 123709890896033) (lf 123709890896033)) (lf 141304224751841)) (node (node (lf 88255274414894044227608580) (lf 7084387488397454164012) (lf 88255274414894044227608580) (lf 88255274414894044227608580)) (node (lf 57729259987013) (lf 7674638246268285353998) (lf 57729259987013) (lf 57729259987013)) (lf 9076870068535266164902) (lf 3326269)) (node (node (lf 15906250925) (lf 139654620758136) (lf 15906250925) (lf 15906250925)) (node (lf 14832804037) (lf 792723697592205338) (lf 14832804037) (lf 14832804037)) (lf 140203773452463) (lf 3285391)))) (node (node (node (node (lf 1335429) (lf 3383707) (lf 1335429) (lf 1335429)) (node (lf 8781505959783715618958) (lf 12013928496) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 9076798001593970114710) (lf 1071978764487606298) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 1728691)) (node (node (lf 99516071190661) (lf 1008913531800387648) (lf 99516071190661) (lf 99516071190661)) (node (lf 3825541145) (lf 90169885884436) (lf 3825541145) (lf 3825541145)) (node (lf 69825364451415) (lf 7674728336952530599984) (lf 69825364451415) (lf 69825364451415)) (lf 141304224719085)) (node (node (lf 122606352326799) (lf 139648446742556) (lf 122606352326799) (lf 122606352326799)) (node (lf 106115288670369) (lf 127556637229126) (lf 106115288670369) (lf 106115288670369)) (lf 59930430971941) (lf 3260687)) (node (node (lf 15503532199) (lf 7896071253637961613364) (lf 15503532199) (lf 15503532199)) (node (lf 1486246157188972610) (lf 999880487445151764) (lf 1486246157188972610) (lf 1486246157188972610)) (lf 136904835899561) (lf 3342667))) (node (node (node (lf 13221666949) (lf 1144021517937393688) (lf 13221666949) (lf 13221666949)) (node (lf 105564995961000) (lf 16577790056) (lf 105564995961000) (lf 105564995961000)) (node (lf 16711950489) (lf 8781442900588476366880) (lf 16711950489) (lf 16711950489)) (lf 16443547861)) (node (node (lf 10671546515) (lf 1026943873429831776) (lf 10671546515) (lf 10671546515)) (node (lf 8254873627) (lf 13959299098) (lf 8254873627) (lf 8254873627)) (node (lf 1144036915530088606) (lf 9445624786226239815748) (lf 1144036915530088606) (lf 1144036915530088606)) (lf 141304358887647)) (node (node (lf 6509830173) (lf 9150593953745941037086) (lf 6509830173) (lf 6509830173)) (node (lf 1728707) (lf 129757271130206) (lf 1728707) (lf 1728707)) (lf 130307766132901) (lf 3244315)) (node (node (lf 101716705222821) (lf 9150593972437638709312) (lf 101716705222821) (lf 101716705222821)) (node (lf 53331750412361) (lf 7674638249566820237332) (lf 53331750412361) (lf 53331750412361)) (lf 16040943843) (lf 3293533))) (node (node (node (lf 1409156) (lf 1144021519011135528) (lf 1409156) (lf 1409156)) (node (lf 828761849185206420) (lf 936856486645727300) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 14832853203) (lf 8560226086891635212320) (lf 14832853203) (lf 14832853203)) (lf 13872528070710259417144)) (node (node (lf 12416393365) (lf 1144050657881211000) (lf 12416393365) (lf 12416393365)) (node (lf 8389140533) (lf 130852622024736) (lf 8389140533) (lf 8389140533)) (node (lf 141302345490653) (lf 9445723866517553774662) (lf 141302345490653) (lf 141302345490653)) (lf 70927023611969)) (node (node (lf 319523) (lf 109962437656616) (lf 319523) (lf 319523)) (node (lf 56629748359175) (lf 792711602964217870) (lf 56629748359175) (lf 56629748359175)) (lf 61029808365639) (lf 3309867)) (node (node (lf 3288703013) (lf 125359358771296) (lf 3288703013) (lf 3288703013)) (node (lf 14698569875) (lf 9445669795834234535956) (lf 14698569875) (lf 14698569875)) (lf 138554371817644) (lf 3424615))) (node (node (node (lf 1204243) (lf 1035935128759353396) (lf 1204243) (lf 1204243)) (node (lf 1466519) (lf 81373390077966) (lf 1466519) (lf 1466519)) (node (lf 123709890977949) (lf 8117360116132747804708) (lf 123709890977949) (lf 123709890977949)) (lf 16980599003)) (node (node (lf 6241394717) (lf 9297915703657241051164) (lf 6241394717) (lf 6241394717)) (node (lf 17114341567) (lf 122057602613296) (lf 17114341567) (lf 17114341567)) (node (lf 17248821409) (lf 8781650099156684619868) (lf 17248821409) (lf 17248821409)) (lf 1157564759124410592)) (node (node (lf 95119098552453) (lf 105564659515436) (lf 95119098552453) (lf 95119098552453)) (node (lf 13490512069) (lf 8707655914397899292686) (lf 13490512069) (lf 13490512069)) (lf 57731273498697) (lf 3522881)) (node (node (lf 3288719375) (lf 9932529684) (lf 3288719375) (lf 3288719375)) (node (lf 14295802005) (lf 936845484885409818) (lf 14295802005) (lf 14295802005)) (lf 139654017630382) (lf 3359091))))) (node (node (node (node (node (lf 155653) (lf 3375481) (lf 155653) (lf 155653)) (node (lf 97318524477583) (lf 1466394) (lf 97318524477583) (lf 97318524477583)) (node (lf 9003002017000365523092) (lf 990899676335603738) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 2056437)) (node (node (lf 1220629) (lf 878307492936286266) (lf 1220629) (lf 1220629)) (node (lf 2023591) (lf 107761669537806) (lf 2023591) (lf 2023591)) (node (lf 139103322218653) (lf 8707755005684329529380) (lf 139103322218653) (lf 139103322218653)) (lf 16846250171)) (node (node (lf 14832345237) (lf 98966515908636) (lf 14832345237) (lf 14832345237)) (node (lf 17114325167) (lf 108864805060676) (lf 17114325167) (lf 17114325167)) (node (lf 15504023779) (lf 9445795937305731367006) (lf 15504023779) (lf 15504023779)) (lf 1157563659344150720)) (node (node (lf 8412526040113757855906) (lf 138550008840236) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 14027399365) (lf 8117459183229922230286) (lf 14027399365) (lf 14027399365)) (lf 66527500738633) (lf 3260741))) (node (node (node (lf 1597587) (lf 878294296514854936) (lf 1597587) (lf 1597587)) (node (lf 3288719401) (lf 13959299123) (lf 3288719401) (lf 3288719401)) (node (lf 15101255881) (lf 8191093047033168429088) (lf 15101255881) (lf 15101255881)) (lf 8121131061)) (node (node (lf 7822230220957885309074) (lf 1144021520621748288) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 12416622745) (lf 120956211920916) (lf 12416622745) (lf 12416622745)) (node (lf 140202833862875) (lf 8117459201921619902512) (lf 140202833862875) (lf 140202833862875)) (lf 1153060609606975708)) (node (node (lf 999887088878010510) (lf 9371720695450234617886) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1153027620231119024) (lf 122059750096976) (lf 1153027620231119024) (lf 1153027620231119024)) (lf 107598678076773038304280612) (lf 3227925)) (node (node (lf 57727112241189) (lf 105565599039546) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436465223) (lf 8191075026037589147668) (lf 5436465223) (lf 5436465223)) (lf 1049465172316979368) (lf 3293521))) (node (node (node (lf 4764852231) (lf 878307491057238046) (lf 4764852231) (lf 4764852231)) (node (lf 1482931) (lf 891811142040076302) (lf 1482931) (lf 1482931)) (node (lf 1117010369560772760) (lf 8560172043696106668064) (lf 1117010369560772760) (lf 1117010369560772760)) (lf 974951)) (node (node (lf 1253401) (lf 1144037463741677664) (lf 1253401) (lf 1253401)) (node (lf 137451705688242) (lf 15972810778) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010329681) (lf 8191345268403510935620) (lf 70925010329681) (lf 70925010329681)) (lf 9445881521099734106334)) (node (node (lf 123705863954589) (lf 139648580960286) (lf 123705863954589) (lf 123705863954589)) (node (lf 11953868501719538221060) (lf 140753058660456) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 134706081079461) (lf 3195173)) (node (node (lf 8560118009301034123428) (lf 138551351017536) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1712328) (lf 8191237155624174780436) (lf 1712328) (lf 1712328)) (lf 68726792478765) (lf 3293535))) (node (node (node (lf 5301985295) (lf 1008913530592428078) (lf 5301985295) (lf 5301985295)) (node (lf 466967) (lf 1112519962998456388) (lf 466967) (lf 466967)) (node (lf 1810525) (lf 8707854082677108604960) (lf 1810525) (lf 1810525)) (lf 141303956185273)) (node (node (lf 10404369013426501156891) (lf 125354526933016) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11658630516849915559964) (lf 114360215797796) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 141302345490641) (lf 8191345275000580702288) (lf 141302345490641) (lf 141302345490641)) (lf 14167680482238421270592)) (node (node (lf 1351717) (lf 138549740404776) (lf 1351717) (lf 1351717)) (node (lf 1035945575462789314) (lf 7674566188674247294990) (lf 1035945575462789314) (lf 1035945575462789314)) (lf 131407277777063) (lf 3522869)) (node (node (lf 892973) (lf 9372081019704308629600) (lf 892973) (lf 892973)) (node (lf 64327135043605) (lf 9445732846229017837588) (lf 64327135043605) (lf 64327135043605)) (lf 13503584176538450182222) (lf 3260781)))) (node (node (node (node (lf 548871) (lf 3473785) (lf 548871) (lf 548871)) (node (lf 131403519221903) (lf 12013797408) (lf 131403519221903) (lf 131403519221903)) (node (lf 12618104422856248573974) (lf 999907975236206618) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 2023651)) (node (node (lf 83418980732527781374738436) (lf 13087752250) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 4362543157) (lf 122055320911886) (lf 4362543157) (lf 4362543157)) (node (lf 1135030266232520860) (lf 8781587017975575740452) (lf 1135030266232520860) (lf 1135030266232520860)) (lf 70926889492573)) (node (node (lf 52229017165851) (lf 105563585773596) (lf 52229017165851) (lf 52229017165851)) (node (lf 8657575985) (lf 127556503011396) (lf 8657575985) (lf 8657575985)) (lf 15772442787) (lf 3318163)) (node (node (lf 8412526040113757855876) (lf 139649654702126) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 1044949476249747652) (lf 8560226076996030562318) (lf 1044949476249747652) (lf 1044949476249747652)) (lf 13282128667113555558440) (lf 3227975))) (node (node (node (lf 2483200005) (lf 963877532842246168) (lf 2483200005) (lf 2483200005)) (node (lf 11215908654132681343016) (lf 14764703795) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 15101239497) (lf 9445471644047699640352) (lf 15101239497) (lf 15101239497)) (lf 16980582645)) (node (node (lf 1237015) (lf 1135017070347386952) (lf 1237015) (lf 1237015)) (node (lf 16711688377) (lf 130851816718356) (lf 16711688377) (lf 16711688377)) (node (lf 140202699612375) (lf 8707800048277673082928) (lf 140202699612375) (lf 140202699612375)) (lf 2089087)) (node (node (lf 999903581552427150) (lf 9371783745845017919518) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 1153027619828400288) (lf 140751448047696) (lf 1153027619828400288) (lf 1153027619828400288)) (lf 128108474425541) (lf 3375385)) (node (node (lf 10920940892388331929636) (lf 123157785346106) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 6375989319) (lf 9445453623052120358932) (lf 6375989319) (lf 6375989319)) (lf 7449976939) (lf 3424599))) (node (node (node (lf 13355835527) (lf 900827139132686376) (lf 13355835527) (lf 13355835527)) (node (lf 1482805) (lf 891811142442729492) (lf 1482805) (lf 1482805)) (node (lf 6376104027) (lf 7674737335355692335136) (lf 6376104027) (lf 6376104027)) (lf 2023655)) (node (node (lf 1261038684137005078) (lf 15436636262) (lf 1261038684137005078) (lf 1261038684137005078)) (node (lf 8389140539) (lf 107762877497376) (lf 8389140539) (lf 8389140539)) (node (lf 53332555735073) (lf 9445732872617296904260) (lf 53332555735073) (lf 53332555735073)) (lf 9408965512754617893054)) (node (node (lf 123708011454621) (lf 94569274638376) (lf 123708011454621) (lf 123708011454621)) (node (lf 1026937276696404162) (lf 666610811921399822) (lf 1026937276696404162) (lf 1026937276696404162)) (lf 9003074085041039229092) (lf 3375401)) (node (node (lf 1044936280432255140) (lf 126457259802696) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 6107603027) (lf 8191246162823429537812) (lf 6107603027) (lf 6107603027)) (lf 1639378441399517228) (lf 3514795))) (node (node (node (lf 11678236815) (lf 1135014320159031342) (lf 11678236815) (lf 11678236815)) (node (lf 1515699) (lf 1112518863621029958) (lf 1515699) (lf 1515699)) (node (lf 12839492374438441861204) (lf 8781650066171335786528) (lf 12839492374438441861204) (lf 12839492374438441861204)) (lf 2056315)) (node (node (lf 2214830107) (lf 9371657643955939688476) (lf 2214830107) (lf 2214830107)) (node (lf 4362592315) (lf 129753378816036) (lf 4362592315) (lf 4362592315)) (node (lf 17248821469) (lf 8560289163674697580624) (lf 17248821469) (lf 17248821469)) (lf 141304359002305)) (node (node (lf 88255274414894044227608610) (lf 7379508371979579588652) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 1035945575395639430) (lf 7674584203072756809742) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 9076870068535266394310) (lf 3244349)) (node (node (lf 7315234853) (lf 9298276031209849946212) (lf 7315234853) (lf 7315234853)) (node (lf 14295916693) (lf 882793492458504218) (lf 14295916693) (lf 14295916693)) (lf 140203773485287) (lf 3211631)))) (node (node (node (node (lf 9518817198302440767492) (lf 3219847) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 1071961176731410598) (lf 12013830180) (lf 1071961176731410598) (lf 1071961176731410598)) (node (lf 14967038103) (lf 1071971067906097178) (lf 14967038103) (lf 14967038103)) (lf 2056371)) (node (node (lf 117108525670547) (lf 900827140743299136) (lf 117108525670547) (lf 117108525670547)) (node (lf 4362543145) (lf 140747018862606) (lf 4362543145) (lf 4362543145)) (node (lf 69825498701915) (lf 8781650068370359042084) (lf 69825498701915) (lf 69825498701915)) (lf 141304224768237)) (node (node (lf 88521357582479) (lf 8412724189696705167388) (lf 88521357582479) (lf 88521357582479)) (node (lf 106115691323553) (lf 114362497499206) (lf 106115691323553) (lf 106115691323553)) (lf 59930162520133) (lf 3383707)) (node (node (lf 6912548903) (lf 8412553066105004310580) (lf 6912548903) (lf 6912548903)) (node (lf 745539) (lf 8781641049076476379150) (lf 745539) (lf 745539)) (lf 136904835915945) (lf 3244363))) (node (node (node (lf 1351813) (lf 13087473688) (lf 1351813) (lf 1351813)) (node (lf 106114751766697) (lf 14899634270) (lf 106114751766697) (lf 106114751766697)) (node (lf 16711852185) (lf 8191147090228696973344) (lf 16711852185) (lf 16711852185)) (lf 16980549861)) (node (node (lf 5838725143) (lf 1144030866671910996) (lf 5838725143) (lf 5838725143)) (node (lf 9150449853405299277976) (lf 11811553306) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1008928926708973726) (lf 8707854091473201627184) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 141304358985967)) (node (node (lf 53328528793625) (lf 9298023791147809767454) (lf 53328528793625) (lf 53328528793625)) (node (lf 811075) (lf 130856648556636) (lf 811075) (lf 811075)) (lf 125909316706469) (lf 3522841)) (node (node (lf 97318121824421) (lf 139650460008506) (lf 97318121824421) (lf 97318121824421)) (node (lf 6375989263) (lf 8191093040436098662420) (lf 6375989263) (lf 6375989263)) (lf 16040960235) (lf 3195229))) (node (node (node (lf 11611119749) (lf 1026927928699289640) (lf 11611119749) (lf 11611119749)) (node (lf 101716973625493) (lf 936847139790258212) (lf 101716973625493) (lf 101716973625493)) (node (lf 8255135771) (lf 9445624766435030515744) (lf 8255135771) (lf 8255135771)) (lf 113643749955258445950943288)) (node (node (lf 10805780631) (lf 17046683715) (lf 10805780631) (lf 10805780631)) (node (lf 8389091373) (lf 122056528871456) (lf 8389091373) (lf 8389091373)) (node (lf 12987084341976450596896) (lf 8191345269503022563398) (lf 12987084341976450596896) (lf 12987084341976450596896)) (lf 70927023841345)) (node (node (lf 1008911880453079192) (lf 98967321215016) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1026937276495052932) (lf 8117234003248553295886) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 9003074085041038983332) (lf 3195179)) (node (node (lf 1342130966965370924) (lf 139652204838996) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 14295916691) (lf 8560226080294565445652) (lf 14295916691) (lf 14295916691)) (lf 139104127590573) (lf 3539301))) (node (node (node (lf 5436219407) (lf 900827139937992756) (lf 5436219407) (lf 5436219407)) (node (lf 2023609) (lf 1062963873282097232) (lf 2023609) (lf 2023609)) (node (lf 12839492374438441811996) (lf 9445804910420125663264) (lf 12839492374438441811996) (lf 12839492374438441811996)) (lf 8255135803)) (node (node (lf 6241361947) (lf 7822176177757792567324) (lf 6241361947) (lf 6241361947)) (node (lf 12953575611) (lf 108863462883376) (lf 12953575611) (lf 12953575611)) (node (lf 141302345474209) (lf 8781713142954398154832) (lf 141302345474209) (lf 141302345474209)) (lf 141304224751809)) (node (node (lf 95119098552483) (lf 7379535393577343860780) (lf 95119098552483) (lf 95119098552483)) (node (lf 57729796874311) (lf 8117360104038119899150) (lf 57729796874311) (lf 57729796874311)) (lf 9076870067985174806694) (lf 3350935)) (node (node (lf 15906218149) (lf 139654889193596) (lf 15906218149) (lf 15906218149)) (node (lf 16443482325) (lf 882795691481792538) (lf 16443482325) (lf 16443482325)) (lf 139654017663206) (lf 3309935)))) (node (node (node (node (lf 1597573) (lf 3441023) (lf 1597573) (lf 1597573)) (node (lf 1071961176664227982) (lf 16577331248) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 15101255893) (lf 6493992592248802672672) (lf 15101255893) (lf 15101255893)) (lf 9224480056518695862450)) (node (node (lf 117110136316053) (lf 1035935129564659776) (lf 117110136316053) (lf 117110136316053)) (node (lf 8120639529) (lf 96766955749396) (lf 8120639529) (lf 8120639529)) (node (lf 105785658228184424664186958) (lf 8117450194722365145136) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 141304224719069)) (node (node (lf 122608365609119) (lf 9298275991627431346204) (lf 122608365609119) (lf 122608365609119)) (node (lf 141300197695665) (lf 129755660517446) (lf 141300197695665) (lf 141300197695665)) (lf 57731139018789) (lf 3293455)) (node (node (lf 15503515811) (lf 105565196386356) (lf 15503515811) (lf 15503515811)) (node (lf 1794243) (lf 6051252713483388846100) (lf 1794243) (lf 1794243)) (lf 128108474212521) (lf 3178833))) (node (node (node (lf 13221798021) (lf 13087506460) (lf 13221798021) (lf 13221798021)) (node (lf 105564995944616) (lf 15839158380) (lf 105564995944616) (lf 105564995944616)) (node (lf 16711753881) (lf 7305793446681575456800) (lf 16711753881) (lf 16711753881)) (lf 16443547829)) (node (node (lf 14429642899) (lf 15033172035) (lf 14429642899) (lf 14429642899)) (node (lf 12752216242) (lf 14764703770) (lf 12752216242) (lf 12752216242)) (node (lf 1843297) (lf 8117504248913009967172) (lf 1843297) (lf 1843297)) (lf 141304358887615)) (node (node (lf 4362346521) (lf 9298167906335885885470) (lf 4362346521) (lf 4362346521)) (node (lf 1859779) (lf 130856782774366) (lf 1859779) (lf 1859779)) (lf 134705812644037) (lf 3277083)) (node (node (lf 128104984289445) (lf 9298167925027583557696) (lf 128104984289445) (lf 128104984289445)) (node (lf 6510223439) (lf 8117360107336654782484) (lf 6510223439) (lf 6510223439)) (lf 16846282987) (lf 3342685))) (node (node (node (lf 1409180) (lf 13087637548) (lf 1409180) (lf 1409180)) (node (lf 1098979476296319140) (lf 1112511166905303108) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 16846135515) (lf 8707800039481580060704) (lf 16846135515) (lf 16846135515)) (lf 17249018101)) (node (node (lf 12416458905) (lf 1144052856904466556) (lf 12416458905) (lf 12416458905)) (node (lf 8389140525) (lf 140748226822176) (lf 8389140525) (lf 8389140525)) (node (lf 123710025212065) (lf 8707863110767084290118) (lf 123710025212065) (lf 123710025212065)) (lf 70926889590881)) (node (node (lf 811043) (lf 123156577386536) (lf 811043) (lf 811043)) (node (lf 98531217821735768226848834) (lf 936826793187557390) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (lf 108203214782563847118798886) (lf 3326251)) (node (node (lf 401453) (lf 9298185957018279116896) (lf 401453) (lf 401453)) (node (lf 8043744303020015894674) (lf 8191345242015231868948) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 1135037413930598572) (lf 3309929))) (node (node (node (lf 1812111379) (lf 13087703092) (lf 1812111379) (lf 1812111379)) (node (lf 1564839) (lf 9529671694) (lf 1564839) (lf 1564839)) (node (lf 139103053766869) (lf 7674728330355460833316) (lf 139103053766869) (lf 139103053766869)) (lf 16980598971)) (node (node (lf 6241361941) (lf 8264925057125391384604) (lf 6241361941) (lf 6241361941)) (node (lf 12819325103) (lf 127555160834096) (lf 12819325103) (lf 12819325103)) (node (lf 141302345375905) (lf 9445732885811436437596) (lf 141302345375905) (lf 141302345375905)) (lf 1157564759124410560)) (node (node (lf 125905692598437) (lf 9298023798844391161900) (lf 125905692598437) (lf 125905692598437)) (node (lf 128106595147973) (lf 8781442890692871716878) (lf 128106595147973) (lf 128106595147973)) (lf 57731273498665) (lf 3547567)) (node (node (lf 7449485359) (lf 12013699092) (lf 7449485359) (lf 7449485359)) (node (lf 16443416725) (lf 990888681219162138) (lf 16443416725) (lf 16443416725)) (lf 1144045712696983726) (lf 3391859))))) (node (node (node (node (node (lf 286725) (lf 3408249) (lf 286725) (lf 286725)) (node (lf 131403519221927) (lf 974874) (lf 131403519221927) (lf 131403519221927)) (node (lf 1761367) (lf 999906875724562458) (lf 1761367) (lf 1761367)) (lf 2007267)) (node (node (lf 46732801155093) (lf 954870335869190202) (lf 46732801155093) (lf 46732801155093)) (node (lf 2023575) (lf 108861181181966) (lf 2023575) (lf 2023575)) (node (lf 139103053717661) (lf 8117504231320823922724) (lf 139103053717661) (lf 139103053717661)) (lf 16846119099)) (node (node (lf 120957017759892) (lf 7379535384781250838556) (lf 120957017759892) (lf 120957017759892)) (node (lf 17114325151) (lf 114362363281476) (lf 17114325151) (lf 17114325151)) (lf 15772459235) (lf 3227907)) (node (node (lf 8412490009117514285188) (lf 139649520484396) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 128107132035269) (lf 8191246159524894654478) (lf 128107132035269) (lf 128107132035269)) (lf 66527500738601) (lf 3293509))) (node (node (node (lf 1597603) (lf 878304192119652376) (lf 1597603) (lf 1597603)) (node (lf 4362477615) (lf 13960110160) (lf 4362477615) (lf 4362477615)) (node (lf 16711950551) (lf 8560027928508030550048) (lf 16711950551) (lf 16711950551)) (lf 8389566517)) (node (node (lf 7822230218758660702340) (lf 954873085252239432) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 16711622837) (lf 122055723565076) (lf 16711622837) (lf 16711622837)) (node (lf 123710025195679) (lf 8117504237917893689392) (lf 123710025195679) (lf 123710025195679)) (lf 1153060609606910172)) (node (node (lf 999903581619609750) (lf 98966650126366) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1153027620231119008) (lf 127557308317776) (lf 1153027620231119008) (lf 1153027620231119008)) (lf 107598382910851810972958756) (lf 3277077)) (node (node (lf 57727649128485) (lf 9298023806540972556346) (lf 57727649128485) (lf 57727649128485)) (node (lf 6376005711) (lf 8560009907512451268628) (lf 6376005711) (lf 6376005711)) (lf 1117020816129196200) (lf 3490133))) (node (node (node (lf 4764917767) (lf 13087522846) (lf 4764917767) (lf 4764917767)) (node (lf 1532083) (lf 936847138313863182) (lf 1532083) (lf 1532083)) (node (lf 1117015867253129368) (lf 8707745996286051516448) (lf 1117015867253129368) (lf 1117015867253129368)) (lf 974935)) (node (node (lf 1261025489527685140) (lf 15302418532) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 4362559541) (lf 17180917786) (lf 4362559541) (lf 4362559541)) (node (lf 53332689952801) (lf 8707854102468317904964) (lf 53332689952801) (lf 53332689952801)) (lf 9445881521099734106302)) (node (node (lf 106113677910169) (lf 9372080983420424912926) (lf 106113677910169) (lf 106113677910169)) (node (lf 11953940559313576148996) (lf 130857722298476) (lf 11953940559313576148996) (lf 11953940559313576148996)) (lf 130307497435301) (lf 3227941)) (node (node (lf 1044931881915957412) (lf 139650862661696) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 1835217) (lf 8560172037099036901396) (lf 1835217) (lf 1835217)) (lf 68726792429613) (lf 3318163))) (node (node (node (lf 9961593105864873598982) (lf 1035935128356700206) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 516135) (lf 990900781685899334) (lf 516135) (lf 516135)) (node (lf 53332555817045) (lf 8781641058972081029152) (lf 53332555817045) (lf 53332555817045)) (lf 17249018041)) (node (node (lf 10404369013426366930962) (lf 9298185917435860516888) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11658900736126495326236) (lf 120957285662756) (lf 11658900736126495326236) (lf 11658900736126495326236)) (node (lf 123710025113761) (lf 8707854109065387671632) (lf 123710025113761) (lf 123710025113761)) (lf 14167680481138641207360)) (node (node (lf 29140078370853) (lf 139649252048936) (lf 29140078370853) (lf 29140078370853)) (node (lf 963880284776317062) (lf 8560009904213916385294) (lf 963880284776317062) (lf 963880284776317062)) (lf 128108608413863) (lf 3408183)) (node (node (lf 3288703013) (lf 126459138850916) (lf 3288703013) (lf 3288703013)) (node (lf 12544308438262509879316) (lf 8781695095570539806740) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 13503516619794991923246) (lf 3309933)))) (node (node (node (node (lf 286739) (lf 3506553) (lf 286739) (lf 286739)) (node (lf 131403384938639) (lf 10738393120) (lf 131403384938639) (lf 131403384938639)) (node (lf 14967038163) (lf 990906273405468698) (lf 14967038163) (lf 14967038163)) (lf 2023603)) (node (node (lf 83418980840616371656237074) (lf 1116999922454822970) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 3825639465) (lf 127552879132686) (lf 3825639465) (lf 3825639465)) (node (lf 1135028616763703452) (lf 8191345250811324891172) (lf 1135028616763703452) (lf 1135028616763703452)) (lf 8658067565)) (node (node (lf 52229017165839) (lf 8412616103305648078876) (lf 52229017165839) (lf 52229017165839)) (node (lf 8657575969) (lf 129755526299716) (lf 8657575969) (lf 8657575969)) (lf 8634112179769926238370) (lf 3326211)) (node (node (lf 1368103) (lf 7084387492795500675124) (lf 1368103) (lf 1368103)) (node (lf 647235) (lf 8707800029585975410702) (lf 647235) (lf 647235)) (lf 136904835916005) (lf 3293511))) (node (node (node (lf 4630683653) (lf 1008913529116033048) (lf 4630683653) (lf 4630683653)) (node (lf 97318524526761) (lf 14765416540) (lf 97318524526761) (lf 97318524526761)) (node (lf 16711950549) (lf 7231916398394055458848) (lf 16711950549) (lf 16711950549)) (lf 16712114405)) (node (node (lf 2080579607) (lf 1144024269602144328) (lf 2080579607) (lf 2080579607)) (node (lf 12416524441) (lf 140747421515796) (lf 12416524441) (lf 12416524441)) (node (lf 122610245099679) (lf 8781587024572645507120) (lf 122610245099679) (lf 122610245099679)) (lf 70927023726687)) (node (node (lf 1318945) (lf 8265006123018195828766) (lf 1318945) (lf 1318945)) (node (lf 1597507) (lf 122060555403356) (lf 1597507) (lf 1597507)) (lf 128108474425509) (lf 3424537)) (node (node (lf 10920940896786378440740) (lf 9150593969139103825978) (lf 10920940896786378440740) (lf 10920940896786378440740)) (node (lf 7449731143) (lf 6493992585651732906004) (lf 7449731143) (lf 7449731143)) (lf 893035) (lf 3490139))) (node (node (node (lf 13355901063) (lf 954870334661230632) (lf 13355901063) (lf 13355901063)) (node (lf 3557072917) (lf 936847138716516372) (lf 3557072917) (lf 3557072917)) (node (lf 6241869851) (lf 8117459193125526880288) (lf 6241869851) (lf 6241869851)) (lf 2023639)) (node (node (lf 1261038684137005076) (lf 1135033563021803622) (lf 1261038684137005076) (lf 1261038684137005076)) (node (lf 3959857197) (lf 108862389141536) (lf 3959857197) (lf 3959857197)) (node (lf 70925010313249) (lf 8781695121958818873412) (lf 70925010313249) (lf 70925010313249)) (lf 2105473)) (node (node (lf 123708011454617) (lf 9297933724652820332584) (lf 123708011454617) (lf 123708011454617)) (node (lf 954873085387358340) (lf 5903624714399380570126) (lf 954873085387358340) (lf 954873085387358340)) (lf 8707908163813707907236) (lf 3457321)) (node (node (lf 3959808045) (lf 136352864600136) (lf 3959808045) (lf 3959808045)) (node (lf 6107619411) (lf 8781541973183208931348) (lf 6107619411) (lf 6107619411)) (lf 13429788191944845590572) (lf 3162467))) (node (node (node (lf 95668115988614) (lf 837768491234181172) (lf 95668115988614) (lf 95668115988614)) (node (lf 1564857) (lf 990906279244038224) (lf 1564857) (lf 1564857)) (node (lf 12839366271999406669852) (lf 9445732852826087604256) (lf 12839366271999406669852) (lf 12839366271999406669852)) (lf 8523849851)) (node (node (lf 51129505521691) (lf 6641584557038233780252) (lf 51129505521691) (lf 51129505521691)) (node (lf 8523358271) (lf 130852890460196) (lf 8523358271) (lf 8523358271)) (node (lf 15101304993) (lf 8707863116264642429008) (lf 15101304993) (lf 15101304993)) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 98967589650476) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1646665) (lf 7231916388498450808846) (lf 1646665) (lf 1646665)) (lf 9076870068535266394278) (lf 3277117)) (node (node (lf 11879686309) (lf 136354877866086) (lf 11879686309) (lf 11879686309)) (node (lf 121510330785989) (lf 936836688792256538) (lf 121510330785989) (lf 121510330785989)) (lf 131407411994799) (lf 3244399)))) (node (node (node (node (lf 1106053) (lf 3416479) (lf 1106053) (lf 1106053)) (node (lf 1071953480082833550) (lf 11006828580) (lf 1071953480082833550) (lf 1071953480082833550)) (node (lf 14430036119) (lf 999920069864292378) (lf 14430036119) (lf 14430036119)) (lf 1859795)) (node (node (lf 99516339658901) (lf 954870336271843392) (lf 99516339658901) (lf 99516339658901)) (node (lf 4362543129) (lf 9932324884) (lf 4362543129) (lf 4362543129)) (node (lf 69825498701911) (lf 9445795905419894161444) (lf 69825498701911) (lf 69825498701911)) (lf 141304224768221)) (node (node (lf 122606352326807) (lf 9150593952646429409308) (lf 122606352326807) (lf 122606352326807)) (node (lf 141300197744817) (lf 120959567364166) (lf 141300197744817) (lf 141300197744817)) (lf 55531981545509) (lf 3162383)) (node (node (lf 6912598055) (lf 102266661453876) (lf 6912598055) (lf 6912598055)) (node (lf 876611) (lf 792714901499101204) (lf 876611) (lf 876611)) (lf 128108608430249) (lf 3260747))) (node (node (node (lf 1613957) (lf 1116999920173121560) (lf 1613957) (lf 1613957)) (node (lf 97318457409704) (lf 16577708126) (lf 97318457409704) (lf 97318457409704)) (node (lf 16711950537) (lf 8560081971703559094304) (lf 16711950537) (lf 16711950537)) (lf 16980549845)) (node (node (lf 10671562903) (lf 14362894422) (lf 10671562903) (lf 10671562903)) (node (lf 483355) (lf 13153894426) (lf 483355) (lf 483355)) (node (lf 1144037465621479582) (lf 8781641067768174051376) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 141304358985951)) (node (node (lf 4362346527) (lf 8412724190796216795166) (lf 4362346527) (lf 4362346527)) (node (lf 1614019) (lf 140752253354076) (lf 1614019) (lf 1614019)) (lf 134706081112293) (lf 3162395)) (node (node (lf 128104447402149) (lf 109964048269376) (lf 128104447402149) (lf 128104447402149)) (node (lf 7449731087) (lf 9445471637450629873684) (lf 7449731087) (lf 7449731087)) (lf 15906726115) (lf 3244381))) (node (node (node (lf 11544002692) (lf 13087604776) (lf 11544002692) (lf 11544002692)) (node (lf 134702591025301) (lf 882803945067020336) (lf 134702591025301) (lf 134702591025301)) (node (lf 104576584825608357357961242) (lf 8117504229121800667168) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 13872528070710259515448)) (node (node (lf 101715631349909) (lf 17047249022) (lf 101715631349909) (lf 101715631349909)) (node (lf 8389091357) (lf 127554087092256) (lf 8389091357) (lf 8389091357)) (node (lf 15101321437) (lf 8707854103567829532742) (lf 15101321437) (lf 15101321437)) (lf 70927023808609)) (node (node (lf 1008911880453062808) (lf 7379535391378320605224) (lf 1008911880453062808) (lf 1008911880453062808)) (node (lf 1630279) (lf 8781316789903305113614) (lf 1630279) (lf 1630279)) (lf 1892455) (lf 3244331)) (node (node (lf 1342130966965354530) (lf 9298185951520720978006) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 14698602707) (lf 8707800032884510294036) (lf 14698602707) (lf 14698602707)) (lf 138554371817700) (lf 3359079))) (node (node (node (lf 5436219425) (lf 1008913530995081268) (lf 5436219425) (lf 5436219425)) (node (lf 1564851) (lf 1112518864292118608) (lf 1564851) (lf 1564851)) (node (lf 123709890978005) (lf 7231916400593078714404) (lf 123709890978005) (lf 123709890978005)) (lf 17114833147)) (node (node (lf 2214830101) (lf 7895963154052764991516) (lf 2214830101) (lf 2214830101)) (node (lf 12953575599) (lf 114361021104176) (lf 12953575599) (lf 12953575599)) (node (lf 17248821457) (lf 9445795929609149972560) (lf 17248821457) (lf 17248821457)) (lf 141304224555201)) (node (node (lf 125905692565667) (lf 102266124582956) (lf 125905692565667) (lf 125905692565667)) (node (lf 57729796874309) (lf 8191147080333092323342) (lf 57729796874309) (lf 57729796874309)) (lf 1908841) (lf 3375425)) (node (node (lf 129754184655012) (lf 12013649934) (lf 129754184655012) (lf 129754184655012)) (node (lf 14832803989) (lf 936838887815544858) (lf 14832803989) (lf 14832803989)) (lf 131407344877742) (lf 3342703)))) (node (node (node (node (lf 1204359) (lf 3277185) (lf 1204359) (lf 1204359)) (node (lf 1450033) (lf 13154803780) (lf 1450033) (lf 1450033)) (node (lf 14430150857) (lf 7231862355198526914592) (lf 14430150857) (lf 14430150857)) (lf 8389599349)) (node (node (lf 117110136348821) (lf 13087801408) (lf 117110136348821) (lf 117110136348821)) (node (lf 8120639513) (lf 107762072190996) (lf 8120639513) (lf 8120639513)) (node (lf 105784551419033653416149022) (lf 8707746005082144538672) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 141304224653533)) (node (node (lf 122606218043535) (lf 9372062967922403770396) (lf 122606218043535) (lf 122606218043535)) (node (lf 141300197695649) (lf 130855172161606) (lf 141300197695649) (lf 141300197695649)) (lf 64328745918533) (lf 3457297)) (node (node (lf 15503581351) (lf 9298023803242437673012) (lf 15503581351) (lf 15503581351)) (node (lf 1925315) (lf 7231844334202947633172) (lf 1925315) (lf 1925315)) (lf 136904835670185) (lf 3211601))) (node (node (node (lf 1105927) (lf 878294296917508126) (lf 1105927) (lf 1105927)) (node (lf 434227) (lf 16577822828) (lf 434227) (lf 434227)) (node (lf 1117015867253227720) (lf 7674728328156437577760) (lf 1117015867253227720) (lf 1117015867253227720)) (lf 16443416757)) (node (node (lf 10671546503) (lf 15033983072) (lf 10671546503) (lf 10671546503)) (node (lf 137451705688242) (lf 14898937882) (lf 137451705688242) (lf 137451705688242)) (node (lf 53332690051153) (lf 8191291225207982391364) (lf 53332690051153) (lf 53332690051153)) (lf 141304358756543)) (node (node (lf 6509830169) (lf 9371954882630858309662) (lf 6509830169) (lf 6509830169)) (node (lf 1613893) (lf 140752387571806) (lf 1613893) (lf 1613893)) (lf 134705812644005) (lf 3293467)) (node (node (lf 128105521160357) (lf 125357211287616) (lf 128105521160357) (lf 128105521160357)) (node (lf 6510223433) (lf 8781442893991406600212) (lf 6510223433) (lf 6510223433)) (lf 1126030764565946594) (lf 3162463))) (node (node (node (lf 1171471) (lf 878304193596047406) (lf 1171471) (lf 1171471)) (node (lf 1098979476296319124) (lf 1112516664463523908) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 14967070931) (lf 8781587015776552484896) (lf 14967070931) (lf 14967070931)) (lf 136905641238713)) (node (node (lf 828750302635278484) (lf 6198808653873847435288) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 8389140509) (lf 96768029491236) (lf 8389140509) (lf 8389140509)) (node (lf 15101321425) (lf 8781650087062056714310) (lf 15101321425) (lf 15101321425)) (lf 70926889590849)) (node (node (lf 11208532131) (lf 125355600674856) (lf 11208532131) (lf 11208532131)) (node (lf 98530627489893313900199942) (lf 990869989521309710) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 131407277777123) (lf 3178801)) (node (node (lf 7315267629) (lf 136354475212896) (lf 7315267629) (lf 7315267629)) (node (lf 1744981) (lf 8560289130689348747284) (lf 1744981) (lf 1744981)) (lf 138554371768492) (lf 3178861))) (node (node (node (lf 10134659219) (lf 1116999922052169780) (lf 10134659219) (lf 10134659219)) (node (lf 1564823) (lf 87970459942926) (lf 1564823) (lf 1564823)) (node (lf 121510733455517) (lf 8191237164420267802660) (lf 121510733455517) (lf 121510733455517)) (lf 17114816747)) (node (node (lf 10805813397) (lf 9297942725255005323292) (lf 10805813397) (lf 10805813397)) (node (lf 12819325087) (lf 129754184122416) (lf 12819325087) (lf 12819325087)) (node (lf 9445746397716005126304) (lf 9445795936206219739228) (lf 9445746397716005126304) (lf 9445746397716005126304)) (lf 9482770506747171569856)) (node (node (lf 125906229469349) (lf 9298113870836938735660) (lf 125906229469349) (lf 125906229469349)) (node (lf 14027399367) (lf 7305793436785970806798) (lf 14027399367) (lf 14027399367)) (lf 66527500755017) (lf 3178821)) (node (node (lf 61026184060943) (lf 9933086740) (lf 61026184060943) (lf 61026184060943)) (node (lf 134705007206597) (lf 999895880608120858) (lf 134705007206597) (lf 134705007206597)) (lf 958563) (lf 3424627))))) (node (node (node (node (node (lf 155655) (lf 3424633) (lf 155655) (lf 155655)) (node (lf 105015240155279) (lf 2023450) (lf 105015240155279) (lf 105015240155279)) (node (lf 12618104422856248672278) (lf 1044942872669356058) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 2007251)) (node (node (lf 46732801187861) (lf 1008908577555374138) (lf 46732801187861) (lf 46732801187861)) (node (lf 9076653869361316282518) (lf 114358739402766) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 1135030266232520916) (lf 8191291207615796346916) (lf 1135030266232520916) (lf 1135030266232520916)) (lf 9372081034554964132026)) (node (node (lf 1302559) (lf 8412553052910864777244) (lf 1302559) (lf 1302559)) (node (lf 1581121) (lf 120959433146436) (lf 1581121) (lf 1581121)) (lf 15772475619) (lf 3260675)) (node (node (lf 8412526037914533249156) (lf 105564793733166) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 15638012101) (lf 8707754993589701623822) (lf 15638012101) (lf 15638012101)) (lf 66527500509225) (lf 3162439))) (node (node (node (lf 873787397950718084) (lf 878307490654584856) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 4362477613) (lf 13959618640) (lf 4362477613) (lf 4362477613)) (node (lf 15101255833) (lf 8707601881097975398432) (lf 15101255833) (lf 15101255833)) (lf 7852564533)) (node (node (lf 7822230220957683957892) (lf 1008916280780783688) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 12953526441) (lf 127553281785876) (lf 12953526441) (lf 12953526441)) (node (lf 123710025162911) (lf 8191291214212866113584) (lf 123710025162911) (lf 123710025162911)) (lf 1139548161054703836)) (node (node (lf 999903581619609742) (lf 7084387480700872769566) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1153027620231053472) (lf 129756331606096) (lf 1153027620231053472) (lf 1153027620231053472)) (lf 107598678076773038304034852) (lf 3293461)) (node (node (lf 57728185999397) (lf 109963645616186) (lf 57728185999397) (lf 57728185999397)) (node (lf 7449747535) (lf 8707583860102396117012) (lf 7449747535) (lf 7449747535)) (lf 1117020815994978472) (lf 3359063))) (node (node (node (lf 10134610055) (lf 1135014319085289502) (lf 10134610055) (lf 10134610055)) (node (lf 1466531) (lf 999897533097164814) (lf 1466531) (lf 1466531)) (node (lf 1117015867118911640) (lf 8781532972581023940640) (lf 1117015867118911640) (lf 1117015867118911640)) (lf 2040055)) (node (node (lf 10330428900450345598996) (lf 1135032463510175844) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 4362559533) (lf 90170691190816) (lf 4362559533) (lf 4362559533)) (node (lf 70925010329633) (lf 8560289157077627813956) (lf 70925010329633) (lf 70925010329633)) (lf 9445881521099733975230)) (node (node (lf 123708011454623) (lf 6641602578033813061672) (lf 123708011454623) (lf 123708011454623)) (node (lf 11953940565910645915652) (lf 140753327095916) (lf 11953940565910645915652) (lf 11953940565910645915652)) (lf 134705543946405) (lf 3309861)) (node (node (lf 1044936279962468516) (lf 125357748158536) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 15034097864) (lf 8781532965983954173972) (lf 15034097864) (lf 15034097864)) (lf 1639378441399517284) (lf 3342687))) (node (node (node (lf 10604372102) (lf 13087653934) (lf 10604372102) (lf 10604372102)) (node (lf 319511) (lf 1112510067527876678) (lf 319511) (lf 319511)) (node (lf 68725718605909) (lf 9445723845626832846880) (lf 68725718605909) (lf 68725718605909)) (lf 16712016057)) (node (node (lf 1286173) (lf 139648178307096) (lf 1286173) (lf 1286173)) (node (lf 11658900732827557789724) (lf 122056797306916) (lf 11658900732827557789724) (lf 11658900732827557789724)) (node (lf 141302345490593) (lf 8781641085360360095824) (lf 141302345490593) (lf 141302345490593)) (lf 141304359002361)) (node (node (lf 55528894308389) (lf 6862999537914772619308) (lf 55528894308389) (lf 55528894308389)) (node (lf 1035937878814244998) (lf 6493992582353198022670) (lf 1035937878814244998) (lf 1035937878814244998)) (lf 131407143526599) (lf 3522871)) (node (node (lf 59926672416805) (lf 136354743648356) (lf 59926672416805) (lf 59926672416805)) (node (lf 14832804051) (lf 9445777882225291624468) (lf 14832804051) (lf 14832804051)) (lf 13503584176538449985582) (lf 3342701)))) (node (node (node (node (lf 548883) (lf 3539321) (lf 548883) (lf 548883)) (node (lf 131404458745999) (lf 16577200160) (lf 131404458745999) (lf 131404458745999)) (node (lf 14430134471) (lf 999913472794427418) (lf 14430134471) (lf 14430134471)) (lf 2056419)) (node (node (lf 83418980840616371454885892) (lf 1135014320964337722) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3825639449) (lf 129751902421006) (lf 3825639449) (lf 3825639449)) (node (lf 1135030266232471708) (lf 9445723847825856102436) (lf 1135030266232471708) (lf 1135030266232471708)) (lf 8658067549)) (node (node (lf 17044242358287) (lf 9298059818845317169180) (lf 17044242358287) (lf 17044242358287)) (node (lf 70922862469153) (lf 130855037943876) (lf 70922862469153) (lf 70922862469153)) (lf 1876069) (lf 3514795)) (node (node (lf 3154452519) (lf 7379535397975390371892) (lf 3154452519) (lf 3154452519)) (node (lf 745551) (lf 8781587005880947834894) (lf 745551) (lf 745551)) (lf 128108608659657) (lf 3162443))) (node (node (node (lf 4630814725) (lf 1026927927625547800) (lf 4630814725) (lf 4630814725)) (node (lf 106114751783085) (lf 14764925020) (lf 106114751783085) (lf 106114751783085)) (node (lf 16711852233) (lf 7674638256163890004000) (lf 16711852233) (lf 16711852233)) (lf 16712114389)) (node (node (lf 1677910023) (lf 1026937276360065108) (lf 1677910023) (lf 1677910023)) (node (lf 16711622825) (lf 10737680410) (lf 16711622825) (lf 16711622825)) (node (lf 140202699579551) (lf 8191345257408394657840) (lf 140202699579551) (lf 140202699579551)) (lf 115457138711704186634747966)) (node (node (lf 2214846489) (lf 8412580075608140677150) (lf 2214846489) (lf 2214846489)) (node (lf 565315) (lf 127558113624156) (lf 565315) (lf 565315)) (lf 130307497681093) (lf 3473689)) (node (node (lf 10920940896786848227366) (lf 9298167921729048674362) (lf 10920940896786848227366) (lf 10920940896786848227366)) (node (lf 5302181903) (lf 7231862348601457147924) (lf 5302181903) (lf 5302181903)) (lf 7449960547) (lf 3539291))) (node (node (node (lf 13356032135) (lf 963877533915988008) (lf 13356032135) (lf 13356032135)) (node (lf 64324987297813) (lf 108863664209946) (lf 64324987297813) (lf 64324987297813)) (node (lf 6376087579) (lf 8707755003485306273824) (lf 6376087579) (lf 6376087579)) (lf 2039929)) (node (node (lf 88520954929301) (lf 16644595832) (lf 88520954929301) (lf 88520954929301)) (node (lf 3959857181) (lf 114359947362336) (lf 3959857181) (lf 3959857181)) (node (lf 70925010214945) (lf 9445777908613570691140) (lf 70925010214945) (lf 70925010214945)) (lf 70927023841401)) (node (node (lf 1008894837821505688) (lf 6862972514117985091624) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 1026930679425286276) (lf 7305577264003856629774) (lf 1026930679425286276) (lf 1026930679425286276)) (lf 9003056068993060733092) (lf 3506473)) (node (node (lf 1342104577880981538) (lf 138551887888456) (lf 1342104577880981538) (lf 1342104577880981538)) (node (lf 14430150867) (lf 8117504222524730900500) (lf 14430150867) (lf 14430150867)) (lf 1639378441399468076) (lf 3391845))) (node (node (node (lf 3288604687) (lf 878304193998700596) (lf 3288604687) (lf 3288604687)) (node (lf 1515687) (lf 1112510068198965328) (lf 1515687) (lf 1515687)) (node (lf 12839492374438441861148) (lf 8707908125872637149216) (lf 12839492374438441861148) (lf 12839492374438441861148)) (lf 8523833435)) (node (node (lf 1946378261) (lf 6862945485923151052828) (lf 1946378261) (lf 1946378261)) (node (lf 8523341883) (lf 140748495257636) (lf 8523341883) (lf 8523341883)) (node (lf 141302345474257) (lf 8781650092559614853200) (lf 141302345474257) (lf 141302345474257)) (lf 141304358772929)) (node (node (lf 88255274414894044026257412) (lf 9297969755648862617644) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120453701) (lf 7305703364793423233038) (lf 44535120453701) (lf 44535120453701)) (lf 9076843046387410583718) (lf 3309885)) (node (node (lf 130304007577765) (lf 139653412798566) (lf 130304007577765) (lf 130304007577765)) (node (lf 117112149942421) (lf 999887084514967578) (lf 117112149942421) (lf 117112149942421)) (lf 140203773485231) (lf 3260783)))) (node (node (node (node (lf 1204357) (lf 3359103) (lf 1204357) (lf 1204357)) (node (lf 1071961176731410574) (lf 16577232932) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 122609976631495) (lf 1153042459476590618) (lf 122609976631495) (lf 122609976631495)) (lf 1859763)) (node (node (lf 117108525703317) (lf 963877535526600768) (lf 117108525703317) (lf 117108525703317)) (node (lf 8120705081) (lf 87970862596116) (lf 8120705081) (lf 8120705081)) (node (lf 69825498701855) (lf 7305793455477668479024) (lf 69825498701855) (lf 69825498701855)) (lf 139105067180253)) (node (node (lf 105014166282383) (lf 9298185919634883772444) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197744801) (lf 122059079008326) (lf 141300197744801) (lf 141300197744801)) (lf 59930430971973) (lf 3211535)) (node (node (lf 11745435815) (lf 9297996781644673400884) (lf 11745435815) (lf 11745435815)) (node (lf 876635) (lf 936830091722440724) (lf 876635) (lf 876635)) (lf 136904835899593) (lf 3293515))) (node (node (node (lf 11074183301) (lf 1135014318682636312) (lf 11074183301) (lf 11074183301)) (node (lf 105564995961004) (lf 15570722920) (lf 105564995961004) (lf 105564995961004)) (node (lf 15101141145) (lf 8707655924293503942688) (lf 15101141145) (lf 15101141145)) (lf 16980549813)) (node (node (lf 10268893319) (lf 1117010368419266646) (lf 10268893319) (lf 10268893319)) (node (lf 4228341787) (lf 13288128538) (lf 4228341787) (lf 4228341787)) (node (lf 1144037465621446814) (lf 8781713125362212110384) (lf 1144037465621446814) (lf 1144037465621446814)) (lf 141304358985919)) (node (node (lf 6509830175) (lf 123155906297886) (lf 6509830175) (lf 6509830175)) (node (lf 1630403) (lf 127558247841886) (lf 1630403) (lf 1630403)) (lf 130307766132933) (lf 3195163)) (node (node (lf 128104984289447) (lf 123158187999296) (lf 128104984289447) (lf 128104984289447)) (node (lf 1712209) (lf 7231916391796985692180) (lf 1712209) (lf 1712209)) (lf 16846266603) (lf 3277149))) (node (node (node (lf 1278084) (lf 1116999921246863400) (lf 1278084) (lf 1278084)) (node (lf 134702322458773) (lf 1112497972765573188) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967087323) (lf 8191291205416773091360) (lf 14967087323) (lf 14967087323)) (lf 13872496543863466164280)) (node (node (lf 10805780629) (lf 1135043458626453624) (lf 10805780629) (lf 10805780629)) (node (lf 4362510381) (lf 129753110380576) (lf 4362510381) (lf 4362510381)) (node (lf 123710025212113) (lf 8781641079862801956934) (lf 123710025212113) (lf 123710025212113)) (lf 70927023808577)) (node (node (lf 303139) (lf 102265856147496) (lf 303139) (lf 303139)) (node (lf 56630687899719) (lf 720654007852548110) (lf 56630687899719) (lf 56630687899719)) (lf 61029942616135) (lf 3260715)) (node (node (lf 1417261) (lf 139652339056726) (lf 1417261) (lf 1417261)) (node (lf 14430134419) (lf 8781587009179482718228) (lf 14430134419) (lf 14430134419)) (lf 130307833233580) (lf 3408231))) (node (node (node (lf 149538950479886) (lf 1026927929504596020) (lf 149538950479886) (lf 149538950479886)) (node (lf 1466535) (lf 1112519963803762768) (lf 1466535) (lf 1466535)) (node (lf 139103322218715) (lf 7674638258362913259556) (lf 139103322218715) (lf 139103322218715)) (lf 16980599019)) (node (node (lf 51129505521685) (lf 8264898035527627112476) (lf 51129505521685) (lf 51129505521685)) (node (lf 12953575583) (lf 120958090969136) (lf 12953575583) (lf 12953575583)) (node (lf 15101206689) (lf 8707863122861712195676) (lf 15101206689) (lf 15101206689)) (lf 141303956119745)) (node (node (lf 99517413531813) (lf 9297996777246626889772) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912455614661) (lf 8560081961807954444302) (lf 114912455614661) (lf 114912455614661)) (lf 66527500755045) (lf 3440961)) (node (node (lf 1433647) (lf 16577052686) (lf 1433647) (lf 1433647)) (node (lf 16443416773) (lf 882802288551657498) (lf 16443416773) (lf 16443416773)) (lf 139654017663150) (lf 3482023)))) (node (node (node (node (lf 1335431) (lf 3309953) (lf 1335431) (lf 1335431)) (node (lf 26941189365801) (lf 13289021510) (lf 26941189365801) (lf 26941189365801)) (node (lf 16711868629) (lf 7305649331493499338784) (lf 16711868629) (lf 16711868629)) (lf 8121131109)) (node (node (lf 6641530511650192507012) (lf 1116999922857476160) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 12953526453) (lf 108861583835156) (lf 12953526453) (lf 12953526453)) (node (lf 105785658228184424664121374) (lf 8781532981377116962864) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 139104664527069)) (node (node (lf 122608365592719) (lf 6862945487022662680606) (lf 122608365592719) (lf 122608365592719)) (node (lf 141300197630113) (lf 140750776959046) (lf 141300197630113) (lf 141300197630113)) (lf 59930162274341) (lf 3178773)) (node (node (lf 8486285992611741450374) (lf 9298059832039456702516) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 1925339) (lf 7305631310497920057364) (lf 1925339) (lf 1925339)) (lf 1117020816129425608) (lf 3244369))) (node (node (node (lf 1543626759) (lf 878297595452440606) (lf 1543626759) (lf 1543626759)) (node (lf 483379) (lf 15973376110) (lf 483379) (lf 483379)) (node (lf 1008923978503880856) (lf 8117450185926272122912) (lf 1008923978503880856) (lf 1008923978503880856)) (lf 991351)) (node (node (lf 14429708439) (lf 1117015865977405536) (lf 14429708439) (lf 14429708439)) (node (lf 137451705688242) (lf 15570108442) (lf 137451705688242) (lf 137451705688242)) (node (lf 70925010329693) (lf 8560226106682844512324) (lf 70925010329693) (lf 70925010329693)) (lf 140204578824415)) (node (node (lf 6510092321) (lf 125354929586206) (lf 6510092321) (lf 6510092321)) (node (lf 55531042054213) (lf 129757942218856) (lf 55531042054213) (lf 55531042054213)) (lf 128108474179749) (lf 3326235)) (node (node (lf 128105521225897) (lf 9298185939426093072448) (lf 128105521225897) (lf 128105521225897)) (node (lf 1513262256791076936) (lf 7305793440084505690132) (lf 1513262256791076936) (lf 1513262256791076936)) (lf 1941613) (lf 3211615))) (node (node (node (lf 3154370575) (lf 878307492130979886) (lf 3154370575) (lf 3154370575)) (node (lf 1098977826827436180) (lf 1112518863486812228) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16846151899) (lf 9445669802431304302624) (lf 16846151899) (lf 16846151899)) (lf 16712114361)) (node (node (lf 10404224882845128286226) (lf 8412426949922274918424) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 8389042221) (lf 107763145932836) (lf 8389042221) (lf 8389042221)) (node (lf 17248821471) (lf 8781713137456840015942) (lf 17248821471) (lf 17248821471)) (lf 70926889394241)) (node (node (lf 15235063971) (lf 126455112319016) (lf 15235063971) (lf 15235063971)) (node (lf 98531217785703672605851654) (lf 1071934784021938190) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 128108608643271) (lf 3391797)) (node (node (lf 368677) (lf 138553498501216) (lf 368677) (lf 368677)) (node (lf 46734814781461) (lf 8707863083279293595668) (lf 46734814781461) (lf 46734814781461)) (lf 1957999) (lf 3195245))) (node (node (node (lf 14161191059) (lf 1135014320561684532) (lf 14161191059) (lf 14161191059)) (node (lf 2023615) (lf 90169483231246) (lf 2023615) (lf 2023615)) (node (lf 139103322218709) (lf 8781532974780047196196) (lf 139103322218709) (lf 139103322218709)) (lf 17114816731)) (node (node (lf 121506840682645) (lf 6862999529118679597084) (lf 121506840682645) (lf 121506840682645)) (node (lf 17114325179) (lf 130853695766576) (lf 17114325179) (lf 17114325179)) (node (lf 6913040483) (lf 8781695136252470034526) (lf 6913040483) (lf 6913040483)) (lf 1157564759124213952)) (node (node (lf 125906229502117) (lf 123156845821996) (lf 125906229502117) (lf 125906229502117)) (node (lf 128107132035271) (lf 8560172033800502018062) (lf 128107132035271) (lf 128107132035271)) (lf 66527500754985) (lf 3195205)) (node (node (lf 7449600047) (lf 16577101844) (lf 7449600047) (lf 7449600047)) (node (lf 121510330671253) (lf 1071953475719790618) (lf 121510330671253) (lf 121510330671253)) (lf 111830139851395718072385586) (lf 3506547))))))
set_option maxRecDepth 524288 in
private def p28927 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xfcc37e832104d633541d0833b0c36356c3434cd58b7616e430d4c83823237ea5c3c68d0d1e33525c1cb870d222e0a3acc7591c2d2f2e3ab873b01c52d3e1d383a519b90e366418e3d03b62d3c1c683b3162e38f45a784e589ca0f125b4c1011c212d3e5e58b128f0313c41e0438d9aa20e441c78b87169e172c3f087e310021fc43c087b7071a2e0c07d846f08e212ec1f083c107062df21c6c38d020213c46ab805707822df4014803306da34c45b44dfb89ce37ea722cd5b12e9390e35c85f69c8318ac3534e3f8676186a71ecc83159a01bc5424e3b856a0b92641cc8301ce08747084e3982860f1271bcd170fb938d670b8e2b0b9538c606d81529907320c55b4e2985520c82712c2b51c2e0b943a888110ed1320e714810719060e3c7128e309c5338a455b4e33897e11ba718c3911c6138a60358c831c5138c62e58b1a8eb31d643e282b50e7a038a717c3b1162d385e1c88e169c5b37cc0a94e2b9a721f72714c1f707222c6c2e587dd10220ad43a881d29b9f0e3c6e74e278b9638963ee88110e6a0ad40714e1180ae016c01981f49907075c0f281e91a92320a271c4e3078938263f182e518171fc43b64bcb87522a147088107074a388c08c8e0918161f744088735071e0ad407180f301de334c6a08bca9c4701d45664e2188ae040c26c8e1f87ea12223d9c8130f6538460ed8e10885319340a9842901b61bf414386090d4d38767038e1b802a019a70cc7e31a6a11ba70bc2b503a5385622b84b49c27115c35c84d9096938461d383a907222c6c2e587e30fe21edc1dd8075159a2a141c7806700d6007400a8049008e2c7450f8a211c0e083c58a828708d611bc07d83dd01ce2a7c06a80a09c1f18d43504e0d81f211ba705c335006a14fc1a74e098722381466d4e078202015a702c1e90b95380e3268649097138063268649096137fe13b86170ad937f62b085f48b17162c1a2465d8cba186a39dc7f10e7537ee35c84b49bf319843814df78b9637d63f287b89be70c5c18e82869be3092412380269bdf15841bd83669bdb1a242e54deb8cca1c0a6f4c03907fe0d326f3c113022e0a1a3f2c7c50fc937961cf84b29b07192417f8d828d8f19243634de384860254151825c8577091415d4de184e209b40954ddf89b6122a3ccc799073137763bf879c85770bf415d4ddb85f20c8a6ecc4fb078936961ee8486902f369440b4dd790261f7a6eac27104da048240cc819102d374e227811101c137460a583269b9f01ec070477f90261dfa6e6c7bd10221e6a6e5c301042137260cc856e9b830bd46e04dc789c20c926e2c32504fa037223fc63508fd370e294861a9aff191c1578d7e9b83065c11882109b7f191c2cc86689b7b191c6bf4dbb882212ca6dcc3e70c3536de06b809e9b6b065c10d4db38c221a8a6d8c3030be936be13d81c09b5b18fc31084070cae1e9e6d287a69a1b28dc143476385fe3432388c7110ec536ae32486750d8536a617b83249b4f18d43514da59032200a6c8c29b0c7e36426d1cd8f035d1d363fb874c9a1b09146864da1853e061a6cfc777100f20244034d9d8c661a8a6cdc05f14f9366631b8d8c9b2f032c6cac70f1019097e121825e9b1309146c44d938cea1a826c8c1af0cae363e3a687f710153636121829f04b91d7e3af8804824f0c140904123824609f40934bef856a2fba6c5c6370d451de638887788e5b20243964d8985e60aea23fc47f0d45361e323862d1b0a09bc33447f98c8e18c415286688e271c4c3fc85fe9ac7358c3954d858a0615ba3afc8150ebd360e34086c68fab20643ea42c38cf60b0a3d4c7a9080d360639688090eed35fe31586689afb2c4c1b88b249af70a640d780cb0e9a1fdc3974d79856a2ae26bbc6750c3535d60888aae9ae7192418186c70d92184c10282869ae30dbc50f4d6f8c6635aa6b6caf515e60dbc5784d6b8cea1a8a398c38907851c3e38787309ad32b8c1b78ade9acf091432486810c35096e121825a9acb0d5c5814d6390321e9a10bc6750d89085610a827b042d1c960ae819e8d531fc4392425984860962352c6a90c061a926b0c2450cf60b026afc6330d4e3576307854a9ab7091415d45538c6a1a9a2a6c64b033614242b6432b8a9a18142a94327865609b41934d5984da09ec0e34d578202355601a80569aa71bbc17c86c69aa303f46a74097812e353e01880569a9b0c6c18a82868fb710441b2458b8f0a162c385c70b0fb5352e0f98d49806601626a3c7e11a8b20043c04d4384f60c8a205c64508153506018810300ad34fe01a834e86cf0cdc1b34d3d806a016269dc2a7055a054a0e5c1ed00b107160e2826f039534e640887509a6f145c2e44d358fe21eda699c32f1a63147c1a24d2f865e147c01783449a5b1c2c3ac4d2b8b660e82694c02f065e0d140b78d278f0a1d1e3e287469a4b117430d4d238b66175a3a9c8130ea5345668a87529a4316c40fd81d09a3f00bc0d2851b02d91ea62ff87a91a3b20543fd478790221e1a68dc5ad0b91344618286751a2134660f785d68e2b204438a4d1790221cd268ac8130e2d1d1640087449a2714642e444078792101a688c64909521ba43634d0f8c9606641434d0d8d020afa2f8c6490be2342e0ce85729a1327b42bd89609a0f06fc0db82869a0b01341b5417989fe156a0b9c17302f2009a328c63f0ca1) (ReplayFast.packedGroup 6 0x1d6e3b9875a8e931dcc3a4473f8ee61cfa394c7730e511e4640987908e87204c3a147958f961e523d2c7cb0f491c763fb871c8e6b205439a47cd902a1f3a3e2c7c5103d1dbe3e2876e8f7b1fc440e470590021c123c5c8010f15140640885008e0f204438347af90221fa23d6c8110f7917fe3ff85fe8f2f1ff42ff45018f9a140222ac7af08a91e563d6845487331e541cc47938f260e623c8c79107311e3e3cb83988e0f1e3c1cc40138e0e004a386c70d00251c2638480128e0b1c140094dc98c96372210bc649042d36fe1578dbe9b0f16346c34d858c9636126a9c6491aa50dae19b836a86c70cdc1b14d05866e3412361c6490d850b0612282c08d97192436546c58c921b121edc33907b519a632386688d93192436440818492020212ec24304b915be325856e9a17192c68545738c9615ca2b5c64b0ad515b6325856c8ae3192c2b84369866e0da21b2c33706c9143619d850c86970cd41a54353866a0d4a1a8c33506a10d3e19a834e82c3091c0b044198c9a10626ffc3351ca918363068dfe9bd30cd46f44d3f866a34fa72dc5e7093e1fbc3e0c7f10f81396614380d51caf094c04f4e5580760ff42a383529c63116c7184e5384060a1a3f9c7c50fe53946295853b0c35393e35685e69c9b082c2fa4e4b83ee1792724c5ab0bcd391e1a28e419a8e172271ec6330d41347627783c48ecb1a44237426984d217fc68e87648eb32c8c1d58b1283170e3c3ac4183837a0a1a00cc18b0032060a106c049041a01a271ac6330d4d38c622c861a9c4f37d42e64e2583a63886696873c8ecf09a43bd87669c231bfc720870099ef1984223473790261cda5f6ccf701e603e45f64cf798aa03ac6064cf3854e0c82672c5a70b4a140c2b9434d866a0d325aec17b03892d4e19c83a085630ac46728cf307560ebc5454b4b96a603cc07d8b4a96a72d4c0778b5c8f6f1edc3f8878299cb087467b842919ca0ac46798e1107562ce2708c3ab14ce08747088dd91c420f12711c67f0d8d38860f484bb02861fec0358cfb182a07dc185868d1c49387e34885ca9c330e241e34a6789e20f123a8ca670ea1373e28781869a0712ec1e24ce5843a339467bc0e71c2133966728cf308520ac41d5821d15a60c246e78cf7078a13d419386a51a061a3c4e14dcf88520ac41d58cf319ca07a41e284bb0ff62cb267ac6bb041e17da672c42909d2339217ecc4d01b90afe12282fd057d33ce21484dd19c91fee1c8838f0d221fea672c3c508513386266846e857b091415e4cdf8d1a1a44633442985620ebc1d18429150d29d607e80d7029d1c8618582e488531c8415883ab0746087453a84290232303c5b480f319c529d639082b107560e8c10e8391071e10a4083811919da303c5b481db19c61a4471344298e420ac41d683ab07460e4470e806b03ee33840ed8a7508522c9c71a8ab894eb0e446768ce319be303a214c06b041e019c0238049085229cc53a8ce5050e1a3c679831d19e910a6033804700921a343488a6f14da33a46f9806b041e019c023804909ce1ae464184b708be10a2679c06b041e019c023804914e629d467a828709ce38c23ecc8090fb1338603581f71c3a0e446798ce7182607a466fc6911c69316e7098b2a97230f3c30d4b8d89aa387a3fdce190b951db626f8e468e6b1fec2ff47218562316c39082b10e6a0e8c3b680eb01f230323b6c30903d20e8c1c88b8d0b961f8c3f8876d1c452e361d186911641061600f81848e6b07a439082b107460e4462a86910b961f7440887350ea20ac41d1872118aa2e340798bec971b0ac41d18bed07220e3c15a8b8981ca00340ea472185620eac1d18b2309aa0ac41d783a307221c845c48b8d16c62e440f483090d1a172c3f187f10eda337c0758b5a99bf0e8c1d782e5056a2d6a5c4c3ab07462c8c5c48c5a99b3345c3b44c5b87462c9a5c4c3a3072207a45c48c5b0b961f8c3f8876d19b235046984cd986120e8c7114c5b87461a345954b8983d20eb41d1839118be317434685cb0fba204439a8b89020e2fb46a08cde9713115c25a806b00ce17bc66c472185620eb41d783ab074608745c48ced171a33cc62d8e130612041c60880eb1c421c845ea86891b9e1cd4408876903b638ea5c4c2b1171233841d183ab164533861c881e90b961f8c3f8876d0fba204439a83a319c20c247108d311c4735e41724d3181d603d45cb4ce1875a0e8c62e8e13020e2fb47108cdf974203bc6e74b8985620eb41d783ab07461a2466f8b89171e115c71e4cdf8d120ac41d583a316460eb41d1821d0e422ca266dc6bf0c35336601083a099af11b4669c7b30f391f7e3ef88130f39313e1ee848c8e43384c08f8d30871b204c39042b196360e3415886911629313613e832085630ac427483c505612e0e19a8b83090d2e1e1fe83ed19a92e0e1fe83ed1c2d29ae1b683c08e4720043914a698e6a299e408877c8f5720243d542b196260e341d483a7074a388c5c18c4f056201d462642b1970e1a2408c806b00ce01240238a670d2229ac5348cdf05623382533c11914ca299c66b8cd9056337cc10784e70d721bf40a982b1050d313e669869119b5313662786911899391e33086f89c4708745b48e229bbf115c6ef4e3d9c261ae424384b1017e048417b841f0df9385e66a83a09a63115c26c86b9090e12c432683cf083e)) (q (ReplayFast.packedGroup 6 0x3f0e22b83a09f8312f41df4fbf8d7217e27dec4c9077d3e0e2758f829f77122424784490d123ee638387dd0b95072e01981ca9f6f379425883050d893ed608c81529f67115c2594fb1873e175a7d7c39f09113eb60238d4c9f5713647494fa98062040c02a4fa78802399a7d1c03503e214dc7d14fa582023bb27d1c05506a612142ee4fa181b6034c1434f9f87323e7669a846a9f37191c2d04ee78bba175c33b8ee69f3300f47ca4f978a6e348a7cac11900cd3e4e34e84f309163e461cf85d48a7f00ec29f83529f1f07dc0354f8d863e05527c5c5b70b6a0ff41f6861a9f130c7c11d4f878e0e1e6a386c07b089a1c327c2c1e10b5a14642e4816d0e931d243f34f838d3a121a0b6c15702d902a60548cd49f0311343c84ea780f63a9a7bfc1190ffd3df608c84b49ef70cdc70b4d33805e1d446994d27805e146c68f8d270689391e1978e469ef316cc2fb4f558c763d527bbc07d050d3dd672e878e9ee73aac0724f6f83ce3dba7b8c50f1a7d3d0e0178f429edf16ac7af8f249edb349c0b64f1f83ba3c7a7b5c1a104693b6e1d68eda9ed3394c7b3c11d00cd3d96281861a9ec7117c22e85409ec316b40ee85c91ebf1f943c74f5d88be0e827adc02f0a3e0d1a7acc5ad0e0d3d5e20a8364971b115c0818b8c9eab05fc12d4f538b5a1e427a8c6b90be53cb61fc8f2c9e9f16b40ee81d09e9b07e47a5c5ad03a1369604586891b493d261f08ec30f6e3a8a7a3c68b099a11ca7a2c2910ca53d0e7678d271a3d391e28b8e469e831d441a24f3f88ae104479f83a10a0e0daa79fc4111e6e15b41b54f3d8f5a1ec279dc48b091218d433b861a9e730e043f445eb88ae104426a836b0bd612c279bc33707021f6a784c07b1e113b0e0168ec29e6b07c402c4f33840234522a0c52f0a82186a798cd3507311c6e3f9871a9e5f0fc4796c37906993cae3c5873880271cec0094f29806a072a793c3b10bc93c9628f8ef69e4713542434f219a2e39d278fc5ad1a6d3c761d887069ca7019c72980689e370a8c12e4f198e521eea78bc2fb05793c5608e811f050d394e1808e529d4713047514f1383ee01a2788c457090d3c3e03f8f0d882e0f6a785c34d069e14ac1fb4f098216113c0704f0789d6121a782c5b103a120560238049050d1e961d6881487cb114422983e50f4a17fa781c0391e030fe41a64eff866e34aa77ec04f050d3bee03d808a9df310341ed4ef78b56172277ac19704253bce25f846a9de314dc69f42b98aca084a15bcd2d0e1109a615b82b904d1168e2b085a29ddf07cc01980549ddb07c402d43698aca0da2775c4f309150d6e1d6855706b53ba62db8ee78b6a186a772c09f014218f412d4ee38c76097a770c68908d539ae2d881571cd53b7e718861b0b6e0e8276ec5b10e0d3b6e2d887909db30cd41d04e9f875a3a7a6fec5b31bf902a603f83da814702a400b80a28ba3036c0aa43498a5e15041a48e31091a17441d04ed78ffe082c10681170226379c683831904713b562ea8b538d3e1a5c7188b530c353b4e17d82c29a3316cc68c4ed187a2117c30d4ecf86e23b12766c00906bd3b2e0ab8d1e9d931a6430d4ec78d3a1752762c51b06893b0e1f083429d8307c469e4ebf8cc213e43814ebd8d12175275dc03b0a8a0d4a75cc7030e023ade33a86ca8d030bfc34086ca9b8714d46e14eb58a0615b2759c067008e0a1a758c3f906a53abe34484709d5b075c69e4eab8e760e62754c50f0bad3a9e22787990e7e03821fbc3e907ee186a752c44d01c93a8e225846c9d3f146c1b88e9e9d431e1c3be4e9f868a155c3be878706bd3a7629c85d69d0f3a1c7474e9b8062029a74cc03303da015274bc51f02ae173471581d09ce700b473943d387a6020274ac3791a7d3a4e35c84b09d231f943844cf789f233da747c07b01e20382043c51f00f60cbc2d6815707321e643c9873b0e923514070816f010e0d1a05ec0b9017a009a68ac0651a2a0742746c10100b53a2e01880549d1318e420145c38d16173a2e0c3e1005a170c2e084710f6e3982743ca691cc13a160ab81d09d0715841b14e818efa11343834e7f8c72152a73ec02b02e2023c28783dd06a539ee34585ca9cf310441b14e778ea616b40fc879100220742386c5ad02ae1c343cc4e719ce2074273ac7b108d939ce2e48d471cc139c63ad87989cdf0e041b3480182be2002736c4f9088939ae10081d082bb05740134e69889a038a733c3ef0c35399618f82389cc714cc2a3861a9cc30f841a34e5f8d721bfa72cc0371cb139763f985e4969f345c2268b4f01c1395668b844d01ca2d3e0078706903f113440ec07b01c920562ab835e90270d7c2f2878d8fe61e32408c03907fe0d4a404c20b00d1035606780d5050d2006296855d0a191ffe105806a8ffb012c036419f8ac6067a3fbc1f903a51fc62d581fd0bcd1fa62b083668fa3012c6f747cf801201923e5c04b00cd19560dd823a8b170cbc2c5464589ea0f120bcc64302f1156e321855a86870cbc1a14347865e0d1a1a0c32f06810d161978344880f1914203463f8c7e195232cc63f0cb1194e31f86528caf18fc32b44098c8a1022358c6410d611abe32086ae86b70cc41ad435f86620d7a128c23d04a10d76198835c85870914161477b87462d3a399c77b0e651e5e40487968ee720243e8470d8ee61c323b8c7730ee1) (ReplayFast.packedGroup 6 0x2c941b8900316253c7622585b11e394466226844b181d445e227810b01c5445626284cf19f5444e08c806aa2230124034510f803600940c0510d85e60b0a885c6030c1e153a759cde71d65442601e8f12a20f193405f82869f37192c7cd51058b3608ea881c235046e0a9c0e34e4f8762393a4f7c5570d5a27ba880c6330a9d43fe866879a9edb00bc7b64e5581e63952785c3871e153a1e0168e869d2f078474b4e7783ba39da84ec1db2139150e1d885429fab0e947ea5077874e3ef274fc02f1d3d17061cb85c09f9f113483b400f8022003a767c29f1f9d3a760178ece8a0307bc74e433386661402730c02d1cc140e617b90389ffb0ebc7fe50af85de42ba7e8c2911fa13be622e8ef8903f03c440f4e419c820d1287ec035069920062dc88009b7f18b46df42418fd6179a11fc23f048243ee2d881d4a1f30dc43d2437f86fe0f0a87bc2f5043143d63ee85cca1e7119c2e3449d889612727fbc4bf1fed43c627b9048a1df18ec2a447db866e1f6a6d8cdb10be543b626d8488a1d700d402a4f2583ce3c92874c4571e45439e1d38ecf21cb37741df4f4981ee3d22871c301042543862ab858aa1bf04146aa50dd9a3e436e3a2875488ef11dc1d050d988220e0474150d780963ce286ac44b08dd434e0258f369c7f0ce471f50d186fa0f0a784c0e91e11176e0f985da9df703a477d4e1786ee0f0a23ac33507da11d470b50cf8096098a1c2c3851c153dae0fb8f6aa19b0cc422583ab0e0d0d2e287834a9d6300e475850cb870a14dc1a74f6d9eda0d12864c03507e20d3221fc411087d431e1c183c2a18b112c78e5039828a40e27b9c2b50b623dca3b2c4bd200e1ec43b2415d866e013c0ae4f1b882612ca2f7c5ef0741026e31e809b1e35430e30f85850ca70a6c32950c18bbe1aba85fc3f504b942b617790ac819702c4065412b817e04aa85ec4f707891c36311870ca1771d1c38450b9853e42de31b825a96af0ad45ab4e918b5a055c74885c88c7f188c31f50b586061b22859c2fb0bed42c63158d6a8e1b367c31f41d380561c32072cd391a2e074c0e78397001a03926c0cd81018942be33886b0a15b19c424b86b0a1570a9412e50a9854a18c412d50a783de1762852c63d013a3632851c1e10b62080474b50a185f6356a3c9cd450f25427e15586ed1bb50bf6154814905f9427622682b520ee38847eb509b86161a3c371509982ae348284bc411096142560258026a12710542b48286a123113415a9077001a417a801c33720050e5618583949faf16c47eb4e1d82323872847c2a304b1423603a8c44a0e7012c3d190730fe60e5c2f1508b88224112844c0430f49395615a85b11ca904c606f813105c5421e3478fbd210b334c237508384163f327c3cf87077d061600a8184a103007c2a68366a0ff17943fac75b0fe941f6281856a872b1a3c172400f8726003c1ca9077056a41ee39e90799a5a075283bc2b501e6039283ac2a104b1411e02587e88a8716c482345318a8614c430d4e5b80ce01a408381f71cb541ce3d1879b0fe61eb424f849b020e1014036836b03ee15542f4507182861f2a837c3a7074a3322836c3a71d8637747de506b80e22a3a834c5b31f86388c1d050678b5a078c15a83990f1e1cec69680e5001a3f92832c4dd0781418e22680ed01c1418607c84c10ecb112c3b2505f9a2e34e407181cf1f1f041c7c7505d8fbe172282dcde702a541662749048989f1a24627505789ae0f0282ac3430f6e11aa829c06702a6011c0248df2a0a31e143f285c6a09f13d41e3504d88360f02825c377069941261be83c09f0704643e54263866e0de43ed40cd88ae3e0a062c0cd04c6031231fc2910c7d0da602783689cdb19847364efd809a3bf2823c6ad0bc5411622b84b0a08700d41a94d8f9b1e195a820c2f7024a09c4192503f8b0a364281ec337074140ee0258364a0730aa41924dc5855237123afc75f04a140de08480dea06b01ec6e950338c4218fa254c4a9060a1b22818ce6312ef00ec1a9497183de3f1a4b7c5610bea08444b4c04b1cdd259e4b3897b12de0b144bb496792ce25c4168896892cf0b2c16c8966a05f28dc1ba8a1c9d37090c1248e9aa02b4054582502d8a2e0dd41a2465b8cb61c0a815c7450e7140a60d28aa6a04f14a471850258ace0daa811ce310d360fcc24750219506407e0398af0a03b03bc481501b87e638c280cc043075e019280bc5671a0940561ba8373160526a617082cf1351404e0168342a02306945754f458c463d12807c39f201b192c32485f2a01701341b34f77806e028c05082431eed402600b801501810d8620c8361088d401e2d583a70e0d401608384050941400e02587daa0031dfc7614fff88960e943c84ffd80860d7a7fdcd3508e53fe63d8846e9fef1ab424f4ff5855a071a7f9c4f7078d3fc640f808f05a211c27f7c69108e13a3e2268e8e87770eec3fd40638f6e11c2030c06300c2062a7f6c7710f753fae39f87ba9fd30ad43cc875b03a53f9e1a187b708d93f962d681d49fc713a41e046798c3e194233bc6770cf20e82796c0391e593f8617886ae9fbf15dc0bc4fdd802a007c0c44fdb841e3f6608b806a9faf07ec0e94fd588961e3a7e9c10109113f4631186569f9f052c1924fcd809601a27e5c66d0d5d3f2631b8de29f8f16cc2ec4fc58cea1b1a719c44b1c65))) (q (q (ReplayFast.packedGroup 6 0xe9c2d59107237a2be2883c5ab074e468457b91bf220e2b728dfc02f236b147c0f58e40a3430e9c19784cb077e1e6c8c98ab2a20f00cc8d08d4100b2015c3ce8ab31536075c07383bf00f600b409b813d056a037c39e87390fca1c8c2e59107011546863bf8dd72341424607990909bdb46cc7098ded159246d457c83a50b5a0cbc8ded1b7229146d6564804b065e17ac57b84cb156603b40f187fb22e537b67098ac923662bcc1d18ded236a2b728ddcf09156546d66978d450f3e46d457b84cb077d46d66a08a9b0a3e0784816c1571ff709346944ded95922bcc8da83a3065e37b457c9181156537b61978ded15ee45cc5594f8f9d860f8407b8ffb0f0537b62d680331a82016402b8a9b03ae039c559807b056a37b43be8d1701ca3e3c06f4ded80f600b48168afb077e083450c84cf1bda2c028dac5ad15e60e8c197879d1ea646dc8da8af8a36f1e6c88e8ab2a36b46d48db8af6a3731a0c16051b7889a2aca8dac77f1bae16b48d0cb8d1536078c8d051b39c262bf28d8c10b089e127a8d7c56906d546b607582b5222d3be633186f880ff01fc77c51ab820612220afc15f0a1917ae19b85ea9c0b16b470251a9881a3a4a8d3c69b090d384e03a8ad71c262b1c8d1cd2f0a3e446e88d87849c272b5c1978e1315a2468c56c85ab03d21a442e591a58fba464c55751a395a22b5c19785ad23461f743f28d171faa2b4c8d28ad515ae16b456890d905621c1c2268aaea34b07742d68e4700063f3c55751a383ba16b470f519f897a2b4a709cad71c262b648cf85ab074e07a4019832f00ae039c55781fb00f60ad48c480e515a61f743be91a18b96404c883c3dd1e45384e019919f15ae16b40f48a0b065e00b47238ad5041a015c0738aaf00f60ad47048adb1bda2b4c1d28e5c9bdb115c35c8e1309b23a4c083811f220e037c331873d0df21f946f64e09861638228cfcd41152d46766eb85ad03ba3ffc73d85cb15ce2bbc344876c8dc70c3c35686e2a337012c208836aa33315841b551978b56172a791c4570d123c8a8cac103091917ae2f58fc29cbb113c833421f875a087a699cd331d09087e2ab85170b560d14720858b0f0a087c72e50638b5a077478f8e470fba000c68b9062a32711348035159a2b20efa8c8c785231f1f942e74f4f8b5a346c72087dd000a34e47a7518d8b563a9a8c5c2f70641309628f8517184946262278f72a30f147c8bc4e259c4a037a8c2c02f0a3e079c7205183899632ba8c0c44f229d231e34888c6a2ff05dc83a513f8aae44fa8bec02f1d891ea602287a8a2f71e1c3d24e858b5a0784742516d8a2e16b40ee916d000a39028bcc5ab1c8145de226917581e6419a8b9c44d229d45c607287dca2db3c7c7158f4ea2930e9426283bea27f16c489f4d2183ba348478f49ad823e1e5e10787fc81a303443cb87831a6a1df43c29149135a2bd288dc7e51a3526b659387e5135a316a6bec1e91c3d316e0ee8d2d165235e47eb49ad9a2e446c6be8b2703ba16b45678ab9135a2c845c68aa101d201ec18482b501be38240838c5a935b11344d680ed0b9a45a619f84709f672e3426a8fb31542041c074807b22b70ad406f511b964e0cbc823cb1316460eac2d6911d1571406e78f8b249a37077468d40d186de034482383751f73446c56a4d8980ea282a3cbd01b2292456c3cb4a278e921732511c7230ed526e60fd85e68f2f2c9c8b68af50f2e2b3a4d6c6890d161db45954797964e19e61978ab905ca2c84226916889a316ac7dc42e59572289c51184910aea0cbc23184d5171a115c550802d01d207a418485ad22d20ad422984511c122cac33084d1068e0f74243868905ca1dc42e644d18a3a144c3cb87350f9220142688679137236244d64e0983d21a3470485ca8ee31dc43f3516f83d237da8b6caf5065e2b3c591916b9572113c8b4c2b1229d459e2278eaaa2cb113c7b7515783ce16b48ab4f6f865e3dba8b1d0cd22c31ec4830515fa19a457622584c101ee39d61f08e74a2b745241b780d0a2b3401c3cd476d8d721db20c1c1b50305455e8ab914481a30344392c07515e5158e2b18724a2af38ac742515583b603ac15a8fd71c42445a8a9c7e50b9945462278eab1e113c961d885ab065e2b8c55c8f25223a1f726fbd0610d2237da8a7c0eb20cd453607b83e11d45452e275848aa293411c80d514780ea2b5a8a2c51f03ce1722823c36d00960d9c2b2904721c5450e79d83a0a1c71f2c8718fcca28307dc7e64d219c56348289fc1fb0bc9406e80d913d9afa0dd41b78b18a0370db402583650f963f3405f830120360dd489e911b80ea2bea80dd11b0249122e245901b091d44f6567837515a944ee5938375167d44e6103806b05ee08da89bc1b904a600627b3c0471ecd44d61cf85d89ca7012c3e581131ca544ce325864d00960daa893c1ef0a7206ec7cd80190486449a898c207022e01b2897c44d08962af2534cec314d23a3a896c3a7074a33e2895c3a707462c72894c4bd09922cf2893d1270406081c7598319037e08ea893c06900d608d402381171a0d31ce1d183a5162d314656d84c915a104761d383a318a103461b78acc80fb011c08e841300fa03440604c6b98e6130c6355125897a13246364f6d82ae3db2782c1571e09448e5969003162944865508ab91e122c8a88fc3a5223b113c383511b86da) (ReplayFast.packedGroup 6 0x6741094dcf8b56179251bc32f146d0ae66d0836f22762c6c02587cb1f9a39bc08b82b89b430dd41b78da106da373c00a803300d207dc8ab8ae121ae2ba26e7cdcf1c5a381c72c8df89dbb37d42e74e59865e16b47ea87e51af938b658b90d7166d37e659790d71629373e703820d1fb60cbc24881191f0613848918a21156e287c2268fa1029e039c15890669b4344ec86b8b1a9963041c3e54ca3889a0f84078846c935f13e4716425384a6028a268c7df077d060e068818309a22bf469d8aff0b5626bc0148033236a2b724d7c32f1c0e2acc57b91930efa1e6c76183bf1f822a6c25d8af901ae03f408c814e8cf332c465185571969134657e8b6915ee3f6c1068ab3089a286450d8fa1065e16b42688af9074a12f48db83be89a304647c184e1029e2bcc07383a320cd060e33c818309a226ba69dc3a7074a44ac7c18b3a89a3134400a8029006616b40ee91851c8e2b845748a699f9a34ec87144d1865e381c5348da1225e13441d2916689a313441d38b3a9b432cb458a912d00963f3487191c51a7706747374a699c0e3e0c51bd12b163a2c548b58ab6935f0cbc58d8b451f060e9c59c91bf16623f0478e879a830719e44d7832f030600540198f9500d207dc8e383a516d2373a0c1c679135e060c1d282b121ae3e0c7e681f72385060e7038679135e0cbc0c18a37239234ec5964a378cf226bc7038183092228da4d7c20d1fb628ec51e8b1b135e3acc86b87cb167209c45b48b3f020e2cc45608fc114d21e7455487370efe45f472c8aea8cf33b746d083a30cf2005401480331f2a37e42d691851e9e2b9487f8fc09e9f07742768101065e16b47dd918507ba2ac41a1911d0ef937e68e381fb167519e61d1832f1c0e37e4268916f07462ccc55d85ab03f60774227911d0f1e39c433c879b0fe600243c483bf23423922268c32f16762af459685ab03f611348c981dd1ce21df43cd84d1000a0efc23483429bf30cbc08c84e11f2a444c01e804904260c0c25b84b5080a11241ae8f530f1136865b48edd07460cbc6d08183002a00cc7ca806903ee471c6e7d16f1b9d060e197818322de08347ed8a2d14622aec75985ad04e2447c3ee879b1c0a0efc34484bb09862cd46f98df883070cbc0c18f4f165a44bc573851f1ec13d3e1068fdb023213847b3911303ee373c1979157233a284c50b879d1f420efc0a984c91be62bba6e7d15715c9060e1068fdb1b9e0cbc2d68183225e1c1c3ee8d7c83070774197811909c2444c0fb8f4f0a1e060c8e5c64d0c9212da0c1c20d1fb6060c06b8fa1140627ec22680f120cd060e7ca801f1ece138408c8fdb02a6472c0c381bd03060c8c30486130d4e1db28e5c20d1fb6090c14f8eb29b9f28b45188b2d1d663e8408c84e11f2a444c0ee81bd02a6007c0fb829f1b9e3d3a6d0cedd239600540198da100d1472e5b48edd07460cbc51b91c9a2de47161978b2f1576145c2278f60946f472469d9113146e36860fb91c49a770cbc59b912f0a2e3d8251bd11303ee3e5400f84e1023208347ed81dd22da3d3c51c8a370a1e3acc7d08d3b1b4147265968b2f222607dc8b651c7a2ae2b9a8e2d15722da2ba28e1d16d166d47060f486910b9d468624a835c9dbb0e8c1978edd23422d148df8b3108963f0476d879ca37f381c746803303ae2bac560844f237b07ec2d891b382ae39c28d0cb69166212f48d0879d077d46867ed8a3b147a083475987370efe3b0c554803101fa0154560827103ea396607e8a3d1476396403c8fce9dbb0e8c1978b39023238742708f95166226bc5a28f6700922b0422691a101ae2aa47618edd0ef9468651e8a3b02a6053c6f980fd168e41b455449af9c3a2cc42708119147a28ec7ed820d1f423d9c0a98df3168e1a946ad8ac109921a3c15a89ae9edb146c0ec8f6c9b4336840a9465d850e060c32e85a0a3031a44079846ea2df112c8b3cfc11ea61e727e0c3a51f81085e3758216a1cb43947615063889a419a823c2f50645406e32384448f2b42dc05142e585ea084a068c0d10f2a0b927d9c3451a8e1732709c5ab218934861858c5e98b7163c1b547598b560eb438346798b560eb43c842e585ca1e143f28af5164e19e43ac8b2907620eb45918b1321a6406a3acc7e5164e3c7c709467985ca1e145938af518b60b943be87850fca2c9c57a8679065e3c7c59290d7208d19e617287851a5a1f943be8b2715ea2b3c3c38d17065e16b40ee8f1f0e0e2c9486b8b13157211345908fb3080a0ad41ae80091fc90b9657a8acf164e0b9433c8005005a1d6459483b1075a2c8c58990d31a422c923accaa107222c9c0ee875916460eac58990d7164a3c7c3ee8d391af207523accb27171a2c8455c87591c272c9486b82b08eb345b483181f7020e1ff41584679964e0d1428b8b250cf22ca41d883ad1646434c5894679964e0d1428b8b250cf2435c3ac42e5964e2b3c1979181068a384c28b8b29164a16ac1728b2322de2c846a09166a3034684591832f23022ae28d0c02d15422e345908ab9065e45ca8b3cb231572459c89042e5964e0cbc8698ab905ca2c848b5c44d220f07a434884d09c272c9c1a28517164a2b3c19790d70cf22c8c8b58b268cf32c9c1a28517164a435c33c43eb85f21b2203fc3eb00fd37b67f682e88f2b034470991b31bda441a2ffc7950bfd441e1978ac915fe)) (q (ReplayFast.packedGroup 6 0x155c016836f075a0cc43ce87a30f361dfc76d87f30f0e0d0c1a283cb0bc643e41ad83e30a2219bc24c87a88cab195411a82031a991f7e83b87df2239485e34e85dc9e13042c784844f093d1dc607a824d03d61a343b8520784be18ec9035215855e071a903d0a904be096415085a10c0a09bc2b94e4b9c96481a909c07b056a1c143aa91f4a423077c9065207959e2c9c0f8805b00b200c4550920381ce2ae47b5c1df1817093403d82b523ea04c63aa87570e461cec605813123ed3d2e0ab87471a5a05a47b58f049c97392c7a583ad06622b1c6a08ae522e62ac27a5d2031c96481c1988d411a9e1cc4073920b06da0dc48328ad5165e2cdc3488f4aa41f2aec906c2b523e9481e901851f1c9635040f585ab075a2c8434885cd0fba395455c52039c962b2c1d683311a82457e58391731569392e9018e4b159e2b1c3988ad506e2482a725d207241a1cc42d583ad15322ba48af802d0a2e45c42ab834503ae1e1402c87f3002a392a906c7310b56482c1b8915f154d482e28f802f03c245e2725ce4b00d1457e1b683711fc64194597915f166d482634590d4a40f2b8c55081e102ae147c017824d02de1d0469c8d7921f5480e5658b0515be2a749018331160e03dc3488f4b240b478458452039a3a3f8c1c48b11161646760f080f5049a1a3428c8771a33a1dc42e741a9853606a2900c69108e53d2e78e87b11cf53b3631b825e8fdb16ac1d685e50fd61fb43a9878b1d9a3d2a8ffc1e120bb16b428c905d077d47f6710881ca3f714142de86030a951f1e39f87c6a0ff16c483f8f04a3f3184435051f7805603d41268088a3eb055c87d507b889e03bc15a81570b62077c83d881ca3e709340b751f183c205b2233c467068147be3f587ed0efe1e2c1a280010f4946860f191a0a3db388406f51eb80f63dca8c3c02f230d47a6305854ea2030cec1ce85d92202175a24fc7370f7e127a870c51b21c13d060178f411e0936ce3038db2a2fb13b44f04155863e13cc0aa47518ea245f288ac4cb222927362668ce293971a8430285bc92b327344e5857f12b1479e06f80e3001a47961cb81d4a3c7010c74f41b988ae36ea0d9c1b903660a1a8f0c4dd0789477e137826d043544a61c0843e872344a459684c316690e3e1c78391171143b622b80ff21d947763ce8fc0a3b71a3c719443f89c210fa8ecc10b16b5475e26b83c4a3ab0bcc11c51d38d1e11ca8e8c1f70469473e17c85f6a39b192c32385a48303090c1238180a36b011c17b91b4a3930e247f151c7a3862b928e2cd070469470e27483c4a36b3e6c8da51bf8712413a8dbc38920c946d60c3836184860d822b1c0490ac5468615a8fe5001a037a8cec68d061a0ba28c8cb2b06de2c7a8c2c7dd0b9145c62d58e46a2df11841d047518ea23c128b3c37d06cd3ed66fc9178840f444c10384e10232472c7ca80491f6945963ce8dd722831a348cb4fb59f423acc18c8fb4a277147c7d9512d89860efa891c51f0b91447e1d98706a23b1a2c8cb45a38ac23ce474185a30b4a103c29e866719aa36c477e50ff8f061aa40484e81823612ca686ce811d8528e651c8d0ca1ab16ac2e350938c9217e26fcc51f0a2e2ba2235c39708d51e5606b80ff07ea1e546fc500b87123fca720c5ad1c81402628f91911a5d168e1c085a29fdf1a347d94fd58f3a375c8cb4f758c8e192438046ff8e061bfc33286bb1dfa0d9484983669e9f3bf43ed42098ac23d3c80582091a0d0b0e16187630dfd169e79286330b4d3d3e2b087e90b4a402c0278663050e082610486bb0bf13c962d385a50a061542788c51f0b9936e61f98db899c31a2c67046438c82190c2f14e978d7a1c02743c4d71e2139ee26090d49cdf0ad40724e598b5634da1f2c44d07c9395e33084f90e0138b61f0844b1fdd37e627683f5091d054606b84ed01fe123c0a890b9014529a60ce85708827104c8044361853e0a1a06dc6670889034606d8af501b6034455c42b9889a3a1a068c2b906c2034406d8a691bf136860258da09bf32ca459085ab03ba07ec15a80f322e235f2534ce071c3a00cc5344da186ce34ee7e6819d21c529a65948f25164526be0258a6886c3036c55c8af501b603441b0801500ce34ec5b480d086c30344703836101b62c9c1068fdb1b42019c035804703ee2b8c5148a25164216b474b8fa1135e1a2c5954da181a2381c06d8d3a86c3036c0688b27041a3f6c19780331c0e34ec3e5806705620074023917706c134ee593832f020e04640f48b231642113c0799067056245040c54a6f9a8e39ea536c3b122390d866528a6f14da3e8414385ad056a26bc1b08ce9179e03bc7044a37856a3f5a1b0c0fd1cad0ae606d8b268307112c3c98ec281b70344197818306da0dd41b780db057200547ca8afb15e62bf45598af91cde435c7e683a5089e155457f81f7022d0ae67038afb15e62bf457b804b21ae3e0c7e68367225e2bfc69d81f70aaa045e2d58f7481b736841b7836d0572005400d803300623e5469d80db022e2c5c58e8ab722ca2b8206dcda11a763e541b7836d065e2d14560913b163628ec51e8aa91672113c73785650abe1f2c7e683650aaa379c083811303ee103c06d86671eea16a41b08b31097a11ee6518feb1d1d0d86276810109160e8423d8360857336841b7836d1c0e0ae451b804b022f1f2c7e68367022e) (ReplayFast.packedGroup 6 0x284c0c0c6170c12091c12181ed00663ca40c0854903110d662c48a1d0a3e185c30485bf02c6154450581e10b5a09141218359145a35042f1ca0313f60ad4126899286b3287428f802f0d220d647d98a33205e434c6b84589941614540258a1f06620e8c2c48a2d22e6280a2c4c04b143e0cc401e81e102ae350450189fb0adb0ad4015807b056f0adc7f24515866a00d46f8418183da00cc0c04507848e090c2a28188893309340ef896a88ab0ad44904407870e3bc20c0c1bb03010fe60188f3487cf040c74d43e59dce1a7c2ee43cd8a6a3b7a1adcb0906ea2cda1a8c7dd0f621724236850f07ba0d421acd0610d2207ac713433381f2480218dc37b1c1509a6283856c849f18ec30d423f99d2130467841ff9a9a3ae2003c331000e07fc6a080311e6a2b3c5688ad703c61a448d2919683ff001c1d683311a8200c479a81ff1e52355469e80e703ae08fc18d85ab07f23ac487e850f06da172412787dd15ca34e4907424f875a178a0ffc00700623cd46a083ad049e09a490c81ff1662132c1df879b1caa2b020ffd219075a07fc5838b2f03c60002134c0311e6a35041d6833104d22c345988a3d14760dbc2d880f90636075c0ef8aeb1582395415a80450f362ce483b8f670caa2d1a18dc0311e6a16c46a08b311582113415a87991ee61d6c00690fa84d335041d6833104d20dbc8af426983fe35045838a31145a078c8c38ae503da2aec8a7844f165a3d9c32a9213166a45941df424f800e00c479a8d41075a0cc411fcb21164e45cc55c41ff83c6178a000d1711cb200048bd87dc834f14d481341a3820e39a2066c6891e0d01162278eab222d001e1aa87a90396001c0228ad703e234f4565836f158e2a5c0ab85df049a077c694851b15aa481c4b64045800e072c563815703c22b1c54b802b049a011428785190a3e2b5487f8aca808b3bdc3a4816e800f072c3d480cd0346069c0038f13008a355469e80e703ae07c41f341399ffe4772022cb0d03e2016c0738f6b1569001e1d6836f005e001c5548aa703e216c42ab851b1d3a162c3c281a10fe647442f24007805e0dbc0ff85571d3e146c74e90e7027a001c02287850efa1e0c26784c502721c2c3c386a90b120d6c044808b0c7e1e9c20341ff83fe016c0738f6b157d07fe0eb81f1167e146c81641a7875a0d545748a13142a284454c8a1715d627f41b9849903e20cf41df914900b20e2c2678ae7027e00545778f69063626d20d1c0cd03961ea41f281a3154e078428c8ef70fba34e48fa82b51529068e3d481cb019a0f941ac81a3132a1ea40e580cd06b20f940d1835521be14520d1c1a306da0dcc8648b0a83470d540d18d550a29068e0f0815708c600ac2d583ad0662039c34189250aae14647c2907f1dee069c0d181ff0fba1f8469c87870f5e1c1c199874521f608fc3d2835b0c8605bc3398045079a1d9c127826908a924960f08c0b157d1a0e0f084c522a2417455f45158b7e0e2c1958b0b0a32271a1f2c35915d22a6456f855706e6355469e80e703ae2ac43f6807b056a07dc034806b007a041c3d28f2b01bd0d661b78359189e0f92066c0cd0a2a1a0c4924f1395523b0454e4925820a24924fecadf1d822baa341c515019a27f43418aa893fb1ea41b783ad21ca27f26d2c01500b127f6066851516621a0e0f8810500b5145606681cb0f520d6428a90df153914560e580cd0f520d643418515132b0db44ca8d3d1a7e075c2878ef70fc21d144fcc02b02ae47ca4cac3ad0662457a341c7a9039603341ac83ad0a2a04146aa86828bc7132c2f14683960e132c0f085e38d223f541df4515a1be2b7a1acc36f06b20f969058a9886b30dbc1d690e524162b92066c1cb0f5203341b78da50a2a0dbc725802b075a0cc455a81df240600f41ac8f1320fd03360e580cd15320f9428ace4b15390f960ef85b113f227f41d68331005e2a5415a91f50eaa34b46a2878f068a0d0c290851507c903360e58683019a178c492cd5500b607c458645e381ce178c7b58adf1f462baa2f1cab51f462b02066c6830396033402d81d703e22bac07a83e798162b02066c02d0d06072c3d480cd0f3a1e8c3bf83450a1e0f9c2f18ac103e209340ef8f4a8bc7039c7b543e795622bac1f382b503e217742678d61090626aa066c0e70d06072c3d483ad077e4524267813d026e0f9c016824d0bc60f74066807b23ee1c7c68b915a819b2b0456280cd15790f9e1d683311426285c5588aeb15de16c48a881f10d3a2b9c02c85dd21d2006c294853507ce3b7a341c7a90396313c341879d0ea636949068e4b15691a0e62783ad06aa177c1df9149026e369479184571c962ad412682b5240e21ec4ca892507421a0c15f4f239c962c226d2ce4b15bd313e1d683311e46016c0eb8da50f3a375c3bf8edb232e404c2248c4e9b4b075c07a83bf229212ec09e81371b493c8e2d583ad0662486c3ce8dd70efe404c69783dd1562078c8a891971e462b9a90dc0e7077e452425d813d026e078c6d2c02d230e2b9c558845700f60ad406f873d0e721f943918da5232d48360f5920ca4330dbc1b98b0aa427133c2658b34a1cb132c87247a995422b3c0e587a8a407055c90947a995c61ea49018d54a23b0f7487e50ff870e34fa725c3f1070e43f23d4ce4b15c519560dd86548bc743fc1a1451189aa10347db44998b62)))) (q (q (q (ReplayFast.packedGroup 6 0x2fec0398bce97f72d2c077807318192eee5dd80ef17f546ae8d28b4b00e62e5607d80f31729469607d80f3172d462e5448073164145ce55c807314f50d86151825706c143b612b82a305ea0d8619090ed06c1153603382108a1314242a683810ae5378e17b81249b1f013c8d74d098fb2156a662c1cb211d06a60c781a9053618846c7425b800e2b3212bcd090546096c12b91731d3127b632386490df1257e347868d19892566101911084b70a8c12d8de31d31161e4f689590afa161c4af517b8c920be41b05173829203724f6c95913da16044b0511d8546052404a80dca1db180406b825c93cf279c4674d09a11e02546a749e78b0a21524aec95d1a12279a85dd13d1615411626f86f89e6701240334f218546037278ecfc108da0db488e4e218066015a6aec44d1ba612f47904cfb82ae42ec0b64cdf8b760e821b4c4110fb636ec08d836898df0ffc8d54c6387ea43b2612c0331c0d305e6d88fc486d30da477e80db9f42036a3b5c177216d16260ab82b51a9a0b8c11185890ed5301e33e86c297e716b483c49e9865e3c7210cc197043105c626a845708221f6c6dd9045024f0134093416b89061a92002c171000a05aa49dcae5165e069457b407789ea412201cc9e9007224ec348868d1aa200c479a8d4100b2075c03b81cb078a137427a8cfb191e27ae15a91ad02ae38847f249e9807224ec348868d1a82191460b493b80623cd46a0803912762cc24e4c5b11e6524ee347872f878a13d45a3407780ee318c347864518e101de3228cde807327a439789c900ee1cc40188f35039600e4586893b0a320ad4603493b856a2fca499c933137604d449d4933827e04dc49949e98e62356c0e58d5905f526c68b98c428e5f1cbc4d849db8802410a4eac6031ab92726398872f00623cd401c81cb065627a24a0c6150c1e1182472c5ad02ae173471581d480ef35440e580311e6a1cc403b871d067a0cac39789e88e3b0cf4612917318dd01de39880311e6a072c19e832b0e5e3544041916f22f6272438e807712811c7609b812f13b610dc4724077843a0f141db84dd086a108c21b812313d62754472805d053a02c4064871d00ed45ee39880311e6a072c6fc8aeb0a362cfa8b7c36d078544ee017913a93cb180c30785508a1700940b086150c1e142c8b7495d93ca25742bb895e93cb16142bf89e4a2e745ec613851b18891cbe6a080311e6a45ca38ec71d0e5d45ee28b8519183945ce32286a497df125c5f745938b2637228b2cd350ead0bee6ad82fb23a9457e0cd850902c1456e13d826d038144a64fe87e69a3747c43a48d1a8f7727f43dd4e818822035c270807f07023cdc8948e79088a0fec2af86670c363bf422f8e80a29f16cc76c51258bee17cc0ce856e8f8f3a3c3e3849ca22f0e0c8325101806a3eb47ae4a3f99aa28fa87fc81d1fd6328a87dc3f321d13d7619a8f5d1e15439e71081cea16f0a8485b50bf854a42fa75ac58d1d693ade1818eb6a1cb163c75a498d85be0b4c4c650cb858e0b6c16b89968ba313e42e8400186e2000284cc3352201158e0da856282a30fd40a850958282462a839c4cb2249394e8998e529db70cc476d47f1876a1fc2816c4db205941860ec90988303352c0c0442f8c5210ba787c45d1e1d29ce0098a729cb70ec472d4349866a0d22043c02d010d41761d890729e770e7c79d502f8cfa0e8225cc4a9216a01aa213c427097140b622b8fd2a04f08347ed8eb28ba30c742e84f278b563c9a3acc3310eb1404e1be90029fab07d469e43cd8a520f323d2c0350f493eb62dd8f0a9f4703f474c4f859012011c105913923893a2e07e8e8a9edb20241068fac9ed718542a54f6783e6175a7b2c5f31b62388a7a5c03521953bc61b6904e807300e47784f2b87ba3eea791c38321911dfe20d836288cf145c2d5832f1bae1dfc3c8846721a91e36844878d1e27155c2d583ad0bc93c0611882a7208d3bc61c18f009dd70e0c7f94ee1809e09a22f6c5ed033a09a276fc69d1dd53b4628790429d57410c2ea83dd1dc139961058e649d37140c1fb4e5f802a013c75a834e9c1716ac6be4db789ce397a6c4c45d08be0e7c35c8fc70bae17cc34c8f64970f2e1c51f4d7189be37426a6c2b501ca33c63b482e2989f066c284856e971307648de442f851e021412840b7816a02dc03340b9883e10bc1b240938172024c1e94a3f866a3f0a519c0690602019a1ebc69d1f8d02ee1eb80bb010127f639f875b1711271e7d0811b1da236ea4cac2f30d0d26461ee808e91ff012c1b34619802a2022009c6190c120d640098249147623fc2018d4b143a091412189fb142628b412683e114060ad44c848ff86b2352c12282430202284c4fd8a03049a0ad407788fe849300c407e824880270d640098d5113f5004e51d83590a2a141c6ab8d3d007a284c0eb8157005628b450182b50025264e03d81570e0a1ce47e7401380f6003c009881e8493090c1248db692d70e042b085a4924b06947b64921848e092419b90948f5316cc7e147a7870e382a3d2c53706f60d3a385c5370ba91a0e12282430ce721ec32ac2c51115190e2e9855086b336241ac4507806a07cc28343e787fe0f9a1acc35913ea01c450545898e8a05a21acca1906b2282c51d8d4b1e6a07c450980150062016c40489fb01ce28fc0ef8c0b14050d662df8a1906b2) (ReplayFast.packedGroup 6 0x44b46a88aaca25b020c89c801b2259162615a81570b1208a4112816901cb03943a05139a17a0cd419b91911621365e24884188ca302c46cb46218c421942896ce07155a2b1459a911d81de447288fc335162144760168c3499bf117c66f50ed8c0e47e2870c04321f1415622584bf20a9430e1d2912ca1772ccc544880915ed42ae211836aa12f26d46c285f2a11f018c730507f802a103c1b2503f88be14c2538c01314e1406e64f81f91701405613d856f1b613fc66b1834e9fbb1b042fb4d81852a36041884fd18a9e07bc2a44edda1fa34fc1ee850f1dba11c27cec32f0f313e4e6ea8da890270eb440946e78cea18ac37386a08b0b12146d341ad853a03142c28083035a058c12c4f8b8cf61a9a7b1c6210cad290e14c861f0b0a195a118c23114853d0609b805f16c5154e24285529e430e9c8ac4ef3854e08cc1914e29829238a2768c2a704660c826cfc2f5045e0c826cac26104ca0c446cf90c294273bf41b548159b2e195a036c81500d9128e2518a12818f3f446ca80c6819f0a7c1914099819e02624e7c64b033a0a1a4dac5f3033a17da4d3c9b5139e0b2c4d34c4f989e15bc19d80268bfb16cc2f94527899a474a292c5250bfa149a0b6c02f02d930c60178c3097f700b45fd4ebb8c9a406a754cdb71a5505c68018170891b116c33b848c8dfb3aa476f46cb8d961bf2754c1a71f253a563f58e4e9d0706948704e4787da38c48a14e0f8c9a192c1b1436989da115c1b4415f8ace057a6f7ce3107da335476c412984e209b409443618c4212541b04d0f816a0c146874db788b20f326b1cf63229d346e2d681e10b91346600d805899e70dc45fd4cd78d261a6471f4ca988961a2c7794c3fa2b633ca12ec63704b9124e0ec8492986b01ec22683e11d861df43c18d170d5234d47f84c338cee383a618c51b02d92fee2d681dd1c8d05e60ca85e102f1299630f903e812b02548474a5185ee04a2527c3751c8d292e1f0832f08da1ec43da87071a8a16a47548e6080ab07c402a4a498896447a4e3c9c708890d2e1ee834a948f33543198b8289570f54255846094870a9c0cb81c09477117c35a84b4947311741d047ed9466084a337ca33024917fe0fc916c8ad3013c2b483668ab3335c1df45218aae124e0fd907e88cb155c0fd87ec87970dbc1d3802f065e07ec83085b120fe2e247a087551a5a1d4c2ac85211a8a1e8c3f58343077e179c1e58465092619bc2ff45c38896170c34584bf1f3a1f8a240c5ad03c6387a23ec48108fa12145c1447587fa11d22b1c20b0ac606ec404806b0472005400f91b4836701a40238235227206ca50ec2ab0cd1284e17c8e228813117c25843c98c6242aa064c0b1079202142048d63019127ee6038dab0bb1176e34891968a8b3bbc2a28ebb1f1612142ed495d87ba3b42306c997006e2872123c31f1b6d06262ea81ef0a9d06062d883ad0f3100de0c08013144a1cc450c86170c12265c01b81cb0a9d00de135827704f209d451c81810026289451d8a19048e090c4ae81c703de3f7468c81890bba183401b868913f6459c50f8371142612ec27b84e914163e3c5164a138302004c1e28a2492bb06040098a2504d609dc13c82751472185c4ae4181932e286430b860904ee09d413582790b7e06040e585511426071c51c895da1a215bc4ae8a43086a0f12509c7310301178e2d583b50f3100660dd801883030604512424983c629120c0ca190302284c28f8a1906b206044cb86170c1216fc2a882490bc529160ab851f0b5a34bc89d8d290f0a0b445f945e3848a090c2f14a438c1209ac52545e58b5a15541d385e494071ae4708499783a6286248ac4df212d152e2ab907e83a7074c8638a2487770e0c1e34393856a265a0e9c6170c120d6400985bf140634f401a85151aae06046a8805703ae00f407383bb122a3a54287854b06f643f41ee8a2d03a60e941d483a7148e436452441d380261a442d685cd0fc634d4238839303a524560098a4314ca293c1d4891487770d6401a805701ce34f40eb81811aae004c4908a4507762992501c03503020cd46f8803d06b20e8c19880131c0e35440e9c9fb140628b40e98a129497413c3344a45806a14546a88d57124200f45278a4b14ca294400781d2923b143c77b491b8d5a131c49e49178a32346a48ac00f20c5244e69e89118f4e07d247ec1f914890f3e6f7801506f63a0c2dd834d069e0f3c72846c58bea1b1247dcc33187e30c247cc6871c7d23de19a85d90aa1205e0c981ae854742ec89e901484af044423d409984ae0a8c04c827b0642035c12b82a3013209ec190814917f50d8636a8816835320648574099a23a02646a08bfa81370a6c8194099813236647e48d4e81333c84876917b04ae02641938149013624441938149029a0a8c06b908f04ba058c01986310c7601540bb81a911fa0d8447d41a991ee0d8448d88f9122e16140d448f7922623dc48a81a9844606a21b0c469166a1b6c368891c8133090c1b0827f1be630d404c8b8b9716015a61ac2a304860d8413f8df301b92e2e04a810496cb30d45b2806f00e631625b2cb8b00ea2d9261fc4c1097a30ba61acc3516ee01c465448178ca2205c8574913922a244c2c288f698073d542ec4beb97d630fc0758c0297d703e40798bea9e43039c6a78f2101ae039c5fdce21211d2eee8d58bbb1696)) (q (ReplayFast.packedGroup 6 0x29c20f84870a49029e324839b004a008401184b3018235cc1438d07033d026616781b1019e025400d8023117a026404f80a7029a10cc31a86a10cea0bea04cc2cf010606c409681cd0aea006c011829f01323b940a7883302c60bdc191821d037621540d5874f0e1e031217dc8d50daa233a167c39b05f6033c35284890c6a1a8433d8d99107621ec167888a85f7025464783c910762344170887a829b025400d8023013e029c0a68433191d06c600d8059064e06c40e582fb21522fa217dc01b00ae06c44688095191e233c36788d505f21d8c767822f91160b4443d41b1819e1a94193822f10ce33f411980950036015c6a0816b05f63e4c45e83c51b8a21140d884cf1b3506c619a8c3d0362453a2cbc39d0b030bd48e7457b845e0162194c01b00ad062619380950036015c7038dd10d4a06220e6c5811a3208bc4338cfd04660cec19a83370af607342b582c70652232a2c0c3270af7033c04a83350036381c29cc6a50a4b257c46843298af615fc462862d143907361ce833b066e16042fa81cd06490a2646285c511a109464f388c4839b09bc2b740cf839a0cd40678b0a8313062412888c30d9e2302128c6d50db6236a0c4c8d711b21b4445f40cf999a06242df839d066a033c2ea82510556165c144827514b23fcc1944289873a033c2ea853504a2333432381891c7e0986155839d0736427c4ca832284a3033c6668189012a323c00d8dd100ad033e00d8059199a06241ce8335019e0aac84f904712e217dc6a18866819f062466687f914c606842e98f9b039a16fc1ce833b066e168413085731ef20bd482380cf04d60a241548b5310f6231419a833902ce189c29287d30f9a1c444028251010614e44588635080514e604286571069098653181a10ba63e6c6668189073a0cec19a801b00460be433a80cf064614e413582a916a6369c05288c510f620cc4588167109506c615a8c00835706c413081aa8a73009400d8539030d350e80d820103f62db2531ca63199b062404a889d066a0c2c5784a6390aa0a9c531818906463d9c0c482a71b5d29660098a5894c7073419a8b0a92e3008403447f984de350a2c0c39d06760cdc80a41cd8aea07340c4833b066a0cdc4658dc90ade21540ce886704462bc20e6c5810ff2362c0e646c5854e0c8a280c17b038507362ba85010b021fe42bf855503122314467889d054e1b140e681c984ee0722362c095073a0cd42ec88d102f61b3c88581c311aa09ec0cb86c48a030e748068500839b174c42d86331c7e3c0433d8867039a222a2bfc57f119d1fe62ba8d53055622722c0c575012a298c32387f912e2354c666865f1ade15ec46288550ba6160446888a90dbe10d445e457b8af62152531ca631b1715dc4674a6394c6233a666c2af1aa5298e18385750b7e025419a83390c9e1b8436b8efb118a22f446a85d30c9219d484c853104ea004c52c84dd0d8d295e32486751c7d212e0428bae84e718b42a741ef8716212a0c4c21d04e60624306833b073a140466685d71daa17540f78a5714c623142bb857b119e35fc42a4a638a0208743068d8b15d1295e139818906760cdc2b588ca8a030cdc19d856b066a295c52e850114c5333604a82730312346419b833b0ad60cd47e885d30c5a3bec6e3823319fa219c1638b7f919e232c2bfc57f10a90b1e666820116fd0626139833503120b1c5854dc7873a17641178efa83130e74806833b066a0cdc3fc89711aa609bc157865f0ade38fc6b785f30cea06226b7c33b066a0ce4887854f1dcd354e1ce8dbd0cd2296e31685d492e309ac3048668858f25c42aa839d0be61d8c72685f5119e222c2bf8855045a370442d82c7113925c6139821d0c1a0e74806809506760cd419b88cb1b9215bc4f3826f04f626d44628a5b12e2323c77d910b1b8e354a52dc39d06762d4c6b745018aae232a139c095073a0e6c19a850104e609fc3238649201a298c46a88cf0d5a1b5436b8a5b117a22747018147064914060f885009b170254462911f113a450c46786d711aa19d43b18d8b0ce5450e854862b10f638fc896c67b0ca9447e11990b910aa059c43d4501843a18341ce85010672175c2ec8dc30cf6216c44582c7059a227485c887a97d3234443d82d105b2222c44e82f317d13bee46888cf0dba227267ec021045e01a2647c8bd11a21b6c4674c7190ea1b6444046d391aa1b4c4684be985560c92522c7370ea64682099cca31df604cc74744278736109c25a4853833215ca04ad143165644b404a8853113a21de00d8f35064d214e04a912d1a3207c443b4095812a44b442983271139231e0fa805890a72d1c88f83350036072c398805900ae0cac6fc81d7078a0f0c8e1816b06da231c6474095812a072c580912d10a521de580885386122b6a04ac731012920be31e825e812b447c00d88530072016402b81d716860cd4195912d066e2bbc28d8a4518e22fa409d8877012a20ba522cb1f06e22912429c33506562c040e28b4322b233f44295159834a2bba67ecdf919f921c643882d1110521de126851b10ed450e00d914316023cd48a18b01066a006c19b80590396075c58883b715de46445228b46a29f21044448133104917ee325827f0506192410885fa9ecf0e7429c8f66a28744b403a8adaa27300340b44cfd8a363252647ccfd148a323a896c3351622) (ReplayFast.packedGroup 6 0x17c42287cd00be21140cc833b066e15bc2ca859b078a0cd432e82ad0889197647e862e8b3722f41de88a8836b2344053833f0dde06d42cd8867078a008403480ff117a18fc0fd820100362dd425e84c516e6381c53e459b878a008403480ff10ce22f433c863e836b2344053833f0dde192435a88670b3a0f14153802100d203fc45e863f036a017c42280ff0036425402b41b5917a03fc15383c511961fb41de88a9004201a41ce839b06760cd400d8339066e07ec3178b6f16da155c5bb859b0baa23145bc851f16ce06d432e8057212a3c6a3f6c02100d219e610081fb16e118fe00d8679195a2e3c037805f0c7e317233cc33500360ef433c8b7b170201d453e8e071aa22e4c5af911d16a919e600d807300e2017c61c863f908a050402b459d86760cdc429433f844a0cfc46880a701fe19145648af5004201a41abc07115010896433822511390cfe46880a709f203fc010806911a2029c6ec863f073a0cdc38183570bea2bcc053870306ae232c07f859d00360cdc7038d510cf20cfc45884691179167619a801b0b3a408402c8d5106de45fc3afc87305b2224a31fc0a7073a2dc431f870306ae17d4656820110cd18fe27c80a685230a443af863e8f9b0ce419b80bf08311b9e312861d10f91b6e00d8e2900ad15f62f08fe08af715ec09d813d113115ee413813f105915e63f6821485bf034457842c788d2462a050c0a70142236a15fc33706da0f0c89e40ff866e0cec2bd80ff0aea372446888cb014e0b1c4678273118a15e415f4273873a0cec19a82730c5a05ec36d42c791a2029c19b833b0af603fc2ba8dc9119615f415fc22d11510aae15188a8845b0cd419b86e6829f0afc42240ff91a215ec00d8059046622742bd80ff0036016411980a70596198415586fa81ff0e7407f85d5167e15ec16f80ff11a223141168867066e0cec6e4839d0bea00840348335058e08cc44e8df902ee053a16fc0ff073a175459f82898512216a07fc8d1073a20143e685d910b603fc16f887a900b23442bd801b037e01641198f550fa7053c44e47cd8af60cd400d817b1e6a0caa3b2c31f1d7d1c462ef8fca84cf0a64133818f10c621a409e88148af7234436f88550e22029c330857b0df2087405386610aea1d922bdc0a70dde19842ba821d06760cdc2bd88cf0c3a36440c681930ae6232a2bdc39d003615ec2fb40b5816a29423b2c33b066e233c30e8d91031e064c0a688668e9f0b64165886e816304ec0588d7a8e23234405386df047221542ba86cd043a0cec19b87110df617c444e88cf11960a4c30e86530326368a388c8d1014e198436f46ff8c8a029a0f7c645066a0cdc15181ee8dcf19141c546df91a2029c3228335066e0a8c1c588a884e70cec19a82728db717642a4451188b21442369c39f1f6d1b4607d8e2c851f0be414742ad855a343a343c1db146d151619c8a3883030cc40c045078a0e151232bc2db1319142614e8f628337066c28441b989aa06e20b5c6f502d5128e37784a2842f0be410b462f806e2952053c689014d189e7ba86fe8c270784748461183be480a2e2c0e91815168e8e685a28b270ec48c4455188961d9229ccd17212114962f58f3e810f078404345118c22144220fd1cd19c90d5e19d83370b25029e05088d505ee029c17c83250142235417b829f10f60b44155c763111505362f888ca818f063c0c98864814f053444e80a70142031c13a82f905e60a3c448863105a22202063c0c7014e0aac191433f866a0ce43178402818f025400d832902023cd4347868d1661029e04a80c7191e052c053883b0ec60b5444541c182ee0702050c0950d560284053428f873a0e6c13f82f311f10286355809505ee0d5c147842d04860282147c09506ae10b44588099066e21ec2128435087222d4454883303620a3c6c3833f11950d5e46886d111790cfe1ab80c88143191c1ce839b0036008c21c86311c7e1a1c1798ecf01410bde44e814d91a202540a682f7085a0cfc04c82fb83620bea19fc09506760ce431686d31ace0b2c44542fb886a22a217bc095060e3bea0e6c0991b7e06c6462833f1161067e0d8889c829b234436f88bc814302841e440998132039c19440cf8b5a3d7c7024099819e026207fc33b066a43ba067c14d01fe20ec0678095033e120c37381b0833f05340cf80ff073618c41e490bf2329067e0a788d08133067c0a680ff1076026406780951df6025424186371b2607320cfc099012a067c77d819f029a03fc41d809509060b3e45e86e1119d07360e688c30dae22fa0e6c6e10db223620d8c8d50db222f20cfc19f0c5620ec07f8483029a033c04a81b10c261a820d8c62b0c8e38fc373867b18e20b1444486d91121067e468814d029f0b6443d414d81322272063cefb0129030631d8550813306c404c814b0651029e46788d50d9e234204cc0950132030405380ff018e22f446a84850da2234207fc0cf012a0cd429c40c7836202640a0839b0182029c25a8149066a03fc1e488bd108a20cc458887b11aa021424b8bc2818306c404c8149028204b40e68575019e025464786a501fe12146cc80ad908a20cc46788b110f602b41488085018d029e0d880990282033c04a839b066a1b9c05383eb11a212cc4af841f090d029e0d8909f043a183406786e705560be404c81490282073404a839b066a))) (q (q (ReplayFast.packedGroup 6 0xce45bf82510c9605343198d76829b0cec19b82310ad502b600d80ad0d9a21540a681770b2e1b120a6c6cd029a05e432780a1042e006c02c81891de607cc8ad414d803605dc0a6417f8bc2232a0a6c0a1054e006c1918327119e35fc8ad8e071ece1a92056c14d015a215207fc0ff092e20f2056c09502f20a9c2ba80a10de60f7400d817f025a0c5c02b80590db642543b580ac831b335c0fa417f814202543758179054e15d437a86f307ba0e6c00d8339066e015c02c90951da21dac61f84b504fa0bcc0b1817b0832110417e808302fe2354467888b06c222d20bfc8b9117e21d430f829082f3006c0bbc23300b1053604a801b029a0c7c18a88551da201620a6c0a1012a1bd437986eb029a0c7418b81ef066e0cec118856b078a025419a8177045e05fc0e488d5119e232c462862110061f540bc88670432065c75980d114b905fe05085bf02fe29c466b417f8506352c0e1417782ee02820a6c3370676028437582310ad61bcc0a6822f02ef18cc196414d81421bd41e2802116ca28cc19082a703dd03fe24884950f9a213a063c0751595029e068828881430ab405082f7014e03fc06387030cc208b42bb40c7855a028417b8335066e031c37d8661086a0aaa063c0a701fe0ab405082f709f205fc04180c709be13ac0bb84ff073a00843b1818d15fa17540a6824f04e209bc13686b3024a0704033833f035b0d5c564418d85ee1b3457b8691114220dc447813b05d636020bfc0a105ee137c27584f9014e03fc19a857d15e22b2457b8af91e922a6a0bbc2ad01420bdc05380c701fe006c0bb84f909d62e2a0bbc2f707360cd419b87030cc210ec21982a30b36229c78388ab114a11a465240c182fe0302050c0c7053e029c07f833b0672063405088d10afa22a4116866109f21be40bb863b1eaa359c42d82d3111505de0bb80c7031a03fc14f80a1014e21542be88a9045a15d436688d1066e1984467861d0ca62034387880b0e9a13e437c8317025a0cec46285a10be2219c0c786db035a20ca050cddb01410636063829f014e090c0bb80ff06760cdc193832104f60a3c2cb863b0c6215cc2d08548829b0e7460185d4814f05dc42a88d102ee0654111886705ea356c44580a705aa20ea053c8d1014e05dc0ca80ff018e0a7c1908dd9073600848529095029622c40338487058e22f2063c17701fe0e7401080c7032a234443d82d1031a088c445814d10cd06360bb8854829b0bcc3b182bb00ce15344da8214818f05dc42a8261119e15f415086df0aea098419d83370536161c04a88d10dce194c401880b10321d3420f81af031e064c16c80c70dde053413340c7831a0a8436f826102ee03fc1ce82650b1e17cc0e080c685b30cec19b86fb05b2163c2f88860883f15f446885990bea107c31142d991360b6443c441f8dbe15d414d8261054215f42c388d10dce194c405874d035e17d42cc8803103202540bb86ef086e0996132818d066e22b4388841e8c4710dc3af45f58dbe15d413082a10afa161c46886e70ca6202c3a6829b1052163c40b88308b331b7c13082a10afa161c04a87030df20be441980ff0db5161e2ba86cd014e21fc45586230b1e23340c98d908afb03fc19a833706da0f0c6b6457995e60dbc57a454982ee03fc116858715f50cb619d83350659098619d8335054218b4130832d8a9e352c2a4426181fe0a84316864706760ce419a832d04c115de2cd8af4865b05dc07f8195213e028437b83c50cc20cd419b822d05550986317861b0cc2098417b42a182ee009400d8187073a17542bb4289964e09ce0398a8e84630e7400d802100460cdc4da8c4f0be5065642a8229113905de07f8195032e23440bb823105ea008443d82d111160aec2a641b59b9206d2118c1770fa623420e0c0210af105de0bb8195032e03fc15081c10461030619d8335018108c61ce833b051205f431d88f682ef03fc468839d02ee17541398231065a065405386fb0606176427f83391dea1acc2be432d84860914196424f86760ce4121824e8afb370c5ae417782ee15de07f81f51a310cb63a78870846305dc118819482ef05dc0bd8d1882ef2344196817689ff191c32486fa82ef05dc68c432d873a17541568195032e03fc19a82a709fe43dc0688a5f065913fe153839d0baa0ab40ca819701fe40346e0832d94e60cd4010806701a2379c64e908d19810ab637f88d082ef05dc3e9422f919e06d646585771189065646881b511aa06d41ce85f70b3a08bc13982ad044a175405086cd01fe0cd43368867119623140ca85e10afa13fc64f8cb71036145c68442ad873a02842fb86f711aa219c1e2802100d203fc46588bd0bc218fa117c1b501420e742fb859d0df608bc46888d50d9a219c33688cb032a17842be881b0fb2233c7ef88c4845f23440da86f901fe0ab413a828f05e618ec11742ad854e13e419042738b3209ca0dac1b505f20bdc15684bb0d7a1aec17f8305004201a407f82250bea0cb442f886b05962172196c3370ef60cd41968d430cb6017c5ba8b7b16de2d642d8836f089e3e1a32dc84710860b2c42045f5844a00840348645067f2fe46568b71194e044433c883e855b19240da827506760ce417c82f70d6e196c30d41b581fe0e7446880a7067e1bbc37681b50bea1ae40cc833b066e15bc2ca859b078a00840348867150e) (ReplayFast.packedGroup 6 0x3763b686931d91032e223808d0889030612d8ad8816706642c88d84812318f46c6408d8c722e42001c09100060232058c7f921ed02ae00d8e23205e1b1a050c04b1f9a07dc2f2836a813b0ddc1b28e5f06c5026e1388c4c813332d40798bfe812f41ac56b409596460dbc58b408595e62c4c0398a84804b2c6c1b78b2680473d6c6a3914480432b341b78ace8037021444e80a1012e026c467809d0aea009404c8095010a006c0108023066e1b5c46a8a5704d609dc01b8c4f043a06540b38501045d02762ba833b066e182431981b502ed026e04b8575004a026404d8435057e22a204bc025012a0214050833b066a227404e88cf0dae235404b863314ae18340ca816702f6190a04bc085113a028404d8025012a027446786d711aa34444228675012e21ec1458099015622c40d888a9084622d40598dad0922360c32a40ab804a026c23f80a0813b009404c809b085a0bec050809b087220cc012842d116218ac323809710f60264042833b066a0ce46df819510aa00dc0c4861b02c605942e989e4812f009404c8095013602140508337048618dc52b889d11aa1b5c467842d0872109421a8833116a22a40d881cd1b0e21544658193032a02c2012c0a101361bc401280dd0c6e04ec055814f01960a5c36680ff05da027418880c1012d04ee2aa833b066a15d42bf822f02fa153a04ec777100e053c04e80ca815703740a780a1010a02aa07fc09b01421ba446a40dd8136028437488d50142026c06e8085032a08741ce86e9004a15542f9819f0449037606e80ff10f5025e04b888a81ff053c17680cb052e0284366888b012e1c341884097826a025a06ec14f058a21ea065c09b01421bc446740258136028437888cf029e026c05086e90d9a0cec19b88cb11aa05341768575019621ec7a2880310320374012824504ee222c2b9867121810096050809b10f61ba4325814f073a0cec19c861b0c660b5c42d82c5111606a476985f70b3a009206ec14f225a0282065c0a101361ba40a68575029e2354176864b052e1b34042833b06720cdc12186370c3619ac33d888b0cb2200c40788190ef21abc06085df1a160892060c311059204ec41d8fc910650096012801b030e192c0508085066a08e4317818c815706543b58166813b0a5c36686588137053c04d830b0c1a02aa04dc09b01420cec19c80950d361a54341861b010a3dd404a409b810a028400d805700b205e412186371f92026c3b58a570af605ac04a80ff035e3e2c04e80c1107222cc42c829504520c446c087770106201c1e4903311b1030607f81790486028431b8a570036016402b816b012a06bc7c5809d01823f24042857b0ed603744168851111222e411480cb1b2a299206ec0a10036016402b81790c6e05ac04a80ff035e1a9c335824314ae3e2c04e80c11f9202142bd876b0136070414a818f01ba2214457884d1486032a0e0c825104608a414983110eea206485690af1042124424a87cd1055063e050801b00b2015c0bc863702d6025407f81af0d4e19ac1218a571f1602747e480850af61dac14a80dd2066063c11480cb1b020704446418f82d602540508179003601643b588570cc207ba065c29506720cdc11483111b021ddc3ba80830e5a206412e83c9019642bc1388d97116d03fe0b580a102f2090c31b8a570036015c7e480850af601643b5809b1132063c41388951092228c441829901fe206c403872d2066031444f81c181060f220bcc08502f2227207fc67105de1aac85686b101fe210a0c7cd61014105e645e80a102f21b3436c86e111aa42c44674179814202540d781790cea1a9c0c78655010a0bfc161419f832e07020bcc095035e067c0bc41af8d0606ba0cfc0a10cf619ca0bcc095010a3842055c0850142067c0558178835f02140508f7519ad06a604280a1044a3b4c445418f814218dc43d417f856a2fe204ec2ed05d6224204dc09d013503761768803101e20643bc86b1062208a406e416b810a05ac0bcc2cf113905ae3668085014218ac6b5819e82cf089c42d414f810a227207fc4910f9a03fa0a4c1e915ad03fe44b84951145037607f8858810b006c0428056815b203c32c40ab8c56295a042c0a101ba02ac0b58085117902ae04280a10dea22f204bc67b029d021606e80a1010a02b40418d410292025c8868167015623520b3c4bb078a20cc445813d018a2b3c568872b099212f40d440ad814202b40a4c085116102ae37580aa81bb02840428d51116202b631a809a815722c446a86750b09026e19a8339090a100a042c0a1010a36646a88329010a090c050863714ae0a7c85c8d99035e0e6c00d80591a82072c0f990951f1612d4422888b117a235409b8bee810b006c02b80ad0142006c0bc817f0d9a1bac379816710f62354467823d051a0214320809b1066203c154814900b2367c433818f05e21d9c05580dc82ff02540bc81af003621ec45e83c502fe20cc09e808515422a5c2648e07154505e605080ad0106070c0b3c33b066a1b34379887b119e18a4148816302ca059c0bc88c48387006c01183dd014a05fe0a482a920720c9417c842705f20bd413d802100ce06bc19d833710ce21142cb88d5117a0f1409b857302fe31ac7a041af81421bd4194814b02d721dc0b5416590f6059442d4189885e1d843a681aa82f318cc32141778676)) (q (ReplayFast.packedGroup 6 0x15dc1518597871625521f1c10d1ae90f7e1ef83e30e690ba600d82e88b230f847e38d230d12143c847407f9d6216cc80690970d7e01fc2a04587a21615fa1ecc4610a160f64013457f92821184303854e871b0e343a184268afb175409dc27d02761a8a2bbc577164915ee1948d21185d15de57a81a515c515ce592856b95ea15ac582456d8a16009c1ec80808ad72494571455d83ca29fa2a6c27b1b0a36c22a5c1db16e115262268abe881b16dc6dc4409881a336a1ffc68d0e410fa61f4834c81530ffc71880a91db10fde1fb86bf081114de22691808a4f40043c443498b6e0d22292c5b11371104e27c8f8c822b034c08a841289cf041c5a741bf89ce0c520dbc1b7037e01b218ac3151d2d143610581871dad0fd606b83f519ed14062d98e4289ff2bac560807b13f240ac7e744d18aba16e4286449582022acc7768ac0891b16b40f08d12891303bc833447f83be2bb219bc40d066d0b1e18481db058d11de6598d4b18f111d600d8a0288d71c241cb907888d300ac20f443b95be146458644398e6e3f3a219c119085f13e41068fdb1f42414a216c4cb0181109e01580fb03ca093489c81e5049a39f2212c63b2085107e077807b02ae0ad4382873910390156081803100aa286c0b28af088071a744f686fc82a3318c0a88de10f290f6e88e8ab2879b16cc14b900d0892006c22e8dc31d5e17521e4c36d076e0d5478182a287430ad482f439d9bae0e72129c2531eed0e762d690f31ea50e6e540892514fd0d8657b892515c90bb600d82ed0d4615747a843579506092453f43518d2211ac6be434988be09921a0c24915d906260798188867f0dbc5414285850a09fc0908e0286771cdc3a991e6867316cc763433788ae13548748e931c790cd62d9900d029d0cce00380d0865b07ec6a6432986120c345804323850a09fc09091ca864300ac308431d8fea393a18bc69f21f50c462d682ff83c60bf6348803521fa0d3c1ee850f1c4e0cca17dc1eb0bb50be63488e0c85ef403c70042f39ca20bc682189db1ccd0bbe547800716890bb613e82e882fb07c40be4195832a1da2175c0f90a4d0ba68068d2504c90b6607c8ded1cf50b3e0f2824d0d1e0ba2163c0eb1c750b0e1ba8ec4857f0e8c19883530a1e17243ee87e50f0e1c1c3d1835d08920efc202826509760f6c523425b8086096a156c0ef155d0aae13e84608037006c66f42a18036123214dc01b18650a6600d8476817b006c05e4297803634aa149c01b0f510a4600d83cc851f006c2f7428d803641a2145c01b1be109f600d867684d7006c7e1426780361492132c01b074105ce00d8172804f006c01342618b5a3a147158d1284bb41cc633425b840216c4409424383be39aa0e4c5dd12da14d412f40c1959a03041198243006a3ca479a8d3d03ae010c1988ac715ae055c0e48ad11a822a5c2b68aae83930cc41d481c8848703041218232831f16b40ef818e84a339ac7159196849f018c1a042458eaa479440e424380860cc4565836f048a072c563824304922b5a121c1cb158e350454b8acb03e22abc126802d03be055c30882431a5109165688331075209140e48ad6848b0dbc0f88d4b1e6a2b1c0188a971d861e143a38d2d03be27e473582438a1e348c56c40c1818229f211ec69103d64022119c0c1045908c6100854a845f27f47ce422d94fa01cc5644227a19a1f72112d14b20461a546dc8488843307e48ab41ef9e32023a08ec3e108d90036226800f001a39c2060c3b7023a030456688090662005401e8f3515ae07bc5688d410396016454b8aaf158e075c15a807b02ae00ac15b41ef823a0edc0608809002a3cd456b8acd07460cc40e4d177155d070e15a81ee823b07246aa80e7023a0d645648a0f159a0cc41d181c3042e11f45578ad71faa410c15a85ad1bfe14cc70490671c622b6c2278ed909d62b4c8d48cd48387006c5688acd07460cc40e4811d1a7a2b246aa80e703ae2abc22682b50a7245dc3b487b115ae352c1ca85b31a562b1c56d8cf51ab6070c56a81c5034a255a0e1c5b315a214dc0e18eaa842f006c695845908b615040b341ef80f638920e6cbcb039d072600d811d06b20edc5648a0f159a2b2c068836f1a9616cc6958ac7089207644928ad5029e2b440e18d4b158e00bc0c68aae83872b445078359097a314406e8ad283831a1416041b5889612f423741b3801e45da0d4c36d06a104760d98d3d023a2b2456c8acd03522b542df891083670edc08e85bf01a22b2a0d4c1dd06e6119208ec1a91a7a075c08e8ac915b22b3456b8d4b158e14842038ad4836300ac1268588835f00bc74141a9823a2b245068ad914122b3456b8acb0662352c5638b8903b200bc1e5844d15a2350454b819f849a06660778588832b34e40ea4193803637fc1a7834d0a6611f423a8e46831f289c4fc40038e46000a048c1bb047600640488d9912f9053e00d85b31a561ea40a78db70aba17547638c170bf9063607985390efa1ec41a2846f0a1e3af20c4c5b1089a0ad44fe8180830f192c849417d9b4a20220bdc1df13f105e60f88f9680db3c54036417783da082c0d9416b88ae3eaa0b3c3f1208505966f48103069220420a7c01b0b663aa476a414d8d22172c3fd84d081ff006c01a8fad041603fc1d0413b8c0e118207fc0351e1619fc2fb40dd88ba1ae406e855d0bf9) (ReplayFast.packedGroup 6 0x14c29a81c5004210647dc80b7013611dc46e88f1052a032223bc47717d5032647988dd11da032447a45ef809617ba2b6d13300963bfc6a89027041a09c42b645efa15623fa2f2caf106ea2bea2b9c11b0d8212da163c2c70ae514062d9900d1dfe117400d85010d7217cc4da85670422186c17a869914b61bea2c8c5d1204d162e6a880310aff012c10687cb0832142c05e44ab8ac217f41b5867f095515ce2eb8d9d22690ba62d986b90bfa159c17486990baa18b482245359dfe16fc00985b303e240342eb91350c6609f435182c700b234f400a85348a9f01c4568454b8996467a29ac4610afe0f548cc428d817a10620d3c5b3201a099414681a70671127e202849a809b3ce4026849e8a5f03ec8ed452984c60de400a8ff0893f3bf4683866712d511de017851b0b151066337806687b30d942b484150ad904a60948da8858316cc81e85870baa1a4c1ec846107aa363a0e6ce610f6e04720c6c3e1211d037603d8d5c80ff0e941d48b848043352c010807f08ee03741aa82a30ae5037623b807f06aa0b0403f8d3d03ae35540738419052e1124571815701ba01a403381f7020e2ae46bc81cc81bb01fc2d983550042037420c84770aee2b3c5148a251aaa07140238ab9020a35e4758852f1ac640540928b231ab6042c48f407f883203740108355018201d423b8add15f60dcc03f8af11d3a1df468b818d15ee0a4c55991ad15f106360178297089216cc26581df031a2aca03fc0dd052e11241aa80c100ea008450d85bf00260e8c2d98d55042e2bdc26581051d6201fc559909715f21aac8d6810b093d11de0be84199a960374010841908ee12662cd8a8688ef008406e841906aa16cc79a81f1006200d42eb8fc705460e2c319825f15421264571441986aa16cc060807500e206b453f8a8d1e6a07c401880350bae29e4541850f1d3a1e143a3817a879b07e40d8c2b5036103766a580dc873712fc2258204859f3774861420587c200b47f341b183b603cc1ca8e6f0ed103760d8820501ba3f6c010835505460e2c6ad82cf1aa20e345748ab115322b7c15a80ef223a24140808360871b07940ab82ed1a4e2a9c0cc8abe85db2a740cc8ab4859f35442df82cf175a31d45f880ef223a0ad423b810112090b3e6a881df02ae2bc457d851b1a52093454d41b19aa2081469e81d70362172a119c30b059d06c606e8fdb1ab6081401085bf002634f40eb8d5501ce355c01a81c50b663b64198823303622ba450b8ae515620dcc29c82b50ed21e6c1ca8fc115de10cc57341b18b7e004c17681b107462aec55f8a0706e606941c6879d1f7a3f04562843315790bb654a9029055f0ad44ab4233841a2a6c56e8a1b1566107c813803d04e23e542b6417982f20e6c546417980e62bec56e8179153503761028d51066208cc2a5804315c62a8420f917301b908ce1028d510b220cc4021807315662b7420f8a9a840b354401083551d820e2c10e860d03e23e946918fc7221608cc31986a30a9e0c7c7c48615046e3a2410281c71fea09c415782c70832110a163c5b31b120992119c60123d1088e885854d0d8e425a0bcc51b0445037663b8bb9083e2fe2010cd4b00423cd40f88d230a1e00c40bc817d05da037419f8a7f150629e4111c15703be3fea06ec02102fa03720a7d11d14f103761768a868043037417683550b6616fc0108013046601d450d8a8115ba0a5c0a7844915ee132c07c8ab303be14e43d8846f0d121c2c5788579005e0632010caf501ba0bb454382970892076c2d98a25159e2b8c55c80eb02ae0ad482f87410ed21df416386891f221c2c28785350a522c140b682e9005e0d1411190e7004103766a882ed06aa16cc2df8591201a1794009814f080e037454d8ab315ee2bc42bc911c81bb16cc80685bf0026053c20380dd079a2b945588d69223a2b7a1e6c02b0b6640342df8013029e0a5c2248199156a2aec1b780fb07c23b0c7f38783097a34d41e68abc83330794126802b033103762d9900d0b7e004c0a78297080e112454a8aa315322a740ec82b501e614e41b7802f0ed206341ca84bd155a037455245e595ea076c2e5caa115c600ac2e545e187aa11822dbc0f1036307640d84591950215762ae819f14fe00ac53c454b96d62d442a5802b0b21067e8b98a7f033e29e22c8cb6b16e22d6c0cf8b5088d701d406042ed9a96010c19883550b6616fc2c8801300e203042db8d5103e23cd40bc8eed1f4a348c7e3802901ce143c29a868905da11ac54e8adf083e2ad2235c36f068a11ac55e8aa5186a2cb2235c7831a6a1df468b81b5157640d4551441f8056055c15a81df083e01ec23545b78b2216dc203901e8bb700ac4c945b780e60d5403880c11aa2010c19885b306de2a6c56e8ab3005a03bc20f8c35089e2bdc1358af88b2316440f88f351a4600c429a825f15422b8c12681df12d916462c8859b95ea01bc567459180860cc42d98d510bb608740f88f3502f23bb47d2860d1a463f1c01480e70c6616dc1768ae300860cc4550859b223216422cdcc0d0b36338a2edc5db080e2c122edcae31aa22a840168af503ca172a2e9d18b1949172e1268af503322ae22dbccbb18f62f044c98c008b4303ec185868f1c6616767f682ce8b37113c20f402186aa02540108599a35a2ae2160c29708b60b045148a251572085c0a782b5038a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc555857b8896292a2b6c52916122c3c16bc6ad13c226140a5823b138a41d416b89a08a83130c57686ad13c20b6e4c2814b138a150416d89f28ad70084594454d8fea179a2a0c985047615044e242cf86ea0b3c161454185ae42dc4d042419ffe090229ac3b502ae16c410081df1ce104ee09d826481cb039429a86e10db227c229ac0e5138a1b544e0440f84fa36721b1c40f06c514c667384bf19dd14a626484c3198514861cf845b08b214c42ea45018d921b0c13686030cd1131626f91a8841f083c7ee41a7a372069a12ac46304a90ffe0f483fe84a30784128446583ba1192256c1d90a4112ae1c08170811b1934046426183c209820a2c45d1e1902d60a280b4879707641e5447783b61622099c02d02650da61c0836888c3077c2e24455865e3432221c3810b450fee0f088e487cf1c744d843d9876a27221eac1e113d50f462b785f2879b181430786a286c30304625433986160972174c6490cfe186c1ea83d108850b562a680ab212d05b62c0816c80a7014c16a82e9139a315a183c3e323b22d8a180c45d207d08fe2b48e0f0525014e029823f18bd0ba626384bf18a90b56267907309863182166c2cd097e132465342cd995e130c65242c791f613148c140c981922caa149cefd1eae0a1a010cd4b004109764d1899b05a2270a10bc0bb004d067e0cf89a9131e0b544cf421182561e5a0d3c7632166356a064c0c91685067e487890505a224020bcc04b079a23fa0b6c9b5042217da095c305060217da072c9e113ba1b5c4db407f80fe259c32b899d059a2692064c375162101fe18390cb12cd01f62628ad080a7445412e402180fa008458985b300fe032402985610bfa36c407281a680a701f403f80c90aee07141498eff15722c8c57a8053150e04440e08d79123e07e44a78dcb060204ac6c7405380fa2b8c03f80c915ea079455c8577038a0a4c77f81c11af2252402988ef01d603bc56781659aa22a820b0c3e702c9014e080804b00a608340338419017a02fc80b81608193087430682c680ff01fc064819e81cb09dc4b740c980fe15842d98db1201a0874306804c80ff01f403f8b2115c63bfc06481c50aee2bd40f28ab901e6172c54381c11af223bc07e859a81933b0403e807f150e2c945908ae3160a146c064857715ea079455c8d7901e607e4072816c819301f45128eff03e2348c064858681b3146c0e6407f82fa01fc03e8ae302ae05f457a81e5164a2c84582856b1a3e146c1b690030e821d1c5918d170f0a39845508d510b322b3a03fcf2d0096145403e8577038a03647c182e9020a2fb403f40d9809600d477f837907b101fe2bd832711e101f603e807f0b7e004c19a407f80fe0084570807f00fa008406c81c516322bcc0d2807f0042288403e85bf00260a5c10b8ab703820a8c15a859681b30a4c7d2817d03e23f1c0918b17156e2a1408880d880ff01f414985bf002616cc77f845902f201fc8068291067105e60bc85bf002601f41638eff03822ac456e82b500ea35045638a99020203bc484417980fa0d840bc80731a8215720bcc07d0b7e004c163836115f60fec1ba8d4102f10fee2df8013058e0f5e578838d806a3cba1b0c5bf00260b1c77f8449009644cc1eb8d4100d207dc1fd8361071a0dd4176438d9a820e321b0c45908b60d821fdcab315360ad40ab81df01de47f40e743d7957e2bec6a08199154d0f3620e836a86c300d42a08d5508fa0d4a163ceff052616cc0f88fc7201a0f5c5a985671ec9082607b81cc80fb008403e8ae1041216fc00980c900fa0b1c5728a7f15ba2ac428083cd15dd0b1e03e85bf002608240648eff1f060704174832715de2ac456e82b386160ad44d142099dfe01f42df8013142e0acc2b0820900fd0ace77f807d056629fc0398add1d8207c42c38d22856701f45728ae7097a16fc009804b02fa2b7403a8067158e041c2b68d51156200d454c847b15bd08262fe819f03e2348c7e382090dd644120cfc19f1dfe012c255429587ba0de487e425589963142116c36d0fb5026e54d91bb159101fe2d985611ec901f62df8013004201f404d807f01922a140398af280ff01fc58a8a85162e01cc038844b097a2bcc06081f11d823bb46a88b0301ce292c54f40d9956e077c6b08454819316cc132801b03e24034163409b82fa01f40108b1515e601d40608d51153e16dc55b407d8b7e004c2d98535013601f40cf81ad1aa217ec294822d204101f677f809b08ba006c29a85bf0026012c89989ad095608343e584ad2076409430d90cf06da07142df8013052a01f406440a396162afc88e8aa680fb0fec03e82870cbe095406c8441056635c4051419f9dfe16cc6fe8561095636c4027821081bb2e5457b409b813614d477f8361033e0de479690fd07ba2eec06e80730ab9037657b8a9b15662a0406e8af886c315841c085fd06c619fc2f0419f813614d481081ad1aa200bc0bc85e500e607940cf422d82f217941ba8073151906b60d6807504590b063b190b305790a565838b2f06ea0d8204dc5bf0026026c01a856d0afd026e2c590d70a6a026c49d80c90bca069481485b7157d03261c68af107b62a6a04dd0d71dfe161c2d9857d21ae3bfc2c39133009616fc00982c11f62014c2c8804b1dfe435c2c38f9104fa11841ea836b0aaa0b041e8907f06da162c34c825f1f62) (ReplayFast.packedGroup 6 0x8469883070246051c4fd892311d6120c2ec894523720b4c4954147860e048c0a383eb1259051e1838123127904a609a84c701321b3427e82cd028e04d405880990d9a13f4263802103e2090467386ad0252072c0ef8c84848307c4366802113f60cbc263844b01f21a3c8ed87b104821ab41d889e30e0e16a420785d684831a3c186802103963cd4645803103be2f5c12682d8828f02c45824135813202c4567412993f62602058c0b100ea02c410e84c301321b3401080c102521ab40a381c9026a27820e4cc070d8619fc132414782521ab404c80b10d9a0084185821d064e271434090b51346261c0fe8b568253026409441359a7617ba094c02115b102c604c86cd004202c409482570d5a0c9c19489c50d921a046038dab13f609b42ea8f55048104a60a38021187209745b040b1826a02c41d284c301321b34010812903e2072c7d48f35002a0b5c06081c90d5a001c54f8f09156d072626181f100b63cd40148fa9039611fc5558aed12fe0b3c126848303922d0216bcfcd0f961064101904104e202fc682823b207616540e3412981321b3401081f113f60b6c35682d7061a04a4085810d14f50b5e53e825d9a960c745634241861a097209ac0990d9a008458786ad026a30b416b832706522714254893102162fda09ac021013202c458786ad0d9a0b5c0f889fb130a016c24185d913e646e416989b28253250c09489c48163130c04c86cd004213f405882d70482051c09a8afe859b0c9c19489b6828f00840608c39028e430c1b68da08483130c3668241026a130c1d281f11e6a016c01880e70af909061d284c30d9a030416686ad0482278216bc4c30d9a0b946168c9f0d5a0ca416b42e589861b341728b0f026b1ab44f082d70d920c1409a893685cb1b3462386ad03e227ec4f040b189861b3405882db858a2b62166cc6503e23cd402d803101ce15ec5d442c580e22a420a3c04b0d5a0e94261879b05ba41743d681f70aaa1ff4802836a81631ab44f082d70d0236ac4d582cb13bd026604c80b11aa2352c072cabd154a066457340b181322be47d28099004202c465e8cef19c6303c88c868f01e635446a58bd1190e0f84908916508e102c604c802101620c2c0728147182a35446a58bdb191a03bc12681d90659051e07281fb03622af2072c30b19f230646a88d4b09921a3c079844d17c2324c2ce846e816302c404c80e5195e30546a581f11e6a323400a82b503be44c472240e58042026407284c90d1e051a0a5c1f11495051e0108b3b074e16c46a88d4b15ce077c0a38bfd01e6113415a822e828f352c77681f112fe260c0a58d6112f208ec4ba9075058a25b2072d06f199214a46618c050d1e1134079846f1caa1ec204cc09901ca1ab436680210616051a164cdab04da0ce47aa85d4828f08740fd8581216a27143fc8146854b07ec2a64147843a07ec172898a827316c40fd8edb1d29039609c8af51f4a04e404c80e5193232941978d5105910396072813901321ab405886cd00422c140a39127065e0a941669119089e3032166c5b107621e3c1cc8d2d1a6a476c606921119090a960738eec828f0e2c15189d10d020fac6d589a681cb183409c80990d5a02c402580e5059a329422585b11cb5039602586ad0d9a0084729913106321b244e28d5b028e26cc07282c5054a2682164cbf917724694298413981321ab401084c305b604e427682c885bb012c26183b10d5a1e8c3cd905d0fe61eb42aa8e4f06d60e5c24f413985b61b3401081390d921a041f58dab04da35446a5825906710b26366830b05ad04e609c82db013202c435684c313c20b240968d511a960b741b789d1086e10d421584230716239c4f889d313ae15d414e86510a110b7658a8a9f0b422b82164c3b1009617bc2c580690aaa0efc0fb836d0bd21f2c1b287ef020e10143e084a0828f41c47e687cb1232051c4e282dd059227cc76989b285b7126c05886cd0042162416d80990d5a2bdc34789f31ac22acc15a89b285b702c436680210b1215040b1809909861ab44f08eed03e20b6a09cc1390937026426186ad01621b34010858922f904e604c80b100421ab43668b0702720cc44698b03048342d47e64139889616c426183b10d5a090409c8fff03ee1efc3f58fcd093635942a1458ba0ba15542f745418042352c56e86cd1dda07c44fd85408b131b2485a8fd8897f336417140998132008425f857f9aa215ae5618199155512fe6a58aec8133008459480991f4a095e0108afe8133008458784bf196a35445ff809904ae2ef225fc3a509862ccc6a88eed03e2112c55580e71495095e15a881f1fd6476a058c4bf164612fc12b856b0afe1ab433c86cd00420c2c2c090b5016227122c0c98b07d6261a2bfc4bf04ae2bd22b5c4bf0ad515362d8854d20c112fe25f8a8b00e6095c57c84bf9a9612fc0398d510ab912fe12b8a8104ae352c25f831d15b915b62258b88863b16c4100831d048512fe12b8021152200840398afe85af27841f589b684af3e947768d5103e2039c16b8b051646008412b83b1164212fc550453180f6164a25fc44b097e292a12bcce70a622e3c609825717ad0b5e366802103e227ec77680e71aa23e946a5856d065e0b5c59d83a7157a2cb4552844d23d50b5e366802103e227ec77680e71aa23e946a584c305ae130c1d281f10afb)) (q (ReplayFast.packedGroup 6 0xea4586833b15690d9e0388aca86c70e047074351856a1eea19dc1e303650ce61db8b0f00422c34841831b96060cc41d1917715690b9e1c08f370822013c27086611cda0c547d040638d22147c7ad80630f0a0e5c8a940058d9a0012031c0631eb50b7e25e844b05a50b1e0498026854b097c8548259053e180c365429d9d86351c24042778d5a0a9211fc1a5122d06be1b881ae844f05343fd8397210a0efa10bd0511cc106f61b88bfa83430d94840821682ff131466a400d8b6207ec006909c818b0ad487f40b180f6427204cc3711d863a84844408d96e204445fc400581322bf404c80b1000a03140de808d0137350401a8f2f219203041b6809b0e761e848a4408d837a02c4062800501322c040bf808d035905fe16383a51aaa039c0608af70e4a112c198817f15f60e1c87e83dd1d463d643d8417f8662112c1d2837322920b4c2ac879d0a1e0e72046c08d06f2089c0bf40c581320b7c04c8005035a32640688498800b02640588005018a00d419d412992823dea062caf5097a112c6aa8d3d0d22039c0eb846f1a6a1e847e080ad86da3b72002c0b101322c04056800516d2326a002c27715ea1834002833b00660b9a002c4f906da286c2f28af702020fd40628a9b15ba0a7412681eb0a3e06848ad80050e8a1f8477b85d1047e2bfa056c0b101322c0413b80ad15e9034e3e585d11bcd02b625e80ad20421f2c5fb810701e614dc3dc87b11a5a345c8d040ad8c1a0c6c19784bd08c62c0427c836d06ea286c2f2866101a62bfc2a889dd015a0372069c0d30cc213e409485610ad2167c6f989e51c6a189a13bc277067200cc19dce0715ed0ce657a8d6d074a0c6c64b833122ee2fda18dc2e91aa22a6a13bcaf51ada09dc1738c9b18ea04046a785d1176e09645fb824d20390b9e1248adc84ef0e9413b8c7503d606cc5fb42779ada08f456e41bd81322bd20a8c3791b41029e3d885368133029c04c81bd018e026458280a784ee03440538151184a06b2145ca7d021629ea062c661070203120a8c28b04ee034454981ad014e03441458a7f0202054453c85d1049a096448180ef22e50a761c086610b4a169c8e6855f22950a2e039827684f3023c51182e684ef03440de8498844b16ac01141bd96d2029a062c2250a5a157c2cf405184f209dc028828a814f02640de80a7161902b6096808301ae2384062829d0e6602b2183c0f701b1029e05381bd81320c1c58381bd01620c1c1d28099061f07a40d98ab486170db47e04307860e03448c54307865e06f405883a508963d643ee8480837b026458280d10ba6034454380b101a20cbc18341298ac220041c080d30cc2110c1b185690b3e06f429e8128860f0ecc22585ad03ba3d4c0fc87171ce20024032811122e50ba636887b71d850a360fb828c85af16b48b1417385f237d48e041658b5a3e7a04cc09902ca0b94489809902e602c40b282d71aa211aa16bcb3116362cfc5548ac106e601ec21c91dc813305cc0b28b4706f243f469f8639006a0264139417382ca05cc16b82e59aae11aa16bc17302ca02c423583a51aaa039c16784bd08960b4c16c84f90a1e0b5a16ccb1f158a0cc48bb42d791763d82169cd3f20860f741b68558859f2c5455d83311cb905ce7ea816502e606b46ab8173016205941d2918b03d20b260d99172845347044ae835082e705cc0b28075044e2b6a0b9c04b063605946a88d571aaa34f43e590710282044c16689b70452256c0b983d305910b36113839080fb12f403e41b59f82334c0da422786f200ec1a7834d0a8e02620b2c165164d062e0c581b282cb0b346ab80b102ca2c4c59082cf0b5a089a0b2c2cd03d202c459081650d22112c07d83791db90b3e2408b20813344cc4908098819732141268bce8173181c7b54099809640ec47f80b908361084281809901950b3656780b11a7a075c167816707e235042878fd51bfe14cc16642cf9a7a075c59085ad1bed0b365958a29144a13ac7189121090e1cf4344918e859307145ae8976811b00d4490808c851b16b48d9412989f2383c30d8129052509763e88da0825337cc35b870081632be4591807302522ce40588d571aa22cb45528abd00f63f3c71b848084af0fb46f7815f99aa057a120ccc70a3231f205ac0b5137905fe69f90fd11fe051e2818e7e826b05d414641299612034454540d38702034c20a8e6c81632c8c03a8ad2811b0dec87e8d3f00960d9c2af903b011a108429d85650fa23ad404cc27d08361be433e82e904c9014e36680990162014c0948c57194e0c3c193802119de303c0fd82b5026904a60948075028e1b3404c80530252133c1668329064e02c45fe80eb056a242c4d18479237209920a3c129099e014c04c86cd09fa0b3209ac9a32142261a029c0530162008409481f11f522cec6a58abd154a1184573405381620264366802100a604a459183f903e22c2459d8b2d026a03b407b8b98826b0e9c8978a4b154904a604c8ad30163026436680b1026a04a40a383270d9a0ca4263802104ae075c0f9825d0d5a0ec41208bf902fe03ac08591b106761efa12eccad1826322c0cc8d4117ad095e366802113f62ca435689c484831b344e286c90d02301c1644147825204d426380b101321b34010830d03e23ea459486ad0762051c00381cb1e6a005416b8bc91e1230220a3c1f11f52) (ReplayFast.packedGroup 6 0x143c081833100e235047948d3d1aaa075c1318809036e007401e90fd06da08e45608aa9083e2baa11cc331050a08e450b8280847308e420f8abe850b27fc140c5ad057d098e04b8a8d14f208e453f4103876e059c28780211aae030458c8b1b02062a7c794823915c1040e01081031d322e3413140939aae03041db8e4b02ce024c02e8f291d8247ec1358263000e0bbc5768ac307aa2cea131cae116362adc1ea8b168127355c0608d411e52024a12ac6890d1a1d9456240ff876e18345188b15074609540108b311e52355457280e704c62a2414080c101fe2cbc1b991ff097601f42678b2d166a3db423a40ff962a098c5448a3101fd0a067bf8269859e2cb2131cf2915ca0cc4038804315a2354455d841f1545095658a83a306620edc5998f291aaa3b0457280e71662095454480071aa22aec1678aa3165a3e6420f42559e522b94198807100862b446a88abb06422a8a026c60d003e0e3402640b389b22b6a049c071058a29fc53c846114f501367948093009a2cbc1db802116622b940598aa30a3208e6246874902f502ce0499083151235442a740939e5202cc5728093030f2b440388a8881272ccc0498d3d1d82354455d8a8903ae2cc455180ef040209847378b2f0fba0dec0c3420d874a2cea0dcc6191c0d06de23e860b1cfd06ce31989d50d4101b600d82f100d906a612f83fd0849061e7b88ef68243104422b82850372021425582651baa0c145098121050209a20afc04b0522105c62d903a825713cc18f804b1f06394c89886631d71021626a908a809f0e0479b84e1082239e402781850b1a14f44e3843c803f0edc00f8af1010a008457e8ab302562bcc1d18d3d03ae06ca095c15f076e008457e8af9074a112c0958af3066234f46aa81d701ce0b7c2d68f590a1e4612095cab315f204ac69e81d715020ea41db802115fa06cc559415f9436183420d412b814a3cb454d4085803e2bc43068aff074e021469e81d7156611340948afd0b5604ac57c814115e61d643ee8e1e828316ac2268d5501ce34f40eb83a70f963e0c0838255169e0b4c3ee891c82570e9c01a812915fa16ac6aa80e71a7a075c25e82df0352143c1988ef715e60fb43ee408595fe0e9c1db8d3d1aaa075c0738ab3089a04a457e8691232e3b743ee875906f20212094cd4b001e2b7208fc03b2062398c20e834e817303b422681e3025102961d283f480db40c4731840102be3e9a023c0f901e62aba00fc463076e183419c80b9025634f401a8ec103ae015c07383ef07460504003842d0856082c3ff8809041a007400f90df008e0fa408f801b05f2061c03681b704720aa414f80a504c614ac26842f987923ac46c28fbf05f21a4411342f99582113417c404788c61244023414187de0e8c198803500ae039c69e81d71d823ca42318d51082a1ffc4048f7f0a1a05040a1803d225e0fa41e7842105fa12f416c8691015a421a20acd51074600d402b80e71a7a075c7608f29081e081c20a43ef806a015c0738d3d03ae3b0458d85ad07de0304216831106da05321f7cec1163634f40eb8ab70366081c63942f987462cfc5a38373210d06a62d5844d232606a4790412b876e04ac01082f907460fbc53d833b151d0fbe1db812b00420be41988f29008601c40608d5105fa0e8c348833b152a2ac40c7850f0a3234fc1c3843485fb2b0457585db15510be65428ab707520edc010833b163504ae1f783311a7a075c0958a91031229ea095cf291d8234f417e81d722560be4100812b22ee2ac221ac33b157d0fbe58e8a851d823ca469e8b1b15c2075c100812a81730ce405980b885fb2d141d383ee8173183417e80b90869095612a854a817301341db802108c634f40f680b8886b2a441d4842b9d82103e5a282f986762b0a06dc2f901b50bf630680351d823ca469e805703ae039c21580970b56103c53e869109960bf41b68226881f01c42078ac68857177c6a880db082b0e9c1f484bd225e0b4c28784151dee1f8c3f28d350f463c7220ac4ff155109562658255141e0de473c845f0829095625d82551c0224541bc8e790d6a10521f7cac1001e2baa1f4cb3903662af2145c3e305150d4625e8b3885f716ac10081e102ae39c40058d1481670de405942f39b9a10aa131c3ef05e5036e06d826285e30fbc78742c786f20fa2131c37904c6397c73c42939ab236d206dc37b04c610442708e0f009e0d4408d80db052504ae7828e2b05f502ce47f804b006a3ca487e805722be0b1c3e540478416061c3ff880921be011c0928de3060a04ac11c85f90b7616e405982f081273f3410187cb1f06012c01a8f291aa2355428580270176024c81d836b21ca410a001c0030ea910ae1d284bd093910861068e65242a1c0a1fbc331083d0f3e13e85531abe410a1a8c4e104c6104400a8de51eb90be617c83791c1d0be61bc856909c2104473c85730ace3e841fb843e82530d4417c404d86f2383c2b083cf1b62013205cc3791a7e43f470780b90c7239fc094841b86f243f469f8e7900363a6a20acd3f1d3643f219cc339074e2ad419d8b0d1a96003c56f440f8d2209421fcc36d07a640ea1fac4bd0f96041c74787c70e7610143d0830b20750fb66588b4e801f11342d8921103be34b4007878e87a7012c20a841108310e760f88f3500b600c40824339876e0ce45878a830042))) (q (q (ReplayFast.packedGroup 6 0x2460268111003e183404885bf1d1a381c080902d017a35040e581d71bbe005401483dd0d1206fc1b6836f0fb62b840518a9e837f0d041a18d47232d024602681111f4a3a347038101205a12546a081cb03ae00a46ef83dd15522bac34480ef00f6093415a8278809f1df4730404d809a044400f860d009e02420b2c5ad1eb243d2094caa515ce028e28f818e81230cbc0488b2d15762cc41d2844f056a078c2d690670f32039c3ad8e9903aa055c5724091865e44bc0488691025235440518a95157a0f841d284bd02c9028e0cb833d06ea071c34880a3033e14340ff81e3037d07fe1d2833a838f0d6c1d28434837f2a2c1d483e8833f08342074129833e04a488e833b074a2a920cfcfa3033e06ae1248ab0833f067c7d1834101fa0cf41db80f303560d5c841850d071637e4195890c83570ea419d4129952a0ba455e4091a25e2ce456084bd01e60ad487f8d511551013e088804d003e18340278a3115762cc4048837506de081c58a8b2f151207fc17390d915462cd459980ef03c608048a08e6f0fb90246026860d003e04440278b311576024459982b503c6092457281ed034e25d2048c04d0c1a007c088804f16622aec5178a2b065e0e9c0488aa3005a03bc0f19067049245c48bc845108a62b94597851d0a2607b40dd87131f121d2c3528b3503561a344a640919d163e8c0eb918715c9013e103812901220dd41b7804f037e2b0c55f90d9156d06fe0f180f306760ee43fd404f86ea1a441d38435037e065c02780a303da29ec1288ab0837f0dbc348832f1d16075c8cb81ff0fba464c55b404f86de0dd41b685ab0146281c54a8abf156e085c73c851f0abe2ac40dd804e814716ac197844d23261f743d891690b8d0246348833d1aa2053c1d4833b152a078c12485ad005a0f845588a4f1f6607b4051850f0121067e1d3819f06760a7454a419f874e3a2c7d180fd01ae075c20987df033d065e07980fb1529053e0a78a7a8253081c19783b7151e2b041d4844d01e606fc1ba8129032e47ac55441bf958203cc88e8aa901fa0ad42708a75057624220cbcb45004a436459f4129804a07fc59f404d8222007c30681291a9635441db8021009a2ccc59680c595762a8c83d8ae4809b3cd400a833d1dda352c0738d5103e20edc010912f009a0e440cb8ac3018a2aaa0cbc3b7074e014c0cf404d863e3e2411b8197009a477c10d81c70606395a026c4f9063e3dd48988fa1009a416a094c1111e6a00547ca80291dda039c6a58d51076e0084096801f065e18340948b3315762a245518ae500f60934100841f02ae077c7378041007e1c7c3a0877d011205a41618d7a82533cd400a8d4b076e0084094836d06de1f6c8958b1d156e003c57041299e6a00547ca8d4b1aa207c41db8021022a04a40df82399586447455541bf874e067c83b906d0f36395454a419f958a003c577419d956e447454f412989c20c7c7c48f75046e477c0cb8287038e19840df411182522aca043c111010d04a60ce801f076e04a406881ac8253067456481291a822a6c1db80211a962bfc2308adc833b04a400f833d065e0edc0808d411c42381c54d8add002a00a4077819d01a22bf454083a9033e0db42bc85e50fb63ce457c8aff022246320cfc3b7003e04a47468d41153604047108add1c0e00a40ce80d115022bf4077807b03ae18348c38d2f15fe1df405e8d171ba62be20cec24d01de01ec09483b700422bfc83d921115f21d548168723132104a65598af7089a0edc00f812901a22a041d48afd065e45d2094c3b700422bfc1d38af702522aca0bcc0210d3a13cc76f848f038228cc03482a5042606740cf82830dfa05e41c541ff86c63a020dbc457036e09aa0afc69d242e13ac2ec913513da121c282840c828b165411d40179e6a005c0f8805b1f9a09ac0ff913302be0f942ee8485028907fe2f6919a836f135418b85111c023ba20bfc2dd218505be15a81e3071d049e26a84571b7617ac0938084817b04046ef902d0c6a136c22b826b1c0205fc14d40b9889e3fa204dc1df0ea1024e2d680b880ab012c3e583d308320d941b5819b01790136137827109f219940ff401f8c1a007c0268af714362bc46ab80551bfe352c0b7816707e2026c0498af882df013400f8af715e201546a58afd1aae2b2457f83a70b5605bc57983311a822a6c559915115f209ac1f890e902ce09f429985bc82df013400f83d715ed01560268af1076e015457f80211fa901560268add003e2bdc5788d57159218340b78afd00aa2a6c2308ab282df013457885bf1fa904c6170816e8207105c79d40d389da04043e58113009628cc7e68969070215942af89cf01a63e8424586670536111a07fc3690955024e00d8337147d013600f804d160e024c0e58d4115be2a7407f8b0f21062024581803d07ee2ad207fc1cb15be03fc5848d41153a41ec55a40ff83be350454e824d02ae38741358acb0b5203d455a82b500f604c40ea4093809a2a0c00f8b07076e024c0108b0d06ce381c6a88e8d039600a454e81d715be2ad40ab824d056a01ec0778fe50eaa1d5c391873b011e374c1ee902d1611024e0268a83003e2c1c58783671f4a04046a88b0d1d1a072c54e81d715be2ad4077807b1cd609443ab86890e76377c6e98b08809b007c1db860d009a03fc01a8d570182024c0108e4b02ce) (ReplayFast.packedGroup 6 0x3c6a58aed003a2ccc6a0856b002d007600e80a3076e008400e800f163a0dbc6a88238801f003c00e8d4b1a82005c03a80730182027c05b808914fe066453c40899a96003c00b801d00ea0304039809f016e35041db802122560cbc70e80e503f6022205bca0514020f2c558409f956e027c542400f803a003c051c0c100ea005a007cd4b002e354403980a306de03140a78d51002e352c051836f018a003c10e83b70042007489580b6818b352c05fcabb15ca0664551400f86de003c7618d450f3e3f0488e8abc801f352c1db8021003a44ac54c800f152902de27081191f2a444c799803d04260c0c25b8f7d080a11241ae8edb0f11028e00e8b15156e2b8454f819d032e1134017824d07c201ec1de81ef0239027e70e8d511a96034c58b407180e6005a00ec01d076e008400b80751a962b642bf8aec803b01c400b801d00ea352c6a08ac7152e06645574071802e00741db81011dde01cc6a0855d002e0edc01085bf0026007403881011dde350419e8e0701ca005410e83a7065e3f346d081f706da05fc10e81011dde02240268ac4803b005c00e809f165a01d45688d511a96031204fc01d002e0e9c19780731a96027c545856d14fd027e6a58075043a0edc010804b0f96041c6d08d3b06da0dac202809f15a63544072409f85e63f0200ec017043a00740d68017076e0084025841106d6087469d401d802e0edc7c184e10822028c1b687db003a005404f8073231602be53c80b114f5027e07e80d71a96027c854844481473e0c00b83b700e6462c6a8814e8113076c2d880b880e3115c13285b50692040426d8edf0da63804081404d820205e2022c351166100fe1d483a51515005e088801f0c1a00fc0228017018201c419e83b71a82072c044804d150a29fc53c833f08c2038c01082da81130cbc0e58d41076e02242ef802110121ffc00a803d020e015c02c80e703ae028c5588ae11422285454c8aeb00f60ad42d68a4507460dbc01682b701be293c117878902b6056439c845306be35142ad834307be1f5a051c32f005e028c28f80af04920dbc55b807b0c2502be54f836f0491028e560841f155102260e58d4101820edc05180bf011202bc58e847f168a0dbc05b40bf95da001c57040af867a07c41db8d4101460304044815f036e014c5a44089800e118455b4017876e183400f8111007e01140e58d41067a022403880170042420c071804d06da05c4075401780e2072c6a0832f002e2bb45588a7f15320e9c2d8804b1f9a4544101826715cd005e0388d41002e013416d846114f1005e0e58d410f960aec00b80af03d60fe405bd187068102be5608aa908c22d1200bcfcd0406012c3e581cb1a8207c400b805b083209c405b80bf04b240ec68290e5242e410403f81450d2e16142418dbd0881022600f832f155e2b1c54b82b502ae077c20f80ef00f6093404487390489022601787230e8a35140448169058602bc0c88d7a8263090c86d812b8a3e05ea094c71b1c9103ae5478a8b07aa29fa071c357151d034e570907b153d028e5558007153d025e56c8ad3012e2a5a050c51f0399025e22589e91ce902564f4915c808b00fc088801f067a0edc3068041012a28c455d82b5030e0e7459881e3008a2ccc84187ff162a0aec1b7824915ca07b47c2838b12e5011659885ad03c60ad45688a31065e0edc1d38333008a2c5459687cb1f9a012c08381f71ed2291473787eb0fba028472c9197228212bc2538b2f0d123be459a4095807e0104088801f065e02542a5839d0146013404b809301a5028e2a5832f0146420c06080e3157a2b0416b8ab68147028c0cf80eb157a15445604095807e0104088801f065e18341ce8095009a025c06984cb0125025604a9083018210b40718a0715822adc34885ad03c60dbc89d81771561038e3ff8107101200f4841832f076e113404982b51636009407183a30e721cec3c5839906be16a42aa8e4c812b0cbc1db80a3099603ac5618ac106661a440f18ab7012a089a075c4cb00ba0edc2268093056a2d1417783a70b622c6c1cc87cb0e76068a069ca7d155e2b5c1d4906281472b5c56c8aaf074e0cea04ac04b045902461458ad3157a0424545404d955e01c453d4041808e2b440758aba807f01340888e0700523a340eb8d4102023a647d28091003e00fc1ba8041012a028c5588a95157e147c12a818e81470e94197844f056a419c7ac80ef0e822a6428f815702620fea04ac01f06ea044470380151a82040474c8fa5076e12540128b3f1e7206fa020c33d167204a41ad86890d1a1d9459e403f8c1a007c088804d0122025470380291d1a075c6a081011d323e9409680a3007e06ac560403f874a007c197844f007e09242448a98807f007c1978aeb15522a3c15a815708d203bc03d824d103a010401f8d290e7a1ce428d87470e4605a46bd808881472ce41248ae6812b381c00a8e8d03ae35040808e991f4a20240e3837506de025409580a3140e2afc0698ab68147381c00a88091a82040474c8fa5037e113c051412b94822d040698b1c8147381c00a88091d1a075c0808e99065e16ac80387dd22823bdc0518aef1bf204ac5704095867a0edc51a835b01a602520e3c1c715822ac48c38ac2838f06fc1a09187074e16ac5738a99056a113c077822e837f2ce45758aa920f62d12051c1eb2245)) (q (ReplayFast.packedGroup 6 0x90c86d817a801b003c006801f043a004c00e8b0306620e8c81080c7156a00fc5838e071c3a3a3400a80331612075c0348adf089e0a3201fc00f0026003418d801d803a003c009801f043a00342df8b69018d0076009800f003e08748108013001e2c1c00e800f00262c241d2800d061e007a00ecf830026003c063801e8027004c007801f001a16fc1db82e51aaa039c214803f04d2004c007801f05ca00fc58a833100ea03046aa8abb145a28c41db918b003a12ec00685bf0852039c10e8119222601247ea804520ce112414740498026003c00f807501820b941db803f009a462a01fc01d076e0034007801f0b7e004c2148d3d03ae12f4024803f07d1012669e81d7001e007c00683b7059100fe00e84c909760edc006800f003e16fc0098075018210a410e8f95023201248e5806d05b2244c35c842f1bf6185c1cf83d0803b0edc006800f003e16fc00984291aaa039c172801d007e01c4134401d9aaa039c69e81d7001e007c039800d076e2a2400e9172807f00fc19883b7001a003c00f85bf002601d406084291aaa039c172806d00e22aec15a90670b5a38242248c83166901c6009800f003e00fc1db800d0b7e10a410e8913086a0dcc1df879d0f66375c114406d8026003c00f8075018201367ca80492226046400685bf1a7a08740fa821304fe09d418184e1008b12d425b845d014500fe009800f003e35540738d3d03ae0b940068b15156e0076348844d015a089a009c013003a003c00f821d013e0034007801f076e01cc8c58d3d1aaa2a2c0eb80e708961a4405681b4803b004c007801f043a01cc0d689f501b5004e022804b0f9600d469e803f002600746ab813500e100767e681f7009634f46aa80e700261f2c15d801d1aa2044c0a182cd001a16b40eb804d165a2aec1d280b9056a221a026c1d7006a44bc03682d3058e0132036c7fb001900766aa80e71a7a075c007801f00ea00345698ad1003a16b42258691015a0532022cfcd03ee003c00f80752266087400685bf1f060d645578d5501ce02947dc80af0b5a0984563806d020a011415a8e09016502be007801f043a3e0c1ac80a5006a2abc7e6804b001a16fc56c814115a209ac6a085ed06d63f5487180bb02b902961bd825c80e337fc02585152266095c8214045a266012c28a8b872086115c5c1863300e100fe01f80448147117c08f408188ba1312038c457147e2e0c20b816b21d901360408175004d0116025803506f23cb40d0403f8f4e004e006800f003e16fc011400d801e007c009803f001a2c3451e8b1b074601d413980c11aa20b9469e8aa91662075c560807b009a2cfc1b9818908722d143ce8fbd077e2d1c2198044809b00340078b0d0f4e003401f800f003e01d40608b0d1aa22aa4560807b05ca2cc42268d5501ce00d451e801315d600ac126804d21fa0f7404787270e3e1c8c3b78d170f6a08cc747846d168e041c25d804514763c2a026c00d001e0e1c586400d807e003c00f83b7004244ac02680750182352c6a880a300e2029405f800d0ad62bb2006cd3d03ae003c00f80af001a2ac2057c331095a15245c440a5809a352c007801f014601c401f83b7004244ac5878adf095a2c2a051c03f001e007c03a80c11aa2352c17282ed15bd01c602684071a960edc010800f003e2c3c5838adf03ca062455a404d9a9600fc0078b03003e288410e8ae1009a2c640e281a500e22c540b08a9f035209344a94071801e007c01f804d163206945818035076e008458e90610eaa01d43918745018235442138a9e809b00fc0078407160500fe007801f007e09cc01f800f003e0874038804d013f355c0d6407d83b60032038c3b7007e003c00f918b076e0084007801f00fa003c00f821d00e101f60398a9080e306b40398d51015d0136007801f043a408201fc00f003e00fc586804d1aae451a026c03f001e007c8a3803f009a2ce45988d5115520294560404d801e007c01f8f83228d00fe01f83b7004200d43d28016807f004c0388d4b001e0edc0108b0f003e07ec01f8b09074e012c10e8adf092615342aa86ad11fe2c441b680c71a820132038cd4b001e2c1c01f8b09003e0edc0108b0f074e2b7c83084931a5a15543d1830b11fd00fe007801f1f06031a011c21d1fa9005e1bc8f2d00960682007c071001e0edc00b821d01a206b400783b7002e0874068803f1512008c548810100ae005403e836d06ea0dbc54687e9150901f600783b7002e08740688a8f007e2a240808e2114fe147c02b802900b6075c720403f801e0edc00b821d01a201f4545844b151e00fc19780051526022634580ce80fb003c1db8017043a034403e8a8913ea008c54880bd035901f600783b7002e0874068807d150a0e8c1978a8f22ee29ea03ec023001e0edc00b821d01a22a4403e81ad151e27dc4fa823d0d2229fc270841121b2363c2b98a8d14f6053c06a851701e6113407e824f07ba094a03ec37521b22a32011c01700e6008c03e800f076e005c10e80d1074e2a2c53d85ab065e113c3cc875b0d0d008e00783b7002e087406881ad002e01cc00b807d0b56022481683dd0046040400783b7043a03447108a7e8113005c039800f076e005c10e80d114f6003c1db8017043a0344544807d074e0cbc8b5407d802e003c1db821d01a209ca00ec07d0a962cb2007c3b70042) (ReplayFast.packedGroup 6 0xbca093c183000a0ba4016812705a613748db8a6b09c600b42d681dd19e62cbc5a18a6f1d850b4e57b91b715f60dc428b84e31d862c043c2868b0fca085c2e785c101e22aca093c18305d2001409382d309ae1cc453582f085a70014174818300de049e26b84571c0209ac2dc85a9003628646dc87311d0e2bec34483710a2e049a0c1c00505d200440c18a9f15e62c5c01682f9162a0f840378acd09ee37641e08b1f06da0b4a17cc731163201bc566878106da17fa0c1c00505d2060c54d82bf152e13dc8058a6b0bfe2a9a179caa706e217fa0c1c00505d20bcc1d782f900de1cc417d802d065e16b46798b3703062cba17dc37114d613dc56a42f995f22bdc17c90bd15910be68b78f4885e7470c00242f199e607e456a8d330202388457442e9800a00441e284dd23860f141e1836d03960ba454f8b15162e3d2416242e987860db40e582e915321cc40398aa685d3470c1e283c306da072c17482c589ee13d41628ad085d304b401683af078a0cbc39884f51bf201241a2877d0f061e1c69a8ffd0aaa09a413285a90e0e0ba41f0844b01ee3d1c59e42e980e62cba002c01101d6084c17480d5000a02f407182df875e0b3a002c2df05e2001407142f185be0ba406a810101a6086411942e985be01bc06942df80220b7a164c2c902390b7e075804302ea0cbc08e841f0523072c05f40e980f603a481b42458b5a0a42093c1e31f6501c626a84570966102470a4011a1a20042024cac715ca2bbc07b83e105bd00460088175017e067c0e6807121b2068408e83b3009101c60e6819f017e147c197832b024e038c0388e60824f16b40938101023a070415a80ef120d049e02e80d5023a049c0d083b322a104d609a8244855b03d415640cf9e3e2cba008c1cb0022033c1748af121e20bb60378aca85d343c417390f106fa413c2d682e906fe0bb4177c06f152d0bb61f0837d209e41940ee806f15aa2b4c56d85170b850ba61978ac915362c0407b83e11e8e1ec43da8a491a8a2be473090d90a2e2bea067c1cb019e0042173cad705cb01bc57e40cfa1e2416414d8ad08023072c0ba801101c6034c0cf81cd0b5a077400290d90226145c7394005833e0cbc0e680d303420ecc22580cf000a1a2c06b42e180de035216fce6105bb1edc7a340118426073416e80bd0342004408e42dd80ba0474093801103410b665998aab007e2bb2111c5b305b2088a16dcd831e2e3de216cc3cd224a40547e242c7961610ec0d282c6838346e40e08264823f07e473740cb81960e4c08f406180c20cea16bce2b1c0906a6346869103510b4e3459054832337e40c88519018d0b3e19d811c859b0ecc19d42c99aa205d4008c2b5089e078c1d9807b01de374c833873d00222fca163c1e702ae47c486d8f4c858b2b5c54b8ac715b616b4016851f03c21a2c7d942c38d16171a155c5b30556099215fc06f15350aae23c826285530aac13242238b66429c11185d4854b425c363826904f6361214ec06f15fd0a6e0378af6848337e41204293834202fc1ea811c8523078c7f7428f82ae02ca146cb9f174a2e748f18b9a851330ec60f803f173d0276825904d013904d60848134850f3b8c12f863d20850a1628f920885071edc1a3428180623cd413fc11d06760732031cacd00c62b52046c27f011a065a0dac289036909fe0b48ec102fd09e60cf8ec101a509d61da82fa843f0dc410f400580420012139c4c70dc509be2798402803b13ac00e4269873e3d92133c3ad227d098e1e2802084c30f0c01041938076064a099c3e1026509760218a9e849f0cbc1da85ab049d095e6e185d684ab10ec4ec42539bea4822128c7011d6e1c0a0a3c37720960f041a781470efd093e3c98f5a848b0f8c0d14135821a04d211ec3ad095908e628c800f02e9053e0ef814e84630ed40f08230800703d41268003048505260a491408467388405f414f82ae0f62046c0c720f6053a006c00d0119032e00680ca845f00342bb422d801a166a114c00d2231089e0068d78844300348d2421b801a4482109c00d144908360068a288413003462e4203801a29320ffc00d17a507be0068a7683ab003426941cd801a2c9a0e3c00d191106fe0068cec836f00345ea41b5801a32aa0d6c00d193106ae0068cac8353003467441a3801a315a0d0c00d1645067e0068b04833b00346604197801a32f20c8c00d197d061e0068c3c82ff00345e0417b801a2f420bcc00d17ad05de0068bce82eb00345504171801a2f620b5c00d174105a60068bb882c30034677415f801a2ca20aec00d194d056e0068c2e82b3003462a414f801a30020a6c00d172d05160068c10828300345fa4135801a303a08fc00d181904760068ab8823300345fc4113801a2c92088c00d19d5040e0068c5881fb00345e440eb801a2c4a072c00d1941038e0068b2081af003459540d5801a2b3a069c00d15e9031e0068c7a818b003464340c1801a31da05fc00d15c502ee0068c20816f003464240b3801a2ec2057c00d191502b60068a52814b00345c740a3801a2a1a04fc23b052608da036c06d0002088478940879c0e00cc575407583fa1e32039c5171a5e01c63c287e51a3501b628b91ee80c70eb4563823114f9013628d800e8093113c04340458896082201fc1eb07c203ec031401f8a3e085a00ec3f3234d004e3e286e4801f)))) (q (q (q (ReplayFast.packedGroup 6 0x16ac348800d03fa382c3ee87e302ea1c543d78d35004a03ec3f881a108964314237800b092e0192006c05d019206d434881650b560ed40b4802501f600340ae40e59e621b42006c44b023200347538b4f065e0cc43d881ad01ca0a5423840c982ca352c05f80c902d200940ae810fa0f6046206dc32f1711032601281a11a9602fc0ba816500ba41ec8b940c38cc20c52026c1cd00070014061815f1a9600941168f35002a00c40ba8003033e02fc0758f37009a044a001c0d5008616c410083b5033e02fc1f0815703be000c0978d1481873b04012822c81170a0c175402589ca091c06984e5004a047201bc1eb1e2100966a8802509ca05d2012c44d04f20ed406d8247006e1394078911d06da022c18c8313063e00947078f4e804b0f8419791910d1e11c40c687b10a1e1c1c2d485ab004a07c42eb408b81b6139427083e1005a4474078807b0106113413c83b5065e04b424880c902a6030c045871f0d521c8c3948d170e0e1e0c3da85e3103e3a3c2d48e61194611c4087850f0d120b2c168868f03aa1f243d5811b0baa009208dc49106aa10442058cc51331032606d8247006e139427083e1005a44741b680f100f6113413c83b5067a0cbc0968491020e046c23d8e8f05721ce439d8d170e7e1c8c1cc87b10bc6022c04785af08e2030c312824d0d121a3c75d81d50f921dcc2918575054603246f58f4e84f313940b2424789ca036c197800502be04741da82470b623e02123c4e5048e35440ba42478fd60014272815f03fa0ed4123811d01b60cbc88e836d1cf21f6c2aa803d1b9e07346a5841f017d091e27280db000a091c0ba815f076a0cbc08e844d00f603c47b9424789ca001427080eb02be07f408e844d1db61c5c80c810714e9036e1239117048e00140af8213076a036c0758281039a09e4143c4070226155c69e81f3092602fa140c00502be0ed416742519226044a094c3b502520192123c4e5033d08de1c4905683f300dc53040d788963fda066c0cd01ad077673c87db1dc209aa0e9c57113dd0596002815e823f00148058b4080a7402c02980d709f20c7c3308251046d03b687c83710a4d01860bc818901f9001e0af800701d5014607b80ec80370734705815e80231f2c0754005800a006c7758021039a0184028800500360044065c3f120590146030805d000a006c08f8035004213b41f881011e5e0d4c7e990eb1f5e0a84028845903ea17ec73140618042006c002816503a6355c69e8f291aaa07046a8828703ae039c1e782470352032c030811c83a700140e9801b02ca138417b910082cb059408fc021023d059600d8d57000902060f08164803707740029117045a00140ee9117000a006c23190df1e5a0a041d780ea8037001410e899701c600840ee800509aa115c1f890e91c0209ac821801b0b7238f431980810c3507760ee90c7000903b6076814c83bb0014010808981aa07341168f290525004607180d3044e0042002c0051aa2022208fc1a101c6047416681cc819f1cc4093408981122b2c037808915e2001401c819f0113022415f808903f200141168b8d05ce01048db82a9019e01bc55782b50021033e55d80cf03ba047c3ee42a995ee2bec55985ad03c60ad428b844d0d220aa2008c691002105be0b7833a83f3001401c8089039a001401c81f901aa2e34071811d01da113408985170d220b1e08e82270b5a078c154c9fd0fce173213dc69104470ad41fd41f9800a00e45c690d9039a038c16f80ea8307276409e88e2824f352c2d9802104ca161c2ea82a90c8a36ca044c089000a35042d9802104ca250432285b300420994134826107120df40934089865e001404481830072088c56b8ad315922b441d9844b07c607e2111c00500720b94002806f00720cbc57b8af9089645841d98f58830702240c141f98b5a07740fc8e771ce21c5c3e74183865e03540e681a101c60ecc08e80ed0896419a043ca49010d02266a08005800a0afc0028021217a060c002802104f6098432290d107122b2c111808884f709ec00241838306001415fc2c30041060e00282c7000a060c13d8021152e0afc32290d10e62088a0c1c183000a0b1e01084f704c5060e002802103060b0e26e826283070014010818304f609841b6837d162e2b347a48b1484f7008427482628307001401085b306aa09841318645071213a413282d504d217541e68127a24a15bc13d80aa808b0b741a140118b5a077416b87f6800b00140088045161102260378af0808b47840cf4011802200145818b0d008a2bc40938b0708960ebc198819f0c8a02245884127800a067c3988011160601145788b0d00de2b2c0808e071c4200a41638ade808b0ebc1988045160e112c586819f03960f0c1c48645161616b47ac8b110876021e3ee82c2808b470c0cf4005800a021c02240bd80de2b5a043d1e1039901160028b39008a2bf40088b1b039a2aa40438b3100de2b5c27b8dd920162d1c59f8a6b07363b0c07387851c42016c3a38aeb2022075c6184087839a2bf4021802d065e1cc459f8ac100f601bc56b80871d1a069428d81d719f5011600281cd1552072c1e1873115d60db41e28b3f238612ec28d8b31008a0b12002c011000a0ba40c18127153e2bcc8db8b190a2e02f458a911b1cc102f650f80bd00de2b32093c183000a0ba40938a9b236e) (ReplayFast.packedGroup 6 0x2c02f8bb3021a00345d7832f218a4582006c383209e00345da405f803216ac001800b00be1304031838305fd018e022804f039600641da80c915bd017e022804f03962b9a022c003009e00e400c800b011a011401a8383222e43f41a78d55209e0f7428780e700c6017c348818f17c5018e001804f008a445c0468039006a0e0c1a7850f00c600640078bde808b018c0018019008a025c04c84dd20922c3458d91e3167d0266022808d00c62ce204bc045011a018c001838920ca2ce2022c08d0006025c022838920ca2c24001804f20ca023401c809f0031011604b808d0006013c01c80190016026428c8045013a027e01f8be30d16428a04ec03919961dc45e140458132000c027803909ba41240228a9d0006013c01c825d00323a7c54f4045800641941b684dd2092026404b8019076a002c07b802b013a119c1f08789008a438458f409d8132146404b800b0ee22c4204cc097011a000c02781cb0072006404c906506da2c2c001804f007200640178d2f013a1e145f387e50509027600580f707c201145a140998b5609045ee8d01198e1a2c10b4097811a018c001804f0396002c02e84f509c646fc195824113b204dc09f8183016a24fa046c097000602341c18035069e143c0078018812f013c001803900c62aa4005810d089609d400c408d801604340318003009e00e400c83b5011a112c5548a9d0b56147c197802f0f221c1c3df877d01ae0d147788aac811b002c260844b00c6000c02781cb01ee023427a904f237e0db4195820504aa2c2a046c08d001603dc260844b00c62d1c0508b10811f333c66882311971023600580f7021a112c0318019076a035c3df87b3229a3384586408796062c2c4f78b1081032a7c55389ef1559018e0318003009e0014005812d00ba07c40e5809f010e08d41538d590101021e8ef82f50103191419240638e62000a027c00b00de000c8f0804f15f1017e1298f46809f002c037805d000a0854005810d098200641da8003009e2bc41c18d3f0b62080402f8b0109ea46fc03b8afb20fa2bcc2ab898880bf1ab406b87c30fe6179a027c019076a0cbc0278a9b006201640eb8ab30b62080405c404f8032025400540198032001457f8003001600148f0804f000600e40028aab001603dc00181cb000a478459d8aed0896130406c8731168101461b68f491675013e59d8b0f09820e0c760831116890136369801f0961009683a8259053e08ea00fc45f0cfa099200cc06f0017002c85e800280170014001800b009e014400c803501390066027801f003200940018ac9009a2b2c19785bf076a112c02f4051803e2b240288acd004a07f400c804f076a000c1988557022e41942258ad280a3002c56a404f803e0064005802500060db41c1837d009e30b461d80751885013e56a83b508ce1e248708acc803f009400c800b000600e40e5801f07060df41468acb0512010c076803f15d1007e00181cb007200642df800b004a00148279065003e013c0e4805100c600d40a340638b5616fc62483e706561ab4464808680a3000c0e580390b5616fc197833d0e3a023a027c003039616fc01c801f0b560144197833d01022924027828c80a32b2c0e5805d1a7a075c03140198032002c012800315ae2b2456a80391d822a5c56590d101322b3200cc0191a962b5a00ccac7001608740e2802503fa002c002805d15aa069410e821512a1002e0288019011a000c1c480250896002c2878d3f012e030c60d851f1859030e1da8acb1ede2b1a04bc09715ad002e04b8ad7004a000c8df8adb0d16002a00cc097011a000c1c4802500720dfc8df9065003e0064197833d15ae16ac040808f94921f743be9209011d020628f8ac68033112c00180390032143c69f8c4518922e7461d87590f6214ba00cc21d00060204613800f00310206348844b076a002c6158c5306620202005c3b521aa1f743d687af0015007e6118c6918da2e8c2d5868b003e310401a834f0a1e063a04bc003071200147a591b701860f1c25d8ac900723bb407380971595030e00191b7004a46fc1bf8ad315b62b342258138811f31247308baa811b000c1c28d4b155e072c01283b5011a0cec61b408d955e11345658025076a0cbc02fd10715ad01460018389009b41945694025800a2b6200ccc3700722e9a006c00d0f5a035a006c7b10fba48241a58ca88017035c02f85ab1c9d002618f8e5680070594004800300160cbc006400b8012354400181630016002410e816500323b04012808c8033000c1408165036e01340df907b0289000e14080090016354400180191e52352c0ce4019838e3b040634003865e0a040b280031a9606dc0268221028a14c40df4003865e0a040b281c70166000c07d80c50a620502006c025045214d2004c463001a014400490df030d00260b2800900a201342d580e5155e01ec078844d00160ed4197802d07c2178c383824f0e521df405d808f1cc207b4125850f0a2e0064081405181ca0024006816508c6014408e844d00f60424070873f009a178c19790df033d019626f80c2801300340ba80d5026a003410d81650b6208041da873d0e7634b438c80650342002404a81d11d5a067a072c00d02e90326225832f0b560392006c165001a0ed413f400d80623cd4005c00b1aa208b2005c22d02ca0ed402e80c9036a)) (q (ReplayFast.packedGroup 6 0x13d459a84dd165a2b440048b310fde1ef43468272800b038c00084dd09ea2cd459686ad07621492000c0e307762c1c05a800300122cc400285ab01c62a240008d37162a1f740258fcd22ce404c3d781f70aaa3c9c596400981c6352c5728009162a0dfc5978e1703b2055c83090dd160d00266a58ae5001208f459740098e62038a002c1d703ce352457240038006002c0078005071200a48328b2c800b00640048003000a002c0078b33165e003458a806f01390066007800b0052000c58391171659003e031800b8016003c00c801d0196067a00ec01f0033002c00780091e461394176400b803a0064004800b001e001401984e5171a01745058a97024200b4566821f046e2b52019c01d001e0024005801f020240b41ee808c803f0b84004401d800a057c002800f09ca00240378ad8801f00a40028b3b003a3c8c0148b090012002c0f4801f0032003a00fc01d09d2002c2d583b500520404612807515cd00660378009803200a40048af88033006400480290086392c8e48197003e002c6a081cb02f604c406240198012010c014801909d2068200cc009005200640888009003e010c014800b1a82072c11c80c48033010c79181cb07820db400c401d8052068200cc0090052002c59b8b0900e62b9a007c02915a50026021800b000a16fc26a8457008a034c0e5800b0012006400780bf0a3e067a007c00f017d00660218e4b0086002c2df803507e20d4c0d990e88013072c05f80090032003e0218b8d001e05d200cc0430016143c0b38190801f003c00f40098086135402e80190c92002419140198c1a007406a81cb00862e340ba801f003202fa00ec66100ca010c7258457003a135400585bf1c0e00cc08a804f1a0e3c92022c4e320ae0994026841d008a3a1a026c04d04c9011613e89ca803f001457f8043008a416402f8045008600a4002805d0c1a058426a8457024209ac208808503ba013c00f86d280bf01140218029000a392c1bf81f902c207bc07f4045808601148e48164808b010c014800b000a017c0b08cdd19fe3c8c0e58cc9008a324a02fc00502be475c021c0030086027c0e58af6808700a40058003165a038c26e8e19222e41940508b2e805300a4001804301c500a60148d41005200e402f800315ed017e02180291aa2000c0378ad080873504014c08900863474014404f820205542188fd28053010c0448491001616fc02e802900be0cf404781cb02460f8c02784e91c3237e41958935027e04f44978dc511bd013e00585ad00520f8c027805f065e0ecc04c408f812e023c0148ac8812f023c00580970b5600a42df81fd0172393c3f58dd7029102e6047802915b5025e04b80050539025e04b805f0052002c0028c39043230a204bc08f1c42002c014805f065e0ecc0738e5d155d023e0148043064e0224248805d021a0ca40378b0109d2131c091892c80bf025c047802900860224248800500ba072c2748f231c32320460e8c7f0246017a047c043011247240474097808602247918029012d023e01480430112124402e84e91e46416409180b9011e017c56540b9800a2c3a047c00b0b7e023a02fc10d000a017a04bc2ed0112010c7918af080eb002c28f832f01723eea014c04301123a340eb8e07005230946ab809700ea2c4418e8ade80eb13c4535807481730f742e48d471eb501d6005917100e9025e8788c251aae002c0028b0f15da2c74022811e80eb402c005800516823ed458540438112002c0028003012e010c27b90f101720f1c1b68b3315ee01d458a40b98112010c27b8003016b386459740438086000c568409da1e22b4204bc08903960274002800316662cd418e8ae48087022404b81cb008602768df809d013e002c001904f070602861b68073160d027e0018ae4813b000c5974043808600140018b328087010c04b81cb009e002c0018b3515ca4674597404381120434005800306fe2c5459a80430d5a0804094409780060a6a044c00b01120cbc04b804f076600140af80d50b56454408e4099955e0ab47534089812e12440cf800b0b7e022204bc2c900150236112823280c7000c071405f898e124448d83eb1b56140449689330dba24e2027c063009e072c54d404f9532025c0ba804f1e46017c046406382ea025c177812d184a3a3454c81d700c5025e0018aa2809f013c2748e1920b2097454f8e9f154d013e005800509d2416470c804f1799017e274800b000a017c5e3408d9e462eba031c00515560ecc00585ab1e4613a454b8a9d02020cbc795822480bf386482c8bc504622efa027cbe5008b0dc4039400b809e002c001805f15a1002e001804521a22c5402191e1165a04340028b33029e002a02fd0bd0089013e8e180458016000c0e680e3008a034c6a0804982ea066408e40459f4a0354002815f03e23ea40ba801984861d5c08e82270e7603a2005c00b1a96072c0018b3115fa309405e400d8aae0dc412d400b817e471c001c003009e00e40e58045153200340228003009e072c00c83b5001603dc02483831d82445c87e904f19220f7464a84c1021a1a3c06b8f3d08e5012600680450006013c00c83b50016072c8f08adf01ee072c5738aeb089613040a5400d808a000c02781cb0072002c0968463001a138c88b873115322b7c6fc8048801b00642d580450006013c0e58039076a) (ReplayFast.packedGroup 6 0x1d1439d801702d2347c0ff803501fa01340c48176809b077c0108179029a48443ab873b002e05a4101800b02023874137817b001205c201ac1df004205e40a692110eae1cec00b89af0015005e0a682b5001600847768fa501ce05dc0308cb11cd100368638407006a002c0108017001a00840af400d9d820032019c0811e92021a00ec96512c21b3c4b1401b80022cca005c0550b660074041801b0066013c135834909ca0414160805f0016018c484400b803a015400d8033009e139404185b304d604147778eed008a03d4126804d00a6011c03d830903ca0ad4005404f803a020c027812d011202147778ee3008a04b409180f5049a0244474408980aa007404182ab0209021602a85b30baa006c01980758b66098c32282990275013e0278042803b0074013805500360b0c019405580360152027c01b217a00ca00ec04f003a3504023404f8036015400d8033010a01d485e804e810b130400e812d0b660994248801b006600e4091805305160c2402681a7056a24a449384a302d900ce0108032803f0e24093401b802242f400d91c30021006e00d80111d82007c0148047008602548f08026803f004400d80390039006e00d801f010a014c00d801d005a352c02d804501ce093423b804c810b006c69e8028803f00c402c401b80a6004404281f303ae402c27b90f1077601140ab90610eaa1d1400d823d1a3e007a042c1f3008a014c2ef8215002202140d2801b00860c240fd8987237e0c9a042c1fb03ae010c18490611a721d741154079807e0072037c06f00a501d66a8804280e30ad4704406f8396011201dc44b09820c1a007c06f017e003c0e580d2801f0044007819f043a03440378d4b017d003e109820d00de02fc00780050042073403a80d31bfe00ec1f883530a6638c40f1850f00f205d407a811d044e01ec042873d01be086c0838070810b00143f2876f0b9e0ffc0664079801e0014106821300de02fc6ff803b07e20d4c2998e31032602a42118c6e80eb01bc148400f80de02fc0e5800500de02fc106850702be01bc05f803b039a01d429f834d02260db42d580d303d200440028d551a82039c08e817500f6089c0fd8465001e389203ac3f1000901be0028d41000a058c096806f01a60c2403a8ecd04b2097c14f882f023a09c4136860321d20af409281a10216089c493407580de034c18481e502ea093407a8005023a01d4010832d02bd01d6008816301a2067c72581c5045e07d44a3406f800a05d4096806f0022093408e822700ea1ffc40482bb007a21b420f4075823a11840af406f802205d40b18ecd04b220bc08e827104da43a40d0812520f61ffc0af40658b5a120422691288007000c85d406380062d5a02fc003169501760018a8e80ab000c548405380062a02027c003169901360018a7a808f000c5444045800629fa021c00314f900ce00180a48053000c541402780062a2a00fc00316f900760018a788037000c546401980062a4a008c0030145002e25f8ea480130ec413b40078d5a0ec42638f08800b00240e68005033e038c0058175000e39843c2877d1a5a345c08e80f102dd001e00180a3000a067c00480d101c6002c0ba81cd0426143c28b851f022602fc2b1815f000e081c0d083b10191001e001815f01460354003809521a60682005c009000a038c00c8003001207340518005033e0344106821301c600c4005850f0a3e02fc7d181bb0ac607b489b8007030a3da402a400b839a078c34885ad0022173406a87dd01f2345c69c800a8033000c0e6819f0226145c05180d1003202fc74c80e70d22047422682c6803307340cf81130a2e004406a800303c2067c2d680a304920db415190031bee0682008c003039a028c0cf80d11f4602fc13d811c80130474001802102be038c002819f00120684008801901d60eb40518213040e034c197844d1a962e2405f401980063e0c05140118006028c00481a10042057c0718005033e0354008801901a602c408e40198042001c801836d1d861df43c18d170d5234d4099811c802300240d080e302ea0e74001802102be16c405180d300620474023844d056a42740ed89fd030201e407584110096400c1b5819b004d003e083801080130014071800902ea00840af83b10896067c19785b107321cec6a880d5235a0472004cd4b000a067c071802102be0ec4225832f017e00240078b8901a5003e001802102be0ec4248819f014607c400380530b62047415184548013000c010815f07620cbc051800901a607c43e5805b020e039c2d88ea702390026010815f0762112c06d4005801e034c00281cd0042057c0048003001e00140e6802102a2028a007c0051d820732006c0d300130024075400581c600146aa80e70342112c348800d08e20f74821850f058d00366aa80e70f721ec46968d17001705bc08e40058006084c0518005219e002c10380068017000c0518005219e03ac0af80e301a60024128815f04ce1fac6eb801a80130eb414340058006028c8678021039a08341099101022600140698f7f1e52082c86f8959017e04747588d850a323efc0d48222800b000c05190cf0042073407182b1059d000607183c50006038c0008af715120f0c0028b1512b2177c0048b2d09ea0e2459a81c903a62cba004c4dd01c5001686880e280030014071800109ee))) (q (q (ReplayFast.packedGroup 6 0x1a445778d1d15c9002e003800b00ba004403783c306da004c12480008027431c00840078026001c710810100520072009c01f000e470c05f4007803e001400c8d4b000e191457740078032352c00f80050e622ba4572800d0002001c00e830900421a3c266802315320f840168f8f05d6022c3dc85830025008e266868f001600c40048059089a075c29c8ff88033007c00c800715ca2bac00e8005043a07a4348830900c500660028007003a087400c8b310c8a0c243528b350d1a013200cc005004600646a481d71c42039c003801d00120ad429c8769072a1cba011c21d000e001400e86450d4a0c24348804c8033001c00e8005003e087402e8047008a3524322830903ae1a941938691003216b42668df7137613740134007800e00148788d51003e3bac7f9800106da0e240368e2101ce00ac0118aa3162a06f45974023808644bc03085171bb21a440c68023152901b65758a9915c206f45744007800a13dc8788043003e352c6ec826315ca2b9c576912f000d018658c8b37075610d2011caa9155a16b4038401f80c2008c00f91c30399008e030802300da3f8c008406d8046018400f821d219200047f180d08047008c000836d234501ae6ab801d1e46003a030c06107860012030c061003e2cc4002838307120004597802f047d0186002801f00c2019400083c306da0e244928b3e80cb431c0024023803e058c0114061803e058c10e80611faa0002030c0050c8a08740b1801f000a018400e83090d220cf428f86a5064e26fc398832a80c719140fa86a5064e25ea030c0051aa2007c0308b311546376455d8b35056a03bc2d68e0880c3354400f8163043a3f54000806100f20172030c21d003e058c0fa805b00b2005471c8066803f002c006801e8043039c07c80f51a9e2a8a00fc021003e42f4004801c803f00040308021003e006c2268062803f0084131826109ba007a031c2b50e62055c0f2832f003603cc29c87410ed2347c1ca8b4116862e240c4807709c638ba030d1c30041015607782b5074233c2021c4e50022139470e800480572b04598911d1551002600483c3001d00260148abb06da0024000800f06fa0e2455f802b0976137455e912f1e922a540218ac10a2e00e40b98ab280872afc55b8009001e000401c80cf1a962acc56181af156100ae1e2800e8053470c0074009a18e003a003caef02722b82000c19f078a13a40cf83c509ee00045878029160e001c586817d15e2076c0cf801d01f22ad429c82b50ed20e543228b10800f00a40f184810fba14e455a4001833e00ac57880550002001c55a81fb0362138c5884007833e0154000802b15e22c241d88007161a16ac0f48e0b1bee1f7400e804307822ad403080f309cd001e584819f00562bc46a58adf078a001c27d800880c30db42d5819f005201ac3e5806703ee2c0c01e88130aae0e245854055833e481455a8d41153a00ac578915520f6007456f8d4b16d100260048b108057067c1e2819f09ba067c03084f500aa01840158029033e256458485df09722c441e183891606177c0e98b0a80c30f140cf405f9dda3cd40a18e1a80ab067c1e2804389ee067a015c01d21a2003a003cab5003a003c0218b0900562bc401c8a9d000e0152021c01d09ba003a015cab5003a00ac00084bb001e010c02ac4f51621010e08583b10d5a035c3e187c5213500ae00784d709de35045848b11000e2a7200ec0d5078a00ac06a804f15a6007456c804321a213d41c48acd15b6072456a89ef0ae229a4888405395ae007456c80d500560db41c1837d07122b2c5668ad500da2b2403981cb158d00ae1e180d4803b014c5638aaf003a2b5c06a804300aa2a5c03d802b00be2b247ea8acb065e147c8ab91090c25017e0298ac701aa00740218055152e00ac557807b02ae2b5c0f08809210600f456682b506620ada02ac0310072231a029caaf056a007456b81e30b5a035402181cb1c422b240738e0915b634741e28ad1097614e4053401d9a96014c14b80d5003a0f142528074803b2b1c14b85b30baa015402f801d00c60184568405380be014a030c463001a161a029c05300c2010c2d980630f960b52031c29704d203542c783c2803b010c14b82690a062b6c0be8ac90b66283c5058b53066a116c718852115aa0a943168ac7038a08440d280ab003901860298aaf008605f456485b30baa09f402f8adb05b60c9c159405f8c8a0352029c05300860d242d9820f057a2abc0f980d5236e2b1c021817d15922b540e281a5055d01560ab805303ae16cc06a80430a8a0d240be8ac9141e282c6b18dc315962b547a190131599014e02185b30a8a0d240be8ac9052e283c5058d2304ae0c0456a81c5158e06940ec894a809f478406a404d864e270a024c2b500c9005e00b80311e6a3544007815a8043003400580171aa2067c0108d4b1a9e3504073800f03b6082455780bb03f6012473781030e823b2a024c20903b6056403e818907620d8486981a2802f352c00b4035801e035200bc00f01aa005c010800d001600d406380ad015e050419780ef00f6012405b909d0b26030410380c48093050415a80ef004202bc0058e1d1d1a3e9406281d70182113c8fe8fd6806b005c010800b000a38747d2804902ba043c0d54017801e0084006816b02fe05e4147814d016648440ef87550eae) (ReplayFast.packedGroup 4 0xc3be87831a2e27a43548d351672010c02781330011004e0078463000a1cc40008463000a0f0c1b681cb0072002c001801302fa2bac5548b3f078a1374162803b1671004e2318005155642f48f080510039003e23180648007003c00290c70005003e0358003800e003c06980131fc60db4003800f0002000c57f801924162b7200cc001000e003c0098d41153600b40018aff01a635240eb91710e622bea009c007001e034c57b80131536354400e8ab31a06024a009c013000e003c57b83db0001004e003800f22de034a007c00f000a072c01c80030036000416c80130b561a44002832f005e147c01f81eb006e3ecc3ee836d1c26419455240139532078c07d80491561003e6a081cb2386003a008c05b090601fa007c00300020cbc0af8175017e00d42d5812b00861d040d08a6d0239000e00585bf000e000c002800f01a606e402940038016177c0038011101201a403381f7020e078c0098a9b1aa2350455980410316000a009c0070b5a078c08385bf0106004c06e81c31565004e0038b6915660ab40e14011800e002c00080150096016402b81d701ce16b40088af30e622bec28b837100262a6c0168fb30d22470c57b4013800e3504154401180b2075c01c81cb07860db41248a99005a00443988df8802309242d68fb3048a)) (q (ReplayFast.packedGroup 3 0x1cc45798e9d15f5003e00380030012001457e800d00020cbc0058d4b15ba350454d8ab301de01ec15a841f02ae077c01e806900ce07dc08391ed039d00260018007002e0732002c005001600e40e58009078a05f40f88f3500be006c8eb8d1d004a00540e080112082019a004c1cb0072002c002800316622bac5548d1d14ce055c5a38ac1055a007412681df061a0ad402a82e3072e0652002c463000a072c01c8003001e0004009873100322bac5548b3f0012146c730401988c6001400587310026177c007800112b2072c01c90bd078a07c41e191e1003a13d4868910306da12e4534803303ee2b9c04d8b368013) (ReplayFast.packedGroup 1 0xe002c0018009000a2bf46a5800d15ba00040078af703be2acc29c877d21a2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28927 : (runProg 6 (evenMask 217) (s28927,get4 s28927 0) p28927).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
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
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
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
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z760 := (m.upC 14 1 [15, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z916 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z977 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1269 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1371 := (m.upC 26 0 [30, 18] (by decide))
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
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1505 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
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
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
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
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1878 := (m.upC 36 0 [38, 32] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1883 := (m.upC 36 0 [32, 52] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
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
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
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
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2668 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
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
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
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
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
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
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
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
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3240 := (m.upC 62 1 [63, 60, 46] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3290 := (m.lowC 63 0 [61, 59, 55, 47, 31] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 50] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4423 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 50] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4487 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [42, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4659 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 61] [32] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 49, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 31, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 47, 50] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [42, 49, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 59, 61] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [58] 0 1 (by decide))
  have Z5961 := (m.poolC false [3, 9] [24] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [24] 1 0 (by decide))
  have Z5963 := (m.poolC false [3, 9] [58] 0 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [58] 0 1 (by decide))
  have Z5965 := (m.poolC false [3, 12] [24] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5967 := (m.poolC false [3, 12] [58] 0 0 (by decide))
  have Z5968 := (m.poolC false [3, 12] [58] 0 1 (by decide))
  have Z5969 := (m.poolC false [3, 15] [24] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [24] 1 0 (by decide))
  have Z5971 := (m.poolC false [3, 15] [58] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [58] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [24] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [24] 1 0 (by decide))
  have Z5975 := (m.poolC false [3, 17] [58] 0 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [58] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [58] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z5997 := (m.poolC false [3, 39] [24] 0 0 (by decide))
  have Z5998 := (m.poolC false [3, 39] [24] 1 0 (by decide))
  have Z5999 := (m.poolC false [3, 39] [58] 0 0 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 45] [24] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 45] [58] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 45] [58] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 46] [24] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 46] [58] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 51] [24] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 51] [58] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 53] [24] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 53] [58] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 54] [24] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 54] [58] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 46] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [24] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 39] [24] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 34] [24] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 46] [58] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 51] [58] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 53] [58] 0 1 (by decide))
  have Z6562 := (m.poolC false [33, 54] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 45] [24] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 45] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6592 := (m.poolC false [34, 53] [58] 0 1 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6608 := (m.poolC false [39, 45] [58] 0 1 (by decide))
  have Z6614 := (m.poolC false [39, 51] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6620 := (m.poolC false [39, 53] [58] 0 1 (by decide))
  have Z6624 := (m.poolC false [39, 54] [58] 0 1 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 45] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 12, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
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
  have Z6869 := (m.poolC false [3, 45, 46] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 45, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 45, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 45, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 45, 63] [] 0 0 (by decide))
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
  have Z7037 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 45] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 46] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 46] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 39, 46] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 45, 54] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 45] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 39, 45] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 45, 46] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 46, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 46, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 23, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 23, 54] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 33, 46] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [12, 39, 53] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 45, 46] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 45, 63] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 46] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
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
  have Z7476 := (m.poolC false [15, 45, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 45, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 45, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 46, 53] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 45, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 45, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 46, 53] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 45, 46] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 45, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 45, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 45, 54] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 45, 46] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 45, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 46, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 46, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 45, 46] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 45, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 45, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 45, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 46, 53] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [39, 45, 46] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [39, 45, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [39, 45, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [39, 45, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [39, 46, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [45, 46, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [45, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [45, 46, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [45, 53, 63] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [46, 51, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [46, 53, 63] [] 0 0 (by decide))
  intro h4 h8 h21 h30 h38 h56 h68 h70 h77 h85 h94 h102 h103 h108 h120
  have u4 := negOk (f:=f) (i:=4) (fun eq => h4 ((cell (p:=z) (x:=3) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u72 := (R u8 Z353 8)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have u69 := (R u101 (R u70 (R u65 Z227 65) 70) 101)
  have good : Claims4 f s28927 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3854,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u21 Z1164 21),(R (R (R Z5965 u4 4) u68 68) u77 77),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2163,(R Z7354 u77 77),Z2163,Z2163⟩,(R u121 Z2930 121)⟩,⟨⟨(R Z455 u77 77),Z4468,(R Z455 u77 77),(R Z455 u77 77)⟩,⟨(R u91 Z1390 91),(R (R Z6736 u4 4) u68 68),(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨Z2368,Z7530,Z2368,Z2368⟩,(R u121 Z3144 121)⟩,⟨⟨(R u70 Z712 70),Z5117,(R u70 Z712 70),(R u70 Z712 70)⟩,⟨(R u91 Z1596 91),(R (R Z6828 u4 4) u68 68),(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨Z2511,Z7845,Z2511,Z2511⟩,(R Z3315 u120 120)⟩,⟨⟨Z930,Z5493,Z930,Z930⟩,⟨(R u108 Z1852 108),Z7135,(R u108 Z1852 108),(R u108 Z1852 108)⟩,Z2657,Z3635⟩⟩,⟨⟨⟨(R u65 Z27 65),Z4056,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u8 Z1204 8),(R (R Z5996 u4 4) u68 68),(R u8 Z1204 8),(R u8 Z1204 8)⟩,⟨(R u108 Z2253 108),Z7403,(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u57 Z2949 57)⟩,⟨⟨Z507,Z4548,Z507,Z507⟩,⟨(R u91 Z1422 91),(R (R Z6756 u4 4) u68 68),(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨Z2407,Z7652,Z2407,Z2407⟩,(R Z3206 u94 94)⟩,⟨⟨(R Z771 u77 77),Z5210,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R Z1653 u94 94),(R (R Z6857 u4 4) u68 68),(R Z1653 u94 94),(R Z1653 u94 94)⟩,Z2561,Z3413⟩,⟨⟨Z989,(R (R Z5649 u56 56) u120 120),Z989,Z989⟩,⟨(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),Z7194,(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103),(R (R (R u101 (R Z1904 u69 69) 101) u102 102) u103 103)⟩,(R Z2695 u120 120),Z3692⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4208,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u57 (R u27 Z1269 27) 57),(R (R Z6024 u4 4) u68 68),(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u108 Z2272 108),Z7448,(R u108 Z2272 108),(R u108 Z2272 108)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z560,Z4668,Z560,Z560⟩,⟨(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z6776 u4 4) u68 68) u77 77),(R (R (R Z1498 u77 77) u85 85) u94 94),(R (R (R Z1498 u77 77) u85 85) u94 94)⟩,⟨Z2439,Z7745,Z2439,Z2439⟩,Z3257⟩,⟨⟨Z806,Z5301,Z806,Z806⟩,⟨(R Z1733 u38 38),(R (R Z6879 u4 4) u68 68),(R Z1733 u38 38),(R Z1733 u38 38)⟩,Z2584,Z3488⟩,⟨⟨(R Z1036 u68 68),(R (R Z5747 u56 56) u120 120),(R Z1036 u68 68),(R Z1036 u68 68)⟩,⟨(R (R (R Z2059 u72 72) u102 102) u103 103),Z7249,(R (R (R Z2059 u72 72) u102 102) u103 103),(R (R (R Z2059 u72 72) u102 102) u103 103)⟩,Z2760,Z3754⟩⟩,⟨⟨⟨(R u8 Z309 8),Z4384,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u27 Z1364 27),Z6562,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R Z2325 u77 77),Z7474,(R Z2325 u77 77),(R Z2325 u77 77)⟩,(R u108 Z3095 108)⟩,⟨⟨(R Z640 u5 5),(R (R Z5038 u56 56) u120 120),(R Z640 u5 5),(R Z640 u5 5)⟩,⟨(R u30 Z1519 30),(R (R Z6797 u4 4) u68 68),(R u30 Z1519 30),(R u30 Z1519 30)⟩,⟨(R u108 Z2468 108),Z7795,(R u108 Z2468 108),(R u108 Z2468 108)⟩,Z3283⟩,⟨⟨(R Z878 u85 85),(R (R Z5412 u56 56) u120 120),(R Z878 u85 85),(R Z878 u85 85)⟩,⟨Z1799,Z7070,Z1799,Z1799⟩,Z2626,Z3568⟩,⟨⟨(R u21 Z1102 21),(R (R Z5849 u56 56) u120 120),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z2135,Z7285,Z2135,Z2135⟩,Z2824,Z3813⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3861,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1183,(R (R Z5969 u4 4) u68 68),Z1183,Z1183⟩,⟨(R Z2194 u44 44),(R Z7362 u77 77),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z2934 121)⟩,⟨⟨Z480,Z4488,Z480,Z480⟩,⟨Z1394,(R (R Z6742 u4 4) u68 68),Z1394,Z1394⟩,⟨(R Z2377 u102 102),Z7543,(R Z2377 u102 102),(R Z2377 u102 102)⟩,Z3158⟩,⟨⟨Z726,(R (R Z5134 u56 56) u120 120),Z726,Z726⟩,⟨(R u30 Z1620 30),(R (R Z6843 u4 4) u68 68),(R u30 Z1620 30),(R u30 Z1620 30)⟩,(R u121 Z2529 121),Z3325⟩,⟨⟨Z934,Z5567,Z934,Z934⟩,⟨(R u108 Z1861 108),Z7147,(R u108 Z1861 108),(R u108 Z1861 108)⟩,(R Z2668 u56 56),Z3644⟩⟩,⟨⟨⟨Z35,Z4084,Z35,Z35⟩,⟨(R u8 Z1218 8),(R (R Z6000 u4 4) u68 68),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨(R u108 Z2259 108),Z7409,(R u108 Z2259 108),(R u108 Z2259 108)⟩,(R u57 Z2956 57)⟩,⟨⟨Z511,(R (R Z4576 u56 56) u120 120),Z511,Z511⟩,⟨(R u91 Z1426 91),(R (R Z6761 u4 4) u68 68),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨Z2418,Z7663,Z2418,Z2418⟩,(R Z3210 u94 94)⟩,⟨⟨Z775,Z5251,Z775,Z775⟩,⟨Z1657,(R (R Z6861 u4 4) u68 68),Z1657,Z1657⟩,Z2568,Z3420⟩,⟨⟨Z1011,Z5670,Z1011,Z1011⟩,⟨(R u37 Z1962 37),Z7200,(R u37 Z1962 37),(R u37 Z1962 37)⟩,Z2700,Z3718⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4272,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z6162,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2276,Z7452,Z2276,Z2276⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨(R (R Z589 u4 4) u44 44),Z4691,(R (R Z589 u4 4) u44 44),(R (R Z589 u4 4) u44 44)⟩,⟨(R u30 Z1503 30),(R (R Z6781 u4 4) u68 68),(R u30 Z1503 30),(R u30 Z1503 30)⟩,⟨Z2449,Z7761,Z2449,Z2449⟩,Z3262⟩,⟨⟨Z815,Z5315,Z815,Z815⟩,⟨Z1752,(R (R Z6883 u4 4) u68 68),Z1752,Z1752⟩,Z2588,Z3496⟩,⟨⟨(R Z1040 u68 68),Z5777,(R Z1040 u68 68),(R Z1040 u68 68)⟩,⟨(R u57 Z2067 57),Z7257,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R (R Z2776 u38 38) u56 56),Z3760⟩⟩,⟨⟨⟨(R (R (R Z349 u69 69) u72 72) u103 103),Z4412,(R (R (R Z349 u69 69) u72 72) u103 103),(R (R (R Z349 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1377 27),Z6590,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨Z2341,Z7480,Z2341,Z2341⟩,Z3100⟩,⟨⟨Z672,Z5060,Z672,Z672⟩,⟨(R u30 Z1526 30),(R (R Z6802 u4 4) u68 68),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u108 Z2472 108),Z7807,(R u108 Z2472 108),(R u108 Z2472 108)⟩,Z3293⟩,⟨⟨Z904,Z5432,Z904,Z904⟩,⟨Z1815,Z7086,Z1815,Z1815⟩,Z2639,Z3598⟩,⟨⟨(R u30 Z1110 30),(R (R Z5858 u56 56) u120 120),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨(R u108 Z2145 108),Z7291,(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R Z2831 u56 56),Z3818⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3866,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1195 u85 85),(R (R Z5973 u4 4) u68 68),(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u108 Z2201 108),(R Z7374 u77 77),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z2940 121)⟩,⟨⟨Z485,Z4512,Z485,Z485⟩,⟨(R u27 Z1398 27),(R (R Z6746 u4 4) u68 68),(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨Z2382,Z7558,Z2382,Z2382⟩,(R u30 Z3178 30)⟩,⟨⟨Z739,(R (R Z5161 u56 56) u120 120),Z739,Z739⟩,⟨Z1631,(R (R Z6847 u4 4) u68 68),Z1631,Z1631⟩,Z2544,Z3339⟩,⟨⟨(R u27 Z944 27),Z5589,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u37 Z1880 37),Z7151,(R u37 Z1880 37),(R u37 Z1880 37)⟩,Z2677,Z3663⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4104,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z1232,(R (R Z6008 u4 4) u68 68),Z1232,Z1232⟩,⟨(R u108 Z2264 108),Z7428,(R u108 Z2264 108),(R u108 Z2264 108)⟩,(R u121 Z2976 121)⟩,⟨⟨(R u27 Z522 27),(R (R Z4608 u56 56) u120 120),(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1430 91),(R (R (R Z6765 u4 4) u68 68) u77 77),(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R Z2429 u103 103),Z7674,(R Z2429 u103 103),(R Z2429 u103 103)⟩,Z3234⟩,⟨⟨Z783,(R (R Z5264 u56 56) u120 120),Z783,Z783⟩,⟨(R u37 (R u1 Z1672 1) 37),(R (R Z6871 u4 4) u68 68),(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,Z2574,Z3437⟩,⟨⟨(R Z1015 u4 4),(R (R Z5703 u56 56) u120 120),(R Z1015 u4 4),(R Z1015 u4 4)⟩,⟨(R u37 Z1972 37),Z7207,(R u37 Z1972 37),(R u37 Z1972 37)⟩,(R u37 (R u21 Z2716 21) 37),Z3742⟩⟩,⟨⟨⟨(R Z139 u68 68),Z4288,(R Z139 u68 68),(R Z139 u68 68)⟩,⟨Z1331,Z6366,Z1331,Z1331⟩,⟨(R u37 Z2294 37),Z7459,(R u37 Z2294 37),(R u37 Z2294 37)⟩,(R Z3073 u44 44)⟩,⟨⟨(R u108 Z595 108),(R (R Z4716 u56 56) u120 120),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u30 Z1507 30),(R (R Z6787 u4 4) u68 68),(R u30 Z1507 30),(R u30 Z1507 30)⟩,⟨(R Z2456 u44 44),Z7767,(R Z2456 u44 44),(R Z2456 u44 44)⟩,Z3267⟩,⟨⟨Z826,(R (R Z5336 u56 56) u120 120),Z826,Z826⟩,⟨Z1762,Z7045,Z1762,Z1762⟩,Z2592,Z3517⟩,⟨⟨(R u21 (R Z1065 u5 5) 21),(R (R Z5785 u56 56) u120 120),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u121 Z2096 121),Z7267,(R u121 Z2096 121),(R u121 Z2096 121)⟩,Z2784,Z3778⟩⟩,⟨⟨⟨(R u8 Z362 8),Z4428,(R u8 Z362 8),(R u8 Z362 8)⟩,⟨(R u91 Z1381 91),Z6614,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R Z2354 u38 38),Z7487,(R Z2354 u38 38),(R Z2354 u38 38)⟩,(R u57 Z3118 57)⟩,⟨⟨Z678,Z5077,Z678,Z678⟩,⟨(R u27 Z1571 27),(R (R Z6819 u4 4) u68 68),(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨Z2476,Z7811,Z2476,Z2476⟩,Z3302⟩,⟨⟨Z909,Z5443,Z909,Z909⟩,⟨Z1821,Z7110,Z1821,Z1821⟩,Z2645,Z3604⟩,⟨⟨(R u70 Z1137 70),(R (R Z5870 u56 56) u120 120),(R u70 Z1137 70),(R u70 Z1137 70)⟩,⟨(R u108 Z2154 108),(R Z7308 u77 77),(R u108 Z2154 108),(R u108 Z2154 108)⟩,Z2850,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3881,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1199,(R (R Z5982 u4 4) u68 68),Z1199,Z1199⟩,⟨Z2222,(R Z7390 u77 77),Z2222,Z2222⟩,(R u121 Z2944 121)⟩,⟨⟨Z499,Z4528,Z499,Z499⟩,⟨(R u27 Z1402 27),(R (R Z6750 u4 4) u68 68),(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨Z2394,Z7644,Z2394,Z2394⟩,Z3195⟩,⟨⟨Z759,(R (R Z5189 u56 56) u120 120),Z759,Z759⟩,⟨Z1649,(R (R Z6852 u4 4) u68 68),Z1649,Z1649⟩,Z2554,Z3386⟩,⟨⟨(R u91 Z971 91),Z5600,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z7183 u77 77),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,Z2688,Z3670⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4120,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1252 u72 72) u120 120),(R (R Z6016 u4 4) u68 68),(R (R Z1252 u72 72) u120 120),(R (R Z1252 u72 72) u120 120)⟩,⟨(R u108 Z2268 108),Z7432,(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),Z4652,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u21 Z1467 21),(R (R (R Z6771 u4 4) u68 68) u77 77),(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨(R Z2434 u103 103),Z7740,(R Z2434 u103 103),(R Z2434 u103 103)⟩,Z3245⟩,⟨⟨(R u8 Z792 8),Z5295,(R u8 Z792 8),(R u8 Z792 8)⟩,⟨(R u101 (R u65 Z1703 65) 101),(R (R Z6875 u4 4) u68 68),(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,Z2580,Z3445⟩,⟨⟨Z1026,Z5735,Z1026,Z1026⟩,⟨Z2016,Z7230,Z2016,Z2016⟩,(R u101 Z2738 101),Z3747⟩⟩,⟨⟨⟨(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),Z4312,(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z296 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1354 u94 94),Z6538,(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u101 Z2307 101),Z7464,(R u101 Z2307 101),(R u101 Z2307 101)⟩,(R Z3077 u44 44)⟩,⟨⟨(R u108 Z607 108),Z4728,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨(R u30 Z1513 30),(R (R Z6791 u4 4) u68 68),(R u30 Z1513 30),(R u30 Z1513 30)⟩,⟨Z2464,Z7786,Z2464,Z2464⟩,Z3274⟩,⟨⟨(R u21 (R u1 Z842 1) 21),(R (R Z5378 u56 56) u120 120),(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨Z1775,(R Z7056 u77 77),Z1775,Z1775⟩,Z2606,Z3524⟩,⟨⟨(R u21 Z1096 21),(R (R Z5839 u56 56) u120 120),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨(R u121 Z2109 121),Z7271,(R u121 Z2109 121),(R u121 Z2109 121)⟩,(R (R Z2803 u102 102) u120 120),Z3787⟩⟩,⟨⟨⟨Z406,Z4452,Z406,Z406⟩,⟨(R u91 Z1385 91),(R (R Z6731 u4 4) u68 68),(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨Z2359,Z7506,Z2359,Z2359⟩,(R u121 Z3137 121)⟩,⟨⟨(R u30 Z687 30),Z5086,(R u30 Z687 30),(R u30 Z687 30)⟩,⟨(R u91 Z1586 91),(R (R Z6824 u4 4) u68 68),(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨(R u108 Z2480 108),Z7835,(R u108 Z2480 108),(R u108 Z2480 108)⟩,(R Z3311 u120 120)⟩,⟨⟨Z921,(R (R Z5460 u56 56) u120 120),Z921,Z921⟩,⟨(R u108 Z1846 108),Z7115,(R u108 Z1846 108),(R u108 Z1846 108)⟩,Z2650,Z3619⟩,⟨⟨(R u21 Z1151 21),(R (R Z5961 u4 4) u68 68),(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨(R u108 Z2158 108),(R Z7335 u77 77),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R (R Z2857 u103 103) u120 120),Z3833⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3858,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z1180,(R (R (R Z5966 u4 4) u68 68) u77 77),Z1180,Z1180⟩,⟨Z2168,(R Z7356 u77 77),Z2168,Z2168⟩,(R u121 Z2931 121)⟩,⟨⟨Z459,Z4472,Z459,Z459⟩,⟨(R u91 Z1391 91),(R (R Z6738 u4 4) u68 68),(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2371,Z7536,Z2371,Z2371⟩,(R u121 Z3149 121)⟩,⟨⟨(R u70 Z715 70),(R (R Z5123 u56 56) u120 120),(R u70 Z715 70),(R u70 Z715 70)⟩,⟨(R u91 Z1597 91),(R (R Z6839 u4 4) u68 68),(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R u121 Z2516 121),Z7847,(R u121 Z2516 121),(R u121 Z2516 121)⟩,(R Z3316 u120 120)⟩,⟨⟨Z931,(R (R Z5504 u56 56) u120 120),Z931,Z931⟩,⟨(R u108 Z1855 108),Z7139,(R u108 Z1855 108),(R u108 Z1855 108)⟩,Z2661,Z3637⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4060,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u8 Z1207 8),(R (R Z5997 u4 4) u68 68),(R u8 Z1207 8),(R u8 Z1207 8)⟩,⟨(R u108 Z2254 108),Z7406,(R u108 Z2254 108),(R u108 Z2254 108)⟩,(R u57 Z2950 57)⟩,⟨⟨Z508,Z4552,Z508,Z508⟩,⟨(R u91 Z1423 91),(R (R Z6758 u4 4) u68 68),(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨Z2411,Z7654,Z2411,Z2411⟩,(R Z3207 u94 94)⟩,⟨⟨(R Z772 u77 77),Z5221,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R Z1654 u94 94),(R (R Z6858 u4 4) u68 68),(R Z1654 u94 94),(R Z1654 u94 94)⟩,Z2563,Z3415⟩,⟨⟨Z993,(R (R Z5659 u56 56) u120 120),Z993,Z993⟩,⟨(R u37 Z1959 37),Z7197,(R u37 Z1959 37),(R u37 Z1959 37)⟩,(R Z2696 u120 120),Z3694⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4212,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z6134,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u108 Z2273 108),Z7449,(R u108 Z2273 108),(R u108 Z2273 108)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z565,Z4672,Z565,Z565⟩,⟨(R (R Z1499 u77 77) u85 85),(R (R (R Z6777 u4 4) u68 68) u77 77),(R (R Z1499 u77 77) u85 85),(R (R Z1499 u77 77) u85 85)⟩,⟨Z2443,Z7754,Z2443,Z2443⟩,Z3258⟩,⟨⟨Z807,(R (R Z5309 u56 56) u120 120),Z807,Z807⟩,⟨(R Z1734 u38 38),(R (R Z6880 u4 4) u68 68),(R Z1734 u38 38),(R Z1734 u38 38)⟩,Z2585,Z3489⟩,⟨⟨Z1037,(R (R Z5748 u56 56) u120 120),Z1037,Z1037⟩,⟨(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),Z7252,(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2060 u72 72) u102 102) u103 103) u120 120)⟩,Z2762,Z3755⟩⟩,⟨⟨⟨(R u8 Z310 8),Z4396,(R u8 Z310 8),(R u8 Z310 8)⟩,⟨(R u27 Z1365 27),Z6564,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨Z2329,Z7476,Z2329,Z2329⟩,Z3096⟩,⟨⟨(R Z642 u5 5),(R (R Z5043 u56 56) u120 120),(R Z642 u5 5),(R Z642 u5 5)⟩,⟨(R u30 Z1521 30),(R (R Z6798 u4 4) u68 68),(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨Z2469,Z7803,Z2469,Z2469⟩,(R Z3288 u56 56)⟩,⟨⟨Z883,(R (R Z5413 u56 56) u120 120),Z883,Z883⟩,⟨(R Z1812 u103 103),Z7074,(R Z1812 u103 103),(R Z1812 u103 103)⟩,Z2627,Z3570⟩,⟨⟨(R u30 (R u21 Z1104 21) 30),Z5852,(R u30 (R u21 Z1104 21) 30),(R u30 (R u21 Z1104 21) 30)⟩,⟨Z2137,Z7286,Z2137,Z2137⟩,(R Z2827 u56 56),Z3814⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3862,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z1184,(R (R Z5970 u4 4) u68 68),Z1184,Z1184⟩,⟨(R Z2195 u44 44),(R Z7365 u77 77),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z2936 121)⟩,⟨⟨Z481,(R (R Z4500 u56 56) u120 120),Z481,Z481⟩,⟨(R u27 Z1395 27),(R (R Z6743 u4 4) u68 68),(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R Z2379 u102 102),Z7544,(R Z2379 u102 102),(R Z2379 u102 102)⟩,Z3172⟩,⟨⟨Z728,(R (R Z5144 u56 56) u120 120),Z728,Z728⟩,⟨(R u30 Z1621 30),(R (R Z6844 u4 4) u68 68),(R u30 Z1621 30),(R u30 Z1621 30)⟩,(R u121 Z2532 121),Z3326⟩,⟨⟨Z935,(R (R Z5583 u56 56) u120 120),Z935,Z935⟩,⟨(R Z1867 u68 68),Z7148,(R Z1867 u68 68),(R Z1867 u68 68)⟩,(R Z2670 u56 56),Z3645⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4092,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1223 u56 56),(R (R Z6005 u4 4) u68 68),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u108 Z2260 108),Z7410,(R u108 Z2260 108),(R u108 Z2260 108)⟩,(R u121 Z2973 121)⟩,⟨⟨Z512,Z4584,Z512,Z512⟩,⟨(R u91 Z1427 91),(R (R Z6762 u4 4) u68 68),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨Z2420,Z7664,Z2420,Z2420⟩,Z3211⟩,⟨⟨(R Z776 u77 77),Z5257,(R Z776 u77 77),(R Z776 u77 77)⟩,⟨(R Z1658 u94 94),(R (R Z6862 u4 4) u68 68),(R Z1658 u94 94),(R Z1658 u94 94)⟩,Z2570,Z3432⟩,⟨⟨(R Z1012 u4 4),(R (R Z5689 u56 56) u120 120),(R Z1012 u4 4),(R Z1012 u4 4)⟩,⟨(R u37 Z1969 37),Z7201,(R u37 Z1969 37),(R u37 Z1969 37)⟩,(R u37 Z2703 37),Z3719⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4276,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1307,Z6198,Z1307,Z1307⟩,⟨(R u37 Z2278 37),Z7453,(R u37 Z2278 37),(R u37 Z2278 37)⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨(R (R Z590 u4 4) u44 44),(R (R Z4696 u56 56) u120 120),(R (R Z590 u4 4) u44 44),(R (R Z590 u4 4) u44 44)⟩,⟨(R u30 Z1504 30),(R (R Z6783 u4 4) u68 68),(R u30 Z1504 30),(R u30 Z1504 30)⟩,⟨Z2450,Z7762,Z2450,Z2450⟩,Z3263⟩,⟨⟨Z819,(R (R Z5323 u56 56) u120 120),Z819,Z819⟩,⟨(R Z1759 u102 102),(R Z7037 u77 77),(R Z1759 u102 102),(R Z1759 u102 102)⟩,Z2589,Z3508⟩,⟨⟨(R Z1041 u68 68),(R (R Z5779 u56 56) u120 120),(R Z1041 u68 68),(R Z1041 u68 68)⟩,⟨(R u57 Z2070 57),Z7260,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R (R Z2777 u38 38) u56 56),Z3763⟩⟩,⟨⟨⟨(R (R (R Z350 u69 69) u72 72) u103 103),Z4416,(R (R (R Z350 u69 69) u72 72) u103 103),(R (R (R Z350 u69 69) u72 72) u103 103)⟩,⟨(R u91 Z1378 91),Z6592,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R Z2350 u38 38),Z7481,(R Z2350 u38 38),(R Z2350 u38 38)⟩,Z3105⟩,⟨⟨(R u30 Z674 30),Z5072,(R u30 Z674 30),(R u30 Z674 30)⟩,⟨(R u27 Z1554 27),(R (R Z6803 u4 4) u68 68),(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R u108 Z2473 108),Z7808,(R u108 Z2473 108),(R u108 Z2473 108)⟩,Z3294⟩,⟨⟨Z905,Z5433,Z905,Z905⟩,⟨(R Z1817 u103 103),Z7087,(R Z1817 u103 103),(R Z1817 u103 103)⟩,Z2641,Z3601⟩,⟨⟨(R u30 Z1113 30),Z5860,(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨(R u108 Z2147 108),(R Z7297 u77 77),(R u108 Z2147 108),(R u108 Z2147 108)⟩,Z2843,Z3820⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3868,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R Z1196 u85 85),(R (R Z5974 u4 4) u68 68),(R Z1196 u85 85),(R Z1196 u85 85)⟩,⟨(R u108 Z2203 108),(R Z7375 u77 77),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z2941 121)⟩,⟨⟨Z492,Z4516,Z492,Z492⟩,⟨(R u27 Z1399 27),(R (R Z6747 u4 4) u68 68),(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨Z2385,Z7559,Z2385,Z2385⟩,Z3186⟩,⟨⟨Z755,Z5172,Z755,Z755⟩,⟨Z1640,(R (R Z6848 u4 4) u68 68),Z1640,Z1640⟩,Z2547,Z3341⟩,⟨⟨(R u27 Z945 27),Z5592,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u37 Z1882 37),Z7161,(R u37 Z1882 37),(R u37 Z1882 37)⟩,Z2682,Z3665⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z4108 u56 56) u120 120),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z1238,(R (R Z6010 u4 4) u68 68),Z1238,Z1238⟩,⟨(R u108 Z2265 108),Z7429,(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u121 Z2977 121)⟩,⟨⟨(R u27 Z531 27),Z4620,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨Z1446,(R (R (R Z6767 u4 4) u68 68) u77 77),Z1446,Z1446⟩,⟨(R Z2430 u103 103),Z7675,(R Z2430 u103 103),(R Z2430 u103 103)⟩,Z3239⟩,⟨⟨Z784,Z5266,Z784,Z784⟩,⟨(R u37 (R u1 Z1678 1) 37),(R (R Z6872 u4 4) u68 68),(R u37 (R u1 Z1678 1) 37),(R u37 (R u1 Z1678 1) 37)⟩,Z2577,Z3439⟩,⟨⟨Z1016,(R (R Z5704 u56 56) u120 120),Z1016,Z1016⟩,⟨(R u37 Z1973 37),Z7210,(R u37 Z1973 37),(R u37 Z1973 37)⟩,(R u101 Z2729 101),Z3743⟩⟩,⟨⟨⟨(R u70 Z290 70),Z4292,(R u70 Z290 70),(R u70 Z290 70)⟩,⟨Z1347,Z6370,Z1347,Z1347⟩,⟨(R u37 Z2296 37),Z7460,(R u37 Z2296 37),(R u37 Z2296 37)⟩,Z3074⟩,⟨⟨(R u108 Z598 108),(R (R Z4719 u56 56) u120 120),(R u108 Z598 108),(R u108 Z598 108)⟩,⟨(R u30 Z1509 30),(R (R Z6788 u4 4) u68 68),(R u30 Z1509 30),(R u30 Z1509 30)⟩,⟨(R Z2460 u44 44),Z7782,(R Z2460 u44 44),(R Z2460 u44 44)⟩,Z3268⟩,⟨⟨(R Z828 u72 72),(R (R Z5348 u56 56) u120 120),(R Z828 u72 72),(R Z828 u72 72)⟩,⟨(R Z1763 u102 102),Z7047,(R Z1763 u102 102),(R Z1763 u102 102)⟩,Z2593,Z3519⟩,⟨⟨(R u21 (R Z1066 u5 5) 21),(R (R Z5813 u56 56) u120 120),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u121 Z2100 121),Z7268,(R u121 Z2100 121),(R u121 Z2100 121)⟩,Z2797,Z3783⟩⟩,⟨⟨⟨(R u8 Z363 8),Z4432,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u91 Z1382 91),Z6618,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R Z2355 u38 38),Z7488,(R Z2355 u38 38),(R Z2355 u38 38)⟩,(R u57 Z3124 57)⟩,⟨⟨(R u30 Z681 30),Z5079,(R u30 Z681 30),(R u30 Z681 30)⟩,⟨(R u91 Z1580 91),(R (R Z6820 u4 4) u68 68),(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨Z2477,Z7815,Z2477,Z2477⟩,Z3303⟩,⟨⟨Z910,Z5444,Z910,Z910⟩,⟨Z1824,Z7112,Z1824,Z1824⟩,Z2646,Z3613⟩,⟨⟨(R u70 Z1140 70),(R (R Z5871 u56 56) u120 120),(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨(R u108 Z2155 108),(R Z7310 u77 77),(R u108 Z2155 108),(R u108 Z2155 108)⟩,(R (R Z2853 u103 103) u120 120),Z3824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3883,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z1200 u85 85),(R (R Z5984 u4 4) u68 68),(R Z1200 u85 85),(R Z1200 u85 85)⟩,⟨(R u108 Z2250 108),Z7399,(R u108 Z2250 108),(R u108 Z2250 108)⟩,(R u121 Z2945 121)⟩,⟨⟨Z501,Z4536,Z501,Z501⟩,⟨(R u27 Z1403 27),(R (R Z6752 u4 4) u68 68),(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨Z2403,Z7646,Z2403,Z2403⟩,Z3196⟩,⟨⟨Z760,Z5190,Z760,Z760⟩,⟨Z1650,(R (R Z6853 u4 4) u68 68),Z1650,Z1650⟩,Z2557,Z3388⟩,⟨⟨(R u91 Z977 91),(R (R Z5604 u56 56) u120 120),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨(R u101 Z1898 101),Z7188,(R u101 Z1898 101),(R u101 Z1898 101)⟩,Z2689,Z3689⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4176 u56 56) u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1253 u72 72) u120 120),(R (R Z6018 u4 4) u68 68),(R (R Z1253 u72 72) u120 120),(R (R Z1253 u72 72) u120 120)⟩,⟨(R u108 Z2269 108),Z7444,(R u108 Z2269 108),(R u108 Z2269 108)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),(R (R Z4659 u56 56) u120 120),(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z6773 u4 4) u68 68) u77 77),(R (R (R Z1494 u77 77) u85 85) u94 94),(R (R (R Z1494 u77 77) u85 85) u94 94)⟩,⟨Z2435,Z7742,Z2435,Z2435⟩,Z3246⟩,⟨⟨(R u8 Z794 8),Z5296,(R u8 Z794 8),(R u8 Z794 8)⟩,⟨(R u101 (R u65 Z1704 65) 101),(R (R Z6876 u4 4) u68 68),(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,Z2581,Z3446⟩,⟨⟨Z1028,Z5736,Z1028,Z1028⟩,⟨(R u8 Z2020 8),Z7232,(R u8 Z2020 8),(R u8 Z2020 8)⟩,(R u101 Z2740 101),Z3749⟩⟩,⟨⟨⟨(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R Z4356 u56 56) u120 120),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z297 u69 69) 70) u72 72) u102 102)⟩,⟨(R Z1355 u94 94),Z6552,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u101 Z2310 101),Z7465,(R u101 Z2310 101),(R u101 Z2310 101)⟩,(R u108 Z3090 108)⟩,⟨⟨(R u108 Z610 108),Z4732,(R u108 Z610 108),(R u108 Z610 108)⟩,⟨(R u30 Z1515 30),(R (R Z6792 u4 4) u68 68),(R u30 Z1515 30),(R u30 Z1515 30)⟩,⟨Z2465,Z7788,Z2465,Z2465⟩,Z3276⟩,⟨⟨(R u21 (R u1 Z849 1) 21),(R (R Z5399 u56 56) u120 120),(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨Z1786,(R Z7060 u77 77),Z1786,Z1786⟩,Z2616,Z3525⟩,⟨⟨(R u30 (R u21 Z1097 21) 30),Z5841,(R u30 (R u21 Z1097 21) 30),(R u30 (R u21 Z1097 21) 30)⟩,⟨Z2112,Z7278,Z2112,Z2112⟩,(R Z2804 u102 102),Z3799⟩⟩,⟨⟨⟨(R u1 Z411 1),(R (R Z4456 u56 56) u120 120),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u91 Z1387 91),(R (R (R Z6732 u4 4) u68 68) u77 77),(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨Z2361,Z7523,Z2361,Z2361⟩,(R u121 Z3138 121)⟩,⟨⟨(R u30 Z690 30),Z5108,(R u30 Z690 30),(R u30 Z690 30)⟩,⟨(R u91 Z1590 91),(R (R Z6825 u4 4) u68 68),(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2481,Z7836,Z2481,Z2481⟩,(R Z3312 u120 120)⟩,⟨⟨Z922,Z5462,Z922,Z922⟩,⟨Z1847,Z7116,Z1847,Z1847⟩,Z2651,Z3620⟩,⟨⟨(R u21 Z1152 21),(R (R Z5962 u4 4) u68 68),(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨(R u108 Z2159 108),(R Z7337 u77 77),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R Z2858 u103 103),Z3835⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3859,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1181,(R (R (R Z5967 u4 4) u68 68) u77 77),Z1181,Z1181⟩,⟨Z2170,(R Z7357 u77 77),Z2170,Z2170⟩,(R u121 Z2932 121)⟩,⟨⟨Z475,Z4480,Z475,Z475⟩,⟨(R u91 Z1392 91),(R (R Z6739 u4 4) u68 68),(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨Z2374,Z7540,Z2374,Z2374⟩,(R u121 Z3150 121)⟩,⟨⟨(R (R Z720 u77 77) u94 94),Z5128,(R (R Z720 u77 77) u94 94),(R (R Z720 u77 77) u94 94)⟩,⟨(R u91 Z1598 91),(R (R Z6840 u4 4) u68 68),(R u91 Z1598 91),(R u91 Z1598 91)⟩,(R u121 Z2519 121),Z3321⟩,⟨⟨Z932,(R (R Z5505 u56 56) u120 120),Z932,Z932⟩,⟨Z1856,Z7140,Z1856,Z1856⟩,Z2662,Z3639⟩⟩,⟨⟨⟨(R u65 Z33 65),Z4076,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u8 Z1209 8),(R (R Z5998 u4 4) u68 68),(R u8 Z1209 8),(R u8 Z1209 8)⟩,⟨(R u108 Z2255 108),Z7407,(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u57 Z2953 57)⟩,⟨⟨Z509,Z4556,Z509,Z509⟩,⟨(R u91 Z1424 91),(R (R Z6759 u4 4) u68 68),(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨Z2412,Z7661,Z2412,Z2412⟩,(R Z3208 u94 94)⟩,⟨⟨(R Z773 u77 77),(R (R Z5243 u56 56) u120 120),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R Z1655 u94 94),(R (R Z6859 u4 4) u68 68),(R Z1655 u94 94),(R Z1655 u94 94)⟩,Z2564,Z3417⟩,⟨⟨Z1002,Z5661,Z1002,Z1002⟩,⟨(R u37 Z1960 37),Z7198,(R u37 Z1960 37),(R u37 Z1960 37)⟩,(R Z2698 u120 120),Z3713⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z4240 u56 56) u120 120),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z6138,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u108 Z2274 108),Z7450,(R u108 Z2274 108),(R u108 Z2274 108)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨(R (R Z587 u4 4) u44 44),(R (R Z4680 u56 56) u120 120),(R (R Z587 u4 4) u44 44),(R (R Z587 u4 4) u44 44)⟩,⟨(R u30 Z1501 30),(R (R (R Z6778 u4 4) u68 68) u77 77),(R u30 Z1501 30),(R u30 Z1501 30)⟩,⟨Z2444,Z7756,Z2444,Z2444⟩,Z3259⟩,⟨⟨Z809,Z5312,Z809,Z809⟩,⟨(R Z1735 u38 38),(R (R Z6881 u4 4) u68 68),(R Z1735 u38 38),(R Z1735 u38 38)⟩,Z2586,Z3491⟩,⟨⟨(R Z1038 u68 68),(R (R Z5749 u56 56) u120 120),(R Z1038 u68 68),(R Z1038 u68 68)⟩,⟨(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),Z7253,(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120),(R (R (R (R Z2061 u72 72) u102 102) u103 103) u120 120)⟩,Z2771,Z3756⟩⟩,⟨⟨⟨(R Z326 u5 5),Z4404,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u27 Z1371 27),Z6578,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨Z2330,Z7477,Z2330,Z2330⟩,(R u108 Z3097 108)⟩,⟨⟨(R Z643 u5 5),Z5045,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨(R u30 Z1524 30),(R (R Z6800 u4 4) u68 68),(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨Z2470,Z7805,Z2470,Z2470⟩,(R Z3290 u56 56)⟩,⟨⟨Z894,(R (R Z5414 u56 56) u120 120),Z894,Z894⟩,⟨(R Z1813 u103 103),Z7078,(R Z1813 u103 103),(R Z1813 u103 103)⟩,Z2630,Z3574⟩,⟨⟨(R u30 Z1106 30),(R (R Z5853 u56 56) u120 120),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨(R Z2140 u44 44),Z7288,(R Z2140 u44 44),(R Z2140 u44 44)⟩,(R Z2829 u56 56),Z3816⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3863,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1193,(R (R Z5971 u4 4) u68 68),Z1193,Z1193⟩,⟨(R u108 Z2197 108),(R Z7371 u77 77),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z2938 121)⟩,⟨⟨Z482,Z4504,Z482,Z482⟩,⟨(R u27 Z1396 27),(R (R Z6744 u4 4) u68 68),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R Z2380 u102 102),Z7552,(R Z2380 u102 102),(R Z2380 u102 102)⟩,(R u30 Z3173 30)⟩,⟨⟨Z733,Z5151,Z733,Z733⟩,⟨(R u30 Z1622 30),(R (R Z6845 u4 4) u68 68),(R u30 Z1622 30),(R u30 Z1622 30)⟩,Z2537,Z3327⟩,⟨⟨Z936,Z5587,Z936,Z936⟩,⟨(R u37 Z1878 37),Z7149,(R u37 Z1878 37),(R u37 Z1878 37)⟩,Z2675,Z3649⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4096,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1228,(R (R Z6006 u4 4) u68 68),Z1228,Z1228⟩,⟨(R u108 Z2261 108),Z7424,(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u121 Z2974 121)⟩,⟨⟨(R u27 Z518 27),Z4588,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1428 91),(R (R Z6763 u4 4) u68 68),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨Z2421,Z7665,Z2421,Z2421⟩,Z3219⟩,⟨⟨Z777,Z5261,Z777,Z777⟩,⟨Z1659,(R (R Z6869 u4 4) u68 68),Z1659,Z1659⟩,Z2571,Z3434⟩,⟨⟨(R Z1013 u4 4),Z5690,(R Z1013 u4 4),(R Z1013 u4 4)⟩,⟨(R u37 Z1970 37),Z7203,(R u37 Z1970 37),(R u37 Z1970 37)⟩,(R u37 (R u21 Z2710 21) 37),Z3739⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4280,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R u30 Z1324 30),Z6202,(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u37 Z2285 37),Z7455,(R u37 Z2285 37),(R u37 Z2285 37)⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨(R (R Z591 u4 4) u44 44),Z4704,(R (R Z591 u4 4) u44 44),(R (R Z591 u4 4) u44 44)⟩,⟨(R u30 Z1505 30),(R (R Z6784 u4 4) u68 68),(R u30 Z1505 30),(R u30 Z1505 30)⟩,⟨Z2451,Z7764,Z2451,Z2451⟩,Z3264⟩,⟨⟨Z822,Z5325,Z822,Z822⟩,⟨(R Z1760 u102 102),Z7038,(R Z1760 u102 102),(R Z1760 u102 102)⟩,Z2590,Z3512⟩,⟨⟨(R u21 Z1044 21),(R (R Z5783 u56 56) u120 120),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u57 Z2076 57),Z7263,(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R Z2778 u38 38),Z3765⟩⟩,⟨⟨⟨(R (R Z352 u69 69) u103 103),Z4423,(R (R Z352 u69 69) u103 103),(R (R Z352 u69 69) u103 103)⟩,⟨(R u91 Z1379 91),Z6606,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R Z2351 u38 38),Z7482,(R Z2351 u38 38),(R Z2351 u38 38)⟩,(R u57 Z3106 57)⟩,⟨⟨Z675,Z5075,Z675,Z675⟩,⟨(R u27 Z1560 27),(R (R Z6804 u4 4) u68 68),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u108 Z2474 108),Z7809,(R u108 Z2474 108),(R u108 Z2474 108)⟩,Z3297⟩,⟨⟨Z906,(R (R Z5439 u56 56) u120 120),Z906,Z906⟩,⟨Z1818,Z7108,Z1818,Z1818⟩,Z2642,Z3602⟩,⟨⟨(R u70 Z1133 70),(R (R Z5863 u56 56) u120 120),(R u70 Z1133 70),(R u70 Z1133 70)⟩,⟨Z2148,(R Z7299 u77 77),Z2148,Z2148⟩,Z2845,Z3821⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3875,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z1197 u85 85),(R (R Z5975 u4 4) u68 68),(R Z1197 u85 85),(R Z1197 u85 85)⟩,⟨(R u108 Z2205 108),(R Z7383 u77 77),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z2942 121)⟩,⟨⟨Z497,Z4520,Z497,Z497⟩,⟨(R u27 Z1400 27),(R (R (R Z6748 u4 4) u68 68) u77 77),(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨Z2388,Z7565,Z2388,Z2388⟩,Z3187⟩,⟨⟨Z757,Z5175,Z757,Z757⟩,⟨Z1641,(R (R Z6850 u4 4) u68 68),Z1641,Z1641⟩,Z2551,Z3382⟩,⟨⟨(R u27 Z954 27),(R (R Z5594 u56 56) u120 120),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨(R u37 Z1883 37),(R Z7176 u77 77),(R u37 Z1883 37),(R u37 Z1883 37)⟩,Z2683,Z3666⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4112,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z1250 u72 72) u120 120),(R (R Z6012 u4 4) u68 68),(R (R Z1250 u72 72) u120 120),(R (R Z1250 u72 72) u120 120)⟩,⟨(R u108 Z2266 108),Z7430,(R u108 Z2266 108),(R u108 Z2266 108)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z544 91),(R (R Z4636 u56 56) u120 120),(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u30 (R u21 Z1455 21) 30),(R (R (R Z6769 u4 4) u68 68) u77 77),(R u30 (R u21 Z1455 21) 30),(R u30 (R u21 Z1455 21) 30)⟩,⟨(R Z2432 u103 103),Z7676,(R Z2432 u103 103),(R Z2432 u103 103)⟩,Z3240⟩,⟨⟨(R u8 Z785 8),Z5292,(R u8 Z785 8),(R u8 Z785 8)⟩,⟨(R u101 (R u65 Z1692 65) 101),(R (R Z6873 u4 4) u68 68),(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,Z2578,Z3441⟩,⟨⟨Z1019,(R (R Z5713 u56 56) u120 120),Z1019,Z1019⟩,⟨(R u37 Z1974 37),Z7214,(R u37 Z1974 37),(R u37 Z1974 37)⟩,(R u101 Z2732 101),Z3745⟩⟩,⟨⟨⟨(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R Z4300 u56 56) u120 120),(R (R u70 (R Z294 u69 69) 70) u72 72),(R (R u70 (R Z294 u69 69) 70) u72 72)⟩,⟨Z1349,Z6454,Z1349,Z1349⟩,⟨Z2299,Z7462,Z2299,Z2299⟩,(R Z3075 u44 44)⟩,⟨⟨Z603,(R (R Z4720 u56 56) u120 120),Z603,Z603⟩,⟨(R u30 Z1510 30),(R (R Z6789 u4 4) u68 68),(R u30 Z1510 30),(R u30 Z1510 30)⟩,⟨(R u108 Z2462 108),Z7784,(R u108 Z2462 108),(R u108 Z2462 108)⟩,Z3270⟩,⟨⟨(R Z829 u72 72),Z5353,(R Z829 u72 72),(R Z829 u72 72)⟩,⟨Z1765,Z7051,Z1765,Z1765⟩,Z2594,Z3521⟩,⟨⟨(R u21 (R Z1067 u5 5) 21),Z5826,(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u121 Z2102 121),Z7269,(R u121 Z2102 121),(R u121 Z2102 121)⟩,(R (R Z2800 u102 102) u120 120),Z3784⟩⟩,⟨⟨⟨(R u8 Z373 8),Z4444,(R u8 Z373 8),(R u8 Z373 8)⟩,⟨(R u91 Z1383 91),Z6620,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨Z2356,Z7502,Z2356,Z2356⟩,(R u121 Z3132 121)⟩,⟨⟨(R u30 Z683 30),Z5080,(R u30 Z683 30),(R u30 Z683 30)⟩,⟨(R u91 Z1584 91),(R (R Z6821 u4 4) u68 68),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u108 Z2478 108),Z7816,(R u108 Z2478 108),(R u108 Z2478 108)⟩,Z3306⟩,⟨⟨Z916,(R (R Z5450 u56 56) u120 120),Z916,Z916⟩,⟨Z1830,Z7113,Z1830,Z1830⟩,Z2647,Z3614⟩,⟨⟨(R (R Z1143 u85 85) u94 94),(R (R Z5958 u4 4) u68 68),(R (R Z1143 u85 85) u94 94),(R (R Z1143 u85 85) u94 94)⟩,⟨(R u108 Z2156 108),(R Z7312 u77 77),(R u108 Z2156 108),(R u108 Z2156 108)⟩,(R (R Z2855 u103 103) u120 120),Z3825⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3890,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1201,(R (R Z5990 u4 4) u68 68),Z1201,Z1201⟩,⟨(R u108 Z2251 108),Z7401,(R u108 Z2251 108),(R u108 Z2251 108)⟩,(R u57 Z2947 57)⟩,⟨⟨Z504,(R (R Z4540 u56 56) u120 120),Z504,Z504⟩,⟨(R u27 Z1404 27),(R (R Z6754 u4 4) u68 68),(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨Z2404,Z7649,Z2404,Z2404⟩,Z3198⟩,⟨⟨Z768,Z5191,Z768,Z768⟩,⟨Z1651,(R (R Z6854 u4 4) u68 68),Z1651,Z1651⟩,Z2558,Z3395⟩,⟨⟨(R u91 Z980 91),Z5606,(R u91 Z980 91),(R u91 Z980 91)⟩,⟨(R u101 Z1899 101),Z7192,(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z2693,Z3690⟩⟩,⟨⟨⟨Z88,Z4192,Z88,Z88⟩,⟨(R u57 (R u27 Z1258 27) 57),(R (R Z6020 u4 4) u68 68),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨(R u108 Z2270 108),Z7445,(R u108 Z2270 108),(R u108 Z2270 108)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),(R (R Z4660 u56 56) u120 120),(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R (R Z1495 u85 85) u94 94),(R (R (R Z6774 u4 4) u68 68) u77 77),(R (R Z1495 u85 85) u94 94),(R (R Z1495 u85 85) u94 94)⟩,⟨Z2437,Z7743,Z2437,Z2437⟩,Z3247⟩,⟨⟨(R u8 Z795 8),Z5297,(R u8 Z795 8),(R u8 Z795 8)⟩,⟨Z1712,(R (R Z6877 u4 4) u68 68),Z1712,Z1712⟩,Z2582,Z3447⟩,⟨⟨Z1030,(R (R Z5739 u56 56) u120 120),Z1030,Z1030⟩,⟨(R u8 Z2029 8),Z7236,(R u8 Z2029 8),(R u8 Z2029 8)⟩,(R Z2748 u85 85),Z3750⟩⟩,⟨⟨⟨Z300,Z4376,Z300,Z300⟩,⟨(R Z1356 u94 94),Z6556,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u101 Z2313 101),Z7466,(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3093⟩,⟨⟨(R Z612 u68 68),Z4905,(R Z612 u68 68),(R Z612 u68 68)⟩,⟨(R u30 Z1516 30),(R (R Z6794 u4 4) u68 68),(R u30 Z1516 30),(R u30 Z1516 30)⟩,⟨(R u108 Z2466 108),Z7789,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3277⟩,⟨⟨(R u65 Z859 65),(R (R Z5404 u56 56) u120 120),(R u65 Z859 65),(R u65 Z859 65)⟩,⟨Z1787,(R Z7062 u77 77),Z1787,Z1787⟩,Z2621,Z3545⟩,⟨⟨(R u21 Z1099 21),(R (R Z5847 u56 56) u120 120),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z2117,Z7283,Z2117,Z2117⟩,(R (R Z2805 u102 102) u120 120),Z3810⟩⟩,⟨⟨⟨(R u65 Z434 65),Z4460,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u91 Z1388 91),(R (R Z6733 u4 4) u68 68),(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2362,Z7526,Z2362,Z2362⟩,(R u121 Z3142 121)⟩,⟨⟨(R u70 Z708 70),Z5113,(R u70 Z708 70),(R u70 Z708 70)⟩,⟨(R u91 Z1591 91),(R (R Z6826 u4 4) u68 68),(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2485,Z7841,Z2485,Z2485⟩,Z3313⟩,⟨⟨Z924,Z5479,Z924,Z924⟩,⟨(R u108 Z1849 108),Z7128,(R u108 Z1849 108),(R u108 Z1849 108)⟩,Z2655,Z3632⟩,⟨⟨Z1158,(R (R Z5963 u4 4) u68 68),Z1158,Z1158⟩,⟨Z2160,(R Z7338 u77 77),Z2160,Z2160⟩,(R u57 Z2916 57),Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3860,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1182,(R (R (R Z5968 u4 4) u68 68) u77 77),Z1182,Z1182⟩,⟨(R Z2193 u44 44),(R Z7358 u77 77),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z2933 121)⟩,⟨⟨Z478,Z4487,Z478,Z478⟩,⟨(R u91 Z1393 91),(R (R Z6740 u4 4) u68 68),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R Z2376 u102 102),Z7541,(R Z2376 u102 102),(R Z2376 u102 102)⟩,Z3155⟩,⟨⟨Z724,Z5132,Z724,Z724⟩,⟨Z1606,(R (R Z6842 u4 4) u68 68),Z1606,Z1606⟩,(R u121 Z2525 121),Z3323⟩,⟨⟨Z933,(R (R Z5538 u56 56) u120 120),Z933,Z933⟩,⟨(R u108 Z1858 108),Z7142,(R u108 Z1858 108),(R u108 Z1858 108)⟩,Z2667,Z3642⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z4080,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u8 Z1215 8),(R (R Z5999 u4 4) u68 68),(R u8 Z1215 8),(R u8 Z1215 8)⟩,⟨(R u108 Z2256 108),Z7408,(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u57 Z2955 57)⟩,⟨⟨Z510,Z4564,Z510,Z510⟩,⟨(R u91 Z1425 91),(R (R Z6760 u4 4) u68 68),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨Z2415,Z7662,Z2415,Z2415⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z774 u77 77),Z5247,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R Z1656 u94 94),(R (R Z6860 u4 4) u68 68),(R Z1656 u94 94),(R Z1656 u94 94)⟩,Z2567,Z3418⟩,⟨⟨Z1004,(R (R Z5668 u56 56) u120 120),Z1004,Z1004⟩,⟨(R u37 Z1961 37),Z7199,(R u37 Z1961 37),(R u37 Z1961 37)⟩,(R Z2699 u120 120),Z3716⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4248,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z6150,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u108 Z2275 108),Z7451,(R u108 Z2275 108),(R u108 Z2275 108)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨(R Z588 u44 44),Z4688,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u30 Z1502 30),(R (R Z6779 u4 4) u68 68),(R u30 Z1502 30),(R u30 Z1502 30)⟩,⟨Z2445,Z7759,Z2445,Z2445⟩,Z3260⟩,⟨⟨Z813,Z5314,Z813,Z813⟩,⟨(R Z1737 u38 38),(R (R Z6882 u4 4) u68 68),(R Z1737 u38 38),(R Z1737 u38 38)⟩,Z2587,Z3495⟩,⟨⟨(R Z1039 u68 68),(R (R Z5775 u56 56) u120 120),(R Z1039 u68 68),(R Z1039 u68 68)⟩,⟨(R (R (R Z2063 u72 72) u102 102) u120 120),Z7255,(R (R (R Z2063 u72 72) u102 102) u120 120),(R (R (R Z2063 u72 72) u102 102) u120 120)⟩,(R (R Z2774 u38 38) u56 56),Z3757⟩⟩,⟨⟨⟨(R (R (R Z348 u69 69) u72 72) u103 103),(R (R Z4408 u56 56) u120 120),(R (R (R Z348 u69 69) u72 72) u103 103),(R (R (R Z348 u69 69) u72 72) u103 103)⟩,⟨(R u27 Z1374 27),Z6580,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨Z2335,Z7478,Z2335,Z2335⟩,(R u108 Z3098 108)⟩,⟨⟨Z671,(R (R Z5053 u56 56) u120 120),Z671,Z671⟩,⟨(R u30 Z1525 30),(R (R Z6801 u4 4) u68 68),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨Z2471,Z7806,Z2471,Z2471⟩,Z3291⟩,⟨⟨Z898,Z5431,Z898,Z898⟩,⟨(R Z1814 u103 103),Z7083,(R Z1814 u103 103),(R Z1814 u103 103)⟩,Z2632,Z3579⟩,⟨⟨Z1108,(R (R Z5857 u56 56) u120 120),Z1108,Z1108⟩,⟨(R u108 Z2144 108),Z7289,(R u108 Z2144 108),(R u108 Z2144 108)⟩,(R Z2830 u56 56),Z3817⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3864,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1194,(R (R Z5972 u4 4) u68 68),Z1194,Z1194⟩,⟨(R u108 Z2198 108),(R Z7372 u77 77),(R u108 Z2198 108),(R u108 Z2198 108)⟩,(R u121 Z2939 121)⟩,⟨⟨Z484,Z4508,Z484,Z484⟩,⟨(R u27 Z1397 27),(R (R Z6745 u4 4) u68 68),(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R Z2381 u102 102),Z7556,(R Z2381 u102 102),(R Z2381 u102 102)⟩,(R u30 Z3174 30)⟩,⟨⟨Z735,Z5155,Z735,Z735⟩,⟨Z1626,(R (R Z6846 u4 4) u68 68),Z1626,Z1626⟩,Z2541,Z3337⟩,⟨⟨(R u27 Z941 27),Z5588,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R u37 Z1879 37),Z7150,(R u37 Z1879 37),(R u37 Z1879 37)⟩,Z2676,Z3661⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4100,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1229,(R (R Z6007 u4 4) u68 68),Z1229,Z1229⟩,⟨(R u108 Z2263 108),Z7426,(R u108 Z2263 108),(R u108 Z2263 108)⟩,(R u121 Z2975 121)⟩,⟨⟨(R u27 Z520 27),Z4600,(R u27 Z520 27),(R u27 Z520 27)⟩,⟨(R u91 Z1429 91),(R (R (R Z6764 u4 4) u68 68) u77 77),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨Z2427,Z7673,Z2427,Z2427⟩,Z3233⟩,⟨⟨(R u8 Z782 8),Z5262,(R u8 Z782 8),(R u8 Z782 8)⟩,⟨(R u37 (R u1 Z1666 1) 37),(R (R Z6870 u4 4) u68 68),(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,Z2573,Z3436⟩,⟨⟨(R Z1014 u4 4),Z5691,(R Z1014 u4 4),(R Z1014 u4 4)⟩,⟨(R u37 Z1971 37),Z7205,(R u37 Z1971 37),(R u37 Z1971 37)⟩,(R u37 Z2712 37),Z3741⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4284,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1327,(R Z6258 u77 77),Z1327,Z1327⟩,⟨(R u37 Z2291 37),Z7458,(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3052⟩,⟨⟨Z592,(R (R Z4712 u56 56) u120 120),Z592,Z592⟩,⟨(R u30 Z1506 30),(R (R Z6785 u4 4) u68 68),(R u30 Z1506 30),(R u30 Z1506 30)⟩,⟨Z2455,Z7765,Z2455,Z2455⟩,Z3265⟩,⟨⟨(R Z825 u72 72),Z5328,(R Z825 u72 72),(R Z825 u72 72)⟩,⟨(R Z1761 u102 102),Z7044,(R Z1761 u102 102),(R Z1761 u102 102)⟩,Z2591,Z3514⟩,⟨⟨(R u21 (R Z1063 u5 5) 21),(R (R Z5784 u56 56) u120 120),(R u21 (R Z1063 u5 5) 21),(R u21 (R Z1063 u5 5) 21)⟩,⟨(R u121 Z2093 121),Z7266,(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R (R Z2779 u38 38) u56 56),Z3776⟩⟩,⟨⟨⟨(R u8 Z361 8),Z4424,(R u8 Z361 8),(R u8 Z361 8)⟩,⟨(R u91 Z1380 91),Z6608,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R Z2353 u38 38),Z7483,(R Z2353 u38 38),(R Z2353 u38 38)⟩,(R u57 Z3117 57)⟩,⟨⟨(R u30 Z677 30),Z5076,(R u30 Z677 30),(R u30 Z677 30)⟩,⟨(R u27 Z1566 27),(R (R Z6805 u4 4) u68 68),(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨Z2475,Z7810,Z2475,Z2475⟩,Z3300⟩,⟨⟨Z908,Z5441,Z908,Z908⟩,⟨Z1819,Z7109,Z1819,Z1819⟩,Z2644,Z3603⟩,⟨⟨Z1134,(R (R Z5865 u56 56) u120 120),Z1134,Z1134⟩,⟨Z2152,(R Z7302 u77 77),Z2152,Z2152⟩,Z2847,Z3822⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3880,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z1198 u85 85),(R (R Z5976 u4 4) u68 68),(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨Z2207,(R Z7387 u77 77),Z2207,Z2207⟩,(R u121 Z2943 121)⟩,⟨⟨Z498,Z4524,Z498,Z498⟩,⟨(R u27 Z1401 27),(R (R Z6749 u4 4) u68 68),(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨Z2392,Z7643,Z2392,Z2392⟩,Z3192⟩,⟨⟨Z758,Z5181,Z758,Z758⟩,⟨Z1642,(R (R Z6851 u4 4) u68 68),Z1642,Z1642⟩,Z2553,Z3384⟩,⟨⟨(R u91 Z967 91),Z5596,(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R u37 Z1885 37),(R Z7180 u77 77),(R u37 Z1885 37),(R u37 Z1885 37)⟩,Z2687,Z3668⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4116,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1251 u72 72) u120 120),(R (R Z6014 u4 4) u68 68),(R (R Z1251 u72 72) u120 120),(R (R Z1251 u72 72) u120 120)⟩,⟨(R u108 Z2267 108),Z7431,(R u108 Z2267 108),(R u108 Z2267 108)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z546 91),Z4640,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u21 Z1461 21),(R (R (R Z6770 u4 4) u68 68) u77 77),(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨(R Z2433 u103 103),Z7685,(R Z2433 u103 103),(R Z2433 u103 103)⟩,Z3241⟩,⟨⟨(R u8 Z786 8),(R (R Z5294 u56 56) u120 120),(R u8 Z786 8),(R u8 Z786 8)⟩,⟨(R u101 (R u65 Z1698 65) 101),(R (R Z6874 u4 4) u68 68),(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,Z2579,Z3443⟩,⟨⟨Z1022,(R (R Z5734 u56 56) u120 120),Z1022,Z1022⟩,⟨Z2011,Z7228,Z2011,Z2011⟩,(R u101 Z2734 101),Z3746⟩⟩,⟨⟨⟨(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),Z4304,(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102),(R (R (R u70 (R Z295 u69 69) 70) u72 72) u102 102)⟩,⟨Z1353,Z6536,Z1353,Z1353⟩,⟨(R u101 Z2304 101),Z7463,(R u101 Z2304 101),(R u101 Z2304 101)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u108 Z604 108),Z4724,(R u108 Z604 108),(R u108 Z604 108)⟩,⟨(R u30 Z1511 30),(R (R Z6790 u4 4) u68 68),(R u30 Z1511 30),(R u30 Z1511 30)⟩,⟨Z2463,Z7785,Z2463,Z2463⟩,Z3271⟩,⟨⟨(R u21 (R u1 Z836 1) 21),(R (R Z5359 u56 56) u120 120),(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1773,(R Z7053 u77 77),Z1773,Z1773⟩,Z2600,Z3522⟩,⟨⟨Z1095,(R (R Z5834 u56 56) u120 120),Z1095,Z1095⟩,⟨(R u121 Z2106 121),Z7270,(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R (R Z2802 u102 102) u120 120),Z3786⟩⟩,⟨⟨⟨(R u8 (R (R Z376 u4 4) u6 6) 8),Z4448,(R u8 (R (R Z376 u4 4) u6 6) 8),(R u8 (R (R Z376 u4 4) u6 6) 8)⟩,⟨(R u91 Z1384 91),Z6624,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨Z2358,Z7504,Z2358,Z2358⟩,(R u121 Z3136 121)⟩,⟨⟨Z684,Z5081,Z684,Z684⟩,⟨(R u91 Z1585 91),(R (R Z6823 u4 4) u68 68),(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨(R u108 Z2479 108),Z7834,(R u108 Z2479 108),(R u108 Z2479 108)⟩,Z3309⟩,⟨⟨Z920,Z5452,Z920,Z920⟩,⟨Z1845,Z7114,Z1845,Z1845⟩,Z2649,Z3616⟩,⟨⟨Z1148,(R (R Z5960 u4 4) u68 68),Z1148,Z1148⟩,⟨(R u108 Z2157 108),(R Z7333 u77 77),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R (R Z2856 u103 103) u120 120),Z3830⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3891,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1202,(R (R Z5994 u4 4) u68 68),Z1202,Z1202⟩,⟨(R u108 Z2252 108),Z7402,(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u57 Z2948 57)⟩,⟨⟨Z506,Z4544,Z506,Z506⟩,⟨(R u91 Z1421 91),(R (R Z6755 u4 4) u68 68),(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨Z2406,Z7650,Z2406,Z2406⟩,Z3201⟩,⟨⟨Z770,Z5196,Z770,Z770⟩,⟨Z1652,(R (R Z6855 u4 4) u68 68),Z1652,Z1652⟩,Z2560,Z3412⟩,⟨⟨Z985,Z5615,Z985,Z985⟩,⟨(R u101 Z1901 101),Z7193,(R u101 Z1901 101),(R u101 Z1901 101)⟩,(R Z2694 u120 120),Z3691⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4200,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u57 (R u27 Z1267 27) 57),(R (R Z6022 u4 4) u68 68),(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u108 Z2271 108),Z7447,(R u108 Z2271 108),(R u108 Z2271 108)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨(R u91 Z557 91),Z4664,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R (R Z1496 u77 77) u94 94),(R (R (R Z6775 u4 4) u68 68) u77 77),(R (R Z1496 u77 77) u94 94),(R (R Z1496 u77 77) u94 94)⟩,⟨Z2438,Z7744,Z2438,Z2438⟩,Z3251⟩,⟨⟨(R u8 Z797 8),(R (R Z5299 u56 56) u120 120),(R u8 Z797 8),(R u8 Z797 8)⟩,⟨Z1726,(R (R Z6878 u4 4) u68 68),Z1726,Z1726⟩,Z2583,Z3449⟩,⟨⟨Z1033,Z5741,Z1033,Z1033⟩,⟨(R (R Z2032 u38 38) u56 56),Z7248,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,Z2753,Z3752⟩⟩,⟨⟨⟨(R u8 Z308 8),Z4380,(R u8 Z308 8),(R u8 Z308 8)⟩,⟨(R Z1358 u94 94),Z6560,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u101 Z2316 101),Z7467,(R u101 Z2316 101),(R u101 Z2316 101)⟩,(R u108 Z3094 108)⟩,⟨⟨(R Z639 u5 5),Z4931,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨(R u30 Z1518 30),(R (R Z6796 u4 4) u68 68),(R u30 Z1518 30),(R u30 Z1518 30)⟩,⟨(R u108 Z2467 108),Z7794,(R u108 Z2467 108),(R u108 Z2467 108)⟩,Z3280⟩,⟨⟨(R u65 Z866 65),(R (R Z5408 u56 56) u120 120),(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1788,(R Z7066 u77 77),Z1788,Z1788⟩,Z2623,Z3564⟩,⟨⟨(R u30 (R u21 Z1100 21) 30),(R (R Z5848 u56 56) u120 120),(R u30 (R u21 Z1100 21) 30),(R u30 (R u21 Z1100 21) 30)⟩,⟨Z2126,Z7284,Z2126,Z2126⟩,Z2806,Z3811⟩⟩,⟨⟨⟨(R u65 Z441 65),Z4464,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u91 Z1389 91),(R (R Z6734 u4 4) u68 68),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨Z2367,Z7529,Z2367,Z2367⟩,(R u121 Z3143 121)⟩,⟨⟨Z710,Z5115,Z710,Z710⟩,⟨(R u91 Z1592 91),(R (R Z6827 u4 4) u68 68),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R u57 Z2490 57),Z7844,(R u57 Z2490 57),(R u57 Z2490 57)⟩,(R Z3314 u120 120)⟩,⟨⟨Z927,(R (R Z5490 u56 56) u120 120),Z927,Z927⟩,⟨Z1850,Z7133,Z1850,Z1850⟩,Z2656,Z3633⟩,⟨⟨(R u21 Z1163 21),(R (R Z5964 u4 4) u68 68),(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨Z2161,(R Z7341 u77 77),Z2161,Z2161⟩,(R u57 Z2929 57),Z3840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28927 ok28927)
