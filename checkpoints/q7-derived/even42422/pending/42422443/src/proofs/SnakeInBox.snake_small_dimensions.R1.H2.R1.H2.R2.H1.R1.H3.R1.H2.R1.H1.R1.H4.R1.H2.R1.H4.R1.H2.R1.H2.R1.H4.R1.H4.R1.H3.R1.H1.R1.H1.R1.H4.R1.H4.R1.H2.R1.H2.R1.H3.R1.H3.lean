import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1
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
private def s15501 : Store4 := (node (node (node (node (node (lf 155653) (lf 1423171021246398492) (lf 3244397) (lf 936833390257684506)) (node (lf 774704907479523460) (lf 14832738501) (lf 98415418064904) (lf 774704907479523460)) (node (lf 6241361947) (lf 193520556703776) (lf 693629114103578632) (lf 6241361947)) (node (lf 31339370061861) (lf 3244303) (lf 8117414146134136815628) (lf 31339370061861))) (node (node (lf 1089541) (lf 12617973920) (lf 3539327) (lf 8117414157129253093408)) (node (lf 114359947894920) (lf 114912656949392) (lf 114361222430734) (lf 114359947894920)) (node (lf 121506840682651) (lf 200118230614060) (lf 74771488702472) (lf 121506840682651)) (node (lf 4094009381) (lf 3277089) (lf 846764694902669326) (lf 4094009381))) (node (node (lf 13221798021) (lf 98530627489893313900199942) (lf 900805697045331996) (lf 8117504231320823922724)) (node (lf 14429659287) (lf 1761367) (lf 936852081955274803) (lf 14429659287)) (node (lf 10805829787) (lf 16443547829) (lf 76969035284492) (lf 10805829787)) (node (lf 1466531) (lf 3350935) (lf 882808885621522446) (lf 1466531))) (node (node (lf 7379454313395251101828) (lf 14027399305) (lf 109960827240520) (lf 936856480001867844)) (node (lf 85231410240267290920763402) (lf 1794203) (lf 6936606350433440595976) (lf 85231410240267290920763402)) (node (lf 1351843) (lf 3252619) (lf 7674566187574735667212) (lf 1351843)) (node (lf 12349489302) (lf 3211601) (lf 8117288053041151606810) (lf 12349489302)))) (node (node (node (lf 77978150488493595035746308) (lf 12685058221) (lf 3506547) (lf 7231862355198526914592)) (node (lf 1215988393071165446) (lf 5436465223) (lf 806232303625043980) (lf 1215988393071165446)) (node (lf 2214830093) (lf 6778560549) (lf 6936696422425988169736) (lf 2214830093)) (node (lf 11342749833) (lf 3178773) (lf 936825693676290060) (lf 11342749833))) (node (node (lf 4630585349) (lf 1728707) (lf 107214867136570) (lf 936836688792567840)) (node (lf 10403111059) (lf 14430150867) (lf 846775146571595802) (lf 10403111059)) (node (lf 121506840682637) (lf 2056437) (lf 846751501434454024) (lf 121506840682637)) (node (lf 11611185293) (lf 3309861) (lf 990879885126008846) (lf 11611185293))) (node (node (lf 4764852231) (lf 1646665) (lf 85771571560476) (lf 990895278289027120)) (node (lf 14429708439) (lf 14362935448) (lf 107764152582212) (lf 14429708439)) (node (lf 1318945) (lf 206716307161204) (lf 936825693675831308) (lf 1318945)) (node (lf 4094074917) (lf 3227973) (lf 107756837699598) (lf 4094074917))) (node (node (lf 106507) (lf 745551) (lf 9664659552) (lf 106507)) (node (lf 102814874558611) (lf 1567305453124927516) (lf 8117197971152999383048) (lf 102814874558611)) (node (lf 55528894275619) (lf 3178761) (lf 7231862344203410636812) (lf 55528894275619)) (node (lf 12416622761) (lf 3178845) (lf 846761396367917082) (lf 12416622761)))) (node (node (node (lf 1597573) (lf 1548445) (lf 3408249) (lf 846764694902800416)) (node (lf 88520417976457) (lf 62128917192777) (lf 98415686500364) (lf 88520417976457)) (node (lf 51129505521677) (lf 134155788124324) (lf 8117288043145546956808) (lf 51129505521677)) (node (lf 1532077) (lf 3293461) (lf 738675003700232206) (lf 1532077))) (node (node (lf 303109) (lf 11953868501719538221060) (lf 13087408240) (lf 882795691481890852)) (node (lf 5704491033) (lf 6241820755) (lf 936847139521822752) (lf 5704491033)) (node (lf 990895282853224602) (lf 137455329755314) (lf 7674728314962298044424) (lf 990895282853224602)) (node (lf 167129056116776) (lf 3391797) (lf 90164651393038) (lf 167129056116776))) (node (node (lf 9740061028098481635332) (lf 44535120437257) (lf 900814493138354220) (lf 114354578571312)) (node (lf 88520954929289) (lf 8255152219) (lf 114361222430790) (lf 88520954929289)) (node (lf 88521357631633) (lf 16846119099) (lf 7231817308207136849932) (lf 88521357631633)) (node (lf 134702591025317) (lf 3162439) (lf 120952453644302) (lf 134702591025317))) (node (node (lf 1206980094170578948) (lf 12175328519692063621130) (lf 94566053969964) (lf 1206980094170578948)) (node (lf 981886983952621714) (lf 995415378645057692) (lf 882780298318823432) (lf 981886983952621714)) (node (lf 6641602578041397330052) (lf 3178765) (lf 846753699786522636) (lf 6641602578041397330052)) (node (lf 12416524441) (lf 3293533) (lf 990876586591256602) (lf 12416524441)))) (node (node (node (lf 1335443) (lf 12685090977) (lf 3219847) (lf 990879885126139936)) (node (lf 87970662154376) (lf 1513271053890756680) (lf 98417296834574) (lf 87970662154376)) (node (lf 6241624093) (lf 7584178277) (lf 7674584199774221926408) (lf 6241624093)) (node (lf 3288703013) (lf 3244315) (lf 84667093172238) (lf 3288703013))) (node (node (lf 11074084997) (lf 7822338331541218279556) (lf 702645114417414168) (lf 7231970443788607258660)) (node (lf 10182981046451145162756) (lf 14832804037) (lf 107764152565808) (lf 10182981046451145162756)) (node (lf 18144022454287) (lf 2007269) (lf 8117504215927661133832) (lf 18144022454287)) (node (lf 434227) (lf 3440955) (lf 107756703318030) (lf 434227))) (node (node (lf 92918464454791) (lf 1646789) (lf 900818891184865332) (lf 7674728343549600366652)) (node (lf 10805780617) (lf 16846135515) (lf 5682227753418909384712) (lf 10805780617)) (node (lf 10805780625) (lf 137455329837244) (lf 720652909414711308) (lf 10805780625)) (node (lf 93696104730989123072213014) (lf 3195211) (lf 6936696432321592819738) (lf 93696104730989123072213014))) (node (node (lf 95118293082253) (lf 14631403714) (lf 806229004821676040) (lf 95118293082253)) (node (lf 33537319477275) (lf 1753246) (lf 5903651732698609958920) (lf 33537319477275)) (node (lf 8412526040113556504708) (lf 3293453) (lf 990868890009862156) (lf 8412526040113556504708)) (node (lf 16845873339) (lf 3490145) (lf 8117414153830718210074) (lf 16845873339))))) (node (node (node (node (lf 155655) (lf 1423171020843745308) (lf 3309933) (lf 990876586591436826)) (node (lf 918820095555379332) (lf 13758931085) (lf 990890333439754248) (lf 918820095555379332)) (node (lf 33537051025421) (lf 1876069) (lf 7674539163777948139528) (lf 33537051025421)) (node (lf 26940786647049) (lf 3260687) (lf 882782497476739084) (lf 26940786647049))) (node (node (lf 872488965) (lf 565315) (lf 107212853870620) (lf 882793492593016864)) (node (lf 936836693155217544) (lf 14027423888) (lf 120958292295694) (lf 936836693155217544)) (node (lf 103914386186381) (lf 200118633267244) (lf 936823494652854280) (lf 103914386186381)) (node (lf 3020201997) (lf 3293473) (lf 882793492458504206) (lf 3020201997))) (node (node (lf 1105927) (lf 12027628456416746422278) (lf 954848892573876252) (lf 882808885621522480)) (node (lf 10671546515) (lf 1761491) (lf 936852088599216188) (lf 10671546515)) (node (lf 10805829783) (lf 16443416757) (lf 846753699786244108) (lf 10805829783)) (node (lf 1466515) (lf 3547567) (lf 103358791122958) (lf 1466515))) (node (node (lf 7379454317793297612932) (lf 14027399305) (lf 1026930675867746376) (lf 990899676335620164)) (node (lf 85232590831888008332066826) (lf 1810525) (lf 7231754255613330292744) (lf 85232590831888008332066826)) (node (lf 1351717) (lf 3260675) (lf 8117288045344570212364) (lf 1351717)) (node (lf 1515577) (lf 3244369) (lf 738675005982015514) (lf 1515577)))) (node (node (node (lf 1106053) (lf 1548469) (lf 3539315) (lf 738678304516898848)) (node (lf 9961593097067773902854) (lf 5436465167) (lf 806234502648332300) (lf 9961593097067773902854)) (node (lf 4093911069) (lf 16443547845) (lf 7231844327605877866504) (lf 4093911069)) (node (lf 12416524425) (lf 3195157) (lf 990868890010042380) (lf 12416524425))) (node (node (lf 106501) (lf 1613893) (lf 116561319952468) (lf 990879885126320160)) (node (lf 14161240211) (lf 14698586323) (lf 936847139119169562) (lf 14161240211)) (node (lf 121508719763613) (lf 2007219) (lf 7674692286165279014920) (lf 121508719763613)) (node (lf 12684992653) (lf 3178801) (lf 90163174998030) (lf 12684992653))) (node (node (lf 10134560903) (lf 44535120453701) (lf 85771571675164) (lf 107756837699632)) (node (lf 1253401) (lf 14228717720) (lf 936856486645727300) (lf 1253401)) (node (lf 53328528793625) (lf 1693419988264583224) (lf 990868890009583628) (lf 53328528793625)) (node (lf 7852171301) (lf 3260741) (lf 936856480001851406) (lf 7852171301))) (node (node (lf 122891) (lf 876623) (lf 9664708704) (lf 122891)) (node (lf 981871590655615122) (lf 1567303803656110108) (lf 693629111150690312) (lf 981871590655615122)) (node (lf 88253503491431971867082756) (lf 3211529) (lf 738667309400621068) (lf 88253503491431971867082756)) (node (lf 12416622745) (lf 3195229) (lf 882790193923751962) (lf 12416622745)))) (node (node (node (lf 1204359) (lf 12685058221) (lf 3424633) (lf 882793492458635296)) (node (lf 114908697043081) (lf 1513262256791076936) (lf 936847138179645452) (lf 114908697043081)) (node (lf 51131384602653) (lf 15302459560) (lf 738665108900970504) (lf 51131384602653)) (node (lf 12483657890) (lf 3490073) (lf 84665616777230) (lf 12483657890))) (node (node (lf 565253) (lf 11953940559313576148996) (lf 13087408248) (lf 90164651491364)) (node (lf 5704687641) (lf 6241820741) (lf 98417296932900) (lf 5704687641)) (node (lf 990895282651873420) (lf 8121131109) (lf 8117450172732132589576) (lf 990895282651873420)) (node (lf 1369155862660481064) (lf 3424567) (lf 936838887815544846) (lf 1369155862660481064))) (node (node (lf 9740205143286557491204) (lf 14027399365) (lf 94567664451628) (lf 120952453644336)) (node (lf 10805780631) (lf 6241869851) (lf 114357195898950) (lf 10805780631)) (node (lf 10805829789) (lf 2056413) (lf 693631313126834188) (lf 10805829789)) (node (lf 846777897163571364) (lf 3211591) (lf 990906273405468686) (lf 846777897163571364))) (node (node (lf 1206988890263601156) (lf 1679555) (lf 8412670159695316156468) (lf 1206988890263601156)) (node (lf 1286173) (lf 1786070) (lf 74771488423944) (lf 1286173)) (node (lf 8412526040113757855906) (lf 3195149) (lf 882782497342357516) (lf 8412526040113757855906)) (node (lf 1531963) (lf 3342685) (lf 7231970438291049119770) (lf 1531963)))) (node (node (node (lf 1597587) (lf 1548473) (lf 3416479) (lf 7231970441589584003104)) (node (lf 936836693155217544) (lf 114912724066449) (lf 12012879886) (lf 936836693155217544)) (node (lf 51131384569869) (lf 7584129069) (lf 8117306057544056471560) (lf 51131384569869)) (node (lf 33538393350157) (lf 3277083) (lf 936833390257324046) (lf 33538393350157))) (node (node (lf 13221568645) (lf 8412634141899923931268) (lf 774704907478728732) (lf 7674692301558441803812)) (node (lf 10182981059645553131524) (lf 16443482325) (lf 12013060144) (lf 10182981059645553131524)) (node (lf 17044242358287) (lf 2007253) (lf 693631310173945868) (lf 17044242358287)) (node (lf 483379) (lf 3522875) (lf 4698013710) (lf 483379))) (node (node (lf 92918464454789) (lf 13490495625) (lf 98965710962740) (lf 8117450201319434911804)) (node (lf 12416458905) (lf 14832853147) (lf 5903588682303826657288) (lf 12416458905)) (node (lf 725166411895472272) (lf 1720444884832141374) (lf 6936696424625011425292) (lf 725166411895472272)) (node (lf 1515699) (lf 3244363) (lf 7231844337501482516506) (lf 1515699))) (node (node (lf 112710479126669) (lf 14027432133) (lf 98415417884680) (lf 112710479126669)) (node (lf 51129505521691) (lf 14631485598) (lf 693629112627183624) (lf 51129505521691)) (node (lf 8412526040113757855876) (lf 3326221) (lf 7231970430594467725324) (lf 8412526040113757855876)) (node (lf 16845856923) (lf 3514795) (lf 882790194058133530) (lf 16845856923))))) (node (node (node (node (lf 286727) (lf 1548475) (lf 3285391) (lf 8117504225823265783834)) (node (lf 918828891648401540) (lf 14832738445) (lf 98415686041612) (lf 918828891648401540)) (node (lf 51129237069837) (lf 6778806341) (lf 8117261021547782684680) (lf 51129237069837)) (node (lf 101716168319113) (lf 3293455) (lf 7674728317161321299980) (lf 101716168319113))) (node (node (lf 73733) (lf 581699) (lf 107213927612460) (lf 7674728328156437577760)) (node (lf 1204243) (lf 14027391120) (lf 806232304564568090) (lf 1204243)) (node (lf 121506572230797) (lf 7583965233) (lf 990866690986606600) (lf 121506572230797)) (node (lf 4094009357) (lf 3178789) (lf 87965628104718) (lf 4094009357))) (node (node (lf 1006706695) (lf 12027664485213765386246) (lf 85771571429404) (lf 103358791122992)) (node (lf 14429642899) (lf 1761431) (lf 936852084572684348) (lf 14429642899)) (node (lf 10671579287) (lf 991351) (lf 882782497342078988) (lf 10671579287)) (node (lf 1482805) (lf 3178821) (lf 936852081955274766) (lf 1482805))) (node (node (lf 7379454317793767399558) (lf 1646729) (lf 109960827371592) (lf 8117504248913009967172)) (node (lf 85232590957988797898440714) (lf 53332555767837) (lf 630578719320277000) (lf 85232590957988797898440714)) (node (lf 29139809902627) (lf 3326211) (lf 738667307924226060) (lf 29139809902627)) (node (lf 8120639541) (lf 3342673) (lf 7674584209669826576410) (lf 8120639541)))) (node (node (node (lf 1204357) (lf 12684992669) (lf 3252619) (lf 7674584212968361459744)) (node (lf 1216014781350232070) (lf 5302181903) (lf 98415686320140) (lf 1216014781350232070)) (node (lf 6241394717) (lf 16443547813) (lf 720650711867850760) (lf 6241394717)) (node (lf 101166412497032) (lf 3227925) (lf 8117504218126684389388) (lf 101166412497032))) (node (node (lf 2483134469) (lf 55531042054213) (lf 13087408224) (lf 8117504229121800667168)) (node (lf 945853788618670227) (lf 14430134419) (lf 98417028497440) (lf 945853788618670227)) (node (lf 121508719730829) (lf 2056371) (lf 8117414143935113560072) (lf 121508719730829)) (node (lf 103915460010125) (lf 3211569) (lf 846766893925957646) (lf 103915460010125))) (node (node (lf 10067443847) (lf 40136939708425) (lf 774711504548495400) (lf 936856480001851440)) (node (lf 2214797321) (lf 1794139) (lf 990899682174271556) (lf 2214797321)) (node (lf 1297054836638056472) (lf 8523833403) (lf 5903651734897633214476) (lf 1297054836638056472)) (node (lf 93091568025198314593337380) (lf 3293509) (lf 990899676335603726) (lf 93091568025198314593337380))) (node (node (lf 221195) (lf 647179) (lf 6641530511643681980440) (lf 221195)) (node (lf 981886983952629915) (lf 1567305453124878364) (lf 720650709317566472) (lf 981886983952629915)) (node (lf 88255274378863047984037892) (lf 3227913) (lf 7674584201973245181964) (lf 88255274378863047984037892)) (node (lf 1515689) (lf 3244381) (lf 84667093352474) (lf 1515689)))) (node (node (node (lf 1335431) (lf 4228341791) (lf 3449251) (lf 87965628235808)) (node (lf 114909770817677) (lf 1513271052884099144) (lf 990890333708189708) (lf 114909770817677)) (node (lf 4093878285) (lf 876643) (lf 7231862342004387381256) (lf 4093878285)) (node (lf 1417261) (lf 3162395) (lf 846761396367736846) (lf 1417261))) (node (node (lf 4630814725) (lf 11953940565910645915652) (lf 13087408254) (lf 936838887815643172)) (node (lf 5704687645) (lf 14832804051) (lf 990890335318802468) (lf 5704687645)) (node (lf 990895282853224588) (lf 8121131093) (lf 936823494653034504) (lf 990895282853224588)) (node (lf 167133284016172) (lf 3506487) (lf 990882084149297166) (lf 167133284016172))) (node (node (lf 9740205152082650513412) (lf 14027399365) (lf 1026915282704957484) (lf 990906273405468720)) (node (lf 10268893321) (lf 1810651) (lf 990906279244038224) (lf 10268893321)) (node (lf 10805829777) (lf 2007261) (lf 7674539165976971395084) (lf 10805829777)) (node (lf 1098981675520925874) (lf 3227975) (lf 6051252716781923729434) (lf 1098981675520925874))) (node (node (lf 1206988891270258698) (lf 1794253) (lf 806221308240166920) (lf 1206988891270258698)) (node (lf 2214830107) (lf 14631485598) (lf 936823494652575752) (lf 2214830107)) (node (lf 8412490009117514285188) (lf 3244301) (lf 76970511958028) (lf 8412490009117514285188)) (node (lf 11585104751533025091634) (lf 3318163) (lf 846761397039104026) (lf 11585104751533025091634)))) (node (node (node (lf 1597603) (lf 1548449) (lf 3359103) (lf 846764695573987360)) (node (lf 114358941221000) (lf 14027423944) (lf 103366105989134) (lf 114358941221000)) (node (lf 88521223397517) (lf 1639371844128374828) (lf 846751500763267080) (lf 88521223397517)) (node (lf 4094042157) (lf 3293467) (lf 990876586591076366) (lf 4094042157))) (node (node (lf 11074117765) (lf 8412670170696942895236) (lf 810733704497758236) (lf 8117450188125295378468)) (node (lf 10182981059645553180676) (lf 16443416773) (lf 114361222430768) (lf 10182981059645553180676)) (node (lf 34636696870927) (lf 2007221) (lf 720652908340822028) (lf 34636696870927)) (node (lf 1482931) (lf 3195197) (lf 114354578391054) (lf 1482931))) (node (node (lf 92919001391241) (lf 13490495625) (lf 98965711093812) (lf 936852081955356732)) (node (lf 12416393353) (lf 1794259) (lf 6051162634893771505672) (lf 12416393353)) (node (lf 1335331) (lf 3162371) (lf 7231844329804901122060) (lf 1335331)) (node (lf 1515671) (lf 3260747) (lf 720660607472500762) (lf 1515671))) (node (node (lf 112711552868493) (lf 14832771277) (lf 846775145363636232) (lf 112711552868493)) (node (lf 1946378253) (lf 53332555735073) (lf 6936669400828223897608) (lf 1946378253)) (node (lf 1384489) (lf 3162383) (lf 846753700457709580) (lf 1384489)) (node (lf 1126003273486450842) (lf 3178861) (lf 7674728324857902694426) (lf 1126003273486450842))))) (node (node (node (node (lf 286739) (lf 103916399665309) (lf 3424627) (lf 738678303040503840)) (node (lf 918828892453707908) (lf 990906280989720716) (lf 806229005090111500) (lf 918828892453707908)) (node (lf 51131384569883) (lf 7852564549) (lf 720650710391455752) (lf 51131384569883)) (node (lf 12416524453) (lf 3326223) (lf 8117450174931155845132) (lf 12416524453))) (node (node (lf 2483101701) (lf 1614019) (lf 107214464483380) (lf 8117450185926272122912)) (node (lf 221203) (lf 102157552558725185994768402) (lf 98416625844250) (lf 221203)) (node (lf 103914654638221) (lf 111830139851395718072385586) (lf 7231970428395444469768) (lf 103914654638221)) (node (lf 12684992677) (lf 3195173) (lf 936836688792256526) (lf 12684992677))) (node (node (lf 4764803079) (lf 12027664488512300269574) (lf 1026906486611935260) (lf 936852081955274800)) (node (lf 10671546503) (lf 14363033752) (lf 990895284127760444) (lf 10671546503)) (node (lf 87971601793174) (lf 1040503) (lf 76970511679500) (lf 87971601793174)) (node (lf 3825639461) (lf 3195205) (lf 990895278289027086) (lf 3825639461))) (node (node (lf 7379454317793767399556) (lf 647235) (lf 116557897007188) (lf 990906273405468742)) (node (lf 102815008792731) (lf 12839366271999406669852) (lf 7674476113383164837896) (lf 102815008792731)) (node (lf 55528088969251) (lf 3514795) (lf 6936714439023520940044) (lf 55528088969251)) (node (lf 1515701) (lf 3162451) (lf 8117306067439661121562) (lf 1515701)))) (node (node (node (lf 1335429) (lf 1548461) (lf 3375481) (lf 8117306070738196004896)) (node (lf 1216014782356905994) (lf 1712209) (lf 882803942651101196) (lf 1216014782356905994)) (node (lf 33537319477261) (lf 15369543845) (lf 7674566185375712411656) (lf 33537319477261)) (node (lf 1417379) (lf 3277077) (lf 720660604922314766) (lf 1417379))) (node (node (lf 4630618117) (lf 11953940565910847266882) (lf 125357412974692) (lf 846766893926055972)) (node (lf 3557007385) (lf 1744981) (lf 98417028677664) (lf 3557007385)) (node (lf 990879889489084556) (lf 1728691) (lf 882780298453483528) (lf 990879889489084556)) (node (lf 103365704188044) (lf 3309873) (lf 882795691481792526) (lf 103365704188044))) (node (node (lf 1122313) (lf 44535120453641) (lf 810742500590780460) (lf 990899676335603760)) (node (lf 10330428900450345598984) (lf 6241869907) (lf 114354578571315) (lf 10330428900450345598984)) (node (lf 1297089471455674396) (lf 2056379) (lf 6936669403027247153164) (lf 1297089471455674396)) (node (lf 103916265447589) (lf 3342661) (lf 114354578571278) (lf 103916265447589))) (node (node (lf 1155085) (lf 876635) (lf 810742498443296812) (lf 1155085)) (node (lf 981886983818403986) (lf 14832803997) (lf 74770012028936) (lf 981886983818403986)) (node (lf 88255274414894044227608580) (lf 3326217) (lf 8117306059743079727116) (lf 88255274414894044227608580)) (node (lf 1515673) (lf 3277149) (lf 936833390257504282) (lf 1515673)))) (node (node (node (lf 1597575) (lf 8523341883) (lf 3187075) (lf 936836688792387616)) (node (lf 114909770817673) (lf 1513271053890756686) (lf 98417028366350) (lf 114909770817673)) (node (lf 6241361933) (lf 1007723) (lf 738665110377365512) (lf 6241361933)) (node (lf 26941055082509) (lf 3195163) (lf 882790193923571726) (lf 26941055082509))) (node (node (lf 9463472261) (lf 8412670172896167502018) (lf 116561319559252) (lf 990882084149395492)) (node (lf 10182836931263069306884) (lf 14295916741) (lf 103366105989168) (lf 10182836931263069306884)) (node (lf 1302559) (lf 8121131061) (lf 990866690986786824) (lf 1302559)) (node (lf 1369155862660481064) (lf 3522871) (lf 103358119936014) (lf 1369155862660481064))) (node (node (lf 79791760605869319544422404) (lf 114912455598217) (lf 94567664582700) (lf 882808885755805756)) (node (lf 101715631349897) (lf 14832853203) (lf 630578715562180616) (lf 101715631349897)) (node (lf 88521223381137) (lf 1810621) (lf 8117261023746805940236) (lf 88521223381137)) (node (lf 1098981675319574692) (lf 3162443) (lf 720660605996105754) (lf 1098981675319574692))) (node (node (lf 9887652997285959254020) (lf 1794243) (lf 98415417606152) (lf 9887652997285959254020)) (node (lf 18143888236557) (lf 1786014) (lf 990866690986328072) (lf 18143888236557)) (node (lf 8412526037914533249156) (lf 3260685) (lf 936825693676109836) (lf 8412526037914533249156)) (node (lf 12685107355) (lf 3440993) (lf 7674692296060883664922) (lf 12685107355)))) (node (node (node (lf 873787397950718084) (lf 1515681) (lf 3383707) (lf 7674692299359418548256)) (node (lf 114359947894924) (lf 114912656949392) (lf 107764152565774) (lf 114359947894924)) (node (lf 103914654638235) (lf 200118633316396) (lf 882780298319101960) (lf 103914654638235)) (node (lf 3288702989) (lf 3211553) (lf 87964151709710) (lf 3288702989))) (node (node (lf 13221601413) (lf 8412670172895966150788) (lf 837755302262030364) (lf 936838887815823396)) (node (lf 10671562903) (lf 1098999269653364932) (lf 120958292295728) (lf 10671562903)) (node (lf 88521357615255) (lf 16443547861) (lf 738667307118739468) (lf 88521357615255)) (node (lf 1532083) (lf 3309885) (lf 120952453464078) (lf 1532083))) (node (node (lf 7379382255801213173892) (lf 1712329) (lf 102264245846074) (lf 8117504244514963456060)) (node (lf 828750302635278472) (lf 2056411) (lf 630578717843881992) (lf 828750302635278472)) (node (lf 2617548835) (lf 3195139) (lf 720652910891106316) (lf 2617548835)) (node (lf 1466519) (lf 3178833) (lf 7674566195271317061658) (lf 1466519))) (node (node (lf 112711552966797) (lf 14027432077) (lf 882803942382665736) (lf 112711552966797)) (node (lf 4093878299) (lf 193520556802080) (lf 7231817306008113594376) (lf 4093878299)) (node (lf 26940786663461) (lf 3211535) (lf 7674692288364302270476) (lf 26940786663461)) (node (lf 1548349) (lf 3195245) (lf 8117450182627737239578) (lf 1548349))))))
set_option maxRecDepth 524288 in
private def p15501 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x1cb239ac1f5019d1cb60d480808e4f0c2431d468d85061a321f3c1950332021c01e863a80d30fd4393865f07ce1cd439687270cbe0f9c39a85c50e4e197c1b8837706fa1a0c03481170e7d1d0616082c88e7f09bc17582af080e14ac39cc0d90843099416540698cba01a41b882250e720eca1ddc3bb08410c7e18f826f05d11cf60d784568e770acc11a4739859a0bda39bc1410bed1cd608b80748e670b4c05380e48e630974032472f804601c21fac3f50b891c9e2e283f50e4d1cb61b8837d0b8a04dc047472b808a022a394c19f0d851c9e2e283e70d421b2409b837106fa023a392c37f06e61a82384c0d905911a8601580728d3b062403144198006022a20bc1370d911056022840d86e2102e1be867688130df433a4407808a19da1fac28d0cb90f9e0cf864687bb06fc19843d980d21a721e1c06d0d410d86144870880cf0a2403341cd866e07321a5c22306c108c61118230846b088c11a422f844608ba119c22304650d161a2834a848f089412340e180da0382072c06d01c9091611282448487089412140e380da038a047c06b011d02260358088811701ac0454241844a0902038c06900e101d6034807480ef01a403b43bb87860eea1e0c41507b10d8e20a836286cb0f041b2438787820e1a1dac41907690d7e20c835e874f10641d343bf87ea0efa1eac40d07a90a9e20b82a68767105c1d9435d882e0d72193c40b064d0f6e204832687b3101c19342a787ce0a9a138c3dd04e10f5e1ed8270876b0f6413843b387ae09c20ecc3b503b10d8e1d981d880130d8c004435f86be00221b2c36500110d761ae80088ceb0a34035867486b7089c1ad4239844e08e2056c1c3015908de1138236847f089c11f423d844e08f211dc227047519a611386688e470abc1784721878e0daa38fc2db0d511c0e16c87028d530a04354471d81960b1a38dc30b06611c6614082b90df50236024806b06fe02321b0c02f03460c241b04717869e064a0adc06b06d60dfc029808b019604dc0ad471580960782384c0690e111c3e048870e888f0c24223471386060c8a388c2d505e91a2e345831c8e1f0a14094870d806e020a384c0230e110dbe1e0836e8e131c24033470b82421a42384c3e106e601c2033c24f05290196032800b00cd1c1e11382810572010411c4705808e1b020bdc18703c105ce0bd800f02e51c0e16b83308d47062c0f043b783b20f0c1db439788320e5a0f6c1ed04411886113828104ba00ec351455b8c42156c2a780fb0b01188631080f7022217e2310c621020a1762380c36b06e710641b944c7898e078237fc2af05951bf6113804104751016066805284cf00cc134826705660bac11883ef87de10141e546fb85aa0bc2343c6870369043e37d810f01f2044c2ab46fb8df6046c083854c8df7158c08185e083fb06fc0fe46f98742053237bc1a90d111bd617082f68de706a4366c1610325170e2e186cd05120a342e246f181960532377c01502e91bb6113828104f11bae1b5838b88320e2a374c25f0549094e13d825305391b6e04986da871b10341c646e787260fda1cac395082e0f12372c16102ed1b56113803b04b608ea2e1c5c30d9a197436a857d0dc709fc20f42a3814e02da04ac09505451b8600d82788dbf07cc0c940ed85c203b236ec26305491b3e01e86ce8db7098414f42a384fe0a8a36cc0cd00a11b360ce86cc877b10641de46d783de088236ac19f005619aa369c00d01dd1b4615782ea8d9700f40b086ca81e30b84078437b87820dea354c2b905e109b613682690d511b3e0d48086874310141d043eb88320faa2e1c28b0b861b36135831f07ff0ffc20c83ad03691b2e0d481708d930b5417b45c3833a170a363c227050600fc187823a8d8b067418f46c3804601ca335c26b0cd51b06011805482af055c16546a181ee1acc05386a0873710141cd46bf834e1af60b081748cd719ac03946bb88060fc210fc21f03c11ae613986b78386070400f466b8cd60c7a35ac17d036d0ebe1fa83ae8d3b00bc34e46b380d200ac084807088070fd420146b18506021a1adc04104790d1e1a3835a83ab06f40f581d48d5f0f1c1f046ad86f60f041f2441d80e60dd402a836d881a0db2207c40f08391aae20c83fe8d53029c07146a78d3601ca352c37f078f10641e346a3857208e2350c0e30d3f19bc1b8469d80e208c434dc37b07820f3a34cc3d5081a0e0220fc25f053907361a281e50399106e08c85568827157c2ae824b0ac1104608085da841706f410581e7067a0752207c41f081d0e4e20a841283af06f40eb41cd869607341c98410876304042a6439f86e610641cf439388360ec21b3c24b090107d61b38392837706ec0fa469789ce138c12584e48d2b02e4349c3cb071f10141c7469185b603aa0e9c1bd03a51a3e19d83588d1b00fc041468b88020f2620683c88cd300fc3344689807e0a0c042468786e610641d6436180e60dd41b083c904651a161bb8683880a0fba340c223061200d411942ab85560cc233fc3cd07530fd41d4467d85ba0cc233dc2e104f101ce03480728cf300d40c1824d008e015233bc06b01190f4620b83d08ceb0124046406183120182339c37106fb105c1be467181a20782337c417072919b61cb841906fd19ae20183f506f10fee13f808487f30fec1fc4669850608ea1a4c3450691) (q (ReplayFast.packedGroup 6 0x4e40538049051a131432c84430c8e022c1bf839701c207cc071826f08120ff411683b306420664379863a8887197422185c48ce70a1409280828887131432c83b300920a34221828d00921b0426286590ce6197c05a83c506fa0f4417083448ce71b0416d83b3024a012414684c50cb200cc3688691026e19cc04546d185b61b82339c37f078e19ca221c275050a197c05a83c506fa0f441a2c2410582110a0f2c1e50689110e221808a8d8317142fb80070c3e04e4146804901160e041ea82428d3700cc023824d0d3519ce17883f9855e08c21edc3f907b514ae003861f0a56131432c85c50ce60034360865f0d4a093432e46c18b8a197402280070c3e131432c803307660a34126866d080a17dc1b4812506fa1a4409b872a8ce719cc32e46a5808a00cc34dc4050e4202d2339c52b0b8a0114003861f098a196401983b3049a19b420285f706d60f1c05a865f050a19ca05ac033016919ce1d98007024a028404144c5898a197c1d98283000e187c2e2865d00920a3433985f7044e19ea339c0a7027519c6022826c8cdb0094022840506d60da41cb837d04d915fe187817683c701b4112804902720d7c0f144c58766130e01f82830572096411c43b387661712260c0cb00c5037606e80d503c1111e0f980e086cb04241b2807087670ecc32e4443826e0bd209dc2d3027204ea1d9c57f00560eca1fac01502ed0ece003861f0afe0ecc32f811107cf05ac03843b387661972136c13904da022a1e0c0a701710ee6024828d027203dc1dbc08b076b19cc03843b38afe012414680070c3e1acc1b8837d0753105c04543a7819a10e21d2c04500a50c5e18b807087330dcc359436586ea0db42024363806e024404143418d361cea193c19700e50c5618a8674862f1a6c119431586fe0dcc03942b18682075a153c3030465071e0cb8183038e1c1211fc2c10481085612186990ce9076636187010d8105be111816e838f1c04361416f822e0acc1ec416b8ce619d20a8c37f06e601d2072c2b7057a0cc206bc2d301c9034606b8670819f090411883d10789030e1b98070816b0acc11840b3826e0bda057c16b00d1001e1fa800680f30b5413c4069814e040407140078b8a01e409b80690afe02cc05a80910a561cac1bf83c7000e196401480af0c760c2439d40af80f201a42bf80b5012214ac05980070cb20544261803d03521b3c0b08273038e078406180c7003d001e03c813700d215fc05a80910a56191c395838106da0dfc1d38397008a054405981d9050600fc36783e70c76060c013805500a2092411d830302de05b400380af01c61cda05ac079016604dc034857f01a21a3432c80b50a5600dc04081a90c7600d4184873b019e01e409b83c503eb0df404540b58d1a19640fa81950352191c31d872b03060c2405a808483eb1a3432c8029008a020401e863b0612022c352873a81a301e405981d9026e01a42bf81f5019e04dc06841f581e604743a285f683b30b4c39b40b380f204dc034857f0cbe1c3c14281290a5601140ec865900521b3c31d83090116191c1bf838107ce060c1d383c706da05bc11a80b300a1078e1bf808a83b301a42bf870f0a560114094828500f204dc01f864701160e041b686cf0c76009c0c1805504920ae411c41cb867e0afa0e3c033008a19dc1bf83c70e760c0c184863b030e05d2042c43b035218ec042844683030acc33783e905d501e603c817f84ea0bda0b5c3950e75021611582b308860cfc18840798b8a01e4111874900d215fc26084c500d605ac29580370122020c04280f3023a06a401982b30bee18ec16980a706121cec1e283cb0cde0ecc1c7873301c60c5418b80bb042a072c0dd83b907820be416082a682d701a42bf816b0d9e18ec03c8309008a00a43a4873b08160f120b5c04500f200a4111874900d215fc079811d0bee1b7c0ca81a90e96191a0b2c3c505a60eca03cc5c50cb201e4034857f05061d24113810102c901e6034857f0cb2089c141807902cb19ec2fb413d847608e415b833f066101e6034857f00f21a3432380910a560a0c3a4803f010e0654367863b05a6060c0138045014e19dc1bf838107160e9c1f5836d027a014405982ea80f301e4067c0490cb901e63a880690afe01e429580910d1206a431d8749050600fc3238195023a17dc26184c1098a033c1da415f84b608e209ec03102fd033e18b8315014e0b4c0b580cf0277038c068c66d0115033e0af8031014e0b4c0a4813b027a0344072839d07320ea41c68165019e05fe0b780bb06060abc11f40cf871a00c40e381cb076e076419381f50562033c05c416582be00c40c0816503b21cd405b40d183760ee41b181e30e2a0784068825d00bd05ae18b8031014e0b4c035836506ba0d7c1f983a506fe022c09d813d02d605fc0b683030da208fa0b5c031014e0d7400483a507361ccc0dd83b906c6071c0c0816a876b01a42bf811d0bee1d24169806b076a0f4c17c82c1048e197203cc0690afe04742fb8749008a00943a680790dbe1d46112865c8dbf029c035867706fe0e5c1af873302ba1b7a3a7c6f303e619dc33680e48e9b191c034857f0d1206540d4874b8c76060c0228677070a0ebc0d847498d92197a05ac02906fe0e9c1e3816f016a08d23a3c72104651d1605380e28e870c240d4863a8e7f0934118472d807a) (ReplayFast.packedGroup 6 0xa434083090332060c1e7816d06de00123dcc72705291ed618187b48e3b1de43b282af0e391ec602387b085bb0b7416182f286ab0d4c1aa83308f6f0c0c35e47b582fa1af601e81a90d791ece0ce8113063d187e192861e8f63019c3d7c3e306da101234ec03904ca1a721cac13707291eb61068220815302a400f4177837a07040bb4185830a078205fc0bf03c11e360ce81b48d1709943c6461f8d0200d418481990792187c3454691817e02a434847ab81ba0b2a178c28505aa04b4178474985660b9a369c403064100660d581f7024600643a486d3010d1bc637882ca8f5303f408481170bc10e5605a839500d11e9e15a82948f4b02d431547a3838606fc07747a184960a523cfc24b0ea107f60fe81928eb703240f0416d806a05b20f1c28d03c504f612c813c84db03d4136413b81f604ea057c033015d1a7e082869e8cf30a2433c418184de06021c4c02507111cee0cf875a839b00cc39d41b983720732390c28d0e411dce0d387728f3b050437a473382021cca345c68b04651e161428784898b00fc262479b852a1abe35782328f3309941894797831201921a0c02f0682197a1ecc22307b100261c780088d6300fc3584795819a02da3b2c0470ec91e4e39383d68f230a24127877087e70fcc1bd865e8f1f04d421d478d81ba018a37ec7830d5a1e1a2adc24b0d01056e022815a8783096436343bb819a0d3607a83c084ab095418786fc868f0b6c09086a883e30a140f8416d82da08ca1a1c28b07ad0a7e12b82a0842f098c14f41bb842e0d340dd83bb068d0bd616282f4821f043c2ad41d5868607523c5c2170f151df614581f583ea1cba34fc2d30efa1a7c03a478b869a0d1a3c4c0e304d2022a216c42d003d04fe049813e811f023c116c22d03691e1e0888074839f00e40e7818502e11e1609681ac864f00b419341b78306065c0db46d98306009c36c41b3845a06ca0d6c03d03591e0e17e8296835b06b40434781808e1bbe127840487670d4c19841eb808e093c0f5429f84fe0a7a0f5c3b300cd074e0f581d28dd707cc379414f826e053a005c00b0ddd015e02b86eb016d0fee1458045052a0ece1d98054827f00dc1fd40eb815204fc07541e983d2074a3bfc1ab024e02023bec10501c519fe33f865e847b00ec11e4345851a0d1237ec27b0df9102e024840a8ef70b4c07d80e282bf00dc141815e8ef300a412882308eef00bc118423784b20ae411b434587a20df402483448eeb09f414e477382c207dc0c94771808e090a3b7c19f00e519ae0cf866a8edb09f420f46858d0a01d2262c283047107c609284c480bb01740f880de873f0e7c359476b808e0934029446d839211b21fac00b07e91c16146870485270a2c1494237850208da3b4c285025a021a148c453052211423b3c1c90965036e06d81e08ecb094401480528ec700bc0394761851619da3afc357035d1d761b983e105290c5e01783168e8f1d1c2b8475b834a068c3174759808a02223abc28b011d1d5601982308acf0a540198658866f067c0cc819d0acd079619b81e48ea70994164475185120a523a6c28b0b751d2e02280548e9309d4043800f03251d1e0d085648e8b01141c3424787aa091a3a1c71500c50c76192829683eb01140fa837085330a6418e8249060608f239bc0370122017a342c68505cd1cd633c824b0e4f0f84391c3c701691c8602482428cdb03d4336471f81ee067c03a40c7818e02fc02f43e5805e0f92382c04904811b86170814105e901a616980688da30fbc17546c184620fbc173467f8d5a0a5a33cc24b07ad19c6017807306e60f843358294803309d40fb80ef0032064a32fc02b022e01c232ec0470481196635782308c8f00bc0384389819a03d405380b907120df4337867086670ccc1a4463b84960a4a094c28502520bc230fc26b07c60a522fbc32500cd0e1e1458295070e19da2e2c02d034601ca295c2df00cd131616d82f089830c6c1194405804a1012221c3fd0d5a0f5a1fec02307cb044403840d381b6034c0f04387870e0f920f1c0a703c50f7609c808a87af0bf414943b386de0f921d5c2d505e50ea6023836580460d9216fc3d507c50ad63568072845b0df41d5417586fa029203ec01300c5001e32e85c5076601f407980070c3e03d408686750bee197c1bf828505b60f1c116863b02ea196439180bc845b0ecc03e80f3000e187c3678285021a197a0bac07d01e6001c30f80f5021a17dc38f865e800b001402a4169849a00a40b4416d8cfe05b20b4c67906121d1a070c2df04f102f601a830904690296024828d011502161ea83d680ff0994032407d8cba0ecc05282850cbe131432c80bd032a01fc03e8084817b131432c844307660294142865f05661714124852b006e00cc33a837f07160f1c39d83030179029632e85c5014a197c2628659006619d41bf838b078e1cec0708303098a1964159844304920ecc2958037006602f6393818902e605d40e28015098202f2070c7430765029607085c5051a01241d9812505b601ac39182f1056a0aec1d4837f02d20294077834f07b905a61d9852b006e131432c803304460e2c1e3835f017608d40ae816881c317dc05384c50cb2171414683b30a5600dc01980070c3e10240f18389078a057407080bb046a05a60e28169060618ec0c4817681c3001c30f85c50bee))) (q (ReplayFast.packedGroup 6 0x12dc10b88090c85085e2db8085042e0d0a0c0c39b030209c21a1c0070686092c32243d384ca025a1a1c0650c221c3c324864504af02d439083c480cb0194336864880cb01940038141810a1ba2032c5b7010a12dc32281410492093c28e806501aa025e351880480cb191404b86430282093c28e803b0492021425b805f00ca012c35141418c8a012404b864305fa02141a183e306da101428e825b08c1025e14587350c8902163228085012e15c404980070b6e0a2c04886110cda192412b87350c85025e32282570c8600bc3368649010a0f4c00380970c220f94088837507921d5411a807706060504317475584ae190c33682b30c910f4e12b86430cda1924125816e84af19b4324808504ae184404885710cbe0dc41be85b70cea191212bc7230292027c042825704f60a72042c085013a0f4c129864287a7147404285710cda0f4c3244085810a1b8c00340858e46190c147851d0cda19242db80a105160acc0424723896e2022336c4b7058507c60f886448243191425b86210c861f5c07e85e904ca0482260c24d0e010f4e0b7824d0c8907c628e83d303e2001c3b28007049a00a43a884c1011a16da260c373078e130403943d3800e0a24324824d0e460f4c3b841f18ae209344058755055e04a40f886110bd219b42db480b85aa09341e283450b6d0856024828d04291ef6145813901160d9c1bf40538512093c02380528ef31ef41644077861201da0a0c18907490216128877907920f8c14a879d064a16dc2f482d3010a1912090c2d5024203640a080eb001a004c351806286a30d440fe4085881200a4145806b04460f14119877106320212404c03f100f0a0c40147d780661f5c0384077834601da402c0dd00c9200e11380e102791eb619b873b0ae11b6e13f86da8dbf097c165415382a61eb21d6c091075906e602081b88963037c258468582021b7a046c28d0119015e012805681e30dc432340538cba03c4029412985aa04a214cc68506f20dcc157840307c20a62400c27b012e0a7a3ffc24b0fb11f8e017824b05691ece04880d904ca1e5a3c9c25d0d8d0d561f0835507bd1d2e14587b88527008c14946f783061bda1b7c36f0e9505ce0d4817306611c960d4813e8df31be41c1470d812e1b72366c1a70d991a6634c87048b03160c024854480ef00bc3f180768aff068c0cf8630836706cc33b441983561ac2076c13501d90d561cb837d083105060a0870a85870b5417982c306a9153e17e83250f060f841f586ab0f6514ae09c80a4895f024434644978b0204042a742ad844e0a0403c40c5820a01c2056c2ad018a02b2244c52b0f21038e1cb80e2880f0a2c20342db82420b6a118c6ff04610eb6141811d0e1903c616080cb0591037e243819501e2037c24b84af07331c9433a40df81be121c0ca832501e206d41cc83ac81e3037c1928487032a15fc24484850516023c242813901e11b0617e80330f260acc13486c08ffb092c30f47fb84961fe602487f7864a0e1a3f9c2890e691ec6128861e8aff15fc0e847a3849e1ec237bc32503d515fe0d58487838206fc0c9447f81421a22234c67706fe1aac1914467837e1bca22dc0a10ded114e13782ea886f089c01f86b6874f008c127829286cf0fac17e80fb05d30b4c17440f1826e06fc0e180f1090d05d60ba8370837307040de857e825b04b423f824f099104b61288366824704dc07840df895a10dc06f812305fa1fcc25f412383b608840ff848d095a04b41068122825b111408880f7097e0b6c2534123837a116c22981a3037211a206fc1d1086e12b40ed81df024604b414282db0e1a129c23d80df01ea0e9a091c4ad097e0bf421b832b065e048c25c82bf0566119a091c4ad0382070c113868d007e007c0918043094e029c24d828b027510de256828f03a21fcc3fa80a109360a2c01b84bf05fa10dc02187a3094e1fae053813a8f470b8409187a2886f12fc195832f0fd61adc25c82bf056610da3fac28f013d0b6e16d87a28fe70d5c0e8c1db044105ce0e8830d02e51fc612c82af09891c1e12487068fc71f8c1ba476587c20f8c1b983c706da1cbc3b287788cff0bf433f47ef861e08da3f6c30f04b20c4a1d4c24f07511f9e12683a8801300243f3433d867a075a3f5c22700761ada3f4c03b04b6037402f47e78062042c0e480b68fcb00ac01885688fc70f2411a41d383a601922fcc0fd0bf11f8614884568fbf045407e84fc8fbb0114202477b85c203ba20cc13908321dea31dc2890c751f6e18187988e2f1c5c0fe47d9805e01cc3ebc3710e430f4439047c7837a1f1a1d2c25f06250a4e039837307c20dc41be828b074a1cac0a582928fab0f441b841038236040c3024473856611ca3e9c1c9089d005600a800f00bd05960b280b48e030b541a242f9858a050c17c43a58d861c041d247d185161e9a08fc141023e07dc07646598cb20a52154c2a9057d1f3e3e583390625100620083c903991f36186833d02e51f2e18883128f9304dc04446bf83121afa3a9c2c50ea50ad615a87508f8f079c0f0476581621d923e2c1890625018601c8060815f0b4c05743b387660afa1fcc3c507f11f0e37587328d771aec19142e785a60acc08082e68f831a8c06880648f7f0be43dec2c5043d1eee132875b05910a8e07c80cd03920a8a1b7c7b5046505b60f780de800b) (q (ReplayFast.packedGroup 6 0x1236014876a88f700bc119400980620022239c18b0f75110608686c0886f00943ca42a3804e0a8a1d8c14305e9095612a83b0869b0cec15f4205840a083c0c942e782d61b0a034c2e7069a052c03442d785fa0b5a20ec28b0bee070c1ef441b84961f5a208c0d904ca1cda150c0ff05410fce2aa81010b190f561f982ea85f71b440e64209898a19a415783030d760baa0acc1590dad073e08a855c834f05840d381ce83df0d3c1ac40c1821a15e2054c04b015102fe0f780bf03c2030417d41e783ce082411043cf841e08821dac75d00e90b66192855885af0a2c1aa8296831b00bc3b74123824609540c683570fbd063612a82d7022a0b6408480fd000a04541ad83b500560c940cf876f0fc60dd41e480d904ca0b2c1578235017a0c0c2fa818d0bc50ed612a80fd022a18841ab85f286f71dbc356831c86b7095408a832f86ae0192091c2550246045416b82d986ae001a16bc25f0eea095608b80fd0b3a03f408b85f100561dbc1b884090c05048e08b80fd02460954127860284ab03f4091811704aa0c942f84255824603f408b802b0be2067c15a8602824703f4015811501e6048c16b82550be609442ca832f0bd10b5e19285e884ab12a435482d705b20d6a091c10901fa0014091825486b71c6c11b425581fa0954128824f0bf50cbe0cf87d084ab0a3c027806f01fa00ac0848005013a03cc12a819f0bd6164c145815b078e104212ac28f009e01bc04e807306e609542c98597064a19c2188c13f06610b6e139841e85430b4c15986d101690a7e144824f07ad0956145815a840f10241e241f9833201920e3c24f038d07060aa809883730c3c12c835a81c7038c1bf418d80721afa09fc1f90d9900160c681c1000a065409f85d7033217540dc85dc838300142eb81c1033217520e0c4f9031a175c0e0827f0506177c2ed832504a21d142c741c1831a175c0028195033a176436787850bc200f40b086f3040e05e4181830f0bb607342c783c5081217720c6c0050bae067c2a64005800a17540e085db031a0f042a6418d8bba00142ea81c10bb609542ef818d09f2093c0238023083a05f43f641c18b1e177433a838107aa063427c85dd051a09343b8418d800a17540c685dd0e4a06e63c985db0bae177c144858f0cea0df41ef83250f41063600285d50a9a06240c685db061e0974189418d805e06342ee405581321ba2002c1b90a9a001402a84f90382176c14f85df049e177214fc24905060a720e0c05509f2001412685dc80ab00140dc854d094a01542ef85dd049620242ed405583721b6c2a64005837215342eb80550bb6001427c861f0db6177a002c0050bad01562ee81c109f2011c2eb8183004e01542c78369051a070e1e88770838306e42a681c1053e177a0e0c5dd0bae0c942c781bd80920e1a0dcc5dd005a063618a858e82ef0c9434340d183461b0a02fc05f00961f0202fc0d100bd048e15c828102561bea061c12b0d51024e24d8093097a12ec061847b031a12cc091803d008212340b884b88247030c04984bd08f612ec0c684b3024612e428e81718052093c3ec808d078e106a091c1df0186013411386b6818712ec0c684b30072024c25e81c1037e06f40c48177037205c418184b9032a092c0198233079e0dec37985628127024c1da82a105b6098423d409385b611ec19784ad09760c4425c81bf0386024c246849b005e0ee402484a702461dec1bf80f301850ed616d847b031a12cc01c832f095a12ec18884b904fa09fc35c84bf091a010c24d8111005e0ed4091432f85b61c3423d42db862212e4197848d05b612b43f384ba85b70cbc2468311097200a421b84bf05b6126c25380fd00e20dc426084ba886f0cbc2468311097205bc12684ba865f063423384b28623063412a84b282470a340df81c3011614ac09184a6831b063424d848d0b8a0dc41be8440831b06342438163065606ac25b843709720c44184832f01be1b6c25e432f897206340b1832b065e06f438784bf057e1d9c2394437890e06ac0c6832d06560a7c25e80df0e1e0d6214fc28301260a7a0c6c47b031a12f42db848d086e12e41288681093615be2b783c4886f10dc0ef804c8b6f063425e847b004e121c0ca806f0ac6126c2b8c3710adf0114228456380e612320c6c41f04be058c0ed818d065609ec3e54415882a1b0a28ec467091905de01c8176892f049c346445186fa1d82220c6750975106e1278411808a08cc18d8386881f149408b84de880b1a4c11a43e5805e1a9c11a43438f520d0c2ab80f50ac50ec62a881010b0d0e6e08684108693161c184856e868704341d84271822e0424313423f833e06642b74217806e1da2005c00b00c107c637382fe828f05fc14e41418692103c3c540f9828e050431380f90bfd051e32d85f301f6186a0a0c113020e176a042c0850282045c2fc4141810a125a090c77b028d021608a80ff083501960a0812100ca07c432140658c8a048428e8141000e093c04282590e4615c403286490fde06bc3d6845080cb048428e8141000e019430885b70516011404282e3049e01bc08b872f08820dc409983d1047e1b82090c21700ca1844042812104e2096c4008007031206bc3d687e08243019430881210e1a001a090c6430c8a092c10b857100ca18442db825702421922138c0d90e6101fe06c807e842f) (ReplayFast.packedGroup 6 0x1ebc14f40a3818e0614402400181460a3c000809f0abe18540cf81b70a1a05dc311825d001602a43f04177814600042af8615033e05dc0c641b5864a06d20e9c0ff0009073e0e4833d0879028e051859f03a606dc28381cf051e000404f800b0c0e08f60b585c48147074c00081cf036e08f4147809f0016028a13cc37908060c8a11ec1d30002073c11e802b04f20c943b783790806067c3894279851e027c36a82750076096406f827905ea025a13cc0c7012d061e05980a481470a3c0518325033e096411e80410fde0c3c0c38510847b0c940cf828f044f028c107c4570153083c0d74011802202a2109c0110d6d01e6008807881c300440704205802219ea0eac01104f1007e008801e83a7073c00081b7051e136c04f820480170974187818903a61e5c11e800b07ea084c0ea420584ba037c102804b012d081606f87e883a7097403041cf836e00040e981cf01be0a3c102850b0c26089c12482bf0002074c0db81cf040a184c192819f0c120c9c1bc83af0d6a074c0db8001039e0814309822704921f3a113c325033e0a2401587a6840b092c1a58205033e167c303841b0ee60d6a102c7e30ffe0c942cf41cf840a073c12480df051e089c15fc189013e2012113c1cf0496184c192828f0c3606940d7809f08ad073e14482270c36184c0d28325039e0ed2113c227064a01942cf81a50ffd089e01787e3044e069403242058512142c284824b005e069428381e9864a1e9a0e9c001036e136c147841303a5021e181808683a70a3c04f82d904ca11920dec1e903a501ee0eb84588003004403d80008103096c0af820508b1000611482bf037a00dc00082110356020215fc331037a000406f82bf0c2a188c30e862b033a0fec12483ff0c160d460c48804857f0cc40de800101be0afc309822f0c0e0d3e0c482ef84ca201215fc331037a0afc1a882ef000a0674145832505c20bdc09b808e85df0d4408382ee866308a42cf85a50b46092c2d4830d864a1c9c3cf41bd836e143411484ed0a22142c0a0c24b04ad0006008800100f70a1403c4001851e028403d81bd0c2a167c30c822505120124000861302820b4c0d586b101e6029c186874f0c0d00060a08619045e0004303422f840e156a0dec07b051e028411481bd0c460afc01b80df045e182c0d381890e2a1a2a117c19907fd06f600c8325057e0014169834f00920a2c0de838704960e6c11741bd83560014024822505160e1c12581bc861b00c434241bd8d0a00c4304407b845201ec19840f9849606f203dc0f9051e028403d815980220a0c33d407b802200dc06f82bf069e0564311861d033a0fec12483ff0c160624189830d0d1607bc33d801300f61dea1ffc3250612100419143fb864a0a2c14a83e1078e1e920acc32502b10f3e20483de82b3037c0de824905c20bdc0a281590f8e05ec36541598f9e056423943b386fa02941b0c1370de90d46024861b04961fda1a7c5a50b460a2412583250f710ce60e481d708dd03e606f880901f10cd6192819d041103e607c83318c2a167c30982db8496085207cc2bf01f2188c30e819d064a0b6c305830907fe0c8a16dc1a902c21c5a07cc005051e028416d80050ff603e4177c32500920a2416980df045e06f41248017802e0b9635187ce845f029c3a740018496012414482d303121af4181867506fe0df41e383df046608bc31d800105ca1d3a16fc3250f3e1c841ef42db8b42168c12582a0857f18ac31387fb0b51090e1a88192840b0af40eb41eb808e11420dbc1b703b3037c16141b7836e090c0ec81eb0ab2068c0f841eb804e071c0c182d903d50766027828f0146011c12782b50ab2181c30c82050c260afc18782590626118c0be831b03b10afe08b8360856b0c942444277851e116a121c1b70452090a139c0270ded090e121824f04e6184c12b859e8417082c0f5427384860c94023824f00ce0f841e380b5070e168a121c289049e189c30c832500521ec40f5879b0f6a183a113c19f05690816127816e836f08143058615044e157c1938379075e0c940db4227844e0944311822981be2022113c2050c1618540c18027064a0fec2d24205844e157c102862304a200a430a819f064a1f442d24227840a188c12880290c2a0c942d283fb0516082e0be87b70f35081630a83250782157c0cf804f051e028c020830f0fde096431581878476045c13a815386260bdc0c3845702a6112204dc09b087507f616983c282770124146813b00020ee20fcc0f702a3054429541f18f221f5436141e5842a16e20eec19d0c7107460d081f882ab093c34b414180320012087c2890c760b7c12140ef835e07f2043c0330f35005e0ee822080230b6c0438011002e09940504087802e09dc041401d805e0c52008c01d00220cec1138229076500760ed81bf04ee0bdc00b801d032605541e7408382aa0bda008c273053a005c00881590595006e35183128023005c13980110422083c10e8087013d005e105801d0036004400b814108560cec04180ef085a0b8c213814903e20792077c22704520afa041c14108560cec177842304e60044041801d040a08a407781d1066103be13b801b069e0d4c077810e85df0504215833b05dd07960f2843285df089c11482ef057d05061148431086a10cc19a8141085206fc1a78191084a0cc419c831b085d)))) (q (q (ReplayFast.packedGroup 6 0x1dfc018824b011e04b40d3806f002202440be41a783a207720bec07f02fa0c940248289036504b6047806f00620044124812d01a7034c3bc4165836e0232047c16500de00c4008808f0492069c04980910351069e0378031002209240488689032a19a419284c5067e0a0c1b1812703ae03cc1d681a70b2216540e4845c82cb00c40378011011e05940498091049206a601f805e82cb00c40378011011e0924144804902c9069e169820882cb19a40488689032a0c0c1928468811f00c412484c50cd20cfc141806f002204f40b28093011d05960ac80310492093c0b281a708fa20220d3c1190669059616984791011043e037879d002100c603780110f3a00d401840bb85820eaa040c70107bd00c6037801102ca00c40488689035201ec040863702ca00c40488689035201ec04087f90b6902060b28031012212bc093808102c6069a040c16500620244257812700f602043fc85c68103058c040403182ca01ec01885f10a0a09cc1e085e6806301ec0b28283027a00c408782b50c6e05840d481e4806304f4018827302ed00c601880a705121494296832501fe072414a83e107161fc405d41e5848607520b2c16500f617343fc864e836f0ef4101418583920cf4227407b80f605940378011030a06dc053810107820b4c14487b30a3e011c3a785b8836f0f042f54185830a0f043fc8596830b0a240db83e1030906de1cb87c2834f0204032418f85fa000203dc16500f607940bbc093101104f60938418816f1d0438240818392020203dc06f002205943fc80b7027a02442cb8283092e164403d8594827b164413984ea816f1fe4037801102ca02dc0bb8091092e04f414186d504ba0c2c26281d708b2072424e808e82ef05dc09ec03f0506126409e82590652023c26241778506096426282bd04e611dc04740b7851205dc2d78031012200dc08080a705a61dfc19285c1052a07241f083eb07160bac05b82af019610820bbc1770b5d0616192829482ef09cc278407b8daa09740e4830b00f50596037801102ee059410a87b3031d05de0b2818502ee16d20c2c2df045e18da0b2c289044a00cc05a82b30cb20c940b282070b250596159806d05a60594080831905f5043e29287f909ed030617c821e810f092c1278532802300540088097010e1fd40054087812e0004043801500220bf414480c10cf20c742b940c181820f7c1be80a5026e0a241aa810f04961bd42a8410f851e027c17e826508c1025e00a8011012e000404381850002021c14f83df0812025e000808705fa00540088289012e0a7c18e84de812f000400a801107c60db43c084d6810f00540088001010e13a404b83df051e027c2bc800b064a1e7c2c340978a960df42958557051e027c005831e810f0054008810f0a96000402480968023021c00081a7036e06243c980490f7a00f4174867506fa0f7c33c85eb02c21b2c00887c6836f0a3c22d83cf05fa0a2414f8679063a147a0d3c1a70f2609da0d3c001010e06dc12582fd051216e40d3831c83b3093c12584f0836f021c000828907ae1fcc0d3c5b907c20e5c144854f0f8617043b98596810f021c1e080df042a0924125824f0a66193c0c48325007a19d406e83850e860ebc0d381d8810f0f04043824b0b99021e0db80870b9907663c6865a810f06242df8325010d06de2e6818f851213dc2df8029064a082a0a7c2e105e503063f98544810f0a2404386bc812f0f8c1b686ee802b076400a407985821c4201ac28500f1005e0d58216802b000400b8035029e06dc11f800106860964147809f06620bf406f818500760afc060836103ee00540c78011012d0d860d781d10f1d061617e8289030a137a1a1c28f063f0a1c102423f851e027c00082fd068604bc22241b785d215920a7c017051e027c2bc823f064a083a087c5f70af1019e1e78066815308442224015802a064a01ac017006a14fc144854100020bf4192831d03320f841f586ab021a0c7a01ac54b002f005c0db80a8802f000400b803506c2043c1b3801900ca044c17e82e10cea0e0c17b83a1029d0d9e000803500921ef42f5436180020ba617e82bf851206161e7831c802b037400a4035830a0afc2dc830900690afe3f985ae830b0a242a781850ffa0afc00c85c0857f06143fe82fd05120c741f083eb021a0ba42cb418585fa0a2418e82890a9e06142c880190b5906161b383e0821f012417e824b021d005e0548001030a037c00b828304ba1b54155c4c50616023a063c6d50616037c07080c6836f0a0c36a830b04ba131414180df011f075407082aa802f005c31b822f0c9d005e1448325036e06643fe80170032023a00bc0df04ca005a047c5ff0272023a0dbc32501f218f20c2c5b5045205dc2e640a9800206140db80a906620afc0ac80490f7a0a241b084fd0a9e13ea1b0c28f06b706ac23f42bf8002147c02487bd09fe0a2415f4331879e0a7a054c001036e0614054822909e10afe2a780190a4d06de0c28001057e06da16cc2f70eb60bca15fc28f01420afc29982830d1a1a240d58131840a04c215fc78106d20db41be83e30a5602942fb83610be106de0c2800101be13dc3c0836d07c617dc404864e830b00043f98185045e05da0c2c24b0a3618dc20e85b482ef1ff42df407d801a01f201ac24b0cf200d435740c78cfa0752054c24f008e) (q (ReplayFast.packedGroup 6 0x1e2040c011051202042dc8011001e06243ed8316816f127c08e40a987b20acc2df4081864a067c1da407180420002031c773024500860c4803904ca036410c87428023004403880210292037c0078031051e018c054818900f3027c177406380c6014c00840638062150419280210292037c0078031051e027c3d1834f09ad00460108149002100860188021016e018c03c85730496014a03cc02100c60c94040879f07be0df4052813704960f4403c87048103018c01080bb049e02042fb40bb800202dc018848f012e138a031c0310a82018c12782890bee0f7c1e8865d05820f8c1b683e1078e02dc01880ba816f01c4010c0e50042093c10a4021804203940008031016e024c04b84de816f00c400080eb016e092c2478096816f03ac132800101b20c9405b40eb864a0124018828f0d2e0e1a05bc289052a0f7c1e880b68043003c0728031061e096401087c509d100860078259061e00c401087c509bd0086192800f03720af415b82af04b20c3c018867506fe00843e2847506221382072c00f0062018c1278541090a152c2fb830d064a0f842a281b9055e039409f80210a85018e000800f00620a242a084d70072062406c826500c6010c19280e30a8a092c3cf83df07a21d0412040e384ca0624187831281771c742a240a9851e0552038c7ef001d014e36483ab026e0b0434c80a4802b038c052400f801e005402980310aca092c0188681040e1502029c053001e005416d85aa80cf070c1b84053801e092c1a5401580ce014c007824b006214fc00a841d09b90056192801504960a2406c82650dfe159a033c7fd001d014e144800f049600bc03d402782120002010c6ab07d61b1408c8452801f0084013800f00a6019c31885c506e20f44038851f04ca024c1d586c90f9e062c3ad40718512093c05d865c80cf00c414785af00ce065c1328071013e1d7c3f040718b5e065c033803101b209942d78357059606bc2e082bb064a0ce2029c021001e16e400780270042014c144807080370c0c00d40718b9a16bc0cb8325093e099437e811d0001014e02985b880cf13c40e385ae80a7017c2784021804e003c02980ef0c4200c40108001075213ba010c09304b20a0415c8239004208dc18583030e061aa4079812b00e21cec1bc840302ae04b2029c027001e019c2df8053023e0004018828f05fa04442d5809f01520d82029c2590b5600b42e2837106ea0f441b6805309dd019e018828f033e0c9403380eb013e083a075c03102b608740d7848680cf0c940cf8031051e089c192819f00620a3c04e879d01d6048c224405f8512093c011807a804f003c01885450062150412c80150062009c13984d7090a0472013c0310a7d003e033800f00be188401386310b8a0b54061c37106fa061a013c06700be003c1448031004e1dbc205837080cf017c0078015006218842b4857303320c9406c826506ae06bc2bd82cb05760ce2013c6210fc9003e02f800f00ce030c28f8631004e15fc18a40c3846e0964181830b05020ae411c802101260a3c018809d018617140d18379080604b400083b9074e081427d412d8e061aa409581af05220c8a061c0930092144c173824f0e061cec1b280c30001019e077804905120c94033812d0a2903be14082b9046e096418182390042067c19282790edd003e018805f002a05cc049857305020ae411b8259068e0c2c11c8703001e1aa4095835301dd05ce01882ad0ad209cc271412d881a0c9a055c0b3076d017e09680ab00be05cc11e863082e7024c12e8289023a102c00083710d6504b609680aa82b7097408e412d833e0c9411686748157017c0188015015615cc08fc25d0126047606c8778821f091c1c040ab802a017c192804900620a240558199045a19da055c48b012f03643a9821e80bf0124144805f012e02ac0878513081a1712087c05f012e02ac07980490512067c206807481d7115c10681ae81570a3c018809d002a137c192821d09be13740cc873c812f03cc04b872f03d60dc204bc031002a1e74108813280bf0a3c018809d00be025c0088001051e00c404e81090156149417e8444815704241928448812f0a3c018809d012e03ac289840f034602aa075c28f006202743ce819f024602ae21d821d035d025e1478031013a13a426f8325012e047c26c81010891025e26e812d09c1017e144824f00be052400884430526008c03d81a30c6d017e000805f011f0874000407b833e07a202fc24f00620a2402f807b04e615e4096806480f700c43fc856480bf1cec361802306e6056a018c035006201ec02f806f00221ecc12486c7010d01ee037801100f61ecc02f407f85821b8203dc06f012e01ec03f805f0512093c125810f09fe076405382d3020201243a7407b80be01ec08e86cf0de607ec13a80eb02c200f4026801f0156119c0bd817303c101fe02f86c7049200c202fc08f00fe00c4125824900de004412785330122133401b805e80ff01bc008813d006209240378011011e19a40be8091098a0cfc0eb81a7082201fc0d4804b0316072426341a9812211741928176834f12d4404417d811e00c41278483050609241558668825b04640e7408f825a023c03780310022092c12481d9012200dc24f805e825b01bc0188011049204b401b809102fa024c02f417d80de00440968091006e) (ReplayFast.packedGroup 6 0x31a032c28b003e019407c4097851e007c03c800080e70b5c007855280430c940cf802080cb0a3c00f8079000215d42a7857c80431e1c1b983e105fa0a5c134826b003e00ec3c381110531007e00f8021018a007c04b8073001e00840cf80d100ca01d2068c0f3022e1c6429b40738042003c2728021001e1204404405f827a0d6a010c05f05aa01cc376802080e700d402fc073001e017c01084910b160964069801f012e003c2a3828b008a0c942af87bd0a9e1e0c2a9857d07c61dcc1b686d90ad5017e00f800f01a21724331804500be007c00784c9012e0c94071838680bf007c2e4828b012e0a3c03387bd0a9e017a068c03f010f01344044073803e025c0cf802300e601961bc83af003e06d404b4021803e025c00785830e520dc41be84070b91007e00f803501a20354007801f00ca13940c6837106fa008200fc065003e003c29b401f81aa0c94068801f04960384043828b00ca00042a782d70a020064294401f810e03fc01e80d101aa0a2c192829507c20e5c007828f01c2028403286f302c21cb40f980f3070e010c001801f01ae03a428040ff81aa187c00780650a2d0386032800f0a6e0384032800f0902038e12480d281c3034406a83250e95021e06a8087001e019429b800f00ca1394068828b005e063c1bd408781aa003c192806509ca0874043852881a3019400784f280cb01940688251008a1fda068c0d101c20192068c0e3001e094406885d081c7019407180e18052094401a8325001e03842a340fb850a0752071c00f01c617441478065001e0c940148251023a0acc32c85c3024e06b43ce817f072a1662071c065001e151c192802904a20386335807a81ab038c032c0d5006a03541ab8065012e00a43648137001e15d42dd8115008a038206ac141012e094400785bb0ade02d2068c4410001025e07180d501a2130c04b40d1801e16ec04b87ef001e15d400786330ae2034204bc09702810316007852e80af029c07f81c900ad025e071809702ee035204bc097001e16ec2ba8045004603ec2f6840d018903ee170879d00020444059877c815f04e40fe4031814e00cc16980fb00620734057814b0d29054e18480bd02860f3413786d282871b4405e4141801e194a091c00f0b15030606a864c812f0a243a64091801e198a042c00f0ad501e603c8091024601e603c8093012d01e60608079010a003c248815a810b030403c83250109036616982ea810b18840cf821d0109008601086c880f3030400780790922025a03cc0c1001e036403c8663099204be09f86c880f304bc1ab8078825f067c01780c1064a03640a485c306f60bfc1fb83930e720abc1f2830306661e642388189035d03661718078810b1e74042868700e901e606c807881c30a2c1db40c1818204bc048c091092e0a0c387803704b60382097c0c102470364387807984ca1ce419d8078818304bc3ce80c10d9204dc09f84d101261284249819f024604b2060c4d5018104be10e82e3025e096c01d80e102fe04fc195832d06b104fe0a1821e81c303843478238825f0874171828701c20304171832b06b104b60ba80748257003c2ba411f83da113208ec4f30f6216c208dc0130d39041e0d781bd0fa501360ef804d0425017e02f86568207003c2c140f9801e18842c540ef809a007a075c1c90c81018e031813481cb042c23640e3801e148206ac00f0c95021e0cd86870ec501e616582a90e1101c606a875280d300cc0344067800218a2031c773025d004600381030022163202fc0190bf500c60e683ef0e91008609b87568023041c2aa400f801e01c43f780110042003c018816b03e21cbc031807c80630044010805f0b7e008412782890022019c32f402180e201e4010800f0e0e021c008802b00621494054c16b0edd021e0188011010305ac32f4031801e01c403c8707004213dc01084ef0022045c03c824900e200840078031051e067c1928041061e08ec13a809d02a501e610a802100f20dcc1f08751064a13ba03ec1a5033e019203cc0110d420084008819f09dd01c6008807100f2017c03e86c3034a0cba03ec079049e0a240334079804201e428f808100fa0e640084081833e004203ec02109e201e6008807904961ffc07280f880f300441258021051200bc040407180420044038808700f201f40b8801080f30044043811700f1021e01080a90a66021c008802f00420a2403d8524815301c401081410a3e0044047c117017501e6008824f0512023a038c021002201c403e8011022e00441448079049e023e033872e80f301c401084f080e301c40088289049600bc03c807b00ca046c2df408180f613ba03cc011005e092c144807b015101c6008802100e201e403ec64f00be14ca03cc07100220a2403c824f0886023a03cc02100220a2428f83250cfe023a038c0110512092c017807b02de16fa013c2810409008601080e3001d0086008800f00f201c4040802100f200440078289033e009c0c4802b022e048c08a86a100f60dc4124837d014a04dc3b9865b01b201f438540e58636081c23d4021810201e4008800f01ca127c08a80210b81039603c80270021020603c8011001e0a24125802f00f601c60498115021201c40324079810201e205dc19f016f05ac03a4081802200ac1f340798102092c12480b7001e0624018828f01be))) (q (q (ReplayFast.packedGroup 6 0x26200ec001003a00a4022804f00a60154159802f00d602d41e586830f3a036408e406b8566088c03582490f3a047405382d302020bac0a183e907da03fc1ae838d007a057405c80cb05920b1405680ee80ab01f4126802900aa065c0b480c50cea0dfc1c083c706da0dba02ac2d502520d141fc405381f609340298257031d014e1268052803b013c02a801d05c60acc01780670d4a0e24124811d05ba053c162834d02da0b2a00ec01d00fb00d407c401d803a00d40aa40558346007407d402f849a095a00ec24d003a1f72015c48d003b10241b4400f85da0bac0cd82d1059e0f6a001c5f10ca60934204834b06e218dc3b9807c80030004001852f001e138c01580a90a3d003e371817680070004007806f005e01543b7819f06e20df400e80a50eda14dc0b78249053a1ba413a8003013100760cf801d02050156000852100aa003c000876d00de103c040c40901e1015600080de801f003c371800f0002015426d80778dd2107c02ec275010501560a48054801f088c000806b034e040c146800f01c200d4071879d02460b4c080805d0de607cc0c0873280bb000400780e1006a038c06a80d300970874003400f8002040c024828d0292028401a80e30fd6048c1708019000e034c06a82f70de6039c39640018002017403b800f00961c343118613011e189a03bc76d00950176000800f00961c3436d855c801f017402582610eda01dc264800e80ef05243b6827101760204327405d80961db413086db0b0616042c3828d0fd615440e480bd029d012e0ba80c10096024c01580a88097056c13280370109003e16e80dd069a0b2a000c00f0002012c02e82610e1a1db4315811705660d0403b83030f8a182a02ec70d0eda0174052c16b0319017604086188097000400781090d661db413083770742107c13a82dd05ee0d3409b86f0801f000400780790096055408b82b302de0d0403b824906061f14063404b8212012c07c82b302de0d0403b824906061f1407f404b82d61aca007c00100de01e404f804b001e12c4033818d06e20df4052813705aa0bd41e9404b8d660dc41be8675035a0b0a000c0010db609841528261053a0344025827500ba102424882dd017e03ae1a686de80bb1c341e281cd06060b7403883a5069a017436f40d18096162c24a82610066034420483c5046a0abc3d540d186061f141a4404b84fa06f2000c107038e01e40688001018e055418480d30566073400383cb0d06006406c80048003034400080f901fe0c24069803101d50006068828d0092012c003800101a61fac09e82e1029e061c05ec2c1021d0006003810b03a200040b2404b80920a3401981ab0032012c15987eb027a081c05e404b80920a3409380a701ea04e41ee81e306fe05741cb8447032500de01b81890d161b2c02587c6838f00d4083c07901f6068c1468049020e063c14387eb038d041e1328079013e02440e980a303320d5c083800683a706d41a741d1832e066406241cf8216074a001c79d05ee0724280813700061a7a0ddc1bb087d07263e48146838f08140d041c380460ee20dec263053903ae00380190239036608080d880d30acc034407d80fa1b0a072c125000e0cf40724001800203aa008c001002106de00083f2800f000400341b58002124a0d9c00109a506b600084d08353000426741a78002139a0d1c0010ac106860008554833700041804197800219520c7c0010b1905f600084d482ef00042984175800219820b9c0010cc905c6000862482c300042e5415b8002132a0abc0010c2d0556000862c829700042fe41418002166a09ec0010bc904ae00084aa824f000430241238002140a08ec0010c01045600085ee8207000429a40ff800218fa07dc0010b1103e6000866681d3000432840e3800214e2070c0010a1d037e000852281af000431a40d580021462063c0010c1903160008640814700042b6409380021612048c0010aed01ee00085a680e700042d940658002174a030c0010941010e00085ce8073000427a40218002152200fc0010b79003e00080790c2d0006049832500e600840c6837908060a3c032806f013e067c00780df003e0004132803906a216c201cc30906450086000800f00421722000c0730516024c0638001005e063403d837106fa092400f806f051e01e404f806100861d82000c0730126031c192819f05160a3c00f807900021bf4048803900de027c06f802b00f6092405186c8812701cc062801f031201bc1478079013e024c17740c581260312069c1a1056604640a9407381a601ca062c01f04ca0312069c01f018e03460c480710f8e1b2a063c01f051e099403c80df018b0084042c07105c901ce147801f00f200040428021050e048c095800f064a151c102807280630acc018409180420242042c2d501f602141478065013e037c1a7801e812f15040ce8542810b0a3c0328097013e0d5c00781af018a02142be830903921154158844e818b0cdc3a340978042040a032c01f051e01e2010c097051e007c03c8001018a008400780650c421742062c00f00ca16ea04bc28f003e01e4114800f0a8e0196032828f003e01e4037809f051e007c03c80df00e20f4a032c0c500ca07fc04b800f051e007c03c809f0aea03e419282fd00e607dc23581bb08bd01960078065018b007c141828f00f2) (ReplayFast.packedGroup 6 0x7bc3e687ce8027018400980ed00d20122009c061026e053406586df00e20abc0a9803102360482006c27f0086000400b809904ea0efc10081f305e605fc16c80c90242062c00680130d15006613d827d04fe00bc01f811704f60064020827f0005006613f8149013209ec13f803f0072067c03a83770d060de4201827d005e0064026829b0dbe01c415782eb04de006c1904019803209ec13f803f04fa00bc13a82f7008204440658137073e053200cc27b009a09d41d880da8013013c005801d00de013c035802d007a058c005801d019a0024092801901ca1a440b64009809e01ac0168045007a002400383090066002c00e82f1055e10141dd4009814e01b4005801d019a00cc11182a3071e0f2c010824d008e08cc004816700ad00f601b800b003a0334019822300e61e1401e807b000e01140e7806d014e00841268047091a0dac1c583bd078e0d7c21b815d038a1bac0198201032a0a9c0bc407b807a002c050867280e7002c00e806f803e1f9c010406b809e019e00580210d360072032c00b00390006000809680c3000429e40558002152a027c00102c10136000849e8093000429d404580020502021c0010a85010600085a2807f00042a2403b800201ea01cc0010b7100de00080728063000429f402f80021732016c00100c9009e00084a2804b000403040218002010a00fc0010041005e0008484801f000400f400b800201e403d800f00420094013801700ca00b41e081610f6e0004018800a805b0004012800f0042099403088090f9d005e0008027001e005c01040278002018401382c300c9009e0008007001e0084030802702be0584069803700e5009e000800f00420b8c012826500c20b7418988090395003e000806100de003c17780258002062c030807103c100760008038802b00041598160801f027c007809c800b01040024011822e0f52005c0190281001618786e480030004129800b002a00040028079004a001c0d2801d00de04cc008802b013a009a015c25900f20104187823b04ea01341d8817b0625005600a8001007e001403c8086802b0244002800100f20274156800b002a028c0cc81b7004a04cc013c1af0875009610e8004802b002c0d0818f05a600040da80fb0082200c0db817f014e04dc00a400b8f3a0016017800b00ce00940058157000a03840b587288017009401580270016001408e810302721c7c1b8837d0eb100ae01280270016001408a813901ee0112013c28d001600140128027033e07e420a8122804f04540e180de8017002c033800b05c20014012802701d2067c3c3837106fa0bdc09b87590205009e005807d0001002e1708005004a002c0ab80e101861ca2005c025001604441708027033e013a013c0250016044414682e1000a015406f400b801600140128001055a038c01d87288017009c0cb4005804a0004310800b000a019c07c80af0239001600580010c420094015815502ae00140cf8105016d00ae00580010c420094015813b00920452015c197024e01ac0cf815080170094037809f001606b4015400b85c20004012806f013e00b400580c701861712016c081004a00b4024c19f02d61e1a016c083010200940888049051a0b8406b802d0155020e012806f013e002c000408180021884012806f013e03e400580c50b8a00ee1d98370804b0094017c25300010096000802f0002009401d81ad101100ee07d8025804a0204000803b007e022a01dc049051a0214012c00102b203ec00081590076069c0488049051a0b84050808105c6043401280cd01061dcc051818300a20da41be80b30e55020e09a86d7087100ee000803b035a202407d403b8106000401d80810112022e024828d01161fac095408b900e0002044c049051a020c042c0810fd60682041c08302b20002041c09f036a00ae170802b07a502060008253010100be258802e8103000400e818f02fa202203ec2ad01f101161e18269008901ae07980f70e32049a02ac0b303e9013e059812c808b07d40814027804e0002017c809034500761568000801f1c3403c4003883e09d4374870d03820bda000c001001e000c00e8025008a1db412f802f0cbe1dbc327401d81821ca41b8837d0cea05d2007c01d001e1b8c001815b006a05cc0ba804f03aa0814166814b014e040400a81370f7d013e0b982750f3a052c05382d30202013a007c003003a003c2c38093083e160c13a879d04aa154405382d3009f02cc00a401d8002000c027801d00a601140b880cd02e200d40b9810d02ea0a343f5814b05c20bdc09b86f9011500760008003009e014c049400f8eda024a001c00f00020074022876d04be000c02a802f0cbd015601480450ca61dbc017c37106fa0722001c76d014a00bc04080fd000500ae0a282f4801f000400e802b029200a402a81a9036603a43b783770d0601ac07c82b30682045c1838305001d01ae02a81ad025d015612680a5005e065c04682d506e60f1c1a286470eee0da4058848c8057000400e806f008a00ac03386b306e20df4337826d023a0c7c0228417011100ae3f380a502ad007600e8055012a0004022802b005e01ac08082d3014e0acc12f82eb07d20df43378789026e051a035c0950f3a154a015c25f0eda00a42c5824d081200ac1e280cb0461015600e8001009e014e374841f04fe)) (q (ReplayFast.packedGroup 4 0x4401d81110016027c00281ff0136112c0c881ba800f0044003804f00ce00ea003c0050016017a002c00d009e0014003800b05c60194007819d0022028400980370306047c0d782830261004e008800505c604d400683c1009d0036033801100750016032801100760014006804e800b001c008803b0226002c00780a1033a10ec34681af03ce07b4002401180ee012c00b8001002601e40d282e3013a00640158287002a07541668010803307fc01b81af0309005e01280171012013a00bc079003a004c10e80070456008412680470052005408c82a104ce011403f80ce8027006400080170025006600c800f002f1db400b4019802e1db403c801d0e520dd41e4836d06e20f4401180170032006c01080cb008e0b1c16582c10492091200dc079003a0084023848d00a2013c0c181b9006d00661578079003a0ae4027873f0041005e016841f004e04fc0bf4013806a00b2001c41f04fe004c00180528027094c19581db037e1b743868261053a004c3e586cd0441004e02d80590d71003634d80208013002401d4001803e097c0068061003e0a7413a82a50eea015400b82d90436010c0898000801b007c14e805d0549000613f827d026a09fc00080170132006414d827b04fa09d40068391073a0e8c1f8801305e605fc0c8875b0316) (ReplayFast.packedGroup 2 0x8253000200240028003000d0026000801100a5001e16e80dd01d500163b680018022002400082ad005900060058005000e00441718063000e0004008803b00ca0ff4007800b06f20ebc01b81830361002e0038001033e003a002c0070002)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15501 : (runProg 6 (evenMask 217) (s15501,get4 s15501 0) p15501).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1_H4_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z935 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1069 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1295 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1377 := (m.lowC 26 0 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [27, 24] (by decide))
  have Z1381 := (m.upC 26 1 [27, 10] (by decide))
  have Z1385 := (m.upC 26 1 [24, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [27, 24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1645 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1881 := (m.upC 36 0 [38, 4] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1890 := (m.upC 36 1 [37, 32] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2050 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 57 0 [56, 59, 49] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2980 := (m.upC 57 1 [56, 49, 41] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3747 := (m.bitC 45 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [24] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [24] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [24] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 29] [24] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [24] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [24] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 45] [24] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [24] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 45] [24] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 15] [24] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [24] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 29] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 39] [24] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 45] [24] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [24] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 23] [24] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 29] [24] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 39] [24] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 23] [24] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 34] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 23] [24] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 45] [24] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 29] [24] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 33] [24] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 34] [24] 1 0 (by decide))
  have Z6462 := (m.poolC false [23, 39] [24] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 45] [24] 1 0 (by decide))
  have Z6501 := (m.poolC false [29, 39] [24] 0 0 (by decide))
  have Z6502 := (m.poolC false [29, 39] [24] 1 0 (by decide))
  have Z6503 := (m.poolC false [29, 39] [58] 0 0 (by decide))
  have Z6510 := (m.poolC false [29, 45] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 45] [24] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 39] [24] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 39] [24] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 39] [58] 0 0 (by decide))
  have Z6606 := (m.poolC false [39, 45] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 45] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 45] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 29] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 45] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 45] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 45] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 45] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 29, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 29, 45] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 45] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 45] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 39, 45] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 45] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 45] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 45] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 45] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 45] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 29, 45] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 45] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 45] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 39, 45] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 12, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 12, 29] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 12, 39] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 12, 45] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 15, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 15, 45] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 45] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 45] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 29, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 29, 45] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 45] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 45] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 39, 45] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 29] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 45] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [12, 17, 39] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 45] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 23, 29] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 23, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 23, 45] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 29, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 29, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [12, 29, 39] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 29, 45] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 33, 45] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [12, 34, 45] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 39, 45] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 45] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 23, 45] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [15, 29, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [15, 29, 45] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 33, 45] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 34, 45] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 39, 45] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 23, 45] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 45] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 39, 45] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 29, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 29, 45] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 33, 45] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 34, 45] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 39, 45] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [29, 33, 45] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [29, 34, 39] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [29, 39, 45] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 45] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 39, 45] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 39, 45] [] 0 0 (by decide))
  intro h8 h10 h38 h47 h54 h55 h74 h85 h108 h111 h116 h119 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u103 := (R u119 (R u111 (R u101 Z1998 101) 111) 119)
  have u44 := (R u108 Z2223 108)
  have u112 := (R u128 (R u111 (R u108 Z2467 108) 111) 128)
  have u52 := (R u116 Z2647 116)
  have u117 := (R u119 (R u101 (R u85 Z2742 85) 101) 119)
  have u118 := (R u54 Z2753 54)
  have u120 := (R u128 (R u119 (R u116 Z2890 116) 119) 128)
  have u57 := Z2912
  have u121 := Z2913
  have u124 := (R u128 (R u116 (R u108 Z3095 108) 116) 128)
  have u127 := (R u128 (R u119 (R u111 Z3245 111) 119) 128)
  have u64 := (R u128 Z3264 128)
  have u126 := (R u128 (R (R (R (R Z3311 u112 112) u120 120) u124 124) u127 127) 128)
  have u96 := (R u128 (R (R (R (R Z3315 u112 112) u120 120) u124 124) u127 127) 128)
  have u69 := (R u101 (R u85 (R u65 Z239 65) 85) 101)
  have u32 := (R u96 Z1606 96)
  have u115 := (R (R (R u119 (R (R Z2853 u103 103) u117 117) 119) u120 120) u127 127)
  have u87 := (R (R (R u119 (R (R Z2856 u103 103) u117 117) 119) u120 120) u127 127)
  have u123 := (R u121 (R u115 (R u91 Z3040 91) 115) 121)
  have u62 := (R u126 Z3158 126)
  have u83 := (R u115 (R u91 (R u87 Z980 87) 91) 115)
  have u23 := (R u87 Z1148 87)
  have u88 := (R u119 (R u87 (R u85 Z1178 85) 87) 119)
  have u95 := (R u119 (R u87 (R u85 Z1189 85) 87) 119)
  have u71 := (R u119 (R u87 (R u85 Z1190 85) 87) 119)
  have u51 := (R u115 Z2594 115)
  have u113 := (R u119 (R u116 (R u115 Z2621 115) 116) 119)
  have u99 := (R u119 (R u116 (R u115 Z2626 115) 116) 119)
  have good : Claims4 f s15501 := ⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z1524 u32 32) u62 62),Z3813,(R Z7362 u99 99)⟩,⟨(R Z294 u69 69),(R u101 Z1936 101),(R Z5994 u99 99),(R Z294 u69 69)⟩,⟨(R u10 Z678 10),(R (R (R Z2460 u44 44) u47 47) u64 64),(R Z6770 u99 99),(R u10 Z678 10)⟩,⟨Z1000,Z3385,Z6986,Z1000⟩⟩,⟨⟨Z35,(R u96 (R (R Z1653 u88 88) u95 95) 96),Z3886,Z7438⟩,⟨(R (R Z404 u71 71) u88 88),(R (R Z2060 u103 103) u120 120),(R Z6138 u71 71),(R (R Z404 u71 71) u88 88)⟩,⟨Z701,(R (R u54 (R Z2778 u38 38) 54) u62 62),(R (R Z6820 u88 88) u99 99),Z701⟩,⟨(R u54 Z1113 54),Z3472,(R Z7071 u71 71),(R u54 Z1113 54)⟩⟩,⟨⟨(R u65 Z71 65),Z1787,(R Z4758 u8 8),Z7540⟩,⟨(R u91 Z548 91),Z2170,Z6501,(R u91 Z548 91)⟩,⟨(R u111 Z754 111),(R u121 Z2981 121),(R (R Z6889 u71 71) u88 88),(R u111 Z754 111)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z3613,(R Z7118 u71 71),(R u121 (R u91 Z1295 91) 121)⟩⟩,⟨⟨Z190,(R u108 Z1862 108),(R (R Z4861 u8 8) u112 112),(R Z7733 u99 99)⟩,⟨Z639,(R u111 (R u101 Z2317 101) 111),Z6720,Z639⟩,⟨(R u85 (R u65 Z862 65) 85),Z3322,Z6938,(R u85 (R u65 Z862 65) 85)⟩,⟨(R (R (R u91 (R Z1393 u83 83) 91) u95 95) u123 123),Z3690,Z7301,(R (R (R u91 (R Z1393 u83 83) 91) u95 95) u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z18 1),(R u96 Z1537 96),Z3840,Z7401⟩,⟨(R (R Z321 u8 8) u23 23),(R u37 Z1959 37),Z6042,(R (R Z321 u8 8) u23 23)⟩,⟨(R u10 Z682 10),(R u54 Z2560 54),Z6782,(R u10 Z682 10)⟩,⟨(R u116 Z1031 116),Z3412,(R Z7001 u99 99),(R u116 Z1031 116)⟩⟩,⟨⟨(R u1 Z39 1),(R u101 (R u65 Z1703 65) 101),(R Z4004 u8 8),(R Z7453 u99 99)⟩,⟨(R u65 Z443 65),(R u121 Z2093 121),Z6250,(R u65 Z443 65)⟩,⟨Z712,(R u121 Z2931 121),(R Z6830 u99 99),Z712⟩,⟨(R u85 Z1127 85),Z3495,(R Z7076 u71 71),(R u85 Z1127 85)⟩⟩,⟨⟨(R u1 Z101 1),Z1818,(R (R Z4764 u8 8) u120 120),(R Z7637 u88 88)⟩,⟨(R u91 Z557 91),(R (R (R u108 Z2274 108) u112 112) u124 124),(R Z6534 u99 99),(R u91 Z557 91)⟩,⟨Z777,(R (R (R Z3073 u44 44) u52 52) u64 64),(R Z6893 u71 71),Z777⟩,⟨(R u10 Z1324 10),Z3635,(R (R Z7128 u71 71) u99 99),(R u10 Z1324 10)⟩⟩,⟨⟨(R u37 (R u1 Z201 1) 37),(R u37 Z1879 37),(R (R (R Z4886 u8 8) u112 112) u124 124),(R u37 (R u1 Z201 1) 37)⟩,⟨Z650,(R (R Z2353 u38 38) u62 62),Z6725,Z650⟩,⟨Z892,Z3351,Z6949,Z892⟩,⟨(R u91 Z1422 91),Z3742,(R Z7332 u88 88),(R u91 Z1422 91)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u126 (R u96 Z1542 96) 126),Z3859,(R Z7423 u88 88)⟩,⟨Z390,Z2028,(R Z6066 u99 99),Z390⟩,⟨Z686,(R (R Z2592 u113 113) u118 118),Z6787,Z686⟩,⟨(R u87 (R u85 Z1070 85) 87),Z3418,(R Z7054 u71 71),(R u87 (R u85 Z1070 85) 87)⟩⟩,⟨⟨(R u10 (R u1 Z43 1) 10),(R Z1734 u38 38),(R (R Z4036 u8 8) u120 120),(R Z7502 u88 88)⟩,⟨(R u10 Z472 10),(R u10 Z2124 10),Z6318,(R u10 Z472 10)⟩,⟨(R Z720 u74 74),(R (R u121 (R Z2945 u113 113) 121) u123 123),Z6840,(R Z720 u74 74)⟩,⟨(R (R (R Z1222 u8 8) u23 23) u32 32),Z3564,(R (R Z7086 u71 71) u99 99),(R (R (R Z1222 u8 8) u23 23) u32 32)⟩⟩,⟨⟨(R Z162 u8 8),Z1831,(R Z4803 u8 8),(R (R Z7652 u88 88) u99 99)⟩,⟨Z596,(R u37 Z2284 37),(R Z6570 u99 99),Z596⟩,⟨Z805,(R u121 Z3150 121),Z6922,Z805⟩,⟨Z1348,Z3642,(R (R Z7139 u71 71) u99 99),Z1348⟩⟩,⟨⟨(R (R Z269 u8 8) u38 38),(R (R u37 Z1888 37) u38 38),(R (R Z5503 u120 120) u124 124),(R (R Z269 u8 8) u38 38)⟩,⟨(R Z670 u69 69),(R Z2377 u112 112),(R Z6738 u71 71),(R Z670 u69 69)⟩,⟨Z930,Z3372,(R Z6971 u88 88),Z930⟩,⟨(R u91 Z1428 91),Z3747,(R Z7337 u88 88),(R u91 Z1428 91)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 Z1644 96),Z3868,(R Z7428 u88 88)⟩,⟨(R (R Z400 u71 71) u88 88),(R (R Z2037 u8 8) u38 38),(R Z6114 u71 71),(R (R Z400 u71 71) u88 88)⟩,⟨(R u10 Z690 10),(R u54 Z2754 54),Z6798,(R u10 Z690 10)⟩,⟨(R u54 Z1108 54),Z3445,(R (R Z7059 u71 71) u99 99),(R u54 Z1108 54)⟩⟩,⟨⟨(R u65 Z64 65),Z1760,(R Z4733 u8 8),Z7512⟩,⟨(R u10 Z481 10),(R u108 Z2154 108),(R Z6454 u88 88),(R u10 Z481 10)⟩,⟨Z726,(R u126 (R u121 Z2977 121) 126),Z6857,Z726⟩,⟨(R u57 (R u27 Z1258 27) 57),Z3593,(R (R Z7108 u71 71) u88 88),(R u57 (R u27 Z1258 27) 57)⟩⟩,⟨⟨Z173,(R u116 (R u108 Z1858 108) 116),(R Z4828 u8 8),Z7689⟩,⟨(R u108 Z609 108),(R u101 Z2310 101),Z6715,(R u108 Z609 108)⟩,⟨(R u96 Z820 96),(R u126 (R Z3209 u118 118) 126),(R Z6934 u88 88),(R u96 Z820 96)⟩,⟨(R u27 Z1377 27),Z3663,Z7296,(R u27 Z1377 27)⟩⟩,⟨⟨Z287,(R (R (R u101 (R Z1904 u69 69) 101) u103 103) u117 117),Z5966,Z287⟩,⟨Z674,(R (R (R u111 (R Z2433 u103 103) 111) u112 112) u127 127),Z6764,Z674⟩,⟨Z934,Z3378,(R Z6976 u88 88),Z934⟩,⟨(R u85 Z1482 85),Z3762,Z7347,(R u85 Z1482 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R (R Z1526 u32 32) u62 62),Z3816,(R Z7364 u99 99)⟩,⟨(R Z295 u69 69),(R u101 Z1938 101),Z6006,(R Z295 u69 69)⟩,⟨Z679,Z2541,Z6771,Z679⟩,⟨Z1001,Z3386,(R Z6992 u99 99),Z1001⟩⟩,⟨⟨(R u1 Z36 1),(R u37 (R u1 Z1666 1) 37),(R Z3980 u8 8),(R Z7444 u99 99)⟩,⟨(R Z405 u88 88),(R (R (R Z2061 u103 103) u112 112) u120 120),(R Z6146 u71 71),(R Z405 u88 88)⟩,⟨Z705,(R (R u54 (R Z2779 u38 38) 54) u62 62),(R Z6821 u88 88),Z705⟩,⟨(R u54 Z1114 54),Z3473,(R Z7072 u71 71),(R u54 Z1114 54)⟩⟩,⟨⟨Z88,(R Z1788 u51 51),(R Z4759 u8 8),(R Z7633 u88 88)⟩,⟨(R u91 Z550 91),(R u111 (R u108 Z2197 108) 111),Z6502,(R u91 Z550 91)⟩,⟨(R u111 Z757 111),(R u121 Z2982 121),(R Z6890 u71 71),(R u111 Z757 111)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z3620,(R (R Z7119 u71 71) u99 99),(R u121 (R u91 Z1296 91) 121)⟩⟩,⟨⟨Z191,(R u116 Z1863 116),(R Z4862 u8 8),(R Z7735 u99 99)⟩,⟨Z640,Z2329,Z6721,Z640⟩,⟨Z883,Z3323,Z6940,Z883⟩,⟨Z1394,Z3691,(R Z7311 u99 99),Z1394⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u126 (R u96 Z1539 96) 126),Z3841,(R Z7402 u99 99)⟩,⟨(R Z322 u8 8),(R u37 Z1962 37),Z6046,(R Z322 u8 8)⟩,⟨(R u10 Z683 10),(R u116 Z2581 116),Z6783,(R u10 Z683 10)⟩,⟨(R u116 Z1035 116),Z3413,(R Z7003 u99 99),(R u116 Z1035 116)⟩⟩,⟨⟨(R u10 (R u1 Z40 1) 10),Z1712,(R Z4016 u8 8),(R Z7455 u99 99)⟩,⟨(R u65 Z450 65),(R u121 Z2096 121),Z6262,(R u65 Z450 65)⟩,⟨Z713,(R u121 Z2934 121),Z6831,Z713⟩,⟨(R u85 Z1129 85),Z3545,(R (R Z7083 u71 71) u88 88),(R u85 Z1129 85)⟩⟩,⟨⟨(R u65 Z116 65),Z1819,(R (R Z4767 u8 8) u127 127),(R (R Z7643 u88 88) u99 99)⟩,⟨Z565,(R (R (R u108 Z2275 108) u112 112) u124 124),Z6538,Z565⟩,⟨Z784,(R (R Z3076 u44 44) u52 52),(R Z6895 u71 71),Z784⟩,⟨(R u10 Z1327 10),Z3637,(R Z7129 u71 71),(R u10 Z1327 10)⟩⟩,⟨⟨(R u37 (R u1 Z207 1) 37),(R u37 Z1880 37),(R (R (R Z4888 u8 8) u112 112) u127 127),(R u37 (R u1 Z207 1) 37)⟩,⟨(R Z666 u69 69),(R (R Z2354 u38 38) u62 62),(R Z6732 u71 71),(R Z666 u69 69)⟩,⟨Z904,Z3352,(R Z6950 u99 99),Z904⟩,⟨(R u91 Z1423 91),Z3743,(R Z7333 u88 88),(R u91 Z1423 91)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u126 Z1544 126),Z3860,(R Z7424 u88 88)⟩,⟨Z392,(R (R Z2033 u8 8) u38 38),Z6070,Z392⟩,⟨Z687,(R (R (R u116 Z2699 116) u120 120) u124 124),(R Z6794 u88 88),Z687⟩,⟨(R (R u85 (R Z1093 u69 69) 85) u117 117),Z3437,(R (R Z7056 u71 71) u88 88),(R (R u85 (R Z1093 u69 69) 85) u117 117)⟩⟩,⟨⟨(R u10 (R u1 Z44 1) 10),(R Z1735 u38 38),(R (R Z4040 u8 8) u124 124),(R (R Z7503 u88 88) u99 99)⟩,⟨(R u10 Z475 10),(R u10 Z2135 10),(R Z6354 u88 88),(R u10 Z475 10)⟩,⟨(R Z722 u74 74),(R u57 Z2948 57),Z6842,(R Z722 u74 74)⟩,⟨(R (R Z1224 u8 8) u23 23),Z3575,(R Z7087 u71 71),(R (R Z1224 u8 8) u23 23)⟩⟩,⟨⟨(R Z163 u8 8),(R u108 Z1855 108),(R (R Z4806 u8 8) u112 112),(R (R Z7654 u88 88) u99 99)⟩,⟨(R u108 Z598 108),(R u37 Z2285 37),(R Z6571 u99 99),(R u108 Z598 108)⟩,⟨(R u96 Z806 96),(R u128 (R u126 Z3187 126) 128),(R Z6923 u99 99),(R u96 Z806 96)⟩,⟨(R Z1354 u74 74),Z3644,(R Z7146 u71 71),(R Z1354 u74 74)⟩⟩,⟨⟨(R (R Z270 u8 8) u38 38),(R u101 Z1890 101),Z5619,(R (R Z270 u8 8) u38 38)⟩,⟨Z671,(R (R (R u111 (R Z2429 u103 103) 111) u112 112) u127 127),(R (R Z6739 u71 71) u99 99),Z671⟩,⟨Z931,Z3373,(R Z6972 u88 88),Z931⟩,⟨Z1447,Z3749,Z7343,Z1447⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u128 (R u96 Z1645 96) 128),Z3875,Z7434⟩,⟨(R Z401 u71 71),Z2050,(R (R Z6122 u71 71) u88 88),(R Z401 u71 71)⟩,⟨Z691,(R u54 Z2766 54),Z6800,Z691⟩,⟨Z1109,Z3446,(R Z7060 u71 71),Z1109⟩⟩,⟨⟨(R u65 Z65 65),Z1761,(R Z4753 u8 8),Z7514⟩,⟨(R u10 Z484 10),(R u108 Z2155 108),(R (R Z6458 u88 88) u99 99),(R u10 Z484 10)⟩,⟨Z735,(R u126 (R u121 Z2978 121) 126),(R Z6885 u71 71),Z735⟩,⟨(R u57 (R u27 Z1267 27) 57),Z3596,(R (R (R Z7109 u71 71) u88 88) u99 99),(R u57 (R u27 Z1267 27) 57)⟩⟩,⟨⟨Z179,(R u108 Z1859 108),(R (R Z4831 u8 8) u112 112),Z7691⟩,⟨(R u108 Z610 108),(R u101 Z2311 101),Z6716,(R u108 Z610 108)⟩,⟨(R Z825 u112 112),(R (R Z3233 u55 55) u64 64),Z6935,(R Z825 u112 112)⟩,⟨(R u91 Z1378 91),Z3665,Z7297,(R u91 Z1378 91)⟩⟩,⟨⟨Z288,(R u101 Z1932 101),(R Z5982 u88 88),Z288⟩,⟨Z675,(R (R u111 (R Z2434 u103 103) 111) u127 127),(R Z6767 u88 88),Z675⟩,⟨Z935,Z3380,Z6982,Z935⟩,⟨(R u85 Z1493 85),Z3763,(R Z7353 u99 99),(R u85 Z1493 85)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R u126 (R u96 Z1530 96) 126),Z3823,Z7371⟩,⟨(R Z296 u69 69),(R u101 Z1940 101),(R Z6030 u71 71),(R Z296 u69 69)⟩,⟨Z680,(R u54 Z2547 54),Z6773,Z680⟩,⟨Z1029,Z3388,Z6993,Z1029⟩⟩,⟨⟨(R u10 (R u1 Z37 1) 10),(R u37 (R u1 Z1672 1) 37),(R Z3992 u8 8),Z7445⟩,⟨Z406,(R (R (R Z2062 u103 103) u112 112) u120 120),Z6234,Z406⟩,⟨Z706,(R u54 Z2875 54),(R Z6823 u88 88),Z706⟩,⟨(R u54 Z1115 54),Z3488,(R (R Z7073 u71 71) u99 99),(R u54 Z1115 54)⟩⟩,⟨⟨(R u1 Z89 1),(R Z1789 u51 51),(R (R Z4761 u8 8) u112 112),(R (R Z7634 u88 88) u99 99)⟩,⟨(R u91 Z554 91),(R u111 (R u108 Z2203 108) 111),Z6503,(R u91 Z554 91)⟩,⟨(R u111 Z763 111),(R u57 (R u27 Z3003 27) 57),(R Z6891 u71 71),(R u111 Z763 111)⟩,⟨Z1307,Z3632,(R Z7120 u71 71),Z1307⟩⟩,⟨⟨Z192,(R u116 (R u108 Z1864 108) 116),(R (R Z4864 u8 8) u120 120),Z7742⟩,⟨Z643,Z2342,(R Z6722 u99 99),Z643⟩,⟨Z885,Z3327,(R Z6947 u88 88),Z885⟩,⟨(R u27 Z1398 27),Z3696,Z7312,(R u27 Z1398 27)⟩⟩⟩,⟨⟨⟨(R u65 Z21 65),(R u96 Z1540 96),Z3854,Z7403⟩,⟨(R (R Z323 u8 8) u23 23),(R u37 Z1971 37),(R Z6054 u88 88),(R (R Z323 u8 8) u23 23)⟩,⟨(R u10 Z684 10),(R u116 Z2582 116),(R Z6784 u99 99),(R u10 Z684 10)⟩,⟨(R (R Z1036 u83 83) u88 88),Z3415,Z7010,(R (R Z1036 u83 83) u88 88)⟩⟩,⟨⟨(R u1 Z41 1),Z1726,(R (R Z4024 u8 8) u112 112),Z7462⟩,⟨(R Z455 u74 74),(R u121 Z2106 121),(R Z6302 u88 88),(R Z455 u74 74)⟩,⟨Z717,(R u121 Z2941 121),Z6833,Z717⟩,⟨Z1138,Z3546,(R Z7084 u71 71),Z1138⟩⟩,⟨⟨(R (R (R Z139 u71 71) u83 83) u99 99),Z1822,(R Z4784 u8 8),(R Z7644 u88 88)⟩,⟨(R u10 Z576 10),Z2276,Z6546,(R u10 Z576 10)⟩,⟨(R (R Z798 u8 8) u32 32),(R u57 Z3118 57),Z6917,(R (R Z798 u8 8) u32 32)⟩,⟨Z1329,Z3639,(R Z7131 u71 71),Z1329⟩⟩,⟨⟨(R u37 (R u1 Z212 1) 37),(R u37 Z1881 37),Z4908,(R u37 (R u1 Z212 1) 37)⟩,⟨(R Z668 u69 69),(R (R Z2355 u38 38) u62 62),(R Z6733 u71 71),(R Z668 u69 69)⟩,⟨Z906,Z3353,Z6951,Z906⟩,⟨(R u96 (R u91 Z1425 91) 96),Z3745,(R (R Z7334 u88 88) u99 99),(R u96 (R u91 Z1425 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R u27 Z1565 27),Z3861,(R (R Z7425 u88 88) u99 99)⟩,⟨Z394,(R (R Z2034 u8 8) u38 38),Z6078,Z394⟩,⟨(R u10 Z688 10),(R u54 (R u37 Z2706 37) 54),Z6796,(R u10 Z688 10)⟩,⟨Z1095,Z3441,(R Z7057 u71 71),Z1095⟩⟩,⟨⟨(R u1 Z45 1),(R Z1737 u38 38),(R (R Z4048 u8 8) u127 127),(R Z7504 u88 88)⟩,⟨(R u10 Z478 10),(R u108 Z2144 108),Z6378,(R u10 Z478 10)⟩,⟨(R Z723 u74 74),(R u57 Z2949 57),(R Z6848 u99 99),(R Z723 u74 74)⟩,⟨(R (R (R Z1225 u8 8) u23 23) u32 32),Z3578,(R Z7089 u71 71),(R (R (R Z1225 u8 8) u23 23) u32 32)⟩⟩,⟨⟨(R Z164 u8 8),(R u116 Z1856 116),(R Z4807 u8 8),(R Z7661 u88 88)⟩,⟨(R u108 Z600 108),(R u111 (R u101 Z2304 101) 111),Z6606,(R u108 Z600 108)⟩,⟨(R u96 Z811 96),(R u128 (R u126 Z3196 126) 128),Z6924,(R u96 Z811 96)⟩,⟨(R Z1356 u74 74),Z3645,Z7293,(R Z1356 u74 74)⟩⟩,⟨⟨(R (R Z271 u8 8) u38 38),(R u101 Z1891 101),Z5954,(R (R Z271 u8 8) u38 38)⟩,⟨(R u10 Z672 10),(R (R u111 (R Z2430 u103 103) 111) u112 112),(R Z6740 u71 71),(R u10 Z672 10)⟩,⟨Z932,Z3375,(R (R Z6973 u88 88) u99 99),Z932⟩,⟨(R Z1469 u21 21),Z3756,(R Z7344 u99 99),(R Z1469 u21 21)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u128 (R u96 Z1648 96) 128),Z3880,(R Z7435 u99 99)⟩,⟨(R (R Z402 u71 71) u88 88),(R (R (R Z2058 u103 103) u112 112) u120 120),(R Z6126 u71 71),(R (R Z402 u71 71) u88 88)⟩,⟨Z699,(R u54 (R Z2776 u38 38) 54),(R Z6818 u88 88),Z699⟩,⟨(R u54 Z1110 54),Z3447,(R Z7062 u71 71),(R u54 Z1110 54)⟩⟩,⟨⟨(R u65 Z67 65),Z1762,(R Z4755 u8 8),Z7525⟩,⟨(R u10 Z485 10),(R u108 Z2157 108),(R Z6462 u88 88),(R u10 Z485 10)⟩,⟨Z738,(R u126 (R u121 Z2979 121) 126),(R Z6886 u71 71),Z738⟩,⟨(R u121 (R u91 Z1284 91) 121),Z3599,(R (R Z7110 u71 71) u88 88),(R u121 (R u91 Z1284 91) 121)⟩⟩,⟨⟨Z184,(R u116 Z1860 116),(R (R Z4834 u8 8) u120 120),(R Z7697 u99 99)⟩,⟨(R u108 Z611 108),(R u111 (R u101 Z2313 101) 111),Z6717,(R u108 Z611 108)⟩,⟨Z830,Z3317,Z6936,Z830⟩,⟨(R u91 Z1381 91),Z3666,(R Z7298 u99 99),(R u91 Z1381 91)⟩⟩,⟨⟨Z289,(R u101 Z1933 101),Z5986,Z289⟩,⟨(R u10 Z676 10),Z2450,Z6768,(R u10 Z676 10)⟩,⟨Z989,Z3382,(R Z6983 u99 99),Z989⟩,⟨(R Z1496 u95 95),Z3810,Z7354,(R Z1496 u95 95)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z1532,Z3837,(R Z7399 u88 88)⟩,⟨(R Z298 u69 69),(R Z1957 u118 118),Z6038,(R Z298 u69 69)⟩,⟨Z681,(R u54 Z2558 54),(R Z6781 u88 88),Z681⟩,⟨(R u116 Z1030 116),Z3390,Z6995,(R u116 Z1030 116)⟩⟩,⟨⟨(R u1 Z38 1),(R u101 (R u65 Z1692 65) 101),(R Z4000 u8 8),Z7447⟩,⟨(R u10 (R u1 Z411 1) 10),Z2086,(R Z6246 u88 88),(R u10 (R u1 Z411 1) 10)⟩,⟨Z711,(R u57 Z2929 57),Z6829,Z711⟩,⟨(R u85 Z1126 85),Z3489,(R Z7074 u71 71),(R u85 Z1126 85)⟩⟩,⟨⟨(R u1 Z92 1),(R Z1791 u51 51),(R Z4762 u8 8),(R Z7635 u88 88)⟩,⟨(R u91 Z555 91),(R (R (R u108 Z2272 108) u112 112) u124 124),Z6510,(R u91 Z555 91)⟩,⟨(R (R Z771 u71 71) u95 95),(R u57 (R u27 Z3012 27) 57),(R (R Z6892 u71 71) u99 99),(R (R Z771 u71 71) u95 95)⟩,⟨(R u10 Z1321 10),Z3633,(R Z7122 u71 71),(R u10 Z1321 10)⟩⟩,⟨⟨Z193,(R u37 Z1878 37),(R (R Z4869 u8 8) u112 112),(R Z7770 u99 99)⟩,⟨Z647,(R Z2351 u38 38),Z6723,Z647⟩,⟨Z887,Z3337,Z6948,Z887⟩,⟨(R u96 (R u91 Z1421 91) 96),Z3697,Z7314,(R u96 (R u91 Z1421 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u126 (R u96 Z1541 96) 126),Z3858,Z7405⟩,⟨(R (R Z324 u8 8) u23 23),Z2011,Z6062,(R (R Z324 u8 8) u23 23)⟩,⟨Z685,(R u116 Z2583 116),Z6785,Z685⟩,⟨(R u87 (R u85 Z1069 85) 87),Z3417,(R Z7053 u71 71),(R u87 (R u85 Z1069 85) 87)⟩⟩,⟨⟨(R u1 Z42 1),(R Z1733 u38 38),(R Z4028 u8 8),(R Z7501 u88 88)⟩,⟨(R u10 Z471 10),Z2117,(R Z6314 u99 99),(R u10 Z471 10)⟩,⟨(R Z719 u74 74),(R u121 Z2944 121),(R Z6839 u99 99),(R Z719 u74 74)⟩,⟨(R (R Z1147 u88 88) u118 118),Z3550,(R Z7085 u71 71),(R (R Z1147 u88 88) u118 118)⟩⟩,⟨⟨Z141,Z1825,(R Z4800 u8 8),(R Z7646 u88 88)⟩,⟨(R Z590 u44 44),(R u37 Z2281 37),(R Z6569 u99 99),(R Z590 u44 44)⟩,⟨(R (R Z801 u8 8) u32 32),(R u126 (R u121 Z3138 121) 126),Z6921,(R (R Z801 u8 8) u32 32)⟩,⟨Z1344,Z3641,(R (R Z7137 u71 71) u99 99),Z1344⟩⟩,⟨⟨Z247,(R u37 Z1885 37),(R Z5439 u120 120),Z247⟩,⟨(R Z669 u69 69),(R u126 Z2374 126),(R (R Z6736 u71 71) u88 88),(R Z669 u69 69)⟩,⟨Z909,Z3359,Z6953,Z909⟩,⟨(R u96 (R u91 Z1426 91) 96),Z3746,(R Z7335 u88 88),(R u96 (R u91 Z1426 91) 96)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u27 Z1566 27),Z3866,(R Z7426 u88 88)⟩,⟨Z397,(R (R Z2035 u8 8) u38 38),(R Z6110 u71 71),Z397⟩,⟨(R u10 Z689 10),(R u54 (R u37 Z2708 37) 54),(R Z6797 u99 99),(R u10 Z689 10)⟩,⟨Z1107,Z3443,(R Z7058 u71 71),Z1107⟩⟩,⟨⟨(R u65 Z62 65),Z1759,(R Z4596 u112 112),(R Z7506 u88 88)⟩,⟨(R u10 Z480 10),(R u108 Z2145 108),(R Z6450 u88 88),(R u10 Z480 10)⟩,⟨Z724,(R u57 Z2950 57),(R Z6850 u99 99),Z724⟩,⟨(R (R Z1227 u8 8) u32 32),Z3579,(R (R Z7107 u71 71) u88 88),(R (R Z1227 u8 8) u32 32)⟩⟩,⟨⟨Z165,Z1857,(R (R Z4809 u8 8) u120 120),(R Z7688 u99 99)⟩,⟨Z608,(R u101 Z2307 101),(R Z6713 u71 71),Z608⟩,⟨Z814,(R u128 (R u126 Z3200 126) 128),Z6926,Z814⟩,⟨(R Z1358 u74 74),Z3661,(R Z7295 u88 88),(R Z1358 u74 74)⟩⟩,⟨⟨(R Z272 u38 38),(R u101 Z1898 101),(R Z5958 u71 71),(R Z272 u38 38)⟩,⟨Z673,(R (R (R u111 (R Z2432 u103 103) 111) u112 112) u127 127),(R Z6742 u71 71),Z673⟩,⟨Z933,Z3376,(R Z6974 u88 88),Z933⟩,⟨(R u85 Z1481 85),Z3760,Z7345,(R u85 Z1481 85)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u128 (R u96 Z1651 96) 128),Z3881,Z7436⟩,⟨(R (R Z403 u71 71) u88 88),(R (R Z2059 u103 103) u112 112),(R Z6130 u71 71),(R (R Z403 u71 71) u88 88)⟩,⟨Z700,(R (R u54 (R Z2777 u38 38) 54) u62 62),(R Z6819 u88 88),Z700⟩,⟨(R u54 Z1111 54),Z3470,(R (R Z7070 u71 71) u88 88),(R u54 Z1111 54)⟩⟩,⟨⟨(R u65 Z68 65),Z1763,(R Z4756 u8 8),(R Z7531 u99 99)⟩,⟨(R u91 Z544 91),(R Z2168 u74 74),(R Z6470 u88 88),(R u91 Z544 91)⟩,⟨Z751,(R u121 Z2980 121),(R Z6887 u71 71),Z751⟩,⟨(R u121 (R u91 Z1293 91) 121),Z3603,(R (R Z7112 u71 71) u88 88),(R u121 (R u91 Z1293 91) 121)⟩⟩,⟨⟨Z189,(R u116 (R u108 Z1861 108) 116),(R (R Z4842 u8 8) u112 112),Z7706⟩,⟨(R Z612 u74 74),(R u111 (R u101 Z2316 101) 111),(R Z6719 u88 88),(R Z612 u74 74)⟩,⟨(R u1 Z833 1),Z3319,(R Z6937 u99 99),(R u1 Z833 1)⟩,⟨(R u91 Z1385 91),Z3689,Z7299,(R u91 Z1385 91)⟩⟩,⟨⟨Z293,(R u101 Z1935 101),Z5990,Z293⟩,⟨(R u10 Z677 10),(R (R (R Z2458 u44 44) u47 47) u64 64),Z6769,(R u10 Z677 10)⟩,⟨Z990,Z3384,Z6984,Z990⟩,⟨Z1500,Z3811,Z7356,Z1500⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15501 ok15501)
