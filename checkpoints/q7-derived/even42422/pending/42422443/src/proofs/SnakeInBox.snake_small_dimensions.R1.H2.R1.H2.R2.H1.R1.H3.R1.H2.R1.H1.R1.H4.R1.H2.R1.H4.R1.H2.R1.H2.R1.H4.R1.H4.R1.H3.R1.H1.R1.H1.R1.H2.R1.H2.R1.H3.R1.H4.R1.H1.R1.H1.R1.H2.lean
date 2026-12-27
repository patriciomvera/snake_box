import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s28934 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211601) (lf 57349) (lf 57349)) (node (lf 6641602578041397330052) (lf 1134992877669023772) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 954875284410613892) (lf 8265096203806836424750) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 1007723) (lf 130855037943876) (lf 1007723) (lf 1007723))) (node (node (lf 6198790635083801870468) (lf 3416479) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 61026049777679) (lf 7895981166252251250712) (lf 61026049777679) (lf 61026049777679)) (node (lf 16040714383) (lf 1144050653250650184) (lf 16040714383) (lf 16040714383)) (node (lf 16980582645) (lf 8191291226307494019142) (lf 16980582645) (lf 16980582645))) (node (node (lf 5838675991) (lf 878307491057238046) (lf 5838675991) (lf 5838675991)) (node (lf 2023575) (lf 9371729701549977747484) (lf 2023575) (lf 2023575)) (node (lf 745499) (lf 15972810803) (lf 745499) (lf 745499)) (lf 70927023726655)) (node (node (lf 52229017165851) (lf 107215269199936) (lf 52229017165851) (lf 52229017165851)) (node (lf 103916399599773) (lf 8486276985408123666472) (lf 103916399599773) (lf 103916399599773)) (node (lf 15504023779) (lf 8781650052977196253192) (lf 15504023779) (lf 15504023779)) (lf 3490079))) (node (node (node (lf 1204359) (lf 3293533) (lf 1204359) (lf 1204359)) (node (lf 15503515811) (lf 1116987275252531244) (lf 15503515811) (lf 15503515811)) (node (lf 8486466157489704943750) (lf 1144013269854912564) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15906676909) (lf 15972958318) (lf 15906676909) (lf 15906676909))) (node (node (lf 113810124972175) (lf 107214061830190) (lf 113810124972175) (lf 113810124972175)) (node (lf 167130062766120) (lf 8265006119719660945432) (lf 167130062766120) (lf 167130062766120)) (node (lf 14295916691) (lf 9127223304) (lf 14295916691) (lf 14295916691)) (lf 2040055)) (node (node (lf 18143619768329) (lf 1008913530189774888) (lf 18143619768329) (lf 18143619768329)) (node (lf 16711622837) (lf 9298023790048298139676) (lf 16711622837) (lf 16711622837)) (node (lf 8389402653) (lf 891811143516471332) (lf 8389402653) (lf 8389402653)) (lf 70927023808609)) (node (node (lf 999886538786652302) (lf 139651063988296) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 9298010295745849426076) (lf 9371954888128416448552) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 13134568224772871192612) (lf 9932374036) (lf 13134568224772871192612) (lf 13134568224772871192612)) (lf 3244331))) (node (node (node (lf 13221568645) (lf 3457383) (lf 13221568645) (lf 13221568645)) (node (lf 12416524425) (lf 1135012668878323776) (lf 12416524425) (lf 12416524425)) (node (lf 1695939) (lf 9150620990736868098106) (lf 1695939) (lf 1695939)) (node (lf 140203773452463) (lf 7231970434992514236436) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 10403094675) (lf 878304192119652376) (lf 10403094675) (lf 10403094675)) (node (lf 93091568007182266614972436) (lf 8412426952121298173980) (lf 93091568007182266614972436) (lf 93091568007182266614972436)) (node (lf 16443416725) (lf 12013748250) (lf 16443416725) (lf 16443416725)) (lf 8523833435)) (node (node (lf 828746454143238280) (lf 1144021519279570988) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 855787295844221082) (lf 9298185919634883772444) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 105785658228184424664121374) (lf 130853897240686) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3178761)) (node (node (lf 87046201075363972919820312) (lf 1135030264486920288) (lf 87046201075363972919820312) (lf 87046201075363972919820312)) (node (lf 12819325087) (lf 9297996777246626889772) (lf 12819325087) (lf 12819325087)) (node (lf 1892455) (lf 122056126218266) (lf 1892455) (lf 1892455)) (lf 3424567))) (node (node (node (lf 10134610055) (lf 3391859) (lf 10134610055) (lf 10134610055)) (node (lf 130304812884133) (lf 1135032460087623780) (lf 130304812884133) (lf 130304812884133)) (node (lf 7449747535) (lf 9371954901322555981888) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 7305793448880598712356) (lf 2056419) (lf 2056419))) (node (node (lf 83418980840616371656237060) (lf 878300893853155356) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 516135) (lf 7822194192156302082076) (lf 516135) (lf 516135)) (node (lf 15101255833) (lf 16577495108) (lf 15101255833) (lf 15101255833)) (lf 8658067565)) (node (node (lf 8043618172539877081226) (lf 107214463893556) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 35738221977629) (lf 8265006123018195828766) (lf 35738221977629) (lf 35738221977629)) (node (lf 1843297) (lf 8781289765007005958152) (lf 1843297) (lf 1843297)) (lf 3293461)) (node (node (lf 55528894275619) (lf 810731505474502680) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953567416) (lf 8265105209906579554348) (lf 12953567416) (lf 12953567416)) (node (lf 1892521) (lf 114360215797796) (lf 1892521) (lf 1892521)) (lf 3195205)))) (node (node (node (node (lf 286727) (lf 3342673) (lf 286727) (lf 286727)) (node (lf 8412526040113556504708) (lf 810740301567524904) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 56630151028807) (lf 9371954891426951331886) (lf 56630151028807) (lf 56630151028807)) (node (lf 1126030764565946594) (lf 129755660517446) (lf 1126030764565946594) (lf 1126030764565946594))) (node (node (lf 756688309946753158) (lf 3539327) (lf 756688309946753158) (lf 756688309946753158)) (node (lf 130854635823270) (lf 9297933715856727310360) (lf 130854635823270) (lf 130854635823270)) (node (lf 1513262256791076936) (lf 9298167936022699835476) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16980549861) (lf 999913475076243536) (lf 16980549861) (lf 16980549861))) (node (node (lf 10671562903) (lf 1026927928028200990) (lf 10671562903) (lf 10671562903)) (node (lf 3825639465) (lf 837755297430192156) (lf 3825639465) (lf 3825639465)) (node (lf 6107586587) (lf 1048627) (lf 6107586587) (lf 6107586587)) (lf 115457101795695841518534718)) (node (node (lf 52228882915343) (lf 1026927930309902400) (lf 52228882915343) (lf 52228882915343)) (node (lf 139101174472885) (lf 6862999535715749363752) (lf 139101174472885) (lf 139101174472885)) (node (lf 15504007331) (lf 84671925010446) (lf 15504007331) (lf 15504007331)) (lf 3277089))) (node (node (node (lf 1335443) (lf 3277151) (lf 1335443) (lf 1335443)) (node (lf 1384489) (lf 864786795630952494) (lf 1384489) (lf 1384489)) (node (lf 44535120437257) (lf 9298276004821570879540) (lf 44535120437257) (lf 44535120437257)) (node (lf 9298226494919463764140) (lf 8781388847497343172622) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 7600842271574581174410) (lf 13087408200) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 483379) (lf 9150593950447406153752) (lf 483379) (lf 483379)) (node (lf 5704933445) (lf 891787497708085256) (lf 5704933445) (lf 5704933445)) (lf 2039929)) (node (node (lf 10330320810210796666888) (lf 1135014319756378152) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 12416524441) (lf 1134992876326420508) (lf 12416524441) (lf 12416524441)) (node (lf 1567320846489042972) (lf 891820490371940420) (lf 1567320846489042972) (lf 1567320846489042972)) (lf 70926889590849)) (node (node (lf 18144022470681) (lf 1035944475614822484) (lf 18144022470681) (lf 18144022470681)) (node (lf 4362592287) (lf 7084333445201925619756) (lf 4362592287) (lf 4362592287)) (node (lf 15369789637) (lf 108861583835156) (lf 15369789637) (lf 15369789637)) (lf 3211569))) (node (node (node (lf 882795696851320965) (lf 3244397) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 1342130966965370924) (lf 125353990062152) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 1925315) (lf 1026926274868215872) (lf 1925315) (lf 1925315)) (node (lf 1941713) (lf 999883785980084250) (lf 1941713) (lf 1941713))) (node (node (lf 7748434236364146507923) (lf 1008913529116033048) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 101716973625493) (lf 6862945485923151052828) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104422856248672278) (lf 1466400) (lf 12618104422856248672278) (lf 12618104422856248672278)) (lf 16980599003)) (node (node (lf 50031738740763) (lf 107214061240366) (lf 50031738740763) (lf 50031738740763)) (node (lf 1548349) (lf 6346436652957855711262) (lf 1548349) (lf 1548349)) (node (lf 140202833862815) (lf 9127067656) (lf 140202833862815) (lf 140202833862815)) (lf 3293449)) (node (node (lf 1335331) (lf 1135032463510175844) (lf 1335331) (lf 1335331)) (node (lf 17114325151) (lf 9298023798844391161900) (lf 17114325151) (lf 17114325151)) (node (lf 13208400242012120989734) (lf 11006148640) (lf 13208400242012120989734) (lf 13208400242012120989734)) (lf 3359035))) (node (node (node (lf 13356032135) (lf 3252619) (lf 13356032135) (lf 13356032135)) (node (lf 129754989961380) (lf 5829873772398985314328) (lf 129754989961380) (lf 129754989961380)) (node (lf 5302181903) (lf 9372062987713613070400) (lf 5302181903) (lf 5302181903)) (node (lf 9224480056518695862450) (lf 882795695508586532) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 117108525703317) (lf 85771235688476) (lf 117108525703317) (lf 117108525703317)) (node (lf 1564857) (lf 8486276978811053899804) (lf 1564857) (lf 1564857)) (node (lf 16711852185) (lf 16577511494) (lf 16711852185) (lf 16711852185)) (lf 8389566525)) (node (node (lf 1946378261) (lf 1116999922052169780) (lf 1946378261) (lf 1946378261)) (node (lf 33538661785629) (lf 9150593953745941037086) (lf 33538661785629) (lf 33538661785629)) (node (lf 70925010329681) (lf 999873890375434248) (lf 70925010329681) (lf 70925010329681)) (lf 3408153)) (node (node (lf 55528894341157) (lf 1134990678645768216) (lf 55528894341157) (lf 55528894341157)) (node (lf 581699) (lf 9150593961442522431532) (lf 581699) (lf 581699)) (node (lf 16711983273) (lf 11006902308) (lf 16711983273) (lf 16711983273)) (lf 3342661)))) (node (node (node (node (lf 548899) (lf 3424599) (lf 548899) (lf 548899)) (node (lf 6912548903) (lf 1116985076229275688) (lf 6912548903) (lf 6912548903)) (node (lf 98531217821735768226848834) (lf 837768491569725492) (lf 98531217821735768226848834) (lf 98531217821735768226848834)) (node (lf 1639378441399517284) (lf 129756331606096) (lf 1639378441399517284) (lf 1639378441399517284))) (node (node (lf 1171471) (lf 3342721) (lf 1171471) (lf 1171471)) (node (lf 3154485289) (lf 9297942723055982067736) (lf 3154485289) (lf 3154485289)) (node (lf 15101206733) (lf 9150621006130030886998) (lf 15101206733) (lf 15101206733)) (lf 16443547829)) (node (node (lf 14429642899) (lf 878296496611885096) (lf 14429642899) (lf 14429642899)) (node (lf 4362543129) (lf 8412553052910864777244) (lf 4362543129) (lf 4362543129)) (node (lf 14698569883) (lf 806234502782550030) (lf 14698569883) (lf 14698569883)) (lf 1148555360443678942)) (node (node (lf 87421577519247) (lf 1144021520621748288) (lf 87421577519247) (lf 87421577519247)) (node (lf 103915996946589) (lf 9298023796645367906344) (lf 103915996946589) (lf 103915996946589)) (node (lf 59930162520101) (lf 107761669537806) (lf 59930162520101) (lf 59930162520101)) (lf 3227941))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 3825541129) (lf 1035923581471342638) (lf 3825541129) (lf 3825541129)) (node (lf 876611) (lf 9371810782835944980538) (lf 876611) (lf 876611)) (node (lf 13503516619794991923246) (lf 936826796409225230) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 114358941237384) (lf 136352529252472) (lf 114358941237384) (lf 114358941237384)) (node (lf 1532083) (lf 9372062965723380514840) (lf 1532083) (lf 1532083)) (node (lf 5704818709) (lf 12013649934) (lf 5704818709) (lf 5704818709)) (lf 1693423836756623416)) (node (node (lf 10330428900450345582600) (lf 878304193461829676) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 1531963) (lf 9150539909450900865052) (lf 1531963) (lf 1531963)) (node (lf 69825498701911) (lf 1112503470458011718) (lf 69825498701911) (lf 69825498701911)) (lf 14167680481138641207360)) (node (node (lf 53328528793625) (lf 1008923977362178134) (lf 53328528793625) (lf 53328528793625)) (node (lf 8523341883) (lf 9150368781461153497132) (lf 8523341883) (lf 8523341883)) (node (lf 15906676933) (lf 130851816718356) (lf 15906676933) (lf 15906676933)) (lf 3375413))) (node (node (node (lf 1543626759) (lf 3162479) (lf 1543626759) (lf 1543626759)) (node (lf 368677) (lf 1008922874427998292) (lf 368677) (lf 368677)) (node (lf 8634058124478226382986) (lf 8265096213702441074752) (lf 8634058124478226382986) (lf 8634058124478226382986)) (node (lf 111830139851395718072385586) (lf 882808885621522464) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 29139004497941) (lf 1144021517937393688) (lf 29139004497941) (lf 29139004497941)) (node (lf 134702322458773) (lf 9150341751067296202780) (lf 134702322458773) (lf 134702322458773)) (node (lf 14967038151) (lf 12013830180) (lf 14967038151) (lf 14967038151)) (lf 17114816699)) (node (node (lf 10404369013426366930962) (lf 1026927929101942830) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 68723839311931) (lf 8264916051025648255006) (lf 68723839311931) (lf 68723839311931)) (node (lf 140202699579551) (lf 108860778528776) (lf 140202699579551) (lf 140202699579551)) (lf 3244303)) (node (node (lf 11208532131) (lf 1144040762276560998) (lf 11208532131) (lf 11208532131)) (node (lf 8657575997) (lf 1026915279751938092) (lf 8657575997) (lf 8657575997)) (node (lf 16040911015) (lf 13959299104) (lf 16040911015) (lf 16040911015)) (lf 3522875))) (node (node (node (lf 9740061028098481635332) (lf 3449251) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 385039) (lf 8264843990133075312664) (lf 385039) (lf 385039)) (node (lf 14027448519) (lf 1144031961552699464) (lf 14027448519) (lf 14027448519)) (node (lf 8121131093) (lf 8781587017975575740452) (lf 8121131093) (lf 8121131093))) (node (node (lf 117110136348821) (lf 1008913529384468508) (lf 117110136348821) (lf 117110136348821)) (node (lf 1564851) (lf 6862972507520915324956) (lf 1564851) (lf 1564851)) (node (lf 1117015867253227672) (lf 16577593424) (lf 1117015867253227672) (lf 1117015867253227672)) (lf 139104664527037)) (node (node (lf 4093878293) (lf 107214866546746) (lf 4093878293) (lf 4093878293)) (node (lf 95509714830349899516968988) (lf 9298275992726942973982) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 6510223393) (lf 7231970428395444469768) (lf 6510223393) (lf 6510223393)) (lf 3162395)) (node (node (lf 99517413499043) (lf 783712106733486108) (lf 99517413499043) (lf 99517413499043)) (node (lf 1859779) (lf 9372062976718496792620) (lf 1859779) (lf 1859779)) (node (lf 7449976939) (lf 122058407919676) (lf 7449976939) (lf 7449976939)) (lf 3342663)))) (node (node (node (node (lf 1204357) (lf 3178845) (lf 1204357) (lf 1204357)) (node (lf 11745435815) (lf 864785696119324716) (lf 11745435815) (lf 11745435815)) (node (lf 1035945575865442498) (lf 9297996781644673400884) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 1639378441399468076) (lf 130856782774366) (lf 1639378441399468076) (lf 1639378441399468076))) (node (node (lf 1216014783430770703) (lf 92368640958504) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 1369129474180087848) (lf 8412553050711841521688) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 5839167571) (lf 9372081019704308629600) (lf 5839167571) (lf 5839167571)) (lf 991351)) (node (node (lf 7895918115861830975622) (lf 878307491728326696) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120639513) (lf 9371783744745506291740) (lf 8120639513) (lf 8120639513)) (node (lf 8389353557) (lf 98415821193230) (lf 8389353557) (lf 8389353557)) (lf 9408965512754617893054)) (node (node (lf 122608365592731) (lf 125357412614216) (lf 122608365592731) (lf 122608365592731)) (node (lf 7084401006900703232156) (lf 8265096200508301541416) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 59930162274341) (lf 129751902421006) (lf 59930162274341) (lf 59930162274341)) (lf 3457321))) (node (node (node (lf 4630683653) (lf 3539301) (lf 4630683653) (lf 4630683653)) (node (lf 11342766217) (lf 105562780532800) (lf 11342766217) (lf 11342766217)) (node (lf 1679555) (lf 9150548933142830039098) (lf 1679555) (lf 1679555)) (node (lf 17114718439) (lf 7231817312605183361044) (lf 17114718439) (lf 17114718439))) (node (node (lf 13959831688) (lf 878294296514854936) (lf 13959831688) (lf 13959831688)) (node (lf 33538661720085) (lf 6862900449926877265948) (lf 33538661720085) (lf 33538661720085)) (node (lf 14295916741) (lf 12013699092) (lf 14295916741) (lf 14295916741)) (lf 8523849851)) (node (node (lf 101715094446217) (lf 1008913530458210348) (lf 101715094446217) (lf 101715094446217)) (node (lf 94905178124558541550665754) (lf 8412724189696705167388) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 69825364451359) (lf 1062963873282097232) (lf 69825364451359) (lf 69825364451359)) (lf 3326211)) (node (node (lf 53330676293661) (lf 1144031966183538774) (lf 53330676293661) (lf 53330676293661)) (node (lf 12953575599) (lf 810742495758942252) (lf 12953575599) (lf 12953575599)) (node (lf 15369543845) (lf 103364428267546) (lf 15369543845) (lf 15369543845)) (lf 3506485))) (node (node (node (lf 9597689991) (lf 3309935) (lf 9597689991) (lf 9597689991)) (node (lf 7315234853) (lf 1035951069262037088) (lf 7315234853) (lf 7315234853)) (node (lf 129756332400836) (lf 9298122889031309770816) (lf 129756332400836) (lf 129756332400836)) (node (lf 2007251) (lf 114357799878688) (lf 2007251) (lf 2007251))) (node (node (lf 83417800140907063963435012) (lf 774704907143184412) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 9002839869819446395028) (lf 6641602571436743295004) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101255893) (lf 16577429564) (lf 15101255893) (lf 15101255893)) (lf 2072701)) (node (node (lf 6862900449933387776138) (lf 1144009972192886830) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 33539064438813) (lf 8264979101420431556638) (lf 33539064438813) (lf 33539064438813)) (node (lf 9371954918371161194654) (lf 130851011411976) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3178773)) (node (node (lf 24741763391523) (lf 702645114417414168) (lf 24741763391523) (lf 24741763391523)) (node (lf 106115624304824) (lf 8265096202707324796972) (lf 106115624304824) (lf 106115624304824)) (node (lf 1892581) (lf 1048608) (lf 1892581) (lf 1892581)) (lf 3375425))) (node (node (node (lf 9740205152083657170948) (lf 3187075) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 4228243471) (lf 6862945483724127797272) (lf 4228243471) (lf 4228243471)) (node (lf 16040714439) (lf 1135032458745249864) (lf 16040714439) (lf 16040714439)) (node (lf 8389566517) (lf 882808889648119868) (lf 8389566517) (lf 8389566517))) (node (node (lf 7822230218758660702340) (lf 1135014318951071772) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1564823) (lf 8264925057125391384604) (lf 1564823) (lf 1564823)) (node (lf 1794139) (lf 15838576691) (lf 1794139) (lf 1794139)) (lf 139105000063164)) (node (node (lf 12617752730) (lf 1116994971498381370) (lf 12617752730) (lf 12617752730)) (node (lf 139101174472891) (lf 7822194198753371848744) (lf 139101174472891) (lf 139101174472891)) (node (lf 15101313232) (lf 891787501600555016) (lf 15101313232) (lf 15101313232)) (lf 3326235)) (node (node (lf 125906229469349) (lf 954848892573876252) (lf 125906229469349) (lf 125906229469349)) (node (lf 11953940559313576148996) (lf 9298023799943902789678) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 7449960547) (lf 108864805060676) (lf 7449960547) (lf 7449960547)) (lf 3260747))))) (node (node (node (node (node (lf 155653) (lf 3244369) (lf 155653) (lf 155653)) (node (lf 8412526040113757855906) (lf 1144000076923781148) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 1026932878448541828) (lf 9298113871936450363438) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 15906726115) (lf 13154385988) (lf 15906726115) (lf 15906726115))) (node (node (lf 684626317392527492) (lf 3359103) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 131403384938639) (lf 8264916047727113371672) (lf 131403384938639) (lf 131403384938639)) (node (lf 1712209) (lf 1144052852273938504) (lf 1712209) (lf 1712209)) (node (lf 16712114405) (lf 936857582734803014) (lf 16712114405) (lf 16712114405))) (node (node (lf 5838725143) (lf 954870333990141982) (lf 5838725143) (lf 5838725143)) (node (lf 9076653869361316282518) (lf 6862999529118679597084) (lf 9076653869361316282518) (lf 9076653869361316282518)) (node (lf 6376087635) (lf 15973376110) (lf 6376087635) (lf 6376087635)) (lf 70927023595583)) (node (node (lf 18144022421519) (lf 954870336271843392) (lf 18144022421519) (lf 18144022421519)) (node (lf 139100906021037) (lf 9150359772062875484200) (lf 139100906021037) (lf 139100906021037)) (node (lf 15772459235) (lf 999873892657643528) (lf 15772459235) (lf 15772459235)) (lf 3178785))) (node (node (node (lf 1335431) (lf 3342685) (lf 1335431) (lf 1335431)) (node (lf 15503581351) (lf 1135001673762045996) (lf 15503581351) (lf 15503581351)) (node (lf 44535120453701) (lf 9150593965840568942644) (lf 44535120453701) (lf 44535120453701)) (node (lf 16980484269) (lf 7674512145478718750734) (lf 16980484269) (lf 16980484269))) (node (node (lf 6420178585566483398790) (lf 107214464483380) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 167130062749736) (lf 9298023787849274884120) (lf 167130062749736) (lf 167130062749736)) (node (lf 14430134419) (lf 12013600776) (lf 14430134419) (lf 14430134419)) (lf 2089207)) (node (node (lf 18143619751945) (lf 1026927928699289640) (lf 18143619751945) (lf 18143619751945)) (node (lf 12953526441) (lf 954848888547246108) (lf 12953526441) (lf 12953526441)) (node (lf 8389304349) (lf 936847139790258212) (lf 8389304349) (lf 8389304349)) (lf 70927023808577)) (node (node (lf 999903581552459926) (lf 963886881576763476) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 9298023808193998979228) (lf 9298275998224501112872) (lf 9298023808193998979228) (lf 9298023808193998979228)) (node (lf 13134604253569890156580) (lf 90169885884436) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 3309867))) (node (node (node (lf 11074183301) (lf 3539303) (lf 11074183301) (lf 11074183301)) (node (lf 828755251310133384) (lf 1144019868133081152) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 1794255) (lf 9298276008120105762874) (lf 1794255) (lf 1794255)) (node (lf 9372022478413690945710) (lf 8707745989688981749780) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14161191059) (lf 878307490654584856) (lf 14161191059) (lf 14161191059)) (node (lf 93091568025196665124454420) (lf 9371657643955939688476) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 1098995421161226388) (lf 10335739930) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 8523833403)) (node (node (lf 1269787) (lf 878300895061114926) (lf 1269787) (lf 1269787)) (node (lf 1126004373065261234) (lf 9298275991627431346204) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 105785658228184424395685918) (lf 78074452492296) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3211529)) (node (node (lf 10625756967207516225564) (lf 1144037463741677664) (lf 10625756967207516225564) (lf 10625756967207516225564)) (node (lf 17114325179) (lf 864785691287486508) (lf 17114325179) (lf 17114325179)) (node (lf 13208400242012121219142) (lf 129752707727386) (lf 13208400242012121219142) (lf 13208400242012121219142)) (lf 3473719))) (node (node (node (lf 11208351879) (lf 3424627) (lf 11208351879) (lf 11208351879)) (node (lf 12617883812) (lf 1135043455203901560) (lf 12617883812) (lf 12617883812)) (node (lf 5436465167) (lf 9298185939426093072448) (lf 5436465167) (lf 5436465167)) (node (lf 2056403) (lf 7674728330355460833316) (lf 2056403) (lf 2056403))) (node (node (lf 99516071190675) (lf 837755301926486044) (lf 99516071190675) (lf 99516071190675)) (node (lf 319511) (lf 7895981168451274506268) (lf 319511) (lf 319511)) (node (lf 16711868569) (lf 13288128563) (lf 16711868569) (lf 16711868569)) (lf 70926889492541)) (node (node (lf 1286173) (lf 954870335466537012) (lf 1286173) (lf 1286173)) (node (lf 68723839311925) (lf 1008893184392626206) (lf 68723839311925) (lf 68723839311925)) (node (lf 6510338129) (lf 639585922467348488) (lf 6510338129) (lf 6510338129)) (lf 3326229)) (node (node (lf 29140078370853) (lf 864774701003046936) (lf 29140078370853) (lf 29140078370853)) (node (lf 12953551032) (lf 9371909854331165917228) (lf 12953551032) (lf 12953551032)) (node (lf 16711999657) (lf 122056797306916) (lf 16711999657) (lf 16711999657)) (lf 3227973)))) (node (node (node (node (lf 548871) (lf 3375445) (lf 548871) (lf 548871)) (node (lf 8412526040113757855876) (lf 864783497096069160) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 56630687899719) (lf 9298276001523035996206) (lf 56630687899719) (lf 56630687899719)) (node (lf 1941613) (lf 130855172161606) (lf 1941613) (lf 1941613))) (node (node (lf 756688309946753156) (lf 3178881) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 130853629116558) (lf 9371720692151699734552) (lf 130853629116558) (lf 130853629116558)) (node (lf 184723389923400) (lf 9371954912317672259668) (lf 184723389923400) (lf 184723389923400)) (lf 16980549845)) (node (node (lf 10268893319) (lf 1116999920575774750) (lf 10268893319) (lf 10268893319)) (node (lf 3825639449) (lf 7822257242551085383708) (lf 3825639449) (lf 3825639449)) (node (lf 14967070931) (lf 1466496) (lf 14967070931) (lf 14967070931)) (lf 140204578824415)) (node (node (lf 86441664234464075638292494) (lf 1035935129564659776) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 106115557073053) (lf 864783492264230952) (lf 106115557073053) (lf 106115557073053)) (node (lf 8634112179769926238370) (lf 9529720846) (lf 8634112179769926238370) (lf 8634112179769926238370)) (lf 3293473))) (node (node (node (lf 1597587) (lf 3293535) (lf 1597587) (lf 1597587)) (node (lf 2751782921) (lf 95667175882798) (lf 2751782921) (lf 2751782921)) (node (lf 745551) (lf 9372062981116543303732) (lf 745551) (lf 745551)) (node (lf 1957999) (lf 7674728318260832927758) (lf 1957999) (lf 1957999))) (node (node (lf 7600842271574514024582) (lf 116561319952468) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 417827) (lf 9298167903037351002136) (lf 417827) (lf 417827)) (node (lf 5704933397) (lf 1112497968739041288) (lf 5704933397) (lf 5704933397)) (lf 1693423836756623476)) (node (node (lf 10330428900450345598996) (lf 1144021519011135528) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 16711622825) (lf 1144000075715379228) (lf 16711622825) (lf 16711622825)) (node (lf 1567320846086340636) (lf 1112497972765573188) (lf 1567320846086340636) (lf 1567320846086340636)) (lf 70926889394241)) (node (node (lf 35736342749213) (lf 1117009268907638868) (lf 35736342749213) (lf 35736342749213)) (node (lf 8523358271) (lf 783720897994670124) (lf 8523358271) (lf 8523358271)) (node (lf 15369789605) (lf 114359142055956) (lf 15369789605) (lf 15369789605)) (lf 3244337))) (node (node (node (lf 1105927) (lf 3260781) (lf 1105927) (lf 1105927)) (node (lf 1342130966965354530) (lf 136349106503752) (lf 1342130966965354530) (lf 1342130966965354530)) (node (lf 1925339) (lf 1116998268757803072) (lf 1925339) (lf 1925339)) (node (lf 15973843152) (lf 7231862351899992031258) (lf 15973843152) (lf 15973843152))) (node (node (lf 1220629) (lf 1026927927625547800) (lf 1220629) (lf 1220629)) (node (lf 103915996881045) (lf 7822176177757792567324) (lf 103915996881045) (lf 103915996881045)) (node (lf 12618104419007622332438) (lf 974880) (lf 12618104419007622332438) (lf 12618104419007622332438)) (lf 16980598971)) (node (node (lf 10404224882845128286226) (lf 954870335063883822) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 35738222026805) (lf 774706002158518302) (lf 35738222026805) (lf 35738222026805)) (node (lf 140202699612375) (lf 90169080578056) (lf 140202699612375) (lf 140202699612375)) (lf 3326217)) (node (node (lf 303139) (lf 1144039662764933220) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 9371810775139363586092) (lf 1581121) (lf 1581121)) (node (lf 16040911075) (lf 12616957984) (lf 16040911075) (lf 16040911075)) (lf 3391803))) (node (node (node (lf 7305658333200028598407) (lf 3375481) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 6346382606463792283672) (lf 1433647) (lf 1433647)) (node (lf 7449862223) (lf 9372081002112122585152) (lf 7449862223) (lf 7449862223)) (node (lf 2007157) (lf 8707755005684329529380) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 107212853280796) (lf 99516071190661) (lf 99516071190661)) (node (lf 1515687) (lf 9150359765465805717532) (lf 1515687) (lf 1515687)) (node (lf 16711950489) (lf 13959299123) (lf 16711950489) (lf 16711950489)) (lf 8389500989)) (node (node (lf 4093878299) (lf 1135014320561684532) (lf 4093878299) (lf 4093878299)) (node (lf 68723570810925) (lf 9298167906335885885470) (lf 68723570810925) (lf 68723570810925)) (node (lf 53332689952801) (lf 1062924286098145288) (lf 53332689952801) (lf 53332689952801)) (lf 3424537)) (node (node (lf 88255274378863047984037892) (lf 1143997877900525592) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 1614019) (lf 9298167914032467279916) (lf 1614019) (lf 1614019)) (node (lf 2039977) (lf 107764756545596) (lf 2039977) (lf 2039977)) (lf 3162439)))) (node (node (node (node (lf 9518817198302440767492) (lf 3473751) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6912532515) (lf 1134999474738790440) (lf 6912532515) (lf 6912532515)) (node (lf 98530627489893313900199942) (lf 7896044232040197341236) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1639370194860933164) (lf 130855843250256) (lf 1639370194860933164) (lf 1639370194860933164))) (node (node (lf 1215997190170861574) (lf 107212585435160) (lf 1215997190170861574) (lf 1215997190170861574)) (node (lf 4362461229) (lf 6862999526919656341528) (lf 4362461229) (lf 4362461229)) (node (lf 14027432081) (lf 9298185957018279116896) (lf 14027432081) (lf 14027432081)) (lf 16443416757)) (node (node (lf 10671546503) (lf 878297596123529256) (lf 10671546503) (lf 10671546503)) (node (lf 8120705081) (lf 8486340029205837201436) (lf 8120705081) (lf 8120705081)) (node (lf 16846119067) (lf 882803942785318926) (lf 16846119067) (lf 16846119067)) (lf 1148555360443678910)) (node (node (lf 122606218076311) (lf 116561319460936) (lf 122606218076311) (lf 122606218076311)) (node (lf 139100905971885) (lf 9371810772940340330536) (lf 139100905971885) (lf 139100905971885)) (node (lf 55531981545509) (lf 108861181181966) (lf 55531981545509) (lf 55531981545509)) (lf 3309861))) (node (node (node (lf 2483101701) (lf 3375461) (lf 2483101701) (lf 2483101701)) (node (lf 10920724715757726105608) (lf 1116988374764159022) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 876635) (lf 1008908577555415098) (lf 876635) (lf 876635)) (node (lf 13503584176538449985582) (lf 8707863079980758712334) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 114358941237384) (lf 138551552508028) (lf 114358941237384) (lf 114358941237384)) (node (lf 1466531) (lf 9372080980121890029592) (lf 1466531) (lf 1466531)) (node (lf 7852433429) (lf 9530433550) (lf 7852433429) (lf 7852433429)) (lf 2040053)) (node (node (lf 84122774184073) (lf 878307491996762156) (lf 84122774184073) (lf 84122774184073)) (node (lf 4094124059) (lf 9298113862040845713436) (lf 4094124059) (lf 4094124059)) (node (lf 53332690001951) (lf 1062958375723958342) (lf 53332690001951) (lf 53332690001951)) (lf 3162371)) (node (node (lf 53330676293663) (lf 1026938375871692886) (lf 53330676293663) (lf 53330676293663)) (node (lf 4228243487) (lf 9371729710346070769708) (lf 4228243487) (lf 4228243487)) (node (lf 15906676901) (lf 9933160468) (lf 15906676901) (lf 15906676901)) (lf 3391797))) (node (node (node (lf 2617368583) (lf 3211631) (lf 2617368583) (lf 2617368583)) (node (lf 499757) (lf 1026937272937513044) (lf 499757) (lf 499757)) (node (lf 14027432133) (lf 9298113881832055013440) (lf 14027432133) (lf 14027432133)) (node (lf 2023669) (lf 936856480001851424) (lf 2023669) (lf 2023669))) (node (node (lf 46731190542357) (lf 878288799225069596) (lf 46731190542357) (lf 46731190542357)) (node (lf 6936804533563976614036) (lf 9297915703657241051164) (lf 6936804533563976614036) (lf 6936804533563976614036)) (node (lf 14967038103) (lf 11006828580) (lf 14967038103) (lf 14967038103)) (lf 16846250171)) (node (node (lf 87421711769747) (lf 1035935128356700206) (lf 87421711769747) (lf 87421711769747)) (node (lf 33539064504365) (lf 9297933719155262193694) (lf 33539064504365) (lf 33539064504365)) (node (lf 140202699514015) (lf 114358336749576) (lf 140202699514015) (lf 140202699514015)) (lf 3260687)) (node (node (lf 15235063971) (lf 1135043458626453624) (lf 15235063971) (lf 15235063971)) (node (lf 70922862567457) (lf 1135001672419442732) (lf 70922862567457) (lf 70922862567457)) (node (lf 15503777959) (lf 14898937888) (lf 15503777959) (lf 15503777959)) (lf 3195197))) (node (node (node (lf 9740205143286557491204) (lf 3473785) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 909359) (lf 8412417942723020161048) (lf 909359) (lf 909359)) (node (lf 14966989007) (lf 1117015860944044104) (lf 14966989007) (lf 14966989007)) (node (lf 8121131061) (lf 999889285820432420) (lf 8121131061) (lf 8121131061))) (node (node (lf 6641530511650192507012) (lf 1026927927893983260) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1466535) (lf 7084333436405832597532) (lf 1466535) (lf 1466535)) (node (lf 136353804877976) (lf 14898937907) (lf 136353804877976) (lf 136353804877976)) (lf 139105000128748)) (node (node (lf 10478020867438799962132) (lf 954870335869190202) (lf 10478020867438799962132) (lf 10478020867438799962132)) (node (lf 106115557187765) (lf 9372062969021915398174) (lf 106115557187765) (lf 106115557187765)) (node (lf 8657838113) (lf 7305793433487435923464) (lf 8657838113) (lf 8657838113)) (lf 3195163)) (node (node (lf 125906229436579) (lf 810733704497758236) (lf 125906229436579) (lf 125906229436579)) (node (lf 1613893) (lf 9372080991117006307372) (lf 1613893) (lf 1613893)) (node (lf 7315742819) (lf 129754989428796) (lf 7315742819) (lf 7315742819)) (lf 3162443)))) (node (node (node (node (lf 1335429) (lf 3195229) (lf 1335429) (lf 1335429)) (node (lf 11342766215) (lf 94567664255020) (lf 11342766215) (lf 11342766215)) (node (lf 963883583311200390) (lf 864790089333997620) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726117) (lf 14899216478) (lf 15906726117) (lf 15906726117))) (node (node (lf 9961593105864873598982) (lf 107213659177000) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1369129474180087848) (lf 9150422813661565763608) (lf 1369129474180087848) (lf 1369129474180087848)) (node (lf 6107603027) (lf 9372081032898448162936) (lf 6107603027) (lf 6107603027)) (lf 1040503)) (node (node (lf 1253401) (lf 107213658587176) (lf 1253401) (lf 1253401)) (node (lf 12953526453) (lf 8265006121918684200988) (lf 12953526453) (lf 12953526453)) (node (lf 8389353501) (lf 882803943187972116) (lf 8389353501) (lf 8389353501)) (lf 70927023841401)) (node (node (lf 122606218043535) (lf 126456924258376) (lf 122606218043535) (lf 122606218043535)) (node (lf 9298023808194401697964) (lf 9298113868637915480104) (lf 9298023808194401697964) (lf 9298023808194401697964)) (node (lf 64328208785445) (lf 130851414065166) (lf 64328208785445) (lf 64328208785445)) (lf 3522857))) (node (node (node (lf 4630814725) (lf 3359079) (lf 4630814725) (lf 4630814725)) (node (lf 101716168319113) (lf 1008911879311720512) (lf 101716168319113) (lf 101716168319113)) (node (lf 1794253) (lf 9150593969139103825978) (lf 1794253) (lf 1794253)) (node (lf 16040911023) (lf 882786895388737556) (lf 16040911023) (lf 16040911023))) (node (node (lf 1204243) (lf 878296495538143256) (lf 1204243) (lf 1204243)) (node (lf 93089501971846011145191444) (lf 7084261378811794538524) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 14295916693) (lf 9933086740) (lf 14295916693) (lf 14295916693)) (lf 8389615723)) (node (node (lf 10268876937) (lf 1026927928967725100) (lf 10268876937) (lf 10268876937)) (node (lf 105016045559963) (lf 9150593952646429409308) (lf 105016045559963) (lf 105016045559963)) (node (lf 69825364418591) (lf 1071986465699643500) (lf 69825364418591) (lf 69825364418591)) (lf 3514795)) (node (node (lf 53330676293657) (lf 1026943873429831776) (lf 53330676293657) (lf 53330676293657)) (node (lf 12953575583) (lf 8264952087519248678956) (lf 12953575583) (lf 12953575583)) (node (lf 130307497435301) (lf 107762474844186) (lf 130307497435301) (lf 130307497435301)) (lf 3522869))) (node (node (node (lf 10134560903) (lf 3342703) (lf 10134560903) (lf 10134560903)) (node (lf 4094009381) (lf 1117015862554853472) (lf 4094009381) (lf 4094009381)) (node (lf 1695823) (lf 8412724209487914467392) (lf 1695823) (lf 1695823)) (node (lf 2056439) (lf 122054381387808) (lf 2056439) (lf 2056439))) (node (node (lf 83418980732527781374738436) (lf 878296495806578716) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 466983) (lf 6862963500321660567580) (lf 466983) (lf 466983)) (node (lf 16711868629) (lf 13153894451) (lf 16711868629) (lf 16711868629)) (lf 8389615725)) (node (node (lf 8043492070650799079562) (lf 1144021519413788718) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 68723570860077) (lf 9150422816960100646942) (lf 68723570860077) (lf 68723570860077)) (node (lf 9371954918371161129118) (lf 9127854088) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3195157)) (node (node (lf 29139809902627) (lf 756688309945958424) (lf 29139809902627) (lf 29139809902627)) (node (lf 106115624304824) (lf 9150539918246993887276) (lf 106115624304824) (lf 106115624304824)) (node (lf 16711999717) (lf 103365099356196) (lf 16711999717) (lf 16711999717)) (lf 3522881))) (node (node (node (lf 84122371432583) (lf 3219847) (lf 84122371432583) (lf 84122371432583)) (node (lf 7449600047) (lf 6420241640352802766872) (lf 7449600047) (lf 7449600047)) (node (lf 13893165199) (lf 1144039658134208584) (lf 13893165199) (lf 13893165199)) (node (lf 7852564565) (lf 8191246189211708604484) (lf 7852564565) (lf 7852564565))) (node (node (lf 7822230220957683957892) (lf 1144021518205829148) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 2023615) (lf 8412499009715336232988) (lf 2023615) (lf 2023615)) (node (lf 778331) (lf 15839158380) (lf 778331) (lf 778331)) (lf 139104597409980)) (node (node (lf 12617752724) (lf 1116999922454822970) (lf 12617752724) (lf 12617752724)) (node (lf 103916399665325) (lf 7895981175048344272936) (lf 103916399665325) (lf 103916399665325)) (node (lf 1859683) (lf 8191291192222633558024) (lf 1859683) (lf 1859683)) (lf 3490077)) (node (node (lf 99517413499013) (lf 1008892088102420508) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 9371810776238875213870) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 8255299691) (lf 114362363281476) (lf 8255299691) (lf 8255299691)) (lf 3293515))))) (node (node (node (node (node (lf 286725) (lf 3260753) (lf 286725) (lf 286725)) (node (lf 8412490009117514285188) (lf 774711504548495400) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1026937276495052932) (lf 9150593962542034059310) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16040943843) (lf 114362497499206) (lf 16040943843) (lf 16040943843))) (node (node (lf 756683911430455428) (lf 3383707) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 131404458745999) (lf 8412490000317058220056) (lf 131404458745999) (lf 131404458745999)) (node (lf 53331750412361) (lf 9298122900026426048596) (lf 53331750412361) (lf 53331750412361)) (node (lf 16712114389) (lf 999907977518104646) (lf 16712114389) (lf 16712114389))) (node (node (lf 84023517438318590189256710) (lf 963877533244899358) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1515577) (lf 7084360458003596869660) (lf 1515577) (lf 1515577)) (node (lf 8255168603) (lf 15972884590) (lf 8255168603) (lf 8255168603)) (lf 115457138711704186634747966)) (node (node (lf 34636831121423) (lf 963877535526600768) (lf 34636831121423) (lf 34636831121423)) (node (lf 106115557138605) (lf 9297933724652820332584) (lf 106115557138605) (lf 106115557138605)) (node (lf 15369789603) (lf 8781713103371979554824) (lf 15369789603) (lf 15369789603)) (lf 3211553))) (node (node (node (lf 1597575) (lf 3162463) (lf 1597575) (lf 1597575)) (node (lf 15503515783) (lf 1144008873016803372) (lf 15503515783) (lf 15503515783)) (node (lf 40136939708425) (lf 9298167918430513791028) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906480301) (lf 8781343811501069385742) (lf 15906480301) (lf 15906480301))) (node (node (lf 7600770206283894702214) (lf 107214867136570) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1466419) (lf 9371810764144247308312) (lf 1466419) (lf 1466419)) (node (lf 8043744303020015894674) (lf 9127780360) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 2023655)) (node (node (lf 31338296188937) (lf 1035935127954047016) (lf 31338296188937) (lf 31338296188937)) (node (lf 12953526425) (lf 1008892084880998428) (lf 12953526425) (lf 12953526425)) (node (lf 1567320846489043028) (lf 1071955128611618852) (lf 1567320846489043028) (lf 1567320846489043028)) (lf 70927023611969)) (node (node (lf 999903581552459918) (lf 1008922877850550356) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 4362592315) (lf 9372062974519473537064) (lf 4362592315) (lf 4362592315)) (node (lf 13134604257418382180388) (lf 103364025614356) (lf 13134604257418382180388) (lf 13134604257418382180388)) (lf 3326251))) (node (node (node (lf 13221666949) (lf 3178861) (lf 13221666949) (lf 13221666949)) (node (lf 3959808045) (lf 116557896908872) (lf 3959808045) (lf 3959808045)) (node (lf 1925327) (lf 9372062984415078187066) (lf 1925327) (lf 1925327)) (node (lf 1958125) (lf 7674737328758622568468) (lf 1958125) (lf 1958125))) (node (node (lf 10403111059) (lf 107212584845336) (lf 10403111059) (lf 10403111059)) (node (lf 103916265447589) (lf 6346436651858344083484) (lf 103916265447589) (lf 103916265447589)) (node (lf 1761367) (lf 16577151002) (lf 1761367) (lf 1761367)) (lf 17114833147)) (node (node (lf 32437673631771) (lf 878304193596047406) (lf 32437673631771) (lf 32437673631771)) (node (lf 9224227824150620029082) (lf 9372062967922403770396) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 140202833862871) (lf 81372987424776) (lf 140202833862871) (lf 140202833862871)) (lf 3227913)) (node (node (lf 10625756967207516225560) (lf 1035953271707844708) (lf 10625756967207516225560) (lf 10625756967207516225560)) (node (lf 12819226783) (lf 8265006130714777223212) (lf 12819226783) (lf 12819226783)) (node (lf 13208400242012121219110) (lf 130852219371546) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 3506487))) (node (node (node (lf 13355835527) (lf 3473779) (lf 13355835527) (lf 13355835527)) (node (lf 15839109284) (lf 1144050654458658936) (lf 15839109284) (lf 15839109284)) (node (lf 6375989319) (lf 9298194946625347829824) (lf 6375989319) (lf 6375989319)) (node (lf 2056371) (lf 8707745998485074772004) (lf 2056371) (lf 2056371))) (node (node (lf 117108525670547) (lf 878304192388087836) (lf 117108525670547) (lf 117108525670547)) (node (lf 93696104730989123072213014) (lf 8264916049926136627228) (lf 93696104730989123072213014) (lf 93696104730989123072213014)) (node (lf 16711950549) (lf 13289021510) (lf 16711950549) (lf 16711950549)) (lf 8658067517)) (node (node (lf 18143888236565) (lf 1008913530995081268) (lf 18143888236565) (lf 18143888236565)) (node (lf 35738221912093) (lf 1144001175227007006) (lf 35738221912093) (lf 35738221912093)) (node (lf 8657838175) (lf 7305577260705321746440) (lf 8657838175) (lf 8657838175)) (lf 3211543)) (node (node (lf 55528357437477) (lf 1008889889079164952) (lf 55528357437477) (lf 55528357437477)) (node (lf 1597507) (lf 8412724198492798189612) (lf 1597507) (lf 1597507)) (node (lf 2040037) (lf 129753378816036) (lf 2040037) (lf 2040037)) (lf 3260741)))) (node (node (node (node (lf 286739) (lf 3359063) (lf 286739) (lf 286739)) (node (lf 1368103) (lf 92368640999464) (lf 1368103) (lf 1368103)) (node (lf 47833655336967) (lf 9372062977818008420398) (lf 47833655336967) (lf 47833655336967)) (node (lf 68726792478821) (lf 13288603718) (lf 68726792478821) (lf 68726792478821))) (node (node (lf 1171595) (lf 3277185) (lf 1171595) (lf 1171595)) (node (lf 130854635823246) (lf 8264925054926368129048) (lf 130854635823246) (lf 130854635823246)) (node (lf 184724396580942) (lf 9298185950421209350228) (lf 184724396580942) (lf 184724396580942)) (lf 16980549813)) (node (node (lf 14429659287) (lf 1135014319085289502) (lf 14429659287) (lf 14429659287)) (node (lf 8120639541) (lf 7896044218846057807900) (lf 8120639541) (lf 8120639541)) (node (lf 16846151899) (lf 1048695) (lf 16846151899) (lf 16846151899)) (lf 140204578824383)) (node (node (lf 86441664369572614550798358) (lf 1116999922857476160) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 139101174472877) (lf 8265006128515753967656) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876069) (lf 90169483231246) (lf 1876069) (lf 1876069)) (lf 3326241))) (node (node (node (lf 1597603) (lf 3318163) (lf 1597603) (lf 1597603)) (node (lf 3825541157) (lf 1008901983707070510) (lf 3825541157) (lf 3825541157)) (node (lf 876623) (lf 9372080995515052818484) (lf 876623) (lf 876623)) (node (lf 69826438291503) (lf 8781532962685419290638) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 114908697059465) (lf 123158389719136) (lf 114908697059465) (lf 114908697059465)) (node (lf 417811) (lf 9371954879332323426328) (lf 417811) (lf 417811)) (node (lf 46734814781461) (lf 1112503466297262088) (lf 46734814781461) (lf 46734814781461)) (lf 13872528070710259515448)) (node (node (lf 10330428896601853558792) (lf 878297596391964716) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 16711622809) (lf 8265096193911231774748) (lf 16711622809) (lf 16711622809)) (node (lf 1567320846488993820) (lf 936856486645727300) (lf 1567320846488993820) (lf 1567320846488993820)) (lf 70926620958785)) (node (node (lf 53328528793629) (lf 1135023667417153620) (lf 53328528793629) (lf 53328528793629)) (node (lf 4228341807) (lf 8264925065921484406828) (lf 4228341807) (lf 4228341807)) (node (lf 125909316706469) (lf 122055723565076) (lf 125909316706469) (lf 125909316706469)) (lf 3309873))) (node (node (node (lf 1006706695) (lf 3309933) (lf 1006706695) (lf 1006706695)) (node (lf 1342130966965370914) (lf 138548129792072) (lf 1342130966965370914) (lf 1342130966965370914)) (node (lf 1794187) (lf 1135012667535720512) (lf 1794187) (lf 1794187)) (node (lf 958563) (lf 1062939679260966944) (lf 958563) (lf 958563))) (node (node (lf 15944596496403) (lf 1116999920173121560) (lf 15944596496403) (lf 15944596496403)) (node (lf 134702859460773) (lf 8264898035527627112476) (lf 134702859460773) (lf 134702859460773)) (node (lf 12618104422856248573974) (lf 2023456) (lf 12618104422856248573974) (lf 12618104422856248573974)) (lf 17114816747)) (node (node (lf 10404368998033204142098) (lf 963877534318641198) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 35738222026797) (lf 7822194193255813709854) (lf 35738222026797) (lf 35738222026797)) (node (lf 122610245099679) (lf 103363220307976) (lf 122610245099679) (lf 122610245099679)) (lf 3162383)) (node (node (lf 319523) (lf 1117019164512288870) (lf 319523) (lf 319523)) (node (lf 8657575999) (lf 963864884029227052) (lf 8657575999) (lf 8657575999)) (node (lf 15504007367) (lf 13153894432) (lf 15504007367) (lf 15504007367)) (lf 3440955))) (node (node (node (lf 1122313) (lf 3408249) (lf 1122313) (lf 1122313)) (node (lf 385063) (lf 6862891440528599253016) (lf 385063) (lf 385063)) (node (lf 6375989263) (lf 1026937269984591944) (lf 6375989263) (lf 6375989263)) (node (lf 8389599349) (lf 8781541981979301953572) (lf 8389599349) (lf 8389599349))) (node (node (lf 117110136316053) (lf 954870333855924252) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515671) (lf 9297933718055750565916) (lf 1515671) (lf 1515671)) (node (lf 136354475983060) (lf 13960110160) (lf 136354475983060) (lf 136354475983060)) (lf 114852675792889672658419772)) (node (node (lf 2214830101) (lf 1144021519816441908) (lf 2214830101) (lf 2214830101)) (node (lf 68723570810909) (lf 9371954882630858309662) (lf 68723570810909) (lf 68723570810909)) (node (lf 70925010329633) (lf 1071931485487104008) (lf 70925010329633) (lf 70925010329633)) (lf 3490073)) (node (node (lf 88255274414894044026257412) (lf 756690508969213980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630403) (lf 9371954890327439704108) (lf 1630403) (lf 1630403)) (node (lf 136354878750888) (lf 108864268189756) (lf 136354878750888) (lf 136354878750888)) (lf 3211591)))) (node (node (node (node (lf 1106053) (lf 3490135) (lf 1106053) (lf 1106053)) (node (lf 6912598055) (lf 1144006673993547816) (lf 6912598055) (lf 6912598055)) (node (lf 98531217785703672605851654) (lf 8264979113515059462196) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 1639378441399517228) (lf 13959692368) (lf 1639378441399517228) (lf 1639378441399517228))) (node (node (lf 1216014782356905990) (lf 107212853870620) (lf 1216014782356905990) (lf 1216014782356905990)) (node (lf 4362461225) (lf 7822257240352062128152) (lf 4362461225) (lf 4362461225)) (node (lf 15101206673) (lf 9298276029010826690656) (lf 15101206673) (lf 15101206673)) (lf 9298276040562678857908)) (node (node (lf 14429708439) (lf 878300894658461736) (lf 14429708439) (lf 14429708439)) (node (lf 3825541145) (lf 9150422815860589019164) (lf 3825541145) (lf 3825541145)) (node (lf 6510305365) (lf 1062947927880466446) (lf 6510305365) (lf 6510305365)) (lf 1148555360443547838)) (node (node (lf 105014032031887) (lf 117660831105096) (lf 105014032031887) (lf 105014032031887)) (node (lf 139100905971869) (lf 1026913080728682536) (lf 139100905971869) (lf 139100905971869)) (node (lf 64328745918533) (lf 114358739402766) (lf 64328745918533) (lf 64328745918533)) (lf 3326245))) (node (node (node (lf 4630585349) (lf 3391845) (lf 4630585349) (lf 4630585349)) (node (lf 92919941079177) (lf 1144009972528431150) (lf 92919941079177) (lf 92919941079177)) (node (lf 1486246157188972610) (lf 1144016568389795898) (lf 1486246157188972610) (lf 1486246157188972610)) (node (lf 13503584176538181550126) (lf 999877191192526862) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 13959831694) (lf 139651064135806) (lf 13959831694) (lf 13959831694)) (node (lf 1466515) (lf 6346391615862070296604) (lf 1466515) (lf 1466515)) (node (lf 64327135043605) (lf 16577052686) (lf 64327135043605) (lf 64327135043605)) (lf 2039993)) (node (node (lf 10268893333) (lf 107213927022636) (lf 10268893333) (lf 10268893333)) (node (lf 4228341787) (lf 8265105201110486532124) (lf 4228341787) (lf 4228341787)) (node (lf 69825498701855) (lf 1071965574978715718) (lf 69825498701855) (lf 69825498701855)) (lf 3195139)) (node (node (lf 35736342732825) (lf 1117010368419266646) (lf 35736342732825) (lf 35736342732825)) (node (lf 8523341871) (lf 6862999537914772619308) (lf 8523341871) (lf 8523341871)) (node (lf 16443547845) (lf 10335027226) (lf 16443547845) (lf 16443547845)) (lf 3424565))) (node (node (node (lf 4764852231) (lf 3260783) (lf 4764852231) (lf 4764852231)) (node (lf 892973) (lf 1135023663994601556) (lf 892973) (lf 892973)) (node (lf 15906513101) (lf 9371900858127027437632) (lf 15906513101) (lf 15906513101)) (node (lf 2056437) (lf 1062957271447273504) (lf 2056437) (lf 2056437))) (node (node (lf 46732801155093) (lf 756690508633669660) (lf 46732801155093) (lf 46732801155093)) (node (lf 9002857885867424759972) (lf 9371702679952213475356) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14430036119) (lf 16577232932) (lf 14430036119) (lf 14430036119)) (lf 16846119099)) (node (node (lf 102815008792731) (lf 1116999921649516590) (lf 102815008792731) (lf 102815008792731)) (node (lf 33539064504349) (lf 9371720695450234617886) (lf 33539064504349) (lf 33539064504349)) (node (lf 9371954918371161194702) (lf 122054918258696) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3293455)) (node (node (lf 1017911383462019235) (lf 1144050657881211000) (lf 1017911383462019235) (lf 1017911383462019235)) (node (lf 8657575969) (lf 1144008871808401452) (lf 8657575969) (lf 8657575969)) (node (lf 131407143297191) (lf 15838576672) (lf 131407143297191) (lf 131407143297191)) (lf 3326269))) (node (node (node (lf 9740205152082650513412) (lf 3506553) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 3154436111) (lf 6862900447727854010392) (lf 3154436111) (lf 3154436111)) (node (lf 14027448463) (lf 1135030259721961544) (lf 14027448463) (lf 14027448463)) (node (lf 8389566565) (lf 8781713118765142343716) (lf 8389566565) (lf 8389566565))) (node (node (lf 7822122132367603810436) (lf 1035935127148740636) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1466519) (lf 7822203199355556839452) (lf 1466519) (lf 1466519)) (node (lf 136354475983000) (lf 14899634270) (lf 136354475983000) (lf 136354475983000)) (lf 1139548161054703804)) (node (node (lf 103914386186389) (lf 1008913531397734458) (lf 103914386186389) (lf 103914386186389)) (node (lf 106115557187757) (lf 6862963506918730334248) (lf 106115557187757) (lf 106115557187757)) (node (lf 70925010214945) (lf 8191246156226359771144) (lf 70925010214945) (lf 70925010214945)) (lf 3277083)) (node (node (lf 99517413531813) (lf 864776900026302492) (lf 99517413531813) (lf 99517413531813)) (node (lf 55531042054213) (lf 9150422825756193669166) (lf 55531042054213) (lf 55531042054213)) (node (lf 8255283307) (lf 130854501072956) (lf 8255283307) (lf 8255283307)) (lf 3195211)))) (node (node (node (node (lf 1597573) (lf 3244381) (lf 1597573) (lf 1597573)) (node (lf 15503532199) (lf 954857688666898476) (lf 15503532199) (lf 15503532199)) (node (lf 1035941177349128326) (lf 8265006135112823734324) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 139104127639781) (lf 130857722298476) (lf 139104127639781) (lf 139104127639781))) (node (node (lf 87420906365063) (lf 107213927612460) (lf 87420906365063) (lf 87420906365063)) (node (lf 167128854790184) (lf 9297996766251510611992) (lf 167128854790184) (lf 167128854790184)) (node (lf 6107619411) (lf 2023475) (lf 6107619411) (lf 6107619411)) (lf 974951)) (node (node (lf 18143619768341) (lf 954870334661230632) (lf 18143619768341) (lf 18143619768341)) (node (lf 12416622761) (lf 8412580074508629049372) (lf 12416622761) (lf 12416622761)) (node (lf 8389402709) (lf 114361222430752) (lf 8389402709) (lf 8389402709)) (lf 70927023841377)) (node (node (lf 122608365592719) (lf 136352529055816) (lf 122608365592719) (lf 122608365592719)) (node (lf 9298023808194401697948) (lf 9150593959243499175976) (lf 9298023808194401697948) (lf 9298023808194401697948)) (node (lf 13134604257418382426180) (lf 9530507278) (lf 13134604257418382426180) (lf 13134604257418382426180)) (lf 3162411))) (node (node (node (lf 10000343173) (lf 3408231) (lf 10000343173) (lf 10000343173)) (node (lf 12416524453) (lf 1026926277821235264) (lf 12416524453) (lf 12416524453)) (node (lf 1925325) (lf 9298167921729048674362) (lf 1925325) (lf 1925325)) (node (lf 17114718415) (lf 7231862348601457147924) (lf 17114718415) (lf 17114718415))) (node (node (lf 1812111379) (lf 878297595049787416) (lf 1812111379) (lf 1812111379)) (node (lf 93091568025198314593337380) (lf 7895918118056491204636) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 16443416773) (lf 16577101844) (lf 16443416773) (lf 16443416773)) (lf 8389615707)) (node (node (lf 12416393365) (lf 1116999921515298860) (lf 12416393365) (lf 12416393365)) (node (lf 138001394393243) (lf 9298167905236374257692) (lf 138001394393243) (lf 138001394393243)) (node (lf 105785658228184424664186958) (lf 1112519965682810988) (lf 105785658228184424664186958) (lf 105785658228184424664186958)) (lf 3547567)) (node (node (lf 10625612834976808796184) (lf 1035951072684589152) (lf 10625612834976808796184) (lf 10625612834976808796184)) (node (lf 17114341567) (lf 7084387488397454164012) (lf 17114341567) (lf 17114341567)) (node (lf 134705543946405) (lf 108861986488346) (lf 134705543946405) (lf 134705543946405)) (lf 3359031))) (node (node (node (lf 11208302727) (lf 3482023) (lf 11208302727) (lf 11208302727)) (node (lf 7315234853) (lf 1135030261064368224) (lf 7315234853) (lf 7315234853)) (node (lf 5436465223) (lf 9150593972437638709312) (lf 5436465223) (lf 5436465223)) (node (lf 2023651) (lf 7231970443788607258660) (lf 2023651) (lf 2023651))) (node (node (lf 83418980840616371656237074) (lf 783712106397941788) (lf 83418980840616371656237074) (lf 83418980840616371656237074)) (node (lf 466967) (lf 7084324429206577840156) (lf 466967) (lf 466967)) (node (lf 14430150809) (lf 13154803780) (lf 14430150809) (lf 14430150809)) (lf 8389615677)) (node (node (lf 8043618172539944263818) (lf 878304193998700596) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 68723570860061) (lf 9297996769550045495326) (lf 68723570860061) (lf 68723570860061)) (node (lf 9371954918370892693662) (lf 8190993954647226564616) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3227925)) (node (node (lf 55528088969251) (lf 774702708455473176) (lf 55528088969251) (lf 55528088969251)) (node (lf 106115624304824) (lf 9298113870836938735660) (lf 106115624304824) (lf 106115624304824)) (node (lf 15504023721) (lf 107763145932836) (lf 15504023721) (lf 15504023721)) (lf 3547567))) (node (node (node (lf 84122371432581) (lf 3375485) (lf 84122371432581) (lf 84122371432581)) (node (lf 7449468943) (lf 6641602569237720039448) (lf 7449468943) (lf 7449468943)) (node (lf 16040845519) (lf 1144040757645852744) (lf 16040845519) (lf 16040845519)) (node (lf 7852564533) (lf 8707755023276515573828) (lf 7852564533) (lf 7852564533))) (node (node (lf 7822230220957885309060) (lf 878294296917508126) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 1368215) (lf 9150368772665060474908) (lf 1368215) (lf 1368215)) (node (lf 745555) (lf 15838666860) (lf 745555) (lf 745555)) (lf 2089087)) (node (node (lf 1302559) (lf 1135014320964337722) (lf 1302559) (lf 1302559)) (node (lf 103916399665309) (lf 8264916056523206393896) (lf 103916399665309) (lf 103916399665309)) (node (lf 6913040483) (lf 936823497874341896) (lf 6913040483) (lf 6913040483)) (lf 3359007)) (node (node (lf 125906229502117) (lf 1026906486611935260) (lf 125906229502117) (lf 125906229502117)) (node (lf 125908377247941) (lf 1008901980485648430) (lf 125908377247941) (lf 125908377247941)) (node (lf 909419) (lf 122058944790596) (lf 909419) (lf 909419)) (lf 3342667))))) (node (node (node (node (node (lf 155655) (lf 3293521) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 783718703803252776) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1630279) (lf 9298167915131978907694) (lf 1630279) (lf 1630279)) (node (lf 16846282987) (lf 122059079008326) (lf 16846282987) (lf 16846282987))) (node (node (lf 756688309476966532) (lf 3441023) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 104465350049934) (lf 9150359763266782461976) (lf 104465350049934) (lf 104465350049934)) (node (lf 1513262256791076936) (lf 8412724220483030745172) (lf 1513262256791076936) (lf 1513262256791076936)) (node (lf 16712114357) (lf 1062958372301406278) (lf 16712114357) (lf 16712114357))) (node (node (lf 10268893331) (lf 1008913529518686238) (lf 10268893331) (lf 10268893331)) (node (lf 4362543157) (lf 7084387479601361141788) (lf 4362543157) (lf 4362543157)) (node (lf 6376087579) (lf 16577839214) (lf 6376087579) (lf 6376087579)) (lf 115457138711704186634616894)) (node (node (lf 52229017165839) (lf 1008913531800387648) (lf 52229017165839) (lf 52229017165839)) (node (lf 106115557138589) (lf 9371720700947792756776) (lf 106115557138589) (lf 106115557138589)) (node (lf 15772475619) (lf 81373390077966) (lf 15772475619) (lf 15772475619)) (lf 3244321))) (node (node (node (lf 1204363) (lf 3211615) (lf 1204363) (lf 1204363)) (node (lf 8486285992611741450374) (lf 810743600102408238) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 44535120453641) (lf 9371954894725486215220) (lf 44535120453641) (lf 44535120453641)) (node (lf 139104127590605) (lf 8707601871202370748430) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 7600842263877932630150) (lf 107215269789760) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 434227) (lf 1143997876692123672) (lf 434227) (lf 434227)) (node (lf 1744981) (lf 16577003528) (lf 1744981) (lf 1744981)) (lf 2023639)) (node (node (lf 84626873552489231146975240) (lf 1116999921246863400) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16711688377) (lf 1026906483658915868) (lf 16711688377) (lf 16711688377)) (node (lf 1567305452923551772) (lf 98417297588260) (lf 1567305452923551772) (lf 1567305452923551772)) (lf 70926889590881)) (node (node (lf 999903581552427150) (lf 1026937276360065108) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 4362592303) (lf 9372080988917983051816) (lf 4362592303) (lf 4362592303)) (node (lf 15906676963) (lf 107762072190996) (lf 15906676963) (lf 15906676963)) (lf 3178801))) (node (node (node (lf 13221798021) (lf 3195245) (lf 13221798021) (lf 13221798021)) (node (lf 1342130966160048162) (lf 123154966773832) (lf 1342130966160048162) (lf 1342130966160048162)) (node (lf 1794243) (lf 1008911876090298432) (lf 1794243) (lf 1794243)) (node (lf 1958097) (lf 8191291198819703324692) (lf 1958097) (lf 1958097))) (node (node (lf 14161240211) (lf 954870333587488792) (lf 14161240211) (lf 14161240211)) (node (lf 103916265447573) (lf 6420223628153316507676) (lf 103916265447573) (lf 103916265447573)) (node (lf 52232641470535) (lf 417824) (lf 52232641470535) (lf 52232641470535)) (lf 16980599019)) (node (node (lf 50031738724379) (lf 878307492130979886) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998078618) (lf 9372080982320913285148) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 123710025162911) (lf 84671522357256) (lf 123710025162911) (lf 123710025162911)) (lf 3260681)) (node (node (lf 10625756967207516209176) (lf 1117018065000661092) (lf 10625756967207516209176) (lf 10625756967207516209176)) (node (lf 17114325167) (lf 9150449846254446313516) (lf 17114325167) (lf 17114325167)) (node (lf 13208400238163494748198) (lf 10335813658) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 3522871))) (node (node (node (lf 13355901063) (lf 3539315) (lf 13355901063) (lf 13355901063)) (node (lf 15839232173) (lf 1144052853481914492) (lf 15839232173) (lf 15839232173)) (node (lf 7449731143) (lf 9298276011418640646208) (lf 7449731143) (lf 7449731143)) (node (lf 1859795) (lf 8781532974780047196196) (lf 1859795) (lf 1859795))) (node (node (lf 99516339658901) (lf 878307490923020316) (lf 99516339658901) (lf 99516339658901)) (node (lf 1515699) (lf 8412490002516081475612) (lf 1515699) (lf 1515699)) (node (lf 15101239449) (lf 13288529990) (lf 15101239449) (lf 15101239449)) (lf 8389566573)) (node (node (lf 2214830107) (lf 1026927929504596020) (lf 2214830107) (lf 2214830107)) (node (lf 68723839311901) (lf 9298113863140357341214) (lf 68723839311901) (lf 68723839311901)) (node (lf 6510338081) (lf 891787497707929608) (lf 6510338081) (lf 6510338081)) (lf 3375385)) (node (node (lf 55528894308389) (lf 1116976280136253464) (lf 55528894308389) (lf 55528894308389)) (node (lf 565315) (lf 8486511174787770613804) (lf 565315) (lf 565315)) (node (lf 1876137) (lf 130852890460196) (lf 1876137) (lf 1876137)) (lf 3293509)))) (node (node (node (node (lf 548883) (lf 3408215) (lf 548883) (lf 548883)) (node (lf 3154452519) (lf 1026913083681701928) (lf 3154452519) (lf 3154452519)) (node (lf 56629748359175) (lf 7084387492795500675124) (lf 56629748359175) (lf 56629748359175)) (node (lf 68726792429613) (lf 122059750096976) (lf 68726792429613) (lf 68726792429613))) (node (node (lf 1269899) (lf 3309953) (lf 1269899) (lf 1269899)) (node (lf 1071961176664227982) (lf 9150368770466037219352) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 184724396580936) (lf 9372081013107238862932) (lf 184724396580936) (lf 184724396580936)) (lf 16443547861)) (node (node (lf 10671546515) (lf 1144021518340046878) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 8264979100320919928860) (lf 4362543145) (lf 4362543145)) (node (lf 14967070875) (lf 2023552) (lf 14967070875) (lf 14967070875)) (lf 140203773386943)) (node (node (lf 86441664369572614550765582) (lf 1135014321366990912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 139101174472861) (lf 9150449844055423057960) (lf 139101174472861) (lf 139101174472861)) (node (lf 59930162520133) (lf 103363622961166) (lf 59930162520133) (lf 59930162520133)) (lf 3195173))) (node (node (node (lf 7158066364012550996100) (lf 3342687) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 2751766537) (lf 1026916382216585262) (lf 2751766537) (lf 2751766537)) (node (lf 745539) (lf 8265006138411358617658) (lf 745539) (lf 745539)) (node (lf 13503584176538450182222) (lf 8707754993589701623822) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 9731948680) (lf 125357412974692) (lf 9731948680) (lf 9731948680)) (node (lf 1482931) (lf 9298275989428408090648) (lf 1482931) (lf 1482931)) (node (lf 7852433477) (lf 9529876494) (lf 7852433477) (lf 7852433477)) (lf 1693419988264583224)) (node (node (lf 10330428900450345598984) (lf 878300894926897196) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 9150449853405299277976) (lf 8412670146501176623132) (lf 9150449853405299277976) (lf 9150449853405299277976)) (node (lf 1826911) (lf 1112519962998456388) (lf 1826911) (lf 1826911)) (lf 14167680482238421270592)) (node (node (lf 35736342749209) (lf 1144030866671910996) (lf 35736342749209) (lf 35736342749209)) (node (lf 4228341791) (lf 8412499018511429255212) (lf 4228341791) (lf 4228341791)) (node (lf 16443613413) (lf 129752305074196) (lf 16443613413) (lf 16443613413)) (lf 3326257))) (node (node (node (lf 4764803079) (lf 3342701) (lf 4764803079) (lf 4764803079)) (node (lf 1417261) (lf 139647641436232) (lf 1417261) (lf 1417261)) (node (lf 1925259) (lf 1144019866924679232) (lf 1925259) (lf 1925259)) (node (lf 958547) (lf 90168543707168) (lf 958547) (lf 958547))) (node (node (lf 46732801122323) (lf 1135014318682636312) (lf 46732801122323) (lf 46732801122323)) (node (lf 134702859460757) (lf 8412471988117571960860) (lf 134702859460757) (lf 134702859460757)) (node (lf 14967038163) (lf 11006271524) (lf 14967038163) (lf 14967038163)) (lf 17114816731)) (node (node (lf 10404369013426501156891) (lf 1008913530592428078) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 35738222026781) (lf 7895981169550786134046) (lf 35738222026781) (lf 35738222026781)) (node (lf 140202699612319) (lf 107761266884616) (lf 140202699612319) (lf 140202699612319)) (lf 3211535)) (node (node (lf 811043) (lf 1135033563021803622) (lf 811043) (lf 811043)) (node (lf 4362575905) (lf 1008900880974020652) (lf 4362575905) (lf 4362575905)) (node (lf 16040911047) (lf 13288128544) (lf 16040911047) (lf 16040911047)) (lf 3506491))) (node (node (node (lf 40134926082057) (lf 3424633) (lf 40134926082057) (lf 40134926082057)) (node (lf 516143) (lf 7084252369413516525592) (lf 516143) (lf 516143)) (node (lf 7449731087) (lf 1144030862041055304) (lf 7449731087) (lf 7449731087)) (node (lf 8121131109) (lf 891802894763343908) (lf 8121131109) (lf 8121131109))) (node (node (lf 117108525670533) (lf 963877533110681628) (lf 117108525670533) (lf 117108525670533)) (node (lf 2023609) (lf 9371720694350722990108) (lf 2023609) (lf 2023609)) (node (lf 123159665344664) (lf 13959618640) (lf 123159665344664) (lf 123159665344664)) (lf 139105067180221)) (node (node (lf 4093911069) (lf 878307492936286266) (lf 4093911069) (lf 4093911069)) (node (lf 95509714830349899919622172) (lf 9298185920734395400222) (lf 95509714830349899919622172) (lf 95509714830349899919622172)) (node (lf 8657838161) (lf 7305649318299359805448) (lf 8657838161) (lf 8657838161)) (lf 3522841)) (node (node (lf 95119098552483) (lf 774704907478728732) (lf 95119098552483) (lf 95119098552483)) (node (lf 1728707) (lf 9298276000423524368428) (lf 1728707) (lf 1728707)) (node (lf 1925227) (lf 114361826410556) (lf 1925227) (lf 1925227)) (lf 3227975)))) (node (node (node (node (lf 1138821) (lf 3539287) (lf 1138821) (lf 1138821)) (node (lf 11342766243) (lf 783720902826508332) (lf 11342766243) (lf 11342766243)) (node (lf 98531217821735768159698950) (lf 9150422829054728552500) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13429788191944845590572) (lf 129757271130206) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1216014783430647814) (lf 86871082819614) (lf 1216014783430647814) (lf 1216014783430647814)) (node (lf 4362444841) (lf 8264979098121896673304) (lf 4362444841) (lf 4362444841)) (node (lf 1008921229322190992) (lf 9372063005305799114848) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 2023543)) (node (node (lf 14429642887) (lf 878304193193394216) (lf 14429642887) (lf 14429642887)) (node (lf 8120639529) (lf 9297996768450533867548) (lf 8120639529) (lf 8120639529)) (node (lf 8389402715) (lf 1071955127135223822) (lf 8389402715) (lf 8389402715)) (lf 1148553160883421374)) (node (node (lf 122606218076303) (lf 123158389325896) (lf 122606218076303) (lf 122606218076303)) (node (lf 139100905906333) (lf 1144006672785145896) (lf 139100905906333) (lf 139100905906333)) (node (lf 64328745918501) (lf 122055320911886) (lf 64328745918501) (lf 64328745918501)) (lf 3375401))) (node (node (node (lf 2483200005) (lf 3457381) (lf 2483200005) (lf 2483200005)) (node (lf 11342766245) (lf 98965710766132) (lf 11342766245) (lf 11342766245)) (node (lf 1695949) (lf 9298113878533520130106) (lf 1695949) (lf 1695949)) (node (lf 17114718443) (lf 8781713106670514438158) (lf 17114718443) (lf 17114718443))) (node (node (lf 114358941237384) (lf 878287699444989976) (lf 114358941237384) (lf 114358941237384)) (node (lf 1482805) (lf 6420178592157042720796) (lf 1482805) (lf 1482805)) (node (lf 12544308434414017740820) (lf 9932529684) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 2056315)) (node (node (lf 10268893321) (lf 954870334929666092) (lf 10268893321) (lf 10268893321)) (node (lf 8254873627) (lf 9371909845535072895004) (lf 8254873627) (lf 8254873627)) (node (lf 69825364451415) (lf 108863664685126) (lf 69825364451415) (lf 69825364451415)) (lf 3318163)) (node (node (lf 53328528777241) (lf 1135024766928781398) (lf 53328528777241) (lf 53328528777241)) (node (lf 12953575611) (lf 7084360466799689891884) (lf 12953575611) (lf 12953575611)) (node (lf 16443547813) (lf 90170288537626) (lf 16443547813) (lf 16443547813)) (lf 3473717))) (node (node (node (lf 4764917767) (lf 3285391) (lf 4764917767) (lf 4764917767)) (node (lf 4094009381) (lf 1026943870007279712) (lf 4094009381) (lf 4094009381)) (node (lf 15906480325) (lf 8265105220901695832128) (lf 15906480325) (lf 15906480325)) (node (lf 2007267) (lf 999913472794427424) (lf 2007267) (lf 2007267))) (node (node (lf 46732801187861) (lf 878294296783290396) (lf 46732801187861) (lf 46732801187861)) (node (lf 9002857885867424759956) (lf 6420241642551826022428) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 9076798001593970114710) (lf 12617932860) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 9372081034554964132026)) (node (node (lf 120409073901723) (lf 1135014320159031342) (lf 120409073901723) (lf 120409073901723)) (node (lf 68723570860085) (lf 6862999530218191224862) (lf 68723570860085) (lf 68723570860085)) (node (lf 8265145767599913156766) (lf 129751499767816) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3326223)) (node (node (lf 1351717) (lf 1144052856904466556) (lf 1351717) (lf 1351717)) (node (lf 96718788228421268288241696) (lf 7896161321232462676012) (lf 96718788228421268288241696) (lf 96718788228421268288241696)) (node (lf 9076870067985174806694) (lf 15972810784) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 3350935))) (node (node (node (lf 9740205152083657170950) (lf 3539321) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 7449468967) (lf 8264852997332330070040) (lf 7449468967) (lf 7449468967)) (node (lf 14966972615) (lf 1144037459110920264) (lf 14966972615) (lf 14966972615)) (node (lf 8389566549) (lf 7305793462074738245692) (lf 8389566549) (lf 8389566549))) (node (node (lf 7822230220957885309074) (lf 1116999920441557020) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564839) (lf 7895990175650529263644) (lf 1564839) (lf 1564839)) (node (lf 136354475966616) (lf 14899142750) (lf 136354475966616) (lf 136354475966616)) (lf 139105000128700)) (node (node (lf 10537353364) (lf 1026927929907249210) (lf 10537353364) (lf 10537353364)) (node (lf 106115557187741) (lf 774711499716657192) (lf 106115557187741) (lf 106115557187741)) (node (lf 15101321425) (lf 8707754990291166740488) (lf 15101321425) (lf 15101321425)) (lf 3293467)) (node (node (lf 95119098552453) (lf 85771571232796) (lf 95119098552453) (lf 95119098552453)) (node (lf 11953868501719538221060) (lf 8265006131814288850990) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 893035) (lf 12617515068) (lf 893035) (lf 893035)) (lf 3244363)))) (node (node (node (node (lf 1138823) (lf 3277149) (lf 1138823) (lf 1138823)) (node (lf 11745419427) (lf 1008900884195442732) (lf 11745419427) (lf 11745419427)) (node (lf 1035945575395639430) (lf 1008905279020531764) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 16980484325) (lf 15838740588) (lf 16980484325) (lf 16980484325))) (node (node (lf 96217938927759) (lf 95667176431662) (lf 96217938927759) (lf 96217938927759)) (node (lf 167130062766124) (lf 864774696171208728) (lf 167130062766124) (lf 167130062766124)) (node (lf 14430150867) (lf 1466487) (lf 14430150867) (lf 14430150867)) (lf 974935)) (node (node (lf 13745439023113) (lf 963877533915988008) (lf 13745439023113) (lf 13745439023113)) (node (lf 12416622745) (lf 9150449837458353291292) (lf 12416622745) (lf 12416622745)) (node (lf 6510256157) (lf 1112496871106445348) (lf 6510256157) (lf 6510256157)) (lf 70927023841345)) (node (node (lf 855771350710796430) (lf 138551552344136) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 9298023808194401632412) (lf 9298167911833444024360) (lf 9298023808194401632412) (lf 9298023808194401632412)) (node (lf 13134604257418382426148) (lf 84672327663636) (lf 13134604257418382426148) (lf 13134604257418382426148)) (lf 3195179))) (node (node (node (lf 11074084997) (lf 3424615) (lf 11074084997) (lf 11074084997)) (node (lf 11342749833) (lf 1116998270368809024) (lf 11342749833) (lf 11342749833)) (node (lf 1679499) (lf 9298185936127558189114) (lf 1679499) (lf 1679499)) (node (lf 17114718383) (lf 738671711339446292) (lf 17114718383) (lf 17114718383))) (node (node (lf 10134659219) (lf 878300893584719896) (lf 10134659219) (lf 10134659219)) (node (lf 93091568025198314593337364) (lf 8264852999531353325596) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14295802005) (lf 10335182874) (lf 14295802005) (lf 14295802005)) (lf 8389615675)) (node (node (lf 12416393353) (lf 1135014320024813612) (lf 12416393353) (lf 12416393353)) (node (lf 138001528610971) (lf 9371954881531346681884) (lf 138001528610971) (lf 138001528610971)) (node (lf 105784551419033653416149022) (lf 129754385612908) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3383707)) (node (node (lf 10625756950164884652056) (lf 1117015865977405536) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 12819325103) (lf 7822257251347178405932) (lf 12819325103) (lf 12819325103)) (node (lf 9003074083391570215076) (lf 114359544709146) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3408183))) (node (node (node (lf 13355786375) (lf 3359091) (lf 13355786375) (lf 13355786375)) (node (lf 7315365933) (lf 1144037460319125600) (lf 7315365933) (lf 7315365933)) (node (lf 6376005711) (lf 9298167925027583557696) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 7305757420083579682852) (lf 2023603) (lf 2023603))) (node (node (lf 83418980840616371454885892) (lf 878297595318222876) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 417831) (lf 774704902646890524) (lf 417831) (lf 417831)) (node (lf 16711950551) (lf 13154312260) (lf 16711950551) (lf 16711950551)) (lf 8658067573)) (node (node (lf 8043618171440365453450) (lf 878307492533633076) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 35738221977645) (lf 864777994706092062) (lf 35738221977645) (lf 35738221977645)) (node (lf 9371950412022486253726) (lf 8707502788712033533960) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3277077)) (node (node (lf 29140078338083) (lf 783709907710230552) (lf 29140078338083) (lf 29140078338083)) (node (lf 12953567420) (lf 9371900847131911159852) (lf 12953567420) (lf 12953567420)) (node (lf 2040039) (lf 108862657576996) (lf 2040039) (lf 2040039)) (lf 3178821))) (node (node (node (lf 92919001391241) (lf 3391869) (lf 92919001391241) (lf 92919001391241)) (node (lf 7449468943) (lf 774702703623634968) (lf 7449468943) (lf 7449468943)) (node (lf 14966972559) (lf 1135043453861691464) (lf 14966972559) (lf 14966972559)) (node (lf 7852433461) (lf 8781713136357328388164) (lf 7852433461) (lf 7852433461))) (node (node (lf 2080579607) (lf 878297595452440606) (lf 2080579607) (lf 2080579607)) (node (lf 2023591) (lf 9297942725255005323292) (lf 2023591) (lf 2023591)) (node (lf 1007707) (lf 16577822828) (lf 1007707) (lf 1007707)) (lf 70927023726687)) (node (node (lf 18144022454287) (lf 1144021520219095098) (lf 18144022454287) (lf 18144022454287)) (node (lf 139100906021045) (lf 8412490009113151242280) (lf 139100906021045) (lf 139100906021045)) (node (lf 7181475939) (lf 8707863076682223829000) (lf 7181475939) (lf 7181475939)) (lf 3440927)) (node (node (lf 125906229436549) (lf 1116978479159509020) (lf 125906229436549) (lf 125906229436549)) (node (lf 1026937276964839618) (lf 1144009971320029230) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 876643) (lf 129755526299716) (lf 876643) (lf 876643)) (lf 3178833))))))
set_option maxRecDepth 524288 in
private def p28934 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x162a1ffc3eb07fd10161f5840488070fac20141d585660752054c08d0151029604680a49d37023474d44d78d4e135a053c481014d3e7623a8f9c99231a64648482990ae20a242cc7e10e8516d641688588b5316a42da86689fc71bfc3194fe1808608127efc05b00ba0c0a7eec5f10c653f6e76386128e971f5c3a5408b884e122a044c089002a022a7ecc6eb0a513aae17286511d561efa105c23d0605080e105801b0405029e04680630506029a7ebc31b064a03ca7eac19106053f4e12083029fa31cdc3bb4ef790d61aaa3e3c2e50fba1f1a3b9c87b0ee5206e77b881a9f9f00fc11f820a9f9b0fac22984009f8b023428781971f8936e66e581671b713f2e1ea86e114813f261f58047080539e63708e789ee7023c7b9434585620d127e3c98713221c844c6481f903e215c3f24fc582b600840524fc38d9e1c525d1cba3173e1c845d34fc18876125a7dfc16f02d636d27dec91112660a544964fbb8dd629027dcca4314761c8451f4fb78ae614a27dac2eb05111dc63b880db10f21d627d9c3cf053d3ec62dc82069f5f1bac30a483f90e220fa3d7c7d70f5d3eb624f866890c321843284fab82a200341254fa981aa06f27d3c02304091e0641887809f4b009422848478a4e3dec400475b908e21ec400407990f61d6a03bc079000201da3aec8690eb93e8e01c8df89f431dc443c87de902321c44084f9f84320a222c1c6690b0e160c2f6434385620d0a7cec08d00b202b4052478d8fae1e327cdc6070c0a19a27bcc08d1ef13e661f5804108053e5e1ef8a189f2b081c16483029f27095430a4f91805611427c7c70f0ab53e3636583429f170fc43344f8790f63e1a7c4c271053d1f4e43d87d29f0f211c30a4f85864a0f627c1c5650a513e0616480f89eff3b0c4224f7d88563cda3c4c8570f111e763ce88790f4d3dee43d881a9ef302a40558f7780b202e27bac16f0a513dce060850f02b53dc63d688069edf1a9c351855e9edb0adc103477590ae1dd27b5c041010d3da602f841c9ecf088c1444f65897e03d27b1cf5710413d8615a82b3005d2136416884d0c293d7e2e7841c8f5b20b43d64f5d848204e40434f5b84223a2a7acc571091d3d5e416884c8abb011c20245598aba110c2ac4f55888a112c2ab4f538c7a18dc2284ee98d460f0c77447158d461c527a8c04108093d3e15780e7063e0b5a7a6c5d1044d1ff63fe84349e971f84400474590d21d12787c38f07bd220e78788829e931d3c7a3c87b108d3d162f584f49e8713842af4f41877a3cfe19383e086730aa40a283389e7b0aa419c4f3b910a220a79cc2f907c13cde05e814c8fc321ec3f04f3585fa067a799c13b01051ed643887b49e63035415f47c9910a1f22358c6990d613cbe0818f1c91c72374471824511b13cb62d386689e57069415f4f298d46151438a82f909ad3c9e0688ef19de20afa77dc2a70ce63bea792c4d10aad1eee34487ba9e470eec1f04efb8d320c3477d4f2184860bdc1f04f1f83ae099278ec6990ce23a64357880d9e1e20323ddc61f0de51cf639e87ba857f0a9c15f4f1b80da050278cc6a30d8a1c4278bc38907bd3c566e78dcd08463742789cf0502593c461c383de8edb12542bc473b8d321db439d88750d5d3c3e442886a9e131a64784479990ba1e62786c08d1e17125405a47bd85621b441a3473f85ca1ef439f8f0990d61aba437c87110dd3c1e06881e31b453c1676e88749e071e6442e88729e030abc18d82d69dff188c1334efd862e1a64153867303c63bee35782bd034b1ecc43641a183420be40d24ef982d236d277bc87b0f093bd633086f28def1a3437b47db8e7a1f6a779c3bd07c11dae438876a9027204c420c85d10813bc6776812a90bf1cfc42f86509ddf3b443b34eed8ed21ece44087b29dd70bb4174808f011a067a774c6d10e293b9e39f87bd05c920ee442883a9dcb04ac753c2e51d4e1d9a771c3bd1d593b8634882d8802f023400f80171dbf021c0574edd8e761db274ac2b11d293b6e15886a30da219a216ac2af05a90b6615782d89db31b143794e2984e209cc7144ed78276021a74ac6d11d293b561328385040d35ce2058d729da720ec44287969da322144064ecf8d8a1c4a146cd531a9e108c6a8428b85160bdc1464ecd8ebe036a3ecc1d1044d1d7e3f286fb90ae1d7a169c2af05a51be637d86550df10d06158834087c70b9475387d887bf0f8c17483de971f2e4c5c68721171d3b2e1de87149d93134420d4ec790921f8e43487e298630bdc1ed44cd8d3e133220ec3ed08390e9e1d383ad076a30c2762c08d014d3b0e43c879c9d83215c40f4ebf87ce166401d83f88f471a2433447378e6e1e8a75ec7e70f2720b43c94ebb8a1619a23cfc87b0f3d3ae613e80969d6f025c74ece9d0f3d3ad601d822f084a3ace02780749d6317f413982469d5f146430b4ead864a0f82407c4c90ca2203c755c88110c11fae43c87ea9d5317dc3094ea7910a1ef2752c055012d3a8e11f80849d430f243628e968e9b21e43a64e9f90f21dc274ec87b0e9d1e4643487909d3711d40534e998932132274bc6a30a921c5274ac3c3068d0d161e186d106893a4e24080aa8c831a8c3208e918446175a086c4d7021a13da747c57d0b3d3a3618382a703d20d7c15e4c918d3a1a7c6484e8b8afa17120f7c1ef03ee00ba355c6990d55) (ReplayFast.packedGroup 6 0x43ce3ab87fc9ee7065c7b94fe99fd21f0a878c00900e92166212803510b143be08d80f89d7b3af40f5504588ce4112876c74b00e943ae0cd80a490b33ad42cc8858a1d31f841fc45818b0219a2873c5f704aa3ff430950e5807616641fd50e380aa11a404a50e189aa106a86fcf470f09424642f9090a06f40dc22850dd84a23ac286dc5f704aa091a869d0d307ed436602f8862a1af017c3ee50d589623cb4869c81f2051434637085730a59433e3a68e8aa19b0c3435650cb85fa0a22864c53f0ff22062863c7e50fd21bec3a590c701b542fe01c804f217d431e0038072a18b0194431c3ed10c5430e25383f6a18302f484443c38da20f0c38943c18782057a85fc42520b21d0c85ec7e11e5b00e479650bb82fa06fa80bc27f202d41be0c3856720dd42e63b187fca16f3b0421a50b5a0524184859c757104542c67f98e9d1d4942be31890ad8b6a1d527bec04d1ef942ae0bf8fc48b1308842c481d4a153166482e4fd384723f4a853c13f026e0c0a852c5012112159c74f8ff8a14711ac3e050a1863e0b5a84fc763104542761fa8988a1370a0c1428302a133066c84bc19d060510462628410a053159c814509588fe1142849c45102be1b4c1a1509190fa1bb2847c7451d6942360f9802ea11716e42ae47d19e7a1f4432850898302141c0a64f81827a3e02843c2851ef142162fe8246a107018403183029fab06547ea5081816a022283fc6870d6a0b5283ece990abd41ee22b9022a03314040bf9019029941e60118206a0ef17643215075827a04d41815073824a41c63e38816a0df4184836c1bf20d71e243a94ed7807a3b5a834c03f20cf02d4041506580d20c0a830c46d20c13df60bf8f7d0129418e05e80daa0c3061c04a505f899e129282ec5f10c25416e13f8098a0b3048c0395057a08a1d3a82ac5650a490cd619a83371d55414e2e9841ea0a3187c2f6503388ae40ca040c03f0101413e079869301e941361dc83daa09703cc07a869305a93fce2fe81cb1fe541262c683f8a08f1f1441350458bfa1f12821c22900e941063a0903f8e9a3ae27b2c0451ec93f8622b8fe0a07b00a41024eb988de3ae27f0c5bb1f9103f67f082d681ef03f400c80f6a077144433450398e9a3e3a81bc50d0cd140d625880daa03f010480f50338b623e62796c4b107ed16be2d78f2ca0630f1c389502f8b3e20dc3fa502d90821efa7c7c46f1f1d40ae25c84bd0cd140a627d8526a04f16cc10250258082408e25f84009f433e8480e4081847e0202810c4a10191407e02f8082a03b02f40b4814ca0370c0c089c10f022600ba80cc7750ea6025280bc09b1d3a091a80ac68f0985404e37086189f433e847f650118396091a807c6670b7d40362e78418a0171f7c28087c0a0131b8430a5007809a400e12a9002a00b134420c500384e240043a78096a0031e7c2fb82710f8a00441234f5d8bee1f1242cc85907f13ade1388eb71eb93ffe21283f69ffb1f044224ffb9dba04ba7fbcff7048d3fe640c85269fef1e943fe45cb83a6172a7fac85710793fce13f82469fe313ec3fe414f8a02053a444c7d111113fbe30a85bd886614a22d6c5ad0b7a19a21f1c3e307ad3fb625883fa8fb71f6c3284feb801a07aa28dcf470f8a146c30a4fe98b6a18c27f3ce9f0a02053400787c09fcb03040ad4fc5809a02522e5c5ab0b96162a7c7c04d1d713e3623d806501553d7e3a6827101313d762fb827104913d6e11f80869d93156c74cc6d107860d0a745c27d1d49223e0038094911b17c413e8632910b01943ee488188f60194052487f8e9a025a43dc009048d21e61388ea490e309c404b410d8d4e0432045c45d011521a601e8f5c90cf11f47c748658d3a3d6a431c4771d91218634e8e8a8b8f1a742e345c98d3a17222e1c69d0b85171634e85c487ef0f9c1fb43fb87ce0fea1fcc3e707f1132634f84c890bb1a7c74c46ad8d321ab2357c6990d5d132e34f84ca8e0f1a6c38347098d361c22382c69b0e09105e1f4841688230fa4208441587d21052161c2a705850aee15382ba857b0a9c15e42c1854e0b02209c3e9082520c61588f8c8fef11fc7e247dd88f23d7a3e8c7dd0fa11e6e3ee879a8edf1f743b747d790e21fda3b2c8710ec91ce63eb87388fab1f5c3ea47a58fae1e923cac7d70f291de63eb87788ec71f5c3b147578fae1d5a3e2c87b0f89004e43d80128f1f21ec3c74815906220523bdc8310ef520de42e883690af22044304851910221fa41ac88110691f2e44087ca8efb22143be482d905a223a412c85711191fbe43487ee8f8321e43e0473390f21cca3fdc87910a11fe643c88248ca3219c32847f790c619423fac8650ca110d63fc84348fe71fdc21a47c58fea10d23e1c7fb08691f063f9843485cb1f1417247bf8f860b923b2c7c105c91cd63df82e4820b1d9408240138e6a004a39cc73900251cce39980129d4b11a47524f5187d63d42767c6a31d9d15761f5855c9d971a8c765415d811e05720acc08f02b1057e047815e82c3023c0b0442187da108220cc3ed0831028e04680a29d27023474940ab811a02aa388c6a30e210d1e15883468e331a8c38c47138d461c4a0adc08f02b512961f784a488030fac20047178d461c5a064c2b501910b5e15782d69d231a9474845d78d4a175a746c67d1d19107e1f6841e88370fb420d458b87e2)) (q (ReplayFast.packedGroup 6 0x48c06c526d809e462a85ed0bd221949ae22e8427237942a612e90a8a1ab05b486a442f815a10ba934d0a7010d499e238841aa1fb1ffc3a688010f3e09c487e8870a4cb1e443d052639eba2002244c45f09114986268900ca46b117c91a525f809a418292ec4fb0a513e2e1f78f8aa1830594860525b8b1a471a831c16520c547168e2808aa4b301c400481ea8913158c24452578b72473a92ac4d90831494e1f484fb08ca1f02928c58d07fd493622b924ca49f40e43ff524d8b62100a8d3c52708be3b048d3524b88ae16c41ff524980821002888c4632222443275ecebd07f144ae1388463091644ac923c80100121e7c86d52358ad612228afc42522bd1dde0c3846d0ace13ec3bb50058bb24012876c4632219433687687e89f3b13ec851442f80b23e748b2842e901b0404866880d0999069691a81a522fd491606081589f7f19f415f435b8cea0d6a6dccfbf1b71490e2998130a4831a4c07690a0a47f0c5c356523d83d20af21adc60f0d7e0d6c37646b1862e1ac291dc3231de548e627480f2a46f19e415f52358ce60af2919c31b24631a3416a522f84b23752916ce1f245709646f452298d7e3cf2913c3c70e2d489638f92238d721c1a049c16701254886428886ca3cf11bc8f3521f878e43ca90ec6c30e0d014e18e869103f20b62028c05100a61d9290dc32105ad486679d8796a2cb0f148b24fd189c6230a799c03d1e651dde3bb853e829b1404199814d1fa2451290bc38b07bd4406880829ea42b0f44372872ea42715842ad5211853a0c3c14f520f86760a22906c2c5047a0802905c74d10e1482612d91caa4073e3c13e9202a40f118c438520590e2480e880829ca40315c424651ff87960e6a8fec4490c8547ee31f864aa3f30c8c1f051458bfa45128fbc329048510c60278427086147d617e8242886310c404551f38c6220bc12351df80ca201c8ef85b5086618ba8f8c4772009479e8f38096a3df433c3ff51ed889200ba8f5c051030602528f4c13b01113e9e00a8fa6a3cf1d542da8632905f1e9442d478388e23da23bbc82f0eae0252218d10b00e910be02c8e9a82a310bc0078431029a0ccc3bb873704950536199816b02a1024e0bf81c30f0a1e0c3b9874d0132024c21580070299479611f91e3859608028f0c1751ee5477e23d88070ffe16d43fc85410a7a05f426280ab084209ac2e08634a3bb158c8edc45f0919476615483af0f8d475e10885c78afa171a8eac38d0df1474e0c28fc4a3a311842464f91811e144c19e8f90a39f114c7e445fb8be217ec81751cd910e1c1a8e5c3cf0545466e2bb919aa39314040b3814c9fb305bc2b384fb1fb1471e12a85f7091a47163ad8612a38700d421483f6a38315f42fa8ff510c146fe8908860a37b013c20a51bb8d9a44d28dcc7e71eae184216ec657098504c6081885c825304c416e8128a0a701a4829506580ce41928dbc07f065205028dac47108e6135a8d9c8770d5d446688c8072a36304ec27b410d821a13b28d7c04f084a01ca8d6c029003603e28d5c4d109d946a688e82c0a34f201424451a584561cfa8d1c57d1d554686032847b0835403623c900c9f131eb47c4519f8d5e20d44364f919f22057a8cec01520f1466e2398496a33311842455197834a0b028cac04301f2464e0148206a32313148c7c46922bd46364fb89f907ea27f2607c54906d30f2438b43658d320c6407f876486b30d941b48359181d2ed65da834f15b20d2c56e434f976a0d3c1aa8bb6977b019420e4bb595b62ed41b08bbca30303b48c041078216041c017518b8852462601a8072a30f118c04b5185809a01546a85183822200ba8c0c69305b1026e02a8469013545fe33990cca2fb1f2443e517b88ba122a8bcc04d00e945de033841ca2eb010c0795173853e440475251719fbe021a8b7c5f108c21f022a1c17d098a150a8b6d159084642f685e8800a2d713ec22f87c4a2d3015420a5167878a0a228b2c083010a0864853516388ea125a8b0c6ff0a81457e02a8412a03b140480e47d58faa208a8aec7791045456e1fb881f0a4d4566211910c827304e4163c2c701e5455e2fb824aa2ab013c20951539e960fda7bec12302ca02f406d87590e9a3a7c7be51518f321fd28a7c21104651da62f282048c9f19bc35544c982020c2c09587670ed23b443d984c90c9e0afa8a6c50f02b9452e0178f61043e0c0a8a4c6c70d92114283dc04520f51c161da8704a28f00540118208a28b09cc1245143884612228a0c6730d5d44fe3618f3ca27b0e1c1ee513b80ca11ec7624e558dc2395289cc3c70c7e3b3a1ebc71f07560f5a89bc6390e2d44d67a98712a267114c7cc5131872a3d3a897c0ff01aa04aa896c42d1006122a895c4630916444c04b50f38d8a1c527c1c4fb1f0506260c4850721e60252894d1070115449e7fa85c4a24b1f044228614a24711147aa855507921c4a890c1cd042a091a88fcff510c944763cc87b687830f047f250598062416288dc0bb01f144668858488a22f14042935115886a3b0429251138eae2022888c7ff0e9a3f12887c17f012944362b884888f2b44243ca884ea2171d2c4045109839607aa883c7ef1005441623f8556a20714043e25071a0e21322880c74d0f4d43fe138874d1d863ae487ec00921b543ee0108086a1f3143c0d350f78b1a3db287ac4bb0cd1) (ReplayFast.packedGroup 6 0xfc11f8ed71b5612c412a803904d60fec2c6816d01be1ea414f83d51c294b661ea856d0385439e6b38e0f1b02381470891c721cd4b5e060817501e9439e6f090e71c214b3e929921390323f62873c4650b320f9c27d90e6a38f374402c8ff9847e3b5c6d585f724a63f9e27d856702da12c47fc47d99faa027c3ec4d679b020fcc2148d6705193ea6280920122de1ffa105c23704153db69008fe70ffd037e03c879f21b600340e48f6d01bd359e2118d811ace11fc0dc8dbd1c120fcc78a84851bbe439412e8599007601642fb81cb1ada2114424884b1d861e443c49011221207b41358229052a3de476b817d1b523e8e0b28fa8890b108c1f98f1500b200fc11f8ed7010e36a408d816507e6108c7d182550bee471c24292cf07ea184c425878924254b3e05e816501b61d743c39213838e0f5470651c78bee108c12a80bd02ca471c7ab88071da5471e1f984231f46184c1fa80db0df62014769c48d111315d470641b9884611fc70483f31e2a065c2878f7904d63b4c70584610be206e46ef90a9108a3d5c3fd88070c66123437e92128373108c70485f108c209ac287819700b211fc1f983e7011a00fc11f8ed7010e36a408d813f026e3e8c12a91c70b1a0fd49678267111218544228849109e3d5c761875d0f5e201c86d829f03721232444c34908c2050c29792011002201c3cf87c50f5a16d412486bd053e18cc1d28f3d111248928e3c2550be2118482e91c7108a15843fd855b0dfa18ca967d03d040a058401683bf22953b4e13582550bee3b4c6ef8f7f9efe35b2769c23f2599359e21184291b024b3c6b38d771da635d296ac11b09e53b4e8ed880107ce4b4a42dc25504e6216c8e3829d2422475c769914ea5a717dc8b552cf884610a46c083f307ce3c547048e0723b61ffc9678dbd25a317dc95252cfa3b6201c3d688010ad64b3a966c059007e4b3404352cf9e8e117c6738ce300b20f9c2fb91c70f8a35b42ca858f0a0614146ef8857007e08fc41e8087259e382c24092cca59f0954139885b23ae0a72966c23f00b2421c14192cb8ba21f62843c13f214e3f548434d819b024a42842c27304aa42127bfcf7f20211dc609190c102ca02f43b8453f8302141c29f52c985464b1e7a387a88f971f2c39a52c382da4b0a8bac0c102ea45d2961c4b120514a4623d8065083a174c44280b922cd36066c0928d9c224546442847b1c2633ac677806d00ca10742e0885b10c6383a842d0851efe42a27f4c50f2521216e13982550be20f9c2358fe90c62140c282885310b63d1c3cf87af2152184c7589211053a16542c781cd22a208ca6c0d1f31ad135b62cc8d6b84ba184a6b4c42908f6019420e85c1110a35a46b58d8510c617f46c08d7e9ad30194442886308f6019420e85c107ce35b494685f108c211ec032841d0b8235a41398631257316d44039200a51b17c49634d8188c2476c40385b5258135b66b692c31b01459e4409167227547ce23d8065083a1704442928d257238740e5825108c217f413991f2a5734ae443192caa573117c96492b91bad4b2e70c8461257317c413992b921514b262cc845f0ad6471a962cf4721514a3623d8065083a170444292c51baa387486c84610bfa09cc9468e16a58b11ec032841d0b8222149628dc91bce17dc86c846104e64a346f152c588f6019420e85c1110a00fc11f808710c60f9c2fb92c51bae374c963c46104e613ec7f452c58bee095408d83e72586386409d846104e636b4318803910a6216c2da8f4700f21e7c3d7880720ba3ac414f848d07ea06e600681b901b54b0e2fb91db22d62002960c2730c614afe3ad91daa57b0f5415152bb807e099295cc6310ff62112946c631251a476a95bc57307a6070a95ac08d00b200fc7b0508d83fe423281ec01920794ace02590431f4d4ac60bd929102f143ae03090eaa55f065c74992ad80420582955c6a50d4e01942104d838ac615bc6c14d678852108c6b3413580c2066c26980bf026a046272dc5630ade396a954c6a5084142160e59084a54f119c8aa52a588be4a8e28387c0a14713ec2fe90a2a5430ad4158815ea53f108c245517b884645ea94ec02101494a6e060817500860b2c07d503b8a2640ea8edc56b23b53d2e1fb8f4b091d4a6621d844b0c514a5e40091dca52b00740168200a52711fc055529181820582947c437088a18a21cdc69105a905561cd815507454a363fd87fe9fc711ac7f150198596080a75ec03b1d7906262368188a003059c80c4fa180723e8275bc2551d6d203612a900086b319cc406414d84a605321a7c359069d456622e9158a25f0c2c89750a582ce4292938c03924e1457e234915e834b0c340d2415180220542945c66f0d5d46ae2bb91aa9efb00c47be4139807a04e289ec31b22793fb601c8feca5130eec7c25225875648928b4c46922d148761d8921ca2830c348a0513f876244fa82fc50b20bd408e02290229fb73f6c1fc523388fe06741e380aaa3030e249195131863e4602302c68d2261172e30285ca84970aa415585fd04954a1e5328a430e52299a942d283091503f607e8202a5073d2c1fc52818212069a93fc3d5053d49f618d83e0a4f708fc044527989f614fa8b0c56522c10b1e09e82c6a0d304ec83451e38086478a93bc56f091949d687e9200a4e712c48725271855a0a9c25880dea4df))) (q (q (ReplayFast.packedGroup 6 0x1646738ced0291339e01f8f5a9957015c7084bc38a0245ba17cc2f921952eae2fb81051fb6211400287979d86436a2e8c0c5005d12b615782b3040d0cd67b8829c80af32ac3cb8e0908ba015c3f18803253d015e3cb8cab1c12339c6f280df00ae0cd46f2845d00b23a4c141828504ca09446ea8cfb214e12b45a58a7f048206bc1f08bc2895b3b5c85e8dae80af1e5c06f8ce71bca015c19a4411838a0f5470f43359c3a4664136c8010f3e08b60e590dc80af1e5c6738de501be015c04f811d84ca094450d405781be1e5c6738de500760fdc25383f90b1a32ac7048dd508ba016402b8e170ad648d440087ff0ee6047417582f7047217447a685ed0036021c70f83e109d60f54623411d8ff21fac24080591d8a33ec6ea811d048201fc7ea8dc30a7e13140a5c5eb09e504762408cfb1baa016476b8daf2182370c7ea90870d6a17b427985c10821015e02c817d1c12379467d819b033a065c7e98dc3023a08347a681c904ca094422e929f1002015c76b8dae80af1dcc01d83f90b36164c1fb8cf919fa0f9c2568165017a052c009805716ee08b419a411d9c1233ec7e9848100b23b14181845d253e20043b983051bca00ec1fc859b0b260fdc67c8cfd04ca094494e803d00fa36bc5d58a7f095a059405e826d023a0cd40a5529d99f649a2673cce70c9548662e08cac99cf00fc3cb8cfb00b2339c1418285047e49a2673c4810f2e37546558e0919f6016406f8e9302fa08fc96592190866339c70b923510021dcc76b92cd1b5e3b4c6e15219847e00fc22e8cfb00b20f9c6738e17246a1ffc9518dc3032a49a2673c23f007e33ec02c819d24d108ee11d823506051e5e06f8ce70f2e4862948c17502bd486622e929f10021f8475f806d100e1ffc3f58255199e334c90c4cb7840a081c16582668f2f1e5c673845d07ce4a7c3ff864b047e00fc02c8087010a332424092cd029236d49688dd28f2f339c9488cb68a6f16d43d6879f1e8e17dc86d87970f8a00246b685370c651e5e2fb8255020a436c14e92110012073411984150f2e20ec8df529188ba4a7c4008f47047e00fc02c80870c9600fc1418285214e0abc15982070b1a041265bccb70c954a360848302996f01647498481196e3b1265dccbb0a02367a65dc19722d636b265bcce701be4a3411f80591dae095422e929f0ffe1fac403880103ae01b465d8cb724314a3611f803f00b2021c08d845d253e20047a381050b1a05f424088090f1a1ffc3f5880703ae01b494e8207055e4b340a49291037e4a340b28cbea53b08fc01f8059010e046c22e929f100209540be848110121e343ff87eb0f3e201c0eb806d03920acc8ab92cd02920aa494692918aea15ac70d528d84aa48640df81651985339e65580df19ce3cdc6ef4ce79956373c6738ce300da037c0eb928d253a4a427d9c25f1f654a7611f803f19ca0164141828524d14a360eb8cab1b9e339c671806d01be4a34948ce0b2332201c42dc7ad08c235b42b5885aa51b32ac6e7805909023a4c762928d047e00fc672805923b6381c96d8086a51b17dc65583e70ffe120411f803f19ca016496680871b7a05249528e06826704cc05f8118a43316d43f0879f1e8e0f9c2fb81050f8a185490c82731ada3ac431980090a6f14dc20952198d7a09542c785950a320fdc0008413082a47ce24e8ff5237d471e2fb8259202144b640385b5195940d66e48f379d7e00ec2cc825d0fc644b47ed4d31877e0a22656c5fd258132ae86b864a81bf037c79b8faf195632b42128d30995710a42118caa9f5f11ec9554f3781be33c435386a500b2107c2118ce88f2b09743ca81049d5316646c0cf57020935a60b38035024602f481a4d6784be3eba242c47f032e4a740b041b98bee494a082c2551d51037e06f81b92522041206fc4850372037c3f38f571c2238146b48d811acd3b4e0b28f369b03383c676805900da075c01f823f010a021c0a48e1308ce35b62f885b50f5a3d5c12a82730c2a18cc318829d053e48449129219229d35a60dc84851c0a384406f87e71eae471c6b3cde11ada17dc7084485a51a06e61f984290372121414647918a021e42242cd69037347cc6b3842301be1f8c40187e71eae0fcc78a8e0923b6381c0dc8dbd090a377c6b6842d1da5037e06f8ced1acf10a42118ca319ca0fb495a8cfb1992334444290d90b3209746818cf5257e417206fcd811ace037c082525987aa4b2480950e7838e206c2964fa384e618ca7bfc8211eae404a424c5f122491f663a292588f23059c29344b59faa17443ec41059aa6109470240df9b02359c7028e1121ce037c6df81051bc212d48724509850a067474944b59c22374412e8599007601642fb908503963dfc6b68e1304d621244258e930f221e240be819d033644240f68fd3052a3b5c7d18daa820b016401f823f010a3b5c0438dab023605247098dd102ca33ac67785f1017a0f9c12a850907ea12d43098845109e3d1c76187fb0f5e3ac40e781048a1309542f880bd00720f9c1fd80db0b2a163c3b0875900f21eb42da87370209052623f92db1ef20a1414190a6820b119c13991451d621f043189211029200240e685090816041419a52db847e01640ce809f2596429a06fd0e708fe359c70881971ef209ac06f8de11eff09742fb8f7e81bf439c23f81971ef201646b38e111ba2) (ReplayFast.packedGroup 6 0x33ac6778e1122aa46f4263879f0bee09547ae91bf0a0a3fd21b8c0df023a015c6a980351c220fdc25383f90b1a3afc6f081211c1e374486a8dab059201cc03a811b0452465415b82cb1bde09541e786eb1fb205bc3ea83708593012c02787dd1c090486240811d00ae354c6e8803519e233b470880b901be0fcc0468459194e1f9c3ef87e90e6e20b43f5874b059201cc03a9059024a04841178dab1bc2172c9308e0522aa46f465d8817149216dc66584bb1f3619a428688a908a1332e06188ab1f3640da40bc62b0b2a219441d8e1510d615cc3578816997714bc78e8e15196f15cc40b4ca7823a120402b80b921d618ac6a9803519e233b46758cef1c22037c1f38ebf07f20fdc7968de10b1a16542c784a7095236ac9308e05009e05243a187410fd646f43cf85f704aa3d748df84ff1fe90b26240800900963b1413590da8293010c03a80730452046c8ca82c90292008c65b4c9da0b2013c9308e04977b133c33440c38186417a5d5c4fb1eb9205e1ea86e10e611f6e8ec88168b17074c2c547358bee3e4a397c229040d1a5e2ff8601205d146e1ea86ff0e5d123e12f86eb08b717c430a43d984be1bac0b78fee87af081c01480fa876b0f3c1398253053d092607d80290411059641b859e823b015c06f80b9023a0bbc17d86970d421a8c7d78ca7199a33fc64e8ce9006a022c22e804f10b210c440088070ffe200c66a822904621f843d687eb0e8a470c1fc915524da4164253867b0b1a040408d8cbd232a0b2c66c83d9079e3ecc5218a3f076a469208ec11d01be059481a8165023a015c06f8f371a9600d41eb82491bcd0f5e315805701be3cdc6a58035199e334c2fb82551fb6146c4428dde82cb059422d8dd701be015c6a4811d07ce331c665846123321ffc4008f470f3e201c3d685b50fc2470c01a83f90cf6163c2f8825504e645143e08615053e484431986bf06a2126c3ed83d688b7059408e80570172037c247873508b5220616491948e6b00d439a824988c24664400880710061f843d685b50e8a470c1fc867b0b1e092242dc47b17791cd61358d051a0217dc12a8bab0a36382c032853788f6459c111841c88b7047406f848f02ca015c05c913b08b6022c8cc8e0a88b744ec01a8801100e200c3f087ad0b6a1d148e183f90cf616342c7845b002a008c025888120b201d422e8229196e09246d8445b806a20043f083f90b1e470c33d88030e8a201c2da87ad1d8a116c23f8537049317c43f091c30f3e3d1c1f3825504e6092c86d8249195a1f1430a9211053e448400486bf074a1a7424d918b10ae048439a453787ce4b4c70c448f82ca075c08e805701be32946508d5923321ffc3f588071002118429b885a82cb047402b80b901be18ac0b28cc71a92332c247826b0bee09545d5851b110a373a28dc58f0b2a00d41f3808b08ba10c440087ff1e8e1f843e287eb0c2a470c24d86bd223e46f2247c0351996331c240862b07ce44ec7628dcf002a008c045845d086220043ff822904563d1c3f087eb23860fe48de91550cf616342c788650932081441e91c1049e215c30a86bd0f89059602b80b9023a037c28d826b02ca221465d808b091d32ee24083e71002200c3cf87450bee436c00490591d1e005402180a51b5232ec22e87c49d530b2c8ca4e8f806a20043f083f90b1a470c40187450f3e3d1c1f385f704aa436c30a80090392220422e85190f89059631588851aa2059422e9247253d146e02b80b90902047406f913b1d8a3de400a8023009605f431581650a3628aa444c83b1e11146e01a85f704aa3f6c2c6851b11021d14401848f9112123a440d05900ea36a41148cb68a3709542fb803507ce022c22e84311002202414a85710a361e340e1416587ce32946508d5108ba4a7c2fb825510021ffc3e08f470f3e1fac0828615082610542ca858f0d7a47ca08ec0570172037c0b2811d1bc9059602b8d57006a037c1f381d702ca387423091991002201c3ff87e10b6a0fdc1fc867b1c3a33e467e85fd04e632b43e086330afa126c360902e837b20cc2cf416580ae355c6ea80b901be12040de801500863b140528daf04d605920dec0571aae02e406f81bc90f719ec208ce8f10c220ec41941bd89023754754826b050a06f46f98267079e094c7cb41bd814e120401a8cfb037a22040528e090046018404584310606200411482c50fc2412410341bd806a37540b28daf037a065c94d8e17094e15ac7a541bd859605f401a8dd51b8615c47ac81671e96200440484a70ee61e348e481bf017643ba0b2c17d024605946e181971c2e15ac91a88090f1a10420b2ced302ca048c401880910f61d143c68077052e06f2769c48f0aea387a43dc80110061dcc3cf87451da64164219887a9d5300d4762913b0046012c704808b0862200440182290fc21d141fc90590b1a32dc6d7405780ae33c402b80df1d5233fa29bc7e11d7e0f9c13985369d533ebc674845d253e20043f08ebf19aa3d1c35086a5020a163411f85ec9b0301647994d6d9b021f9a655c6fd0c8514fe28390470a7d052684d8e932596425a02bc0570292378465580df1d7e3aa43f3414980ae32ac8a8803f00b23a8c02b8e051ba232ac02c81491ff2383a0a4c0571c0a075c655805900da037c29781491c26119c11f8ed71b563cb46b687e69eb70e44103414980ae)) (q (ReplayFast.packedGroup 6 0x3a7412652c78e9a1ffc90052938ee61d34447529180be10742ee8084a4cb43740cb848500c634c4054524f832e156a1ecc571240220047bd8f4707b147fe12a827123674024963927ea23f0164949461782fe438a2dec5bd0c2d1f5612887d4a23b03fc8ec91b2976b0af488e8232960f0c2c06a82c0960b1a742be911e869f2ed41a78b0716060d345824b0786be0d4c583515d80860b2c104410b8212042c05250218e3629020a9cd7d14bd0396087815301ca408283ccec5078a02927d5c03f20f2021a769c5731da50446251811101911e963bc87a51f5544a63b9879f22ba1f12696c2871a593e96894926a9edb0ef41db86d6998b02342408fa51d25197e214924f233110ae3ce829c85671bfc685428785660bcc1788289050e10ac241805719ba32e467d82550cbd32e604692ea8cbf0acc681842b19f6120c143805719ba332405c8ca32276339496984270b1a4b2c9668cb8856710ac67d8483050e015c66e8cc905e60bc417382f505620ad424085f705663dc40be865f22763b14672805908ba328c1f4808b084e20049658f471eba32e427c8d671eda335c9488cc48cbf023405c809d24c90ace2158cfb0bee0954241828700ae337466482b1055e09ac159865f19a209948088ec3108a1e9c39a8fb3053e1b648ff8cd68cbf10ac241828700ae33741f5808d05e20b9c32f82f5056a4ad40238ca32296022c0328ce4856717dc12a82b3055e20044038f470f3e1eb430991c7053a16346688229008e081a143c28725eb09c46584f7784aa33ea143ccc905e60bc41438483016a0b9c1f08a2907aa342a2ddc2730b753dc62408f771d2510ae2158cc91a161914681846104e615d62ba8f7124fd42f606a81c69eef3ddc05445bb84e2345a215c42b04a6335a215c24f055e094466885bb19ba10ac2148fcf194510ae2dd8cdd25ea058c66482b3055e10ac65c804325f110ae2b88039217a12c4215915a8b77011c13085ba9f9f09842d98fcea5f316cc104527588c649d297bc3cf12654bd617882e705620abc1f08398a5e73a748e352f1884e4b2a977c42720b129be53781b103522c6a537caa1035a29ba950c74d0ffe118c90050f985e20bd415882b502b243e495045bb85660abc2dd8208a5db02543a687ff21d93ec615982af1f6145b622e916c890b143c24252eb80b24992974c0bd20014b9e07a831f01f53db60b38f6ca2df002c8b752e58af213da971c8451032184c293858d094e1012970c0c1067a4a4293cc16f24f14b7e2b38e88a5bb355496dd0dd1a8d4b4e2f891c4a5a316e4966c045097e1012965c04f0116442c82c52c98ab613642af5105832e02aa82fc50f032e4412063c0c720bd4b0619e8ff4a57f0cc40b052af8396471c8ab826b06624ab405545758aea1232955c50f032e056a952c0c125214a8e28081671f6d4a763709034a4f31bac2965267a14620647cd526587d601047b05263908a184a92ec2591bb92f9649781e712752eee5dd8b7d03ce2f92923c75b20b947ce37e8554a1d711fc8754cc5998a33041814e5b8ae2396a69ec46108be386269dcd3b1a7a0c0a8e0c17713dd469608481a2a32b079c77d483190620d045da46098cae1822418cad902be2b74418836315d9092616580430491462e87c815ea2eb0e4407c488f82fe223c8e4424987f20fdc2c684a704912ee602f926696ef2ddc0f38bb8a28711748a1515d885610b47d5476f8ede04aa792c57708e23c928a9c6e50a5945460bf91c8a22b04ec7d05109830e438a878c05f1dad3f960ba8fe4a1df0abc1598200a1bb11fc0cb80a4a1970f242aa458787e2161c2284f95808612b401180611f293a3e1578e8ea18f018c9654e838e3606926bec6fd1f721c8c3928a5a9af335e474184251af935e621184291af143069329108a12f1b8422d508780be107a824cf9d222a2114823c3f5206940de33186f2a017402c79650358be21842292c4330a493fe683288629feb40ec0b0448ba2a6122a2d5c5b70b5619a27dbc6e11f6d3fbe34d869d0c5d3ebe01e842e9f430b2c8ba469580b202b46b442d18d660b4426086949f37159c92e4f978a1e4aba7c9c13b19cd3e061db837910613de61bd80f29eb317dc8044f3780863e02784c38507bd3b4e1ea81c69d7b0fc40e9802e838b15b41ea81c49d4711845244e8f86360c0a6b4c03f1d45336635a84f4999714047d04cbb801a3fda653c4c105a203e264ec80f22ba4072524c5f10c61205e262817d24f1203e28084b102d2149a29bc0650a6e44ea3eac2730bfa072c7fb45fb8f8a214a2fcc5f90bf5122627d926309111d7e13283a2898f1a8427a44bb8be23e7222cc5f108ce1f021b8c5f108ce1f12164c0351d7e166412e822f0fd23af43a590f084bf12bc254880e837300d40918f2d096205b486341499e5a1d7c6b4412184be1bac424405780ae192a08ec3bd0e2d037e2808f5c80af04747088121085a015c3f38f570291030e25d80c280af04740908e1101be015c3a18f47085a052612a90091c29037e7078465098d015e06f811d00ae354c01a8e1107ee129c1fc858d1d7e378405c84811ba233c467690eb193a36ac16481488243047470881211c1e0dc43ef8885037238121b8c11d0242015c6a980351c22037c1f383f90b2a163c1b887430e821fac22c84c7910a381222cce0f0c56) (ReplayFast.packedGroup 6 0xe245cc84eb1661220e6ea8dff1b5e12c40b68ae090230c7c0a0807d236e0f7c1c2838706e60e2444184eb16660eec1de83b9168e2042441c883063e2cdc8db8ab707be2cc41c38373071217b48c58dff168e2bec50e8b22968f2b2c1488b9a96630c7c0a091b7063e17b48c58b3096671a8434393871d1d220e18f91b707be0e141c383730712220c34384eb09c60b641f0903d077605645cc8b330c1e23aa599c31f07c20ef41dd83b9166620469be8810966715645998c37190a2d9c6448c8f0a6206b40a28e489667147c5cf8291180d220e18f814100da46dc1ef8385070e0dcc1c485ed23163bcc5988b331106321c565860f05222f62441cafb1106183c59e8b43168e2b4c39081e524392bee567829115f52cce1c2838707122e62598c49507c215e41dd911f01692c2e03f8f2095eb015c05a4a1d87ea0d6a327ca2313de148c50e40a387760ee4051435b96662c2c5988af506b648843275387a6ca0b629bec29126f94e06221844526b54d4e34383df070a47b618f813b27020b62726c5731c99300e12a8e6498030e244fc4b9b97362f66603851f18052e6e2918521180123ae64388ea97334d4c5cc91ed17d52e66291852117b12b2e5cd8b990a4214745654b9b97362e7c28f8ad2a70b1c9c38e8bf097332e6456651ed8a3e2f72227c44f23d911362268447005d295652a8a6107ea29329c1c059015548be9178dc8a6fb2b241228ac6846b08d49b2529987720f8255bc3df07120e141c3937d156e4a3c18f864907c20eec1dc91fd270244c44fc51fd816a01ec0554ab787be0e241c291fd26b24a649478ab7077619249bd5381847e4dfe7d38d68a6fb0c7c0a080ed07be0e241c2929923fa4d6494783870c920f8405c83bb13f24dee7a18578a297018c8a553798e4e27fa8a5c2f705fe452a9bbcdcd02da369a9bac439089218a28a5c08d22963b12528c063014927e652889f8a447128426151fd85ee2ade18f83e091d72d04597851d16710ce61d7833890232adc57883af102123a647488eb005d2cb622091fc95ef21bc35840a380b2028a57acb2d0e4e2cc2441c66f0cf62cc2408caf5156e2bc45808aff15f62be433d85350e3a488c441888715fa204492184e315ed220e3908882a6e72804501871b13fd3c0e7819371862e083c1194b458e4e1c745a24d719bde35c42138e76a43b487457e829115d54876355831710e621b43cc88510466083c57d8af115fe0d6c56b4c9384a637ca646c23f2079220e35588832439321e643851f0a423232643cc870a46324a9b7c07f0bd94db60048ff6a6af158c9504a5182c629449ab4b999732148c5cf536b886e10ec2ad53698776068a9b3c721168d2cfe59d8b3d0e362cfa9b2c1d104094d8e35086a50bd94d863078a009633091458c4b298dca39e46f94b2396462ca428e8b24a6bf0eec0cf535d81521064035535b894a1b5c33453598d460ef4747518b87721a941118e8e833f2b0c0cf4b379ea2050259ac71b17412b0e8c5815894a3148c2908a50957b2af45618b350a762cfa561c5350a662cda55ecabf157a14c456149f9a6ae27ec28e89f8a6af280452a851f14b94d5618b8f1ca6a72b94576851d15c1086e20e84d6842f086c10b51f5865246dc03f91f48e0b1b0c79d82730e094d4692992e2a69f18fc144534d9fa64c929a5c78d037d4d267e99170a16b05b485a53478ae61b8463a53458dfe159463b53438eae497a950c46321fa123204ac46302fe4a8404a40118f3e3d74139801121b54d060c39306842f085c017435586aa03447df533f8d9a1c4299ec23f23d14cee1f390a2a6731a4c1045337871e1be299ac03300e1405e2fe90168b0b16140ea5333984a0d2c62f45bd9ef63d1c2de5331a27a03e2997c6550cc216fa996c1090a92068a995c2f705d2090a803c4fb08da401a876c463252643b2994d0e32226450a993c50f1fd23f94764521389f64c449094fb19f6220028cdc45323354c3698688629fd73fac06d5247a48e474288cc04f22313fce12c8ff2a64b0224042805d214d4c8e1428e92a643144c28885a8a2fb155c2ac850d20612f8e35f86ed22fa3cf25f0c31d24612d560fa907e96a319cc795917e969f2d3c5f08b510a762fb25a7cbe3169e14c45aa4be38a6614d45f1531f85d60bf49698140a46b017c020901f010a13742ee9086a0c348d48899060a5f7418488991da9d6700cc1178eb2a18f010402f8086a08b1c8c97d4237846e431a168c5b705a1329e0218ca68ee300c43b84fb187d24112446c46f11190f0606083c0808f011c7d84b078cfe2c1a099c05b026534761438d1c9a730a1c69c5093811e424a8efc46b23bd4c763668450a63715cc623500588e24012880d1011d154c6602085b9047e101410192411ed54b1e22e92c71d154c5e2dc8f50a62b3dec961520ba4161ffa989c46d0e9a1f040059060a6230fa422c5219a432216a987c05f1ad14a4e40092930ffd4c3600a924ca6172004246511988ba109c88c530987aa37da969c04525a54c1e237905aa60b1b843758df69eb73d6c10250318c7e40c2981c6891dea16fa980c0190042021297fc1e71ce71c74739401b8046006c04252fda0f20a2297dc71b0e42317a97ccdf900aa364292ed25d1bfd4bae0b6906ea5c3015485a52d3897e3f32965c51325c14ac6958914c9d3b)))) (q (q (q (ReplayFast.packedGroup 6 0x127e2169008893b342c6588ca308c60134903874d0ffe12342b48cf50116498467242a59a7218ac4428ced054a339464f8ca307d2117402784271f4a022c2fb88010ffe47147a3879f1eba1fac8df857d0e6a1af4209883d0cea127442b40478c8a191c69c849f047e011c30380571a59181e01f823f095a163402390d725ea33b4672845d0c0e4a7c87e8cb08c0f344c7528f490209169e80485818eb6123224fd0d70c8a191c69c8ce519a2113c2268cb0889f015c65c8cdc889b09c49798878843715441e481150e2a198c26b40eb8fba0054806843d0c0e1004201849f0b5101f61d980ff1dcd01ee2b785731ca5014e18f83df07120dcc1c3838500fa1a44528805300f603ac0a080ed05963c841f092990776491405c92d30436169c5cc8acb157a0a44227922c843719242df41ff8ae615bc2b28e5683e7296c52e871b14bd03ae1ef838700f60c7c0a080ed00a63002051c22f159501ee051807b063e4a640f983df01d60b2c0298a5100fa1a441c38373055e0f8417d83bb156e009c0ff84ed04360d6a0ffc4a1089a0322051c1f307be03ac1658a5300fa0e1c1b980a3077607fc0108ab683ff07fc04240a3863e028c1ef838701d607cc165837306b62b0c0108d6883e70c7c1ef8a53070a0e1c0f983e107721ac20f9c31f07be03ac16581f300fa294c3488385070e4a6403d85810b5a423446a88dd052223622d6c3ef07d6130a2c0c37305961a441c382af0942032422683e0889f2be457f872715f9113617d83bb02ba130c28985ac83e70c7c1ef80eb0596014c528807d0d220e141c3837307120abc382929900f613b435383e107760ef447181f30222086e251914d02ba144c42891b50b02086a0f9c1ff03e61a44157908d089e1134071485180f602d48fe8f8d223e110426b84a321191c16075807d03fe294c0298a51055e1c141dc84ed0d4e4c92382c3df14a60e141c386b08147028c1f046b193e227b414889ee81d701f418f813b1dc1038e36b8f8a80a701f40718053027601f4071831f03f23c82071c851063e0f7c1c484e725321c140758a1d0d620b2c071837300fa186c34882af07c23bcc17b83bb0b0a169c2ec84e102764d6c9c0935d08991c1603e86b1063e16cc77046b18e0a0f7c1c38373063e21bc1ef8387063e0b2c38286b106e6298455e4ac18a1e4a9255ed22f02ce36dc12c8dc2942b1c6c50a486f82820d6c4378f2322992ade0ac835a94c33c8c922486f9e4615e40ac84952601214618f87cb85f60f82382c31f25321ac41ef83870e0a2b1c1ef8389070e2bfc1b98af10d7e294457e866d06920c7c52a886d10a20f841de8b0104aa1c6c37647058d6229441ef838706e60e2418f83e1077a0a445688ad315922b543e5866d0e0a3bda3e5c7cb0e362c623e5c245162d1ac652883df070a0e1c1b98389063e1f2c94c8ad7158a2b6c5768aeb07c20ef4577871b0e0a1ac23e5c4e714a20f7c1c2837307120d2418f87cb170a2fbc5ee8bc10ce20f8477983bb17e62d4c361886e8f97148c3e5486f86721f344378a55862e1aba3e5c4e714a20f7c1c2837306920c7c5bc8bdb177e0c5c35f87cb17be1c6c52a8af70f991f2e27383df06e60e145df82a914a22f6c34c8349063e4d642708f23041a2f5c5a683af0672040c3e54a5586723c8c5a64a5380fa04ec02946b190d61ac2528c5e500f923ae3678eba910711fc52841c19b7605a46d3407d838203b418f814107be0e140e0807d0d2647b211ac03f046920463a6875880fb0f7c1c281c101da46dc898831f028201f49b2903d09ce137455b8f23070e0dcc0ac93590ab20e141c3838906b62af46e98e1704aa386c370857317d5193e2fb91fe8383193c0e083df070e0e244088a1d11d5204618f81c101d6193c1ef82cb161610141c28387071220446ee8883143b125409d80b890232adc1ef81c1059603ac202864f15c2204450e849515e928762cc8385070e0e245cc860f1bd215cc63a83f51911204655b83df03820b2c18f864f16160e141c383891bca204424a88839732079456548118c9e2adc57a464f838203ac20283df0596038c55b8385070e0dcc1c4831f055e220c5298a1d102229843278a55231a183c0b38dc294c336ec6ff816726c2193a529c3df070e0e244fe8a530a462982441c883038203ac1ef8387080a0b2c55b83891b9a2b846e8813b1a9210a45938c6d0a4631e2441c1c101d60f7c20282cb156e220c5608ae19baa37342cc8dc895830c7c1ef838906e60e1c1c28ab703820b2c07584051106287415780e310222b046ee8dbb1bfe380c0b3825d0dc22bb2560d18d02ce370c2cc8db6943b33fc66a859919c1220e0e080eb07be0e1c20280e3156e0dcc1c4831f055e23ac2bb88831e46491450e8dc31b76371c3708a54943b059c5a08ac10302385c3708e1a910737546668dd910221b849b48db516de2d040a28c3e90234914952935f1faa110c223914a8ac302b402b41c190220f7c1c383850712193c18f881107be0e1c59b81c10712158452a93771401158630786e11bb236cc0b689fc86b70d6c77c8da086b705b40b38d9e8383204455b83df070a0e1c1b9838907960c7c08d82b702822cdc9a98dd51bfe36bc4418039096205b459780e106b61d742b08787103a0704961880f02fa385c8a68dc290230f7c1c383851022) (ReplayFast.packedGroup 6 0x1b34367866107be0e341c5837506920ef45d781a5092a0f8478682eb06462f2453a812f14f22a4c33988c10d9e1abc77d886d03ae079c3d98a990c4e18849978a950c960ff47a9412f825e2ecc5ab412f835203fc3568b89183219b439d812f00de304253acb0314da2c4c55c8ac9042219cc15386990d5e3bec43581e700fa2c44578862123f506961ef838d07160dd41a483bd175e0f841918b59035a29b455c81b1034906b65938a75035a2a72593c1b7164d2d661ef837507162c3c5ac8a9703522ef2593c52116ba306407f86ad8ce63c9a0d2c6a907be0e341c5837506920ef45d78b27177a2a745818b1714da2b24339872701fe1ab40d28875045e3fea54ecbbf0a422a725dec3df07160dd41de8baf182a2c3c54b80d101fe2ef25dfc0ff177e148460c4bcb8c4217b2563c211042a2b1a278c0f30b5a13c25e4c639226e175c1f684771783114453086250c952efe0688bbda2823c140954b2796ae2d6c55c8a7516ba0db45d945b79f1616dc5934bb38ce62ec60688f2b22812ebe18d838507b5204630b881120c52e6e0b6816f1b492e6622b8400971f13dc27786b317792de62b9915296df3ebc02b464d88a6458a084c10926d1071608d81c48b4b3e3c13e846f215d16862d0864d0b492d9e12a82511bc92cce0208fcc96632ccc5984b5389ae46d42ad44c78d4e131a221c4431f8116062b785812025236610c88d88e5f07243974b518ad247425a6c74d0be21f040058eb8968f1a9c3528418966f325c64c872918c1189e06b82be8c3b1874313845096672ccc5e4871b178d2cce391871f17dd2cc65f98bcb0e522fc2597d17501e92c9e18d8323040d051e0a387c096470e341ef4b198dde0f7a585c5f71ad52c1e212893496031bbc130937495ff09848ae4afd861a2d4257dc4c30b6e4ce2444c88910c12bde27580868de3112422386d713223e2c38d868713191bbe37786f11f152bbe27d86e120a90a96152829c95c31174213910c8f9f085431688608f031f1c43b9140831b0ebc79e818d0f021f3a56dc3bb034d2b5637f8fe30c6a10cc2e0853d098a421a1ffc45307fd2b4e23192ec95a3158c27d91a6959709fc12c90b09587129c9284abd84ba08bc9014ab78d7e0ce2530c47309261142529c4c508312946236827d0dfe18d23d0d0790345175603485d508391a5634a8056885710ac11644878846118401d83e7045a1f543d087370fc6201c1fb8515090d28d6026904122f1014613e8845109e3d5c02887fb0f5e201c446829f0e4a474250ec85720b9285e1658fce93e345940524671862619c40d7912f1dda3cc24acc3bd1f85238e8fe80b887af0b2c02183d691bb0f1480d48d9878a4a3207ec3210d0e03f483f489f820204ba093c06f024d2146343921a90931a1c19082d8822f045c8c14107820e014a1c3c0e7070e1a1c85047fd83d219ec58385a3106e1eda265c101093203542658eef02591c6633e81e7235208ca332c46124ed186607a80f9059605e22ddc46308c2366a256c4252379127e2fe84670ff90bd62f8846f0ff90ace2538f5083ef129c8684047808e0a1c3248cec808f3ddc4378649008d01ae1ea8b8e808f33ec43780470cca0bcc17882e7051217dc03584951a063324139871307c2342c1ea927f17f62fdc3d4871d1f0d01ae035804705e6459c0fb80471a06339423383e90a0221243708d0a83ef011c03582f105e60a2433282b11a06330413984850e3233d41598a3480d707dc658886f0c9217642e0806b05ea12b48998cfb008e340c13e846f0be218c44298f4719a242a466e42f59946011c43786491a0609f417a849f053d07de65880470b7607dc651804710de192417a829f1a06127e7c7874f0eaa3d1c2da8cfb111a342c38f845a85eb013417882f305ce0bd43d487a71e8e1d347c780971a76127c6a041f783ee21bc3248783008e237443786490c32345468c8d11045a3b0c42290968c33011c2dd886f0c921e0c23788511a4234cc69b9085045a43fc694879f108a1e9c8998853053e16347ee871f0c31214602385bb05e2199443787130c920bcc1478ea50eaa1eb414f8615092a09945d98bad0e4a34fc2268d268c2b099450b42b58cda4dc438d879b10ee48fa0fbc06b095a00fc87786210b1a32c40238d0319f617f487f926280d7011c681886f0bc201ac238841d009608a465881ef84fa11bc902406b808e21bc2f085e70bd61924428823f05e60bc414782f5056a01ac2dd81f71142227c0f78a1683ef08a44378649008e17842f385eb10a208fc46c84950be20bcc178828f05ea01ac33287130b7608a414e87a91e8e185447181f71a1627bc4ac895b1ec127be38d871d1809238e5d88bb30e36342a428c2f10cca1c4c11482f3051e0b9c12191330f060f8413288dd0b7623644288ba917622ecc3918d2690a316ec4288599175d237617982f105ce0bd469d8d251a2e113469a48519a26214469448d99a2a214469948d58c461c6c4c7405188c217c442287fb1fde213c3d7874d04fa223475c8099053e48441d5916f0a72014436091cc895b00fc25648798afa20f641e88350b4521be1438cec90af2114761822c8f3b1e7414d485180aa11a413e92048e0b04147a488708d7b22d4303c72311610a963d4879f2021011e3228647008e0a9224ec46324090a96152849d19d9)) (q (ReplayFast.packedGroup 6 0x8a41f68e0d00aa093c0f787da892f129c3c083ed1c1a343c6858dd911ea385429585711b66456426088011f163dec9658dc70cfa445a22cc4a70f020fb47068dd9092e371c33e850108b238542b8884722b1116624b8dc7029e356c25383ed1c1a343c6858dd90f0200742178d9d02fe116409d8db30072204224bc14f1ab61e041f68e0d1a1e342c6ec88f5088e10e41f5802d003a0fbc01284410e7605f422c84e709ba04ec09b813f1b66130c32a852b085e125c6ce807f00aa4bac70d81990aaa0c0c8188f4d0e2514ae6ec916d1c2911661f68e0d0f02116470a8423118911660a78d5b094e1e041f68e0d1a1e342c00e8025085e36748718ce70e9e37a43f090e51525053e253878107da383401a842507ee1fa43a5814f1b8e29e46ec88f5088e0074015811b024636cc95281751ef1053e1f68e0d1bb21e0401a84a7084a0fdc3f1880315c238543f4874b0fca3b0437d87df1d3e343c6858449088e0f940b3850114da40a4293852b1b66386c36c84c11f1629e40d8814f06621b5c3858e2108b22a4e3248e1e94f30fb4706804f0f0210948c44a75888e007401592a502ea0dec07d4a6d901e418c0d8901c92f3065c39d495d803a0094833473b888e1cea4acc23f04c923d641f88f51bee093c1f5801d07be380c6ec8d0b1a1e0f3c4c084251ab610bc3238d9d1c4224be13e910091eb0fac7018e1507da38342118dd91bee0f7c1e7898091cb0c8c79048d98a46260a460d09d13050d2e1a5893306a6257a1a5c34d069624ba1b5c8c112620dac4be48c186a60d5c49f48bf8b662c0241fc3ed1c191f6e3238e208f030fac701476b91ce25bc1ae898e85db0bb479c41699b7e05a46d5473b8056056c1c081608e3315bc8a945d197361742356c2711c5919f66e381671bb118f623684fb200514967a38f7b0ade1b8429290088c6f0ca446c42df8afa20fc3eb82df10c117462e881711b4118964ab872912a917465cd8dca80b7023c02d85d085c7143c23f924e858315242bc4127861619f40f382c10e321ee41718edd024d0e1e1dd83b901510d56193835525322ffa1aac625070e2a9c19385eb172e0c542f285df18f631f41ef83e1242e0dd41c283bb165630d46108b6505520d541fe87b08c4b17ac5cb832717aa4a641488bfe86db0c2c068867906da3bc21c3c4eb18ee18946108387165613a428f8c6e8c4b18942758c77064e13a41ee8c6f0a3e2cac28e838f190518962f58b97061213ac63b83b907760edc5ff8b65186a083c27484e30c4a31bc63892430d3e1f6a312c0ff02062a9c2718c70854b17dc15245538c420992278c69f05ca205426644c9a63a44d20c6c145031910fe84180aa86b301bc0d641a78ed604aa0d2c30b246d034e06b80d3117d04be46b88e103ce23ca00bc3bd07c20c8c0978ead034a005c0d389591d960474366863f1ea63314012801d1dbd069e1de8baf07be0e2c756812f07c20c8c19381a5034e005c1ac854b092a13d21acc359089246ea1acca61004a00741ac80870caa02bc8188cc50e250d6624a8a610056007427b80f30b59069e1de83e105d604bc05c80b5034e0474144911e834f18fc7b841a5825e10fc21c843b087a124c312873b016a3dc4325412f87be0e2c1ba83bd07c20bb477581a50c6e04bc0cf8adb0056153c53080b4825f069431f8639077a0f84775832706460c14176812f1d5a0f7c1c58375175e1a8c04e81a70e2a153c2a88f97192213241ac863f0c720aa47a9802b003a03cc1ad88f511de22dc46f8ac711c204041d6878089930ef45d783df06ea0e2c75683e105da0c8c0d2809d034e1c542a885490a9e14bc7758327069213c47a98969119a23dc4df89b501a21322278c09d077a0f8435183598926189405c92bb06460bac0239268835b19f40f38bb4834f18f431b86cf0e161ab40d141a5877a0f841938ead07be0e2c5d7811d0e26303c0d685510caa00ac00e84f0825f154c09783bd07c23bac191830505da3ab41ef838d07160dd41a48baf034a1b3c3668359034e068c04e80a10d5b057c7c880190926021c05c4359877a04bc1f08553060a3ab41ef838b06ea0d245d7870b035a23044ae8bb311c9069638a87130a9e15242a881a5152623047a986251e3e3bea0d2c3591606305460981b7020206921acc67317620d62330c86d22810d6631c852f162e2c4c5878b0d0e4e0d642058b088aa70ef409783e1064e3ab41ef838b06ea0d245d78c1715362c5406885530e2a14bc2a48551187630e4264c1b70991154e1ef83bd025e0f8419383751d5a0e2c4bd83231dd60bb436781ad0e163d4c0d381a3092602740af80b90032021a0d6c6cd0d9e0ef41f08eeb023a154c5e0412f87be0e341c5837506920ef45d7812f035a3d0460b897b16b62c546218979054e0c2c06892370f621ab433086cf0d9a1cec5fa83fd18822f241758ef28e7718fc08e8a610c96189484a828a8d5b40c43898bf50c7231041fec69d0e7506b61ef8375077a3ab40978f411535069618c86ad1832148460a412f877a3ab409787130c7240c41ef838d07160dd41a48baf07c20c1419183fd034a29b458181ad182929b634c82a717662c5c5898ab9161e2bc4563872700fa21ac8bf473b842a01f21feca6d034a06b454b41a5892a3dc405a412f87be0dd41de8baf025e0c3418c8a92825f) (ReplayFast.packedGroup 6 0x51c16d834d09ca17ac37b8920869b1ff41a6891f8bd624723fec6a1005a0abc377907f0b6617ac31180fc869b17ac350801d0056245437b892109d622e407c80d507a20d3237bc725227224aa1a6c3eb1c82346c37742db87ca0a6c89c82db028e0f9414d860b029e0fc41f583ed008e191432486231d222a7449389c7127a27344ea857d0e4a26744df8ac70dde247c20589b509c2136446689ab0ffa25a437b8be10d9608fc1a6897a958f0fac1f686a71a56102c4da4ab98122063a54ec3130e46272c4e888d78cde15f48cf859c85b7187c1f2414787ca0a6c0a3814f123217ac89c898d0c162644390861f0bc2261c4c48981131619bc2be859d106620d441d886d05b51e7618c928a85b719bc35782db0632171c461840b09c226121f2c29b028e182c0a783e511ae17ac32285e70bc21bec385879d131a23544c4898f0696489c33a857d0e4e2404297859d130e20cc2a28ed1130a102c08184cc8f3b053c1f285eb11ae2a743ce8aa793aa1c7c4e94a9d85360f943228a94923f0fac1f683d11ced0f9614d81470c16053c1f883ed123224a439d8a750e56190449089250c8a179460792271236248c47e852f0a8a19d42be891f0b3a102c08188331da2133214dc147029e0fac01284410536246448983e5125229d439589210c8a303c49843e5829e051c14d8919153a1a841f5802d003a011c311861f0ed21bbc48880fd07ca0d7c48a4a9d922624641f5802508821cec493872d0e4624844958ea10c8a24c6055878091ab263446a89908f3b1ca4391862313ad0a6e0a3814f05361e744a389310bd61892498c14f1262256c35180470ddd24c639185eb12a91e7614d8147029e1e7454e85eb12612a761f5802508821a8c54e86ef015609c4689493187d624c44c880470c8a1784377898b0c5a34ba54ec645102124c649887230c460a4c49e49318c460a4c4a0481187923b3a3cec147029e0fac01284410c8a17ac3c080ab06960ff44e9872d0e46270460789d687fb053c54d87290e3e303c4ea434b829e263c4c6871b0e4e264460789868537051c0a7829b06950f961288e5c86970fac131883f0bd6235c499893d17c21c8c4a08e9912620d2c6f5429b828e0f9432485b3047e053c0128441053600b400e86cb0dee188c10443e5828e053c1f283fc8d5b0f441ea8e5087cb08fc1f583ed0c92188c1f280b3114e227445288a9069b0d346b843e5804a11041f243fd847e00942208649053717ac14d83e581723b1214dc0b31021051e1ef83fd0d5a235c12783cb088e0fac1f2802b07da09841c5837502be1e747308e4b03de191473382730bfa119c14d894511be051c3d349179e4602aa3cec3fd0d5a235c12783cb07d61914700822d04e61e7246bc5e726e91ab61fe832307c20bec1788b1887fb0fc41f5802d003a0fb41fe88d7008e1914311861f1222248c1029181122a07a468f86ef07b60bdc2eb86ac91af0ff417782e716310ff60a783f107da24a432288d7124e1c6c393892b12420ef43898c0f0da223f448b82a91de60bac18283250636175c45c8915124a450443583fd0512244a46bc929089210e42ef85e5064e18a446b86ad07b5235e1c588d70a42148c49084e512392a5e339857d152d2a6e394872b137d2a66466872911852a5e2ce88350cc12a561e38f9e8d5b24941f5802508820ee41de83bb122624ac59680ab0c5a1ab253cc2eb186129d6494871f125525e635186c51f1523d6224844111d348ec19192990c8520fe6f5825b1bb9204645988b10e52229a3edc99d133e1c6c4d0478184e61ab2312c625128d1cee39d89288e8f17a4100470b8e16273a39dc9190e52249a385c9cd0e52262a37dc981133a1ca44cf467d8892111c1938f6d07b9125e4b2872512d910be03788ce829f0fac701883f085e356c212814f1c3e192405c88a8829f09540a7842f1ab60fac7018b07107d116634984c2885f0fb4706801d08b2343c685842f1b3a053c1388647051624b412a8a9288b3125c6fb8dd904a61162306c4c520f9125e6ec8e1508ba0a1c0a7844908720fac00e802b1c06343c211852b0ae245646d988010ffe04ec24b8f7b0ee61f843a68dc70cfa223c2808d9d0a4e14a45b784a70db218a430c858d1bd200ec1fc4459829e11646fb4497803a00ac09d81752596413c7c5445987be4bda0f7c3232531053e1f68e0d1bb21e0447a801d0056053c0f78e150a5636cc8ac8b2f1006046c09d874524da356a0f7c14f11ea007401581ef092e2cbc08d8458892f37642b38e1b0f020fb470688f506920f946d984b102da23b41cb839107160e040bb89ad12c6260c4b9814312f2145c33c81b3074a36748718be308d21d3c3e287e10c1a3fb222cc1ef029e1e041f68e0d11ea00740158b2f14ea04ec33e8d5b006a10948d787430fc20fdc28e802d003a009401588e9072e267a0f7c14f0f020fb470681ef08b2386c2bb88c9134a12c46d9813b1ab610944cb445983de053c1f68e0d1a1e342c6ec878111ea007422c8d9d085e356c01a8425235e43543a38db30f1229d46e3867d030206fa22cc3ed1c1a376447a805520de4bac33e8a751b6507be0a7878107da38346ec88f5003a00ac08d8b2f1b6612c40b68123115626946ad80ad0aee36749708e1a829f343c685801d004a053c6ad84590236125c2178d9d010e))) (q (q (ReplayFast.packedGroup 6 0x16dc03d814f0de60ad43628a9d0dee261a37ac39507d64dda1bfc68d0d960dfc37a4209829e0e542db898d137e058c03d83eb07de1be4104868b09860ad41c982cb160d082603d86f9072a0fac6ff82090d962c241c9825512792c260b1801d005603ec5844209935601ec37c839502c60fac016801d00561bcc3dd868d138e25a407d80d716120e0c104893d03d238f2584c3eb02c6111c015815f038126fe54e89bf0d461b140238f8b0d16147c4d54747805a00743a38208960f497449e4a9d953a270c39189be953b1cb439289d4909b26ec39689c68def1c844c84395909a16dc03d802d003a1bdc4a6898f0df20e541cb8a9d0402179c1044a9d8b6e25344c7807b0df20e5c499839512be0fac981898903d22a72581c02d003a17942f58f5a96030fac1f686e11cf92bc620584df1365251603d8944958f01bc6b94a9d87d6300a477c3c70c7e3e7a470c02508820294762863f181d236e1f883eb0b7e17a494a48d3852e24aa426c5b700f6053c47388d311ee2134395872511f223ec45bc6811db1213603d814f07d6213449888f8909b213447088d311ee23c4275802b003a139407a885100f60fac1c9814711b5213647888d311ee16dc03d844908720fac00e83ef088200ac15b88ef116e03cc4a688f90df21a0426186f311da3e4436580d50732390c71c824f0a0214a441085f71099253603d814f128b0fac498c6e11bfd23be46984eb11ed234e2db88e700f6053c18987290e5a1c8c47c88f111f63b64750868b11a623b444a84950af214bc2a28f2f11dd23fe4e0851f1359235634285ac907f139407a479b87d60702378c93912420a444a745b7907e0fac0a78447003a00ac1ef85b725320c9418d879b242e0dd41c6815f01e6070447c88f70e3623ec00b86f08f3716dc94c831b064a0c8c54d807b107e0f7c0a783eb005a00743cd920d127a235449f871b128240c499785ec91ab0fac00e802b126116de03d883f07be0fac00e8025088200ac46a8ec501560eec1f08ead05de0bac191831b0b6e1e6c49e88ff127e24c61c788db01e64dda47fc047029e007401287271272125493480b88b6f0bbc0238449088e00b400e8375071a005c36b85b704c9235603d883f07be053c223802b11aa485c1c28375071a057c37880b5002e125453c48d587d61e6c49687810c8e02d444e483f907e0094193929908823b142f585df0bca01ec1f58dff005a00741ef8ef3165a09543c08ed5125920fe19392990bbe01ec22383eb07de009422083ed05da3bcc1f08b2d0776192c05584950f02156c5a9894911fe256c4a9894f129a14d42058e7a8f370fac0a3473f91f223dc39388f08de30fac00e802b116222cc44a871b038222d477180f28d63152477442b5803a00ac07984e701f507f61d083b707c1051e12a8dfe80f7191403d828b00f624c43cd86f10c8a07f40a3814f07d61e044a1895712aa0a9c18486730e361c9c4ad894f077a1c4c08e8545181e1b444a688ff128a040c1d783e10d320fc41f682eb0bae254c108873e80f724c446a879b0c92191402381fd028e08a41f5801d07de0094015807b06ea0edc1bb937507c20bbc17583250b5e03cc043833d038202e469886b080f719140fe807b025f0ee47da929880f700ac22388d503fa1e6c2248439008e19143788931029e051c03d883f0c520e2c0af864904520fac00e8025088202ac76283bb181e3ab405c80f300da070409788f911ee237c15a88fa907f112422383ef004a110441f83e105de0bac2d782890dae303c055407b8c9219141f58025088229e41de8ef305d60a24762801700f6253c148893894f329e454e89c30e36270254ec7210e4e275a53cc9d313aa1c744df493191aa1e6c02381fd070a0c6c9ba883f07c123561ef81fc907f112422383ef05f60ef41db86d70b5d1e6e3788645008e07f40a3822907e20fac1f686230c3e1e6c8c087fd1a3e1bbc53c85d70bd91bc602381fd0d422c6435080470de21acc7c546f183fa179422484390c520c9c223867d06ea1bc2178c2f107c11bc677986d685371a2c26141fd828e1bdc0fe898d062e1a640a7883f11aa182c31186210c8a263c4c4834b0e4e19b448089870de22a6c818922713161b442a282110afa25bc4c2859d05520a6a378c3eb004a1104498894683fb07f441f826106921bdc0a3860b029e0fb435080470c46188432485df131e26244c0898b042215f454e86750b3a257c419837b07221bc441d87c912de239c8eb8ab70816240410d8984953b0fac1f683090cf2079c7308e63084e2ed241fc6f7028e24cc114879b04a20fac6ee41fd8dee051c11483eb03fa24cc41f879b805a007481341fd83fa098a14dc3af106e040c3df41fd8dee188c4c7829b028e182c0a781d703fa26242d088390f362b1c4a388a7153a26343939371130e2b6e0368ac9892a02e254ec5df15392b1e54d8a9d8dee0a6c0fe8989028e075c30585a1106620ec4c591d7106a21b441c879b0c46263c33a8649153a2b1c52a898c958f2604213840b229e261418a8fd0953b1bdc311898f029e1b946f74a9b87e20fb431d8e908537051c114829b04c51ff65f281e303ca259a217c42f133d1bde0a783d507d637321f2c34d13ae1c944e0434d8e561c7c4e142db9536274c39689c0853700b400e85b3040d051e0a7829b07ca) (ReplayFast.packedGroup 6 0xc1c47883e50c8240c42f289bd0caa1b444dd85eb12ea24841a8830f0422265c1a684e9119201bc0d6896505af0c8407882d716060b62183c1c1025601ec27285e515360d9c26f83c70c7e40c460787170d6e1b4429784eb0bd60c1c0d083a906fe24744d488c713460db44b9437f87ea248c4e288cb136625dc1b6c30f0422040420582a909e10c1e48d8993133223144ca897113360c3c108867702021a7c24c82a9074a468a0e0c12b00f6070418384e50bd60db42f2836686db01ec26f86b1181e05cc35b85e50c560db448d8993133226544b886390cee12641548b0513350db61b683f512a20a54491436d92960a5448e43679342272c1fa89ae860f053c3958306838304ac0a7872b03820c1e4a785eb052a24820e0c12b004a110405583070bd60702183cf0b11510706272807b038222ac1fa85e5115d070624a81c0859f1794272893b07ea24da0e0c01d004a2bdc05b41a192120fd4481418f9336178448d412b829e1ca40128441056a04ac0c7897b0da240c405582db0e523c2c458418f8256053c1e58729031e2a640a781c105b60ad41f883ed034219041e382cf127a01ec012844105163e7c05284951796015a167c14f056a0f2c47782970e75068616d84410341070616d82b5088218fc0d0c8b1092a238a0c7c2a90796053c39482db056a0684095890b07520c4407f818f0eca069e0d386390c7e1c2c10a8624834f08340a783f107da175c38582150422189454a873a8343053c1f883ed0d3a1a7c38589b50c72175c2a282f70e2d063e0a787290256242c07f81af07520ad43bf818f0c7e489c145852f1571063e1e580250882189405582711b1504ae0a782b502560b6a0b2c1a10eda2382095c54907fa191c2bc40d3829e1cac39483cb003a00ac0b1836701a6032c09582db056a2a9c0b280f3119a03d41678311036a25ec15483a5031e242c1e483fd09b2152489b863f136a1c2c648837e831f03fc55b81a70f9905960b1814f0e5604ac16d82b5154e0f2c06583670e52070448581ab02ca0ea407684dd12d20db44da82a7060e48dc4bd869f02061ec43688ee91dce1df4818852f031e09d4312412b825613a4275834d132d04ae0658163029e0fc400e83ef0056413c07a84e509b60f944648f4513623b6c2ef8311036a248434f810112ea26f4108812b05520e94753437f8c4a040410a8ee486db032c1b38163003a00ac4b480f3060e48dc3d887c9156e242c0e0c3c9265905ce1e48e9681a7034c0e0814f05b61ca40b984d912d2139c4da88cd036a04041b641c1829e1ca40b2c5231355034e06981c111aa0d9c0a785df0bd6179437086df0a46258c4d4891d134e0c1c91b857d03ce05943db434d80f626942f2820987ea26ea0e0c8510d420abc424814f0dc222fc6d740d381a6070421c81630892110442886a1055e1a1c7c58f9106b507060b1814f05b60ad4553835a82e70fac1f7845881a7053c395817311aa034c275896501ae26920b9c72907960b6c4b480d101ae2a6427389aa81a7034c4b180d1118d01ee0a783eb00f6147c0e08dff02e61b844eb41738412053c0e086f50bca0e541bf834d0e3e25ac4e4830706c216dc46781b501a23efc3dc877b0f36050c0b945b78412053c28f81c10b6e13ac37146f5838216dc03d814f07d624c44c746e387ca26444c7871d130d0706104868106fe0e540b1807b089210e41f584410df21bcc7c881c086ff0d34104839502c600740158a9c869b08241ca81630b6e01ec0a7844707d600ac1a6837f02be1be41c981c10dea0b2c92e86e312661c9449c46e3803a00ac275883e869b0d340a7851f0dc608242f58a750bbe0fac00e802507da275c4cf89cf0e4a270427584df010e10bc6b989b6869b01ec1f5814f0a3e1b8c6ff8449088e082435082af0d0e3e2c36b839506ce0d3473c833d12891b8e10486a1055e1a1c7c5851f072a058c2db807b029e112421c83eb088226444c7871d130e25146ff8f910dc639e228fc209072a058c2db844707e20fbc01588ff0a3e263c4a686871db6057c4a285218a42261a54ed23901f525362db88ff0a3e263c104839502c601ec0a783f107d60fbc594839d1db61a1446c48ff841201ec45b451f80f60fac563839502c6007447f802b0412253427480fb135a147c4e08aa70f3525364a68a9c958f37fc370814e953b0e540b188ff003a00ac07983eb119e25ac0da80d11c7523fe104839502c601ec0a7844707e20fac00e83ef004a00ac1f686871db6057c4a285eb0bbe23fc04381c101ea136c54e88cf136e267c4948ac7139d23fe1ca820900f6053c27484e311fe2a763958b011362265c20589bc928b08241ca8163003a00ac27584e501ea1e6a1a2ca9d1f8d08262db8345029e08244a2898e960f139c4614345872a058c0a7820905b60ad45538e95160e08241ca81630b6e0e741a24b07872a058c0a7820905b60ad455385b700f61e6c1678345073e1ab61658264868b053c1f586ac859f0fc41f78345059e3b6a553c4470056057c358815a856b2a9c394872313ad082610482b5160e00ac1ca8163088e01ec1bf815f0f352c1e03d85b7029e0fac37c839305961bd492e8723126526fe2fb8ffd0e691bd6157868d12f20fac1c982cb24ba250215ac2b50de91bde35186c5008e3e2a15ac39502c6007401580fb0d16)) (q (ReplayFast.packedGroup 6 0x596069898d02061a6406b8991099a102c4c5911d0c7208320a2c10301a6263434c814f01ae26441f883ef0da23b6c1e190310c5618e4312870b076608543df82e510822054430885d13121a3c4c1412b81a6035c4c8814f131a1c9c4c38545130a152448081030a5e039c4af830d09ce3c744c140e781ae034c4c8814f07e20fbc095898d0cda1c9c4c380e7031a3b6c0b285490289059606980d7132204ac4c6866d029e1c9c4c380e7154e07040b2890083830fbc1f880d701a626440c68edb0256263433680e702fa05120d4c76d114d0636069812b131a19b407388e70d262362073c14f0df6034c0c680e7130506361f583ef01e21162073c0d3131a053c15780d713221a8c03d83f107de0fd44c485d90d22179c3858f8b1db61cec4b7831714aa21cc3cc818d1186039c7a7831f07220b6449981d70522453c4a3806d0c7e0be40a0418d829e179c39d82d701a6263418b869907d601bc88e82331202075c1a58645265d04ae06981a900f61794095818d131106a6069898101a6239c03d85e513120fd44c184e50a41069e2f2898900f613a40c6c1c11305049e0378126828b034c480896f0d7e053c393898711ce1dac19c87cd0a46260c58383af0552035c0698991029e069c1b240d781a6053c37e82b514f2035c38d898d031a053c38d8145076e25a4016801d00560f7c1f0837506ee0c8c192893d11ee249c10088cd01e63c1a0a2c14f0e3625a435c869b088e0094220802b12f60ec41ef8289071623dc0af81a9124e0c8c2f088f525320f844e68955077618b448580ab028a09c471241a985da0d5c33c82a706120ea44aa820f06e60f841dd890b067205143e68db50f6a1d940d48627020623344d584dd13690dce15382e9064a233406892370f6201f41b98ee687530c241ab82a707722a6c94c89cd064a084446680d1246e1ec43e48ee706720dce080890b136a151c0d14289829e1c6c4bd82ed12d20d5c1d88679054e1ae434d83ef07da24f41d4895507722a6c94c89cd05d60c14191832506e60a2449388cd0f6218ac1088f3b0e123b9c297810109ae26d21d4c14f0e3624f4122897a86e70c1419182bd03c6249a0c6c2b501a6053c06b871b131a1bf453c8f1106360d740a7871b12f623dc1f082ed0776014c48588cd01fe06a40c6435d86360edc1b983dc831b1ae41ae818d0a7626d429184d91355035e1d489ad01a6263c06b831b029e0ad437e804700f61f6c1fa89c907fb1a441f2c36d07c10ea637e804701a6263c06b869324fa0db6224844705f60edc071426987764b2206bc2b513a6034c4c7896b061a035c19185e1139e179c4e4928b10d620ec3e7929912ad035e49482b512d6034c4c780d7125227240f389d30ce60c34945886d0f660db206bc0d7135a0ad44e9896b0ce60c34153814f0dfa29e42ec89cf0fb6084434d84e709b21abc46789b710d60404205883b1dce1c042e440d7856a274c4b58673061a034c4c7814f0dfa01ec13489cf0d5e21ac41d83a9125208442f687db01ae109421785c9064a4a6431689568753053c15a86fd00f6179c4e483f50fb509a603d85d904d10e5617b82eb07c109a64e483f5133d035e15a89d30ce6295443687b310e61e64186914f03ae078c49f862101ae0afc1a4826881af034c4c780d7242e23e21a6c4e5055e0d32187c06f0816132a15ac5e5056a272437e807b088e0074012844107da267c1fa89ad0752177c2f584e909b627044e78929010e10bc4db85550a62102c6ba42b58bca011c15a86fd029e1c7418789bb09ca0d3427585e512ce266427289a7003a009401583ed119603e406a85df0bd62714043892300de2bc46b2430f829e1c7437e869b088e0074012844107da0c3c1ca83a9134a13a426d88c90bd626c42aa85df1242021c08089bd00de0c54205821123ae32a46ba88430e061f1a1d4c047056a1bf4272834d09d613944b183a903ce247a1d4c4e509be268c2f2891f118e00b400e802507da08a40378207010e35bc20585df13510e564cb84e513250c3e0a7871d008e0ad419386fd00f6129c1fa89970bbe17ac4cd891b069a258418784df13290c3e0f3830900f60fd433a86b909320c3c39e836d860e0af21a6c6a10892111c00e802b09d61a1c7c586d7076e0dcc89e80f510a10c3e2be869b108619443e782a7055225244b0897106e64132183c34907bd0ad637e80d300f6053c37184e5130617944c481c187ea2602069c07b029e0f2c06986fd0e3e1b8c15a84e50bca267c4d683f51391034e06989d7029e070416d83cb13a60c4c18389c90df6274c03d814f07ea26b4945886b10ee20ec768830f181e24341e1897d069a13644db434d8d32040c8ec820d829e0fc41f6820d0bae1c2c10a840b0c4a13342979226861f18ac31f86390c4a1c2c10a8860860f0c1c0a783cb0382034c4eb85d90e160b6c4e983130bce1cec16b86fb078e18fc8188717181e1b442978545121a25f44db83a90552102c08184f0860f053c1e581c10bce1cec14a862485af0844107870b153618920e0c5e501a6272403d81c11382267c1fa84e51359070606989d70bbe273c4e4807b07e20fbc2f58929133e0fd44d684e90d0a233c76d81bb12fa084434e83a5055213a4467831100de136c4db81011d4e227a095c68505ad034e0a783f107da1cac069812b0382) (ReplayFast.packedGroup 6 0xa4c49b86230c9618ac31c89a9042a2222153c0fd06be0c4c346866b01c60fd41ee86af1df619c443681d707ca1ecc15382bf05ce032c11991f503190d7e34683b307ea258c1af8361075624da1d9c3dd06be0d8449d83ab84660b9a1d4c97307ea25da173c8ed07ea23ca16dc04705b60d7406942db85b603f4023898907ea0b9c4c142db808e03f40a782db12f20d54344884d07ea269439689aa86bb1a244bc42e786aa034a0c7c04706b903f602380fd031e0b9c1d4835d86ba034a1d4c18f01fa26044cb83ab13390b9e4c0899713421c940a740fd831e0b9c07e83bd1d5a011c4bc868b0d0213da07ec2e7031e265c01689a1008e053c390899d0d4217ac2f283a907123bfc07e43a9805a007410383df071a1bbc5b3893485cf01f44cf418f831e0ea44ce80e3092a053c03e899f05ce0ecc311864b0bda18e44d08723164626021d9c91b126a0a444a48a9b0bd90ea600e802509d6021c187cac901c5063e0c785eb1339063e2f080e3092a011c03e899f05ce26640c7898106460f7c47a83e10c960bec377418f8cde01f44cf814f0452063c02383130e461abc4d0886b10da44e44bc883b0f662524346821512c22184746862b126a188c32542e781c6125430f8af4828b0ea44d540e385ce0c3c0a288ab008e038c345897907661af40a7430f89ca0c3a1d4c99d07ea271a0a2c4a700f60b9c1fe84eb075205121fec2e707fa137c20e83a9094e0ecc03d814f115e0d9c1fa87231339107617380e307de0fb43628f2887530ecc0a7860701c61a241d443fd894e0c3c27943e5918a0fd446543dd8d121a344b343b987263bfa1d5c72d029d0b9e173814e874b0eac1d2897e875f0fc41f5861f0b7d0dce07885ac85cf0b9c1d788a706e622b21d7c0e30d020ebc45643b385ce229a1d7c2e7114e038c39283a98dee22d21b9c72d11610dc632486f886db2614298899086cb00740158fd685e303cc26142e781c60f7c1bc838d114a227417382f107c20ee412288a085e30e341c482ef06461bbc94a8b6685cf0b9c178435d8d0225e21acc0e90d1616b21aac68b12f10d362128d7a86973b4442e430f80f617940a2430d8ce60c348cb917e8617045426b430986320c444c6430593e23b12069c0d300fa263a06bc07d01ae275a17cc53313710b96225912285af0f1c9a742c18d06236a15ac035235d0a9e33f862685130c2c798425987d2127a11bc6a311d508ce1cb8efe841b16e47e4420988e21072100c283046d070623c85d480fb1b6403e41ad869220c204ec09d096906a612c92ae834f018c7ca41a5806249ba0b9c3e906e1039e0b792b681c722cc03ec17301ce053c071807d14f248ec77982eb077a4d3c0d28927127a0a444aa41a58e4e1bc20b9c0e7029e038c03e8a79077a111c00e802b242e2ebc77983df0e7e0c941ba80f30207057c1ad40d180ae02da03ec0e301ce035c03d804700fa0c8c91d85e125320f844ea89d112b60eec1db836d0d3219b410a890f12fe179c1b3869312da0c3488e81c080fb038c07381a7020617640688927124a19b434c83eb07de3bcc1ef81a9060a0c9418d8349122622e448a8215054e1abc435886d00fa1ecc47e81a51e6205cc065891d02cb195426140d181a222a400b81a9126a0a444a440d19dc60344466831500de17644e682111de60f7c0d4831b069225544b4867905222ed449e81d70aa5034600e8025010e11043368317035a09ac77983df06360804357829110da1ecc068849502ca02da068c349114622740d2838b01a22252100c2911176005c44941ad862e19b477983df06360d240d48943117a1abc77e886d125a1ecc1c581a501a2237a0d4cef305d60ef49a74103834e038c07380d713aa24ac3368317035225b4081895b25320f7c192834911a21abc77e886d12821ecc1c581a501a223ea081c0d701c624ac4ea866d01ce083c0d6832507c20c5c34c83bb076e243c4bf84e11372295408191d910ed06b600e8025010e2b2445a41a9808e039c18d83fc834f011c07180e701ae01ec0a781a713aa0d9c4e587db125606a494c895b035a25b434983e4835b079c0d681c189ce23420d6c79d00de3c0a0d4c9cb13aa24ac192831b11a225b43ce806f03ce21cc2f6879915364dc44ad41a7803a009407380e31de60c940438ac907be0d24779831b1162226c4579195114506363fe8923122a07a448840e381c6139407380d700f606341a6835506ce26bc4b685e90bb6137c275892b13a226e44688309061d06367a080e682cb0b040554145915e22a41fa88aa825708244d240e381ce035c0718f4106a9038e073832702563bcc2f280470d42039c06b807b0892111c1b3896d0d0a0d74071412b81ce0c9c2f280d700f604ac2748ef306cd04ae073832701ae05140958ef311a105162f280470d4201ec1f886550d0a0d9c5c78eca8257039c19392990bca011c35080d70bd63e2c2ef867d069205140958ef313950516779892a82570c2c03781ad041e08444a940e781ae034c03d83f107de2644073895f025617942ef81a71312262c461830b028a0fd44c186851db617ac4b7891906ae08441ac414581a62602095c14f01a6263439389870352034c0a7898d0e4e261c073895f0cf2035c4c8852f0a8a15244c289010256230c37d80d3131a0a9c186814512de059440a88752281))))) (q (q (q (q (ReplayFast.packedGroup 6 0x11743ff879f1f4a01b424180b907d210c4113874d07d23a2c5e18d8b1b6a095485191451ba60cc424242279eba13f47a38f5d0e6a041427f86e7160908966e78225006609a2112c2251fc23722112cdcf044a089c134c22f086108966e7860b044e08946e64227806a3732112c45d084e45ec218928509163e943ff88030cf612c42be87eb0e8a167c8aa82b51072040418a876e84231174213917b250a122c7d287ff100619ec2be82110fd61d142cf8411254e0ad441981010695063627b818d09e908862808db4841f09cc1178251085507e6105919c83d317f413985fb1fc506ce15582ad0e6506ae349831d05b106863498f00831f29bc0d981af035629c20c6c68f1f59053e5dc878322662ccc2ee84dd218d051601a83fa825b1c7c3918a6281c317c42d240dd81c2000c06e412ba2264d02093c31d03f20e6a07ec0b5270602e2071c01d0442089401740d7803a3f0c98e8714816f109c759405d80ba089a03ed0a71ed501ee2a78fc280a30dec920402d8be20144309401d80f60074173402b88ba450c8838414804b079c186401d80fa04ac00e80d7088e00ac8ea93371e2e0b040af81a0803b1a040958ed9029e051406b812b005a038c00e8025092a17ac2f280fd016e13a426d88d5010e032c09689c31322272c468892b0376049c24b83b905962d9c4a0412d888e11042aa869b031a25d44c389b11192248415483b100de0c44080812d0ece3b9c1078211129e2a6c4de418d87da1c9448c88c3130a0db40378d750bbe102c4c540b7816e03f20a2c6f90257192401640d785621b2c06b41099eae1cd206bc6a10d023e2a069c6810de502de09582a7118100b603e82bf028a3c3c03e818f00fa034c00e80250bd6021c03e85eb0bbe04240a2823301fa01f434080d30d420fc41f780470cd21b2c01688c101ae0e9416784df0af214bc1bf8297123900b603e86810212051411983ed01fa053c0718447088213941b984db0aaa0634178829301a200b400e820507da038c32281e9016e1bfc04f8fbd11a62642084c0d300fa007401285e9010e0422069c07d04d2034c31182be81a7034c134807d028a112421c8f0f05110bc61788423085235d2178c34d1d01034e03e84e9029e0514069868109d618143a382f112f2179406b42f1850e347469183d504a224ca06bc0d7029e03f41b3812b0e4a3c3c4604145828a09a20d0c07d0d0203f400e802b05e203ec0d0414580fa0b9c34081450d4203f41f8802d003a0fbc1f6886f0cd21bbc17c86cb0bd6187c3118207069e06346f784231cbd0be63508b1885e30fac00e83ef005613a417842e780fa0afe06b8f4101a505160a28108854f1c941b3414580fa1a8415783f107de1a1c33480fd01c6112421c8441028a15841538f9112ba04ec274835b0bca0b9a153c0e3028a158403e86870642009416a906910a1051603e8145054e21442f580251dad0a9e03e86a1055e112421c86ef05131794314414580fa1a8415782890dde0512144c02510a22d5476b4145870a034a03fc2551b5d01f603f807d01ae187c0a2826995ea038a0a2c07f00fa035c344861f0bce0ebc0a780e3092a0d1437c91d507124a5203fc07d01c6111c1f583ef00560fb40a2807f04d202b40a780d70d16130c09d8495068a13d41ef82ed06f20e3c9af8b5284d301fc0a2807d01c612541f583ef004a11040a780d7068a1a2c1b884c3071e0d940579299122d01fe03f81098172038a03fc2a7028a0a2403e80fd02120bbc17d83e101c61a942f6807f0d4e01b434583eb07de130c0a780cb057d042603e826902120d140a7410984d20a240a2868b07e20fbc43786690d9601f40718447088200ac17c84dd06b20c942aa815f02124a6447142f9828a0a2434583ef07d6130c144801d004a021c11f918100563c3c079426980da0a9c0a282890d1603f403e844707d60fbc01284410986136427380cb10d23b5c2f0814f057e0f841348578857f0be415f89d5119a26d44e683090202102c2be812d0ece20ec76885c30dfe133215fc66f06261c8c35789b9057e234217cc98d130a230c08083191e261e72153c145051201f44e382a7029d0b6e352936f098d0afe43a81011dba04b2153c9cb0d16111c1f583ef004a11043918721131226ec1878579098621a479192c885270a4c4e182f9121d0a4e14989070a622412149c5350a7626c20f4ce71084639b20a2c07d01ae053c0f4804700fa0d9c0a280fd01c60fc41f687230e4223040958495072a0c3c32585d707be17b412087cb0ddd0a2603e80d683d303f403e8367028a038c0a78721025612543228af483430d6c17340d580fe47da03ec047034201f406a835d13a607a44b5831b1de507a61de8ead00fa011c1ae88cf07e20fbc339914110da1ecc0f48edb0d1e26b474c8349051107a6071801700fa24fc1b5923b1dfa24a206ac1a100fa038c1de8ead002e03f4224843901aa18a449f88cf13a6272418c879d07ea19bc43689ad0f6607a44b58307247907a6071801700fa24fc1de831b0d260f6c5b382cb0b59035607181a1077a3ab400b804701fa25e41aa866b0d1a05147c083a903d20fd41f283dd1276450418c80d506a63caa0f4c963134e24dc0f483531df5068602380fd01c60b6c24a80d3227225e41aa835d1d4219ac0d0814511820c4c15389a71296) (ReplayFast.packedGroup 6 0x4f407e414b88ba0f64186857108ba12343ff83d9029602dc6508ca50689052e22e83e91a96379c9788fa90be2368c6db8f9d23c2378a02dc48300ae052a01bc0f500ee36641ac8dff04da387403b8de5016e355c020835d04ca2d9c1af8e1709f615c422e805b1b5e05b41698349006e3d4425385271d822014900403796ce379467e8cf908ba0fa42c69201006e05b40e58571100207b47bd916b07aa40a47cd85ff0c0212ac259909085a737cc0bd83cf05722b7456c831b05a50d7e02c8cff050e120c0cb8f7102334c8c1419269214e3f4c26980c502310d7603b8de5016e355c6e181cb04ca2d9c0b3857107d2016c1ae8daf02ee3d4401b80bd15ca2b7c25384d90f222b8c40c840d0e650d766f281cb00ee02dc6ab826508ba370c5b3816707d2016c6d78177006e02f456f920110021764009840f15d109b66f2857104d90d66241805686ab49d403b430f8b320c3a1a9d0b30f210c1602c8304869b38dc02b8e7e8697389c02b8e64868b11741f4848d04de2002199c6eb1ee909be3cf8f4704ba072c2fb81050e6a471c7ae9157220616442cb86db04de13f43e8426d84da4742154c0c107820aa2190c27321b504c61f480352232470c0d9907302610c7e00c90fa861f108c8ac803b25050c366a680b71bb50a9e0b78b7885270f3c98440f58c8a03d20f6c80110123dec3c7878d205242f40f6414b9a9e377405bcae1221602da07ac0f508ba01dc0a590331bba38042b881fd84da12320a5c0f508ba01dc9008483017220047bd85710296109c6a78d5908ae16c4811924b258e100c6a284a71a8600540b6879120524b720a5c8030e8a20047bd85710906052c05b8d4f1ab2115c2d8924b258e291c20184a71a8615e400a879125b5052e6a58ddd009e115c81190591b4503f6143813503f903d632280f4811700d48ac880101161ffa07ac42308ba01dc18680f5000a000401d80390ae2456440087ff1ef61e7c3f58413098a379c6d182930276363402c8ed701fa1e446db8eb12676094c6f191e11bb503f6253814a81eb0c3403b80f522b220043cf84230fc20fe41fb822d0952129c2c9859b22b2201c3d6880122da182c6d8803d027603f46cd80591dae08a46828d010ae211741f492091bea0a9c96b8dc4854f3dec0b38501220614a435d885f10fa1bb412892bc81fb45643ff87eb0e9a108c02a906115a63a948b482a7231d03d6211915910021f841fc83f7094e12bc2548de70b1a456440387ad100245b422e83e9050e120c1498da31b1a33546698ccf007a04ec02c8d810bf23b5c4349103045208e46db80c11faa03e407a81751bb648c41e791cb0542093c135928f01f90c3618680350076352a186c077061a0c3c8ac88010f3e0c4e1168d58861f01dc8ac908f10050c368ac88010ffe352c045c4230fc20fdc25484af07f2182c22e83e9009e10c47d2822b04221a7404584fb036617e43e243099f4e4c6203bc0771b9d0c1e9bd886685f71d343ff866483fb426c0fe405b80b24b342f38ed6803b007402d42f9803a1872178c01d09910b9e00e8a608227007408942d9803a2372083c01d020d045e00e8116842f007410b42d5803a4ad2167c01d1ec10afe00e91488553007484942a5803a3d4a07fc01d08a100be00e802e80ef03fc03b82870906352466682a9057e0a946c580b5059e01462dc85cb047e35a493d8f991ea24dfc8ce843b087a4904028831f07263f7c815870d0dad0b3e2268dc8854b03fc03b8d4905520afc152845d0b7215742538dd904aa15bc292930a854b372412e860b0082333422e82650bee0b3c114823904820a9413581fd05aa396c92d92cc854b097415242d5999a0a1c2418f7103fa3f546e98e5b06b6494c27d92e2859f01046e4825d00b2021c167858d0b023762167cdc91ea244c42738dd90ade2eea160c4e90bd90afe1548dd704aa3764156d0970eb61992155c25d08ba0fa411687d50e6e3b0c4038845091a145c22d42a99baa01dc6a4903301fd07f6143848321323dc207fc0ff09063c542418dcd0c16015c8958d8a83ab07f41d140ff81fe375403b82a91b9237346a481d5142e3682154c6451bae121c6e640ff81fe373212bc23f0252062e05a91e881ff03fc0c58da103ab00e4211845d0962122a0c5c0771a92120c0c580b52679062e03b8d49025301647c940ff9b9a03fc6e58da10846120c2e884b11e5a1f9476087190a5503fe1318dc9090603fc78a8dcb04ae286a07fc2a91b9201dc2418f1504c6372c12b82ab090602d402c803d0182098c143813b1dae03fc1208163209503fe00e8059007a0234060802f02860244065813b1dae29fc1208239025207543b3865d0cae1df47ea82d5169646b407f84a715a2062a155cdb902f22b7a154c0771a910a4e2318292854f04c413a881310c105462588526829b17f41398253029a14040a88cba851f0f1479a828e85273a2c889929e8513214c65642698bfa140419987a504b1089e2be883d237d089612a8dd481174a1443d848a80ef373c112845d084e0fa46ea808b1f4a200440387ff10061a747a3879f0f5a1fac3a29155198e09a400280311b420a2412a85f7044e1cd408290db22423d7415180770dce1b6c2be826f09fa0c440808eaa85131d341f485f11d16123c5e18f9d1b16372c6da91e11ba509a60458801198e)) (q (ReplayFast.packedGroup 6 0xf411342699fda207c0a8425f8ac613ec42391dc849b00f40468059059e142409ac0591dae04d47e9420180b208fc01f820124d1091e7e9926883870f542b981c28117022c43841658cc6059211ac27104a24812113c08f018200ba10ac425042300d486683f8840b094c6c740e381c6175a0c5c5b90611061697e8ec48003101c00041838dc21cd20b5c74d0ffe49dc701414b8032464a098c5fd1f4504a634f84168233015c6cc409da2d64a5a04acf470e69022e7c4875480a30cf40af40378ae201da015c16b04d1001623f9104800300dc03b802b000a0004143823f0b724d8c0288483016a117402c8d69040216e47a8823f007e15c414392cd01163dac1ad811b09d2139c16d926924024c8c404817d2695022e2dc8f51047e00fc143820100b235a47b584e7027e13a416d9269013a4c8a000c00500ee00dc000802a80b7098480c400188ba480400087ff0e9a438c0be910908ba4a4c048823f007e0a1c24180b500b6108c0448ce11b7637f4992850f08fa1c3c183405b8002024424180b50ffe1d3422e91eb22121fac11f8571231e02245238a0d09d6139c52593551489000622e92010ae22004404878d00b6000411f803f050e108c6708d910402016467392691dae046c991937721750006315808b00023642045c60b1e8e120c02b81470bee4024701405b8c8a366434a8dfe800b00dc015805b00ee1174002808b2402117487e408b81163f846ab408b8b72015457088030e8a4bbc3228128800b01542b8845d090602540028d4f051a351c8b69159265241846a287ff02fa35547f487eb08fa143c2098fe50c19001602a857108ba109c570911120c220043ff880302fa060c0c287e10e9a1fac3a28ea522aa49ac9778215098a1a7c0988dbb1bfa369c287847d0abe00147f4405b80ee1174900808b10023d1c02d85f704aa02de8048d5a80b700dc015862b03ae016a045c02b011619146cc408b90061d1403b80370056022c2dc86451aae013c97781288117120c11a8645005500167f28e9880030fa422e910d10023d7427e84ff0bee440c3ff87eb0f3e3d1c2b883d9020a1cd412a85950a323d2c002800122ae091c20a83ad24521a7416f87cc80b70fa422e88011eba17dc7a381050e6a095437385190ffe1fac40087e10f3e49ac8e18226805700dc03b805b01160d54143802b090615c405b8d430b723d4411f8d9b016a0a2c044827309ce28b205bc5b925e24b346c3402b816e4b1c02a80950ae234046838d051c023714211916d22b24ca401590611b6220043ff817d0306061470c804301823dec3f0874d0fd63fa42878ea5231e3f9410a84c5026237d46ac9279066608fc25384ff094a097c09d8f370af6329c8b8833f0cd102de6cd8d910ae2474405b880081eb0f0418140b788461e7c7a3845d07d20c847ae8735000a1464245408b80b600dc0458fe11c3a02dc6cc408b80b601dc0458e1d1b3204646ff408b806e016c03b808b258e03d208cd1ef22b103d602a845d1c02482c8ac408b83ae36448b68d870116350c11f84830315016e10280770ae2046402d83f3029603d40d484fb049906a670b90331aa903d670e80f51ab1052e0d4805b80ee00dc08c8483046a016c0a5821109f615c4126cfb123a108466fe8d5522da45646d688070f5a0ed450b8df08297052c700405b806e046403b81d707d22b843ff82112146016a11ac0571bfd016e02d8dfc842338740458e0082330464102c60b03db120c3254119806e04642418fe10c9506a603b803715c2013c401874525de16e47f08129a59a36ba08cc077006e15c422e83e9050e04640948e011bfe33846a785b3007e08fc8e885fd1002201c88187ad1b760ed40cb8deb223e09847e78205046a40f416681d31a623fd2094c0370906015c2d9828700ee45b48ac8801029604a440387ad076904a63cf808d08ba0fa40948d45197a369401f8059047e3f3c1309365207a0b1416682051d7a17f413990990392440c1268d9f06623fd2094c45d07d204a48f082cb1f9e03f46a34129825235320a5d16d1ab204a46d841198a5e075c22e83e9009e2b84400880710061eb43a292ef00b638046d383b51bd647846dd80fd8bfa440a07ad0331c01016e01a8211086100de03b803724ea016a06fc58d0565016e01b80f500b502de745874d0ffe199470f405b80ee015422e8b6710e209c43aa87ad24fe387a01bc03700b601dc6c68cb3195e15c422e80b680b7016c07e803700ee037c020814b023215c422e848d10020f641f481a9175633dc679826e83532eac6f141198902016414384830a1e065c7b88f6f0231052e22e8571091a20043cf88070f5a052c3ff83e9035217dc155916b1c3106a66f390a31bc5052e0cb911f04d6065c287847f04aa49fc0d48de881bf01dc2b8803708ba123440083e901be15c422e848d10020f641f48cc31b6e32fc13740fd806e01dc07e8d8d061e364207ec48301ea01dc2b8803708ba015c6ee8cdf19b602de1ec834480b701dc2b8803708ba016c6a18d8d084e2b8418780330ffe364488c87eb0236048c8aa8d87098a4b3425f85e509e5016e03b803701ea052c02d857108ba0fa41ec848d100202dc6a58ca1194a09ba05bc57108ba12343ff87eb090602e421380b725e2455466a8da3098a029c24184bf259a291c2f2857909e6) (ReplayFast.packedGroup 6 0x379204ec16b1fc241ec24180d1051a02cc322828b249a16c4925801510c60cd41a1835f06e602742f0841f09ba136413885b107660eb418cca5713ca296418c88d687670eb452d409d813a28421b9c5df09b6107a04ec5b1141e2264925866f06e621cc41b827101390dce3ce914113b644c4504409d8b3a15fc04e8d9686bf28bc50381ab0bc217ac5138a31152e28ca1a1c28b045e01bc7148a2f13be168489884e9106a289c3308a32866b0a2c5158343066a09c420f83ad09b2291a1a1c22f1c510cd62f08a0c851b019424180b90fba14da125c33523a105ae0688dff01a2092c3228e0108c21e046c8804d02d6461a125c0d11bfe19140688e01040b0344862846110b6170465685b5100e37f45a88e0281a30814068824b1b064a841af424b849608141af927509bd081610280d107660d0c1af8205076603446bf91dd0ffe0f9c04e85ef09f600046bb828d1b0a118c1b943b381a208140008d77051a49846c2437388f2173c3ee84c920190d7e102848300ae03441b98d5d0a3e357c1f384fb08a2358a08ccdd725f63862068c483040a0344214835f051a081408c84292256000470492611c390eb62b1856f1c690466102842902320dcc241805707e60f9c1ec845909110dce102848300ae0a340008d9b24c2364a08cc2050906046217dc86323e2012c2e08eb9215a0eca146c62b049707b4102c24b000208146a8424b8c8a08146ac820504960dcc6aa424b840a092c4318d430096356c17d8eb88497081420384e11aaa47741468d5a840b08140008035085219141f38e0b08c2466432f848b1002201c3ff8d9309621eb46d48077049637b426691e101fa36f2125c64500020ed470542058a420eb42148461006a122c25884a72332200432f82050a420f9c6c3824b253603f46c4424b8cbe14841078d8c840b148412585230cbe0812291c64504a637d2125c52104960eb632284291bae366c88890ed02fa061c6e284ab1c31092e01a84290c160f9c2309199075a122c40088070b6a092a290c4830c8a126e05c853684971e7c116867b0bfa092c24d87c484971e7c139824b06af0d5c2fc87c50c6618c4360857d205d0d5e34d869d0c690cee4318069002a008423b8b47158205d419d82c706ad147e231845f1ab913c699d8fe689c343146a844c98096132226fd26100ed133699d8e068997195c77a44c9898a1d343fc8097098714f41358caa8687158c6bf415d8da60572169c3430da60b4a255c477095512d63c8909f20c511ee23d806509aa134413744b389f64c4a255c86309a2143c010855f08970f0c0b0415d8daa03fa0adc15d02b60cec062844a84d302f401c850102ce09a47f68ccb03623b32252c48f04fa213c3d78fb289470edc1dd8fe8893f143c95840df9ef63d1c57780df2025125e23191dd09f62d343ff4487a6ae37f21b7c56906dd0dfe706837f0cc911f612a8c9286f31bfc1bc437f90021e7c1bf442d885a123222ec0011bbd1166231845f1b2d0dbe1b7848c88af46e47f644518dc226fa226c6f925961bca14dc29b0d1640da225c23b2079112637e91e6888f0fa420e44418002382a21cc75701350fbe80f805f07dd10ce11d81c0825715ac09544318e0a21140048796885f44b48e8412b82564742215c43b0781109e0008e0887630f9c1d88f8e884713ec2368187101a09c4210c74f013110761d88e8a882f017c57a8d68881f103c5a64415886e4b3487885dd1ed1103e4468539260d0fbe1f7923509ba103c7cc44138f8a214c3174411a542364a207c437083510368d088171f190ff601080fa87e317747a8428988d6004414443efa49210dc020929108090e6602a90b4869f0e641a743ed842e090a1f5c03302da048c8148821103a1e4c3ae8fea87cb00a408b43dd89ba3d421edc02d1bc50f666fe80571b2d0f162cc8b0a805b09742cc802c876709f475143b18eae0bd21d7c46f21550eb601a842925090eae27d81e887534cfc38886cf01fd0dbe40387ff0b6a1fe41b7428d88f6019437f845f0ad21ffc14691df0ff209ac2e08f8d0a8610821d2c4fb07ce07a623581e886ff08b46ef428d88f601942b4846b0dfe201c3ff91df0b6a1fe42e08fe3084210cc146437b800237e21bcc2730bfa0de41164235845e08d21b9c3e706e50de6417863286e717f404e4341847e3eaa169c2d30682023c07f41178032045a0c5c23f03150dbe2358ad486db00e4536436b808618621b3c3e720150d962379016846f162c11b41178946045a186c30d14990d8e63b8c750e3631ca1afc57903fe291a08bc11709ad07fe0ff835e85bf2db45b5871b16d1070623c805f05be0704934436197461c743938ba486bf396c96f8e5882a73ee46be81530e5a29921aeca0113f61cac4fa4359a6f228021abd06521c20c0a1a7c34f1bdd0d564fa89ff0e46280a0b8c1711bdd04b6943812d204228fa1a8ca13142a28421a2cc0713de302219fcba3166a2e7219ec3c901ad0c8659f830f968a4d9c5a1430d94961c6c5274309832a4c8a183cb37208a325438f8c5c85bf1a9c95442db85b64ccc61e42db85b60d8c1ab8c2e85b730541a88c1c82e305c46d542d38daa0d0a166c123009a4baa159c2b317190b161e490f285672e7c38f8ba085571b9407383d302fa4afc1b7428d898a14f2137c7a1014909b686b8076844f))) (q (q (ReplayFast.packedGroup 6 0x17c413e80551d16479c3a886fd0fde46442aa400180020d3a0b8c00102e105a6000816884db00046f74269800233aa12fc0011c2509360008cee8497000470842358002354a106c0011ba108160008dbe83fb000470a41cd8002383a0e2c0011d1105460008e2a826700047234107800236aa082c0011c8903ae0008e0481bf00046f040d1800237ea040c00119e1017e0008e22806f00046ca402d800238c2008c8110aa9000601b802d0c8a0044040800110b6017c6d885e121e1017e01b802d0c8a004400090d91c32034402f816d0962097a000c001006e00b43228e0a810300dc040802d0c8a366a068c037049501de698816080bf071401bc01108c200dc02f90d901be01dc42d85c1085d02769618db280ef120c0088081013a36446cb8d8b016a48047998801262a361a01bc4830022000401b8da904ae0dfa01bc011010201dc0008d9300b202746fc83e7006e474440385b510021f847bd8ce308c200b4305816d09624b0c4078fed02a214b47038dbd09fa19d4002826b020a0d5a040c483002202040758091005a1914068844081030044075803f0122120c0168645010216cc11f828b016a35a493d937f0036007c8ce810704c20a4c13e8a288257134c0c9813281d703ac09541c5805a191404e8e0081d703ac000802d0c8a004486c8e0a825703ac0408463005a191470c818723b63d7c3ff40eb81d6118c0fe8571010103ae008845d21b202040958de2810303ac03b8463005a19146eb8dd304fa07346ec402d8102120c00881c5005a105c21341ed82724d22040c1ed005a120c04e80810696004424181c500ae00b40008e2f013a436471991db10021e7c86b822d0699020604081ed08c600b40008e6b04e209442ba8e8683db00b46ea41cd86de00420e2c02d013a37fa068c0b5261d020600890d703d900b60e6809d0022120c068805715ea00040168d8b07b2364c8ed90d7261e20046cd92c51b1900b6241801101a2000457a81cd041a00b4987807723b64bec0c3880900961e3404081c51c1900b60e680d109062bd4106802d0496476c10282351001092e008807721ae375a016c12b005908d67a383c4805b331c0168dc8841b00040088cf31c0e435c98783db1c310816008845d21ae379a068c1cd013a00446fe845f1b9a476c00088070ffe37e42da90d71c02034490c8d90839b120c00890d900ee073402b80010ae210420e6c011013a43641bd411f896209a2075c01121b201da04ec01101d6435c0758645013a109a06fc01121b2396a04ec011023e004403b800104aa02747038e0d23b6037c400409d802201dc000809d1b26016467480eb049a07342fb8255000a09ac8d98e0c839b120c0088077000236a40b6809d1b26016407585090bee15c412a8ce9050e01046de850125c63a7c80e817d1ee209ac14190a71ed608a414e87a91c1a3dec7db409d813a073400080eb0c8a38220e6d275002209b4075411fa1ae03aa08cc37d02c103ae00080eb013a382a075c001013a04640758461006e38248e88801100e3d1c3cf85b507e6073208cc09d020b075c1bf40eb9fc2377a04ec09d0022120c05a83ee813b004442d91a100be17842ec83dd1ed5004604e80110002354204ec2fb00220a346aa8d4326ae0272068c74d081d02ce13884310209004619a80d1000202740088d93200e381a008c205066a034422c8483016600442e784790fba40348bb8b47009603ac2dc820d211610f492a84db0bda011c10583430e1a396c4748a5f0c8612346be826b0ffe21fc6ce40eb8022046407587dd00960dca075c205002211e45a38119201a13142e7833501a2116404e8cb11b1a03ac2b184fb23ba097411788070ffe1eb43fc84c30539046600887dd00960cd406884591b2e08d46f140d1813a000419a8011110a38341af8e0680230cd469e80d100220462068c0d1013a0cd469e83ad07660464102809d092e158c27d91dd196632bc6c68801100e1ffc401825d045e3d1c3d6916f0e8a0ab4923824b091e0a8c99a858d04ee09ec18892cd023e361a08cc335075a366c02681188767365c70c8de3009a09f412e822f24090eb619a8d3d00020eb47058001066a0044703411f823e048c1f140d1866a34f40688001013a38641d98e5b09190ece0eb8801100e3d1c3cf85b503990eb6241849a86e718f404e435f88be15a412a85f70b4d004604e84fb23ba00444004335866a0bee93090c523e217042dd809d06be0bec65692b91b150d7e04e8d9b254215c46eb41cd820a09cc39a90db195a1b9c0e683128687422c2e5902a866b02740008255040a373c01b8e0d0dc20f5419a8ddf045e0a8c3d487ad1e8e201c2169008866b16e484592cd094e36a40b6812321cd0c6603789d8840b03440008df901a202741028d91090e498417d8e00840b034410288851c010c4e43c85c6813b0004189809d1aa10c4e1898001013a3822189c3131fc21914000809d1c160274000820f1bbd0c4e04e80d106f505ae28780fe813b05ac04e8d5682d702741898fe102d50c4e04e83190c8a0d0c6c1833510021e7c1898d4a86874c340b54335891a47442318d60863302742908d5682d703446a7409d8906034414680b3013a05ac19a8483211616e40f6900d24c2173c26d84dd09b207fc18c8a5a866b02741468b671b3209c4026849d045e) (ReplayFast.packedGroup 6 0x11420b825f046a00ec106807301d611bc02692e9040a048c018816d001a036c8678758801b143c05d800d02c20cc413f85fd1d3a3a2a039c03b082e097c237820d046a01349748205024605b408b804582fa0d342b981fc803700ec20b825f08de0834258801b0e861d3c0228235009a41642128f7d1f8a01cc075404580361d3c86c804501d5006e04c80df007600e4258820d02da02447bd80790ee61f8417d83f707f608142c680fd046a006c08d80b524f5006e11f803f090602d400d40fd810221bc212812301d6037408b8863056e06640c981f8813302643a7879f082e03be116825e813300ec258841704be11bc106804501d6436411a8f7d1f8a01ce2318204808b105c745825e8077041c20b825f041a01cc01d8045013208141d7861709390116022824b20f6034420b825f041a1d3c1f3846f013203f410240998a1e4a6c560837301be0cc404c403b820e00ec10681fd0ae60114125907b01a20f9c20b825f08de09a4048826d02de0f4c37280c30e9e1d543a98f7b0fa616d43c482a70a5212bc25484f90a02081406080b507be0aac13e8a3d04b60d5a061c41704be3e3c745849c80e708340fe841704be129c039826d054e20643a681fd04da1b9410683d302de129c2b98091016a0f7c8738f8f1d7227d408d8235009603bc04140738982129c01d820d03fa15cc022824b0186105c12f8073046a04941028353075d0496040886f0a1e4b2c56083730cd20cc404c80df03a62bfa039c41704be083486c80eb024a023c01e808110de143c0608175025604e41e080f51fbe085c76b403b83fa0114125907b01a2105c12f846f041a163401d80eb21b208d401a8073094e051414087df04da1d341d78fc5040a143c1b9407383fa00ec07590d9046a13441068573008a092c061841704be11bc040886f00e616bc28692cb23e20dcc1b785db25aa0d32039c045049607f401d80eb21b20244058820d04da05bc37281fd041a09b41e984d108ee1634061808110de16cc2d788630a1a008400a801f23e20e6c17c85db02f229042799289022d00ee2c68045049641ec06880c30102105c12f886f04d20934106852f012216cc2d780df007607dc06092cb04da0a0425384a9024e08d421290e900e5049e09d803d01f2049c840428186960a9a0fbc41704be0834092c2050a0205fc21c4045824a011407580d1097e105c12f908b1596037a022c0d1097e01148f885d9080904961b6823506661404102841704be11bc040886f041a049407584d1022e218c0be819900d2419419d8fc520ea1ad4136874f09e607f40b78f7b03ed04961b68235006a024405883330a02081427e860b082e097c134824d041a14bc21280730fc20fdc75f84a701be4a6c021842e80e7109401a804d08de1d0c3a787ed00e647ac75291d322be0494140907081eb03040ba82c701e90db6305841715ea095c1b6433387ce105c12f85f108de1f0440c82f50ef21d5c3a5820d0936081428784a3046a3f140be8373022e09b4075833303620ad2251c3e7082e097c17a875721b23a2c075449d846a4364075449b882e097c237888f04191126224855a892f013413e91e6891315dc2398b470912122e2bb847309a23c94865848a891b02bc8cd448b89a2414c7fc907519b1105620a9024887309fc21c8258869f04ec2bb84731f420d3a244c0af0885121e27d9160890b13f427f87f4890712c47f690f701b904a634e812888f317cc2fa912688c705f408b40c78972031a14fc29f244a3f721c0c381090a05da230c47f24c9117e2f8820501d6095428083e908ce11643e1445d840a037c075850107d2119c3ea445984e63d5c3d6873720ba0a74758858d0e5d011602280d088a316cc64644418dc248aa218c5f72249105e3238416885b09742164417882e08321ecc3d903f9105e3228417049510be125826d0dd605bc06081fd0df20f4c5008a4109463e14998442d9efe4342166cd57059a36ba214c107041a0b340e6442782da061c0e1906b21c5107e236934307990f467dd8df6876b05d487c42998f4e0a621cdc0fb25ce0ed41cd8b4085a3130494d86f905a10f361f38ff086ff107c70b41898dc2125462f40b38ae60dfa045c46d07ce09540c48eb72006022c05985050a060f441e685950b1e1f4220fc64f1c3510763278e0c882f193c0fe4411a4fe07f2138d0d103f906262fb82710311103e32c90368213042441041b58cb2403a0c7c18f14d206d455d43ef82fa070a14ac49516362be414a8acc86db0244138836c836b046c0dd81b487cb05e46dc89f487c7125458d418988da141c9b6818887bb353c8038dfc87b7193c6e343d982ce4a8c40d81c2878b430c94d43b581f64b9c91841b594ee2d840da8abe8767193c6d943ada18240421bfc3d50dc2439a1becf6321a10dee76092a286e705f40bf8fe504090c869b9849506410dbe0b3820486db0a2c5b3861482d711cc0b5435f93ce1254554434f8a1e3b247f4434da0da3f121a5c81f07f50d0e881874f221d0cd62b6851a822f49842554027804e045a188c02707c90aae0b782aa831b131c0c642d58bee1a5a100c2d504010bee258836c855b11bc5a6427787d2107427c8276851b0afc3794287a53a21147618ff2839705cc70f409988de17f413f81cb1d3a026213dcb6722e50046008855684ef)) (q (ReplayFast.packedGroup 6 0x304095803b076a05d40f64079801615dc009813b001a1be41ef80790256022c15782b11a16335c2b982da811711cc2bb803b0a1e04ec263803d1fa645c49a686b5065e46c40788493055101e61ef8293082e02446dc8179031e0a3c13e8af2809b006c026800d06fd013623783e70026003486c804d19f238246d7827d1d1612c40b6874f0eaa3dec3f087ad0b6a3fb470f83d50ae645cc150852d0a4e079436f84fd06ad01361d9801321b201347f687e70fbe3d5c3a6929d00e33a2c706404d8b1e165400d801321b209f40b685f108de107402a8e8b088e479c3a7875509fa13fc34d8f4700f21eb42da92710fae095439a8887053d00ee0cc93268037006c00684170076108c70e401b89f611b41f3800d082e37546eb85f10f8a214c13e80971bb1004e005801b08e202d420b8091002635642f8827d009a35542bb886309a202bc025844323e6479a026c0bb1a9e0f9c05a84171ab217c423784fb086a1f0c41485b501b6356a009c01b016a02ec20b80131c0203842e091f107b9004e05a801301c2002c00d80b5082e0244681804d0912375c6d8816d024612c40598e2080d301a42e98208809b013420b8e190c7a02d2009c04d003602d420b85c123e203642f8800b0b820824034801508e245dc8f8869d006a0f9c0268b47080e3e3c13e83b1092e1d3c3aa875109f2140427d84fd09fe3dec7a387e10f5a1d1467a8dc119e6359c6f880f51b5a12c47f685950b1e1fd43eb8841110e171c8eb82e10426480c15080710e0e004c3078725019a14b200dc0b5082e03f406785c1011635646a8846f0be209f400d408b81fa033c2e080b5082e022c0708e0a811703f406785c108d212b43f887571d4a09f404540fda30a02d405d84171c0217c475c874f1e8e380c12a9008819f461405a8417019e163407e8117024a1f9c3ef8f570e9a04e481c8e2120260a4475240fd816a105c08040cfa30a02d420b80fd0452033c08b8101824e04044224117816a045c3ef8124822f461420b874d042a04e2067c22907ce461405a84170b2a163c08b8035019e1d343f581b3027211a42128129095a40e48bc8ea50e8609d43f085c507ee2104254848508f21f0209ccf8f1c15033e20b8139084a382c0678e0c82731d0401a9178819f17c43ef87a704fa033c24b87230541045e6ad8101108a060c05a4101882e40fc6ac40fda30a105c2f686a9022e1f9c3ef87e91eae1d343a5813901fa1fac3a683e7006a3e3c0d98d051c1611a4212915f095a0ad475291790202219418a827904ea40b209cc0b5082e049c7c78e0b1c421094752901305222e52093cd59253a356a08bd185016a105c08b812501fb03f46ac4125882e00d40228e0b1c1a3e3c7a4929c822f045c045d185016a105c00580911ab2382c7108425011615dc6eb80af0ae6291a045c4171c423414680808b1c31045e8c280b5019e03f66ad80b51a9232dc75c87571121033e01a8f8f0eaa20b406783f7084a383465b8dce819f3e3c3aa882d0e9e3d1c1d884fb006a002c1fa85190a2a28d422d82970e62386c70684730aee09da05ac0bb001a105c70e8cf91aae37fc23783e7006a09f47c7874f0eaa1d443f085b50e8a02d47048425008a3ad41fb84af09520d5a05ac00d1aae105c70e80bb1bfe3e3c3ab846f019e02d470b40db89f6002c238846f0dfe29442b285c114a614f2067c00b001a355c20b8e1d1f1e1d4c3c48cfb012212246ea8daf02da048c7698e1e8177002c048848d001a02ec00592d31c2e0b346ea40bb8176105c6ac80cf082e013406cc63d1c31033e0058091091902ee0058091091a002c05d84fb08a6033c15680c31ab5033e05d804d09f611bc80140c39032211494e8ac315dd02ee0058d5524ae2af46f140b18a0242dc95140739b9e38346de857307aa09f4049403b87ce13ec01d81e91bb100ee237905726810036324800b801a01cc237800b049617c413e803b04190036058824b001700340e6820d00e611bc00582350852497c83d8757016a0342005c00d039a13ec039846f0016415c00681cd041a061c98380728017002c10640b1818601cc2f8800d039a08340c3820509f611bc0488235016210a492f841f017603043a780d104da1f140ba88971eca408c2159280818701cc00681cd041a061c27d846f00160bd43ab905a80170f9c06883e901d61054083800b001a07349758777216a046c26284a7218e0fc484340978be23f8a003c007001611bc04b80078a0217c4237834305ea001c3bc915081773f642598818816b17f41e640998442111a01dc03b0016025e007900080e7105c12f4045884a0fe201dc17f2206108200dd0af1d150036022800d21b203ac02a801b01a2083401d816d082e097c2379033049609fc04b874f1ef609c2022c01b01a2003402084a7082e097c5cc824b1ea21634061874f1e8e4a740fe400d80360344106803b02da105c12f846f046a0134018812325d2081403980eb07d20114253924b2116092c06f8099016a01c405d817d001a03643b087591eae1ccc0ec81dd20b902ee23790e3069a1d3c28a8172816b11bc10687430e8201e43a681a51f8a05f4006409987d200c402680cf013201c43a181730026146428a81e103be16f204cc5f103ce078c0ed87330e72211475782f4808b105c12f823500760834237812302da) (ReplayFast.packedGroup 6 0x16402b864504be3b5c040808d007a0b3c00081d708fe43644348239026a426491992c90a1e117202fc235069205ec12d816f0002075c08383cf0572017c56c81a115b9017e1a48262805b00dc068805f020e00b427881cc805b0344016805f020e023c23f850f032e03fc8628073020a1e9c3ef8f2d01d610941398235012e037c1288410820b18ac86280d100ae180c0478ec301d608b485f80df046a16cc130803f00020164228807d81c608fc1608ce680e7065c23f817b093e1fdc16980b9077e447a02fc25f01a2191401cc057006d00b6068802d006e015c322825e805b0814068802d0ace060464e8106805b041c0688039005a08d401b862b00fa129c02c83e7039a4364075846708ba17f4673811b024900b6068806d006a01cc02f81230ee2052425a85731af200b486281c480bf034409383e7020a017a039c0d1024e0f9c2588073020b04142fe90c5026646842b3846b098a14fa093c4250292041a092c5012172418a08cc7c3022f095422c4101805e128457d4007800e361a07ec0071b1503d60038d8881e7001c6c740f1800e364a070c0071b35036e0038d4281b3001c6ce40cf800e32d2066c0071b21017e003805e8177001c6cc40b5800e365a059c0071b1902be0038cb0805b001c016409b80b214240cd8246800300dc03e864500ae0004068409983fa021e235837880fb01f4128820d04be09cc1168ec30f4e104203ec001005609b412f807d000200dc43780d1041a020406f80572536098408384f1039a065c28785b3010d025e01b805704c202044378fed0b1a021e7e784510232056a03ec25f0bfa0004015826d01a2083406f820507ce0dbc280807d039a4364075846704b21f043b1877910320bec12b810680fb00fc106800101a217f423584f1079a041c3bc82cb0276446c844402b84be01f401581cd08d60534102402b84a64364075802b040901f61a4803700b201f40e6847f032e001424f83bf1a623a641698f9f043e021c113817b063e4aaa03ec20d04a6034423584fb04e617f401b805907ce13c47fb81c9044e041a02ec2550495009e65c8059050a0a0c11d807c80034c5c020802700023d442008b99086e10f401b858d00ba2d9c06f825f143a092a049c16d020d0176020805920ee027c2f380848003009c1e486a3012600dc65c8fd3006e009c3518cb90082100421b8305013e2e64132843b1ea20f2404980591ed63b5c853813f1dc200040d1805d0af213b41e487170382086a02ecb6704ca0f242ed90f31e8201740aa802904da05ec2e881ac80030f2401b81970a9215443de817709da3d040004087887610dc7a1936a804f01040138b990c95009e7a880370c8a09945b380591d260a0c2c2803700b20234020802f012e1004043843b110a00dc02c84811d264c8c2f2863f26f63ab42ad802703fe2d3c5f68be9178a1c8c0e240978082179c2024093806e01647a881371ed617a4972813709a613ca048c3d503f900de00380368117008400a80f280f312a4257885e80e7001c02f84b102a1004e00980fe80e3116c76383f680ab1cac63b404d86020bbc0a084c680770f9c933401b851a0afc304401385ca002c2aa400d8c161be41ef82931f960f42005c50d0d9a03fa003c01b000e003420b803b001638046ff8e031bfa11bc2b986ff09f6061c2a0882b0b6a2232005c03b0036002c009806d001a4b4c92b814f009a06a47048e1f084e36ba026c00b00262ccc25391330b1a105c0a792d300aa013470583991b61015670d8dad1bc605b4216404d88de002c0098b33094e114c9698187009a36cc1cc8e0c809b030c3fc84868077004c86c800b0036001c0068417007638746ff8e091c3e495c13e83d504f500ee00d8417009a002c00990d90aee11cc00d8007012217c402a8e0325f237e42b9827d094a0f5474584470126479c6f5875309f236ec37e803b0f12156c9bb83ee80ab17c4005801321b24b4c8998b3324ae163425380550c2211043094055908a212c3a68ec100e243440b68e8b1b51006e003800b0026003420b8dd51bae373489992570b1a37241438dd8800f006c0038dd3002643646e7800d082e375c6ea80990016004c00684171bae09f46ea8dd921b2373c02a857708e617c4039817d01361d3c7a38255212d01ce2878448800f001c00684171c3a01363278e20800f006c006804d06fe002c009813b0aee01e401e800d082e0244003807301160a2c13f809723ca2d9a04bcad7175a06dc53d408b800e004c09d8079007a00344ac831f0d5a03ca039c00b002604ec2bb809108e601e401d90d9001a008c6738072800f002c0098577012211cc03c803b000e022a039c07300aa09940e4800b0aee003420b8091051609fc5b38bad14f606c41b24007802608fc0058577001a105c0488265051609fc5b38bad0ae6387c0038dc68117002c0098577012211cc03c803b1dae008c04580910026002c239857700f200ec86c80731dae012c011813b063e00f4237800d082e0a2c13f8ea50e9e1f8404b826507222cbc1a084a70b1a0fec001900107b6370a04bd1e316ce2eb40dd8a7a8117002c00990d900e6022c2bb800d082e0244145827f012e0e5c8f18b671751025e006841701220a2c13f8ea517f22fdc3a785730a2e072a045c00d07960e2c8f18b67125d00ee09d84c7007a)))) (q (q (q (ReplayFast.packedGroup 6 0x35440618d5908ce02bc2f883e90aee01cc00e8d5b07aa1b842b980b1017a124c6a3850f032e0b8c0b586cd0e260f0c05d40c39a92191c00040bd801a27ec51d838f14b902ee0b08021246502d65508a7106be2ab41ef838f01671c6c55540af812e355a04dc15d068d026624a8c76812f192411a4073800e35240b680731a89023e15f87a2811b0e946ac4081811a11d407f407382c6059c7b98d4680e3191493240678dc210c2009c0130e561c945d3405f85fa01840c240278e2606740134037827a2202017c475000d00ae1e380d6804f0f1c054401f953e311c0d88b5e803b0234003400f884a003a009cb930e3a2e42008d31f01a9003e0278210800f036401380bb0056038407e800f000e05b400e803724ae03342588255005d003e01380bb005603842f8801301e20fa407e8467001e017c07a400f8022036c01b801d027603f400980f1004e02ec01580e10be23e8407992cf091e02d47ab834f02fa003a008c0fd002603c41f4802b01c2009c05d801d002202d403980cd084a00d486a8067000e03d425d92130fbe0f140794011803a00dc00f801301e200ac07080270176109401a806701ea00443f687e100e205ca008c06701ea143c01b84730aee004c078802b01c2009c05d842501fa4a9c26280d900224d1a038c0370aee009c00e8f2d07ee001c25385190a2a4a6c37c8c7480cf004c078802b01c2009c05d80fd08ce0fa42f8805f81620362009c01d006e004c00fd2570199004e00984d1016a13140404013802600dc5dc80db08e2009c05d80d90dc200ac07080350836007400f83f700e21f9c3f4824f1eae1d2c81a858d2565007e01b84710832170400f80b5094e177c8d5401f804e02ec06c802b01c20f9c2f884fb08d61bfc2094013806e11c402f84190b82009c05d802b01c217c406c86e10026114c066801f016a11ac37f862f011e214a00fc0370026114c066843b004e02ec06c86e100560384238805f0836019c0118015004217c400e80af019e15dc2458f250aaa001c1e183c908ae067c105858d1eb605ea009c0d9006e11c402f84190b82106c011801f002a00ac00e80af019e025c05a85770026143428590050b9a17842ef82070cd21a4c8d54097804e02ec370802b01c217c423586ff0c5e214c3fd8f7b1e8e030c577903507ea033202fc03700be134405a84c5012e159406c40978056038401380bb019a02d406c846b09f61b8437f853d104e023e7bd8f47208e2bba040c0fd0ace00ac070846b09f6009c05d80d90dc21bfc19a853d0ff2222a03ec4fb051101ce01b805fa4ae007202bc68b0519014633382dc805b1254639402b8c8e00da014c25d24b1009e3248036803b02cc01b86470c92038405d85f101b2097442b90088007059c852800322b5003e3c580e701b1000600e8235006e0164000800f004e11fc0cb850f000a00a40158f9f2592143c18f844a8057143c0cb847f00b248cc964402989ce137482f4027839a007412f80270132037a007c027003a08d412f800f039a436422e400f840a0dbc00e825f046a00042539029214a206400790a2804f08d40288fe101a200ac1368261006e009c00e825f007e023402c8001222a0404083802d00520744278843b039a065c03b800480a308d401b801d04be000425380570496017406884bf012607f4017c37d212d009e102801d04be08d400084a7006e0dbc280802721b246840e684c508d640a40c085672191009e11a8257003a00ac1368235006e009c068805704c2081401f808d00b200040838101023e00a40e9858d00f9009e1028235003a097c01f8001094e12fc7f08169020e092c28080bd0be242940e690d901d60fa42339311086a1d6440c87750f2247240d880dd056e117a00ec235006e0164040805f003a4c8c100401d8c8a08d401b8001089e015c068824b00be17dc02e84bf0126020425c804100b2007408780c90612065c21981cd01d613ec2b39350803b08d401b864500ae0344020844f00020204015826d00be007425f8107097a129c0468059005e3af40e8902b004e081405e90a501360732013d03b00a1007601b80010c8a113c02b80d1097e0104046805902ee0c2400e819101ca08ec0178f6b03a2429a00ec03700021914227805701a212f40208f71004e007406281d3258240aa02fc235006e191402b80d10002113c04084bf00820164039805f02ee039418480c51ee20a0c123405f80e608d401b864500ae0344000844f0496037c12e84bf0126020425c805900be3dc4991826b0506099485391c7156a3dac5358ec3045206bc14c405f805200dc322805701a20104046811300be0322039c235000200dc322805701a212fc08380df0126092c02084a7011a01640178073040a05dc05e8501214a073486c80eb011e05f41ec408f87d20724322824b01be097401b8f7104d609942c485f715d22b7c2048ff680e708d401b864500ae0344020808d00b200bc0e48001097e113c125825d01260204184805f1ee209ac14190a721b63dac76182290f4e0a7202fc001094e00dc0be8197039a40a4411878d038607f2015c235006e017c06f807300560d240c5407380e63f841a4826680e700dc015c0d100ae1914015405f846a017c01b8001097e03440b784a700b2096c1e78ed7045201cc0e6902910421eb41514073806e) (ReplayFast.packedGroup 6 0xcc08f806500e6178476b40338076034401c8645006500ee08f85d9259900ce03680b9024900c61cf86ad0739009e01392d1041a000406f8031041e097a018c20d000201b405c80a701be009c83d824b04ba08bc1328a0504860c8c0488a18804f034401c820d004e000475a87430f3e1914077402781a200e406f86450c1608340008425006a01b41f480b9049a09a412f84670b6617f4139802702c600c40ba826d04a600a40e684fb24a600ec8698ff70fbe1b7437481cf008a01e40de40318072191412f820d000217f42338425006a013c1f4820502f2440c02d87432085009e01c864504be0834000806d0bfa119c05c8425006a0fa401380ff040a14040a687f304da1f8c13082488053036c038402787d200e432281cd04be0eac0fe4013824e1562004c01305650016969800902ee0d6c00285b1008201cc013822f24ae179c0644009806200a40198573001100ce229802f008e001470d8d0f0aee031c0a4800b0b5100a60208073004e08bc0198453005e4b4c02380050b6200c42c685670012343c6d98e1f2642048c0b6825d01e20fac2f784a70802005401481bf02fa02ac13583ac805300cc3c280d90f0d00260208073004e08bc01992d3000a16c492b80310b1a0f540148daf024605b40e387850f0e1e3c3a2933500122d9c0f54027a4ae37a401392d324ae00c40208073000a16341ea8da30246191c6f3857302da4a7486f81c6804f00142d892571bc9007600e809a800f009c00340bb8176001a0abc185000d02060408006811f0074047407180e2001a005c01d0015006e00e801a81c7007407141558702001a0a8c01d0751053e137800681af007406b414985c6001a0a2c01d05e1050e21f800682830e1c003413f803a0b9a09ec01d05b104e644180068217042c0034137a0f2001a09ad0eb000d04ce8f08006825743740034129834e001a093d099000d049629b8006823f216c00341159faa001a089cf8d000d04469198006821f44ec0034105910a001a080c01d057d029e053800681ff1fdc00340fd803a0a9207acec5000d02ae055800680c3018400340f38902001a078c01d01fd039e1428006815b02b4003405980b2001a054c0a9000d0296052800681cb3a6c00340e1832e001a06ec19d000d027e04f80068143028400340db88fe001a032c065000d03663c787d881ab278c51c806f141500c6020807325a6368401880050b1a495c2d88dc91baa08bc3ca40c5803a0a32061c0c501862acc3958aa481871c743928aa281672ab4059835e816b001c83c8f9f01b102c61ef829307c901de0038207233a07440c2405f80be001a031c00700c6086474d402b803a001c19e802b0151015e00e8056800b191c3248004809b001c04f917c80230c1c00887270e421cb4635401180221c943958c9a8023319c38e8c68800b007400391cf04ca2d9c05880c3092a0ffc25e84530806005400c92d3226601cc1f98475051a004407085df000a05dc5628ae715da2bac06e8675062e1abc98f84dd10e6468441b822f01aa175a002c01d000e44cc9698453009a0ffc25c84bd080600548e7804700e611d400283a900ee036c59883cb025e02ac0ca8ead016a4e145e9806f151102d65e7806f0169036e1178de880ef2e0c5628b7d16fe2e14337817b0e4e1aac1a4886b0f92036a002c007002a00640cb80050a1e088c03b40db803a050c1d48e1b170e14d489f8b4901b62dd2070c007003a17b442d84db09d2212406e817720be0ea407280e116fa2e045c38b8516f6102c298871d1d09038603780e081cb2f445bb8bd517a62f345e785311ce503865418a85151629f45448a810a624bfa06ecac515be01bc5354011800e11d424a84b925a6004499581ab0bc217ac7cf88e51e8a216c05581150436135c59881970a9a05dc0d683a31bed02c6003801d22664b4c22983ff097a473c23a81630ba202c40d5828d11ca1d7a058d2d32266030c24a804d000e00741ff92d308a617441ad8163018612e425e8403002a00648e7804708ea0a3405885ed10921ad413281d48163001c05880ab032a036c132839f24fa0e8206dc01d02ba055c2c386688163001c04f82230161030e00383ff08a6100c00a84751d36193427280c301b303642f640c3800e114c20180151d36473c89980c281b341e47b340d58af6168a020c0070082016422980ad1666458c2738082819f2fc45f9872717d90336003847b2341028e4fb831913d90146003806103220292024c00706b605dc2bb8051015a0122028c9fd036a4c0c80a89f8809301242bb804706b605dc05191f5019a01440b280cf031a2ce453988e5163a06ec6ec40cf803a1ad4359922307d9033600e84ef09ee044435a83ec8147001c0398577218a0d6c0bb80cd036a405498180a31bd10336567822f1cde393c73490bf1c7d03261328b67158903165568aab0e3e2a82061d32b0c8e3e7a05ec461000d02de8628006812f08a408d858d094e3aa2046c0950f5101ce0038d5b011a351404b8d570bee09540398d550dc240244258ec11f0605b46a4408d812e355c2fb825500e635540468065016d02360398d55046a4b4c6a7808d00e6355404b8d570bee09543ee80b79aa2494c42280b6817711ac42d840d0b8209ac52440b1a41e0562046c08d1ab502be32a860880e7001c6a48001218a)) (q (ReplayFast.packedGroup 6 0x48483a805d06a101460a38121064a022200cc05f000200140178051003200ac01c80bf0e2a198c0b2810f0922043200cc051003200a40738001005e04b490b839502b204841ba83850642191c02d405d80de037c4f5405b86b6011c01781570042016c28985110c92017413240518032000401786a101461ad406c80b5012a024c2758051026e0164031c5eb01fd0146000802f02ee0144023830300c603fc04440b581b21ad4000802f01461a8402f80190052039c023802b0072115405380bf04ca0464181817700c202d407280a503f607c409e40d98d6a1a8402f8001008e00bc1ad80d9007202fc08c40d9800200bc1ad805101461a8400c8047012a13ac0818059011204dc06c4103800200bc01480e706b601440b186b501461a8400c80470206018c09d811506060e741df80a88207000401780a30032025427580ff81aa03061ea8066816b0e74774809281470c9c0a3405f803200a4000802f0aee030407f835b023a27ec0a3832706b1006601480e700020e341cb80190aee03fc1ad89f513f61c943968a0313fe009c45b401981ce00a41c18397071a017c000802f017a10ec22a80c70032001414d849102a617ac051810b065a3c6a051c0a309de016c18885df023d00660008047005e016407780a5026e02e400c805b02be0d548d285eb0111017e000802901ce188c063804700be0534132405f805e0404311805701a61eec3238623081e0e4c017812504ca02d402f84d7233a040c27940e780523bfc08483df0052000401785d102f6039c08ec0010aee0d72084c3df0ba205ec049410382160ca478d40e78056115413340c988160c4a003c393072e04d402386a3004e1b1400386f3014e1c3c34586890606099407b832907ad031e329865b0de502fe1e480e7015102f690f82c5015102c605880bd19161c7c64440bd8e4a1cac64740b198aa314c38e8c50812b02545218a410e3a28ea04ac09514ce1cac52f40958e3e1c9452e4093940627d438f8a0080e715cc6e4405b82c6040a01ec0c9007a01ca01dc6ff1c0100a60148a2500b628643928723143e28842f584eb0075016e000802f028e048402d4029800200bc04980290055024e000802f012a024c50c40958002124450f84550e5a1cac51088b71445024e91d814700b70c9401dc9dd140a286c0378088805300bc01d870f028a18fc2a780a8804f00bc22a8645007500060008645004e00a402d820d0ae60f5404980950af227ec51d8f0f023a07cc19381470bca4a3a04ac0db017a05dc05889f50692051c090831b064e27b44f98efd13fd016e00086450052009c02d80bd017e470202dc57903fe287a000c24b00b60834370816d0ae600041ea8123038e02543c240298052092c0ad80c702ba042439a80ff109608341bd8204818f016c0b6820c8053191409880c7017e0984014808682630574083805b0262036c10683d5024627d44ec81411d59057601380c102ba04c632281cd04be021c2b2846b0dfe0984098826d10aa209490a415d82b6009c06081630213092c0e681091f05056e370824a82b30bbc3e541559df6309a075c71d188d037e1a48121028e0c9c1c2838d13b6279c4f089e9045e3a0a06cc0d901d60c0a043c1fd039a097c04380de80cf00140338dcc828f05041f04121828247e208dc6e10aca13ec1f3846b268a17c48244067823619146ea80971ba604846e7846507ce089427d80671bb10486082811b9bae025c6e983a51bb1025e323811b1b6a02dc6e78dd70c92025c6ea411b8236191c05e411b8aee046c05b8dce82371924212807f006a375400185f70242046c6dc817904ce2b7a08dc425059237240278035028e1d0c03a82b50452046a0a3cf47028d04862c68fda8237046c01a81210fce3d5c0a3d0091bb104861fb8f2d094e3aa46d040978a0210941648dc9009e00d41f385f108ce4c441b381210e821f7c6d08dcb00ea0ad41fb809707f101fe0a4850f01c200bc24980fd028a0f0c956811080bb16ac8ce400380ba00140a382550006382405b81051c2e38741d28e1e800701745b3825519f633fc0a68005028e11f41a481d7084a08940dc807f0596000c70b85770266370c0b38e1f0ae60f5460f8b25188e3bec1bb8c7318660c9c122929917f9000e67f814d19fa33e467f81d71c3e0e9470e85cb0006370c94d92cb05a243d2001c46509f6109401a83e7000606040b384a9095e4b643c287e122060b54022414d805e016405680ef007e02e4052401f8236007c0dd81af16c504ee18e81f50105049e550806f1719043e087863b023d046602880a70605041e000820c81a317dc2338118810b00fc05680d1010903be0178059015a03d205cc0850c6e01ca036c06d0171020e036824280e7020c0394085810a01ca044c08900e503ae120807281b308e403940d1847e01ca064c13b00e500f601e8072815b02b4039403f807e01ca02cc05900e502d605a80f48007159c001401b888a006a060c15502f5013606d804c80830304020403b80760542003c0db000d031e0138170817f009c0b4409b81b61552041c0590105021602c80848123036c2ab400b81b6002a038c0e12299016e01381068083008405f814e8077002c003403986d2489c054403380661cac3968b42806700cc5008495167900ce39489ff092a2cea013c02701d6) (ReplayFast.packedGroup 6 0x17b2013c6490039004600386a50d424144063400b8996001a004c64901b6001c00080090d02124c06240098012001400386492606103c02380db002600042f68495092604fc06280570cae02dc00885d71d22002a004c6490011008677d8bc680374a640554017800e0004362806d002e195c32486f2802f001c76782f71e32044403285d7000201b40098649000a001c98188b70bd9004e000803100da1924009832b0652001c000802f092a124c02b84f6802700c4000801d0c92124c0048007081e00c404182ff05ee0864179802f0286000410e810100ae03c4069811f092a0046276854d02190026003843d0035001e0008031000e19240364007800e002419183cb1e4600c40f7811304520004001806d054600bc00287a90f5602ac7a3874500963d640098075006a37fa003c023002219240034011800200e41ea85730311001e00080ad000e00e41ea80050026005a003c015000202b4017800900ca0084008810502a2044400340218bc6047a00bc001001212546238c4d0e4e17ac625401589260002005c2f702850026000802d000201b400b8009004e00443518001005e124c02080b7001600cc040803b01fa0b9408884cf00420054026865701c617b430d80ae809b011c2c140338012005c00880270002124c020800b206200bc287854f0a9602ac27a84ed00c2191c00382e91e3603b4074803307860e746dc40338012000414a803316421c9c58f40418002124c017864702a1009e0008495003900460008adb0021005e0008023002e00c424a8009004e0004249802f077a191c0034027804e0104026806f00a6015455987271561015638e8721155d014e018822f04620f7c1a482ed064a014c75692991e360edc065805b0e3a1c845b88c0b1852310c14882bb0d8601545f7405b806208bc1ef834900b630b477d8c9a80b700c4117823107be0d243938c0d185631145b982910cf20af435f80cf00ab1ec490b87c906720c3a020c031045e08c4000849507be0d2417682df06c601bc059832500a63ab494c83b7068a0a4402a804102aa325a02acc951df63092020c3df06921c6c35c8c2317d230ec33c82bd242e1ec459d87c9067100c6000802d815a041a00bc001013e005c0778022802f000456d80168027004c6ff40179e460c940048031002e01bc01683bb00020284020804d809a1c743938c80809b31fc3908c82805b3c8c192801700de31d47918325002e01bc000804d005a0072026cf23064a005c03780010e36013404c801c809b0eec00080a1008301ec01dc001028a124c03640178002027c01d8aab151a2aa4148871b1506005c556403b8002027c01d8aaf15221c84559801705222a2201dc0010e3a1c9c5478ab1002e0a4454340318012009c1dd807b1e460c9400082ed07be01b4002803101c23ba438a92a502ca13da018c1a30aa213d2004c0090047041c00ec06d0001002632380088027109470440098002124c0008495003a00bc004812f077602ac00a8023002617943b48f092339004e00e8009000204bc1de80ad0bbe19240018265002600c45f68b7d175a2f9c117862d0dc239d2018c00104ca000c056871d170e08bc3708e4c802700041328003015a2fac5c2822f00e5002600080ad0182007400085e50bbe192401d80ad005e004c0a8800900de00c42b980388063317c0188c608027000c17482f7000202b402386a101ba00e42b98127178a138c132801301223d543598236807700e41ea931a803b00741ea8039800200ae03380ac803b000479f8029005e001c0568009005601bc06185e509d202c4271822f0456007462c8c6307ea19ec2ef80c918c90076014802f000e000479f80ad001200ac03780c309d202c400e851d18c10076014802f000e000479f80ad001200ac03780c309d202c433b84e3065a011c350871d0d72315c24c80310a5e0524009804d003a0bf45fb8f1b074e032c2f28c5b07ea12dc4058f3b04e61c22018c71d018613a4058802b00620fd42f28c5a8063001401d8dfc805700ac62680eb189d00ae0158c750e4a320a015c71f00a900a624a8000800f035c00587128003000400386490005009e1b0833e803313ac27280f8800f000400c8029005e00c40518007004e0104015810b09d613a404a868104660ee4311844d01f600540a7402b80320004017803d0062028c0314027803200a40008577012a110c11983b90136136c27180f6800f000401780310146006401e8029000e00ac2bb8027088601742f5803900b6138c06e809080b717ac3508047005e41d405382650bca0b2c02180768073000400280d507aa025c72a8a4d13d201bc509402b8d42011c0178041005600e422a80a7017e41d438a826704ca4b2c1b584e509b63d142f2863f025203d2018c001003200a4023802f00b61a8c018802b0072115405380bf20ea1c54133866325960334248863f09ea0c2c054403180b61a8c00c80290002011c0178577004e0174018921702820e541c29075011613d42a880a480630064000805b004e017409985770052001c0178e950062017c2a884f501d213b202fc13905ae02a202ec2670051001e01780bd000e3bfa02dc001003200a4017805b1646054c2bb82330772188c248804100ae03ec021826480b7000400c803d0052011c017830d025a05041ef839502b2))) (q (q (ReplayFast.packedGroup 5 0xa401b83df1e464a64165919d0079004e0098011807e0042005c00b0035013600580508097002c051400980ce0022024c4930011011e0428008804b002c062400180020092020c647001100fe3248008807b002c055403b8002343201cc0011a11001e0038c4a8067001c50c4031800e3122017c007189900ae0038c1a8053001c5c54027800e28e2011c007188d00860008db2803f00046e3401d8002383200bc0011bd100560008e20800b00140008e028023000470f4005800a0022005c02f0011001e00081fd00022a4c000800b000e0a4c00880051c06004c70688591bd20b2c0218425079e032c0178647002a28dc57e8a4b0bd6179403b40158002002c00382930022001470180131c1a109442c8de905960f2c00a86471c42010c04f8495003e0ad408b8748802b191c0008011000a380c42c8de9084a388416580430002001470183e704e6034451584fb0a02125470d807f1b8d004e000811f016e04142e08e1b00fa3882008c0ad0079002e0008047000a001c005801100b202b468780130c9204ac70f814d009216646f440138002343c6d9802f015a016405280ef008e386c961881d0fc602e401f8de90c9249cc70f4011800236cc00080070016004485f80b71c19004600080070016192470d80011c3e027485f85671042206470685b50ff2041405d8e20801700040028e02801300040fe40079bb20006000802306e2001a000c009003a001c0088023072e002c2b9800107aa0f8a004c01d000e004c00a86f30d16002400b816702da370c94d8dae802f004c0048011003a001c00a86f30d121a2c1cb824f0db2005c1eb8229011a4af200bc01d02da00440118005000e0e0c1cb86d906b64ddc03887351b5a211499d86471b6100560118001005e001c24981008023001c00a868d002e004401140178026001c00a868d0de61b1c3648013002e192a00ac01d0026000c011802f0012002c00381d70692005408080d307aa00845db401d800200ac01140178002124c040400b8026002c00380c7081e00240008389071a008c0178047002e006c249808e8037451c10181ef0155005e0118047005e001c1c683890026002c063840f00123c8c1918203002a023a009c649004500460798007002a191406240098046191c000802d0022002404340118c9200042498013002e00240038029004e00bc062868100ae103c008804700ce007408684ed09aa01a41178065060601ac1dd801a804f001c01780c50d02015c01484f7064a019c003802f018a1a04035822f003b00146ee8de51bc6046c6f34009803a00140038027002600440049303016e002c17585d70d6a) (ReplayFast.packedGroup 3 0x4c00e87e11ffe129c010842507ce00e401d800903ae0d24165929b0056000c00f82c30bee14040b39129066e01e43d8400b808607bc1ef8f230596002c01e838b07f9000600880050026007401a80010b1a35b4022400180120014009801d084a42fc01080290062006c008860b0012004c00e8005217e0084212802900920004003d3050df200ba000c0110c160024009801d000a42fc0108043084a0f9c165802b0296000400386b3003200940208023005e005428b80d08053010c1ef82cb040646740a5838b058e3c8c94c803c80370024009801d000a42fc0108425009e00d400780750b1a1d0c3f08fff094e)) (q (ReplayFast.packedGroup 2 0xfc0028265000600ca002c02d000300040098011002e001442c801c800300440eb80130012001400e90bf084a0084000800d06920b2c51b80271df6012c52540018022182c0048013003a001485f8021084a013c01a8001045208f400780750b1a16542c787430fc23ffc253800b000e00443058005006a) (ReplayFast.packedGroup 0 0x2011c0028001009a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28934 : (runProg 6 (evenMask 217) (s28934,get4 s28934 0) p28934).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012556.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z566 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z570 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z642 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z672 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z684 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z728 := (m.upC 14 0 [15, 12, 46] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z733 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z800 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z842 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z878 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z884 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z885 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z887 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z888 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z892 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z914 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z918 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1013 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1066 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1110 := (m.upC 21 0 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1157 := (m.upC 22 0 [23, 30, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.pinC 26 0 (by decide))
  have Z1361 := (m.pinC 26 1 (by decide))
  have Z1364 := (m.upC 26 0 [27, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 10] (by decide))
  have Z1368 := (m.upC 26 0 [24, 18] (by decide))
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
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1489 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1524 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1570 := (m.upC 30 0 [26, 22, 14] (by decide))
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
  have Z1615 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1621 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1622 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1626 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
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
  have Z1894 := (m.upC 36 1 [38, 32] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1898 := (m.upC 36 1 [32, 44] (by decide))
  have Z1899 := (m.upC 36 1 [32, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1902 := (m.upC 36 1 [44, 4] (by decide))
  have Z1903 := (m.upC 36 1 [52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1934 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1998 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2032 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2037 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2136 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2290 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2350 := (m.lowC 45 0 [44, 47, 41, 37, 61] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2403 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2558 := (m.upC 49 0 [53, 57, 33] (by decide))
  have Z2559 := (m.upC 49 0 [53, 57, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2564 := (m.lowC 49 0 [48, 51, 53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2708 := (m.upC 52 0 [53, 60, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2720 := (m.upC 52 0 [60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2740 := (m.upC 52 1 [54, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2774 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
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
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2916 := (m.upC 56 0 [57, 48] (by decide))
  have Z2917 := (m.upC 56 0 [57, 40] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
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
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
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
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3170 := (m.upC 61 0 [63, 57, 45] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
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
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3891 := (m.bitC 63 4 (by decide))
  have Z3892 := (m.bitC 63 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3994 := (m.poolC true [7, 22] [4] 1 0 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 49] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 49] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [4] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [4] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [4] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 28] [4] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [4] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 49] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 50] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 49] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 42] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 49] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 50] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 49] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 42] [32] 0 1 (by decide))
  have Z4396 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 49] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 50] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [4] 1 0 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4424 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 49] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [28, 49] [32] 0 1 (by decide))
  have Z4502 := (m.poolC true [28, 59] [4] 1 0 (by decide))
  have Z4504 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [31, 42] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [31, 49] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [31, 50] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 49] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 50] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [41, 49] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [41, 50] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [42, 47] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [42, 49] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [42, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [47, 50] [32] 0 1 (by decide))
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
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 49] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 49] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 49] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 50] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 31, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 49] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 41, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 47, 50] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 49, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 49] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 47] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 49] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 49, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 42] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 49, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 49] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [28, 49, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [31, 42, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [31, 49, 61] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [31, 50, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 49, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [41, 49, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [24, 58] 0 1 (by decide))
  have Z5879 := (m.poolC false [5] [24, 58] 1 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [24] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [24] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [58] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [58] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 34] [24] 0 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [58] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 39] [58] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [24] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [24] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 6] [58] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [58] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [24] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [24] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [58] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [58] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 12] [24] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [24] 1 0 (by decide))
  have Z6039 := (m.poolC false [5, 12] [58] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 12] [58] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [24] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [24] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [58] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [58] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [24] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [24] 1 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [58] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [58] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 29] [24] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 29] [58] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [24] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [24] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [58] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [58] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 34] [24] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [24] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [58] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [58] 0 1 (by decide))
  have Z6069 := (m.poolC false [5, 39] [24] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 39] [24] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 39] [58] 0 0 (by decide))
  have Z6072 := (m.poolC false [5, 39] [58] 0 1 (by decide))
  have Z6081 := (m.poolC false [5, 46] [24] 0 0 (by decide))
  have Z6082 := (m.poolC false [5, 46] [24] 1 0 (by decide))
  have Z6083 := (m.poolC false [5, 46] [58] 0 0 (by decide))
  have Z6089 := (m.poolC false [5, 53] [24] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 53] [24] 1 0 (by decide))
  have Z6091 := (m.poolC false [5, 53] [58] 0 0 (by decide))
  have Z6092 := (m.poolC false [5, 53] [58] 0 1 (by decide))
  have Z6093 := (m.poolC false [5, 54] [24] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 54] [24] 1 0 (by decide))
  have Z6095 := (m.poolC false [5, 54] [58] 0 0 (by decide))
  have Z6096 := (m.poolC false [5, 54] [58] 0 1 (by decide))
  have Z6097 := (m.poolC false [5, 63] [24] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [24] 1 0 (by decide))
  have Z6099 := (m.poolC false [5, 63] [58] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [58] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [24] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [24] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 53] [24] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 54] [24] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [24] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [24] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 39] [24] 1 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [58] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [24] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 39] [24] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 54] [24] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 63] [24] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [24] 1 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [58] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 39] [24] 1 0 (by decide))
  have Z6564 := (m.poolC false [33, 54] [58] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 39] [58] 0 1 (by decide))
  have Z6590 := (m.poolC false [34, 53] [24] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 54] [24] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 63] [24] 1 0 (by decide))
  have Z6618 := (m.poolC false [39, 53] [24] 1 0 (by decide))
  have Z6702 := (m.poolC false [53, 54] [24] 1 0 (by decide))
  have Z6704 := (m.poolC false [53, 54] [58] 0 1 (by decide))
  have Z6706 := (m.poolC false [53, 63] [24] 1 0 (by decide))
  have Z6710 := (m.poolC false [54, 63] [24] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 46] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 63] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 46, 53] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 46, 63] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 46] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 29] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 29, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 29, 46] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 63] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 46, 53] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 46, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 46, 63] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 46, 53] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 46, 63] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 46, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 29, 34] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 63] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 46, 63] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [29, 33, 34] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 46, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 53, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [39, 46, 63] [] 0 0 (by decide))
  intro h6 h8 h21 h24 h38 h46 h52 h70 h80 h85 h100 h108 h116 h120 h128
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u38 := negOk (f:=f) (i:=38) (fun eq => h38 ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u88 := (R u24 Z1201 24)
  have u27 := Z1360
  have u91 := Z1361
  have u37 := Z1871
  have u101 := Z1872
  have u44 := (R u108 Z2223 108)
  have u110 := (R u46 Z2329 46)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := (R u37 (R u21 (R u1 Z213 1) 21) 37)
  have good : Claims4 f s28934 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3690,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z930,(R Z4766 u8 8),Z930,Z930⟩,⟨(R Z1760 u100 100),Z5552,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u37 (R u21 Z2720 21) 37),(R (R Z6999 u6 6) u70 70),(R u37 (R u21 Z2720 21) 37),(R u37 (R u21 Z2720 21) 37)⟩⟩,⟨⟨Z188,Z3875,Z188,Z188⟩,⟨Z1167,Z4958,Z1167,Z1167⟩,⟨(R u101 Z2000 101),(R Z5787 u100 100),(R u101 Z2000 101),(R u101 Z2000 101)⟩,⟨(R u121 Z2973 121),Z7771,(R u121 Z2973 121),(R u121 Z2973 121)⟩⟩,⟨⟨(R u27 Z522 27),Z4212,(R u27 Z522 27),(R u27 Z522 27)⟩,⟨(R u91 Z1392 91),Z5114,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u46 (R u37 Z2285 37) 46),(R (R Z6093 u6 6) u70 70),(R u46 (R u37 Z2285 37) 46),(R u46 (R u37 Z2285 37) 46)⟩,Z3220⟩,⟨⟨Z728,(R Z4516 u100 100),Z728,Z728⟩,⟨Z1534,Z5322,Z1534,Z1534⟩,⟨(R u121 Z2516 121),Z6876,(R u121 Z2516 121),(R u121 Z2516 121)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3747,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u91 Z977 91),(R Z4810 u8 8),(R u91 Z977 91),(R u91 Z977 91)⟩,⟨Z1817,(R Z5616 u100 100),Z1817,Z1817⟩,⟨(R u120 Z2792 120),(R (R (R Z7036 u6 6) u70 70) u128 128),(R u120 Z2792 120),(R u120 Z2792 120)⟩⟩,⟨⟨Z335,(R Z3996 u8 8),Z335,Z335⟩,⟨(R (R u24 (R Z1226 u8 8) 24) u56 56),Z5005,(R (R u24 (R Z1226 u8 8) 24) u56 56),(R (R u24 (R Z1226 u8 8) 24) u56 56)⟩,⟨(R u121 Z2100 121),(R (R Z5953 u6 6) u70 70),(R u121 Z2100 121),(R u121 Z2100 121)⟩,(R u121 (R u91 Z3029 91) 121)⟩,⟨⟨Z570,Z4288,Z570,Z570⟩,⟨(R u91 Z1424 91),Z5146,(R u91 Z1424 91),(R u91 Z1424 91)⟩,⟨(R u46 Z2345 46),Z6366,(R u46 Z2345 46),(R u46 Z2345 46)⟩,Z3270⟩,⟨⟨(R Z772 u80 80),(R Z4588 u100 100),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1551,Z5402,Z1551,Z1551⟩,⟨(R Z2564 u52 52),(R (R (R Z6902 u6 6) u70 70) u80 80),(R Z2564 u52 52),(R Z2564 u52 52)⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3789,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u116 Z1035 116),(R Z4857 u8 8),(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨(R u101 Z1894 101),Z5699,(R u101 Z1894 101),(R u101 Z1894 101)⟩,⟨Z2850,Z7238,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z437 65),Z4076,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1331,Z5067,Z1331,Z1331⟩,⟨(R u108 Z2159 108),(R (R Z6038 u6 6) u70 70),(R u108 Z2159 108),(R u108 Z2159 108)⟩,(R u57 Z3117 57)⟩,⟨⟨(R Z612 u80 80),Z4368,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R Z1494 u85 85),Z5181,(R Z1494 u85 85),(R Z1494 u85 85)⟩,⟨Z2406,(R Z6710 u128 128),Z2406,Z2406⟩,Z3351⟩,⟨⟨Z800,Z4668,Z800,Z800⟩,⟨(R u91 Z1591 91),Z5452,(R u91 Z1591 91),(R u91 Z1591 91)⟩,⟨Z2594,(R (R Z6927 u6 6) u70 70),Z2594,Z2594⟩,Z3575⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3835,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1139,(R Z4892 u8 8),Z1139,Z1139⟩,⟨(R u37 Z1961 37),Z5737,(R u37 Z1961 37),(R u37 Z1961 37)⟩,⟨(R u121 Z2939 121),Z7522,(R u121 Z2939 121),(R u121 Z2939 121)⟩⟩,⟨⟨Z485,Z4140,Z485,Z485⟩,⟨(R u27 Z1371 27),Z5093,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u108 Z2256 108),(R (R Z6064 u6 6) u70 70),(R u108 Z2256 108),(R u108 Z2256 108)⟩,(R u46 Z3172 46)⟩,⟨⟨Z670,(R Z4432 u100 100),Z670,Z670⟩,⟨Z1512,Z5261,Z1512,Z1512⟩,⟨Z2435,Z6746,Z2435,Z2435⟩,Z3418⟩,⟨⟨Z892,(R Z4738 u8 8),Z892,Z892⟩,⟨(R (R (R Z1657 u80 80) u88 88) u128 128),Z5481,(R (R (R Z1657 u80 80) u88 88) u128 128),(R (R (R Z1657 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2680 116) 120),(R (R Z6951 u6 6) u70 70),(R u120 (R u116 Z2680 116) 120),(R u120 (R u116 Z2680 116) 120)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z3696,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z934,(R Z4786 u8 8),Z934,Z934⟩,⟨Z1771,Z5571,Z1771,Z1771⟩,⟨(R Z2748 u85 85),(R (R Z7006 u6 6) u70 70),(R Z2748 u85 85),(R Z2748 u85 85)⟩⟩,⟨⟨(R Z192 u100 100),Z3886,(R Z192 u100 100),(R Z192 u100 100)⟩,⟨(R (R Z1196 u85 85) u88 88),Z4964,(R (R Z1196 u85 85) u88 88),(R (R Z1196 u85 85) u88 88)⟩,⟨(R (R Z2033 u8 8) u38 38),Z5800,(R (R Z2033 u8 8) u38 38),(R (R Z2033 u8 8) u38 38)⟩,⟨(R u121 Z2977 121),(R Z7811 u128 128),(R u121 Z2977 121),(R u121 Z2977 121)⟩⟩,⟨⟨(R u91 Z544 91),Z4232,(R u91 Z544 91),(R u91 Z544 91)⟩,⟨(R u27 Z1396 27),(R Z5128 u100 100),(R u27 Z1396 27),(R u27 Z1396 27)⟩,⟨(R u37 Z2294 37),(R (R (R Z6097 u6 6) u70 70) u128 128),(R u37 Z2294 37),(R u37 Z2294 37)⟩,Z3237⟩,⟨⟨Z739,Z4532,Z739,Z739⟩,⟨Z1539,Z5340,Z1539,Z1539⟩,⟨(R u121 Z2529 121),(R (R Z6885 u6 6) u70 70),(R u121 Z2529 121),(R u121 Z2529 121)⟩,Z3472⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3754,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z989,(R Z4815 u8 8),Z989,Z989⟩,⟨Z1831,Z5650,Z1831,Z1831⟩,⟨Z2804,Z7093,Z2804,Z2804⟩⟩,⟨⟨Z350,(R (R Z4012 u8 8) u100 100),Z350,Z350⟩,⟨(R u57 (R u27 Z1267 27) 57),Z5039,(R u57 (R u27 Z1267 27) 57),(R u57 (R u27 Z1267 27) 57)⟩,⟨(R u46 Z2122 46),Z5993,(R u46 Z2122 46),(R u46 Z2122 46)⟩,Z3052⟩,⟨⟨(R Z587 u44 44),Z4308,(R Z587 u44 44),(R Z587 u44 44)⟩,⟨(R u91 Z1428 91),(R Z5155 u100 100),(R u91 Z1428 91),(R u91 Z1428 91)⟩,⟨(R u46 (R Z2353 u38 38) 46),Z6534,(R u46 (R Z2353 u38 38) 46),(R u46 (R Z2353 u38 38) 46)⟩,Z3277⟩,⟨⟨Z778,Z4604,Z778,Z778⟩,⟨(R u27 Z1559 27),Z5420,(R u27 Z1559 27),(R u27 Z1559 27)⟩,⟨(R u116 Z2570 116),(R (R Z6908 u6 6) u70 70),(R u116 Z2570 116),(R u116 Z2570 116)⟩,Z3546⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3813,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u21 (R Z1066 u5 5) 21),(R (R Z4862 u8 8) u100 100),(R u21 (R Z1066 u5 5) 21),(R u21 (R Z1066 u5 5) 21)⟩,⟨(R u101 Z1899 101),(R Z5711 u100 100),(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨(R u120 (R u116 Z2897 116) 120),(R Z7302 u80 80),(R u120 (R u116 Z2897 116) 120),(R u120 (R u116 Z2897 116) 120)⟩⟩,⟨⟨Z455,Z4096,Z455,Z455⟩,⟨Z1347,Z5076,Z1347,Z1347⟩,⟨(R Z2193 u44 44),(R (R (R Z6042 u6 6) u70 70) u80 80),(R Z2193 u44 44),(R Z2193 u44 44)⟩,(R u121 Z3137 121)⟩,⟨⟨Z634,(R Z4384 u100 100),Z634,Z634⟩,⟨Z1500,Z5193,Z1500,Z1500⟩,⟨Z2418,(R (R (R Z6716 u6 6) u70 70) u80 80),Z2418,Z2418⟩,Z3357⟩,⟨⟨Z830,Z4688,Z830,Z830⟩,⟨(R u91 Z1598 91),Z5462,(R u91 Z1598 91),(R u91 Z1598 91)⟩,⟨(R Z2619 u52 52),(R (R (R Z6932 u6 6) u70 70) u80 80),(R Z2619 u52 52),(R Z2619 u52 52)⟩,Z3589⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3854,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R Z1147 u70 70) u88 88),Z4904,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨(R u37 Z1971 37),Z5751,(R u37 Z1971 37),(R u37 Z1971 37)⟩,⟨(R u121 Z2945 121),(R Z7530 u128 128),(R u121 Z2945 121),(R u121 Z2945 121)⟩⟩,⟨⟨Z498,(R Z4150 u100 100),Z498,Z498⟩,⟨(R u91 Z1379 91),Z5097,(R u91 Z1379 91),(R u91 Z1379 91)⟩,⟨(R u108 Z2265 108),(R (R Z6068 u6 6) u70 70),(R u108 Z2265 108),(R u108 Z2265 108)⟩,(R u46 Z3177 46)⟩,⟨⟨(R u46 Z678 46),Z4460,(R u46 Z678 46),(R u46 Z678 46)⟩,⟨Z1517,Z5295,Z1517,Z1517⟩,⟨Z2443,(R Z6788 u80 80),Z2443,Z2443⟩,Z3433⟩,⟨⟨Z901,(R Z4749 u8 8),Z901,Z901⟩,⟨(R u37 (R u1 Z1672 1) 37),Z5491,(R u37 (R u1 Z1672 1) 37),(R u37 (R u1 Z1672 1) 37)⟩,⟨(R u116 Z2688 116),(R (R (R Z6958 u6 6) u70 70) u128 128),(R u116 Z2688 116),(R u116 Z2688 116)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3719,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u27 Z945 27),(R Z4796 u8 8),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1786,(R Z5588 u100 100),Z1786,Z1786⟩,⟨(R (R Z2774 u38 38) u56 56),(R (R Z7013 u6 6) u70 70),(R (R Z2774 u38 38) u56 56),(R (R Z2774 u38 38) u56 56)⟩⟩,⟨⟨Z300,Z3892,Z300,Z300⟩,⟨(R u24 Z1202 24),Z4977,(R u24 Z1202 24),(R u24 Z1202 24)⟩,⟨(R u120 Z2051 120),Z5829,(R u120 Z2051 120),(R u120 Z2051 120)⟩,(R u121 Z2981 121)⟩,⟨⟨(R u91 Z554 91),Z4256,(R u91 Z554 91),(R u91 Z554 91)⟩,⟨(R u27 Z1400 27),Z5132,(R u27 Z1400 27),(R u27 Z1400 27)⟩,⟨(R u101 Z2320 101),Z6114,(R u101 Z2320 101),(R u101 Z2320 101)⟩,(R Z3258 u128 128)⟩,⟨⟨Z761,Z4552,Z761,Z761⟩,⟨Z1543,Z5371,Z1543,Z1543⟩,⟨Z2548,(R (R Z6891 u6 6) u70 70),Z2548,Z2548⟩,Z3491⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u24 Z1006 24),(R Z4821 u8 8),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨(R u37 Z1883 37),Z5662,(R u37 Z1883 37),(R u37 Z1883 37)⟩,⟨(R Z2829 u56 56),(R Z7151 u128 128),(R Z2829 u56 56),(R Z2829 u56 56)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),(R Z4040 u8 8),(R (R Z401 u70 70) u80 80),(R (R Z401 u70 70) u80 80)⟩,⟨(R u121 (R u91 Z1293 91) 121),Z5055,(R u121 (R u91 Z1293 91) 121),(R u121 (R u91 Z1293 91) 121)⟩,⟨(R u46 Z2135 46),(R (R Z6030 u6 6) u70 70),(R u46 Z2135 46),(R u46 Z2135 46)⟩,(R (R Z3077 u44 44) u52 52)⟩,⟨⟨(R Z591 u44 44),Z4324,(R Z591 u44 44),(R Z591 u44 44)⟩,⟨Z1447,Z5162,Z1447,Z1447⟩,⟨Z2388,Z6572,Z2388,Z2388⟩,(R Z3290 u56 56)⟩,⟨⟨Z784,Z4624,Z784,Z784⟩,⟨(R u27 Z1566 27),Z5428,(R u27 Z1566 27),(R u27 Z1566 27)⟩,⟨(R u116 Z2579 116),(R (R Z6915 u6 6) u70 70),(R u116 Z2579 116),(R u116 Z2579 116)⟩,Z3563⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3818,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u24 (R u21 Z1096 21) 24),(R Z4869 u8 8),(R u24 (R u21 Z1096 21) 24),(R u24 (R u21 Z1096 21) 24)⟩,⟨(R u101 Z1904 101),Z5718,(R u101 Z1904 101),(R u101 Z1904 101)⟩,⟨(R u57 Z2929 57),(R Z7434 u80 80),(R u57 Z2929 57),(R u57 Z2929 57)⟩⟩,⟨⟨Z471,Z4120,Z471,Z471⟩,⟨Z1353,Z5085,Z1353,Z1353⟩,⟨(R u108 Z2201 108),(R (R Z6046 u6 6) u70 70),(R u108 Z2201 108),(R u108 Z2201 108)⟩,(R u121 Z3144 121)⟩,⟨⟨(R Z643 u5 5),Z4400,(R Z643 u5 5),(R Z643 u5 5)⟩,⟨Z1504,Z5215,Z1504,Z1504⟩,⟨Z2427,(R (R Z6722 u6 6) u70 70),Z2427,Z2427⟩,Z3385⟩,⟨⟨(R u65 Z859 65),Z4708,(R u65 Z859 65),(R u65 Z859 65)⟩,⟨(R u24 Z1621 24),(R Z5467 u100 100),(R u24 Z1621 24),(R u24 Z1621 24)⟩,⟨(R u116 Z2627 116),(R (R (R Z6938 u6 6) u70 70) u80 80),(R u116 Z2627 116),(R u116 Z2627 116)⟩,Z3596⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3861,(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u24 (R u21 Z1151 21) 24),Z4914,(R u24 (R u21 Z1151 21) 24),(R u24 (R u21 Z1151 21) 24)⟩,⟨(R u101 Z1985 101),(R Z5767 u100 100),(R u101 Z1985 101),(R u101 Z1985 101)⟩,⟨(R u57 Z2949 57),Z7544,(R u57 Z2949 57),(R u57 Z2949 57)⟩⟩,⟨⟨Z504,Z4164,Z504,Z504⟩,⟨(R u91 Z1383 91),Z5103,(R u91 Z1383 91),(R u91 Z1383 91)⟩,⟨(R u108 Z2272 108),(R (R Z6072 u6 6) u70 70),(R u108 Z2272 108),(R u108 Z2272 108)⟩,Z3202⟩,⟨⟨(R u46 Z690 46),(R Z4476 u100 100),(R u46 Z690 46),(R u46 Z690 46)⟩,⟨Z1526,Z5310,Z1526,Z1526⟩,⟨(R u46 Z2450 46),Z6829,(R u46 Z2450 46),(R u46 Z2450 46)⟩,Z3441⟩,⟨⟨Z914,(R Z4754 u8 8),Z914,Z914⟩,⟨(R u101 (R u65 Z1704 65) 101),Z5507,(R u101 (R u65 Z1704 65) 101),(R u101 (R u65 Z1704 65) 101)⟩,⟨(R u37 Z2703 37),(R (R Z6987 u6 6) u70 70),(R u37 Z2703 37),(R u37 Z2703 37)⟩,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3742,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u91 Z967 91),(R Z4802 u8 8),(R u91 Z967 91),(R u91 Z967 91)⟩,⟨(R Z1812 u100 100),Z5596,(R Z1812 u100 100),(R Z1812 u100 100)⟩,⟨(R (R Z2779 u38 38) u56 56),(R (R Z7029 u6 6) u70 70),(R (R Z2779 u38 38) u56 56),(R (R Z2779 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z324 u5 5) u8 8),(R Z3987 u8 8),(R (R Z324 u5 5) u8 8),(R (R Z324 u5 5) u8 8)⟩,⟨(R u24 (R Z1222 u8 8) 24),Z4996,(R u24 (R Z1222 u8 8) 24),(R u24 (R Z1222 u8 8) 24)⟩,⟨(R u57 Z2067 57),Z5852,(R u57 Z2067 57),(R u57 Z2067 57)⟩,(R u57 (R u27 Z3003 27) 57)⟩,⟨⟨Z560,Z4272,Z560,Z560⟩,⟨(R u27 Z1404 27),Z5137,(R u27 Z1404 27),(R u27 Z1404 27)⟩,⟨(R u46 Z2335 46),(R Z6166 u128 128),(R u46 Z2335 46),(R u46 Z2335 46)⟩,Z3263⟩,⟨⟨Z766,(R Z4568 u100 100),Z766,Z766⟩,⟨Z1547,Z5383,Z1547,Z1547⟩,⟨Z2560,(R (R Z6898 u6 6) u70 70),Z2560,Z2560⟩,Z3512⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3783,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u116 Z1025 116),(R (R Z4849 u8 8) u100 100),(R u116 Z1025 116),(R u116 Z1025 116)⟩,⟨(R u101 Z1890 101),Z5684,(R u101 Z1890 101),(R u101 Z1890 101)⟩,⟨(R u120 Z2837 120),Z7178,(R u120 Z2837 120),(R u120 Z2837 120)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z4060,(R (R (R Z405 u70 70) u80 80) u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨Z1324,Z5061,Z1324,Z1324⟩,⟨(R u108 Z2145 108),(R (R Z6034 u6 6) u70 70),(R u108 Z2145 108),(R u108 Z2145 108)⟩,(R u57 Z3106 57)⟩,⟨⟨Z605,Z4344,Z605,Z605⟩,⟨Z1470,Z5172,Z1470,Z1470⟩,⟨Z2398,Z6618,Z2398,Z2398⟩,Z3327⟩,⟨⟨Z793,Z4648,Z793,Z793⟩,⟨(R u91 Z1584 91),(R Z5433 u100 100),(R u91 Z1584 91),(R u91 Z1584 91)⟩,⟨(R u116 Z2583 116),(R (R Z6921 u6 6) u70 70),(R u116 Z2583 116),(R u116 Z2583 116)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3824,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u21 Z1102 21),(R Z4884 u8 8),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨(R (R Z1957 u70 70) u110 110),Z5730,(R (R Z1957 u70 70) u110 110),(R (R Z1957 u70 70) u110 110)⟩,⟨(R u121 Z2933 121),(R (R Z7467 u80 80) u128 128),(R u121 Z2933 121),(R u121 Z2933 121)⟩⟩,⟨⟨Z480,Z4130,Z480,Z480⟩,⟨Z1357,Z5089,Z1357,Z1357⟩,⟨(R u108 Z2250 108),(R (R Z6060 u6 6) u70 70),(R u108 Z2250 108),(R u108 Z2250 108)⟩,Z3158⟩,⟨⟨Z665,Z4418,Z665,Z665⟩,⟨Z1508,Z5251,Z1508,Z1508⟩,⟨Z2431,(R (R Z6729 u6 6) u70 70),Z2431,Z2431⟩,Z3412⟩,⟨⟨Z884,(R Z4733 u8 8),Z884,Z884⟩,⟨(R (R Z1653 u80 80) u88 88),Z5474,(R (R Z1653 u80 80) u88 88),(R (R Z1653 u80 80) u88 88)⟩,⟨(R u120 (R u116 Z2674 116) 120),(R (R (R (R Z6945 u6 6) u70 70) u80 80) u128 128),(R u120 (R u116 Z2674 116) 120),(R u120 (R u116 Z2674 116) 120)⟩,Z3614⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3866,(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u24 Z1156 24),Z4940,(R u24 Z1156 24),(R u24 Z1156 24)⟩,⟨(R u101 Z1996 101),(R Z5777 u100 100),(R u101 Z1996 101),(R u101 Z1996 101)⟩,⟨(R u57 Z2953 57),(R Z7696 u128 128),(R u57 Z2953 57),(R u57 Z2953 57)⟩⟩,⟨⟨Z509,Z4184,Z509,Z509⟩,⟨(R u91 Z1388 91),Z5108,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2276,(R (R Z6089 u6 6) u70 70),Z2276,Z2276⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R (R (R Z721 u70 70) u80 80) u110 110),Z4502,(R (R (R Z721 u70 70) u80 80) u110 110),(R (R (R Z721 u70 70) u80 80) u110 110)⟩,⟨Z1530,Z5318,Z1530,Z1530⟩,⟨(R (R (R Z2485 u80 80) u110 110) u128 128),(R Z6855 u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128),(R (R (R Z2485 u80 80) u110 110) u128 128)⟩,Z3449⟩,⟨⟨Z924,(R Z4759 u8 8),Z924,Z924⟩,⟨(R Z1735 u38 38),Z5540,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨(R u37 Z2712 37),(R (R Z6992 u6 6) u70 70),(R u37 Z2712 37),(R u37 Z2712 37)⟩,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3691,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z931,(R Z4767 u8 8),Z931,Z931⟩,⟨(R Z1761 u100 100),Z5557,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u101 Z2732 101),(R (R (R Z7000 u6 6) u70 70) u128 128),(R u101 Z2732 101),(R u101 Z2732 101)⟩⟩,⟨⟨(R Z189 u100 100),Z3880,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1193,Z4959,Z1193,Z1193⟩,⟨Z2011,(R Z5788 u100 100),Z2011,Z2011⟩,⟨(R u121 Z2974 121),(R Z7775 u128 128),(R u121 Z2974 121),(R u121 Z2974 121)⟩⟩,⟨⟨(R u27 Z531 27),Z4220,(R u27 Z531 27),(R u27 Z531 27)⟩,⟨(R u91 Z1393 91),Z5115,(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨(R u37 Z2287 37),(R (R Z6094 u6 6) u70 70),(R u37 Z2287 37),(R u37 Z2287 37)⟩,Z3221⟩,⟨⟨Z729,Z4520,Z729,Z729⟩,⟨Z1535,Z5324,Z1535,Z1535⟩,⟨(R u121 Z2519 121),(R Z6877 u128 128),(R u121 Z2519 121),(R u121 Z2519 121)⟩,Z3469⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3749,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u91 Z980 91),(R Z4811 u8 8),(R u91 Z980 91),(R u91 Z980 91)⟩,⟨Z1819,Z5635,Z1819,Z1819⟩,⟨(R u120 Z2794 120),Z7045,(R u120 Z2794 120),(R u120 Z2794 120)⟩⟩,⟨⟨Z347,(R Z4000 u8 8),Z347,Z347⟩,⟨(R (R u24 (R Z1227 u8 8) 24) u56 56),Z5010,(R (R u24 (R Z1227 u8 8) 24) u56 56),(R (R u24 (R Z1227 u8 8) 24) u56 56)⟩,⟨(R u121 Z2106 121),(R (R Z5954 u6 6) u70 70),(R u121 Z2106 121),(R u121 Z2106 121)⟩,(R u121 (R u91 Z3038 91) 121)⟩,⟨⟨Z576,Z4292,Z576,Z576⟩,⟨(R u91 Z1425 91),(R Z5148 u100 100),(R u91 Z1425 91),(R u91 Z1425 91)⟩,⟨(R u46 Z2348 46),Z6370,(R u46 Z2348 46),(R u46 Z2348 46)⟩,Z3271⟩,⟨⟨(R Z773 u80 80),Z4592,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1552,Z5415,Z1552,Z1552⟩,⟨(R Z2565 u52 52),(R (R Z6903 u6 6) u70 70),(R Z2565 u52 52),(R Z2565 u52 52)⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3792,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R Z1036 u88 88),(R Z4858 u8 8),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u101 Z1895 101),Z5705,(R u101 Z1895 101),(R u101 Z1895 101)⟩,⟨Z2858,Z7254,Z2858,Z2858⟩⟩,⟨⟨(R u65 Z441 65),Z4080,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨Z1332,Z5072,Z1332,Z1332⟩,⟨(R Z2168 u110 110),(R (R Z6039 u6 6) u70 70),(R Z2168 u110 110),(R Z2168 u110 110)⟩,(R u57 Z3118 57)⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨(R Z1495 u85 85),Z5190,(R Z1495 u85 85),(R Z1495 u85 85)⟩,⟨Z2407,(R (R Z6713 u6 6) u70 70),Z2407,Z2407⟩,Z3352⟩,⟨⟨(R Z801 u8 8),Z4672,(R Z801 u8 8),(R Z801 u8 8)⟩,⟨(R u91 Z1592 91),(R Z5454 u100 100),(R u91 Z1592 91),(R u91 Z1592 91)⟩,⟨(R Z2615 u52 52),(R (R Z6929 u6 6) u70 70),(R Z2615 u52 52),(R Z2615 u52 52)⟩,Z3577⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3837,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1142 u70 70) u85 85) u88 88),(R Z4901 u8 8),(R (R (R Z1142 u70 70) u85 85) u88 88),(R (R (R Z1142 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1962 37),Z5741,(R u37 Z1962 37),(R u37 Z1962 37)⟩,⟨(R u121 Z2940 121),Z7523,(R u121 Z2940 121),(R u121 Z2940 121)⟩⟩,⟨⟨Z488,Z4142,Z488,Z488⟩,⟨(R u27 Z1374 27),Z5094,(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u108 Z2259 108),(R (R Z6065 u6 6) u70 70),(R u108 Z2259 108),(R u108 Z2259 108)⟩,Z3173⟩,⟨⟨Z671,Z4436,Z671,Z671⟩,⟨Z1513,(R Z5270 u100 100),Z1513,Z1513⟩,⟨(R u46 Z2437 46),(R Z6747 u128 128),(R u46 Z2437 46),(R u46 Z2437 46)⟩,Z3420⟩,⟨⟨Z894,(R Z4740 u8 8),Z894,Z894⟩,⟨(R (R (R Z1658 u80 80) u88 88) u128 128),Z5487,(R (R (R Z1658 u80 80) u88 88) u128 128),(R (R (R Z1658 u80 80) u88 88) u128 128)⟩,⟨(R u116 Z2682 116),(R (R Z6954 u6 6) u70 70),(R u116 Z2682 116),(R u116 Z2682 116)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3707,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z935,(R Z4788 u8 8),Z935,Z935⟩,⟨Z1773,Z5584,Z1773,Z1773⟩,⟨Z2753,(R (R Z7007 u6 6) u70 70),Z2753,Z2753⟩⟩,⟨⟨(R Z193 u100 100),Z3887,(R Z193 u100 100),(R Z193 u100 100)⟩,⟨(R (R Z1197 u85 85) u88 88),Z4965,(R (R Z1197 u85 85) u88 88),(R (R Z1197 u85 85) u88 88)⟩,⟨(R (R (R Z2034 u8 8) u38 38) u56 56),Z5801,(R (R (R Z2034 u8 8) u38 38) u56 56),(R (R (R Z2034 u8 8) u38 38) u56 56)⟩,(R u121 Z2978 121)⟩,⟨⟨(R u91 Z546 91),Z4244,(R u91 Z546 91),(R u91 Z546 91)⟩,⟨(R u27 Z1397 27),Z5129,(R u27 Z1397 27),(R u27 Z1397 27)⟩,⟨(R u101 Z2313 101),(R (R (R Z6098 u6 6) u70 70) u128 128),(R u101 Z2313 101),(R u101 Z2313 101)⟩,Z3251⟩,⟨⟨Z746,Z4536,Z746,Z746⟩,⟨Z1540,(R Z5363 u100 100),Z1540,Z1540⟩,⟨Z2537,(R (R (R Z6886 u6 6) u70 70) u80 80),Z2537,Z2537⟩,Z3473⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3755,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u24 Z995 24),(R (R Z4816 u8 8) u100 100),(R u24 Z995 24),(R u24 Z995 24)⟩,⟨(R u37 Z1879 37),Z5651,(R u37 Z1879 37),(R u37 Z1879 37)⟩,⟨Z2806,Z7129,Z2806,Z2806⟩⟩,⟨⟨Z352,(R Z4016 u8 8),Z352,Z352⟩,⟨(R u57 (R u27 Z1269 27) 57),Z5040,(R u57 (R u27 Z1269 27) 57),(R u57 (R u27 Z1269 27) 57)⟩,⟨(R u46 Z2124 46),Z5996,(R u46 Z2124 46),(R u46 Z2124 46)⟩,(R (R Z3073 u44 44) u52 52)⟩,⟨⟨(R Z588 u44 44),Z4312,(R Z588 u44 44),(R Z588 u44 44)⟩,⟨(R u91 Z1429 91),(R Z5156 u100 100),(R u91 Z1429 91),(R u91 Z1429 91)⟩,⟨(R u46 (R Z2354 u38 38) 46),Z6536,(R u46 (R Z2354 u38 38) 46),(R u46 (R Z2354 u38 38) 46)⟩,Z3280⟩,⟨⟨Z780,Z4612,Z780,Z780⟩,⟨(R u27 Z1560 27),(R Z5421 u100 100),(R u27 Z1560 27),(R u27 Z1560 27)⟩,⟨(R u116 Z2571 116),(R (R Z6909 u6 6) u70 70),(R u116 Z2571 116),(R u116 Z2571 116)⟩,Z3547⟩⟩,⟨⟨⟨Z88,Z3814,Z88,Z88⟩,⟨(R u21 (R Z1067 u5 5) 21),(R (R Z4865 u8 8) u100 100),(R u21 (R Z1067 u5 5) 21),(R u21 (R Z1067 u5 5) 21)⟩,⟨(R u101 Z1901 101),(R Z5714 u100 100),(R u101 Z1901 101),(R u101 Z1901 101)⟩,⟨(R (R u120 (R Z2909 u88 88) 120) u128 128),Z7310,(R (R u120 (R Z2909 u88 88) 120) u128 128),(R (R u120 (R Z2909 u88 88) 120) u128 128)⟩⟩,⟨⟨Z459,Z4100,Z459,Z459⟩,⟨Z1350,Z5079,Z1350,Z1350⟩,⟨(R Z2194 u44 44),(R (R (R Z6043 u6 6) u70 70) u80 80),(R Z2194 u44 44),(R Z2194 u44 44)⟩,(R u121 Z3138 121)⟩,⟨⟨(R Z639 u5 5),Z4388,(R Z639 u5 5),(R Z639 u5 5)⟩,⟨Z1501,(R Z5212 u100 100),Z1501,Z1501⟩,⟨Z2420,(R (R Z6717 u6 6) u70 70),Z2420,Z2420⟩,Z3359⟩,⟨⟨(R u21 (R u1 Z836 1) 21),Z4692,(R u21 (R u1 Z836 1) 21),(R u21 (R u1 Z836 1) 21)⟩,⟨Z1606,Z5463,Z1606,Z1606⟩,⟨(R u116 Z2621 116),(R (R (R Z6935 u6 6) u70 70) u80 80),(R u116 Z2621 116),(R u116 Z2621 116)⟩,Z3591⟩⟩,⟨⟨⟨Z139,Z3858,Z139,Z139⟩,⟨Z1148,Z4906,Z1148,Z1148⟩,⟨(R u37 Z1972 37),Z5752,(R u37 Z1972 37),(R u37 Z1972 37)⟩,⟨Z2946,Z7536,Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4152 u100 100),Z499,Z499⟩,⟨(R u91 Z1380 91),Z5099,(R u91 Z1380 91),(R u91 Z1380 91)⟩,⟨(R u108 Z2268 108),(R (R Z6069 u6 6) u70 70),(R u108 Z2268 108),(R u108 Z2268 108)⟩,(R u46 Z3178 46)⟩,⟨⟨(R u46 Z681 46),Z4464,(R u46 Z681 46),(R u46 Z681 46)⟩,⟨Z1518,Z5296,Z1518,Z1518⟩,⟨Z2444,(R Z6790 u80 80),Z2444,Z2444⟩,Z3434⟩,⟨⟨Z906,(R Z4750 u8 8),Z906,Z906⟩,⟨(R u101 (R u65 Z1692 65) 101),Z5492,(R u101 (R u65 Z1692 65) 101),(R u101 (R u65 Z1692 65) 101)⟩,⟨(R u120 (R u116 Z2691 116) 120),(R (R Z6982 u6 6) u70 70),(R u120 (R u116 Z2691 116) 120),(R u120 (R u116 Z2691 116) 120)⟩,Z3642⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3721,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u27 Z951 27),(R Z4797 u8 8),(R u27 Z951 27),(R u27 Z951 27)⟩,⟨Z1787,Z5590,Z1787,Z1787⟩,⟨(R (R Z2776 u38 38) u56 56),(R (R Z7014 u6 6) u70 70),(R (R Z2776 u38 38) u56 56),(R (R Z2776 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z321 u5 5) u8 8),(R Z3976 u8 8),(R (R Z321 u5 5) u8 8),(R (R Z321 u5 5) u8 8)⟩,⟨(R u24 Z1203 24),Z4979,(R u24 Z1203 24),(R u24 Z1203 24)⟩,⟨(R u120 Z2053 120),Z5841,(R u120 Z2053 120),(R u120 Z2053 120)⟩,(R u121 Z2982 121)⟩,⟨⟨(R u91 Z555 91),Z4260,(R u91 Z555 91),(R u91 Z555 91)⟩,⟨(R u27 Z1401 27),Z5133,(R u27 Z1401 27),(R u27 Z1401 27)⟩,⟨(R u101 Z2322 101),Z6130,(R u101 Z2322 101),(R u101 Z2322 101)⟩,(R Z3259 u128 128)⟩,⟨⟨Z763,(R Z4556 u100 100),Z763,Z763⟩,⟨Z1544,Z5372,Z1544,Z1544⟩,⟨Z2551,(R (R Z6892 u6 6) u70 70),Z2551,Z2551⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3775,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z1013 u52 52),(R Z4823 u8 8),(R Z1013 u52 52),(R Z1013 u52 52)⟩,⟨(R u37 Z1885 37),(R Z5665 u100 100),(R u37 Z1885 37),(R u37 Z1885 37)⟩,⟨(R Z2830 u56 56),Z7164,(R Z2830 u56 56),(R Z2830 u56 56)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),(R Z4044 u8 8),(R (R Z402 u70 70) u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨(R u121 (R u91 Z1295 91) 121),Z5056,(R u121 (R u91 Z1295 91) 121),(R u121 (R u91 Z1295 91) 121)⟩,⟨(R u46 Z2136 46),(R (R Z6031 u6 6) u70 70),(R u46 Z2136 46),(R u46 Z2136 46)⟩,(R u116 (R u108 Z3092 108) 116)⟩,⟨⟨Z593,Z4328,Z593,Z593⟩,⟨(R u21 Z1455 21),Z5163,(R u21 Z1455 21),(R u21 Z1455 21)⟩,⟨Z2389,Z6590,Z2389,Z2389⟩,Z3317⟩,⟨⟨Z787,Z4628,Z787,Z787⟩,⟨(R u27 Z1570 27),Z5430,(R u27 Z1570 27),(R u27 Z1570 27)⟩,⟨(R u116 Z2580 116),(R (R (R Z6916 u6 6) u70 70) u128 128),(R u116 Z2580 116),(R u116 Z2580 116)⟩,Z3564⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3820,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u24 (R u21 Z1097 21) 24),(R Z4870 u8 8),(R u24 (R u21 Z1097 21) 24),(R u24 (R u21 Z1097 21) 24)⟩,⟨(R u101 Z1932 101),Z5723,(R u101 Z1932 101),(R u101 Z1932 101)⟩,⟨(R u121 Z2930 121),(R Z7445 u80 80),(R u121 Z2930 121),(R u121 Z2930 121)⟩⟩,⟨⟨Z472,Z4124,Z472,Z472⟩,⟨Z1354,Z5086,Z1354,Z1354⟩,⟨(R u108 Z2203 108),(R (R Z6047 u6 6) u70 70),(R u108 Z2203 108),(R u108 Z2203 108)⟩,(R u121 Z3149 121)⟩,⟨⟨Z645,Z4404,Z645,Z645⟩,⟨Z1505,Z5220,Z1505,Z1505⟩,⟨Z2428,(R (R Z6723 u6 6) u70 70),Z2428,Z2428⟩,Z3386⟩,⟨⟨(R u65 Z866 65),Z4724,(R u65 Z866 65),(R u65 Z866 65)⟩,⟨Z1622,(R Z5471 u100 100),Z1622,Z1622⟩,⟨(R u116 Z2630 116),(R (R (R Z6941 u6 6) u70 70) u80 80),(R u116 Z2630 116),(R u116 Z2630 116)⟩,Z3599⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3862,(R Z163 u8 8),(R Z163 u8 8)⟩,⟨(R u24 (R u21 Z1152 21) 24),Z4915,(R u24 (R u21 Z1152 21) 24),(R u24 (R u21 Z1152 21) 24)⟩,⟨(R u101 Z1986 101),(R Z5771 u100 100),(R u101 Z1986 101),(R u101 Z1986 101)⟩,⟨(R u57 Z2950 57),(R Z7560 u128 128),(R u57 Z2950 57),(R u57 Z2950 57)⟩⟩,⟨⟨Z506,Z4168,Z506,Z506⟩,⟨(R u91 Z1384 91),Z5104,(R u91 Z1384 91),(R u91 Z1384 91)⟩,⟨(R u108 (R Z2273 u100 100) 108),(R (R Z6081 u6 6) u70 70),(R u108 (R Z2273 u100 100) 108),(R u108 (R Z2273 u100 100) 108)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨(R Z692 u6 6),Z4480,(R Z692 u6 6),(R Z692 u6 6)⟩,⟨Z1527,Z5311,Z1527,Z1527⟩,⟨(R u46 Z2451 46),Z6839,(R u46 Z2451 46),(R u46 Z2451 46)⟩,Z3443⟩,⟨⟨Z918,(R Z4755 u8 8),Z918,Z918⟩,⟨Z1712,Z5508,Z1712,Z1712⟩,⟨(R u37 Z2706 37),(R (R Z6989 u6 6) u70 70),(R u37 Z2706 37),(R u37 Z2706 37)⟩,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3743,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u91 Z970 91),(R (R Z4803 u8 8) u100 100),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨(R Z1813 u100 100),(R Z5598 u100 100),(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u120 Z2780 120),(R (R (R Z7030 u6 6) u70 70) u128 128),(R u120 Z2780 120),(R u120 Z2780 120)⟩⟩,⟨⟨(R Z326 u5 5),(R Z3988 u8 8),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R (R u24 Z1223 24) u56 56),Z4999,(R (R u24 Z1223 24) u56 56),(R (R u24 Z1223 24) u56 56)⟩,⟨(R u57 Z2070 57),Z5872,(R u57 Z2070 57),(R u57 Z2070 57)⟩,(R u57 (R u27 Z3012 27) 57)⟩,⟨⟨Z565,(R Z4276 u100 100),Z565,Z565⟩,⟨(R u91 Z1421 91),Z5141,(R u91 Z1421 91),(R u91 Z1421 91)⟩,⟨(R u46 Z2339 46),Z6194,(R u46 Z2339 46),(R u46 Z2339 46)⟩,Z3265⟩,⟨⟨Z768,(R Z4572 u100 100),Z768,Z768⟩,⟨Z1548,Z5388,Z1548,Z1548⟩,⟨Z2561,(R (R Z6899 u6 6) u70 70),Z2561,Z2561⟩,Z3515⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3784,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1029,(R Z4852 u8 8),Z1029,Z1029⟩,⟨(R u101 Z1891 101),Z5690,(R u101 Z1891 101),(R u101 Z1891 101)⟩,⟨(R u120 Z2839 120),(R Z7192 u80 80),(R u120 Z2839 120),(R u120 Z2839 120)⟩⟩,⟨⟨Z406,Z4064,Z406,Z406⟩,⟨Z1328,Z5062,Z1328,Z1328⟩,⟨(R u108 Z2147 108),(R (R Z6035 u6 6) u70 70),(R u108 Z2147 108),(R u108 Z2147 108)⟩,(R u57 Z3110 57)⟩,⟨⟨(R u108 Z606 108),Z4348,(R u108 Z606 108),(R u108 Z606 108)⟩,⟨Z1476,Z5175,Z1476,Z1476⟩,⟨Z2401,Z6702,Z2401,Z2401⟩,Z3337⟩,⟨⟨Z796,Z4652,Z796,Z796⟩,⟨(R u91 Z1585 91),Z5436,(R u91 Z1585 91),(R u91 Z1585 91)⟩,⟨Z2586,(R (R Z6922 u6 6) u70 70),Z2586,Z2586⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3825,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u24 Z1106 24),(R Z4886 u8 8),(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z1958,Z5732,Z1958,Z1958⟩,⟨(R u121 Z2935 121),(R (R Z7482 u80 80) u128 128),(R u121 Z2935 121),(R u121 Z2935 121)⟩⟩,⟨⟨Z481,Z4132,Z481,Z481⟩,⟨(R u27 Z1364 27),Z5090,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u108 Z2252 108),(R (R Z6061 u6 6) u70 70),(R u108 Z2252 108),(R u108 Z2252 108)⟩,(R u46 Z3166 46)⟩,⟨⟨Z666,Z4420,Z666,Z666⟩,⟨Z1509,Z5255,Z1509,Z1509⟩,⟨Z2432,(R (R (R Z6730 u6 6) u70 70) u128 128),Z2432,Z2432⟩,Z3413⟩,⟨⟨Z885,(R Z4735 u8 8),Z885,Z885⟩,⟨(R (R Z1654 u88 88) u128 128),Z5478,(R (R Z1654 u88 88) u128 128),(R (R Z1654 u88 88) u128 128)⟩,⟨(R u116 Z2675 116),(R (R Z6948 u6 6) u70 70),(R u116 Z2675 116),(R u116 Z2675 116)⟩,Z3619⟩⟩,⟨⟨⟨Z172,Z3868,Z172,Z172⟩,⟨(R u24 Z1157 24),Z4952,(R u24 Z1157 24),(R u24 Z1157 24)⟩,⟨(R u101 Z1997 101),(R Z5778 u100 100),(R u101 Z1997 101),(R u101 Z1997 101)⟩,⟨(R u57 Z2954 57),Z7736,(R u57 Z2954 57),(R u57 Z2954 57)⟩⟩,⟨⟨Z510,Z4188,Z510,Z510⟩,⟨(R u91 Z1389 91),Z5109,(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u46 (R u37 Z2278 37) 46),(R (R Z6090 u6 6) u70 70),(R u46 (R u37 Z2278 37) 46),(R u46 (R u37 Z2278 37) 46)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R (R (R Z723 u70 70) u80 80) u110 110),Z4504,(R (R (R Z723 u70 70) u80 80) u110 110),(R (R (R Z723 u70 70) u80 80) u110 110)⟩,⟨Z1531,Z5319,Z1531,Z1531⟩,⟨Z2488,Z6858,Z2488,Z2488⟩,Z3456⟩,⟨⟨Z926,(R Z4761 u8 8),Z926,Z926⟩,⟨(R Z1737 u38 38),Z5541,(R Z1737 u38 38),(R Z1737 u38 38)⟩,⟨(R u37 Z2714 37),(R (R Z6993 u6 6) u70 70),(R u37 Z2714 37),(R u37 Z2714 37)⟩,Z3668⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3692,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z932,(R Z4784 u8 8),Z932,Z932⟩,⟨(R Z1762 u100 100),Z5569,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u101 Z2738 101),(R (R Z7001 u6 6) u70 70),(R u101 Z2738 101),(R u101 Z2738 101)⟩⟩,⟨⟨(R Z190 u100 100),Z3881,(R Z190 u100 100),(R Z190 u100 100)⟩,⟨Z1194,Z4960,Z1194,Z1194⟩,⟨Z2016,Z5794,Z2016,Z2016⟩,⟨(R u121 Z2975 121),(R Z7790 u128 128),(R u121 Z2975 121),(R u121 Z2975 121)⟩⟩,⟨⟨Z534,Z4224,Z534,Z534⟩,⟨Z1394,Z5116,Z1394,Z1394⟩,⟨(R u37 Z2290 37),(R (R Z6095 u6 6) u70 70),(R u37 Z2290 37),(R u37 Z2290 37)⟩,Z3233⟩,⟨⟨Z732,Z4524,Z732,Z732⟩,⟨Z1537,Z5325,Z1537,Z1537⟩,⟨(R u121 Z2523 121),Z6881,(R u121 Z2523 121),(R u121 Z2523 121)⟩,Z3470⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3750,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u91 Z982 91),(R Z4812 u8 8),(R u91 Z982 91),(R u91 Z982 91)⟩,⟨Z1822,Z5636,Z1822,Z1822⟩,⟨(R u120 Z2795 120),Z7066,(R u120 Z2795 120),(R u120 Z2795 120)⟩⟩,⟨⟨Z348,(R Z4004 u8 8),Z348,Z348⟩,⟨Z1254,Z5011,Z1254,Z1254⟩,⟨Z2112,(R (R Z5955 u6 6) u70 70),Z2112,Z2112⟩,(R u121 (R u91 Z3040 91) 121)⟩,⟨⟨Z582,Z4296,Z582,Z582⟩,⟨(R u91 Z1426 91),(R Z5150 u100 100),(R u91 Z1426 91),(R u91 Z1426 91)⟩,⟨(R u46 (R Z2350 u38 38) 46),Z6394,(R u46 (R Z2350 u38 38) 46),(R u46 (R Z2350 u38 38) 46)⟩,Z3274⟩,⟨⟨(R Z774 u80 80),Z4596,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u27 Z1554 27),Z5416,(R u27 Z1554 27),(R u27 Z1554 27)⟩,⟨(R Z2567 u52 52),(R (R Z6906 u6 6) u70 70),(R Z2567 u52 52),(R Z2567 u52 52)⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3810,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u21 Z1044 21),(R (R Z4859 u8 8) u100 100),(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R u101 Z1896 101),Z5706,(R u101 Z1896 101),(R u101 Z1896 101)⟩,⟨(R u120 (R u116 Z2886 116) 120),Z7257,(R u120 (R u116 Z2886 116) 120),(R u120 (R u116 Z2886 116) 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4084 u100 100),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1344,Z5073,Z1344,Z1344⟩,⟨Z2170,(R (R Z6040 u6 6) u70 70),Z2170,Z2170⟩,(R u121 Z3132 121)⟩,⟨⟨Z621,Z4376,Z621,Z621⟩,⟨Z1496,Z5191,Z1496,Z1496⟩,⟨Z2414,(R (R Z6714 u6 6) u70 70),Z2414,Z2414⟩,Z3353⟩,⟨⟨(R Z802 u8 8),Z4676,(R Z802 u8 8),(R Z802 u8 8)⟩,⟨(R u91 Z1596 91),Z5457,(R u91 Z1596 91),(R u91 Z1596 91)⟩,⟨(R Z2616 u52 52),(R (R Z6930 u6 6) u70 70),(R Z2616 u52 52),(R Z2616 u52 52)⟩,Z3578⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3839,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R (R Z1144 u70 70) u85 85) u88 88),(R Z4902 u8 8),(R (R (R Z1144 u70 70) u85 85) u88 88),(R (R (R Z1144 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1969 37),Z5745,(R u37 Z1969 37),(R u37 Z1969 37)⟩,⟨(R u121 Z2941 121),Z7528,(R u121 Z2941 121),(R u121 Z2941 121)⟩⟩,⟨⟨Z492,Z4144,Z492,Z492⟩,⟨(R u27 Z1377 27),Z5095,(R u27 Z1377 27),(R u27 Z1377 27)⟩,⟨(R u108 Z2261 108),(R (R Z6066 u6 6) u70 70),(R u108 Z2261 108),(R u108 Z2261 108)⟩,(R u46 Z3174 46)⟩,⟨⟨Z672,Z4444,Z672,Z672⟩,⟨Z1514,(R Z5276 u100 100),Z1514,Z1514⟩,⟨(R u46 Z2438 46),Z6755,(R u46 Z2438 46),(R u46 Z2438 46)⟩,Z3424⟩,⟨⟨Z896,(R Z4744 u8 8),Z896,Z896⟩,⟨Z1659,Z5488,Z1659,Z1659⟩,⟨(R u120 (R u116 Z2684 116) 120),(R (R Z6956 u6 6) u70 70),(R u120 (R u116 Z2684 116) 120),(R u120 (R u116 Z2684 116) 120)⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3716,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z936,(R (R Z4789 u8 8) u100 100),Z936,Z936⟩,⟨Z1774,Z5585,Z1774,Z1774⟩,⟨Z2758,(R (R (R Z7008 u6 6) u70 70) u128 128),Z2758,Z2758⟩⟩,⟨⟨(R u101 (R u65 Z233 65) 101),Z3890,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R (R Z1198 u85 85) u88 88),Z4972,(R (R Z1198 u85 85) u88 88),(R (R Z1198 u85 85) u88 88)⟩,⟨(R (R (R Z2035 u8 8) u38 38) u56 56),Z5805,(R (R (R Z2035 u8 8) u38 38) u56 56),(R (R (R Z2035 u8 8) u38 38) u56 56)⟩,(R u121 Z2979 121)⟩,⟨⟨(R u91 Z548 91),Z4248,(R u91 Z548 91),(R u91 Z548 91)⟩,⟨(R u27 Z1398 27),Z5130,(R u27 Z1398 27),(R u27 Z1398 27)⟩,⟨(R u101 Z2316 101),(R (R (R Z6099 u6 6) u70 70) u128 128),(R u101 Z2316 101),(R u101 Z2316 101)⟩,Z3252⟩,⟨⟨Z747,Z4544,Z747,Z747⟩,⟨Z1541,Z5366,Z1541,Z1541⟩,⟨Z2541,(R (R Z6887 u6 6) u70 70),Z2541,Z2541⟩,Z3475⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3756,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u24 Z1000 24),(R Z4819 u8 8),(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨(R u37 Z1880 37),Z5652,(R u37 Z1880 37),(R u37 Z1880 37)⟩,⟨Z2824,Z7135,Z2824,Z2824⟩⟩,⟨⟨Z386,(R Z4024 u8 8),Z386,Z386⟩,⟨(R u57 (R u27 Z1270 27) 57),Z5041,(R u57 (R u27 Z1270 27) 57),(R u57 (R u27 Z1270 27) 57)⟩,⟨Z2126,Z6000,Z2126,Z2126⟩,(R Z3074 u52 52)⟩,⟨⟨(R Z589 u44 44),Z4316,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨(R u91 Z1430 91),Z5158,(R u91 Z1430 91),(R u91 Z1430 91)⟩,⟨(R u46 (R Z2355 u38 38) 46),Z6538,(R u46 (R Z2355 u38 38) 46),(R u46 (R Z2355 u38 38) 46)⟩,Z3283⟩,⟨⟨Z781,Z4616,Z781,Z781⟩,⟨(R u27 Z1564 27),Z5424,(R u27 Z1564 27),(R u27 Z1564 27)⟩,⟨Z2577,(R (R Z6912 u6 6) u70 70),Z2577,Z2577⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3816,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u21 (R Z1068 u5 5) 21),(R (R Z4866 u8 8) u100 100),(R u21 (R Z1068 u5 5) 21),(R u21 (R Z1068 u5 5) 21)⟩,⟨(R u101 Z1902 101),(R Z5715 u100 100),(R u101 Z1902 101),(R u101 Z1902 101)⟩,⟨(R u57 Z2916 57),(R Z7408 u80 80),(R u57 Z2916 57),(R u57 Z2916 57)⟩⟩,⟨⟨Z460,Z4112,Z460,Z460⟩,⟨Z1351,Z5081,Z1351,Z1351⟩,⟨(R Z2195 u44 44),(R (R (R Z6044 u6 6) u70 70) u80 80),(R Z2195 u44 44),(R Z2195 u44 44)⟩,(R u121 Z3142 121)⟩,⟨⟨(R Z640 u5 5),Z4392,(R Z640 u5 5),(R Z640 u5 5)⟩,⟨Z1502,Z5213,Z1502,Z1502⟩,⟨Z2421,(R (R Z6720 u6 6) u70 70),Z2421,Z2421⟩,Z3382⟩,⟨⟨(R u21 (R u1 Z842 1) 21),Z4700,(R u21 (R u1 Z842 1) 21),(R u21 (R u1 Z842 1) 21)⟩,⟨(R u24 Z1615 24),(R Z5465 u100 100),(R u24 Z1615 24),(R u24 Z1615 24)⟩,⟨(R u116 Z2623 116),(R (R (R Z6936 u6 6) u70 70) u80 80),(R u116 Z2623 116),(R u116 Z2623 116)⟩,Z3593⟩⟩,⟨⟨⟨Z141,Z3859,Z141,Z141⟩,⟨(R u24 (R u21 Z1149 21) 24),Z4909,(R u24 (R u21 Z1149 21) 24),(R u24 (R u21 Z1149 21) 24)⟩,⟨(R u37 Z1973 37),(R Z5755 u100 100),(R u37 Z1973 37),(R u37 Z1973 37)⟩,⟨(R u57 Z2947 57),Z7537,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z501,Z4156,Z501,Z501⟩,⟨(R u91 Z1381 91),Z5100,(R u91 Z1381 91),(R u91 Z1381 91)⟩,⟨(R u108 (R Z2270 u100 100) 108),(R (R Z6070 u6 6) u70 70),(R u108 (R Z2270 u100 100) 108),(R u108 (R Z2270 u100 100) 108)⟩,Z3180⟩,⟨⟨(R u46 Z684 46),Z4468,(R u46 Z684 46),(R u46 Z684 46)⟩,⟨Z1519,Z5297,Z1519,Z1519⟩,⟨Z2445,(R Z6791 u80 80),Z2445,Z2445⟩,Z3437⟩,⟨⟨Z908,(R Z4752 u8 8),Z908,Z908⟩,⟨(R u101 (R u65 Z1698 65) 101),Z5493,(R u101 (R u65 Z1698 65) 101),(R u101 (R u65 Z1698 65) 101)⟩,⟨(R u116 (R Z2697 u100 100) 116),(R (R Z6983 u6 6) u70 70),(R u116 (R Z2697 u100 100) 116),(R u116 (R Z2697 u100 100) 116)⟩,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3722,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u27 Z954 27),(R Z4798 u8 8),(R u27 Z954 27),(R u27 Z954 27)⟩,⟨Z1788,Z5591,Z1788,Z1788⟩,⟨(R (R Z2777 u38 38) u56 56),(R (R (R Z7015 u6 6) u70 70) u128 128),(R (R Z2777 u38 38) u56 56),(R (R Z2777 u38 38) u56 56)⟩⟩,⟨⟨(R (R Z322 u5 5) u8 8),(R Z3980 u8 8),(R (R Z322 u5 5) u8 8),(R (R Z322 u5 5) u8 8)⟩,⟨(R u24 Z1206 24),Z4993,(R u24 Z1206 24),(R u24 Z1206 24)⟩,⟨(R u120 Z2057 120),Z5850,(R u120 Z2057 120),(R u120 Z2057 120)⟩,Z2998⟩,⟨⟨(R u91 Z557 91),Z4264,(R u91 Z557 91),(R u91 Z557 91)⟩,⟨(R u27 Z1402 27),Z5135,(R u27 Z1402 27),(R u27 Z1402 27)⟩,⟨(R u46 Z2330 46),Z6158,(R u46 Z2330 46),(R u46 Z2330 46)⟩,(R Z3260 u128 128)⟩,⟨⟨Z764,(R Z4560 u100 100),Z764,Z764⟩,⟨Z1545,(R Z5376 u100 100),Z1545,Z1545⟩,⟨Z2558,(R (R Z6893 u6 6) u70 70),Z2558,Z2558⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3776,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1018,(R Z4825 u8 8),Z1018,Z1018⟩,⟨(R (R u37 (R Z1888 u5 5) 37) u38 38),(R Z5671 u100 100),(R (R u37 (R Z1888 u5 5) 37) u38 38),(R (R u37 (R Z1888 u5 5) 37) u38 38)⟩,⟨(R Z2831 u56 56),(R Z7166 u128 128),(R Z2831 u56 56),(R Z2831 u56 56)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),(R Z4048 u8 8),(R (R (R Z403 u70 70) u80 80) u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1296 91) 121),Z5058,(R u121 (R u91 Z1296 91) 121),(R u121 (R u91 Z1296 91) 121)⟩,⟨Z2137,(R (R Z6032 u6 6) u70 70),Z2137,Z2137⟩,(R u116 (R u108 Z3098 108) 116)⟩,⟨⟨(R u108 Z595 108),(R Z4332 u100 100),(R u108 Z595 108),(R u108 Z595 108)⟩,⟨(R u21 Z1461 21),Z5165,(R u21 Z1461 21),(R u21 Z1461 21)⟩,⟨Z2392,Z6594,Z2392,Z2392⟩,Z3319⟩,⟨⟨Z789,Z4640,Z789,Z789⟩,⟨(R u27 Z1571 27),Z5431,(R u27 Z1571 27),(R u27 Z1571 27)⟩,⟨(R u116 Z2581 116),(R (R (R Z6917 u6 6) u70 70) u80 80),(R u116 Z2581 116),(R u116 Z2581 116)⟩,Z3566⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3822,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u24 (R u21 Z1099 21) 24),(R Z4874 u8 8),(R u24 (R u21 Z1099 21) 24),(R u24 (R u21 Z1099 21) 24)⟩,⟨(R u101 Z1934 101),Z5724,(R u101 Z1934 101),(R u101 Z1934 101)⟩,⟨(R u121 Z2931 121),(R Z7450 u80 80),(R u121 Z2931 121),(R u121 Z2931 121)⟩⟩,⟨⟨Z475,Z4126,Z475,Z475⟩,⟨Z1355,Z5087,Z1355,Z1355⟩,⟨(R u108 Z2205 108),(R (R Z6048 u6 6) u70 70),(R u108 Z2205 108),(R u108 Z2205 108)⟩,(R u121 Z3150 121)⟩,⟨⟨Z647,Z4412,Z647,Z647⟩,⟨Z1506,Z5221,Z1506,Z1506⟩,⟨Z2429,(R (R Z6726 u6 6) u70 70),Z2429,Z2429⟩,Z3388⟩,⟨⟨(R Z878 u85 85),Z4728,(R Z878 u85 85),(R Z878 u85 85)⟩,⟨(R u24 Z1626 24),(R Z5472 u100 100),(R u24 Z1626 24),(R u24 Z1626 24)⟩,⟨Z2639,(R (R (R Z6943 u6 6) u70 70) u80 80),Z2639,Z2639⟩,Z3604⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3863,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u24 Z1154 24),Z4925,(R u24 Z1154 24),(R u24 Z1154 24)⟩,⟨(R u101 Z1988 101),(R Z5772 u100 100),(R u101 Z1988 101),(R u101 Z1988 101)⟩,⟨(R u57 Z2951 57),Z7564,(R u57 Z2951 57),(R u57 Z2951 57)⟩⟩,⟨⟨Z507,Z4172,Z507,Z507⟩,⟨(R u91 Z1385 91),Z5106,(R u91 Z1385 91),(R u91 Z1385 91)⟩,⟨(R u108 (R Z2274 u100 100) 108),(R (R Z6082 u6 6) u70 70),(R u108 (R Z2274 u100 100) 108),(R u108 (R Z2274 u100 100) 108)⟩,(R Z3206 u128 128)⟩,⟨⟨Z703,Z4488,Z703,Z703⟩,⟨Z1528,Z5315,Z1528,Z1528⟩,⟨Z2455,Z6851,Z2455,Z2455⟩,Z3446⟩,⟨⟨Z920,(R Z4757 u8 8),Z920,Z920⟩,⟨Z1726,Z5529,Z1726,Z1726⟩,⟨(R u37 Z2708 37),(R (R Z6990 u6 6) u70 70),(R u37 Z2708 37),(R u37 Z2708 37)⟩,Z3663⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3745,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u91 Z971 91),(R Z4804 u8 8),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨(R Z1814 u100 100),Z5601,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2784,(R (R Z7034 u6 6) u70 70),Z2784,Z2784⟩⟩,⟨⟨Z331,(R Z3992 u8 8),Z331,Z331⟩,⟨(R (R u24 (R Z1224 u8 8) 24) u56 56),Z5000,(R (R u24 (R Z1224 u8 8) 24) u56 56),(R (R u24 (R Z1224 u8 8) 24) u56 56)⟩,⟨(R u57 Z2076 57),(R (R Z5878 u6 6) u70 70),(R u57 Z2076 57),(R u57 Z2076 57)⟩,(R u57 (R u27 Z3014 27) 57)⟩,⟨⟨Z566,Z4280,Z566,Z566⟩,⟨(R u91 Z1422 91),Z5142,(R u91 Z1422 91),(R u91 Z1422 91)⟩,⟨(R u46 Z2341 46),(R Z6318 u80 80),(R u46 Z2341 46),(R u46 Z2341 46)⟩,Z3267⟩,⟨⟨Z770,(R Z4580 u100 100),Z770,Z770⟩,⟨Z1549,Z5400,Z1549,Z1549⟩,⟨(R Z2562 u52 52),(R (R (R Z6900 u6 6) u70 70) u128 128),(R Z2562 u52 52),(R Z2562 u52 52)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3786,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u116 Z1030 116),(R Z4853 u8 8),(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨(R u101 Z1892 101),Z5691,(R u101 Z1892 101),(R u101 Z1892 101)⟩,⟨(R u120 Z2840 120),Z7205,(R u120 Z2840 120),(R u120 Z2840 120)⟩⟩,⟨⟨(R u1 Z411 1),Z4068,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1329,Z5065,Z1329,Z1329⟩,⟨(R u108 Z2157 108),(R (R Z6036 u6 6) u70 70),(R u108 Z2157 108),(R u108 Z2157 108)⟩,(R u57 Z3111 57)⟩,⟨⟨(R u108 Z607 108),Z4360,(R u108 Z607 108),(R u108 Z607 108)⟩,⟨Z1483,Z5176,Z1483,Z1483⟩,⟨Z2403,Z6704,Z2403,Z2403⟩,Z3339⟩,⟨⟨(R Z798 u8 8),Z4656,(R Z798 u8 8),(R Z798 u8 8)⟩,⟨(R u91 Z1586 91),Z5443,(R u91 Z1586 91),(R u91 Z1586 91)⟩,⟨Z2587,(R (R Z6923 u6 6) u70 70),Z2587,Z2587⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3830,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u24 Z1108 24),(R Z4887 u8 8),(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨(R u37 Z1959 37),Z5735,(R u37 Z1959 37),(R u37 Z1959 37)⟩,⟨(R u121 Z2936 121),Z7512,(R u121 Z2936 121),(R u121 Z2936 121)⟩⟩,⟨⟨Z482,Z4134,Z482,Z482⟩,⟨(R u27 Z1365 27),Z5091,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u108 Z2253 108),(R (R Z6062 u6 6) u70 70),(R u108 Z2253 108),(R u108 Z2253 108)⟩,(R u46 Z3168 46)⟩,⟨⟨Z668,Z4424,Z668,Z668⟩,⟨Z1510,Z5256,Z1510,Z1510⟩,⟨Z2433,Z6743,Z2433,Z2433⟩,Z3415⟩,⟨⟨Z887,(R Z4736 u8 8),Z887,Z887⟩,⟨(R (R Z1655 u80 80) u128 128),Z5479,(R (R Z1655 u80 80) u128 128),(R (R Z1655 u80 80) u128 128)⟩,⟨(R u116 Z2677 116),(R (R Z6949 u6 6) u70 70),(R u116 Z2677 116),(R u116 Z2677 116)⟩,Z3620⟩⟩,⟨⟨⟨Z178,Z3873,Z178,Z178⟩,⟨(R u24 Z1158 24),Z4953,(R u24 Z1158 24),(R u24 Z1158 24)⟩,⟨(R u101 Z1998 101),(R Z5782 u100 100),(R u101 Z1998 101),(R u101 Z1998 101)⟩,⟨(R u57 Z2955 57),Z7738,(R u57 Z2955 57),(R u57 Z2955 57)⟩⟩,⟨⟨Z511,Z4192,Z511,Z511⟩,⟨(R u91 Z1390 91),Z5112,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u46 (R u37 Z2281 37) 46),(R (R Z6091 u6 6) u70 70),(R u46 (R u37 Z2281 37) 46),(R u46 (R u37 Z2281 37) 46)⟩,Z3211⟩,⟨⟨Z724,Z4508,Z724,Z724⟩,⟨Z1532,Z5320,Z1532,Z1532⟩,⟨(R u57 Z2490 57),(R Z6862 u128 128),(R u57 Z2490 57),(R u57 Z2490 57)⟩,Z3460⟩,⟨⟨Z927,(R Z4762 u8 8),Z927,Z927⟩,⟨Z1755,(R Z5544 u100 100),Z1755,Z1755⟩,⟨(R u37 (R u21 Z2716 21) 37),(R (R Z6996 u6 6) u70 70),(R u37 (R u21 Z2716 21) 37),(R u37 (R u21 Z2716 21) 37)⟩,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3694,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z933,(R Z4785 u8 8),Z933,Z933⟩,⟨Z1765,Z5570,Z1765,Z1765⟩,⟨(R u101 Z2740 101),(R (R Z7004 u6 6) u70 70),(R u101 Z2740 101),(R u101 Z2740 101)⟩⟩,⟨⟨(R Z191 u100 100),Z3883,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R (R Z1195 u85 85) u88 88),Z4963,(R (R Z1195 u85 85) u88 88),(R (R Z1195 u85 85) u88 88)⟩,⟨(R (R Z2032 u38 38) u56 56),Z5796,(R (R Z2032 u38 38) u56 56),(R (R Z2032 u38 38) u56 56)⟩,⟨(R u121 Z2976 121),(R Z7795 u128 128),(R u121 Z2976 121),(R u121 Z2976 121)⟩⟩,⟨⟨(R u91 Z541 91),Z4228,(R u91 Z541 91),(R u91 Z541 91)⟩,⟨(R u27 Z1395 27),Z5127,(R u27 Z1395 27),(R u27 Z1395 27)⟩,⟨(R u37 Z2291 37),(R (R Z6096 u6 6) u70 70),(R u37 Z2291 37),(R u37 Z2291 37)⟩,Z3234⟩,⟨⟨Z733,Z4528,Z733,Z733⟩,⟨Z1538,Z5326,Z1538,Z1538⟩,⟨(R u121 Z2525 121),(R (R Z6884 u6 6) u70 70),(R u121 Z2525 121),(R u121 Z2525 121)⟩,Z3471⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3752,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z985,(R Z4813 u8 8),Z985,Z985⟩,⟨Z1825,Z5637,Z1825,Z1825⟩,⟨Z2796,Z7092,Z2796,Z2796⟩⟩,⟨⟨Z349,(R Z4008 u8 8),Z349,Z349⟩,⟨(R u57 (R u27 Z1258 27) 57),(R Z5020 u100 100),(R u57 (R u27 Z1258 27) 57),(R u57 (R u27 Z1258 27) 57)⟩,⟨Z2117,(R (R Z5956 u6 6) u70 70),Z2117,Z2117⟩,(R u121 (R u91 Z3041 91) 121)⟩,⟨⟨Z586,Z4304,Z586,Z586⟩,⟨(R u91 Z1427 91),(R Z5151 u100 100),(R u91 Z1427 91),(R u91 Z1427 91)⟩,⟨(R u46 (R Z2351 u38 38) 46),(R Z6398 u128 128),(R u46 (R Z2351 u38 38) 46),(R u46 (R Z2351 u38 38) 46)⟩,Z3276⟩,⟨⟨(R Z775 u80 80),Z4600,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u27 Z1558 27),Z5417,(R u27 Z1558 27),(R u27 Z1558 27)⟩,⟨(R u116 Z2568 116),(R (R Z6907 u6 6) u70 70),(R u116 Z2568 116),(R u116 Z2568 116)⟩,Z3545⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3811,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u21 (R Z1065 u5 5) 21),(R (R Z4861 u8 8) u100 100),(R u21 (R Z1065 u5 5) 21),(R u21 (R Z1065 u5 5) 21)⟩,⟨(R u101 Z1898 101),(R Z5710 u100 100),(R u101 Z1898 101),(R u101 Z1898 101)⟩,⟨(R u120 (R u116 Z2891 116) 120),Z7267,(R u120 (R u116 Z2891 116) 120),(R u120 (R u116 Z2891 116) 120)⟩⟩,⟨⟨(R u65 Z450 65),Z4088,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨Z1345,Z5074,Z1345,Z1345⟩,⟨Z2181,(R (R (R Z6041 u6 6) u70 70) u80 80),Z2181,Z2181⟩,(R u121 Z3136 121)⟩,⟨⟨Z628,Z4380,Z628,Z628⟩,⟨(R Z1499 u85 85),Z5192,(R Z1499 u85 85),(R Z1499 u85 85)⟩,⟨Z2415,(R (R Z6715 u6 6) u70 70),Z2415,Z2415⟩,Z3355⟩,⟨⟨(R Z803 u8 8),Z4684,(R Z803 u8 8),(R Z803 u8 8)⟩,⟨(R u91 Z1597 91),Z5461,(R u91 Z1597 91),(R u91 Z1597 91)⟩,⟨(R Z2618 u52 52),(R (R (R Z6931 u6 6) u70 70) u128 128),(R Z2618 u52 52),(R Z2618 u52 52)⟩,Z3579⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3841,(R u65 Z129 65),(R u65 Z129 65)⟩,⟨(R (R (R Z1145 u70 70) u85 85) u88 88),(R Z4903 u8 8),(R (R (R Z1145 u70 70) u85 85) u88 88),(R (R (R Z1145 u70 70) u85 85) u88 88)⟩,⟨(R u37 Z1970 37),Z5750,(R u37 Z1970 37),(R u37 Z1970 37)⟩,⟨(R u121 Z2942 121),Z7529,(R u121 Z2942 121),(R u121 Z2942 121)⟩⟩,⟨⟨Z497,Z4148,Z497,Z497⟩,⟨(R u91 Z1378 91),Z5096,(R u91 Z1378 91),(R u91 Z1378 91)⟩,⟨(R u108 Z2262 108),(R (R Z6067 u6 6) u70 70),(R u108 Z2262 108),(R u108 Z2262 108)⟩,(R u46 Z3175 46)⟩,⟨⟨(R u46 Z675 46),Z4448,(R u46 Z675 46),(R u46 Z675 46)⟩,⟨Z1516,Z5283,Z1516,Z1516⟩,⟨(R u46 Z2439 46),(R Z6784 u80 80),(R u46 Z2439 46),(R u46 Z2439 46)⟩,Z3432⟩,⟨⟨Z898,(R Z4748 u8 8),Z898,Z898⟩,⟨(R u37 (R u1 Z1666 1) 37),Z5489,(R u37 (R u1 Z1666 1) 37),(R u37 (R u1 Z1666 1) 37)⟩,⟨(R u120 (R u116 Z2686 116) 120),(R (R Z6957 u6 6) u70 70),(R u120 (R u116 Z2686 116) 120),(R u120 (R u116 Z2686 116) 120)⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3718,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u27 Z941 27),(R Z4793 u8 8),(R u27 Z941 27),(R u27 Z941 27)⟩,⟨Z1775,Z5587,Z1775,Z1775⟩,⟨Z2771,(R (R Z7011 u6 6) u70 70),Z2771,Z2771⟩⟩,⟨⟨(R u101 (R u65 Z238 65) 101),Z3891,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨(R Z1199 u88 88),Z4976,(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨(R (R (R Z2037 u8 8) u38 38) u56 56),Z5816,(R (R (R Z2037 u8 8) u38 38) u56 56),(R (R (R Z2037 u8 8) u38 38) u56 56)⟩,(R u121 Z2980 121)⟩,⟨⟨(R u91 Z550 91),Z4252,(R u91 Z550 91),(R u91 Z550 91)⟩,⟨(R u27 Z1399 27),Z5131,(R u27 Z1399 27),(R u27 Z1399 27)⟩,⟨(R u101 Z2317 101),(R (R (R Z6100 u6 6) u70 70) u128 128),(R u101 Z2317 101),(R u101 Z2317 101)⟩,Z3257⟩,⟨⟨Z749,Z4548,Z749,Z749⟩,⟨Z1542,Z5370,Z1542,Z1542⟩,⟨Z2547,(R (R Z6890 u6 6) u70 70),Z2547,Z2547⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3757,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u24 Z1001 24),(R Z4820 u8 8),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨(R u37 Z1882 37),Z5656,(R u37 Z1882 37),(R u37 Z1882 37)⟩,⟨(R Z2827 u56 56),Z7142,(R Z2827 u56 56),(R Z2827 u56 56)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),(R Z4028 u8 8),(R (R (R Z400 u70 70) u80 80) u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨(R u121 (R u91 Z1284 91) 121),Z5054,(R u121 (R u91 Z1284 91) 121),(R u121 (R u91 Z1284 91) 121)⟩,⟨(R u46 Z2134 46),(R (R Z6029 u6 6) u70 70),(R u46 Z2134 46),(R u46 Z2134 46)⟩,(R (R Z3076 u44 44) u52 52)⟩,⟨⟨(R Z590 u44 44),Z4320,(R Z590 u44 44),(R Z590 u44 44)⟩,⟨Z1446,Z5159,Z1446,Z1446⟩,⟨Z2382,Z6564,Z2382,Z2382⟩,(R Z3288 u56 56)⟩,⟨⟨Z783,Z4620,Z783,Z783⟩,⟨(R u27 Z1565 27),Z5425,(R u27 Z1565 27),(R u27 Z1565 27)⟩,⟨(R u116 Z2578 116),(R (R Z6914 u6 6) u70 70),(R u116 Z2578 116),(R u116 Z2578 116)⟩,Z3551⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3817,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1095,(R (R Z4867 u8 8) u100 100),Z1095,Z1095⟩,⟨(R u101 Z1903 101),(R Z5716 u100 100),(R u101 Z1903 101),(R u101 Z1903 101)⟩,⟨(R u57 Z2917 57),(R (R Z7410 u80 80) u128 128),(R u57 Z2917 57),(R u57 Z2917 57)⟩⟩,⟨⟨Z469,Z4116,Z469,Z469⟩,⟨Z1352,Z5082,Z1352,Z1352⟩,⟨(R u108 Z2197 108),(R (R Z6045 u6 6) u70 70),(R u108 Z2197 108),(R u108 Z2197 108)⟩,(R u121 Z3143 121)⟩,⟨⟨(R Z642 u5 5),Z4396,(R Z642 u5 5),(R Z642 u5 5)⟩,⟨Z1503,Z5214,Z1503,Z1503⟩,⟨Z2424,(R (R Z6721 u6 6) u70 70),Z2424,Z2424⟩,Z3384⟩,⟨⟨(R u21 (R u1 Z849 1) 21),Z4704,(R u21 (R u1 Z849 1) 21),(R u21 (R u1 Z849 1) 21)⟩,⟨(R u24 Z1620 24),(R Z5466 u100 100),(R u24 Z1620 24),(R u24 Z1620 24)⟩,⟨(R u116 Z2626 116),(R (R (R Z6937 u6 6) u70 70) u80 80),(R u116 Z2626 116),(R u116 Z2626 116)⟩,Z3595⟩⟩,⟨⟨⟨Z161,Z3860,Z161,Z161⟩,⟨(R u24 (R u21 Z1150 21) 24),Z4910,(R u24 (R u21 Z1150 21) 24),(R u24 (R u21 Z1150 21) 24)⟩,⟨(R u37 Z1974 37),(R Z5760 u100 100),(R u37 Z1974 37),(R u37 Z1974 37)⟩,⟨(R u57 Z2948 57),(R Z7538 u128 128),(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨Z503,Z4160,Z503,Z503⟩,⟨(R u91 Z1382 91),Z5101,(R u91 Z1382 91),(R u91 Z1382 91)⟩,⟨(R u108 (R Z2271 u100 100) 108),(R (R Z6071 u6 6) u70 70),(R u108 (R Z2271 u100 100) 108),(R u108 (R Z2271 u100 100) 108)⟩,Z3193⟩,⟨⟨(R u46 Z687 46),Z4472,(R u46 Z687 46),(R u46 Z687 46)⟩,⟨Z1524,Z5301,Z1524,Z1524⟩,⟨(R u46 Z2449 46),Z6797,(R u46 Z2449 46),(R u46 Z2449 46)⟩,Z3439⟩,⟨⟨Z910,(R Z4753 u8 8),Z910,Z910⟩,⟨(R u101 (R u65 Z1703 65) 101),Z5506,(R u101 (R u65 Z1703 65) 101),(R u101 (R u65 Z1703 65) 101)⟩,⟨Z2700,(R (R Z6984 u6 6) u70 70),Z2700,Z2700⟩,Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3724,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u91 Z964 91),(R Z4799 u8 8),(R u91 Z964 91),(R u91 Z964 91)⟩,⟨Z1791,Z5595,Z1791,Z1791⟩,⟨(R Z2778 u38 38),(R (R Z7028 u6 6) u70 70),(R Z2778 u38 38),(R Z2778 u38 38)⟩⟩,⟨⟨(R (R Z323 u5 5) u8 8),(R Z3983 u8 8),(R (R Z323 u5 5) u8 8),(R (R Z323 u5 5) u8 8)⟩,⟨(R u24 Z1212 24),Z4995,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨(R Z2059 u100 100),Z5851,(R Z2059 u100 100),(R Z2059 u100 100)⟩,Z2999⟩,⟨⟨(R u91 Z558 91),Z4268,(R u91 Z558 91),(R u91 Z558 91)⟩,⟨(R u27 Z1403 27),Z5136,(R u27 Z1403 27),(R u27 Z1403 27)⟩,⟨(R u46 Z2332 46),Z6162,(R u46 Z2332 46),(R u46 Z2332 46)⟩,(R Z3262 u128 128)⟩,⟨⟨Z765,(R Z4564 u100 100),Z765,Z765⟩,⟨Z1546,(R Z5381 u100 100),Z1546,Z1546⟩,⟨Z2559,(R (R Z6896 u6 6) u70 70),Z2559,Z2559⟩,Z3508⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3780,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u116 Z1019 116),(R (R Z4828 u8 8) u100 100),(R u116 Z1019 116),(R u116 Z1019 116)⟩,⟨(R u101 Z1889 101),Z5678,(R u101 Z1889 101),(R u101 Z1889 101)⟩,⟨(R u120 Z2834 120),Z7170,(R u120 Z2834 120),(R u120 Z2834 120)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z4052,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1307,Z5059,Z1307,Z1307⟩,⟨(R Z2141 u44 44),(R (R Z6033 u6 6) u70 70),(R Z2141 u44 44),(R Z2141 u44 44)⟩,Z3105⟩,⟨⟨(R u108 Z600 108),Z4336,(R u108 Z600 108),(R u108 Z600 108)⟩,⟨(R u21 Z1467 21),Z5171,(R u21 Z1467 21),(R u21 Z1467 21)⟩,⟨Z2394,(R Z6598 u128 128),Z2394,Z2394⟩,Z3326⟩,⟨⟨Z790,Z4644,Z790,Z790⟩,⟨(R u91 Z1580 91),Z5432,(R u91 Z1580 91),(R u91 Z1580 91)⟩,⟨(R u116 Z2582 116),(R (R Z6918 u6 6) u70 70),(R u116 Z2582 116),(R u116 Z2582 116)⟩,Z3568⟩⟩,⟨⟨⟨(R u1 Z103 1),Z3823,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1100 21),(R Z4883 u8 8),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R u101 Z1937 101),Z5725,(R u101 Z1937 101),(R u101 Z1937 101)⟩,⟨(R u121 Z2932 121),(R Z7463 u80 80),(R u121 Z2932 121),(R u121 Z2932 121)⟩⟩,⟨⟨Z478,Z4128,Z478,Z478⟩,⟨Z1356,Z5088,Z1356,Z1356⟩,⟨Z2222,(R (R Z6058 u6 6) u70 70),Z2222,Z2222⟩,Z3155⟩,⟨⟨Z660,Z4416,Z660,Z660⟩,⟨Z1507,Z5235,Z1507,Z1507⟩,⟨Z2430,(R (R Z6728 u6 6) u70 70),Z2430,Z2430⟩,Z3390⟩,⟨⟨Z883,Z4732,Z883,Z883⟩,⟨Z1629,Z5473,Z1629,Z1629⟩,⟨Z2646,(R (R (R Z6944 u6 6) u70 70) u80 80),Z2646,Z2646⟩,Z3613⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3864,(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u24 Z1155 24),Z4930,(R u24 Z1155 24),(R u24 Z1155 24)⟩,⟨(R u101 Z1995 101),(R Z5773 u100 100),(R u101 Z1995 101),(R u101 Z1995 101)⟩,⟨(R u57 Z2952 57),Z7688,(R u57 Z2952 57),(R u57 Z2952 57)⟩⟩,⟨⟨Z508,Z4180,Z508,Z508⟩,⟨(R u91 Z1387 91),Z5107,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u108 (R Z2275 u100 100) 108),(R (R Z6083 u6 6) u70 70),(R u108 (R Z2275 u100 100) 108),(R u108 (R Z2275 u100 100) 108)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨(R (R (R Z719 u70 70) u80 80) u110 110),Z4492,(R (R (R Z719 u70 70) u80 80) u110 110),(R (R (R Z719 u70 70) u80 80) u110 110)⟩,⟨Z1529,(R Z5317 u100 100),Z1529,Z1529⟩,⟨(R u108 Z2466 108),Z6853,(R u108 Z2466 108),(R u108 Z2466 108)⟩,Z3447⟩,⟨⟨Z921,(R (R Z4758 u8 8) u100 100),Z921,Z921⟩,⟨(R Z1734 u38 38),Z5535,(R Z1734 u38 38),(R Z1734 u38 38)⟩,⟨(R u37 (R u21 Z2710 21) 37),(R (R (R Z6991 u6 6) u70 70) u128 128),(R u37 (R u21 Z2710 21) 37),(R u37 (R u21 Z2710 21) 37)⟩,Z3665⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3746,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u91 Z973 91),(R Z4806 u8 8),(R u91 Z973 91),(R u91 Z973 91)⟩,⟨(R Z1815 u100 100),(R Z5610 u100 100),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u120 Z2790 120),(R (R (R Z7035 u6 6) u70 70) u128 128),(R u120 Z2790 120),(R u120 Z2790 120)⟩⟩,⟨⟨Z334,(R Z3994 u8 8),Z334,Z334⟩,⟨(R (R u24 (R Z1225 u8 8) 24) u56 56),(R Z5002 u100 100),(R (R u24 (R Z1225 u8 8) 24) u56 56),(R (R u24 (R Z1225 u8 8) 24) u56 56)⟩,⟨(R u121 Z2093 121),(R (R Z5879 u6 6) u70 70),(R u121 Z2093 121),(R u121 Z2093 121)⟩,(R u57 (R u27 Z3015 27) 57)⟩,⟨⟨Z567,Z4284,Z567,Z567⟩,⟨(R u91 Z1423 91),Z5145,(R u91 Z1423 91),(R u91 Z1423 91)⟩,⟨(R u46 Z2342 46),Z6364,(R u46 Z2342 46),(R u46 Z2342 46)⟩,Z3268⟩,⟨⟨(R Z771 u80 80),(R Z4584 u100 100),(R Z771 u80 80),(R Z771 u80 80)⟩,⟨Z1550,Z5401,Z1550,Z1550⟩,⟨(R Z2563 u52 52),(R (R Z6901 u6 6) u70 70),(R Z2563 u52 52),(R Z2563 u52 52)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3787,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u116 Z1031 116),(R Z4856 u8 8),(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨(R u101 Z1893 101),Z5696,(R u101 Z1893 101),(R u101 Z1893 101)⟩,⟨(R u120 Z2841 120),(R Z7214 u128 128),(R u120 Z2841 120),(R u120 Z2841 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1330,Z5066,Z1330,Z1330⟩,⟨(R u108 Z2158 108),(R (R Z6037 u6 6) u70 70),(R u108 Z2158 108),(R u108 Z2158 108)⟩,(R u57 Z3112 57)⟩,⟨⟨(R u108 Z611 108),Z4364,(R u108 Z611 108),(R u108 Z611 108)⟩,⟨Z1489,Z5177,Z1489,Z1489⟩,⟨Z2404,(R Z6706 u128 128),Z2404,Z2404⟩,Z3341⟩,⟨⟨(R Z799 u8 8),Z4664,(R Z799 u8 8),(R Z799 u8 8)⟩,⟨(R u91 Z1590 91),Z5445,(R u91 Z1590 91),(R u91 Z1590 91)⟩,⟨Z2592,(R (R Z6924 u6 6) u70 70),Z2592,Z2592⟩,Z3574⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3833,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u24 Z1110 24),(R Z4888 u8 8),(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨(R u37 Z1960 37),Z5736,(R u37 Z1960 37),(R u37 Z1960 37)⟩,⟨(R u121 Z2938 121),Z7513,(R u121 Z2938 121),(R u121 Z2938 121)⟩⟩,⟨⟨Z484,Z4136,Z484,Z484⟩,⟨(R u27 Z1368 27),(R Z5092 u100 100),(R u27 Z1368 27),(R u27 Z1368 27)⟩,⟨(R u108 Z2255 108),(R (R Z6063 u6 6) u70 70),(R u108 Z2255 108),(R u108 Z2255 108)⟩,(R u46 Z3170 46)⟩,⟨⟨Z669,Z4428,Z669,Z669⟩,⟨Z1511,(R Z5258 u100 100),Z1511,Z1511⟩,⟨Z2434,Z6745,Z2434,Z2434⟩,Z3417⟩,⟨⟨Z888,(R Z4737 u8 8),Z888,Z888⟩,⟨(R (R (R Z1656 u80 80) u88 88) u128 128),Z5480,(R (R (R Z1656 u80 80) u88 88) u128 128),(R (R (R Z1656 u80 80) u88 88) u128 128)⟩,⟨(R u120 (R u116 Z2678 116) 120),(R (R Z6950 u6 6) u70 70),(R u120 (R u116 Z2678 116) 120),(R u120 (R u116 Z2678 116) 120)⟩,Z3632⟩⟩,⟨⟨⟨Z184,Z3874,Z184,Z184⟩,⟨(R u21 Z1164 21),(R Z4956 u100 100),(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u101 Z1999 101),(R Z5786 u100 100),(R u101 Z1999 101),(R u101 Z1999 101)⟩,⟨(R u57 Z2956 57),Z7766,(R u57 Z2956 57),(R u57 Z2956 57)⟩⟩,⟨⟨(R u27 Z518 27),Z4200,(R u27 Z518 27),(R u27 Z518 27)⟩,⟨(R u91 Z1391 91),Z5113,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u46 (R u37 Z2284 37) 46),(R (R Z6092 u6 6) u70 70),(R u46 (R u37 Z2284 37) 46),(R u46 (R u37 Z2284 37) 46)⟩,Z3219⟩,⟨⟨Z726,Z4512,Z726,Z726⟩,⟨Z1533,Z5321,Z1533,Z1533⟩,⟨(R u57 Z2493 57),Z6875,(R u57 Z2493 57),(R u57 Z2493 57)⟩,Z3463⟩,⟨⟨Z929,(R Z4765 u8 8),Z929,Z929⟩,⟨(R Z1759 u100 100),(R Z5550 u100 100),(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u37 (R u21 Z2719 21) 37),(R (R Z6998 u6 6) u70 70),(R u37 (R u21 Z2719 21) 37),(R u37 (R u21 Z2719 21) 37)⟩,Z3689⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28934 ok28934)
